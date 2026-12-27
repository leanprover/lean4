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
uint8_t lean_name_eq(lean_object*, lean_object*);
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
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_throwErrorAt___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_registerSimplePersistentEnvExtension___redArg(lean_object*);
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
lean_object* l_Lean_registerEnvExtension___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l_Array_instInhabited___redArg();
lean_object* l_Lean_mkPrivateName(lean_object*, lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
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
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_3911018964____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_3911018964____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_reservedNamePredsRef;
static const lean_string_object l_Lean_registerReservedNamePredicate___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 110, .m_capacity = 110, .m_length = 109, .m_data = "failed to register reserved name suffix predicate, this operation can only be performed during initialization"};
static const lean_object* l_Lean_registerReservedNamePredicate___closed__0 = (const lean_object*)&l_Lean_registerReservedNamePredicate___closed__0_value;
static lean_once_cell_t l_Lean_registerReservedNamePredicate___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_registerReservedNamePredicate___closed__1;
LEAN_EXPORT lean_object* l_Lean_registerReservedNamePredicate(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_registerReservedNamePredicate___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn___lam__0_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_(lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_();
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_();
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
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4_();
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
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4_();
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
static lean_once_cell_t l_Lean_resolveNamespace___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_resolveNamespace___redArg___closed__4;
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
v___x_17_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_17_, 0, v___x_14_);
lean_ctor_set(v___x_17_, 1, v___x_16_);
v___x_18_ = lean_obj_once(&l_Lean_throwReservedNameNotAvailable___redArg___closed__3, &l_Lean_throwReservedNameNotAvailable___redArg___closed__3_once, _init_l_Lean_throwReservedNameNotAvailable___redArg___closed__3);
v___x_19_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_19_, 0, v___x_17_);
lean_ctor_set(v___x_19_, 1, v___x_18_);
v___x_20_ = 1;
v___x_21_ = l_Lean_MessageData_ofConstName(v_reservedName_13_, v___x_20_);
v___x_22_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_22_, 0, v___x_19_);
lean_ctor_set(v___x_22_, 1, v___x_21_);
v___x_23_ = lean_obj_once(&l_Lean_throwReservedNameNotAvailable___redArg___closed__5, &l_Lean_throwReservedNameNotAvailable___redArg___closed__5_once, _init_l_Lean_throwReservedNameNotAvailable___redArg___closed__5);
v___x_24_ = lean_alloc_ctor(7, 2, 0);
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
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_3911018964____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; 
v___x_72_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_initFn___closed__0_00___x40_Lean_ResolveName_3911018964____hygCtx___hyg_2_));
v___x_73_ = lean_st_mk_ref(v___x_72_);
v___x_74_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_74_, 0, v___x_73_);
return v___x_74_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_3911018964____hygCtx___hyg_2____boxed(lean_object* v_a_75_){
_start:
{
lean_object* v_res_76_; 
v_res_76_ = l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_3911018964____hygCtx___hyg_2_();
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
LEAN_EXPORT lean_object* l_Lean_registerReservedNamePredicate(lean_object* v_isCandidate_80_, lean_object* v_isReserved_81_){
_start:
{
uint8_t v___x_83_; 
v___x_83_ = l_Lean_initializing();
if (v___x_83_ == 0)
{
lean_object* v___x_84_; lean_object* v___x_85_; 
lean_dec_ref(v_isReserved_81_);
lean_dec_ref(v_isCandidate_80_);
v___x_84_ = lean_obj_once(&l_Lean_registerReservedNamePredicate___closed__1, &l_Lean_registerReservedNamePredicate___closed__1_once, _init_l_Lean_registerReservedNamePredicate___closed__1);
v___x_85_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_85_, 0, v___x_84_);
return v___x_85_;
}
else
{
lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; 
v___x_86_ = l___private_Lean_ResolveName_0__Lean_reservedNamePredsRef;
v___x_87_ = lean_st_ref_take(v___x_86_);
v___x_88_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_88_, 0, v_isCandidate_80_);
lean_ctor_set(v___x_88_, 1, v_isReserved_81_);
v___x_89_ = lean_array_push(v___x_87_, v___x_88_);
v___x_90_ = lean_st_ref_put(v___x_86_, v___x_89_);
v___x_91_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_91_, 0, v___x_90_);
return v___x_91_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_registerReservedNamePredicate___boxed(lean_object* v_isCandidate_92_, lean_object* v_isReserved_93_, lean_object* v_a_94_){
_start:
{
lean_object* v_res_95_; 
v_res_95_ = l_Lean_registerReservedNamePredicate(v_isCandidate_92_, v_isReserved_93_);
return v_res_95_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn___lam__0_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_(lean_object* v___x_96_){
_start:
{
lean_object* v___x_98_; lean_object* v___x_99_; 
v___x_98_ = lean_st_ref_get(v___x_96_);
v___x_99_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_99_, 0, v___x_98_);
return v___x_99_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn___lam__0_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2____boxed(lean_object* v___x_100_, lean_object* v___y_101_){
_start:
{
lean_object* v_res_102_; 
v_res_102_ = l___private_Lean_ResolveName_0__Lean_initFn___lam__0_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_(v___x_100_);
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
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_(){
_start:
{
lean_object* v___f_128_; lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; uint8_t v___x_132_; uint8_t v___x_133_; lean_object* v___x_134_; 
v___f_128_ = lean_obj_once(&l___private_Lean_ResolveName_0__Lean_initFn___closed__0_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_, &l___private_Lean_ResolveName_0__Lean_initFn___closed__0_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2__once, _init_l___private_Lean_ResolveName_0__Lean_initFn___closed__0_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_);
v___x_129_ = lean_box(0);
v___x_130_ = lean_box(2);
v___x_131_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_initFn___closed__10_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_));
v___x_132_ = 0;
v___x_133_ = 1;
v___x_134_ = l_Lean_registerEnvExtension___redArg(v___f_128_, v___x_129_, v___x_130_, v___x_131_, v___x_132_, v___x_133_);
return v___x_134_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2____boxed(lean_object* v_a_135_){
_start:
{
lean_object* v_res_136_; 
v_res_136_ = l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_();
return v_res_136_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_isReservedNameCandidate_spec__0(lean_object* v_s_137_, lean_object* v_as_138_, size_t v_i_139_, size_t v_stop_140_){
_start:
{
uint8_t v___x_141_; 
v___x_141_ = lean_usize_dec_eq(v_i_139_, v_stop_140_);
if (v___x_141_ == 0)
{
lean_object* v___x_142_; lean_object* v_isCandidate_143_; lean_object* v___x_144_; uint8_t v___x_145_; 
v___x_142_ = lean_array_uget_borrowed(v_as_138_, v_i_139_);
v_isCandidate_143_ = lean_ctor_get(v___x_142_, 0);
lean_inc_ref(v_isCandidate_143_);
lean_inc_ref(v_s_137_);
v___x_144_ = lean_apply_1(v_isCandidate_143_, v_s_137_);
v___x_145_ = lean_unbox(v___x_144_);
if (v___x_145_ == 0)
{
size_t v___x_146_; size_t v___x_147_; 
v___x_146_ = ((size_t)1ULL);
v___x_147_ = lean_usize_add(v_i_139_, v___x_146_);
v_i_139_ = v___x_147_;
goto _start;
}
else
{
uint8_t v___x_149_; 
lean_dec_ref(v_s_137_);
v___x_149_ = lean_unbox(v___x_144_);
return v___x_149_;
}
}
else
{
uint8_t v___x_150_; 
lean_dec_ref(v_s_137_);
v___x_150_ = 0;
return v___x_150_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_isReservedNameCandidate_spec__0___boxed(lean_object* v_s_151_, lean_object* v_as_152_, lean_object* v_i_153_, lean_object* v_stop_154_){
_start:
{
size_t v_i_boxed_155_; size_t v_stop_boxed_156_; uint8_t v_res_157_; lean_object* v_r_158_; 
v_i_boxed_155_ = lean_unbox_usize(v_i_153_);
lean_dec(v_i_153_);
v_stop_boxed_156_ = lean_unbox_usize(v_stop_154_);
lean_dec(v_stop_154_);
v_res_157_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_isReservedNameCandidate_spec__0(v_s_151_, v_as_152_, v_i_boxed_155_, v_stop_boxed_156_);
lean_dec_ref(v_as_152_);
v_r_158_ = lean_box(v_res_157_);
return v_r_158_;
}
}
static lean_object* _init_l_Lean_isReservedNameCandidate___closed__0(void){
_start:
{
lean_object* v___x_159_; 
v___x_159_ = l_Array_instInhabited___redArg();
return v___x_159_;
}
}
LEAN_EXPORT uint8_t l_Lean_isReservedNameCandidate(lean_object* v_env_160_, lean_object* v_s_161_){
_start:
{
lean_object* v___x_162_; lean_object* v_asyncMode_163_; lean_object* v___x_164_; lean_object* v___x_165_; uint8_t v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; uint8_t v___x_170_; 
v___x_162_ = l___private_Lean_ResolveName_0__Lean_reservedNamePredsExt;
v_asyncMode_163_ = lean_ctor_get(v___x_162_, 2);
v___x_164_ = lean_obj_once(&l_Lean_isReservedNameCandidate___closed__0, &l_Lean_isReservedNameCandidate___closed__0_once, _init_l_Lean_isReservedNameCandidate___closed__0);
v___x_165_ = lean_box(0);
v___x_166_ = 0;
v___x_167_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_164_, v___x_162_, v_env_160_, v_asyncMode_163_, v___x_165_, v___x_166_);
v___x_168_ = lean_unsigned_to_nat(0u);
v___x_169_ = lean_array_get_size(v___x_167_);
v___x_170_ = lean_nat_dec_lt(v___x_168_, v___x_169_);
if (v___x_170_ == 0)
{
lean_dec(v___x_167_);
lean_dec_ref(v_s_161_);
return v___x_170_;
}
else
{
if (v___x_170_ == 0)
{
lean_dec(v___x_167_);
lean_dec_ref(v_s_161_);
return v___x_170_;
}
else
{
size_t v___x_171_; size_t v___x_172_; uint8_t v___x_173_; 
v___x_171_ = ((size_t)0ULL);
v___x_172_ = lean_usize_of_nat(v___x_169_);
v___x_173_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_isReservedNameCandidate_spec__0(v_s_161_, v___x_167_, v___x_171_, v___x_172_);
lean_dec(v___x_167_);
return v___x_173_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_isReservedNameCandidate___boxed(lean_object* v_env_174_, lean_object* v_s_175_){
_start:
{
uint8_t v_res_176_; lean_object* v_r_177_; 
v_res_176_ = l_Lean_isReservedNameCandidate(v_env_174_, v_s_175_);
lean_dec_ref(v_env_174_);
v_r_177_ = lean_box(v_res_176_);
return v_r_177_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_isReservedName_spec__0(lean_object* v_str_178_, lean_object* v_env_179_, lean_object* v_name_180_, lean_object* v_as_181_, size_t v_i_182_, size_t v_stop_183_){
_start:
{
uint8_t v___x_188_; 
v___x_188_ = lean_usize_dec_eq(v_i_182_, v_stop_183_);
if (v___x_188_ == 0)
{
lean_object* v___x_189_; lean_object* v_isCandidate_190_; lean_object* v_isReserved_191_; lean_object* v___x_192_; uint8_t v___x_193_; 
v___x_189_ = lean_array_uget_borrowed(v_as_181_, v_i_182_);
v_isCandidate_190_ = lean_ctor_get(v___x_189_, 0);
v_isReserved_191_ = lean_ctor_get(v___x_189_, 1);
lean_inc_ref(v_isCandidate_190_);
lean_inc_ref(v_str_178_);
v___x_192_ = lean_apply_1(v_isCandidate_190_, v_str_178_);
v___x_193_ = lean_unbox(v___x_192_);
if (v___x_193_ == 0)
{
goto v___jp_184_;
}
else
{
lean_object* v___x_194_; uint8_t v___x_195_; 
lean_inc_ref(v_isReserved_191_);
lean_inc(v_name_180_);
lean_inc_ref(v_env_179_);
v___x_194_ = lean_apply_2(v_isReserved_191_, v_env_179_, v_name_180_);
v___x_195_ = lean_unbox(v___x_194_);
if (v___x_195_ == 0)
{
goto v___jp_184_;
}
else
{
uint8_t v___x_196_; 
lean_dec_ref(v_str_178_);
v___x_196_ = lean_unbox(v___x_194_);
return v___x_196_;
}
}
}
else
{
uint8_t v___x_197_; 
lean_dec_ref(v_str_178_);
v___x_197_ = 0;
return v___x_197_;
}
v___jp_184_:
{
size_t v___x_185_; size_t v___x_186_; 
v___x_185_ = ((size_t)1ULL);
v___x_186_ = lean_usize_add(v_i_182_, v___x_185_);
v_i_182_ = v___x_186_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_isReservedName_spec__0___boxed(lean_object* v_str_198_, lean_object* v_env_199_, lean_object* v_name_200_, lean_object* v_as_201_, lean_object* v_i_202_, lean_object* v_stop_203_){
_start:
{
size_t v_i_boxed_204_; size_t v_stop_boxed_205_; uint8_t v_res_206_; lean_object* v_r_207_; 
v_i_boxed_204_ = lean_unbox_usize(v_i_202_);
lean_dec(v_i_202_);
v_stop_boxed_205_ = lean_unbox_usize(v_stop_203_);
lean_dec(v_stop_203_);
v_res_206_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_isReservedName_spec__0(v_str_198_, v_env_199_, v_name_200_, v_as_201_, v_i_boxed_204_, v_stop_boxed_205_);
lean_dec_ref(v_as_201_);
lean_dec(v_name_200_);
lean_dec_ref(v_env_199_);
v_r_207_ = lean_box(v_res_206_);
return v_r_207_;
}
}
LEAN_EXPORT uint8_t lean_is_reserved_name(lean_object* v_env_208_, lean_object* v_name_209_){
_start:
{
if (lean_obj_tag(v_name_209_) == 1)
{
lean_object* v_str_210_; lean_object* v___x_211_; lean_object* v_asyncMode_212_; lean_object* v___x_213_; lean_object* v___x_214_; uint8_t v___x_215_; lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; uint8_t v___x_219_; 
v_str_210_ = lean_ctor_get(v_name_209_, 1);
v___x_211_ = l___private_Lean_ResolveName_0__Lean_reservedNamePredsExt;
v_asyncMode_212_ = lean_ctor_get(v___x_211_, 2);
v___x_213_ = lean_obj_once(&l_Lean_isReservedNameCandidate___closed__0, &l_Lean_isReservedNameCandidate___closed__0_once, _init_l_Lean_isReservedNameCandidate___closed__0);
v___x_214_ = lean_box(0);
v___x_215_ = 0;
v___x_216_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_213_, v___x_211_, v_env_208_, v_asyncMode_212_, v___x_214_, v___x_215_);
v___x_217_ = lean_unsigned_to_nat(0u);
v___x_218_ = lean_array_get_size(v___x_216_);
v___x_219_ = lean_nat_dec_lt(v___x_217_, v___x_218_);
if (v___x_219_ == 0)
{
lean_dec(v___x_216_);
return v___x_219_;
}
else
{
if (v___x_219_ == 0)
{
lean_dec(v___x_216_);
return v___x_219_;
}
else
{
size_t v___x_220_; size_t v___x_221_; uint8_t v___x_222_; 
v___x_220_ = ((size_t)0ULL);
v___x_221_ = lean_usize_of_nat(v___x_218_);
lean_inc_ref(v_str_210_);
v___x_222_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_isReservedName_spec__0(v_str_210_, v_env_208_, v_name_209_, v___x_216_, v___x_220_, v___x_221_);
lean_dec(v___x_216_);
return v___x_222_;
}
}
}
else
{
uint8_t v___x_223_; 
v___x_223_ = 0;
return v___x_223_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isReservedName___boxed(lean_object* v_env_224_, lean_object* v_name_225_){
_start:
{
uint8_t v_res_226_; lean_object* v_r_227_; 
v_res_226_ = lean_is_reserved_name(v_env_224_, v_name_225_);
lean_dec(v_name_225_);
lean_dec_ref(v_env_224_);
v_r_227_ = lean_box(v_res_226_);
return v_r_227_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__9_spec__11___redArg(lean_object* v_x_228_, lean_object* v_x_229_, lean_object* v_x_230_, lean_object* v_x_231_){
_start:
{
lean_object* v_ks_232_; lean_object* v_vs_233_; lean_object* v___x_235_; uint8_t v_isShared_236_; uint8_t v_isSharedCheck_257_; 
v_ks_232_ = lean_ctor_get(v_x_228_, 0);
v_vs_233_ = lean_ctor_get(v_x_228_, 1);
v_isSharedCheck_257_ = !lean_is_exclusive(v_x_228_);
if (v_isSharedCheck_257_ == 0)
{
v___x_235_ = v_x_228_;
v_isShared_236_ = v_isSharedCheck_257_;
goto v_resetjp_234_;
}
else
{
lean_inc(v_vs_233_);
lean_inc(v_ks_232_);
lean_dec(v_x_228_);
v___x_235_ = lean_box(0);
v_isShared_236_ = v_isSharedCheck_257_;
goto v_resetjp_234_;
}
v_resetjp_234_:
{
lean_object* v___x_237_; uint8_t v___x_238_; 
v___x_237_ = lean_array_get_size(v_ks_232_);
v___x_238_ = lean_nat_dec_lt(v_x_229_, v___x_237_);
if (v___x_238_ == 0)
{
lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_242_; 
lean_dec(v_x_229_);
v___x_239_ = lean_array_push(v_ks_232_, v_x_230_);
v___x_240_ = lean_array_push(v_vs_233_, v_x_231_);
if (v_isShared_236_ == 0)
{
lean_ctor_set(v___x_235_, 1, v___x_240_);
lean_ctor_set(v___x_235_, 0, v___x_239_);
v___x_242_ = v___x_235_;
goto v_reusejp_241_;
}
else
{
lean_object* v_reuseFailAlloc_243_; 
v_reuseFailAlloc_243_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_243_, 0, v___x_239_);
lean_ctor_set(v_reuseFailAlloc_243_, 1, v___x_240_);
v___x_242_ = v_reuseFailAlloc_243_;
goto v_reusejp_241_;
}
v_reusejp_241_:
{
return v___x_242_;
}
}
else
{
lean_object* v_k_x27_244_; uint8_t v___x_245_; 
v_k_x27_244_ = lean_array_fget_borrowed(v_ks_232_, v_x_229_);
v___x_245_ = lean_name_eq(v_x_230_, v_k_x27_244_);
if (v___x_245_ == 0)
{
lean_object* v___x_247_; 
if (v_isShared_236_ == 0)
{
v___x_247_ = v___x_235_;
goto v_reusejp_246_;
}
else
{
lean_object* v_reuseFailAlloc_251_; 
v_reuseFailAlloc_251_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_251_, 0, v_ks_232_);
lean_ctor_set(v_reuseFailAlloc_251_, 1, v_vs_233_);
v___x_247_ = v_reuseFailAlloc_251_;
goto v_reusejp_246_;
}
v_reusejp_246_:
{
lean_object* v___x_248_; lean_object* v___x_249_; 
v___x_248_ = lean_unsigned_to_nat(1u);
v___x_249_ = lean_nat_add(v_x_229_, v___x_248_);
lean_dec(v_x_229_);
v_x_228_ = v___x_247_;
v_x_229_ = v___x_249_;
goto _start;
}
}
else
{
lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_255_; 
v___x_252_ = lean_array_fset(v_ks_232_, v_x_229_, v_x_230_);
v___x_253_ = lean_array_fset(v_vs_233_, v_x_229_, v_x_231_);
lean_dec(v_x_229_);
if (v_isShared_236_ == 0)
{
lean_ctor_set(v___x_235_, 1, v___x_253_);
lean_ctor_set(v___x_235_, 0, v___x_252_);
v___x_255_ = v___x_235_;
goto v_reusejp_254_;
}
else
{
lean_object* v_reuseFailAlloc_256_; 
v_reuseFailAlloc_256_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_256_, 0, v___x_252_);
lean_ctor_set(v_reuseFailAlloc_256_, 1, v___x_253_);
v___x_255_ = v_reuseFailAlloc_256_;
goto v_reusejp_254_;
}
v_reusejp_254_:
{
return v___x_255_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__9___redArg(lean_object* v_n_258_, lean_object* v_k_259_, lean_object* v_v_260_){
_start:
{
lean_object* v___x_261_; lean_object* v___x_262_; 
v___x_261_ = lean_unsigned_to_nat(0u);
v___x_262_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__9_spec__11___redArg(v_n_258_, v___x_261_, v_k_259_, v_v_260_);
return v___x_262_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_263_; 
v___x_263_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_263_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg(lean_object* v_x_264_, size_t v_x_265_, size_t v_x_266_, lean_object* v_x_267_, lean_object* v_x_268_){
_start:
{
if (lean_ptr_tag(v_x_264_) == 0)
{
lean_object* v_es_269_; size_t v___x_270_; size_t v___x_271_; lean_object* v_j_272_; lean_object* v___x_273_; uint8_t v___x_274_; 
v_es_269_ = lean_ctor_get(v_x_264_, 0);
v___x_270_ = ((size_t)31ULL);
v___x_271_ = lean_usize_land(v_x_265_, v___x_270_);
v_j_272_ = lean_usize_to_nat(v___x_271_);
v___x_273_ = lean_array_get_size(v_es_269_);
v___x_274_ = lean_nat_dec_lt(v_j_272_, v___x_273_);
if (v___x_274_ == 0)
{
lean_dec(v_j_272_);
lean_dec(v_x_268_);
lean_dec(v_x_267_);
return v_x_264_;
}
else
{
lean_object* v___x_276_; uint8_t v_isShared_277_; uint8_t v_isSharedCheck_314_; 
lean_inc_ref(v_es_269_);
v_isSharedCheck_314_ = !lean_is_exclusive(v_x_264_);
if (v_isSharedCheck_314_ == 0)
{
lean_object* v_unused_315_; 
v_unused_315_ = lean_ctor_get(v_x_264_, 0);
lean_dec(v_unused_315_);
v___x_276_ = v_x_264_;
v_isShared_277_ = v_isSharedCheck_314_;
goto v_resetjp_275_;
}
else
{
lean_dec(v_x_264_);
v___x_276_ = lean_box(0);
v_isShared_277_ = v_isSharedCheck_314_;
goto v_resetjp_275_;
}
v_resetjp_275_:
{
lean_object* v_xs_278_; lean_object* v_v_279_; lean_object* v___x_280_; lean_object* v_xs_x27_281_; lean_object* v___y_283_; 
v_xs_278_ = lean_ensure_exclusive_array(v_es_269_);
v_v_279_ = lean_array_fget_borrowed(v_xs_278_, v_j_272_);
v___x_280_ = lean_box(0);
v_xs_x27_281_ = lean_array_fset_exclusive_no_dec(v_xs_278_, v_j_272_, v___x_280_);
switch(lean_obj_tag(v_v_279_))
{
case 0:
{
lean_object* v_key_288_; lean_object* v_val_289_; lean_object* v___x_291_; uint8_t v_isShared_292_; uint8_t v_isSharedCheck_299_; 
v_key_288_ = lean_ctor_get(v_v_279_, 0);
v_val_289_ = lean_ctor_get(v_v_279_, 1);
v_isSharedCheck_299_ = !lean_is_exclusive(v_v_279_);
if (v_isSharedCheck_299_ == 0)
{
v___x_291_ = v_v_279_;
v_isShared_292_ = v_isSharedCheck_299_;
goto v_resetjp_290_;
}
else
{
lean_inc(v_val_289_);
lean_inc(v_key_288_);
lean_dec(v_v_279_);
v___x_291_ = lean_box(0);
v_isShared_292_ = v_isSharedCheck_299_;
goto v_resetjp_290_;
}
v_resetjp_290_:
{
uint8_t v___x_293_; 
v___x_293_ = lean_name_eq(v_x_267_, v_key_288_);
if (v___x_293_ == 0)
{
lean_object* v___x_294_; lean_object* v___x_295_; 
lean_del_object(v___x_291_);
v___x_294_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_288_, v_val_289_, v_x_267_, v_x_268_);
v___x_295_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_295_, 0, v___x_294_);
v___y_283_ = v___x_295_;
goto v___jp_282_;
}
else
{
lean_object* v___x_297_; 
lean_dec(v_val_289_);
lean_dec(v_key_288_);
if (v_isShared_292_ == 0)
{
lean_ctor_set(v___x_291_, 1, v_x_268_);
lean_ctor_set(v___x_291_, 0, v_x_267_);
v___x_297_ = v___x_291_;
goto v_reusejp_296_;
}
else
{
lean_object* v_reuseFailAlloc_298_; 
v_reuseFailAlloc_298_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_298_, 0, v_x_267_);
lean_ctor_set(v_reuseFailAlloc_298_, 1, v_x_268_);
v___x_297_ = v_reuseFailAlloc_298_;
goto v_reusejp_296_;
}
v_reusejp_296_:
{
v___y_283_ = v___x_297_;
goto v___jp_282_;
}
}
}
}
case 1:
{
lean_object* v_node_300_; lean_object* v___x_302_; uint8_t v_isShared_303_; uint8_t v_isSharedCheck_312_; 
v_node_300_ = lean_ctor_get(v_v_279_, 0);
v_isSharedCheck_312_ = !lean_is_exclusive(v_v_279_);
if (v_isSharedCheck_312_ == 0)
{
v___x_302_ = v_v_279_;
v_isShared_303_ = v_isSharedCheck_312_;
goto v_resetjp_301_;
}
else
{
lean_inc(v_node_300_);
lean_dec(v_v_279_);
v___x_302_ = lean_box(0);
v_isShared_303_ = v_isSharedCheck_312_;
goto v_resetjp_301_;
}
v_resetjp_301_:
{
size_t v___x_304_; size_t v___x_305_; size_t v___x_306_; size_t v___x_307_; lean_object* v___x_308_; lean_object* v___x_310_; 
v___x_304_ = ((size_t)5ULL);
v___x_305_ = lean_usize_shift_right(v_x_265_, v___x_304_);
v___x_306_ = ((size_t)1ULL);
v___x_307_ = lean_usize_add(v_x_266_, v___x_306_);
v___x_308_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg(v_node_300_, v___x_305_, v___x_307_, v_x_267_, v_x_268_);
if (v_isShared_303_ == 0)
{
lean_ctor_set(v___x_302_, 0, v___x_308_);
v___x_310_ = v___x_302_;
goto v_reusejp_309_;
}
else
{
lean_object* v_reuseFailAlloc_311_; 
v_reuseFailAlloc_311_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_311_, 0, v___x_308_);
v___x_310_ = v_reuseFailAlloc_311_;
goto v_reusejp_309_;
}
v_reusejp_309_:
{
v___y_283_ = v___x_310_;
goto v___jp_282_;
}
}
}
default: 
{
lean_object* v___x_313_; 
v___x_313_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_313_, 0, v_x_267_);
lean_ctor_set(v___x_313_, 1, v_x_268_);
v___y_283_ = v___x_313_;
goto v___jp_282_;
}
}
v___jp_282_:
{
lean_object* v___x_284_; lean_object* v___x_286_; 
v___x_284_ = lean_array_fset(v_xs_x27_281_, v_j_272_, v___y_283_);
lean_dec(v_j_272_);
if (v_isShared_277_ == 0)
{
lean_ctor_set(v___x_276_, 0, v___x_284_);
v___x_286_ = v___x_276_;
goto v_reusejp_285_;
}
else
{
lean_object* v_reuseFailAlloc_287_; 
v_reuseFailAlloc_287_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_287_, 0, v___x_284_);
v___x_286_ = v_reuseFailAlloc_287_;
goto v_reusejp_285_;
}
v_reusejp_285_:
{
return v___x_286_;
}
}
}
}
}
else
{
lean_object* v_ks_316_; lean_object* v_vs_317_; lean_object* v___x_319_; uint8_t v_isShared_320_; uint8_t v_isSharedCheck_335_; 
v_ks_316_ = lean_ctor_get(v_x_264_, 0);
v_vs_317_ = lean_ctor_get(v_x_264_, 1);
v_isSharedCheck_335_ = !lean_is_exclusive(v_x_264_);
if (v_isSharedCheck_335_ == 0)
{
v___x_319_ = v_x_264_;
v_isShared_320_ = v_isSharedCheck_335_;
goto v_resetjp_318_;
}
else
{
lean_inc(v_vs_317_);
lean_inc(v_ks_316_);
lean_dec(v_x_264_);
v___x_319_ = lean_box(0);
v_isShared_320_ = v_isSharedCheck_335_;
goto v_resetjp_318_;
}
v_resetjp_318_:
{
lean_object* v___x_322_; 
if (v_isShared_320_ == 0)
{
v___x_322_ = v___x_319_;
goto v_reusejp_321_;
}
else
{
lean_object* v_reuseFailAlloc_334_; 
v_reuseFailAlloc_334_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_334_, 0, v_ks_316_);
lean_ctor_set(v_reuseFailAlloc_334_, 1, v_vs_317_);
v___x_322_ = v_reuseFailAlloc_334_;
goto v_reusejp_321_;
}
v_reusejp_321_:
{
lean_object* v_newNode_323_; size_t v___x_324_; uint8_t v___x_325_; 
v_newNode_323_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__9___redArg(v___x_322_, v_x_267_, v_x_268_);
v___x_324_ = ((size_t)7ULL);
v___x_325_ = lean_usize_dec_le(v___x_324_, v_x_266_);
if (v___x_325_ == 0)
{
lean_object* v___x_326_; lean_object* v___x_327_; uint8_t v___x_328_; 
v___x_326_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_323_);
v___x_327_ = lean_unsigned_to_nat(4u);
v___x_328_ = lean_nat_dec_lt(v___x_326_, v___x_327_);
lean_dec(v___x_326_);
if (v___x_328_ == 0)
{
lean_object* v_ks_329_; lean_object* v_vs_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; 
v_ks_329_ = lean_ctor_get(v_newNode_323_, 0);
lean_inc_ref(v_ks_329_);
v_vs_330_ = lean_ctor_get(v_newNode_323_, 1);
lean_inc_ref(v_vs_330_);
lean_dec_ref(v_newNode_323_);
v___x_331_ = lean_unsigned_to_nat(0u);
v___x_332_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg___closed__0);
v___x_333_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10___redArg(v_x_266_, v_ks_329_, v_vs_330_, v___x_331_, v___x_332_);
lean_dec_ref(v_vs_330_);
lean_dec_ref(v_ks_329_);
return v___x_333_;
}
else
{
return v_newNode_323_;
}
}
else
{
return v_newNode_323_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10___redArg(size_t v_depth_336_, lean_object* v_keys_337_, lean_object* v_vals_338_, lean_object* v_i_339_, lean_object* v_entries_340_){
_start:
{
lean_object* v___x_341_; uint8_t v___x_342_; 
v___x_341_ = lean_array_get_size(v_keys_337_);
v___x_342_ = lean_nat_dec_lt(v_i_339_, v___x_341_);
if (v___x_342_ == 0)
{
lean_dec(v_i_339_);
return v_entries_340_;
}
else
{
lean_object* v_k_343_; lean_object* v_v_344_; uint64_t v___y_346_; 
v_k_343_ = lean_array_fget_borrowed(v_keys_337_, v_i_339_);
v_v_344_ = lean_array_fget_borrowed(v_vals_338_, v_i_339_);
if (lean_obj_tag(v_k_343_) == 0)
{
uint64_t v___x_357_; 
v___x_357_ = 1723ULL;
v___y_346_ = v___x_357_;
goto v___jp_345_;
}
else
{
uint64_t v_hash_358_; 
v_hash_358_ = lean_ctor_get_uint64(v_k_343_, sizeof(void*)*2);
v___y_346_ = v_hash_358_;
goto v___jp_345_;
}
v___jp_345_:
{
size_t v_h_347_; size_t v___x_348_; lean_object* v___x_349_; size_t v___x_350_; size_t v___x_351_; size_t v___x_352_; size_t v_h_353_; lean_object* v___x_354_; lean_object* v___x_355_; 
v_h_347_ = lean_uint64_to_usize(v___y_346_);
v___x_348_ = ((size_t)5ULL);
v___x_349_ = lean_unsigned_to_nat(1u);
v___x_350_ = ((size_t)1ULL);
v___x_351_ = lean_usize_sub(v_depth_336_, v___x_350_);
v___x_352_ = lean_usize_mul(v___x_348_, v___x_351_);
v_h_353_ = lean_usize_shift_right(v_h_347_, v___x_352_);
v___x_354_ = lean_nat_add(v_i_339_, v___x_349_);
lean_dec(v_i_339_);
lean_inc(v_v_344_);
lean_inc(v_k_343_);
v___x_355_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg(v_entries_340_, v_h_353_, v_depth_336_, v_k_343_, v_v_344_);
v_i_339_ = v___x_354_;
v_entries_340_ = v___x_355_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10___redArg___boxed(lean_object* v_depth_359_, lean_object* v_keys_360_, lean_object* v_vals_361_, lean_object* v_i_362_, lean_object* v_entries_363_){
_start:
{
size_t v_depth_boxed_364_; lean_object* v_res_365_; 
v_depth_boxed_364_ = lean_unbox_usize(v_depth_359_);
lean_dec(v_depth_359_);
v_res_365_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10___redArg(v_depth_boxed_364_, v_keys_360_, v_vals_361_, v_i_362_, v_entries_363_);
lean_dec_ref(v_vals_361_);
lean_dec_ref(v_keys_360_);
return v_res_365_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg___boxed(lean_object* v_x_366_, lean_object* v_x_367_, lean_object* v_x_368_, lean_object* v_x_369_, lean_object* v_x_370_){
_start:
{
size_t v_x_1012__boxed_371_; size_t v_x_1013__boxed_372_; lean_object* v_res_373_; 
v_x_1012__boxed_371_ = lean_unbox_usize(v_x_367_);
lean_dec(v_x_367_);
v_x_1013__boxed_372_ = lean_unbox_usize(v_x_368_);
lean_dec(v_x_368_);
v_res_373_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg(v_x_366_, v_x_1012__boxed_371_, v_x_1013__boxed_372_, v_x_369_, v_x_370_);
return v_res_373_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3___redArg(lean_object* v_x_374_, lean_object* v_x_375_, lean_object* v_x_376_){
_start:
{
uint64_t v___y_378_; 
if (lean_obj_tag(v_x_375_) == 0)
{
uint64_t v___x_382_; 
v___x_382_ = 1723ULL;
v___y_378_ = v___x_382_;
goto v___jp_377_;
}
else
{
uint64_t v_hash_383_; 
v_hash_383_ = lean_ctor_get_uint64(v_x_375_, sizeof(void*)*2);
v___y_378_ = v_hash_383_;
goto v___jp_377_;
}
v___jp_377_:
{
size_t v___x_379_; size_t v___x_380_; lean_object* v___x_381_; 
v___x_379_ = lean_uint64_to_usize(v___y_378_);
v___x_380_ = ((size_t)1ULL);
v___x_381_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg(v_x_374_, v___x_379_, v___x_380_, v_x_375_, v_x_376_);
return v___x_381_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14_spec__16___redArg(lean_object* v_x_384_, lean_object* v_x_385_){
_start:
{
if (!lean_is_scalar(v_x_385_))
{
lean_object* v_key_386_; lean_object* v_value_387_; lean_object* v_tail_388_; lean_object* v___x_390_; uint8_t v_isShared_391_; uint8_t v_isSharedCheck_414_; 
v_key_386_ = lean_ctor_get(v_x_385_, 0);
v_value_387_ = lean_ctor_get(v_x_385_, 1);
v_tail_388_ = lean_ctor_get(v_x_385_, 2);
v_isSharedCheck_414_ = !lean_is_exclusive(v_x_385_);
if (v_isSharedCheck_414_ == 0)
{
v___x_390_ = v_x_385_;
v_isShared_391_ = v_isSharedCheck_414_;
goto v_resetjp_389_;
}
else
{
lean_inc(v_tail_388_);
lean_inc(v_value_387_);
lean_inc(v_key_386_);
lean_dec(v_x_385_);
v___x_390_ = lean_box(0);
v_isShared_391_ = v_isSharedCheck_414_;
goto v_resetjp_389_;
}
v_resetjp_389_:
{
lean_object* v___x_392_; uint64_t v___y_394_; 
v___x_392_ = lean_array_get_size(v_x_384_);
if (lean_obj_tag(v_key_386_) == 0)
{
uint64_t v___x_412_; 
v___x_412_ = 1723ULL;
v___y_394_ = v___x_412_;
goto v___jp_393_;
}
else
{
uint64_t v_hash_413_; 
v_hash_413_ = lean_ctor_get_uint64(v_key_386_, sizeof(void*)*2);
v___y_394_ = v_hash_413_;
goto v___jp_393_;
}
v___jp_393_:
{
uint64_t v___x_395_; uint64_t v___x_396_; uint64_t v_fold_397_; uint64_t v___x_398_; uint64_t v___x_399_; uint64_t v___x_400_; size_t v___x_401_; size_t v___x_402_; size_t v___x_403_; size_t v___x_404_; size_t v___x_405_; lean_object* v___x_406_; lean_object* v___x_408_; 
v___x_395_ = 32ULL;
v___x_396_ = lean_uint64_shift_right(v___y_394_, v___x_395_);
v_fold_397_ = lean_uint64_xor(v___y_394_, v___x_396_);
v___x_398_ = 16ULL;
v___x_399_ = lean_uint64_shift_right(v_fold_397_, v___x_398_);
v___x_400_ = lean_uint64_xor(v_fold_397_, v___x_399_);
v___x_401_ = lean_uint64_to_usize(v___x_400_);
v___x_402_ = lean_usize_of_nat(v___x_392_);
v___x_403_ = ((size_t)1ULL);
v___x_404_ = lean_usize_sub(v___x_402_, v___x_403_);
v___x_405_ = lean_usize_land(v___x_401_, v___x_404_);
v___x_406_ = lean_array_uget_borrowed(v_x_384_, v___x_405_);
lean_inc(v___x_406_);
if (v_isShared_391_ == 0)
{
lean_ctor_set(v___x_390_, 2, v___x_406_);
v___x_408_ = v___x_390_;
goto v_reusejp_407_;
}
else
{
lean_object* v_reuseFailAlloc_411_; 
v_reuseFailAlloc_411_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_411_, 0, v_key_386_);
lean_ctor_set(v_reuseFailAlloc_411_, 1, v_value_387_);
lean_ctor_set(v_reuseFailAlloc_411_, 2, v___x_406_);
v___x_408_ = v_reuseFailAlloc_411_;
goto v_reusejp_407_;
}
v_reusejp_407_:
{
lean_object* v___x_409_; 
v___x_409_ = lean_array_uset(v_x_384_, v___x_405_, v___x_408_);
v_x_384_ = v___x_409_;
v_x_385_ = v_tail_388_;
goto _start;
}
}
}
}
else
{
return v_x_384_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14___redArg(lean_object* v_i_415_, lean_object* v_source_416_, lean_object* v_target_417_){
_start:
{
lean_object* v___x_418_; uint8_t v___x_419_; 
v___x_418_ = lean_array_get_size(v_source_416_);
v___x_419_ = lean_nat_dec_lt(v_i_415_, v___x_418_);
if (v___x_419_ == 0)
{
lean_dec_ref(v_source_416_);
lean_dec(v_i_415_);
return v_target_417_;
}
else
{
lean_object* v_xs_420_; lean_object* v_es_421_; lean_object* v___x_422_; lean_object* v_source_423_; lean_object* v_target_424_; lean_object* v___x_425_; lean_object* v___x_426_; 
v_xs_420_ = lean_ensure_exclusive_array(v_source_416_);
v_es_421_ = lean_array_fget_borrowed(v_xs_420_, v_i_415_);
v___x_422_ = lean_box(0);
v_source_423_ = lean_array_fset_exclusive_no_dec(v_xs_420_, v_i_415_, v___x_422_);
v_target_424_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14_spec__16___redArg(v_target_417_, v_es_421_);
v___x_425_ = lean_unsigned_to_nat(1u);
v___x_426_ = lean_nat_add(v_i_415_, v___x_425_);
lean_dec(v_i_415_);
v_i_415_ = v___x_426_;
v_source_416_ = v_source_423_;
v_target_417_ = v_target_424_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9___redArg(lean_object* v_data_428_){
_start:
{
lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v_nbuckets_431_; lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; 
v___x_429_ = lean_array_get_size(v_data_428_);
v___x_430_ = lean_unsigned_to_nat(2u);
v_nbuckets_431_ = lean_nat_mul(v___x_429_, v___x_430_);
v___x_432_ = lean_unsigned_to_nat(0u);
v___x_433_ = lean_box(0);
v___x_434_ = lean_mk_array(v_nbuckets_431_, v___x_433_);
v___x_435_ = lean_array_propagate_mark(v_data_428_, v___x_434_);
v___x_436_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14___redArg(v___x_432_, v_data_428_, v___x_435_);
return v___x_436_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8___redArg(lean_object* v_a_437_, lean_object* v_x_438_){
_start:
{
if (!lean_is_scalar(v_x_438_))
{
lean_object* v_key_440_; lean_object* v_tail_441_; uint8_t v___x_442_; 
v_key_440_ = lean_ctor_get(v_x_438_, 0);
v_tail_441_ = lean_ctor_get(v_x_438_, 2);
v___x_442_ = lean_name_eq(v_key_440_, v_a_437_);
if (v___x_442_ == 0)
{
v_x_438_ = v_tail_441_;
goto _start;
}
else
{
return v___x_442_;
}
}
else
{
uint8_t v___x_439_; 
v___x_439_ = 0;
return v___x_439_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8___redArg___boxed(lean_object* v_a_444_, lean_object* v_x_445_){
_start:
{
uint8_t v_res_446_; lean_object* v_r_447_; 
v_res_446_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8___redArg(v_a_444_, v_x_445_);
lean_dec(v_x_445_);
lean_dec(v_a_444_);
v_r_447_ = lean_box(v_res_446_);
return v_r_447_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__10___redArg(lean_object* v_a_448_, lean_object* v_b_449_, lean_object* v_x_450_){
_start:
{
if (!lean_is_scalar(v_x_450_))
{
lean_object* v_key_451_; lean_object* v_value_452_; lean_object* v_tail_453_; lean_object* v___x_455_; uint8_t v_isShared_456_; uint8_t v_isSharedCheck_465_; 
v_key_451_ = lean_ctor_get(v_x_450_, 0);
v_value_452_ = lean_ctor_get(v_x_450_, 1);
v_tail_453_ = lean_ctor_get(v_x_450_, 2);
v_isSharedCheck_465_ = !lean_is_exclusive(v_x_450_);
if (v_isSharedCheck_465_ == 0)
{
v___x_455_ = v_x_450_;
v_isShared_456_ = v_isSharedCheck_465_;
goto v_resetjp_454_;
}
else
{
lean_inc(v_tail_453_);
lean_inc(v_value_452_);
lean_inc(v_key_451_);
lean_dec(v_x_450_);
v___x_455_ = lean_box(0);
v_isShared_456_ = v_isSharedCheck_465_;
goto v_resetjp_454_;
}
v_resetjp_454_:
{
uint8_t v___x_457_; 
v___x_457_ = lean_name_eq(v_key_451_, v_a_448_);
if (v___x_457_ == 0)
{
lean_object* v___x_458_; lean_object* v___x_460_; 
v___x_458_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__10___redArg(v_a_448_, v_b_449_, v_tail_453_);
if (v_isShared_456_ == 0)
{
lean_ctor_set(v___x_455_, 2, v___x_458_);
v___x_460_ = v___x_455_;
goto v_reusejp_459_;
}
else
{
lean_object* v_reuseFailAlloc_461_; 
v_reuseFailAlloc_461_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_461_, 0, v_key_451_);
lean_ctor_set(v_reuseFailAlloc_461_, 1, v_value_452_);
lean_ctor_set(v_reuseFailAlloc_461_, 2, v___x_458_);
v___x_460_ = v_reuseFailAlloc_461_;
goto v_reusejp_459_;
}
v_reusejp_459_:
{
return v___x_460_;
}
}
else
{
lean_object* v___x_463_; 
lean_dec(v_value_452_);
lean_dec(v_key_451_);
if (v_isShared_456_ == 0)
{
lean_ctor_set(v___x_455_, 1, v_b_449_);
lean_ctor_set(v___x_455_, 0, v_a_448_);
v___x_463_ = v___x_455_;
goto v_reusejp_462_;
}
else
{
lean_object* v_reuseFailAlloc_464_; 
v_reuseFailAlloc_464_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_464_, 0, v_a_448_);
lean_ctor_set(v_reuseFailAlloc_464_, 1, v_b_449_);
lean_ctor_set(v_reuseFailAlloc_464_, 2, v_tail_453_);
v___x_463_ = v_reuseFailAlloc_464_;
goto v_reusejp_462_;
}
v_reusejp_462_:
{
return v___x_463_;
}
}
}
}
else
{
lean_dec(v_b_449_);
lean_dec(v_a_448_);
return v_x_450_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4___redArg(lean_object* v_m_466_, lean_object* v_a_467_, lean_object* v_b_468_){
_start:
{
lean_object* v_size_469_; lean_object* v_buckets_470_; lean_object* v___x_472_; uint8_t v_isShared_473_; uint8_t v_isSharedCheck_516_; 
v_size_469_ = lean_ctor_get(v_m_466_, 0);
v_buckets_470_ = lean_ctor_get(v_m_466_, 1);
v_isSharedCheck_516_ = !lean_is_exclusive(v_m_466_);
if (v_isSharedCheck_516_ == 0)
{
v___x_472_ = v_m_466_;
v_isShared_473_ = v_isSharedCheck_516_;
goto v_resetjp_471_;
}
else
{
lean_inc(v_buckets_470_);
lean_inc(v_size_469_);
lean_dec(v_m_466_);
v___x_472_ = lean_box(0);
v_isShared_473_ = v_isSharedCheck_516_;
goto v_resetjp_471_;
}
v_resetjp_471_:
{
lean_object* v___x_474_; uint64_t v___y_476_; 
v___x_474_ = lean_array_get_size(v_buckets_470_);
if (lean_obj_tag(v_a_467_) == 0)
{
uint64_t v___x_514_; 
v___x_514_ = 1723ULL;
v___y_476_ = v___x_514_;
goto v___jp_475_;
}
else
{
uint64_t v_hash_515_; 
v_hash_515_ = lean_ctor_get_uint64(v_a_467_, sizeof(void*)*2);
v___y_476_ = v_hash_515_;
goto v___jp_475_;
}
v___jp_475_:
{
uint64_t v___x_477_; uint64_t v___x_478_; uint64_t v_fold_479_; uint64_t v___x_480_; uint64_t v___x_481_; uint64_t v___x_482_; size_t v___x_483_; size_t v___x_484_; size_t v___x_485_; size_t v___x_486_; size_t v___x_487_; lean_object* v_bkt_488_; uint8_t v___x_489_; 
v___x_477_ = 32ULL;
v___x_478_ = lean_uint64_shift_right(v___y_476_, v___x_477_);
v_fold_479_ = lean_uint64_xor(v___y_476_, v___x_478_);
v___x_480_ = 16ULL;
v___x_481_ = lean_uint64_shift_right(v_fold_479_, v___x_480_);
v___x_482_ = lean_uint64_xor(v_fold_479_, v___x_481_);
v___x_483_ = lean_uint64_to_usize(v___x_482_);
v___x_484_ = lean_usize_of_nat(v___x_474_);
v___x_485_ = ((size_t)1ULL);
v___x_486_ = lean_usize_sub(v___x_484_, v___x_485_);
v___x_487_ = lean_usize_land(v___x_483_, v___x_486_);
v_bkt_488_ = lean_array_uget_borrowed(v_buckets_470_, v___x_487_);
v___x_489_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8___redArg(v_a_467_, v_bkt_488_);
if (v___x_489_ == 0)
{
lean_object* v___x_490_; lean_object* v_size_x27_491_; lean_object* v___x_492_; lean_object* v_buckets_x27_493_; lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; uint8_t v___x_499_; 
v___x_490_ = lean_unsigned_to_nat(1u);
v_size_x27_491_ = lean_nat_add(v_size_469_, v___x_490_);
lean_dec(v_size_469_);
lean_inc(v_bkt_488_);
v___x_492_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_492_, 0, v_a_467_);
lean_ctor_set(v___x_492_, 1, v_b_468_);
lean_ctor_set(v___x_492_, 2, v_bkt_488_);
v_buckets_x27_493_ = lean_array_uset(v_buckets_470_, v___x_487_, v___x_492_);
v___x_494_ = lean_unsigned_to_nat(4u);
v___x_495_ = lean_nat_mul(v_size_x27_491_, v___x_494_);
v___x_496_ = lean_unsigned_to_nat(3u);
v___x_497_ = lean_nat_div(v___x_495_, v___x_496_);
lean_dec(v___x_495_);
v___x_498_ = lean_array_get_size(v_buckets_x27_493_);
v___x_499_ = lean_nat_dec_le(v___x_497_, v___x_498_);
lean_dec(v___x_497_);
if (v___x_499_ == 0)
{
lean_object* v_val_500_; lean_object* v___x_502_; 
v_val_500_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9___redArg(v_buckets_x27_493_);
if (v_isShared_473_ == 0)
{
lean_ctor_set(v___x_472_, 1, v_val_500_);
lean_ctor_set(v___x_472_, 0, v_size_x27_491_);
v___x_502_ = v___x_472_;
goto v_reusejp_501_;
}
else
{
lean_object* v_reuseFailAlloc_503_; 
v_reuseFailAlloc_503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_503_, 0, v_size_x27_491_);
lean_ctor_set(v_reuseFailAlloc_503_, 1, v_val_500_);
v___x_502_ = v_reuseFailAlloc_503_;
goto v_reusejp_501_;
}
v_reusejp_501_:
{
return v___x_502_;
}
}
else
{
lean_object* v___x_505_; 
if (v_isShared_473_ == 0)
{
lean_ctor_set(v___x_472_, 1, v_buckets_x27_493_);
lean_ctor_set(v___x_472_, 0, v_size_x27_491_);
v___x_505_ = v___x_472_;
goto v_reusejp_504_;
}
else
{
lean_object* v_reuseFailAlloc_506_; 
v_reuseFailAlloc_506_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_506_, 0, v_size_x27_491_);
lean_ctor_set(v_reuseFailAlloc_506_, 1, v_buckets_x27_493_);
v___x_505_ = v_reuseFailAlloc_506_;
goto v_reusejp_504_;
}
v_reusejp_504_:
{
return v___x_505_;
}
}
}
else
{
lean_object* v___x_507_; lean_object* v_buckets_x27_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_512_; 
lean_inc(v_bkt_488_);
v___x_507_ = lean_box(0);
v_buckets_x27_508_ = lean_array_uset(v_buckets_470_, v___x_487_, v___x_507_);
v___x_509_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__10___redArg(v_a_467_, v_b_468_, v_bkt_488_);
v___x_510_ = lean_array_uset(v_buckets_x27_508_, v___x_487_, v___x_509_);
if (v_isShared_473_ == 0)
{
lean_ctor_set(v___x_472_, 1, v___x_510_);
v___x_512_ = v___x_472_;
goto v_reusejp_511_;
}
else
{
lean_object* v_reuseFailAlloc_513_; 
v_reuseFailAlloc_513_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_513_, 0, v_size_469_);
lean_ctor_set(v_reuseFailAlloc_513_, 1, v___x_510_);
v___x_512_ = v_reuseFailAlloc_513_;
goto v_reusejp_511_;
}
v_reusejp_511_:
{
return v___x_512_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1___redArg(lean_object* v_x_517_, lean_object* v_x_518_, lean_object* v_x_519_){
_start:
{
uint8_t v_stage_u2081_520_; 
v_stage_u2081_520_ = lean_ctor_get_uint8(v_x_517_, sizeof(void*)*2);
if (v_stage_u2081_520_ == 0)
{
lean_object* v_map_u2081_521_; lean_object* v_map_u2082_522_; lean_object* v___x_524_; uint8_t v_isShared_525_; uint8_t v_isSharedCheck_530_; 
v_map_u2081_521_ = lean_ctor_get(v_x_517_, 0);
v_map_u2082_522_ = lean_ctor_get(v_x_517_, 1);
v_isSharedCheck_530_ = !lean_is_exclusive(v_x_517_);
if (v_isSharedCheck_530_ == 0)
{
v___x_524_ = v_x_517_;
v_isShared_525_ = v_isSharedCheck_530_;
goto v_resetjp_523_;
}
else
{
lean_inc(v_map_u2082_522_);
lean_inc(v_map_u2081_521_);
lean_dec(v_x_517_);
v___x_524_ = lean_box(0);
v_isShared_525_ = v_isSharedCheck_530_;
goto v_resetjp_523_;
}
v_resetjp_523_:
{
lean_object* v___x_526_; lean_object* v___x_528_; 
v___x_526_ = l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3___redArg(v_map_u2082_522_, v_x_518_, v_x_519_);
if (v_isShared_525_ == 0)
{
lean_ctor_set(v___x_524_, 1, v___x_526_);
v___x_528_ = v___x_524_;
goto v_reusejp_527_;
}
else
{
lean_object* v_reuseFailAlloc_529_; 
v_reuseFailAlloc_529_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_529_, 0, v_map_u2081_521_);
lean_ctor_set(v_reuseFailAlloc_529_, 1, v___x_526_);
lean_ctor_set_uint8(v_reuseFailAlloc_529_, sizeof(void*)*2, v_stage_u2081_520_);
v___x_528_ = v_reuseFailAlloc_529_;
goto v_reusejp_527_;
}
v_reusejp_527_:
{
return v___x_528_;
}
}
}
else
{
lean_object* v_map_u2081_531_; lean_object* v_map_u2082_532_; lean_object* v___x_534_; uint8_t v_isShared_535_; uint8_t v_isSharedCheck_540_; 
v_map_u2081_531_ = lean_ctor_get(v_x_517_, 0);
v_map_u2082_532_ = lean_ctor_get(v_x_517_, 1);
v_isSharedCheck_540_ = !lean_is_exclusive(v_x_517_);
if (v_isSharedCheck_540_ == 0)
{
v___x_534_ = v_x_517_;
v_isShared_535_ = v_isSharedCheck_540_;
goto v_resetjp_533_;
}
else
{
lean_inc(v_map_u2082_532_);
lean_inc(v_map_u2081_531_);
lean_dec(v_x_517_);
v___x_534_ = lean_box(0);
v_isShared_535_ = v_isSharedCheck_540_;
goto v_resetjp_533_;
}
v_resetjp_533_:
{
lean_object* v___x_536_; lean_object* v___x_538_; 
v___x_536_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4___redArg(v_map_u2081_531_, v_x_518_, v_x_519_);
if (v_isShared_535_ == 0)
{
lean_ctor_set(v___x_534_, 0, v___x_536_);
v___x_538_ = v___x_534_;
goto v_reusejp_537_;
}
else
{
lean_object* v_reuseFailAlloc_539_; 
v_reuseFailAlloc_539_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_539_, 0, v___x_536_);
lean_ctor_set(v_reuseFailAlloc_539_, 1, v_map_u2082_532_);
lean_ctor_set_uint8(v_reuseFailAlloc_539_, sizeof(void*)*2, v_stage_u2081_520_);
v___x_538_ = v_reuseFailAlloc_539_;
goto v_reusejp_537_;
}
v_reusejp_537_:
{
return v___x_538_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3___redArg(lean_object* v_a_541_, lean_object* v_x_542_){
_start:
{
if (!lean_is_scalar(v_x_542_))
{
lean_object* v_key_544_; lean_object* v_value_545_; lean_object* v_tail_546_; uint8_t v___x_547_; 
v_key_544_ = lean_ctor_get(v_x_542_, 0);
v_value_545_ = lean_ctor_get(v_x_542_, 1);
v_tail_546_ = lean_ctor_get(v_x_542_, 2);
v___x_547_ = lean_name_eq(v_key_544_, v_a_541_);
if (v___x_547_ == 0)
{
v_x_542_ = v_tail_546_;
goto _start;
}
else
{
lean_object* v___x_549_; 
lean_inc(v_value_545_);
v___x_549_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_549_, 0, v_value_545_);
return v___x_549_;
}
}
else
{
lean_object* v___x_543_; 
v___x_543_ = lean_box(0);
return v___x_543_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_a_550_, lean_object* v_x_551_){
_start:
{
lean_object* v_res_552_; 
v_res_552_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3___redArg(v_a_550_, v_x_551_);
lean_dec(v_x_551_);
lean_dec(v_a_550_);
return v_res_552_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1___redArg(lean_object* v_m_553_, lean_object* v_a_554_){
_start:
{
lean_object* v_buckets_555_; lean_object* v___x_556_; uint64_t v___y_558_; 
v_buckets_555_ = lean_ctor_get(v_m_553_, 1);
v___x_556_ = lean_array_get_size(v_buckets_555_);
if (lean_obj_tag(v_a_554_) == 0)
{
uint64_t v___x_572_; 
v___x_572_ = 1723ULL;
v___y_558_ = v___x_572_;
goto v___jp_557_;
}
else
{
uint64_t v_hash_573_; 
v_hash_573_ = lean_ctor_get_uint64(v_a_554_, sizeof(void*)*2);
v___y_558_ = v_hash_573_;
goto v___jp_557_;
}
v___jp_557_:
{
uint64_t v___x_559_; uint64_t v___x_560_; uint64_t v_fold_561_; uint64_t v___x_562_; uint64_t v___x_563_; uint64_t v___x_564_; size_t v___x_565_; size_t v___x_566_; size_t v___x_567_; size_t v___x_568_; size_t v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; 
v___x_559_ = 32ULL;
v___x_560_ = lean_uint64_shift_right(v___y_558_, v___x_559_);
v_fold_561_ = lean_uint64_xor(v___y_558_, v___x_560_);
v___x_562_ = 16ULL;
v___x_563_ = lean_uint64_shift_right(v_fold_561_, v___x_562_);
v___x_564_ = lean_uint64_xor(v_fold_561_, v___x_563_);
v___x_565_ = lean_uint64_to_usize(v___x_564_);
v___x_566_ = lean_usize_of_nat(v___x_556_);
v___x_567_ = ((size_t)1ULL);
v___x_568_ = lean_usize_sub(v___x_566_, v___x_567_);
v___x_569_ = lean_usize_land(v___x_565_, v___x_568_);
v___x_570_ = lean_array_uget_borrowed(v_buckets_555_, v___x_569_);
v___x_571_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3___redArg(v_a_554_, v___x_570_);
return v___x_571_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1___redArg___boxed(lean_object* v_m_574_, lean_object* v_a_575_){
_start:
{
lean_object* v_res_576_; 
v_res_576_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1___redArg(v_m_574_, v_a_575_);
lean_dec(v_a_575_);
lean_dec_ref(v_m_574_);
return v_res_576_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4___redArg(lean_object* v_keys_577_, lean_object* v_vals_578_, lean_object* v_i_579_, lean_object* v_k_580_){
_start:
{
lean_object* v___x_581_; uint8_t v___x_582_; 
v___x_581_ = lean_array_get_size(v_keys_577_);
v___x_582_ = lean_nat_dec_lt(v_i_579_, v___x_581_);
if (v___x_582_ == 0)
{
lean_object* v___x_583_; 
lean_dec(v_i_579_);
v___x_583_ = lean_box(0);
return v___x_583_;
}
else
{
lean_object* v_k_x27_584_; uint8_t v___x_585_; 
v_k_x27_584_ = lean_array_fget_borrowed(v_keys_577_, v_i_579_);
v___x_585_ = lean_name_eq(v_k_580_, v_k_x27_584_);
if (v___x_585_ == 0)
{
lean_object* v___x_586_; lean_object* v___x_587_; 
v___x_586_ = lean_unsigned_to_nat(1u);
v___x_587_ = lean_nat_add(v_i_579_, v___x_586_);
lean_dec(v_i_579_);
v_i_579_ = v___x_587_;
goto _start;
}
else
{
lean_object* v___x_589_; lean_object* v___x_590_; 
v___x_589_ = lean_array_fget_borrowed(v_vals_578_, v_i_579_);
lean_dec(v_i_579_);
lean_inc(v___x_589_);
v___x_590_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_590_, 0, v___x_589_);
return v___x_590_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4___redArg___boxed(lean_object* v_keys_591_, lean_object* v_vals_592_, lean_object* v_i_593_, lean_object* v_k_594_){
_start:
{
lean_object* v_res_595_; 
v_res_595_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4___redArg(v_keys_591_, v_vals_592_, v_i_593_, v_k_594_);
lean_dec(v_k_594_);
lean_dec_ref(v_vals_592_);
lean_dec_ref(v_keys_591_);
return v_res_595_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1___redArg(lean_object* v_x_596_, size_t v_x_597_, lean_object* v_x_598_){
_start:
{
if (lean_ptr_tag(v_x_596_) == 0)
{
lean_object* v_es_599_; lean_object* v___x_600_; size_t v___x_601_; size_t v___x_602_; lean_object* v_j_603_; lean_object* v___x_604_; 
v_es_599_ = lean_ctor_get(v_x_596_, 0);
v___x_600_ = lean_box(2);
v___x_601_ = ((size_t)31ULL);
v___x_602_ = lean_usize_land(v_x_597_, v___x_601_);
v_j_603_ = lean_usize_to_nat(v___x_602_);
v___x_604_ = lean_array_get_borrowed(v___x_600_, v_es_599_, v_j_603_);
lean_dec(v_j_603_);
switch(lean_obj_tag(v___x_604_))
{
case 0:
{
lean_object* v_key_605_; lean_object* v_val_606_; uint8_t v___x_607_; 
v_key_605_ = lean_ctor_get(v___x_604_, 0);
v_val_606_ = lean_ctor_get(v___x_604_, 1);
v___x_607_ = lean_name_eq(v_x_598_, v_key_605_);
if (v___x_607_ == 0)
{
lean_object* v___x_608_; 
v___x_608_ = lean_box(0);
return v___x_608_;
}
else
{
lean_object* v___x_609_; 
lean_inc(v_val_606_);
v___x_609_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_609_, 0, v_val_606_);
return v___x_609_;
}
}
case 1:
{
lean_object* v_node_610_; size_t v___x_611_; size_t v___x_612_; 
v_node_610_ = lean_ctor_get(v___x_604_, 0);
v___x_611_ = ((size_t)5ULL);
v___x_612_ = lean_usize_shift_right(v_x_597_, v___x_611_);
v_x_596_ = v_node_610_;
v_x_597_ = v___x_612_;
goto _start;
}
default: 
{
lean_object* v___x_614_; 
v___x_614_ = lean_box(0);
return v___x_614_;
}
}
}
else
{
lean_object* v_ks_615_; lean_object* v_vs_616_; lean_object* v___x_617_; lean_object* v___x_618_; 
v_ks_615_ = lean_ctor_get(v_x_596_, 0);
v_vs_616_ = lean_ctor_get(v_x_596_, 1);
v___x_617_ = lean_unsigned_to_nat(0u);
v___x_618_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4___redArg(v_ks_615_, v_vs_616_, v___x_617_, v_x_598_);
return v___x_618_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_x_619_, lean_object* v_x_620_, lean_object* v_x_621_){
_start:
{
size_t v_x_1520__boxed_622_; lean_object* v_res_623_; 
v_x_1520__boxed_622_ = lean_unbox_usize(v_x_620_);
lean_dec(v_x_620_);
v_res_623_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1___redArg(v_x_619_, v_x_1520__boxed_622_, v_x_621_);
lean_dec(v_x_621_);
lean_dec_ref(v_x_619_);
return v_res_623_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0___redArg(lean_object* v_x_624_, lean_object* v_x_625_){
_start:
{
uint64_t v___y_627_; 
if (lean_obj_tag(v_x_625_) == 0)
{
uint64_t v___x_630_; 
v___x_630_ = 1723ULL;
v___y_627_ = v___x_630_;
goto v___jp_626_;
}
else
{
uint64_t v_hash_631_; 
v_hash_631_ = lean_ctor_get_uint64(v_x_625_, sizeof(void*)*2);
v___y_627_ = v_hash_631_;
goto v___jp_626_;
}
v___jp_626_:
{
size_t v___x_628_; lean_object* v___x_629_; 
v___x_628_ = lean_uint64_to_usize(v___y_627_);
v___x_629_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1___redArg(v_x_624_, v___x_628_, v_x_625_);
return v___x_629_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0___redArg___boxed(lean_object* v_x_632_, lean_object* v_x_633_){
_start:
{
lean_object* v_res_634_; 
v_res_634_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0___redArg(v_x_632_, v_x_633_);
lean_dec(v_x_633_);
lean_dec_ref(v_x_632_);
return v_res_634_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0___redArg(lean_object* v_x_635_, lean_object* v_x_636_){
_start:
{
uint8_t v_stage_u2081_637_; 
v_stage_u2081_637_ = lean_ctor_get_uint8(v_x_635_, sizeof(void*)*2);
if (v_stage_u2081_637_ == 0)
{
lean_object* v_map_u2081_638_; lean_object* v_map_u2082_639_; lean_object* v___x_640_; 
v_map_u2081_638_ = lean_ctor_get(v_x_635_, 0);
v_map_u2082_639_ = lean_ctor_get(v_x_635_, 1);
v___x_640_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0___redArg(v_map_u2082_639_, v_x_636_);
if (!lean_is_scalar(v___x_640_))
{
return v___x_640_;
}
else
{
lean_object* v___x_641_; 
v___x_641_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1___redArg(v_map_u2081_638_, v_x_636_);
return v___x_641_;
}
}
else
{
lean_object* v_map_u2081_642_; lean_object* v___x_643_; 
v_map_u2081_642_ = lean_ctor_get(v_x_635_, 0);
v___x_643_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1___redArg(v_map_u2081_642_, v_x_636_);
return v___x_643_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0___redArg___boxed(lean_object* v_x_644_, lean_object* v_x_645_){
_start:
{
lean_object* v_res_646_; 
v_res_646_ = l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0___redArg(v_x_644_, v_x_645_);
lean_dec(v_x_645_);
lean_dec_ref(v_x_644_);
return v_res_646_;
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_addAliasEntry_spec__2(lean_object* v_a_647_, lean_object* v_x_648_){
_start:
{
if (!lean_is_scalar(v_x_648_))
{
lean_object* v_head_650_; lean_object* v_tail_651_; uint8_t v___x_652_; 
v_head_650_ = lean_ctor_get(v_x_648_, 0);
v_tail_651_ = lean_ctor_get(v_x_648_, 1);
v___x_652_ = lean_name_eq(v_a_647_, v_head_650_);
if (v___x_652_ == 0)
{
v_x_648_ = v_tail_651_;
goto _start;
}
else
{
return v___x_652_;
}
}
else
{
uint8_t v___x_649_; 
v___x_649_ = 0;
return v___x_649_;
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_addAliasEntry_spec__2___boxed(lean_object* v_a_654_, lean_object* v_x_655_){
_start:
{
uint8_t v_res_656_; lean_object* v_r_657_; 
v_res_656_ = l_List_elem___at___00Lean_addAliasEntry_spec__2(v_a_654_, v_x_655_);
lean_dec(v_x_655_);
lean_dec(v_a_654_);
v_r_657_ = lean_box(v_res_656_);
return v_r_657_;
}
}
LEAN_EXPORT lean_object* l_Lean_addAliasEntry(lean_object* v_s_658_, lean_object* v_e_659_){
_start:
{
lean_object* v_fst_660_; lean_object* v_snd_661_; lean_object* v___x_663_; uint8_t v_isShared_664_; uint8_t v_isSharedCheck_677_; 
v_fst_660_ = lean_ctor_get(v_e_659_, 0);
v_snd_661_ = lean_ctor_get(v_e_659_, 1);
v_isSharedCheck_677_ = !lean_is_exclusive(v_e_659_);
if (v_isSharedCheck_677_ == 0)
{
v___x_663_ = v_e_659_;
v_isShared_664_ = v_isSharedCheck_677_;
goto v_resetjp_662_;
}
else
{
lean_inc(v_snd_661_);
lean_inc(v_fst_660_);
lean_dec(v_e_659_);
v___x_663_ = lean_box(0);
v_isShared_664_ = v_isSharedCheck_677_;
goto v_resetjp_662_;
}
v_resetjp_662_:
{
lean_object* v___x_665_; 
v___x_665_ = l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0___redArg(v_s_658_, v_fst_660_);
if (!lean_is_scalar(v___x_665_))
{
lean_object* v_val_671_; uint8_t v___x_672_; 
v_val_671_ = lean_ctor_get(v___x_665_, 0);
lean_inc(v_val_671_);
lean_dec_ref_known(v___x_665_, 1);
v___x_672_ = l_List_elem___at___00Lean_addAliasEntry_spec__2(v_snd_661_, v_val_671_);
if (v___x_672_ == 0)
{
lean_object* v___x_674_; 
if (v_isShared_664_ == 0)
{
lean_ctor_set_tag(v___x_663_, 1);
lean_ctor_set(v___x_663_, 1, v_val_671_);
lean_ctor_set(v___x_663_, 0, v_snd_661_);
v___x_674_ = v___x_663_;
goto v_reusejp_673_;
}
else
{
lean_object* v_reuseFailAlloc_676_; 
v_reuseFailAlloc_676_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_676_, 0, v_snd_661_);
lean_ctor_set(v_reuseFailAlloc_676_, 1, v_val_671_);
v___x_674_ = v_reuseFailAlloc_676_;
goto v_reusejp_673_;
}
v_reusejp_673_:
{
lean_object* v___x_675_; 
v___x_675_ = l_Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1___redArg(v_s_658_, v_fst_660_, v___x_674_);
return v___x_675_;
}
}
else
{
lean_dec(v_val_671_);
lean_del_object(v___x_663_);
lean_dec(v_snd_661_);
lean_dec(v_fst_660_);
return v_s_658_;
}
}
else
{
lean_object* v___x_666_; lean_object* v___x_668_; 
v___x_666_ = lean_box(0);
if (v_isShared_664_ == 0)
{
lean_ctor_set_tag(v___x_663_, 1);
lean_ctor_set(v___x_663_, 1, v___x_666_);
lean_ctor_set(v___x_663_, 0, v_snd_661_);
v___x_668_ = v___x_663_;
goto v_reusejp_667_;
}
else
{
lean_object* v_reuseFailAlloc_670_; 
v_reuseFailAlloc_670_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_670_, 0, v_snd_661_);
lean_ctor_set(v_reuseFailAlloc_670_, 1, v___x_666_);
v___x_668_ = v_reuseFailAlloc_670_;
goto v_reusejp_667_;
}
v_reusejp_667_:
{
lean_object* v___x_669_; 
v___x_669_ = l_Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1___redArg(v_s_658_, v_fst_660_, v___x_668_);
return v___x_669_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0(lean_object* v_00_u03b2_678_, lean_object* v_x_679_, lean_object* v_x_680_){
_start:
{
lean_object* v___x_681_; 
v___x_681_ = l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0___redArg(v_x_679_, v_x_680_);
return v___x_681_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0___boxed(lean_object* v_00_u03b2_682_, lean_object* v_x_683_, lean_object* v_x_684_){
_start:
{
lean_object* v_res_685_; 
v_res_685_ = l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0(v_00_u03b2_682_, v_x_683_, v_x_684_);
lean_dec(v_x_684_);
lean_dec_ref(v_x_683_);
return v_res_685_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1(lean_object* v_00_u03b2_686_, lean_object* v_x_687_, lean_object* v_x_688_, lean_object* v_x_689_){
_start:
{
lean_object* v___x_690_; 
v___x_690_ = l_Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1___redArg(v_x_687_, v_x_688_, v_x_689_);
return v___x_690_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0(lean_object* v_00_u03b2_691_, lean_object* v_x_692_, lean_object* v_x_693_){
_start:
{
lean_object* v___x_694_; 
v___x_694_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0___redArg(v_x_692_, v_x_693_);
return v___x_694_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0___boxed(lean_object* v_00_u03b2_695_, lean_object* v_x_696_, lean_object* v_x_697_){
_start:
{
lean_object* v_res_698_; 
v_res_698_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0(v_00_u03b2_695_, v_x_696_, v_x_697_);
lean_dec(v_x_697_);
lean_dec_ref(v_x_696_);
return v_res_698_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1(lean_object* v_00_u03b2_699_, lean_object* v_m_700_, lean_object* v_a_701_){
_start:
{
lean_object* v___x_702_; 
v___x_702_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1___redArg(v_m_700_, v_a_701_);
return v___x_702_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1___boxed(lean_object* v_00_u03b2_703_, lean_object* v_m_704_, lean_object* v_a_705_){
_start:
{
lean_object* v_res_706_; 
v_res_706_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1(v_00_u03b2_703_, v_m_704_, v_a_705_);
lean_dec(v_a_705_);
lean_dec_ref(v_m_704_);
return v_res_706_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3(lean_object* v_00_u03b2_707_, lean_object* v_x_708_, lean_object* v_x_709_, lean_object* v_x_710_){
_start:
{
lean_object* v___x_711_; 
v___x_711_ = l_Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3___redArg(v_x_708_, v_x_709_, v_x_710_);
return v___x_711_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4(lean_object* v_00_u03b2_712_, lean_object* v_m_713_, lean_object* v_a_714_, lean_object* v_b_715_){
_start:
{
lean_object* v___x_716_; 
v___x_716_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4___redArg(v_m_713_, v_a_714_, v_b_715_);
return v___x_716_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_717_, lean_object* v_x_718_, size_t v_x_719_, lean_object* v_x_720_){
_start:
{
lean_object* v___x_721_; 
v___x_721_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1___redArg(v_x_718_, v_x_719_, v_x_720_);
return v___x_721_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_722_, lean_object* v_x_723_, lean_object* v_x_724_, lean_object* v_x_725_){
_start:
{
size_t v_x_1685__boxed_726_; lean_object* v_res_727_; 
v_x_1685__boxed_726_ = lean_unbox_usize(v_x_724_);
lean_dec(v_x_724_);
v_res_727_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1(v_00_u03b2_722_, v_x_723_, v_x_1685__boxed_726_, v_x_725_);
lean_dec(v_x_725_);
lean_dec_ref(v_x_723_);
return v_res_727_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_728_, lean_object* v_a_729_, lean_object* v_x_730_){
_start:
{
lean_object* v___x_731_; 
v___x_731_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3___redArg(v_a_729_, v_x_730_);
return v___x_731_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b2_732_, lean_object* v_a_733_, lean_object* v_x_734_){
_start:
{
lean_object* v_res_735_; 
v_res_735_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__1_spec__3(v_00_u03b2_732_, v_a_733_, v_x_734_);
lean_dec(v_x_734_);
lean_dec(v_a_733_);
return v_res_735_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6(lean_object* v_00_u03b2_736_, lean_object* v_x_737_, size_t v_x_738_, size_t v_x_739_, lean_object* v_x_740_, lean_object* v_x_741_){
_start:
{
lean_object* v___x_742_; 
v___x_742_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___redArg(v_x_737_, v_x_738_, v_x_739_, v_x_740_, v_x_741_);
return v___x_742_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6___boxed(lean_object* v_00_u03b2_743_, lean_object* v_x_744_, lean_object* v_x_745_, lean_object* v_x_746_, lean_object* v_x_747_, lean_object* v_x_748_){
_start:
{
size_t v_x_1701__boxed_749_; size_t v_x_1702__boxed_750_; lean_object* v_res_751_; 
v_x_1701__boxed_749_ = lean_unbox_usize(v_x_745_);
lean_dec(v_x_745_);
v_x_1702__boxed_750_ = lean_unbox_usize(v_x_746_);
lean_dec(v_x_746_);
v_res_751_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6(v_00_u03b2_743_, v_x_744_, v_x_1701__boxed_749_, v_x_1702__boxed_750_, v_x_747_, v_x_748_);
return v_res_751_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8(lean_object* v_00_u03b2_752_, lean_object* v_a_753_, lean_object* v_x_754_){
_start:
{
uint8_t v___x_755_; 
v___x_755_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8___redArg(v_a_753_, v_x_754_);
return v___x_755_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8___boxed(lean_object* v_00_u03b2_756_, lean_object* v_a_757_, lean_object* v_x_758_){
_start:
{
uint8_t v_res_759_; lean_object* v_r_760_; 
v_res_759_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__8(v_00_u03b2_756_, v_a_757_, v_x_758_);
lean_dec(v_x_758_);
lean_dec(v_a_757_);
v_r_760_ = lean_box(v_res_759_);
return v_r_760_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9(lean_object* v_00_u03b2_761_, lean_object* v_data_762_){
_start:
{
lean_object* v___x_763_; 
v___x_763_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9___redArg(v_data_762_);
return v___x_763_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__10(lean_object* v_00_u03b2_764_, lean_object* v_a_765_, lean_object* v_b_766_, lean_object* v_x_767_){
_start:
{
lean_object* v___x_768_; 
v___x_768_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__10___redArg(v_a_765_, v_b_766_, v_x_767_);
return v___x_768_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4(lean_object* v_00_u03b2_769_, lean_object* v_keys_770_, lean_object* v_vals_771_, lean_object* v_heq_772_, lean_object* v_i_773_, lean_object* v_k_774_){
_start:
{
lean_object* v___x_775_; 
v___x_775_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4___redArg(v_keys_770_, v_vals_771_, v_i_773_, v_k_774_);
return v___x_775_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4___boxed(lean_object* v_00_u03b2_776_, lean_object* v_keys_777_, lean_object* v_vals_778_, lean_object* v_heq_779_, lean_object* v_i_780_, lean_object* v_k_781_){
_start:
{
lean_object* v_res_782_; 
v_res_782_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0_spec__0_spec__1_spec__4(v_00_u03b2_776_, v_keys_777_, v_vals_778_, v_heq_779_, v_i_780_, v_k_781_);
lean_dec(v_k_781_);
lean_dec_ref(v_vals_778_);
lean_dec_ref(v_keys_777_);
return v_res_782_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__9(lean_object* v_00_u03b2_783_, lean_object* v_n_784_, lean_object* v_k_785_, lean_object* v_v_786_){
_start:
{
lean_object* v___x_787_; 
v___x_787_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__9___redArg(v_n_784_, v_k_785_, v_v_786_);
return v___x_787_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10(lean_object* v_00_u03b2_788_, size_t v_depth_789_, lean_object* v_keys_790_, lean_object* v_vals_791_, lean_object* v_heq_792_, lean_object* v_i_793_, lean_object* v_entries_794_){
_start:
{
lean_object* v___x_795_; 
v___x_795_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10___redArg(v_depth_789_, v_keys_790_, v_vals_791_, v_i_793_, v_entries_794_);
return v___x_795_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10___boxed(lean_object* v_00_u03b2_796_, lean_object* v_depth_797_, lean_object* v_keys_798_, lean_object* v_vals_799_, lean_object* v_heq_800_, lean_object* v_i_801_, lean_object* v_entries_802_){
_start:
{
size_t v_depth_boxed_803_; lean_object* v_res_804_; 
v_depth_boxed_803_ = lean_unbox_usize(v_depth_797_);
lean_dec(v_depth_797_);
v_res_804_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__10(v_00_u03b2_796_, v_depth_boxed_803_, v_keys_798_, v_vals_799_, v_heq_800_, v_i_801_, v_entries_802_);
lean_dec_ref(v_vals_799_);
lean_dec_ref(v_keys_798_);
return v_res_804_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14(lean_object* v_00_u03b2_805_, lean_object* v_i_806_, lean_object* v_source_807_, lean_object* v_target_808_){
_start:
{
lean_object* v___x_809_; 
v___x_809_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14___redArg(v_i_806_, v_source_807_, v_target_808_);
return v___x_809_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__9_spec__11(lean_object* v_00_u03b2_810_, lean_object* v_x_811_, lean_object* v_x_812_, lean_object* v_x_813_, lean_object* v_x_814_){
_start:
{
lean_object* v___x_815_; 
v___x_815_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__3_spec__6_spec__9_spec__11___redArg(v_x_811_, v_x_812_, v_x_813_, v_x_814_);
return v___x_815_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14_spec__16(lean_object* v_00_u03b2_816_, lean_object* v_x_817_, lean_object* v_x_818_){
_start:
{
lean_object* v___x_819_; 
v___x_819_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_SMap_insert___at___00Lean_addAliasEntry_spec__1_spec__4_spec__9_spec__14_spec__16___redArg(v_x_817_, v_x_818_);
return v___x_819_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_switch___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__1___redArg(lean_object* v_m_820_){
_start:
{
uint8_t v_stage_u2081_821_; 
v_stage_u2081_821_ = lean_ctor_get_uint8(v_m_820_, sizeof(void*)*2);
if (v_stage_u2081_821_ == 0)
{
return v_m_820_;
}
else
{
lean_object* v_map_u2081_822_; lean_object* v_map_u2082_823_; lean_object* v___x_825_; uint8_t v_isShared_826_; uint8_t v_isSharedCheck_831_; 
v_map_u2081_822_ = lean_ctor_get(v_m_820_, 0);
v_map_u2082_823_ = lean_ctor_get(v_m_820_, 1);
v_isSharedCheck_831_ = !lean_is_exclusive(v_m_820_);
if (v_isSharedCheck_831_ == 0)
{
v___x_825_ = v_m_820_;
v_isShared_826_ = v_isSharedCheck_831_;
goto v_resetjp_824_;
}
else
{
lean_inc(v_map_u2082_823_);
lean_inc(v_map_u2081_822_);
lean_dec(v_m_820_);
v___x_825_ = lean_box(0);
v_isShared_826_ = v_isSharedCheck_831_;
goto v_resetjp_824_;
}
v_resetjp_824_:
{
uint8_t v___x_827_; lean_object* v___x_829_; 
v___x_827_ = 0;
if (v_isShared_826_ == 0)
{
v___x_829_ = v___x_825_;
goto v_reusejp_828_;
}
else
{
lean_object* v_reuseFailAlloc_830_; 
v_reuseFailAlloc_830_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_830_, 0, v_map_u2081_822_);
lean_ctor_set(v_reuseFailAlloc_830_, 1, v_map_u2082_823_);
v___x_829_ = v_reuseFailAlloc_830_;
goto v_reusejp_828_;
}
v_reusejp_828_:
{
lean_ctor_set_uint8(v___x_829_, sizeof(void*)*2, v___x_827_);
return v___x_829_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_switch___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__1(lean_object* v_00_u03b2_832_, lean_object* v_m_833_){
_start:
{
lean_object* v___x_834_; 
v___x_834_ = l_Lean_SMap_switch___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__1___redArg(v_m_833_);
return v___x_834_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn___lam__0_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(lean_object* v_es_835_){
_start:
{
lean_object* v___x_836_; 
v___x_836_ = lean_array_mk(v_es_835_);
return v___x_836_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_as_837_, size_t v_i_838_, size_t v_stop_839_, lean_object* v_b_840_){
_start:
{
uint8_t v___x_841_; 
v___x_841_ = lean_usize_dec_eq(v_i_838_, v_stop_839_);
if (v___x_841_ == 0)
{
lean_object* v___x_842_; lean_object* v___x_843_; size_t v___x_844_; size_t v___x_845_; 
v___x_842_ = lean_array_uget_borrowed(v_as_837_, v_i_838_);
lean_inc(v___x_842_);
v___x_843_ = l_Lean_addAliasEntry(v_b_840_, v___x_842_);
v___x_844_ = ((size_t)1ULL);
v___x_845_ = lean_usize_add(v_i_838_, v___x_844_);
v_i_838_ = v___x_845_;
v_b_840_ = v___x_843_;
goto _start;
}
else
{
return v_b_840_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_as_847_, lean_object* v_i_848_, lean_object* v_stop_849_, lean_object* v_b_850_){
_start:
{
size_t v_i_boxed_851_; size_t v_stop_boxed_852_; lean_object* v_res_853_; 
v_i_boxed_851_ = lean_unbox_usize(v_i_848_);
lean_dec(v_i_848_);
v_stop_boxed_852_ = lean_unbox_usize(v_stop_849_);
lean_dec(v_stop_849_);
v_res_853_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__0(v_as_847_, v_i_boxed_851_, v_stop_boxed_852_, v_b_850_);
lean_dec_ref(v_as_847_);
return v_res_853_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__1(lean_object* v_as_854_, size_t v_i_855_, size_t v_stop_856_, lean_object* v_b_857_){
_start:
{
lean_object* v___y_859_; uint8_t v___x_863_; 
v___x_863_ = lean_usize_dec_eq(v_i_855_, v_stop_856_);
if (v___x_863_ == 0)
{
lean_object* v___x_864_; lean_object* v___x_865_; lean_object* v___x_866_; uint8_t v___x_867_; 
v___x_864_ = lean_array_uget_borrowed(v_as_854_, v_i_855_);
v___x_865_ = lean_unsigned_to_nat(0u);
v___x_866_ = lean_array_get_size(v___x_864_);
v___x_867_ = lean_nat_dec_lt(v___x_865_, v___x_866_);
if (v___x_867_ == 0)
{
v___y_859_ = v_b_857_;
goto v___jp_858_;
}
else
{
size_t v___x_868_; size_t v___x_869_; lean_object* v___x_870_; 
v___x_868_ = ((size_t)0ULL);
v___x_869_ = lean_usize_of_nat(v___x_866_);
v___x_870_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__0(v___x_864_, v___x_868_, v___x_869_, v_b_857_);
v___y_859_ = v___x_870_;
goto v___jp_858_;
}
}
else
{
return v_b_857_;
}
v___jp_858_:
{
size_t v___x_860_; size_t v___x_861_; 
v___x_860_ = ((size_t)1ULL);
v___x_861_ = lean_usize_add(v_i_855_, v___x_860_);
v_i_855_ = v___x_861_;
v_b_857_ = v___y_859_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__1___boxed(lean_object* v_as_871_, lean_object* v_i_872_, lean_object* v_stop_873_, lean_object* v_b_874_){
_start:
{
size_t v_i_boxed_875_; size_t v_stop_boxed_876_; lean_object* v_res_877_; 
v_i_boxed_875_ = lean_unbox_usize(v_i_872_);
lean_dec(v_i_872_);
v_stop_boxed_876_ = lean_unbox_usize(v_stop_873_);
lean_dec(v_stop_873_);
v_res_877_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__1(v_as_871_, v_i_boxed_875_, v_stop_boxed_876_, v_b_874_);
lean_dec_ref(v_as_871_);
return v_res_877_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0(lean_object* v_initState_878_, lean_object* v_as_879_){
_start:
{
lean_object* v___x_880_; lean_object* v___x_881_; uint8_t v___x_882_; 
v___x_880_ = lean_unsigned_to_nat(0u);
v___x_881_ = lean_array_get_size(v_as_879_);
v___x_882_ = lean_nat_dec_lt(v___x_880_, v___x_881_);
if (v___x_882_ == 0)
{
return v_initState_878_;
}
else
{
size_t v___x_883_; size_t v___x_884_; lean_object* v___x_885_; 
v___x_883_ = ((size_t)0ULL);
v___x_884_ = lean_usize_of_nat(v___x_881_);
v___x_885_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0_spec__1(v_as_879_, v___x_883_, v___x_884_, v_initState_878_);
return v___x_885_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0___boxed(lean_object* v_initState_886_, lean_object* v_as_887_){
_start:
{
lean_object* v_res_888_; 
v_res_888_ = l_Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0(v_initState_886_, v_as_887_);
lean_dec_ref(v_as_887_);
return v_res_888_;
}
}
static lean_object* _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__0_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; 
v___x_889_ = lean_box(0);
v___x_890_ = lean_unsigned_to_nat(16u);
v___x_891_ = lean_mk_array(v___x_890_, v___x_889_);
return v___x_891_;
}
}
static lean_object* _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; 
v___x_892_ = lean_obj_once(&l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__0_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_, &l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__0_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__once, _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__0_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_);
v___x_893_ = lean_unsigned_to_nat(0u);
v___x_894_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_894_, 0, v___x_893_);
lean_ctor_set(v___x_894_, 1, v___x_892_);
return v___x_894_;
}
}
static lean_object* _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__2_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_895_; 
v___x_895_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_895_;
}
}
static lean_object* _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__3_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_896_; lean_object* v___x_897_; 
v___x_896_ = lean_obj_once(&l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__2_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_, &l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__2_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__once, _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__2_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_);
v___x_897_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_897_, 0, v___x_896_);
return v___x_897_;
}
}
static lean_object* _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__4_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_898_; lean_object* v___x_899_; uint8_t v___x_900_; lean_object* v___x_901_; 
v___x_898_ = lean_obj_once(&l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__3_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_, &l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__3_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__once, _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__3_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_);
v___x_899_ = lean_obj_once(&l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_, &l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__once, _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_);
v___x_900_ = 1;
v___x_901_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_901_, 0, v___x_899_);
lean_ctor_set(v___x_901_, 1, v___x_898_);
lean_ctor_set_uint8(v___x_901_, sizeof(void*)*2, v___x_900_);
return v___x_901_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn___lam__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(lean_object* v_es_902_){
_start:
{
lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; 
v___x_903_ = lean_obj_once(&l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__4_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_, &l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__4_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__once, _init_l___private_Lean_ResolveName_0__Lean_initFn___lam__1___closed__4_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_);
v___x_904_ = l_Lean_mkStateFromImportedEntries___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__0(v___x_903_, v_es_902_);
v___x_905_ = l_Lean_SMap_switch___at___00__private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2__spec__1___redArg(v___x_904_);
return v___x_905_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn___lam__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2____boxed(lean_object* v_es_906_){
_start:
{
lean_object* v_res_907_; 
v_res_907_ = l___private_Lean_ResolveName_0__Lean_initFn___lam__1_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(v_es_906_);
lean_dec_ref(v_es_906_);
return v_res_907_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_924_; lean_object* v___x_925_; 
v___x_924_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_initFn___closed__5_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_));
v___x_925_ = l_Lean_registerSimplePersistentEnvExtension___redArg(v___x_924_);
return v___x_925_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2____boxed(lean_object* v_a_926_){
_start:
{
lean_object* v_res_927_; 
v_res_927_ = l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_();
return v_res_927_;
}
}
LEAN_EXPORT lean_object* l_Lean_addAlias___lam__0(lean_object* v_addEntryFn_928_, lean_object* v___x_929_, lean_object* v_s_930_){
_start:
{
lean_object* v_importedEntries_931_; lean_object* v_state_932_; lean_object* v___x_934_; uint8_t v_isShared_935_; uint8_t v_isSharedCheck_940_; 
v_importedEntries_931_ = lean_ctor_get(v_s_930_, 0);
v_state_932_ = lean_ctor_get(v_s_930_, 1);
v_isSharedCheck_940_ = !lean_is_exclusive(v_s_930_);
if (v_isSharedCheck_940_ == 0)
{
v___x_934_ = v_s_930_;
v_isShared_935_ = v_isSharedCheck_940_;
goto v_resetjp_933_;
}
else
{
lean_inc(v_state_932_);
lean_inc(v_importedEntries_931_);
lean_dec(v_s_930_);
v___x_934_ = lean_box(0);
v_isShared_935_ = v_isSharedCheck_940_;
goto v_resetjp_933_;
}
v_resetjp_933_:
{
lean_object* v_state_936_; lean_object* v___x_938_; 
v_state_936_ = lean_apply_2(v_addEntryFn_928_, v_state_932_, v___x_929_);
if (v_isShared_935_ == 0)
{
lean_ctor_set(v___x_934_, 1, v_state_936_);
v___x_938_ = v___x_934_;
goto v_reusejp_937_;
}
else
{
lean_object* v_reuseFailAlloc_939_; 
v_reuseFailAlloc_939_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_939_, 0, v_importedEntries_931_);
lean_ctor_set(v_reuseFailAlloc_939_, 1, v_state_936_);
v___x_938_ = v_reuseFailAlloc_939_;
goto v_reusejp_937_;
}
v_reusejp_937_:
{
return v___x_938_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addAlias(lean_object* v_env_941_, lean_object* v_a_942_, lean_object* v_e_943_){
_start:
{
lean_object* v___x_944_; lean_object* v_toEnvExtension_945_; lean_object* v_addEntryFn_946_; lean_object* v_asyncMode_947_; uint8_t v_logWrites_948_; lean_object* v___x_949_; lean_object* v___f_950_; lean_object* v___x_951_; uint8_t v___x_952_; 
v___x_944_ = l_Lean_aliasExtension;
v_toEnvExtension_945_ = lean_ctor_get(v___x_944_, 0);
v_addEntryFn_946_ = lean_ctor_get(v___x_944_, 3);
v_asyncMode_947_ = lean_ctor_get(v_toEnvExtension_945_, 2);
v_logWrites_948_ = lean_ctor_get_uint8(v_toEnvExtension_945_, sizeof(void*)*6);
v___x_949_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_949_, 0, v_a_942_);
lean_ctor_set(v___x_949_, 1, v_e_943_);
lean_inc(v_addEntryFn_946_);
v___f_950_ = lean_alloc_closure((void*)(l_Lean_addAlias___lam__0), 3, 2);
lean_closure_set(v___f_950_, 0, v_addEntryFn_946_);
lean_closure_set(v___f_950_, 1, v___x_949_);
v___x_951_ = lean_box(0);
v___x_952_ = 1;
if (v_logWrites_948_ == 0)
{
lean_object* v___x_953_; 
lean_inc_ref(v_toEnvExtension_945_);
v___x_953_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_945_, v_env_941_, v___f_950_, v_asyncMode_947_, v___x_951_, v___x_952_);
return v___x_953_;
}
else
{
lean_object* v___x_954_; lean_object* v___x_955_; 
lean_inc_ref_n(v_toEnvExtension_945_, 2);
v___x_954_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_945_, v_env_941_);
lean_dec_ref(v_env_941_);
v___x_955_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_945_, v___x_954_, v___f_950_, v_asyncMode_947_, v___x_951_, v___x_952_);
return v___x_955_;
}
}
}
static lean_object* _init_l_Lean_getAliasState___closed__0(void){
_start:
{
lean_object* v___x_956_; 
v___x_956_ = l_Lean_SMap_instInhabited___redArg();
return v___x_956_;
}
}
static lean_object* _init_l_Lean_getAliasState___closed__1(void){
_start:
{
lean_object* v___x_957_; lean_object* v___x_958_; 
v___x_957_ = lean_obj_once(&l_Lean_getAliasState___closed__0, &l_Lean_getAliasState___closed__0_once, _init_l_Lean_getAliasState___closed__0);
v___x_958_ = lean_thunk_pure(v___x_957_);
return v___x_958_;
}
}
static lean_object* _init_l_Lean_getAliasState___closed__2(void){
_start:
{
lean_object* v___x_959_; lean_object* v___x_960_; lean_object* v___x_961_; 
v___x_959_ = lean_obj_once(&l_Lean_getAliasState___closed__1, &l_Lean_getAliasState___closed__1_once, _init_l_Lean_getAliasState___closed__1);
v___x_960_ = lean_box(0);
v___x_961_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_961_, 0, v___x_960_);
lean_ctor_set(v___x_961_, 1, v___x_959_);
return v___x_961_;
}
}
static lean_object* _init_l_Lean_getAliasState___closed__3(void){
_start:
{
lean_object* v___x_962_; lean_object* v___x_963_; 
v___x_962_ = lean_obj_once(&l_Lean_getAliasState___closed__2, &l_Lean_getAliasState___closed__2_once, _init_l_Lean_getAliasState___closed__2);
v___x_963_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_962_);
return v___x_963_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAliasState(lean_object* v_env_964_){
_start:
{
lean_object* v___x_965_; lean_object* v_toEnvExtension_966_; lean_object* v_asyncMode_967_; lean_object* v___x_968_; uint8_t v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v_state_972_; lean_object* v_snd_973_; lean_object* v___x_974_; 
v___x_965_ = l_Lean_aliasExtension;
v_toEnvExtension_966_ = lean_ctor_get(v___x_965_, 0);
v_asyncMode_967_ = lean_ctor_get(v_toEnvExtension_966_, 2);
v___x_968_ = lean_box(0);
v___x_969_ = 0;
v___x_970_ = lean_obj_once(&l_Lean_getAliasState___closed__3, &l_Lean_getAliasState___closed__3_once, _init_l_Lean_getAliasState___closed__3);
v___x_971_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_970_, v_toEnvExtension_966_, v_env_964_, v_asyncMode_967_, v___x_968_, v___x_969_);
v_state_972_ = lean_ctor_get(v___x_971_, 1);
lean_inc(v_state_972_);
lean_dec(v___x_971_);
v_snd_973_ = lean_ctor_get(v_state_972_, 1);
lean_inc(v_snd_973_);
lean_dec(v_state_972_);
v___x_974_ = lean_thunk_get_own(v_snd_973_);
lean_dec(v_snd_973_);
return v___x_974_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAliasState___boxed(lean_object* v_env_975_){
_start:
{
lean_object* v_res_976_; 
v_res_976_ = l_Lean_getAliasState(v_env_975_);
lean_dec_ref(v_env_975_);
return v_res_976_;
}
}
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_getAliases_spec__0(lean_object* v_env_977_, uint8_t v_skipProtected_978_, lean_object* v_a_979_, lean_object* v_a_980_){
_start:
{
if (!lean_is_scalar(v_a_979_))
{
lean_object* v_head_982_; lean_object* v_tail_983_; lean_object* v___x_985_; uint8_t v_isShared_986_; uint8_t v_isSharedCheck_994_; 
v_head_982_ = lean_ctor_get(v_a_979_, 0);
v_tail_983_ = lean_ctor_get(v_a_979_, 1);
v_isSharedCheck_994_ = !lean_is_exclusive(v_a_979_);
if (v_isSharedCheck_994_ == 0)
{
v___x_985_ = v_a_979_;
v_isShared_986_ = v_isSharedCheck_994_;
goto v_resetjp_984_;
}
else
{
lean_inc(v_tail_983_);
lean_inc(v_head_982_);
lean_dec(v_a_979_);
v___x_985_ = lean_box(0);
v_isShared_986_ = v_isSharedCheck_994_;
goto v_resetjp_984_;
}
v_resetjp_984_:
{
uint8_t v___x_987_; 
lean_inc(v_head_982_);
v___x_987_ = l_Lean_isProtected(v_env_977_, v_head_982_);
if (v___x_987_ == 0)
{
if (v_skipProtected_978_ == 0)
{
lean_del_object(v___x_985_);
lean_dec(v_head_982_);
v_a_979_ = v_tail_983_;
goto _start;
}
else
{
lean_object* v___x_990_; 
if (v_isShared_986_ == 0)
{
lean_ctor_set(v___x_985_, 1, v_a_980_);
v___x_990_ = v___x_985_;
goto v_reusejp_989_;
}
else
{
lean_object* v_reuseFailAlloc_992_; 
v_reuseFailAlloc_992_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_992_, 0, v_head_982_);
lean_ctor_set(v_reuseFailAlloc_992_, 1, v_a_980_);
v___x_990_ = v_reuseFailAlloc_992_;
goto v_reusejp_989_;
}
v_reusejp_989_:
{
v_a_979_ = v_tail_983_;
v_a_980_ = v___x_990_;
goto _start;
}
}
}
else
{
lean_del_object(v___x_985_);
lean_dec(v_head_982_);
v_a_979_ = v_tail_983_;
goto _start;
}
}
}
else
{
lean_object* v___x_981_; 
v___x_981_ = l_List_reverse___redArg(v_a_980_);
return v___x_981_;
}
}
}
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_getAliases_spec__0___boxed(lean_object* v_env_995_, lean_object* v_skipProtected_996_, lean_object* v_a_997_, lean_object* v_a_998_){
_start:
{
uint8_t v_skipProtected_boxed_999_; lean_object* v_res_1000_; 
v_skipProtected_boxed_999_ = lean_unbox(v_skipProtected_996_);
v_res_1000_ = l_List_filterTR_loop___at___00Lean_getAliases_spec__0(v_env_995_, v_skipProtected_boxed_999_, v_a_997_, v_a_998_);
lean_dec_ref(v_env_995_);
return v_res_1000_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAliases(lean_object* v_env_1001_, lean_object* v_a_1002_, uint8_t v_skipProtected_1003_){
_start:
{
lean_object* v___x_1004_; lean_object* v_toEnvExtension_1005_; lean_object* v_asyncMode_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; uint8_t v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v_state_1012_; lean_object* v_snd_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; 
v___x_1004_ = l_Lean_aliasExtension;
v_toEnvExtension_1005_ = lean_ctor_get(v___x_1004_, 0);
v_asyncMode_1006_ = lean_ctor_get(v_toEnvExtension_1005_, 2);
v___x_1007_ = lean_box(0);
v___x_1008_ = lean_box(0);
v___x_1009_ = 0;
v___x_1010_ = lean_obj_once(&l_Lean_getAliasState___closed__3, &l_Lean_getAliasState___closed__3_once, _init_l_Lean_getAliasState___closed__3);
v___x_1011_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1010_, v_toEnvExtension_1005_, v_env_1001_, v_asyncMode_1006_, v___x_1007_, v___x_1009_);
v_state_1012_ = lean_ctor_get(v___x_1011_, 1);
lean_inc(v_state_1012_);
lean_dec(v___x_1011_);
v_snd_1013_ = lean_ctor_get(v_state_1012_, 1);
lean_inc(v_snd_1013_);
lean_dec(v_state_1012_);
v___x_1014_ = lean_thunk_get_own(v_snd_1013_);
lean_dec(v_snd_1013_);
v___x_1015_ = l_Lean_SMap_find_x3f___at___00Lean_addAliasEntry_spec__0___redArg(v___x_1014_, v_a_1002_);
lean_dec(v___x_1014_);
if (!lean_is_scalar(v___x_1015_))
{
if (v_skipProtected_1003_ == 0)
{
lean_object* v_val_1016_; 
v_val_1016_ = lean_ctor_get(v___x_1015_, 0);
lean_inc(v_val_1016_);
lean_dec_ref_known(v___x_1015_, 1);
return v_val_1016_;
}
else
{
lean_object* v_val_1017_; lean_object* v___x_1018_; 
v_val_1017_ = lean_ctor_get(v___x_1015_, 0);
lean_inc(v_val_1017_);
lean_dec_ref_known(v___x_1015_, 1);
v___x_1018_ = l_List_filterTR_loop___at___00Lean_getAliases_spec__0(v_env_1001_, v_skipProtected_1003_, v_val_1017_, v___x_1008_);
return v___x_1018_;
}
}
else
{
return v___x_1008_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getAliases___boxed(lean_object* v_env_1019_, lean_object* v_a_1020_, lean_object* v_skipProtected_1021_){
_start:
{
uint8_t v_skipProtected_boxed_1022_; lean_object* v_res_1023_; 
v_skipProtected_boxed_1022_ = lean_unbox(v_skipProtected_1021_);
v_res_1023_ = l_Lean_getAliases(v_env_1019_, v_a_1020_, v_skipProtected_boxed_1022_);
lean_dec(v_a_1020_);
lean_dec_ref(v_env_1019_);
return v_res_1023_;
}
}
LEAN_EXPORT lean_object* l_Lean_getRevAliases___lam__0(lean_object* v_e_1024_, lean_object* v_as_1025_, lean_object* v_a_1026_, lean_object* v_es_1027_){
_start:
{
uint8_t v___x_1028_; 
v___x_1028_ = l_List_elem___at___00Lean_addAliasEntry_spec__2(v_e_1024_, v_es_1027_);
if (v___x_1028_ == 0)
{
lean_dec(v_a_1026_);
return v_as_1025_;
}
else
{
lean_object* v___x_1029_; 
v___x_1029_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1029_, 0, v_a_1026_);
lean_ctor_set(v___x_1029_, 1, v_as_1025_);
return v___x_1029_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getRevAliases___lam__0___boxed(lean_object* v_e_1030_, lean_object* v_as_1031_, lean_object* v_a_1032_, lean_object* v_es_1033_){
_start:
{
lean_object* v_res_1034_; 
v_res_1034_ = l_Lean_getRevAliases___lam__0(v_e_1030_, v_as_1031_, v_a_1032_, v_es_1033_);
lean_dec(v_es_1033_);
lean_dec(v_e_1030_);
return v_res_1034_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6___redArg(lean_object* v_f_1035_, lean_object* v_keys_1036_, lean_object* v_vals_1037_, lean_object* v_i_1038_, lean_object* v_acc_1039_){
_start:
{
lean_object* v___x_1040_; uint8_t v___x_1041_; 
v___x_1040_ = lean_array_get_size(v_keys_1036_);
v___x_1041_ = lean_nat_dec_lt(v_i_1038_, v___x_1040_);
if (v___x_1041_ == 0)
{
lean_dec(v_i_1038_);
lean_dec(v_f_1035_);
return v_acc_1039_;
}
else
{
lean_object* v_k_1042_; lean_object* v_v_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; 
v_k_1042_ = lean_array_fget_borrowed(v_keys_1036_, v_i_1038_);
v_v_1043_ = lean_array_fget_borrowed(v_vals_1037_, v_i_1038_);
lean_inc(v_f_1035_);
lean_inc(v_v_1043_);
lean_inc(v_k_1042_);
v___x_1044_ = lean_apply_3(v_f_1035_, v_acc_1039_, v_k_1042_, v_v_1043_);
v___x_1045_ = lean_unsigned_to_nat(1u);
v___x_1046_ = lean_nat_add(v_i_1038_, v___x_1045_);
lean_dec(v_i_1038_);
v_i_1038_ = v___x_1046_;
v_acc_1039_ = v___x_1044_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6___redArg___boxed(lean_object* v_f_1048_, lean_object* v_keys_1049_, lean_object* v_vals_1050_, lean_object* v_i_1051_, lean_object* v_acc_1052_){
_start:
{
lean_object* v_res_1053_; 
v_res_1053_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6___redArg(v_f_1048_, v_keys_1049_, v_vals_1050_, v_i_1051_, v_acc_1052_);
lean_dec_ref(v_vals_1050_);
lean_dec_ref(v_keys_1049_);
return v_res_1053_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5___redArg(lean_object* v_f_1054_, lean_object* v_as_1055_, size_t v_i_1056_, size_t v_stop_1057_, lean_object* v_b_1058_){
_start:
{
lean_object* v___y_1060_; uint8_t v___x_1064_; 
v___x_1064_ = lean_usize_dec_eq(v_i_1056_, v_stop_1057_);
if (v___x_1064_ == 0)
{
lean_object* v___x_1065_; 
v___x_1065_ = lean_array_uget_borrowed(v_as_1055_, v_i_1056_);
switch(lean_obj_tag(v___x_1065_))
{
case 0:
{
lean_object* v_key_1066_; lean_object* v_val_1067_; lean_object* v___x_1068_; 
v_key_1066_ = lean_ctor_get(v___x_1065_, 0);
v_val_1067_ = lean_ctor_get(v___x_1065_, 1);
lean_inc(v_f_1054_);
lean_inc(v_val_1067_);
lean_inc(v_key_1066_);
v___x_1068_ = lean_apply_3(v_f_1054_, v_b_1058_, v_key_1066_, v_val_1067_);
v___y_1060_ = v___x_1068_;
goto v___jp_1059_;
}
case 1:
{
lean_object* v_node_1069_; lean_object* v___x_1070_; 
v_node_1069_ = lean_ctor_get(v___x_1065_, 0);
lean_inc(v_f_1054_);
v___x_1070_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___redArg(v_f_1054_, v_node_1069_, v_b_1058_);
v___y_1060_ = v___x_1070_;
goto v___jp_1059_;
}
default: 
{
v___y_1060_ = v_b_1058_;
goto v___jp_1059_;
}
}
}
else
{
lean_dec(v_f_1054_);
return v_b_1058_;
}
v___jp_1059_:
{
size_t v___x_1061_; size_t v___x_1062_; 
v___x_1061_ = ((size_t)1ULL);
v___x_1062_ = lean_usize_add(v_i_1056_, v___x_1061_);
v_i_1056_ = v___x_1062_;
v_b_1058_ = v___y_1060_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_f_1071_, lean_object* v_x_1072_, lean_object* v_x_1073_){
_start:
{
if (lean_ptr_tag(v_x_1072_) == 0)
{
lean_object* v_es_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; uint8_t v___x_1077_; 
v_es_1074_ = lean_ctor_get(v_x_1072_, 0);
v___x_1075_ = lean_unsigned_to_nat(0u);
v___x_1076_ = lean_array_get_size(v_es_1074_);
v___x_1077_ = lean_nat_dec_lt(v___x_1075_, v___x_1076_);
if (v___x_1077_ == 0)
{
lean_dec(v_f_1071_);
return v_x_1073_;
}
else
{
size_t v___x_1078_; size_t v___x_1079_; lean_object* v___x_1080_; 
v___x_1078_ = ((size_t)0ULL);
v___x_1079_ = lean_usize_of_nat(v___x_1076_);
v___x_1080_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5___redArg(v_f_1071_, v_es_1074_, v___x_1078_, v___x_1079_, v_x_1073_);
return v___x_1080_;
}
}
else
{
lean_object* v_ks_1081_; lean_object* v_vs_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; 
v_ks_1081_ = lean_ctor_get(v_x_1072_, 0);
v_vs_1082_ = lean_ctor_get(v_x_1072_, 1);
v___x_1083_ = lean_unsigned_to_nat(0u);
v___x_1084_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6___redArg(v_f_1071_, v_ks_1081_, v_vs_1082_, v___x_1083_, v_x_1073_);
return v___x_1084_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___redArg___boxed(lean_object* v_f_1085_, lean_object* v_x_1086_, lean_object* v_x_1087_){
_start:
{
lean_object* v_res_1088_; 
v_res_1088_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___redArg(v_f_1085_, v_x_1086_, v_x_1087_);
lean_dec_ref(v_x_1086_);
return v_res_1088_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5___redArg___boxed(lean_object* v_f_1089_, lean_object* v_as_1090_, lean_object* v_i_1091_, lean_object* v_stop_1092_, lean_object* v_b_1093_){
_start:
{
size_t v_i_boxed_1094_; size_t v_stop_boxed_1095_; lean_object* v_res_1096_; 
v_i_boxed_1094_ = lean_unbox_usize(v_i_1091_);
lean_dec(v_i_1091_);
v_stop_boxed_1095_ = lean_unbox_usize(v_stop_1092_);
lean_dec(v_stop_1092_);
v_res_1096_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5___redArg(v_f_1089_, v_as_1090_, v_i_boxed_1094_, v_stop_boxed_1095_, v_b_1093_);
lean_dec_ref(v_as_1090_);
return v_res_1096_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg___lam__0(lean_object* v_f_1097_, lean_object* v_x1_1098_, lean_object* v_x2_1099_, lean_object* v_x3_1100_){
_start:
{
lean_object* v___x_1101_; 
v___x_1101_ = lean_apply_3(v_f_1097_, v_x1_1098_, v_x2_1099_, v_x3_1100_);
return v___x_1101_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg(lean_object* v_map_1102_, lean_object* v_f_1103_, lean_object* v_init_1104_){
_start:
{
lean_object* v___f_1105_; lean_object* v___x_1106_; 
v___f_1105_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1105_, 0, v_f_1103_);
v___x_1106_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___redArg(v___f_1105_, v_map_1102_, v_init_1104_);
return v___x_1106_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg___boxed(lean_object* v_map_1107_, lean_object* v_f_1108_, lean_object* v_init_1109_){
_start:
{
lean_object* v_res_1110_; 
v_res_1110_ = l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg(v_map_1107_, v_f_1108_, v_init_1109_);
lean_dec_ref(v_map_1107_);
return v_res_1110_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__0___redArg(lean_object* v_f_1111_, lean_object* v_x_1112_, lean_object* v_x_1113_){
_start:
{
if (!lean_is_scalar(v_x_1113_))
{
lean_object* v_key_1114_; lean_object* v_value_1115_; lean_object* v_tail_1116_; lean_object* v___x_1117_; 
v_key_1114_ = lean_ctor_get(v_x_1113_, 0);
lean_inc(v_key_1114_);
v_value_1115_ = lean_ctor_get(v_x_1113_, 1);
lean_inc(v_value_1115_);
v_tail_1116_ = lean_ctor_get(v_x_1113_, 2);
lean_inc(v_tail_1116_);
lean_dec_ref_known(v_x_1113_, 3);
lean_inc(v_f_1111_);
v___x_1117_ = lean_apply_3(v_f_1111_, v_x_1112_, v_key_1114_, v_value_1115_);
v_x_1112_ = v___x_1117_;
v_x_1113_ = v_tail_1116_;
goto _start;
}
else
{
lean_dec(v_f_1111_);
return v_x_1112_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2___redArg(lean_object* v_f_1119_, lean_object* v_as_1120_, size_t v_i_1121_, size_t v_stop_1122_, lean_object* v_b_1123_){
_start:
{
uint8_t v___x_1124_; 
v___x_1124_ = lean_usize_dec_eq(v_i_1121_, v_stop_1122_);
if (v___x_1124_ == 0)
{
lean_object* v___x_1125_; lean_object* v___x_1126_; size_t v___x_1127_; size_t v___x_1128_; 
v___x_1125_ = lean_array_uget_borrowed(v_as_1120_, v_i_1121_);
lean_inc(v___x_1125_);
lean_inc(v_f_1119_);
v___x_1126_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__0___redArg(v_f_1119_, v_b_1123_, v___x_1125_);
v___x_1127_ = ((size_t)1ULL);
v___x_1128_ = lean_usize_add(v_i_1121_, v___x_1127_);
v_i_1121_ = v___x_1128_;
v_b_1123_ = v___x_1126_;
goto _start;
}
else
{
lean_dec(v_f_1119_);
return v_b_1123_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2___redArg___boxed(lean_object* v_f_1130_, lean_object* v_as_1131_, lean_object* v_i_1132_, lean_object* v_stop_1133_, lean_object* v_b_1134_){
_start:
{
size_t v_i_boxed_1135_; size_t v_stop_boxed_1136_; lean_object* v_res_1137_; 
v_i_boxed_1135_ = lean_unbox_usize(v_i_1132_);
lean_dec(v_i_1132_);
v_stop_boxed_1136_ = lean_unbox_usize(v_stop_1133_);
lean_dec(v_stop_1133_);
v_res_1137_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2___redArg(v_f_1130_, v_as_1131_, v_i_boxed_1135_, v_stop_boxed_1136_, v_b_1134_);
lean_dec_ref(v_as_1131_);
return v_res_1137_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0___redArg(lean_object* v_f_1138_, lean_object* v_init_1139_, lean_object* v_m_1140_){
_start:
{
lean_object* v_map_u2081_1141_; lean_object* v_map_u2082_1142_; lean_object* v_buckets_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; uint8_t v___x_1146_; 
v_map_u2081_1141_ = lean_ctor_get(v_m_1140_, 0);
v_map_u2082_1142_ = lean_ctor_get(v_m_1140_, 1);
v_buckets_1143_ = lean_ctor_get(v_map_u2081_1141_, 1);
v___x_1144_ = lean_unsigned_to_nat(0u);
v___x_1145_ = lean_array_get_size(v_buckets_1143_);
v___x_1146_ = lean_nat_dec_lt(v___x_1144_, v___x_1145_);
if (v___x_1146_ == 0)
{
lean_object* v___x_1147_; 
v___x_1147_ = l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg(v_map_u2082_1142_, v_f_1138_, v_init_1139_);
return v___x_1147_;
}
else
{
size_t v___x_1148_; size_t v___x_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; 
v___x_1148_ = ((size_t)0ULL);
v___x_1149_ = lean_usize_of_nat(v___x_1145_);
lean_inc(v_f_1138_);
v___x_1150_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2___redArg(v_f_1138_, v_buckets_1143_, v___x_1148_, v___x_1149_, v_init_1139_);
v___x_1151_ = l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg(v_map_u2082_1142_, v_f_1138_, v___x_1150_);
return v___x_1151_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0___redArg___boxed(lean_object* v_f_1152_, lean_object* v_init_1153_, lean_object* v_m_1154_){
_start:
{
lean_object* v_res_1155_; 
v_res_1155_ = l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0___redArg(v_f_1152_, v_init_1153_, v_m_1154_);
lean_dec_ref(v_m_1154_);
return v_res_1155_;
}
}
LEAN_EXPORT lean_object* l_Lean_getRevAliases(lean_object* v_env_1156_, lean_object* v_e_1157_){
_start:
{
lean_object* v___x_1158_; lean_object* v_toEnvExtension_1159_; lean_object* v_asyncMode_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; uint8_t v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v_state_1166_; lean_object* v_snd_1167_; lean_object* v___f_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; 
v___x_1158_ = l_Lean_aliasExtension;
v_toEnvExtension_1159_ = lean_ctor_get(v___x_1158_, 0);
v_asyncMode_1160_ = lean_ctor_get(v_toEnvExtension_1159_, 2);
v___x_1161_ = lean_box(0);
v___x_1162_ = lean_box(0);
v___x_1163_ = 0;
v___x_1164_ = lean_obj_once(&l_Lean_getAliasState___closed__3, &l_Lean_getAliasState___closed__3_once, _init_l_Lean_getAliasState___closed__3);
v___x_1165_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1164_, v_toEnvExtension_1159_, v_env_1156_, v_asyncMode_1160_, v___x_1161_, v___x_1163_);
v_state_1166_ = lean_ctor_get(v___x_1165_, 1);
lean_inc(v_state_1166_);
lean_dec(v___x_1165_);
v_snd_1167_ = lean_ctor_get(v_state_1166_, 1);
lean_inc(v_snd_1167_);
lean_dec(v_state_1166_);
v___f_1168_ = lean_alloc_closure((void*)(l_Lean_getRevAliases___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1168_, 0, v_e_1157_);
v___x_1169_ = lean_thunk_get_own(v_snd_1167_);
lean_dec(v_snd_1167_);
v___x_1170_ = l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0___redArg(v___f_1168_, v___x_1162_, v___x_1169_);
lean_dec(v___x_1169_);
return v___x_1170_;
}
}
LEAN_EXPORT lean_object* l_Lean_getRevAliases___boxed(lean_object* v_env_1171_, lean_object* v_e_1172_){
_start:
{
lean_object* v_res_1173_; 
v_res_1173_ = l_Lean_getRevAliases(v_env_1171_, v_e_1172_);
lean_dec_ref(v_env_1171_);
return v_res_1173_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0(lean_object* v_00_u03b2_1174_, lean_object* v_00_u03c3_1175_, lean_object* v_f_1176_, lean_object* v_init_1177_, lean_object* v_m_1178_){
_start:
{
lean_object* v___x_1179_; 
v___x_1179_ = l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0___redArg(v_f_1176_, v_init_1177_, v_m_1178_);
return v___x_1179_;
}
}
LEAN_EXPORT lean_object* l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0___boxed(lean_object* v_00_u03b2_1180_, lean_object* v_00_u03c3_1181_, lean_object* v_f_1182_, lean_object* v_init_1183_, lean_object* v_m_1184_){
_start:
{
lean_object* v_res_1185_; 
v_res_1185_ = l_Lean_SMap_fold___at___00Lean_getRevAliases_spec__0(v_00_u03b2_1180_, v_00_u03c3_1181_, v_f_1182_, v_init_1183_, v_m_1184_);
lean_dec_ref(v_m_1184_);
return v_res_1185_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__0(lean_object* v_00_u03b2_1186_, lean_object* v_00_u03c3_1187_, lean_object* v_f_1188_, lean_object* v_x_1189_, lean_object* v_x_1190_){
_start:
{
lean_object* v___x_1191_; 
v___x_1191_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__0___redArg(v_f_1188_, v_x_1189_, v_x_1190_);
return v___x_1191_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1(lean_object* v_00_u03c3_1192_, lean_object* v_00_u03b2_1193_, lean_object* v_map_1194_, lean_object* v_f_1195_, lean_object* v_init_1196_){
_start:
{
lean_object* v___x_1197_; 
v___x_1197_ = l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___redArg(v_map_1194_, v_f_1195_, v_init_1196_);
return v___x_1197_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1___boxed(lean_object* v_00_u03c3_1198_, lean_object* v_00_u03b2_1199_, lean_object* v_map_1200_, lean_object* v_f_1201_, lean_object* v_init_1202_){
_start:
{
lean_object* v_res_1203_; 
v_res_1203_ = l_Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1(v_00_u03c3_1198_, v_00_u03b2_1199_, v_map_1200_, v_f_1201_, v_init_1202_);
lean_dec_ref(v_map_1200_);
return v_res_1203_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2(lean_object* v_00_u03b2_1204_, lean_object* v_00_u03c3_1205_, lean_object* v_f_1206_, lean_object* v_as_1207_, size_t v_i_1208_, size_t v_stop_1209_, lean_object* v_b_1210_){
_start:
{
lean_object* v___x_1211_; 
v___x_1211_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2___redArg(v_f_1206_, v_as_1207_, v_i_1208_, v_stop_1209_, v_b_1210_);
return v___x_1211_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2___boxed(lean_object* v_00_u03b2_1212_, lean_object* v_00_u03c3_1213_, lean_object* v_f_1214_, lean_object* v_as_1215_, lean_object* v_i_1216_, lean_object* v_stop_1217_, lean_object* v_b_1218_){
_start:
{
size_t v_i_boxed_1219_; size_t v_stop_boxed_1220_; lean_object* v_res_1221_; 
v_i_boxed_1219_ = lean_unbox_usize(v_i_1216_);
lean_dec(v_i_1216_);
v_stop_boxed_1220_ = lean_unbox_usize(v_stop_1217_);
lean_dec(v_stop_1217_);
v_res_1221_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__2(v_00_u03b2_1212_, v_00_u03c3_1213_, v_f_1214_, v_as_1215_, v_i_boxed_1219_, v_stop_boxed_1220_, v_b_1218_);
lean_dec_ref(v_as_1215_);
return v_res_1221_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2___redArg(lean_object* v_map_1222_, lean_object* v_f_1223_, lean_object* v_init_1224_){
_start:
{
lean_object* v___x_1225_; 
v___x_1225_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___redArg(v_f_1223_, v_map_1222_, v_init_1224_);
return v___x_1225_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_map_1226_, lean_object* v_f_1227_, lean_object* v_init_1228_){
_start:
{
lean_object* v_res_1229_; 
v_res_1229_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2___redArg(v_map_1226_, v_f_1227_, v_init_1228_);
lean_dec_ref(v_map_1226_);
return v_res_1229_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2(lean_object* v_00_u03c3_1230_, lean_object* v_00_u03b2_1231_, lean_object* v_map_1232_, lean_object* v_f_1233_, lean_object* v_init_1234_){
_start:
{
lean_object* v___x_1235_; 
v___x_1235_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___redArg(v_f_1233_, v_map_1232_, v_init_1234_);
return v___x_1235_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03c3_1236_, lean_object* v_00_u03b2_1237_, lean_object* v_map_1238_, lean_object* v_f_1239_, lean_object* v_init_1240_){
_start:
{
lean_object* v_res_1241_; 
v_res_1241_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2(v_00_u03c3_1236_, v_00_u03b2_1237_, v_map_1238_, v_f_1239_, v_init_1240_);
lean_dec_ref(v_map_1238_);
return v_res_1241_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03c3_1242_, lean_object* v_00_u03b1_1243_, lean_object* v_00_u03b2_1244_, lean_object* v_f_1245_, lean_object* v_x_1246_, lean_object* v_x_1247_){
_start:
{
lean_object* v___x_1248_; 
v___x_1248_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___redArg(v_f_1245_, v_x_1246_, v_x_1247_);
return v___x_1248_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3___boxed(lean_object* v_00_u03c3_1249_, lean_object* v_00_u03b1_1250_, lean_object* v_00_u03b2_1251_, lean_object* v_f_1252_, lean_object* v_x_1253_, lean_object* v_x_1254_){
_start:
{
lean_object* v_res_1255_; 
v_res_1255_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3(v_00_u03c3_1249_, v_00_u03b1_1250_, v_00_u03b2_1251_, v_f_1252_, v_x_1253_, v_x_1254_);
lean_dec_ref(v_x_1253_);
return v_res_1255_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5(lean_object* v_00_u03b1_1256_, lean_object* v_00_u03b2_1257_, lean_object* v_00_u03c3_1258_, lean_object* v_f_1259_, lean_object* v_as_1260_, size_t v_i_1261_, size_t v_stop_1262_, lean_object* v_b_1263_){
_start:
{
lean_object* v___x_1264_; 
v___x_1264_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5___redArg(v_f_1259_, v_as_1260_, v_i_1261_, v_stop_1262_, v_b_1263_);
return v___x_1264_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5___boxed(lean_object* v_00_u03b1_1265_, lean_object* v_00_u03b2_1266_, lean_object* v_00_u03c3_1267_, lean_object* v_f_1268_, lean_object* v_as_1269_, lean_object* v_i_1270_, lean_object* v_stop_1271_, lean_object* v_b_1272_){
_start:
{
size_t v_i_boxed_1273_; size_t v_stop_boxed_1274_; lean_object* v_res_1275_; 
v_i_boxed_1273_ = lean_unbox_usize(v_i_1270_);
lean_dec(v_i_1270_);
v_stop_boxed_1274_ = lean_unbox_usize(v_stop_1271_);
lean_dec(v_stop_1271_);
v_res_1275_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__5(v_00_u03b1_1265_, v_00_u03b2_1266_, v_00_u03c3_1267_, v_f_1268_, v_as_1269_, v_i_boxed_1273_, v_stop_boxed_1274_, v_b_1272_);
lean_dec_ref(v_as_1269_);
return v_res_1275_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6(lean_object* v_00_u03c3_1276_, lean_object* v_00_u03b1_1277_, lean_object* v_00_u03b2_1278_, lean_object* v_f_1279_, lean_object* v_keys_1280_, lean_object* v_vals_1281_, lean_object* v_heq_1282_, lean_object* v_i_1283_, lean_object* v_acc_1284_){
_start:
{
lean_object* v___x_1285_; 
v___x_1285_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6___redArg(v_f_1279_, v_keys_1280_, v_vals_1281_, v_i_1283_, v_acc_1284_);
return v___x_1285_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6___boxed(lean_object* v_00_u03c3_1286_, lean_object* v_00_u03b1_1287_, lean_object* v_00_u03b2_1288_, lean_object* v_f_1289_, lean_object* v_keys_1290_, lean_object* v_vals_1291_, lean_object* v_heq_1292_, lean_object* v_i_1293_, lean_object* v_acc_1294_){
_start:
{
lean_object* v_res_1295_; 
v_res_1295_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_SMap_fold___at___00Lean_getRevAliases_spec__0_spec__1_spec__2_spec__3_spec__6(v_00_u03c3_1286_, v_00_u03b1_1287_, v_00_u03b2_1288_, v_f_1289_, v_keys_1290_, v_vals_1291_, v_heq_1292_, v_i_1293_, v_acc_1294_);
lean_dec_ref(v_vals_1291_);
lean_dec_ref(v_keys_1290_);
return v_res_1295_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_ResolveName_0__Lean_ResolveName_containsDeclOrReserved(lean_object* v_env_1296_, uint8_t v_mayBeReserved_1297_, lean_object* v_declName_1298_){
_start:
{
uint8_t v___x_1302_; 
v___x_1302_ = l_Lean_Environment_containsOnBranch(v_env_1296_, v_declName_1298_);
if (v___x_1302_ == 0)
{
if (v_mayBeReserved_1297_ == 0)
{
goto v___jp_1299_;
}
else
{
uint8_t v___x_1303_; 
v___x_1303_ = lean_is_reserved_name(v_env_1296_, v_declName_1298_);
if (v___x_1303_ == 0)
{
goto v___jp_1299_;
}
else
{
return v___x_1303_;
}
}
}
else
{
return v___x_1302_;
}
v___jp_1299_:
{
uint8_t v___x_1300_; uint8_t v___x_1301_; 
v___x_1300_ = 1;
v___x_1301_ = l_Lean_Environment_contains(v_env_1296_, v_declName_1298_, v___x_1300_);
return v___x_1301_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_containsDeclOrReserved___boxed(lean_object* v_env_1304_, lean_object* v_mayBeReserved_1305_, lean_object* v_declName_1306_){
_start:
{
uint8_t v_mayBeReserved_boxed_1307_; uint8_t v_res_1308_; lean_object* v_r_1309_; 
v_mayBeReserved_boxed_1307_ = lean_unbox(v_mayBeReserved_1305_);
v_res_1308_ = l___private_Lean_ResolveName_0__Lean_ResolveName_containsDeclOrReserved(v_env_1304_, v_mayBeReserved_boxed_1307_, v_declName_1306_);
lean_dec(v_declName_1306_);
lean_dec_ref(v_env_1304_);
v_r_1309_ = lean_box(v_res_1308_);
return v_r_1309_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__spec__0(lean_object* v_name_1310_, lean_object* v_decl_1311_, lean_object* v_ref_1312_){
_start:
{
lean_object* v_defValue_1314_; lean_object* v_descr_1315_; lean_object* v_deprecation_x3f_1316_; lean_object* v___x_1317_; uint8_t v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; 
v_defValue_1314_ = lean_ctor_get(v_decl_1311_, 0);
v_descr_1315_ = lean_ctor_get(v_decl_1311_, 1);
v_deprecation_x3f_1316_ = lean_ctor_get(v_decl_1311_, 2);
v___x_1317_ = lean_alloc_ctor(1, 0, 1);
v___x_1318_ = lean_unbox(v_defValue_1314_);
lean_ctor_set_uint8(v___x_1317_, 0, v___x_1318_);
lean_inc(v_deprecation_x3f_1316_);
lean_inc_ref(v_descr_1315_);
lean_inc_n(v_name_1310_, 2);
v___x_1319_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1319_, 0, v_name_1310_);
lean_ctor_set(v___x_1319_, 1, v_ref_1312_);
lean_ctor_set(v___x_1319_, 2, v___x_1317_);
lean_ctor_set(v___x_1319_, 3, v_descr_1315_);
lean_ctor_set(v___x_1319_, 4, v_deprecation_x3f_1316_);
v___x_1320_ = lean_register_option(v_name_1310_, v___x_1319_);
if (lean_ptr_tag(v___x_1320_) == 0)
{
lean_object* v___x_1322_; uint8_t v_isShared_1323_; uint8_t v_isSharedCheck_1328_; 
v_isSharedCheck_1328_ = !lean_is_exclusive(v___x_1320_);
if (v_isSharedCheck_1328_ == 0)
{
lean_object* v_unused_1329_; 
v_unused_1329_ = lean_ctor_get(v___x_1320_, 0);
lean_dec(v_unused_1329_);
v___x_1322_ = v___x_1320_;
v_isShared_1323_ = v_isSharedCheck_1328_;
goto v_resetjp_1321_;
}
else
{
lean_dec(v___x_1320_);
v___x_1322_ = lean_box(0);
v_isShared_1323_ = v_isSharedCheck_1328_;
goto v_resetjp_1321_;
}
v_resetjp_1321_:
{
lean_object* v___x_1324_; lean_object* v___x_1326_; 
lean_inc(v_defValue_1314_);
v___x_1324_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1324_, 0, v_name_1310_);
lean_ctor_set(v___x_1324_, 1, v_defValue_1314_);
if (v_isShared_1323_ == 0)
{
lean_ctor_set(v___x_1322_, 0, v___x_1324_);
v___x_1326_ = v___x_1322_;
goto v_reusejp_1325_;
}
else
{
lean_object* v_reuseFailAlloc_1327_; 
v_reuseFailAlloc_1327_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1327_, 0, v___x_1324_);
v___x_1326_ = v_reuseFailAlloc_1327_;
goto v_reusejp_1325_;
}
v_reusejp_1325_:
{
return v___x_1326_;
}
}
}
else
{
lean_object* v_a_1330_; lean_object* v___x_1332_; uint8_t v_isShared_1333_; uint8_t v_isSharedCheck_1337_; 
lean_dec(v_name_1310_);
v_a_1330_ = lean_ctor_get(v___x_1320_, 0);
v_isSharedCheck_1337_ = !lean_is_exclusive(v___x_1320_);
if (v_isSharedCheck_1337_ == 0)
{
v___x_1332_ = v___x_1320_;
v_isShared_1333_ = v_isSharedCheck_1337_;
goto v_resetjp_1331_;
}
else
{
lean_inc(v_a_1330_);
lean_dec(v___x_1320_);
v___x_1332_ = lean_box(0);
v_isShared_1333_ = v_isSharedCheck_1337_;
goto v_resetjp_1331_;
}
v_resetjp_1331_:
{
lean_object* v___x_1335_; 
if (v_isShared_1333_ == 0)
{
v___x_1335_ = v___x_1332_;
goto v_reusejp_1334_;
}
else
{
lean_object* v_reuseFailAlloc_1336_; 
v_reuseFailAlloc_1336_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1336_, 0, v_a_1330_);
v___x_1335_ = v_reuseFailAlloc_1336_;
goto v_reusejp_1334_;
}
v_reusejp_1334_:
{
return v___x_1335_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_1338_, lean_object* v_decl_1339_, lean_object* v_ref_1340_, lean_object* v_a_1341_){
_start:
{
lean_object* v_res_1342_; 
v_res_1342_ = l_Lean_Option_register___at___00__private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__spec__0(v_name_1338_, v_decl_1339_, v_ref_1340_);
lean_dec_ref(v_decl_1339_);
return v_res_1342_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; 
v___x_1360_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__2_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4_));
v___x_1361_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__4_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4_));
v___x_1362_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__5_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4_));
v___x_1363_ = l_Lean_Option_register___at___00__private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__spec__0(v___x_1360_, v___x_1361_, v___x_1362_);
return v___x_1363_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4____boxed(lean_object* v_a_1364_){
_start:
{
lean_object* v_res_1365_; 
v_res_1365_ = l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4_();
return v_res_1365_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; 
v___x_1384_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__1_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4_));
v___x_1385_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__3_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4_));
v___x_1386_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_ResolveName_initFn___closed__4_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4_));
v___x_1387_ = l_Lean_Option_register___at___00__private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4__spec__0(v___x_1384_, v___x_1385_, v___x_1386_);
return v___x_1387_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4____boxed(lean_object* v_a_1388_){
_start:
{
lean_object* v_res_1389_; 
v_res_1389_ = l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4_();
return v_res_1389_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__1(lean_object* v_opts_1390_, lean_object* v_opt_1391_){
_start:
{
lean_object* v_name_1392_; lean_object* v_defValue_1393_; lean_object* v_map_1394_; lean_object* v___x_1395_; 
v_name_1392_ = lean_ctor_get(v_opt_1391_, 0);
v_defValue_1393_ = lean_ctor_get(v_opt_1391_, 1);
v_map_1394_ = lean_ctor_get(v_opts_1390_, 0);
v___x_1395_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1394_, v_name_1392_);
if (!lean_is_scalar(v___x_1395_))
{
lean_object* v_val_1397_; 
v_val_1397_ = lean_ctor_get(v___x_1395_, 0);
lean_inc(v_val_1397_);
lean_dec_ref_known(v___x_1395_, 1);
if (lean_obj_tag(v_val_1397_) == 1)
{
uint8_t v_v_1398_; 
v_v_1398_ = lean_ctor_get_uint8(v_val_1397_, 0);
lean_dec_ref_known(v_val_1397_, 0);
return v_v_1398_;
}
else
{
uint8_t v___x_1399_; 
lean_dec(v_val_1397_);
v___x_1399_ = lean_unbox(v_defValue_1393_);
return v___x_1399_;
}
}
else
{
uint8_t v___x_1396_; 
v___x_1396_ = lean_unbox(v_defValue_1393_);
return v___x_1396_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__1___boxed(lean_object* v_opts_1400_, lean_object* v_opt_1401_){
_start:
{
uint8_t v_res_1402_; lean_object* v_r_1403_; 
v_res_1402_ = l_Lean_Option_get___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__1(v_opts_1400_, v_opt_1401_);
lean_dec_ref(v_opt_1401_);
lean_dec_ref(v_opts_1400_);
v_r_1403_ = lean_box(v_res_1402_);
return v_r_1403_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__0(lean_object* v_declName_1407_, lean_object* v_env_1408_, uint8_t v_mayBeReserved_1409_, lean_object* v_as_1410_, size_t v_sz_1411_, size_t v_i_1412_, lean_object* v_b_1413_){
_start:
{
uint8_t v___x_1414_; 
v___x_1414_ = lean_usize_dec_lt(v_i_1412_, v_sz_1411_);
if (v___x_1414_ == 0)
{
lean_dec(v_declName_1407_);
lean_inc_ref(v_b_1413_);
return v_b_1413_;
}
else
{
lean_object* v_a_1415_; lean_object* v_toImport_1416_; lean_object* v_module_1417_; lean_object* v___x_1418_; lean_object* v___x_1419_; uint8_t v___x_1420_; 
v_a_1415_ = lean_array_uget_borrowed(v_as_1410_, v_i_1412_);
v_toImport_1416_ = lean_ctor_get(v_a_1415_, 0);
v_module_1417_ = lean_ctor_get(v_toImport_1416_, 0);
v___x_1418_ = lean_box(0);
lean_inc(v_declName_1407_);
lean_inc(v_module_1417_);
v___x_1419_ = l_Lean_mkPrivateNameCore(v_module_1417_, v_declName_1407_);
v___x_1420_ = l___private_Lean_ResolveName_0__Lean_ResolveName_containsDeclOrReserved(v_env_1408_, v_mayBeReserved_1409_, v___x_1419_);
if (v___x_1420_ == 0)
{
lean_object* v___x_1421_; size_t v___x_1422_; size_t v___x_1423_; 
lean_dec(v___x_1419_);
v___x_1421_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__0___closed__0));
v___x_1422_ = ((size_t)1ULL);
v___x_1423_ = lean_usize_add(v_i_1412_, v___x_1422_);
v_i_1412_ = v___x_1423_;
v_b_1413_ = v___x_1421_;
goto _start;
}
else
{
lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; 
lean_dec(v_declName_1407_);
v___x_1425_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1425_, 0, v___x_1419_);
v___x_1426_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1426_, 0, v___x_1425_);
v___x_1427_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1427_, 0, v___x_1426_);
lean_ctor_set(v___x_1427_, 1, v___x_1418_);
return v___x_1427_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__0___boxed(lean_object* v_declName_1428_, lean_object* v_env_1429_, lean_object* v_mayBeReserved_1430_, lean_object* v_as_1431_, lean_object* v_sz_1432_, lean_object* v_i_1433_, lean_object* v_b_1434_){
_start:
{
uint8_t v_mayBeReserved_boxed_1435_; size_t v_sz_boxed_1436_; size_t v_i_boxed_1437_; lean_object* v_res_1438_; 
v_mayBeReserved_boxed_1435_ = lean_unbox(v_mayBeReserved_1430_);
v_sz_boxed_1436_ = lean_unbox_usize(v_sz_1432_);
lean_dec(v_sz_1432_);
v_i_boxed_1437_ = lean_unbox_usize(v_i_1433_);
lean_dec(v_i_1433_);
v_res_1438_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__0(v_declName_1428_, v_env_1429_, v_mayBeReserved_boxed_1435_, v_as_1431_, v_sz_boxed_1436_, v_i_boxed_1437_, v_b_1434_);
lean_dec_ref(v_b_1434_);
lean_dec_ref(v_as_1431_);
lean_dec_ref(v_env_1429_);
return v_res_1438_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName(lean_object* v_env_1439_, lean_object* v_opts_1440_, uint8_t v_mayBeReserved_1441_, lean_object* v_declName_1442_){
_start:
{
uint8_t v_isExporting_1458_; 
v_isExporting_1458_ = lean_ctor_get_uint8(v_env_1439_, sizeof(void*)*13);
if (v_isExporting_1458_ == 0)
{
goto v___jp_1443_;
}
else
{
lean_object* v___x_1459_; uint8_t v___x_1460_; 
v___x_1459_ = l_Lean_ResolveName_backward_privateInPublic;
v___x_1460_ = l_Lean_Option_get___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__1(v_opts_1440_, v___x_1459_);
if (v___x_1460_ == 0)
{
lean_object* v___x_1461_; 
lean_dec(v_declName_1442_);
v___x_1461_ = lean_box(0);
return v___x_1461_;
}
else
{
goto v___jp_1443_;
}
}
v___jp_1443_:
{
lean_object* v___x_1444_; uint8_t v___x_1445_; 
lean_inc(v_declName_1442_);
v___x_1444_ = l_Lean_mkPrivateName(v_env_1439_, v_declName_1442_);
v___x_1445_ = l___private_Lean_ResolveName_0__Lean_ResolveName_containsDeclOrReserved(v_env_1439_, v_mayBeReserved_1441_, v___x_1444_);
if (v___x_1445_ == 0)
{
lean_object* v___x_1446_; uint8_t v_isModule_1447_; 
lean_dec(v___x_1444_);
v___x_1446_ = l_Lean_Environment_header(v_env_1439_);
v_isModule_1447_ = lean_ctor_get_uint8(v___x_1446_, sizeof(void*)*8 + 4);
if (v_isModule_1447_ == 0)
{
lean_object* v___x_1448_; 
lean_dec_ref(v___x_1446_);
lean_dec(v_declName_1442_);
v___x_1448_ = lean_box(0);
return v___x_1448_;
}
else
{
lean_object* v_importAllModules_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; size_t v_sz_1452_; size_t v___x_1453_; lean_object* v___x_1454_; lean_object* v_fst_1455_; 
v_importAllModules_1449_ = lean_ctor_get(v___x_1446_, 6);
lean_inc_ref(v_importAllModules_1449_);
lean_dec_ref(v___x_1446_);
v___x_1450_ = lean_box(0);
v___x_1451_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__0___closed__0));
v_sz_1452_ = lean_array_size(v_importAllModules_1449_);
v___x_1453_ = ((size_t)0ULL);
v___x_1454_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName_spec__0(v_declName_1442_, v_env_1439_, v_mayBeReserved_1441_, v_importAllModules_1449_, v_sz_1452_, v___x_1453_, v___x_1451_);
lean_dec_ref(v_importAllModules_1449_);
v_fst_1455_ = lean_ctor_get(v___x_1454_, 0);
lean_inc(v_fst_1455_);
lean_dec_ref(v___x_1454_);
if (!lean_is_scalar(v_fst_1455_))
{
lean_object* v_val_1456_; 
v_val_1456_ = lean_ctor_get(v_fst_1455_, 0);
lean_inc(v_val_1456_);
lean_dec_ref_known(v_fst_1455_, 1);
return v_val_1456_;
}
else
{
return v___x_1450_;
}
}
}
else
{
lean_object* v___x_1457_; 
lean_dec(v_declName_1442_);
v___x_1457_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1457_, 0, v___x_1444_);
return v___x_1457_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName___boxed(lean_object* v_env_1462_, lean_object* v_opts_1463_, lean_object* v_mayBeReserved_1464_, lean_object* v_declName_1465_){
_start:
{
uint8_t v_mayBeReserved_boxed_1466_; lean_object* v_res_1467_; 
v_mayBeReserved_boxed_1466_ = lean_unbox(v_mayBeReserved_1464_);
v_res_1467_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName(v_env_1462_, v_opts_1463_, v_mayBeReserved_boxed_1466_, v_declName_1465_);
lean_dec_ref(v_opts_1463_);
lean_dec_ref(v_env_1462_);
return v_res_1467_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveQualifiedName(lean_object* v_env_1468_, lean_object* v_opts_1469_, uint8_t v_mayBeReserved_1470_, lean_object* v_ns_1471_, lean_object* v_id_1472_){
_start:
{
lean_object* v_resolvedId_1473_; uint8_t v___x_1474_; lean_object* v_resolvedIds_1475_; 
lean_inc(v_id_1472_);
v_resolvedId_1473_ = l_Lean_Name_append(v_ns_1471_, v_id_1472_);
v___x_1474_ = l_Lean_Name_isAtomic(v_id_1472_);
lean_dec(v_id_1472_);
v_resolvedIds_1475_ = l_Lean_getAliases(v_env_1468_, v_resolvedId_1473_, v___x_1474_);
if (v___x_1474_ == 0)
{
goto v___jp_1476_;
}
else
{
uint8_t v___x_1482_; 
lean_inc(v_resolvedId_1473_);
v___x_1482_ = l_Lean_isProtected(v_env_1468_, v_resolvedId_1473_);
if (v___x_1482_ == 0)
{
goto v___jp_1476_;
}
else
{
lean_dec(v_resolvedId_1473_);
return v_resolvedIds_1475_;
}
}
v___jp_1476_:
{
uint8_t v___x_1477_; 
v___x_1477_ = l___private_Lean_ResolveName_0__Lean_ResolveName_containsDeclOrReserved(v_env_1468_, v_mayBeReserved_1470_, v_resolvedId_1473_);
if (v___x_1477_ == 0)
{
lean_object* v___x_1478_; 
v___x_1478_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName(v_env_1468_, v_opts_1469_, v_mayBeReserved_1470_, v_resolvedId_1473_);
if (lean_obj_tag(v___x_1478_) == 1)
{
lean_object* v_val_1479_; lean_object* v___x_1480_; 
v_val_1479_ = lean_ctor_get(v___x_1478_, 0);
lean_inc(v_val_1479_);
lean_dec_ref_known(v___x_1478_, 1);
v___x_1480_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1480_, 0, v_val_1479_);
lean_ctor_set(v___x_1480_, 1, v_resolvedIds_1475_);
return v___x_1480_;
}
else
{
lean_dec(v___x_1478_);
return v_resolvedIds_1475_;
}
}
else
{
lean_object* v___x_1481_; 
v___x_1481_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1481_, 0, v_resolvedId_1473_);
lean_ctor_set(v___x_1481_, 1, v_resolvedIds_1475_);
return v___x_1481_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveQualifiedName___boxed(lean_object* v_env_1483_, lean_object* v_opts_1484_, lean_object* v_mayBeReserved_1485_, lean_object* v_ns_1486_, lean_object* v_id_1487_){
_start:
{
uint8_t v_mayBeReserved_boxed_1488_; lean_object* v_res_1489_; 
v_mayBeReserved_boxed_1488_ = lean_unbox(v_mayBeReserved_1485_);
v_res_1489_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveQualifiedName(v_env_1483_, v_opts_1484_, v_mayBeReserved_boxed_1488_, v_ns_1486_, v_id_1487_);
lean_dec_ref(v_opts_1484_);
lean_dec_ref(v_env_1483_);
return v_res_1489_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveUsingNamespace(lean_object* v_env_1490_, lean_object* v_opts_1491_, uint8_t v_mayBeReserved_1492_, lean_object* v_id_1493_, lean_object* v_x_1494_){
_start:
{
if (lean_obj_tag(v_x_1494_) == 1)
{
lean_object* v_pre_1495_; lean_object* v___x_1496_; 
v_pre_1495_ = lean_ctor_get(v_x_1494_, 0);
lean_inc(v_pre_1495_);
lean_inc(v_id_1493_);
v___x_1496_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveQualifiedName(v_env_1490_, v_opts_1491_, v_mayBeReserved_1492_, v_x_1494_, v_id_1493_);
if (lean_obj_tag(v___x_1496_) == 0)
{
v_x_1494_ = v_pre_1495_;
goto _start;
}
else
{
lean_dec(v_pre_1495_);
lean_dec(v_id_1493_);
return v___x_1496_;
}
}
else
{
lean_object* v___x_1498_; 
lean_dec(v_x_1494_);
lean_dec(v_id_1493_);
v___x_1498_ = lean_box(0);
return v___x_1498_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveUsingNamespace___boxed(lean_object* v_env_1499_, lean_object* v_opts_1500_, lean_object* v_mayBeReserved_1501_, lean_object* v_id_1502_, lean_object* v_x_1503_){
_start:
{
uint8_t v_mayBeReserved_boxed_1504_; lean_object* v_res_1505_; 
v_mayBeReserved_boxed_1504_ = lean_unbox(v_mayBeReserved_1501_);
v_res_1505_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveUsingNamespace(v_env_1499_, v_opts_1500_, v_mayBeReserved_boxed_1504_, v_id_1502_, v_x_1503_);
lean_dec_ref(v_opts_1500_);
lean_dec_ref(v_env_1499_);
return v_res_1505_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveExact(lean_object* v_env_1506_, lean_object* v_opts_1507_, uint8_t v_mayBeReserved_1508_, lean_object* v_id_1509_){
_start:
{
uint8_t v___x_1510_; 
v___x_1510_ = l_Lean_Name_isAtomic(v_id_1509_);
if (v___x_1510_ == 0)
{
lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v_resolvedId_1513_; uint8_t v___x_1514_; 
v___x_1511_ = l_Lean_rootNamespace;
v___x_1512_ = lean_box(0);
v_resolvedId_1513_ = l_Lean_Name_replacePrefix(v_id_1509_, v___x_1511_, v___x_1512_);
v___x_1514_ = l___private_Lean_ResolveName_0__Lean_ResolveName_containsDeclOrReserved(v_env_1506_, v_mayBeReserved_1508_, v_resolvedId_1513_);
if (v___x_1514_ == 0)
{
lean_object* v___x_1515_; 
v___x_1515_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName(v_env_1506_, v_opts_1507_, v_mayBeReserved_1508_, v_resolvedId_1513_);
return v___x_1515_;
}
else
{
lean_object* v___x_1516_; 
v___x_1516_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1516_, 0, v_resolvedId_1513_);
return v___x_1516_;
}
}
else
{
lean_object* v___x_1517_; 
lean_dec(v_id_1509_);
v___x_1517_ = lean_box(0);
return v___x_1517_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveExact___boxed(lean_object* v_env_1518_, lean_object* v_opts_1519_, lean_object* v_mayBeReserved_1520_, lean_object* v_id_1521_){
_start:
{
uint8_t v_mayBeReserved_boxed_1522_; lean_object* v_res_1523_; 
v_mayBeReserved_boxed_1522_ = lean_unbox(v_mayBeReserved_1520_);
v_res_1523_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveExact(v_env_1518_, v_opts_1519_, v_mayBeReserved_boxed_1522_, v_id_1521_);
lean_dec_ref(v_opts_1519_);
lean_dec_ref(v_env_1518_);
return v_res_1523_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveOpenDecls(lean_object* v_env_1524_, lean_object* v_opts_1525_, uint8_t v_mayBeReserved_1526_, lean_object* v_id_1527_, lean_object* v_x_1528_, lean_object* v_x_1529_){
_start:
{
if (!lean_is_scalar(v_x_1528_))
{
lean_object* v_head_1530_; 
v_head_1530_ = lean_ctor_get(v_x_1528_, 0);
lean_inc(v_head_1530_);
if (lean_obj_tag(v_head_1530_) == 0)
{
lean_object* v_tail_1531_; lean_object* v_ns_1532_; lean_object* v_except_1533_; uint8_t v___x_1534_; 
v_tail_1531_ = lean_ctor_get(v_x_1528_, 1);
lean_inc(v_tail_1531_);
lean_dec_ref_known(v_x_1528_, 2);
v_ns_1532_ = lean_ctor_get(v_head_1530_, 0);
lean_inc(v_ns_1532_);
v_except_1533_ = lean_ctor_get(v_head_1530_, 1);
lean_inc(v_except_1533_);
lean_dec_ref_known(v_head_1530_, 2);
v___x_1534_ = l_List_elem___at___00Lean_addAliasEntry_spec__2(v_id_1527_, v_except_1533_);
lean_dec(v_except_1533_);
if (v___x_1534_ == 0)
{
lean_object* v_newResolvedIds_1535_; lean_object* v___x_1536_; 
lean_inc(v_id_1527_);
v_newResolvedIds_1535_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveQualifiedName(v_env_1524_, v_opts_1525_, v_mayBeReserved_1526_, v_ns_1532_, v_id_1527_);
v___x_1536_ = l_List_appendTR___redArg(v_newResolvedIds_1535_, v_x_1529_);
v_x_1528_ = v_tail_1531_;
v_x_1529_ = v___x_1536_;
goto _start;
}
else
{
lean_dec(v_ns_1532_);
v_x_1528_ = v_tail_1531_;
goto _start;
}
}
else
{
lean_object* v_tail_1539_; lean_object* v___x_1541_; uint8_t v_isShared_1542_; uint8_t v_isSharedCheck_1559_; 
v_tail_1539_ = lean_ctor_get(v_x_1528_, 1);
v_isSharedCheck_1559_ = !lean_is_exclusive(v_x_1528_);
if (v_isSharedCheck_1559_ == 0)
{
lean_object* v_unused_1560_; 
v_unused_1560_ = lean_ctor_get(v_x_1528_, 0);
lean_dec(v_unused_1560_);
v___x_1541_ = v_x_1528_;
v_isShared_1542_ = v_isSharedCheck_1559_;
goto v_resetjp_1540_;
}
else
{
lean_inc(v_tail_1539_);
lean_dec(v_x_1528_);
v___x_1541_ = lean_box(0);
v_isShared_1542_ = v_isSharedCheck_1559_;
goto v_resetjp_1540_;
}
v_resetjp_1540_:
{
lean_object* v_id_1543_; lean_object* v_declName_1544_; uint8_t v___x_1545_; 
v_id_1543_ = lean_ctor_get(v_head_1530_, 0);
lean_inc(v_id_1543_);
v_declName_1544_ = lean_ctor_get(v_head_1530_, 1);
lean_inc(v_declName_1544_);
lean_dec_ref_known(v_head_1530_, 2);
v___x_1545_ = lean_name_eq(v_id_1543_, v_id_1527_);
if (v___x_1545_ == 0)
{
uint8_t v___x_1546_; 
v___x_1546_ = l_Lean_Name_isPrefixOf(v_id_1543_, v_id_1527_);
if (v___x_1546_ == 0)
{
lean_dec(v_declName_1544_);
lean_dec(v_id_1543_);
lean_del_object(v___x_1541_);
v_x_1528_ = v_tail_1539_;
goto _start;
}
else
{
lean_object* v_candidate_1548_; uint8_t v___x_1549_; 
lean_inc(v_id_1527_);
v_candidate_1548_ = l_Lean_Name_replacePrefix(v_id_1527_, v_id_1543_, v_declName_1544_);
lean_dec(v_declName_1544_);
lean_dec(v_id_1543_);
v___x_1549_ = l_Lean_Environment_contains(v_env_1524_, v_candidate_1548_, v___x_1546_);
if (v___x_1549_ == 0)
{
lean_dec(v_candidate_1548_);
lean_del_object(v___x_1541_);
v_x_1528_ = v_tail_1539_;
goto _start;
}
else
{
lean_object* v___x_1552_; 
if (v_isShared_1542_ == 0)
{
lean_ctor_set(v___x_1541_, 1, v_x_1529_);
lean_ctor_set(v___x_1541_, 0, v_candidate_1548_);
v___x_1552_ = v___x_1541_;
goto v_reusejp_1551_;
}
else
{
lean_object* v_reuseFailAlloc_1554_; 
v_reuseFailAlloc_1554_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1554_, 0, v_candidate_1548_);
lean_ctor_set(v_reuseFailAlloc_1554_, 1, v_x_1529_);
v___x_1552_ = v_reuseFailAlloc_1554_;
goto v_reusejp_1551_;
}
v_reusejp_1551_:
{
v_x_1528_ = v_tail_1539_;
v_x_1529_ = v___x_1552_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_1556_; 
lean_dec(v_id_1543_);
if (v_isShared_1542_ == 0)
{
lean_ctor_set(v___x_1541_, 1, v_x_1529_);
lean_ctor_set(v___x_1541_, 0, v_declName_1544_);
v___x_1556_ = v___x_1541_;
goto v_reusejp_1555_;
}
else
{
lean_object* v_reuseFailAlloc_1558_; 
v_reuseFailAlloc_1558_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1558_, 0, v_declName_1544_);
lean_ctor_set(v_reuseFailAlloc_1558_, 1, v_x_1529_);
v___x_1556_ = v_reuseFailAlloc_1558_;
goto v_reusejp_1555_;
}
v_reusejp_1555_:
{
v_x_1528_ = v_tail_1539_;
v_x_1529_ = v___x_1556_;
goto _start;
}
}
}
}
}
else
{
lean_dec(v_id_1527_);
return v_x_1529_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveOpenDecls___boxed(lean_object* v_env_1561_, lean_object* v_opts_1562_, lean_object* v_mayBeReserved_1563_, lean_object* v_id_1564_, lean_object* v_x_1565_, lean_object* v_x_1566_){
_start:
{
uint8_t v_mayBeReserved_boxed_1567_; lean_object* v_res_1568_; 
v_mayBeReserved_boxed_1567_ = lean_unbox(v_mayBeReserved_1563_);
v_res_1568_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveOpenDecls(v_env_1561_, v_opts_1562_, v_mayBeReserved_boxed_1567_, v_id_1564_, v_x_1565_, v_x_1566_);
lean_dec_ref(v_opts_1562_);
lean_dec_ref(v_env_1561_);
return v_res_1568_;
}
}
LEAN_EXPORT lean_object* l_List_eraseDups___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__0(lean_object* v_as_1570_){
_start:
{
lean_object* v___f_1571_; lean_object* v___x_1572_; 
v___f_1571_ = ((lean_object*)(l_List_eraseDups___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__0___closed__0));
v___x_1572_ = l_List_eraseDupsBy___redArg(v___f_1571_, v_as_1570_);
return v___x_1572_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__1(lean_object* v_projs_1573_, lean_object* v_a_1574_, lean_object* v_a_1575_){
_start:
{
if (!lean_is_scalar(v_a_1574_))
{
lean_object* v_head_1577_; lean_object* v_tail_1578_; lean_object* v___x_1580_; uint8_t v_isShared_1581_; uint8_t v_isSharedCheck_1587_; 
v_head_1577_ = lean_ctor_get(v_a_1574_, 0);
v_tail_1578_ = lean_ctor_get(v_a_1574_, 1);
v_isSharedCheck_1587_ = !lean_is_exclusive(v_a_1574_);
if (v_isSharedCheck_1587_ == 0)
{
v___x_1580_ = v_a_1574_;
v_isShared_1581_ = v_isSharedCheck_1587_;
goto v_resetjp_1579_;
}
else
{
lean_inc(v_tail_1578_);
lean_inc(v_head_1577_);
lean_dec(v_a_1574_);
v___x_1580_ = lean_box(0);
v_isShared_1581_ = v_isSharedCheck_1587_;
goto v_resetjp_1579_;
}
v_resetjp_1579_:
{
lean_object* v___x_1582_; lean_object* v___x_1584_; 
lean_inc(v_projs_1573_);
v___x_1582_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1582_, 0, v_head_1577_);
lean_ctor_set(v___x_1582_, 1, v_projs_1573_);
if (v_isShared_1581_ == 0)
{
lean_ctor_set(v___x_1580_, 1, v_a_1575_);
lean_ctor_set(v___x_1580_, 0, v___x_1582_);
v___x_1584_ = v___x_1580_;
goto v_reusejp_1583_;
}
else
{
lean_object* v_reuseFailAlloc_1586_; 
v_reuseFailAlloc_1586_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1586_, 0, v___x_1582_);
lean_ctor_set(v_reuseFailAlloc_1586_, 1, v_a_1575_);
v___x_1584_ = v_reuseFailAlloc_1586_;
goto v_reusejp_1583_;
}
v_reusejp_1583_:
{
v_a_1574_ = v_tail_1578_;
v_a_1575_ = v___x_1584_;
goto _start;
}
}
}
else
{
lean_object* v___x_1576_; 
lean_dec(v_projs_1573_);
v___x_1576_ = l_List_reverse___redArg(v_a_1575_);
return v___x_1576_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop(lean_object* v_env_1588_, lean_object* v_opts_1589_, lean_object* v_ns_1590_, lean_object* v_openDecls_1591_, lean_object* v_extractionResult_1592_, lean_object* v_id_1593_, lean_object* v_projs_1594_){
_start:
{
if (lean_obj_tag(v_id_1593_) == 1)
{
lean_object* v_pre_1595_; lean_object* v_str_1596_; lean_object* v_imported_1597_; lean_object* v_ctx_1598_; lean_object* v_scopes_1599_; lean_object* v___x_1600_; lean_object* v_id_1601_; uint8_t v___y_1603_; lean_object* v___y_1604_; uint8_t v___y_1615_; lean_object* v___y_1616_; lean_object* v___y_1617_; uint8_t v___y_1623_; 
v_pre_1595_ = lean_ctor_get(v_id_1593_, 0);
lean_inc(v_pre_1595_);
v_str_1596_ = lean_ctor_get(v_id_1593_, 1);
lean_inc_ref(v_str_1596_);
v_imported_1597_ = lean_ctor_get(v_extractionResult_1592_, 1);
v_ctx_1598_ = lean_ctor_get(v_extractionResult_1592_, 2);
v_scopes_1599_ = lean_ctor_get(v_extractionResult_1592_, 3);
lean_inc(v_scopes_1599_);
lean_inc(v_ctx_1598_);
lean_inc(v_imported_1597_);
v___x_1600_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1600_, 0, v_id_1593_);
lean_ctor_set(v___x_1600_, 1, v_imported_1597_);
lean_ctor_set(v___x_1600_, 2, v_ctx_1598_);
lean_ctor_set(v___x_1600_, 3, v_scopes_1599_);
v_id_1601_ = l_Lean_MacroScopesView_review(v___x_1600_);
if (lean_obj_tag(v_id_1601_) == 1)
{
lean_object* v_str_1635_; uint8_t v___x_1636_; 
v_str_1635_ = lean_ctor_get(v_id_1601_, 1);
lean_inc_ref(v_str_1635_);
v___x_1636_ = l_Lean_isReservedNameCandidate(v_env_1588_, v_str_1635_);
v___y_1623_ = v___x_1636_;
goto v___jp_1622_;
}
else
{
uint8_t v___x_1637_; 
v___x_1637_ = 0;
v___y_1623_ = v___x_1637_;
goto v___jp_1622_;
}
v___jp_1602_:
{
lean_object* v_resolvedIds_1605_; uint8_t v___x_1606_; lean_object* v___x_1607_; lean_object* v_resolvedIds_1608_; 
lean_inc(v_openDecls_1591_);
lean_inc(v_id_1601_);
v_resolvedIds_1605_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveOpenDecls(v_env_1588_, v_opts_1589_, v___y_1603_, v_id_1601_, v_openDecls_1591_, v___y_1604_);
v___x_1606_ = l_Lean_Name_isAtomic(v_id_1601_);
v___x_1607_ = l_Lean_getAliases(v_env_1588_, v_id_1601_, v___x_1606_);
lean_dec(v_id_1601_);
v_resolvedIds_1608_ = l_List_appendTR___redArg(v___x_1607_, v_resolvedIds_1605_);
if (!lean_is_scalar(v_resolvedIds_1608_))
{
lean_object* v___x_1611_; lean_object* v___x_1612_; lean_object* v___x_1613_; 
lean_dec_ref(v_str_1596_);
lean_dec(v_pre_1595_);
lean_dec(v_openDecls_1591_);
lean_dec(v_ns_1590_);
v___x_1611_ = l_List_eraseDups___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__0(v_resolvedIds_1608_);
v___x_1612_ = lean_box(0);
v___x_1613_ = l_List_mapTR_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__1(v_projs_1594_, v___x_1611_, v___x_1612_);
return v___x_1613_;
}
else
{
lean_object* v___x_1609_; 
v___x_1609_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1609_, 0, v_str_1596_);
lean_ctor_set(v___x_1609_, 1, v_projs_1594_);
v_id_1593_ = v_pre_1595_;
v_projs_1594_ = v___x_1609_;
goto _start;
}
}
v___jp_1614_:
{
lean_object* v___x_1618_; 
lean_inc(v_id_1601_);
v___x_1618_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolvePrivateName(v_env_1588_, v_opts_1589_, v___y_1615_, v_id_1601_);
if (lean_obj_tag(v___x_1618_) == 1)
{
lean_object* v_val_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; 
v_val_1619_ = lean_ctor_get(v___x_1618_, 0);
lean_inc(v_val_1619_);
lean_dec_ref_known(v___x_1618_, 1);
v___x_1620_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1620_, 0, v_val_1619_);
lean_ctor_set(v___x_1620_, 1, v___y_1616_);
v___x_1621_ = l_List_appendTR___redArg(v___x_1620_, v___y_1617_);
v___y_1603_ = v___y_1615_;
v___y_1604_ = v___x_1621_;
goto v___jp_1602_;
}
else
{
lean_dec(v___x_1618_);
lean_dec(v___y_1616_);
v___y_1603_ = v___y_1615_;
v___y_1604_ = v___y_1617_;
goto v___jp_1602_;
}
}
v___jp_1622_:
{
lean_object* v___x_1624_; 
lean_inc(v_ns_1590_);
lean_inc(v_id_1601_);
v___x_1624_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveUsingNamespace(v_env_1588_, v_opts_1589_, v___y_1623_, v_id_1601_, v_ns_1590_);
if (!lean_is_scalar(v___x_1624_))
{
lean_object* v___x_1632_; lean_object* v___x_1633_; lean_object* v___x_1634_; 
lean_dec(v_id_1601_);
lean_dec_ref(v_str_1596_);
lean_dec(v_pre_1595_);
lean_dec(v_openDecls_1591_);
lean_dec(v_ns_1590_);
v___x_1632_ = l_List_eraseDups___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__0(v___x_1624_);
v___x_1633_ = lean_box(0);
v___x_1634_ = l_List_mapTR_loop___at___00__private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop_spec__1(v_projs_1594_, v___x_1632_, v___x_1633_);
return v___x_1634_;
}
else
{
lean_object* v___x_1625_; 
lean_inc(v_id_1601_);
v___x_1625_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveExact(v_env_1588_, v_opts_1589_, v___y_1623_, v_id_1601_);
if (!lean_is_scalar(v___x_1625_))
{
lean_object* v_val_1628_; lean_object* v___x_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; 
lean_dec(v_id_1601_);
lean_dec_ref(v_str_1596_);
lean_dec(v_pre_1595_);
lean_dec(v_openDecls_1591_);
lean_dec(v_ns_1590_);
v_val_1628_ = lean_ctor_get(v___x_1625_, 0);
lean_inc(v_val_1628_);
lean_dec_ref_known(v___x_1625_, 1);
v___x_1629_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1629_, 0, v_val_1628_);
lean_ctor_set(v___x_1629_, 1, v_projs_1594_);
v___x_1630_ = lean_box(0);
v___x_1631_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1631_, 0, v___x_1629_);
lean_ctor_set(v___x_1631_, 1, v___x_1630_);
return v___x_1631_;
}
else
{
uint8_t v___x_1626_; 
v___x_1626_ = l___private_Lean_ResolveName_0__Lean_ResolveName_containsDeclOrReserved(v_env_1588_, v___y_1623_, v_id_1601_);
if (v___x_1626_ == 0)
{
v___y_1615_ = v___y_1623_;
v___y_1616_ = v___x_1624_;
v___y_1617_ = v___x_1624_;
goto v___jp_1614_;
}
else
{
lean_object* v___x_1627_; 
lean_inc(v_id_1601_);
v___x_1627_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1627_, 0, v_id_1601_);
lean_ctor_set(v___x_1627_, 1, v___x_1624_);
v___y_1615_ = v___y_1623_;
v___y_1616_ = v___x_1624_;
v___y_1617_ = v___x_1627_;
goto v___jp_1614_;
}
}
}
}
}
else
{
lean_object* v___x_1638_; 
lean_dec(v_projs_1594_);
lean_dec(v_id_1593_);
lean_dec(v_openDecls_1591_);
lean_dec(v_ns_1590_);
v___x_1638_ = lean_box(0);
return v___x_1638_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop___boxed(lean_object* v_env_1639_, lean_object* v_opts_1640_, lean_object* v_ns_1641_, lean_object* v_openDecls_1642_, lean_object* v_extractionResult_1643_, lean_object* v_id_1644_, lean_object* v_projs_1645_){
_start:
{
lean_object* v_res_1646_; 
v_res_1646_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop(v_env_1639_, v_opts_1640_, v_ns_1641_, v_openDecls_1642_, v_extractionResult_1643_, v_id_1644_, v_projs_1645_);
lean_dec_ref(v_extractionResult_1643_);
lean_dec_ref(v_opts_1640_);
lean_dec_ref(v_env_1639_);
return v_res_1646_;
}
}
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveGlobalName(lean_object* v_env_1647_, lean_object* v_opts_1648_, lean_object* v_ns_1649_, lean_object* v_openDecls_1650_, lean_object* v_id_1651_){
_start:
{
lean_object* v_extractionResult_1652_; lean_object* v_name_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; 
v_extractionResult_1652_ = l_Lean_extractMacroScopes(v_id_1651_);
v_name_1653_ = lean_ctor_get(v_extractionResult_1652_, 0);
lean_inc(v_name_1653_);
v___x_1654_ = lean_box(0);
v___x_1655_ = l___private_Lean_ResolveName_0__Lean_ResolveName_resolveGlobalName_loop(v_env_1647_, v_opts_1648_, v_ns_1649_, v_openDecls_1650_, v_extractionResult_1652_, v_name_1653_, v___x_1654_);
lean_dec_ref(v_extractionResult_1652_);
return v___x_1655_;
}
}
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveGlobalName___boxed(lean_object* v_env_1656_, lean_object* v_opts_1657_, lean_object* v_ns_1658_, lean_object* v_openDecls_1659_, lean_object* v_id_1660_){
_start:
{
lean_object* v_res_1661_; 
v_res_1661_ = l_Lean_ResolveName_resolveGlobalName(v_env_1656_, v_opts_1657_, v_ns_1658_, v_openDecls_1659_, v_id_1660_);
lean_dec_ref(v_opts_1657_);
lean_dec_ref(v_env_1656_);
return v_res_1661_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_ResolveName_resolveNamespaceUsingScope_x3f_spec__0(lean_object* v_msg_1662_){
_start:
{
lean_object* v___x_1663_; lean_object* v___x_1664_; 
v___x_1663_ = lean_box(0);
v___x_1664_ = lean_panic_fn_borrowed(v___x_1663_, v_msg_1662_);
return v___x_1664_;
}
}
static lean_object* _init_l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__3(void){
_start:
{
lean_object* v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; lean_object* v___x_1673_; 
v___x_1668_ = ((lean_object*)(l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__2));
v___x_1669_ = lean_unsigned_to_nat(9u);
v___x_1670_ = lean_unsigned_to_nat(258u);
v___x_1671_ = ((lean_object*)(l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__1));
v___x_1672_ = ((lean_object*)(l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__0));
v___x_1673_ = l_mkPanicMessageWithDecl(v___x_1672_, v___x_1671_, v___x_1670_, v___x_1669_, v___x_1668_);
return v___x_1673_;
}
}
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveNamespaceUsingScope_x3f(lean_object* v_env_1674_, lean_object* v_n_1675_, lean_object* v_ns_1676_){
_start:
{
switch(lean_obj_tag(v_ns_1676_))
{
case 1:
{
lean_object* v_pre_1677_; lean_object* v___x_1678_; uint8_t v___x_1679_; 
v_pre_1677_ = lean_ctor_get(v_ns_1676_, 0);
lean_inc(v_pre_1677_);
lean_inc(v_n_1675_);
v___x_1678_ = l_Lean_Name_append(v_ns_1676_, v_n_1675_);
v___x_1679_ = l_Lean_Environment_isNamespace(v_env_1674_, v___x_1678_);
if (v___x_1679_ == 0)
{
lean_dec(v___x_1678_);
v_ns_1676_ = v_pre_1677_;
goto _start;
}
else
{
lean_object* v___x_1681_; 
lean_dec(v_pre_1677_);
lean_dec(v_n_1675_);
v___x_1681_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1681_, 0, v___x_1678_);
return v___x_1681_;
}
}
case 0:
{
lean_object* v___x_1682_; lean_object* v_n_1683_; uint8_t v___x_1684_; 
v___x_1682_ = l_Lean_rootNamespace;
v_n_1683_ = l_Lean_Name_replacePrefix(v_n_1675_, v___x_1682_, v_ns_1676_);
v___x_1684_ = l_Lean_Environment_isNamespace(v_env_1674_, v_n_1683_);
if (v___x_1684_ == 0)
{
lean_object* v___x_1685_; 
lean_dec(v_n_1683_);
v___x_1685_ = lean_box(0);
return v___x_1685_;
}
else
{
lean_object* v___x_1686_; 
v___x_1686_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1686_, 0, v_n_1683_);
return v___x_1686_;
}
}
default: 
{
lean_object* v___x_1687_; lean_object* v___x_1688_; 
lean_dec(v_ns_1676_);
lean_dec(v_n_1675_);
v___x_1687_ = lean_obj_once(&l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__3, &l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__3_once, _init_l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__3);
v___x_1688_ = l_panic___at___00Lean_ResolveName_resolveNamespaceUsingScope_x3f_spec__0(v___x_1687_);
return v___x_1688_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___boxed(lean_object* v_env_1689_, lean_object* v_n_1690_, lean_object* v_ns_1691_){
_start:
{
lean_object* v_res_1692_; 
v_res_1692_ = l_Lean_ResolveName_resolveNamespaceUsingScope_x3f(v_env_1689_, v_n_1690_, v_ns_1691_);
lean_dec_ref(v_env_1689_);
return v_res_1692_;
}
}
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveNamespaceUsingOpenDecls(lean_object* v_env_1693_, lean_object* v_n_1694_, lean_object* v_x_1695_){
_start:
{
if (!lean_is_scalar(v_x_1695_))
{
lean_object* v_head_1697_; 
v_head_1697_ = lean_ctor_get(v_x_1695_, 0);
if (lean_obj_tag(v_head_1697_) == 0)
{
lean_object* v_tail_1698_; lean_object* v___x_1700_; uint8_t v_isShared_1701_; uint8_t v_isSharedCheck_1713_; 
lean_inc_ref(v_head_1697_);
v_tail_1698_ = lean_ctor_get(v_x_1695_, 1);
v_isSharedCheck_1713_ = !lean_is_exclusive(v_x_1695_);
if (v_isSharedCheck_1713_ == 0)
{
lean_object* v_unused_1714_; 
v_unused_1714_ = lean_ctor_get(v_x_1695_, 0);
lean_dec(v_unused_1714_);
v___x_1700_ = v_x_1695_;
v_isShared_1701_ = v_isSharedCheck_1713_;
goto v_resetjp_1699_;
}
else
{
lean_inc(v_tail_1698_);
lean_dec(v_x_1695_);
v___x_1700_ = lean_box(0);
v_isShared_1701_ = v_isSharedCheck_1713_;
goto v_resetjp_1699_;
}
v_resetjp_1699_:
{
lean_object* v_ns_1702_; lean_object* v_except_1703_; lean_object* v___x_1704_; uint8_t v___x_1705_; 
v_ns_1702_ = lean_ctor_get(v_head_1697_, 0);
lean_inc(v_ns_1702_);
v_except_1703_ = lean_ctor_get(v_head_1697_, 1);
lean_inc(v_except_1703_);
lean_dec_ref_known(v_head_1697_, 2);
lean_inc(v_n_1694_);
v___x_1704_ = l_Lean_Name_append(v_ns_1702_, v_n_1694_);
v___x_1705_ = l_Lean_Environment_isNamespace(v_env_1693_, v___x_1704_);
if (v___x_1705_ == 0)
{
lean_dec(v___x_1704_);
lean_dec(v_except_1703_);
lean_del_object(v___x_1700_);
v_x_1695_ = v_tail_1698_;
goto _start;
}
else
{
uint8_t v___x_1707_; 
v___x_1707_ = l_List_elem___at___00Lean_addAliasEntry_spec__2(v_n_1694_, v_except_1703_);
lean_dec(v_except_1703_);
if (v___x_1707_ == 0)
{
lean_object* v___x_1708_; lean_object* v___x_1710_; 
v___x_1708_ = l_Lean_ResolveName_resolveNamespaceUsingOpenDecls(v_env_1693_, v_n_1694_, v_tail_1698_);
if (v_isShared_1701_ == 0)
{
lean_ctor_set(v___x_1700_, 1, v___x_1708_);
lean_ctor_set(v___x_1700_, 0, v___x_1704_);
v___x_1710_ = v___x_1700_;
goto v_reusejp_1709_;
}
else
{
lean_object* v_reuseFailAlloc_1711_; 
v_reuseFailAlloc_1711_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1711_, 0, v___x_1704_);
lean_ctor_set(v_reuseFailAlloc_1711_, 1, v___x_1708_);
v___x_1710_ = v_reuseFailAlloc_1711_;
goto v_reusejp_1709_;
}
v_reusejp_1709_:
{
return v___x_1710_;
}
}
else
{
lean_dec(v___x_1704_);
lean_del_object(v___x_1700_);
v_x_1695_ = v_tail_1698_;
goto _start;
}
}
}
}
else
{
lean_object* v_tail_1715_; 
v_tail_1715_ = lean_ctor_get(v_x_1695_, 1);
lean_inc(v_tail_1715_);
lean_dec_ref_known(v_x_1695_, 2);
v_x_1695_ = v_tail_1715_;
goto _start;
}
}
else
{
lean_object* v___x_1696_; 
lean_dec(v_n_1694_);
v___x_1696_ = lean_box(0);
return v___x_1696_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveNamespaceUsingOpenDecls___boxed(lean_object* v_env_1717_, lean_object* v_n_1718_, lean_object* v_x_1719_){
_start:
{
lean_object* v_res_1720_; 
v_res_1720_ = l_Lean_ResolveName_resolveNamespaceUsingOpenDecls(v_env_1717_, v_n_1718_, v_x_1719_);
lean_dec_ref(v_env_1717_);
return v_res_1720_;
}
}
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveNamespace(lean_object* v_env_1721_, lean_object* v_ns_1722_, lean_object* v_openDecls_1723_, lean_object* v_id_1724_){
_start:
{
lean_object* v___x_1725_; 
lean_inc(v_id_1724_);
v___x_1725_ = l_Lean_ResolveName_resolveNamespaceUsingScope_x3f(v_env_1721_, v_id_1724_, v_ns_1722_);
if (!lean_is_scalar(v___x_1725_))
{
lean_object* v_val_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; 
v_val_1727_ = lean_ctor_get(v___x_1725_, 0);
lean_inc(v_val_1727_);
lean_dec_ref_known(v___x_1725_, 1);
v___x_1728_ = l_Lean_ResolveName_resolveNamespaceUsingOpenDecls(v_env_1721_, v_id_1724_, v_openDecls_1723_);
v___x_1729_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1729_, 0, v_val_1727_);
lean_ctor_set(v___x_1729_, 1, v___x_1728_);
return v___x_1729_;
}
else
{
lean_object* v___x_1726_; 
v___x_1726_ = l_Lean_ResolveName_resolveNamespaceUsingOpenDecls(v_env_1721_, v_id_1724_, v_openDecls_1723_);
return v___x_1726_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ResolveName_resolveNamespace___boxed(lean_object* v_env_1730_, lean_object* v_ns_1731_, lean_object* v_openDecls_1732_, lean_object* v_id_1733_){
_start:
{
lean_object* v_res_1734_; 
v_res_1734_ = l_Lean_ResolveName_resolveNamespace(v_env_1730_, v_ns_1731_, v_openDecls_1732_, v_id_1733_);
lean_dec_ref(v_env_1730_);
return v_res_1734_;
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadResolveNameOfMonadLift___redArg(lean_object* v_inst_1735_, lean_object* v_inst_1736_){
_start:
{
lean_object* v_getCurrNamespace_1737_; lean_object* v_getOpenDecls_1738_; lean_object* v___x_1740_; uint8_t v_isShared_1741_; uint8_t v_isSharedCheck_1747_; 
v_getCurrNamespace_1737_ = lean_ctor_get(v_inst_1736_, 0);
v_getOpenDecls_1738_ = lean_ctor_get(v_inst_1736_, 1);
v_isSharedCheck_1747_ = !lean_is_exclusive(v_inst_1736_);
if (v_isSharedCheck_1747_ == 0)
{
v___x_1740_ = v_inst_1736_;
v_isShared_1741_ = v_isSharedCheck_1747_;
goto v_resetjp_1739_;
}
else
{
lean_inc(v_getOpenDecls_1738_);
lean_inc(v_getCurrNamespace_1737_);
lean_dec(v_inst_1736_);
v___x_1740_ = lean_box(0);
v_isShared_1741_ = v_isSharedCheck_1747_;
goto v_resetjp_1739_;
}
v_resetjp_1739_:
{
lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v___x_1745_; 
lean_inc(v_inst_1735_);
v___x_1742_ = lean_apply_2(v_inst_1735_, lean_box(0), v_getCurrNamespace_1737_);
v___x_1743_ = lean_apply_2(v_inst_1735_, lean_box(0), v_getOpenDecls_1738_);
if (v_isShared_1741_ == 0)
{
lean_ctor_set(v___x_1740_, 1, v___x_1743_);
lean_ctor_set(v___x_1740_, 0, v___x_1742_);
v___x_1745_ = v___x_1740_;
goto v_reusejp_1744_;
}
else
{
lean_object* v_reuseFailAlloc_1746_; 
v_reuseFailAlloc_1746_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1746_, 0, v___x_1742_);
lean_ctor_set(v_reuseFailAlloc_1746_, 1, v___x_1743_);
v___x_1745_ = v_reuseFailAlloc_1746_;
goto v_reusejp_1744_;
}
v_reusejp_1744_:
{
return v___x_1745_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instMonadResolveNameOfMonadLift(lean_object* v_m_1748_, lean_object* v_n_1749_, lean_object* v_inst_1750_, lean_object* v_inst_1751_){
_start:
{
lean_object* v___x_1752_; 
v___x_1752_ = l_Lean_instMonadResolveNameOfMonadLift___redArg(v_inst_1750_, v_inst_1751_);
return v___x_1752_;
}
}
static lean_object* _init_l_Lean_checkPrivateInPublic___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1754_; lean_object* v___x_1755_; 
v___x_1754_ = ((lean_object*)(l_Lean_checkPrivateInPublic___redArg___lam__0___closed__0));
v___x_1755_ = l_Lean_stringToMessageData(v___x_1754_);
return v___x_1755_;
}
}
static lean_object* _init_l_Lean_checkPrivateInPublic___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_1757_; lean_object* v___x_1758_; 
v___x_1757_ = ((lean_object*)(l_Lean_checkPrivateInPublic___redArg___lam__0___closed__2));
v___x_1758_ = l_Lean_stringToMessageData(v___x_1757_);
return v___x_1758_;
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___redArg___lam__0(lean_object* v_____do__lift_1759_, lean_object* v_toPure_1760_, lean_object* v_id_1761_, lean_object* v_inst_1762_, lean_object* v_inst_1763_, lean_object* v_inst_1764_, lean_object* v_inst_1765_, uint8_t v_____do__lift_1766_){
_start:
{
uint8_t v_isExporting_1770_; 
v_isExporting_1770_ = lean_ctor_get_uint8(v_____do__lift_1759_, sizeof(void*)*13);
if (v_isExporting_1770_ == 0)
{
lean_dec_ref(v_inst_1765_);
lean_dec(v_inst_1764_);
lean_dec_ref(v_inst_1763_);
lean_dec_ref(v_inst_1762_);
lean_dec(v_id_1761_);
goto v___jp_1767_;
}
else
{
uint8_t v___x_1771_; 
v___x_1771_ = l_Lean_isPrivateName(v_id_1761_);
if (v___x_1771_ == 0)
{
lean_dec_ref(v_inst_1765_);
lean_dec(v_inst_1764_);
lean_dec_ref(v_inst_1763_);
lean_dec_ref(v_inst_1762_);
lean_dec(v_id_1761_);
goto v___jp_1767_;
}
else
{
if (v_____do__lift_1766_ == 0)
{
lean_dec_ref(v_inst_1765_);
lean_dec(v_inst_1764_);
lean_dec_ref(v_inst_1763_);
lean_dec_ref(v_inst_1762_);
lean_dec(v_id_1761_);
goto v___jp_1767_;
}
else
{
lean_object* v___x_1772_; uint8_t v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; 
lean_dec(v_toPure_1760_);
v___x_1772_ = lean_obj_once(&l_Lean_checkPrivateInPublic___redArg___lam__0___closed__1, &l_Lean_checkPrivateInPublic___redArg___lam__0___closed__1_once, _init_l_Lean_checkPrivateInPublic___redArg___lam__0___closed__1);
v___x_1773_ = 0;
v___x_1774_ = l_Lean_MessageData_ofConstName(v_id_1761_, v___x_1773_);
v___x_1775_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1775_, 0, v___x_1772_);
lean_ctor_set(v___x_1775_, 1, v___x_1774_);
v___x_1776_ = lean_obj_once(&l_Lean_checkPrivateInPublic___redArg___lam__0___closed__3, &l_Lean_checkPrivateInPublic___redArg___lam__0___closed__3_once, _init_l_Lean_checkPrivateInPublic___redArg___lam__0___closed__3);
v___x_1777_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1777_, 0, v___x_1775_);
lean_ctor_set(v___x_1777_, 1, v___x_1776_);
v___x_1778_ = l_Lean_logWarning___redArg(v_inst_1762_, v_inst_1763_, v_inst_1764_, v_inst_1765_, v___x_1777_);
return v___x_1778_;
}
}
}
v___jp_1767_:
{
lean_object* v___x_1768_; lean_object* v___x_1769_; 
v___x_1768_ = lean_box(0);
v___x_1769_ = lean_apply_2(v_toPure_1760_, lean_box(0), v___x_1768_);
return v___x_1769_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___redArg___lam__0___boxed(lean_object* v_____do__lift_1779_, lean_object* v_toPure_1780_, lean_object* v_id_1781_, lean_object* v_inst_1782_, lean_object* v_inst_1783_, lean_object* v_inst_1784_, lean_object* v_inst_1785_, lean_object* v_____do__lift_1786_){
_start:
{
uint8_t v_____do__lift_199__boxed_1787_; lean_object* v_res_1788_; 
v_____do__lift_199__boxed_1787_ = lean_unbox(v_____do__lift_1786_);
v_res_1788_ = l_Lean_checkPrivateInPublic___redArg___lam__0(v_____do__lift_1779_, v_toPure_1780_, v_id_1781_, v_inst_1782_, v_inst_1783_, v_inst_1784_, v_inst_1785_, v_____do__lift_199__boxed_1787_);
lean_dec_ref(v_____do__lift_1779_);
return v_res_1788_;
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___redArg___lam__1(lean_object* v_toPure_1789_, lean_object* v_id_1790_, lean_object* v_inst_1791_, lean_object* v_inst_1792_, lean_object* v_inst_1793_, lean_object* v_inst_1794_, lean_object* v___x_1795_, lean_object* v_toBind_1796_, lean_object* v_____do__lift_1797_){
_start:
{
lean_object* v___f_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; 
lean_inc_ref(v_inst_1794_);
lean_inc_ref(v_inst_1791_);
v___f_1798_ = lean_alloc_closure((void*)(l_Lean_checkPrivateInPublic___redArg___lam__0___boxed), 8, 7);
lean_closure_set(v___f_1798_, 0, v_____do__lift_1797_);
lean_closure_set(v___f_1798_, 1, v_toPure_1789_);
lean_closure_set(v___f_1798_, 2, v_id_1790_);
lean_closure_set(v___f_1798_, 3, v_inst_1791_);
lean_closure_set(v___f_1798_, 4, v_inst_1792_);
lean_closure_set(v___f_1798_, 5, v_inst_1793_);
lean_closure_set(v___f_1798_, 6, v_inst_1794_);
v___x_1799_ = l_Lean_ResolveName_backward_privateInPublic_warn;
v___x_1800_ = l_Lean_Option_getM___redArg(v_inst_1791_, v_inst_1794_, v___x_1795_, v___x_1799_);
v___x_1801_ = lean_apply_4(v_toBind_1796_, lean_box(0), lean_box(0), v___x_1800_, v___f_1798_);
return v___x_1801_;
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic___redArg(lean_object* v_inst_1802_, lean_object* v_inst_1803_, lean_object* v_inst_1804_, lean_object* v_inst_1805_, lean_object* v_inst_1806_, lean_object* v_id_1807_){
_start:
{
lean_object* v___x_1808_; lean_object* v_toApplicative_1809_; lean_object* v_toBind_1810_; lean_object* v_getEnv_1811_; lean_object* v_toPure_1812_; lean_object* v___f_1813_; lean_object* v___x_1814_; 
v___x_1808_ = l_Lean_KVMap_instValueBool;
v_toApplicative_1809_ = lean_ctor_get(v_inst_1802_, 0);
v_toBind_1810_ = lean_ctor_get(v_inst_1802_, 1);
lean_inc_n(v_toBind_1810_, 2);
v_getEnv_1811_ = lean_ctor_get(v_inst_1803_, 0);
lean_inc(v_getEnv_1811_);
lean_dec_ref(v_inst_1803_);
v_toPure_1812_ = lean_ctor_get(v_toApplicative_1809_, 1);
lean_inc(v_toPure_1812_);
v___f_1813_ = lean_alloc_closure((void*)(l_Lean_checkPrivateInPublic___redArg___lam__1), 9, 8);
lean_closure_set(v___f_1813_, 0, v_toPure_1812_);
lean_closure_set(v___f_1813_, 1, v_id_1807_);
lean_closure_set(v___f_1813_, 2, v_inst_1802_);
lean_closure_set(v___f_1813_, 3, v_inst_1805_);
lean_closure_set(v___f_1813_, 4, v_inst_1806_);
lean_closure_set(v___f_1813_, 5, v_inst_1804_);
lean_closure_set(v___f_1813_, 6, v___x_1808_);
lean_closure_set(v___f_1813_, 7, v_toBind_1810_);
v___x_1814_ = lean_apply_4(v_toBind_1810_, lean_box(0), lean_box(0), v_getEnv_1811_, v___f_1813_);
return v___x_1814_;
}
}
LEAN_EXPORT lean_object* l_Lean_checkPrivateInPublic(lean_object* v_m_1815_, lean_object* v_inst_1816_, lean_object* v_inst_1817_, lean_object* v_inst_1818_, lean_object* v_inst_1819_, lean_object* v_inst_1820_, lean_object* v_id_1821_){
_start:
{
lean_object* v___x_1822_; 
v___x_1822_ = l_Lean_checkPrivateInPublic___redArg(v_inst_1816_, v_inst_1817_, v_inst_1818_, v_inst_1819_, v_inst_1820_, v_id_1821_);
return v___x_1822_;
}
}
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg___lam__0(lean_object* v_env_1823_, lean_object* v_n_1824_, lean_object* v_toPure_1825_, uint8_t v___y_1826_, uint8_t v___x_1827_, lean_object* v_____r_1828_){
_start:
{
lean_object* v___x_1829_; 
v___x_1829_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1823_, v_n_1824_);
if (!lean_is_scalar(v___x_1829_))
{
lean_object* v_val_1832_; lean_object* v___x_1833_; uint8_t v_isModule_1834_; 
v_val_1832_ = lean_ctor_get(v___x_1829_, 0);
lean_inc(v_val_1832_);
lean_dec_ref_known(v___x_1829_, 1);
v___x_1833_ = l_Lean_Environment_header(v_env_1823_);
v_isModule_1834_ = lean_ctor_get_uint8(v___x_1833_, sizeof(void*)*8 + 4);
if (v_isModule_1834_ == 0)
{
lean_object* v___x_1835_; lean_object* v___x_1836_; 
lean_dec_ref(v___x_1833_);
lean_dec(v_val_1832_);
v___x_1835_ = lean_box(v___x_1827_);
v___x_1836_ = lean_apply_2(v_toPure_1825_, lean_box(0), v___x_1835_);
return v___x_1836_;
}
else
{
lean_object* v_modules_1837_; lean_object* v___x_1838_; uint8_t v___x_1839_; 
v_modules_1837_ = lean_ctor_get(v___x_1833_, 3);
lean_inc_ref(v_modules_1837_);
lean_dec_ref(v___x_1833_);
v___x_1838_ = lean_array_get_size(v_modules_1837_);
v___x_1839_ = lean_nat_dec_lt(v_val_1832_, v___x_1838_);
if (v___x_1839_ == 0)
{
lean_object* v___x_1840_; lean_object* v___x_1841_; 
lean_dec_ref(v_modules_1837_);
lean_dec(v_val_1832_);
v___x_1840_ = lean_box(v_isModule_1834_);
v___x_1841_ = lean_apply_2(v_toPure_1825_, lean_box(0), v___x_1840_);
return v___x_1841_;
}
else
{
lean_object* v___x_1842_; lean_object* v_toImport_1843_; uint8_t v_importAll_1844_; 
v___x_1842_ = lean_array_fget(v_modules_1837_, v_val_1832_);
lean_dec(v_val_1832_);
lean_dec_ref(v_modules_1837_);
v_toImport_1843_ = lean_ctor_get(v___x_1842_, 0);
lean_inc_ref(v_toImport_1843_);
lean_dec(v___x_1842_);
v_importAll_1844_ = lean_ctor_get_uint8(v_toImport_1843_, sizeof(void*)*1);
lean_dec_ref(v_toImport_1843_);
if (v_importAll_1844_ == 0)
{
lean_object* v___x_1845_; lean_object* v___x_1846_; 
v___x_1845_ = lean_box(v_isModule_1834_);
v___x_1846_ = lean_apply_2(v_toPure_1825_, lean_box(0), v___x_1845_);
return v___x_1846_;
}
else
{
lean_object* v___x_1847_; lean_object* v___x_1848_; 
v___x_1847_ = lean_box(v___y_1826_);
v___x_1848_ = lean_apply_2(v_toPure_1825_, lean_box(0), v___x_1847_);
return v___x_1848_;
}
}
}
}
else
{
lean_object* v___x_1830_; lean_object* v___x_1831_; 
v___x_1830_ = lean_box(v___y_1826_);
v___x_1831_ = lean_apply_2(v_toPure_1825_, lean_box(0), v___x_1830_);
return v___x_1831_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg___lam__0___boxed(lean_object* v_env_1849_, lean_object* v_n_1850_, lean_object* v_toPure_1851_, lean_object* v___y_1852_, lean_object* v___x_1853_, lean_object* v_____r_1854_){
_start:
{
uint8_t v___y_382__boxed_1855_; uint8_t v___x_383__boxed_1856_; lean_object* v_res_1857_; 
v___y_382__boxed_1855_ = lean_unbox(v___y_1852_);
v___x_383__boxed_1856_ = lean_unbox(v___x_1853_);
v_res_1857_ = l_Lean_isInaccessiblePrivateName___redArg___lam__0(v_env_1849_, v_n_1850_, v_toPure_1851_, v___y_382__boxed_1855_, v___x_383__boxed_1856_, v_____r_1854_);
lean_dec(v_n_1850_);
lean_dec_ref(v_env_1849_);
return v_res_1857_;
}
}
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg___lam__1(lean_object* v_env_1858_, lean_object* v_n_1859_, lean_object* v_toPure_1860_, uint8_t v___x_1861_, lean_object* v_inst_1862_, lean_object* v_inst_1863_, lean_object* v_inst_1864_, lean_object* v_inst_1865_, lean_object* v_inst_1866_, lean_object* v_toBind_1867_, uint8_t v___y_1868_, uint8_t v_____do__lift_1869_){
_start:
{
uint8_t v___y_1871_; uint8_t v_isExporting_1877_; 
v_isExporting_1877_ = lean_ctor_get_uint8(v_env_1858_, sizeof(void*)*13);
if (v_isExporting_1877_ == 0)
{
v___y_1871_ = v___y_1868_;
goto v___jp_1870_;
}
else
{
if (v_____do__lift_1869_ == 0)
{
lean_object* v___x_1878_; lean_object* v___x_1879_; 
lean_dec(v_toBind_1867_);
lean_dec(v_inst_1866_);
lean_dec_ref(v_inst_1865_);
lean_dec_ref(v_inst_1864_);
lean_dec_ref(v_inst_1863_);
lean_dec_ref(v_inst_1862_);
lean_dec(v_n_1859_);
lean_dec_ref(v_env_1858_);
v___x_1878_ = lean_box(v___x_1861_);
v___x_1879_ = lean_apply_2(v_toPure_1860_, lean_box(0), v___x_1878_);
return v___x_1879_;
}
else
{
v___y_1871_ = v___y_1868_;
goto v___jp_1870_;
}
}
v___jp_1870_:
{
lean_object* v___x_1872_; lean_object* v___x_1873_; lean_object* v___f_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; 
v___x_1872_ = lean_box(v___y_1871_);
v___x_1873_ = lean_box(v___x_1861_);
lean_inc(v_n_1859_);
v___f_1874_ = lean_alloc_closure((void*)(l_Lean_isInaccessiblePrivateName___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_1874_, 0, v_env_1858_);
lean_closure_set(v___f_1874_, 1, v_n_1859_);
lean_closure_set(v___f_1874_, 2, v_toPure_1860_);
lean_closure_set(v___f_1874_, 3, v___x_1872_);
lean_closure_set(v___f_1874_, 4, v___x_1873_);
v___x_1875_ = l_Lean_checkPrivateInPublic___redArg(v_inst_1862_, v_inst_1863_, v_inst_1864_, v_inst_1865_, v_inst_1866_, v_n_1859_);
v___x_1876_ = lean_apply_4(v_toBind_1867_, lean_box(0), lean_box(0), v___x_1875_, v___f_1874_);
return v___x_1876_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg___lam__1___boxed(lean_object* v_env_1880_, lean_object* v_n_1881_, lean_object* v_toPure_1882_, lean_object* v___x_1883_, lean_object* v_inst_1884_, lean_object* v_inst_1885_, lean_object* v_inst_1886_, lean_object* v_inst_1887_, lean_object* v_inst_1888_, lean_object* v_toBind_1889_, lean_object* v___y_1890_, lean_object* v_____do__lift_1891_){
_start:
{
uint8_t v___x_423__boxed_1892_; uint8_t v___y_429__boxed_1893_; uint8_t v_____do__lift_430__boxed_1894_; lean_object* v_res_1895_; 
v___x_423__boxed_1892_ = lean_unbox(v___x_1883_);
v___y_429__boxed_1893_ = lean_unbox(v___y_1890_);
v_____do__lift_430__boxed_1894_ = lean_unbox(v_____do__lift_1891_);
v_res_1895_ = l_Lean_isInaccessiblePrivateName___redArg___lam__1(v_env_1880_, v_n_1881_, v_toPure_1882_, v___x_423__boxed_1892_, v_inst_1884_, v_inst_1885_, v_inst_1886_, v_inst_1887_, v_inst_1888_, v_toBind_1889_, v___y_429__boxed_1893_, v_____do__lift_430__boxed_1894_);
return v_res_1895_;
}
}
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg___lam__2(lean_object* v_n_1896_, lean_object* v_toPure_1897_, uint8_t v___x_1898_, lean_object* v_inst_1899_, lean_object* v_inst_1900_, lean_object* v_inst_1901_, lean_object* v_inst_1902_, lean_object* v_inst_1903_, lean_object* v_toBind_1904_, uint8_t v___y_1905_, lean_object* v___x_1906_, lean_object* v_env_1907_){
_start:
{
lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___f_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; 
v___x_1908_ = lean_box(v___x_1898_);
v___x_1909_ = lean_box(v___y_1905_);
lean_inc(v_toBind_1904_);
lean_inc_ref(v_inst_1901_);
lean_inc_ref(v_inst_1899_);
v___f_1910_ = lean_alloc_closure((void*)(l_Lean_isInaccessiblePrivateName___redArg___lam__1___boxed), 12, 11);
lean_closure_set(v___f_1910_, 0, v_env_1907_);
lean_closure_set(v___f_1910_, 1, v_n_1896_);
lean_closure_set(v___f_1910_, 2, v_toPure_1897_);
lean_closure_set(v___f_1910_, 3, v___x_1908_);
lean_closure_set(v___f_1910_, 4, v_inst_1899_);
lean_closure_set(v___f_1910_, 5, v_inst_1900_);
lean_closure_set(v___f_1910_, 6, v_inst_1901_);
lean_closure_set(v___f_1910_, 7, v_inst_1902_);
lean_closure_set(v___f_1910_, 8, v_inst_1903_);
lean_closure_set(v___f_1910_, 9, v_toBind_1904_);
lean_closure_set(v___f_1910_, 10, v___x_1909_);
v___x_1911_ = l_Lean_ResolveName_backward_privateInPublic;
v___x_1912_ = l_Lean_Option_getM___redArg(v_inst_1899_, v_inst_1901_, v___x_1906_, v___x_1911_);
v___x_1913_ = lean_apply_4(v_toBind_1904_, lean_box(0), lean_box(0), v___x_1912_, v___f_1910_);
return v___x_1913_;
}
}
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg___lam__2___boxed(lean_object* v_n_1914_, lean_object* v_toPure_1915_, lean_object* v___x_1916_, lean_object* v_inst_1917_, lean_object* v_inst_1918_, lean_object* v_inst_1919_, lean_object* v_inst_1920_, lean_object* v_inst_1921_, lean_object* v_toBind_1922_, lean_object* v___y_1923_, lean_object* v___x_1924_, lean_object* v_env_1925_){
_start:
{
uint8_t v___x_465__boxed_1926_; uint8_t v___y_471__boxed_1927_; lean_object* v_res_1928_; 
v___x_465__boxed_1926_ = lean_unbox(v___x_1916_);
v___y_471__boxed_1927_ = lean_unbox(v___y_1923_);
v_res_1928_ = l_Lean_isInaccessiblePrivateName___redArg___lam__2(v_n_1914_, v_toPure_1915_, v___x_465__boxed_1926_, v_inst_1917_, v_inst_1918_, v_inst_1919_, v_inst_1920_, v_inst_1921_, v_toBind_1922_, v___y_471__boxed_1927_, v___x_1924_, v_env_1925_);
return v_res_1928_;
}
}
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName___redArg(lean_object* v_inst_1929_, lean_object* v_inst_1930_, lean_object* v_inst_1931_, lean_object* v_inst_1932_, lean_object* v_inst_1933_, lean_object* v_n_1934_){
_start:
{
lean_object* v___x_1935_; uint8_t v___y_1937_; uint8_t v___x_1952_; 
v___x_1935_ = l_Lean_KVMap_instValueBool;
v___x_1952_ = l_Lean_isPrivateName(v_n_1934_);
if (v___x_1952_ == 0)
{
uint8_t v___x_1953_; 
v___x_1953_ = 1;
v___y_1937_ = v___x_1953_;
goto v___jp_1936_;
}
else
{
uint8_t v___x_1954_; 
v___x_1954_ = 0;
v___y_1937_ = v___x_1954_;
goto v___jp_1936_;
}
v___jp_1936_:
{
if (v___y_1937_ == 0)
{
lean_object* v_toApplicative_1938_; lean_object* v_toBind_1939_; lean_object* v_toPure_1940_; lean_object* v_getEnv_1941_; uint8_t v___x_1942_; lean_object* v___x_1943_; lean_object* v___x_1944_; lean_object* v___f_1945_; lean_object* v___x_1946_; 
v_toApplicative_1938_ = lean_ctor_get(v_inst_1931_, 0);
v_toBind_1939_ = lean_ctor_get(v_inst_1931_, 1);
lean_inc_n(v_toBind_1939_, 2);
v_toPure_1940_ = lean_ctor_get(v_toApplicative_1938_, 1);
lean_inc(v_toPure_1940_);
v_getEnv_1941_ = lean_ctor_get(v_inst_1932_, 0);
lean_inc(v_getEnv_1941_);
v___x_1942_ = 1;
v___x_1943_ = lean_box(v___x_1942_);
v___x_1944_ = lean_box(v___y_1937_);
v___f_1945_ = lean_alloc_closure((void*)(l_Lean_isInaccessiblePrivateName___redArg___lam__2___boxed), 12, 11);
lean_closure_set(v___f_1945_, 0, v_n_1934_);
lean_closure_set(v___f_1945_, 1, v_toPure_1940_);
lean_closure_set(v___f_1945_, 2, v___x_1943_);
lean_closure_set(v___f_1945_, 3, v_inst_1931_);
lean_closure_set(v___f_1945_, 4, v_inst_1932_);
lean_closure_set(v___f_1945_, 5, v_inst_1933_);
lean_closure_set(v___f_1945_, 6, v_inst_1929_);
lean_closure_set(v___f_1945_, 7, v_inst_1930_);
lean_closure_set(v___f_1945_, 8, v_toBind_1939_);
lean_closure_set(v___f_1945_, 9, v___x_1944_);
lean_closure_set(v___f_1945_, 10, v___x_1935_);
v___x_1946_ = lean_apply_4(v_toBind_1939_, lean_box(0), lean_box(0), v_getEnv_1941_, v___f_1945_);
return v___x_1946_;
}
else
{
lean_object* v_toApplicative_1947_; lean_object* v_toPure_1948_; uint8_t v___x_1949_; lean_object* v___x_1950_; lean_object* v___x_1951_; 
v_toApplicative_1947_ = lean_ctor_get(v_inst_1931_, 0);
lean_inc_ref(v_toApplicative_1947_);
lean_dec(v_n_1934_);
lean_dec_ref(v_inst_1933_);
lean_dec_ref(v_inst_1932_);
lean_dec_ref(v_inst_1931_);
lean_dec(v_inst_1930_);
lean_dec_ref(v_inst_1929_);
v_toPure_1948_ = lean_ctor_get(v_toApplicative_1947_, 1);
lean_inc(v_toPure_1948_);
lean_dec_ref(v_toApplicative_1947_);
v___x_1949_ = 0;
v___x_1950_ = lean_box(v___x_1949_);
v___x_1951_ = lean_apply_2(v_toPure_1948_, lean_box(0), v___x_1950_);
return v___x_1951_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_isInaccessiblePrivateName(lean_object* v_m_1955_, lean_object* v_inst_1956_, lean_object* v_inst_1957_, lean_object* v_inst_1958_, lean_object* v_inst_1959_, lean_object* v_inst_1960_, lean_object* v_n_1961_){
_start:
{
lean_object* v___x_1962_; 
v___x_1962_ = l_Lean_isInaccessiblePrivateName___redArg(v_inst_1956_, v_inst_1957_, v_inst_1958_, v_inst_1959_, v_inst_1960_, v_n_1961_);
return v___x_1962_;
}
}
LEAN_EXPORT uint8_t l_Lean_resolveGlobalName___redArg___lam__0(lean_object* v_x_1963_){
_start:
{
lean_object* v_fst_1964_; uint8_t v___x_1965_; 
v_fst_1964_ = lean_ctor_get(v_x_1963_, 0);
v___x_1965_ = l_Lean_isPrivateName(v_fst_1964_);
return v___x_1965_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__0___boxed(lean_object* v_x_1966_){
_start:
{
uint8_t v_res_1967_; lean_object* v_r_1968_; 
v_res_1967_ = l_Lean_resolveGlobalName___redArg___lam__0(v_x_1966_);
lean_dec_ref(v_x_1966_);
v_r_1968_ = lean_box(v_res_1967_);
return v_r_1968_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__1(lean_object* v_toPure_1969_, lean_object* v_res_1970_, lean_object* v_____r_1971_){
_start:
{
lean_object* v___x_1972_; 
v___x_1972_ = lean_apply_2(v_toPure_1969_, lean_box(0), v_res_1970_);
return v___x_1972_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__2(uint8_t v_enableLog_1973_, lean_object* v_toPure_1974_, lean_object* v_res_1975_, lean_object* v___f_1976_, lean_object* v_inst_1977_, lean_object* v_inst_1978_, lean_object* v_inst_1979_, lean_object* v_inst_1980_, lean_object* v_inst_1981_, lean_object* v_toBind_1982_, lean_object* v___f_1983_, lean_object* v_____do__lift_1984_){
_start:
{
if (v_enableLog_1973_ == 0)
{
lean_object* v___x_1985_; 
lean_dec(v___f_1983_);
lean_dec(v_toBind_1982_);
lean_dec(v_inst_1981_);
lean_dec_ref(v_inst_1980_);
lean_dec_ref(v_inst_1979_);
lean_dec_ref(v_inst_1978_);
lean_dec_ref(v_inst_1977_);
lean_dec_ref(v___f_1976_);
v___x_1985_ = lean_apply_2(v_toPure_1974_, lean_box(0), v_res_1975_);
return v___x_1985_;
}
else
{
uint8_t v_isExporting_1986_; 
v_isExporting_1986_ = lean_ctor_get_uint8(v_____do__lift_1984_, sizeof(void*)*13);
if (v_isExporting_1986_ == 0)
{
lean_object* v___x_1987_; 
lean_dec(v___f_1983_);
lean_dec(v_toBind_1982_);
lean_dec(v_inst_1981_);
lean_dec_ref(v_inst_1980_);
lean_dec_ref(v_inst_1979_);
lean_dec_ref(v_inst_1978_);
lean_dec_ref(v_inst_1977_);
lean_dec_ref(v___f_1976_);
v___x_1987_ = lean_apply_2(v_toPure_1974_, lean_box(0), v_res_1975_);
return v___x_1987_;
}
else
{
lean_object* v___x_1988_; 
lean_inc(v_res_1975_);
v___x_1988_ = l_List_find_x3f___redArg(v___f_1976_, v_res_1975_);
if (lean_obj_tag(v___x_1988_) == 1)
{
lean_object* v_val_1989_; lean_object* v_fst_1990_; lean_object* v___x_1991_; lean_object* v___x_1992_; 
lean_dec(v_res_1975_);
lean_dec(v_toPure_1974_);
v_val_1989_ = lean_ctor_get(v___x_1988_, 0);
lean_inc(v_val_1989_);
lean_dec_ref_known(v___x_1988_, 1);
v_fst_1990_ = lean_ctor_get(v_val_1989_, 0);
lean_inc(v_fst_1990_);
lean_dec(v_val_1989_);
v___x_1991_ = l_Lean_checkPrivateInPublic___redArg(v_inst_1977_, v_inst_1978_, v_inst_1979_, v_inst_1980_, v_inst_1981_, v_fst_1990_);
v___x_1992_ = lean_apply_4(v_toBind_1982_, lean_box(0), lean_box(0), v___x_1991_, v___f_1983_);
return v___x_1992_;
}
else
{
lean_object* v___x_1993_; 
lean_dec(v___x_1988_);
lean_dec(v___f_1983_);
lean_dec(v_toBind_1982_);
lean_dec(v_inst_1981_);
lean_dec_ref(v_inst_1980_);
lean_dec_ref(v_inst_1979_);
lean_dec_ref(v_inst_1978_);
lean_dec_ref(v_inst_1977_);
v___x_1993_ = lean_apply_2(v_toPure_1974_, lean_box(0), v_res_1975_);
return v___x_1993_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__2___boxed(lean_object* v_enableLog_1994_, lean_object* v_toPure_1995_, lean_object* v_res_1996_, lean_object* v___f_1997_, lean_object* v_inst_1998_, lean_object* v_inst_1999_, lean_object* v_inst_2000_, lean_object* v_inst_2001_, lean_object* v_inst_2002_, lean_object* v_toBind_2003_, lean_object* v___f_2004_, lean_object* v_____do__lift_2005_){
_start:
{
uint8_t v_enableLog_boxed_2006_; lean_object* v_res_2007_; 
v_enableLog_boxed_2006_ = lean_unbox(v_enableLog_1994_);
v_res_2007_ = l_Lean_resolveGlobalName___redArg___lam__2(v_enableLog_boxed_2006_, v_toPure_1995_, v_res_1996_, v___f_1997_, v_inst_1998_, v_inst_1999_, v_inst_2000_, v_inst_2001_, v_inst_2002_, v_toBind_2003_, v___f_2004_, v_____do__lift_2005_);
lean_dec_ref(v_____do__lift_2005_);
return v_res_2007_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__3(lean_object* v_____do__lift_2008_, lean_object* v_____do__lift_2009_, lean_object* v_____do__lift_2010_, lean_object* v_id_2011_, lean_object* v_toPure_2012_, uint8_t v_enableLog_2013_, lean_object* v___f_2014_, lean_object* v_inst_2015_, lean_object* v_inst_2016_, lean_object* v_inst_2017_, lean_object* v_inst_2018_, lean_object* v_inst_2019_, lean_object* v_toBind_2020_, lean_object* v_getEnv_2021_, lean_object* v_____do__lift_2022_){
_start:
{
lean_object* v_res_2023_; lean_object* v___f_2024_; lean_object* v___x_2025_; lean_object* v___f_2026_; lean_object* v___x_2027_; 
v_res_2023_ = l_Lean_ResolveName_resolveGlobalName(v_____do__lift_2008_, v_____do__lift_2009_, v_____do__lift_2010_, v_____do__lift_2022_, v_id_2011_);
lean_inc(v_res_2023_);
lean_inc(v_toPure_2012_);
v___f_2024_ = lean_alloc_closure((void*)(l_Lean_resolveGlobalName___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2024_, 0, v_toPure_2012_);
lean_closure_set(v___f_2024_, 1, v_res_2023_);
v___x_2025_ = lean_box(v_enableLog_2013_);
lean_inc(v_toBind_2020_);
v___f_2026_ = lean_alloc_closure((void*)(l_Lean_resolveGlobalName___redArg___lam__2___boxed), 12, 11);
lean_closure_set(v___f_2026_, 0, v___x_2025_);
lean_closure_set(v___f_2026_, 1, v_toPure_2012_);
lean_closure_set(v___f_2026_, 2, v_res_2023_);
lean_closure_set(v___f_2026_, 3, v___f_2014_);
lean_closure_set(v___f_2026_, 4, v_inst_2015_);
lean_closure_set(v___f_2026_, 5, v_inst_2016_);
lean_closure_set(v___f_2026_, 6, v_inst_2017_);
lean_closure_set(v___f_2026_, 7, v_inst_2018_);
lean_closure_set(v___f_2026_, 8, v_inst_2019_);
lean_closure_set(v___f_2026_, 9, v_toBind_2020_);
lean_closure_set(v___f_2026_, 10, v___f_2024_);
v___x_2027_ = lean_apply_4(v_toBind_2020_, lean_box(0), lean_box(0), v_getEnv_2021_, v___f_2026_);
return v___x_2027_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__3___boxed(lean_object* v_____do__lift_2028_, lean_object* v_____do__lift_2029_, lean_object* v_____do__lift_2030_, lean_object* v_id_2031_, lean_object* v_toPure_2032_, lean_object* v_enableLog_2033_, lean_object* v___f_2034_, lean_object* v_inst_2035_, lean_object* v_inst_2036_, lean_object* v_inst_2037_, lean_object* v_inst_2038_, lean_object* v_inst_2039_, lean_object* v_toBind_2040_, lean_object* v_getEnv_2041_, lean_object* v_____do__lift_2042_){
_start:
{
uint8_t v_enableLog_boxed_2043_; lean_object* v_res_2044_; 
v_enableLog_boxed_2043_ = lean_unbox(v_enableLog_2033_);
v_res_2044_ = l_Lean_resolveGlobalName___redArg___lam__3(v_____do__lift_2028_, v_____do__lift_2029_, v_____do__lift_2030_, v_id_2031_, v_toPure_2032_, v_enableLog_boxed_2043_, v___f_2034_, v_inst_2035_, v_inst_2036_, v_inst_2037_, v_inst_2038_, v_inst_2039_, v_toBind_2040_, v_getEnv_2041_, v_____do__lift_2042_);
lean_dec_ref(v_____do__lift_2029_);
lean_dec_ref(v_____do__lift_2028_);
return v_res_2044_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__4(lean_object* v_____do__lift_2045_, lean_object* v_____do__lift_2046_, lean_object* v_id_2047_, lean_object* v_toPure_2048_, uint8_t v_enableLog_2049_, lean_object* v___f_2050_, lean_object* v_inst_2051_, lean_object* v_inst_2052_, lean_object* v_inst_2053_, lean_object* v_inst_2054_, lean_object* v_inst_2055_, lean_object* v_toBind_2056_, lean_object* v_getEnv_2057_, lean_object* v_getOpenDecls_2058_, lean_object* v_____do__lift_2059_){
_start:
{
lean_object* v___x_2060_; lean_object* v___f_2061_; lean_object* v___x_2062_; 
v___x_2060_ = lean_box(v_enableLog_2049_);
lean_inc(v_toBind_2056_);
v___f_2061_ = lean_alloc_closure((void*)(l_Lean_resolveGlobalName___redArg___lam__3___boxed), 15, 14);
lean_closure_set(v___f_2061_, 0, v_____do__lift_2045_);
lean_closure_set(v___f_2061_, 1, v_____do__lift_2046_);
lean_closure_set(v___f_2061_, 2, v_____do__lift_2059_);
lean_closure_set(v___f_2061_, 3, v_id_2047_);
lean_closure_set(v___f_2061_, 4, v_toPure_2048_);
lean_closure_set(v___f_2061_, 5, v___x_2060_);
lean_closure_set(v___f_2061_, 6, v___f_2050_);
lean_closure_set(v___f_2061_, 7, v_inst_2051_);
lean_closure_set(v___f_2061_, 8, v_inst_2052_);
lean_closure_set(v___f_2061_, 9, v_inst_2053_);
lean_closure_set(v___f_2061_, 10, v_inst_2054_);
lean_closure_set(v___f_2061_, 11, v_inst_2055_);
lean_closure_set(v___f_2061_, 12, v_toBind_2056_);
lean_closure_set(v___f_2061_, 13, v_getEnv_2057_);
v___x_2062_ = lean_apply_4(v_toBind_2056_, lean_box(0), lean_box(0), v_getOpenDecls_2058_, v___f_2061_);
return v___x_2062_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__4___boxed(lean_object* v_____do__lift_2063_, lean_object* v_____do__lift_2064_, lean_object* v_id_2065_, lean_object* v_toPure_2066_, lean_object* v_enableLog_2067_, lean_object* v___f_2068_, lean_object* v_inst_2069_, lean_object* v_inst_2070_, lean_object* v_inst_2071_, lean_object* v_inst_2072_, lean_object* v_inst_2073_, lean_object* v_toBind_2074_, lean_object* v_getEnv_2075_, lean_object* v_getOpenDecls_2076_, lean_object* v_____do__lift_2077_){
_start:
{
uint8_t v_enableLog_boxed_2078_; lean_object* v_res_2079_; 
v_enableLog_boxed_2078_ = lean_unbox(v_enableLog_2067_);
v_res_2079_ = l_Lean_resolveGlobalName___redArg___lam__4(v_____do__lift_2063_, v_____do__lift_2064_, v_id_2065_, v_toPure_2066_, v_enableLog_boxed_2078_, v___f_2068_, v_inst_2069_, v_inst_2070_, v_inst_2071_, v_inst_2072_, v_inst_2073_, v_toBind_2074_, v_getEnv_2075_, v_getOpenDecls_2076_, v_____do__lift_2077_);
return v_res_2079_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__5(lean_object* v_inst_2080_, lean_object* v_____do__lift_2081_, lean_object* v_id_2082_, lean_object* v_toPure_2083_, uint8_t v_enableLog_2084_, lean_object* v___f_2085_, lean_object* v_inst_2086_, lean_object* v_inst_2087_, lean_object* v_inst_2088_, lean_object* v_inst_2089_, lean_object* v_inst_2090_, lean_object* v_toBind_2091_, lean_object* v_getEnv_2092_, lean_object* v_____do__lift_2093_){
_start:
{
lean_object* v_getCurrNamespace_2094_; lean_object* v_getOpenDecls_2095_; lean_object* v___x_2096_; lean_object* v___f_2097_; lean_object* v___x_2098_; 
v_getCurrNamespace_2094_ = lean_ctor_get(v_inst_2080_, 0);
lean_inc(v_getCurrNamespace_2094_);
v_getOpenDecls_2095_ = lean_ctor_get(v_inst_2080_, 1);
lean_inc(v_getOpenDecls_2095_);
lean_dec_ref(v_inst_2080_);
v___x_2096_ = lean_box(v_enableLog_2084_);
lean_inc(v_toBind_2091_);
v___f_2097_ = lean_alloc_closure((void*)(l_Lean_resolveGlobalName___redArg___lam__4___boxed), 15, 14);
lean_closure_set(v___f_2097_, 0, v_____do__lift_2081_);
lean_closure_set(v___f_2097_, 1, v_____do__lift_2093_);
lean_closure_set(v___f_2097_, 2, v_id_2082_);
lean_closure_set(v___f_2097_, 3, v_toPure_2083_);
lean_closure_set(v___f_2097_, 4, v___x_2096_);
lean_closure_set(v___f_2097_, 5, v___f_2085_);
lean_closure_set(v___f_2097_, 6, v_inst_2086_);
lean_closure_set(v___f_2097_, 7, v_inst_2087_);
lean_closure_set(v___f_2097_, 8, v_inst_2088_);
lean_closure_set(v___f_2097_, 9, v_inst_2089_);
lean_closure_set(v___f_2097_, 10, v_inst_2090_);
lean_closure_set(v___f_2097_, 11, v_toBind_2091_);
lean_closure_set(v___f_2097_, 12, v_getEnv_2092_);
lean_closure_set(v___f_2097_, 13, v_getOpenDecls_2095_);
v___x_2098_ = lean_apply_4(v_toBind_2091_, lean_box(0), lean_box(0), v_getCurrNamespace_2094_, v___f_2097_);
return v___x_2098_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__5___boxed(lean_object* v_inst_2099_, lean_object* v_____do__lift_2100_, lean_object* v_id_2101_, lean_object* v_toPure_2102_, lean_object* v_enableLog_2103_, lean_object* v___f_2104_, lean_object* v_inst_2105_, lean_object* v_inst_2106_, lean_object* v_inst_2107_, lean_object* v_inst_2108_, lean_object* v_inst_2109_, lean_object* v_toBind_2110_, lean_object* v_getEnv_2111_, lean_object* v_____do__lift_2112_){
_start:
{
uint8_t v_enableLog_boxed_2113_; lean_object* v_res_2114_; 
v_enableLog_boxed_2113_ = lean_unbox(v_enableLog_2103_);
v_res_2114_ = l_Lean_resolveGlobalName___redArg___lam__5(v_inst_2099_, v_____do__lift_2100_, v_id_2101_, v_toPure_2102_, v_enableLog_boxed_2113_, v___f_2104_, v_inst_2105_, v_inst_2106_, v_inst_2107_, v_inst_2108_, v_inst_2109_, v_toBind_2110_, v_getEnv_2111_, v_____do__lift_2112_);
return v_res_2114_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__6(lean_object* v_inst_2115_, lean_object* v_inst_2116_, lean_object* v_id_2117_, lean_object* v_toPure_2118_, uint8_t v_enableLog_2119_, lean_object* v___f_2120_, lean_object* v_inst_2121_, lean_object* v_inst_2122_, lean_object* v_inst_2123_, lean_object* v_inst_2124_, lean_object* v_toBind_2125_, lean_object* v_getEnv_2126_, lean_object* v_____do__lift_2127_){
_start:
{
lean_object* v_getOptions_2128_; lean_object* v___x_2129_; lean_object* v___f_2130_; lean_object* v___x_2131_; 
v_getOptions_2128_ = lean_ctor_get(v_inst_2115_, 0);
lean_inc(v_getOptions_2128_);
v___x_2129_ = lean_box(v_enableLog_2119_);
lean_inc(v_toBind_2125_);
v___f_2130_ = lean_alloc_closure((void*)(l_Lean_resolveGlobalName___redArg___lam__5___boxed), 14, 13);
lean_closure_set(v___f_2130_, 0, v_inst_2116_);
lean_closure_set(v___f_2130_, 1, v_____do__lift_2127_);
lean_closure_set(v___f_2130_, 2, v_id_2117_);
lean_closure_set(v___f_2130_, 3, v_toPure_2118_);
lean_closure_set(v___f_2130_, 4, v___x_2129_);
lean_closure_set(v___f_2130_, 5, v___f_2120_);
lean_closure_set(v___f_2130_, 6, v_inst_2121_);
lean_closure_set(v___f_2130_, 7, v_inst_2122_);
lean_closure_set(v___f_2130_, 8, v_inst_2115_);
lean_closure_set(v___f_2130_, 9, v_inst_2123_);
lean_closure_set(v___f_2130_, 10, v_inst_2124_);
lean_closure_set(v___f_2130_, 11, v_toBind_2125_);
lean_closure_set(v___f_2130_, 12, v_getEnv_2126_);
v___x_2131_ = lean_apply_4(v_toBind_2125_, lean_box(0), lean_box(0), v_getOptions_2128_, v___f_2130_);
return v___x_2131_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___lam__6___boxed(lean_object* v_inst_2132_, lean_object* v_inst_2133_, lean_object* v_id_2134_, lean_object* v_toPure_2135_, lean_object* v_enableLog_2136_, lean_object* v___f_2137_, lean_object* v_inst_2138_, lean_object* v_inst_2139_, lean_object* v_inst_2140_, lean_object* v_inst_2141_, lean_object* v_toBind_2142_, lean_object* v_getEnv_2143_, lean_object* v_____do__lift_2144_){
_start:
{
uint8_t v_enableLog_boxed_2145_; lean_object* v_res_2146_; 
v_enableLog_boxed_2145_ = lean_unbox(v_enableLog_2136_);
v_res_2146_ = l_Lean_resolveGlobalName___redArg___lam__6(v_inst_2132_, v_inst_2133_, v_id_2134_, v_toPure_2135_, v_enableLog_boxed_2145_, v___f_2137_, v_inst_2138_, v_inst_2139_, v_inst_2140_, v_inst_2141_, v_toBind_2142_, v_getEnv_2143_, v_____do__lift_2144_);
return v_res_2146_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg(lean_object* v_inst_2148_, lean_object* v_inst_2149_, lean_object* v_inst_2150_, lean_object* v_inst_2151_, lean_object* v_inst_2152_, lean_object* v_inst_2153_, lean_object* v_id_2154_, uint8_t v_enableLog_2155_){
_start:
{
lean_object* v_toApplicative_2156_; lean_object* v_toBind_2157_; lean_object* v_getEnv_2158_; lean_object* v_toPure_2159_; lean_object* v___f_2160_; lean_object* v___x_2161_; lean_object* v___f_2162_; lean_object* v___x_2163_; 
v_toApplicative_2156_ = lean_ctor_get(v_inst_2148_, 0);
v_toBind_2157_ = lean_ctor_get(v_inst_2148_, 1);
lean_inc_n(v_toBind_2157_, 2);
v_getEnv_2158_ = lean_ctor_get(v_inst_2150_, 0);
lean_inc_n(v_getEnv_2158_, 2);
v_toPure_2159_ = lean_ctor_get(v_toApplicative_2156_, 1);
lean_inc(v_toPure_2159_);
v___f_2160_ = ((lean_object*)(l_Lean_resolveGlobalName___redArg___closed__0));
v___x_2161_ = lean_box(v_enableLog_2155_);
v___f_2162_ = lean_alloc_closure((void*)(l_Lean_resolveGlobalName___redArg___lam__6___boxed), 13, 12);
lean_closure_set(v___f_2162_, 0, v_inst_2151_);
lean_closure_set(v___f_2162_, 1, v_inst_2149_);
lean_closure_set(v___f_2162_, 2, v_id_2154_);
lean_closure_set(v___f_2162_, 3, v_toPure_2159_);
lean_closure_set(v___f_2162_, 4, v___x_2161_);
lean_closure_set(v___f_2162_, 5, v___f_2160_);
lean_closure_set(v___f_2162_, 6, v_inst_2148_);
lean_closure_set(v___f_2162_, 7, v_inst_2150_);
lean_closure_set(v___f_2162_, 8, v_inst_2152_);
lean_closure_set(v___f_2162_, 9, v_inst_2153_);
lean_closure_set(v___f_2162_, 10, v_toBind_2157_);
lean_closure_set(v___f_2162_, 11, v_getEnv_2158_);
v___x_2163_ = lean_apply_4(v_toBind_2157_, lean_box(0), lean_box(0), v_getEnv_2158_, v___f_2162_);
return v___x_2163_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___redArg___boxed(lean_object* v_inst_2164_, lean_object* v_inst_2165_, lean_object* v_inst_2166_, lean_object* v_inst_2167_, lean_object* v_inst_2168_, lean_object* v_inst_2169_, lean_object* v_id_2170_, lean_object* v_enableLog_2171_){
_start:
{
uint8_t v_enableLog_boxed_2172_; lean_object* v_res_2173_; 
v_enableLog_boxed_2172_ = lean_unbox(v_enableLog_2171_);
v_res_2173_ = l_Lean_resolveGlobalName___redArg(v_inst_2164_, v_inst_2165_, v_inst_2166_, v_inst_2167_, v_inst_2168_, v_inst_2169_, v_id_2170_, v_enableLog_boxed_2172_);
return v_res_2173_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName(lean_object* v_m_2174_, lean_object* v_inst_2175_, lean_object* v_inst_2176_, lean_object* v_inst_2177_, lean_object* v_inst_2178_, lean_object* v_inst_2179_, lean_object* v_inst_2180_, lean_object* v_id_2181_, uint8_t v_enableLog_2182_){
_start:
{
lean_object* v___x_2183_; 
v___x_2183_ = l_Lean_resolveGlobalName___redArg(v_inst_2175_, v_inst_2176_, v_inst_2177_, v_inst_2178_, v_inst_2179_, v_inst_2180_, v_id_2181_, v_enableLog_2182_);
return v___x_2183_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalName___boxed(lean_object* v_m_2184_, lean_object* v_inst_2185_, lean_object* v_inst_2186_, lean_object* v_inst_2187_, lean_object* v_inst_2188_, lean_object* v_inst_2189_, lean_object* v_inst_2190_, lean_object* v_id_2191_, lean_object* v_enableLog_2192_){
_start:
{
uint8_t v_enableLog_boxed_2193_; lean_object* v_res_2194_; 
v_enableLog_boxed_2193_ = lean_unbox(v_enableLog_2192_);
v_res_2194_ = l_Lean_resolveGlobalName(v_m_2184_, v_inst_2185_, v_inst_2186_, v_inst_2187_, v_inst_2188_, v_inst_2189_, v_inst_2190_, v_id_2191_, v_enableLog_boxed_2193_);
return v_res_2194_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__0(lean_object* v_toPure_2195_, lean_object* v_nss_2196_, lean_object* v_____r_2197_){
_start:
{
lean_object* v___x_2198_; 
v___x_2198_ = lean_apply_2(v_toPure_2195_, lean_box(0), v_nss_2196_);
return v___x_2198_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__1(lean_object* v_____do__lift_2201_, lean_object* v_____do__lift_2202_, lean_object* v_id_2203_, uint8_t v_allowEmpty_2204_, lean_object* v_toPure_2205_, lean_object* v_inst_2206_, lean_object* v_inst_2207_, lean_object* v_toBind_2208_, lean_object* v_____do__lift_2209_){
_start:
{
lean_object* v_nss_2210_; 
lean_inc(v_id_2203_);
v_nss_2210_ = l_Lean_ResolveName_resolveNamespace(v_____do__lift_2201_, v_____do__lift_2202_, v_____do__lift_2209_, v_id_2203_);
if (v_allowEmpty_2204_ == 0)
{
uint8_t v___x_2211_; 
v___x_2211_ = l_List_isEmpty___redArg(v_nss_2210_);
if (v___x_2211_ == 0)
{
lean_object* v___x_2212_; 
lean_dec(v_toBind_2208_);
lean_dec_ref(v_inst_2207_);
lean_dec_ref(v_inst_2206_);
lean_dec(v_id_2203_);
v___x_2212_ = lean_apply_2(v_toPure_2205_, lean_box(0), v_nss_2210_);
return v___x_2212_;
}
else
{
lean_object* v___f_2213_; lean_object* v___x_2214_; lean_object* v___x_2215_; lean_object* v___x_2216_; lean_object* v___x_2217_; lean_object* v___x_2218_; lean_object* v___x_2219_; lean_object* v___x_2220_; lean_object* v___x_2221_; lean_object* v___x_2222_; 
v___f_2213_ = lean_alloc_closure((void*)(l_Lean_resolveNamespaceCore___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2213_, 0, v_toPure_2205_);
lean_closure_set(v___f_2213_, 1, v_nss_2210_);
v___x_2214_ = ((lean_object*)(l_Lean_resolveNamespaceCore___redArg___lam__1___closed__0));
v___x_2215_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_id_2203_, v___x_2211_);
v___x_2216_ = lean_string_append(v___x_2214_, v___x_2215_);
lean_dec_ref(v___x_2215_);
v___x_2217_ = ((lean_object*)(l_Lean_resolveNamespaceCore___redArg___lam__1___closed__1));
v___x_2218_ = lean_string_append(v___x_2216_, v___x_2217_);
v___x_2219_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2219_, 0, v___x_2218_);
v___x_2220_ = l_Lean_MessageData_ofFormat(v___x_2219_);
v___x_2221_ = l_Lean_throwError___redArg(v_inst_2206_, v_inst_2207_, v___x_2220_);
v___x_2222_ = lean_apply_4(v_toBind_2208_, lean_box(0), lean_box(0), v___x_2221_, v___f_2213_);
return v___x_2222_;
}
}
else
{
lean_object* v___x_2223_; 
lean_dec(v_toBind_2208_);
lean_dec_ref(v_inst_2207_);
lean_dec_ref(v_inst_2206_);
lean_dec(v_id_2203_);
v___x_2223_ = lean_apply_2(v_toPure_2205_, lean_box(0), v_nss_2210_);
return v___x_2223_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__1___boxed(lean_object* v_____do__lift_2224_, lean_object* v_____do__lift_2225_, lean_object* v_id_2226_, lean_object* v_allowEmpty_2227_, lean_object* v_toPure_2228_, lean_object* v_inst_2229_, lean_object* v_inst_2230_, lean_object* v_toBind_2231_, lean_object* v_____do__lift_2232_){
_start:
{
uint8_t v_allowEmpty_boxed_2233_; lean_object* v_res_2234_; 
v_allowEmpty_boxed_2233_ = lean_unbox(v_allowEmpty_2227_);
v_res_2234_ = l_Lean_resolveNamespaceCore___redArg___lam__1(v_____do__lift_2224_, v_____do__lift_2225_, v_id_2226_, v_allowEmpty_boxed_2233_, v_toPure_2228_, v_inst_2229_, v_inst_2230_, v_toBind_2231_, v_____do__lift_2232_);
lean_dec_ref(v_____do__lift_2224_);
return v_res_2234_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__2(lean_object* v_____do__lift_2235_, lean_object* v_id_2236_, uint8_t v_allowEmpty_2237_, lean_object* v_toPure_2238_, lean_object* v_inst_2239_, lean_object* v_inst_2240_, lean_object* v_toBind_2241_, lean_object* v_getOpenDecls_2242_, lean_object* v_____do__lift_2243_){
_start:
{
lean_object* v___x_2244_; lean_object* v___f_2245_; lean_object* v___x_2246_; 
v___x_2244_ = lean_box(v_allowEmpty_2237_);
lean_inc(v_toBind_2241_);
v___f_2245_ = lean_alloc_closure((void*)(l_Lean_resolveNamespaceCore___redArg___lam__1___boxed), 9, 8);
lean_closure_set(v___f_2245_, 0, v_____do__lift_2235_);
lean_closure_set(v___f_2245_, 1, v_____do__lift_2243_);
lean_closure_set(v___f_2245_, 2, v_id_2236_);
lean_closure_set(v___f_2245_, 3, v___x_2244_);
lean_closure_set(v___f_2245_, 4, v_toPure_2238_);
lean_closure_set(v___f_2245_, 5, v_inst_2239_);
lean_closure_set(v___f_2245_, 6, v_inst_2240_);
lean_closure_set(v___f_2245_, 7, v_toBind_2241_);
v___x_2246_ = lean_apply_4(v_toBind_2241_, lean_box(0), lean_box(0), v_getOpenDecls_2242_, v___f_2245_);
return v___x_2246_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__2___boxed(lean_object* v_____do__lift_2247_, lean_object* v_id_2248_, lean_object* v_allowEmpty_2249_, lean_object* v_toPure_2250_, lean_object* v_inst_2251_, lean_object* v_inst_2252_, lean_object* v_toBind_2253_, lean_object* v_getOpenDecls_2254_, lean_object* v_____do__lift_2255_){
_start:
{
uint8_t v_allowEmpty_boxed_2256_; lean_object* v_res_2257_; 
v_allowEmpty_boxed_2256_ = lean_unbox(v_allowEmpty_2249_);
v_res_2257_ = l_Lean_resolveNamespaceCore___redArg___lam__2(v_____do__lift_2247_, v_id_2248_, v_allowEmpty_boxed_2256_, v_toPure_2250_, v_inst_2251_, v_inst_2252_, v_toBind_2253_, v_getOpenDecls_2254_, v_____do__lift_2255_);
return v_res_2257_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__3(lean_object* v_inst_2258_, lean_object* v_id_2259_, uint8_t v_allowEmpty_2260_, lean_object* v_toPure_2261_, lean_object* v_inst_2262_, lean_object* v_inst_2263_, lean_object* v_toBind_2264_, lean_object* v_____do__lift_2265_){
_start:
{
lean_object* v_getCurrNamespace_2266_; lean_object* v_getOpenDecls_2267_; lean_object* v___x_2268_; lean_object* v___f_2269_; lean_object* v___x_2270_; 
v_getCurrNamespace_2266_ = lean_ctor_get(v_inst_2258_, 0);
lean_inc(v_getCurrNamespace_2266_);
v_getOpenDecls_2267_ = lean_ctor_get(v_inst_2258_, 1);
lean_inc(v_getOpenDecls_2267_);
lean_dec_ref(v_inst_2258_);
v___x_2268_ = lean_box(v_allowEmpty_2260_);
lean_inc(v_toBind_2264_);
v___f_2269_ = lean_alloc_closure((void*)(l_Lean_resolveNamespaceCore___redArg___lam__2___boxed), 9, 8);
lean_closure_set(v___f_2269_, 0, v_____do__lift_2265_);
lean_closure_set(v___f_2269_, 1, v_id_2259_);
lean_closure_set(v___f_2269_, 2, v___x_2268_);
lean_closure_set(v___f_2269_, 3, v_toPure_2261_);
lean_closure_set(v___f_2269_, 4, v_inst_2262_);
lean_closure_set(v___f_2269_, 5, v_inst_2263_);
lean_closure_set(v___f_2269_, 6, v_toBind_2264_);
lean_closure_set(v___f_2269_, 7, v_getOpenDecls_2267_);
v___x_2270_ = lean_apply_4(v_toBind_2264_, lean_box(0), lean_box(0), v_getCurrNamespace_2266_, v___f_2269_);
return v___x_2270_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___lam__3___boxed(lean_object* v_inst_2271_, lean_object* v_id_2272_, lean_object* v_allowEmpty_2273_, lean_object* v_toPure_2274_, lean_object* v_inst_2275_, lean_object* v_inst_2276_, lean_object* v_toBind_2277_, lean_object* v_____do__lift_2278_){
_start:
{
uint8_t v_allowEmpty_boxed_2279_; lean_object* v_res_2280_; 
v_allowEmpty_boxed_2279_ = lean_unbox(v_allowEmpty_2273_);
v_res_2280_ = l_Lean_resolveNamespaceCore___redArg___lam__3(v_inst_2271_, v_id_2272_, v_allowEmpty_boxed_2279_, v_toPure_2274_, v_inst_2275_, v_inst_2276_, v_toBind_2277_, v_____do__lift_2278_);
return v_res_2280_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg(lean_object* v_inst_2281_, lean_object* v_inst_2282_, lean_object* v_inst_2283_, lean_object* v_inst_2284_, lean_object* v_id_2285_, uint8_t v_allowEmpty_2286_){
_start:
{
lean_object* v_toApplicative_2287_; lean_object* v_toBind_2288_; lean_object* v_getEnv_2289_; lean_object* v_toPure_2290_; lean_object* v___x_2291_; lean_object* v___f_2292_; lean_object* v___x_2293_; 
v_toApplicative_2287_ = lean_ctor_get(v_inst_2281_, 0);
v_toBind_2288_ = lean_ctor_get(v_inst_2281_, 1);
lean_inc_n(v_toBind_2288_, 2);
v_getEnv_2289_ = lean_ctor_get(v_inst_2283_, 0);
lean_inc(v_getEnv_2289_);
lean_dec_ref(v_inst_2283_);
v_toPure_2290_ = lean_ctor_get(v_toApplicative_2287_, 1);
lean_inc(v_toPure_2290_);
v___x_2291_ = lean_box(v_allowEmpty_2286_);
v___f_2292_ = lean_alloc_closure((void*)(l_Lean_resolveNamespaceCore___redArg___lam__3___boxed), 8, 7);
lean_closure_set(v___f_2292_, 0, v_inst_2282_);
lean_closure_set(v___f_2292_, 1, v_id_2285_);
lean_closure_set(v___f_2292_, 2, v___x_2291_);
lean_closure_set(v___f_2292_, 3, v_toPure_2290_);
lean_closure_set(v___f_2292_, 4, v_inst_2281_);
lean_closure_set(v___f_2292_, 5, v_inst_2284_);
lean_closure_set(v___f_2292_, 6, v_toBind_2288_);
v___x_2293_ = lean_apply_4(v_toBind_2288_, lean_box(0), lean_box(0), v_getEnv_2289_, v___f_2292_);
return v___x_2293_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___redArg___boxed(lean_object* v_inst_2294_, lean_object* v_inst_2295_, lean_object* v_inst_2296_, lean_object* v_inst_2297_, lean_object* v_id_2298_, lean_object* v_allowEmpty_2299_){
_start:
{
uint8_t v_allowEmpty_boxed_2300_; lean_object* v_res_2301_; 
v_allowEmpty_boxed_2300_ = lean_unbox(v_allowEmpty_2299_);
v_res_2301_ = l_Lean_resolveNamespaceCore___redArg(v_inst_2294_, v_inst_2295_, v_inst_2296_, v_inst_2297_, v_id_2298_, v_allowEmpty_boxed_2300_);
return v_res_2301_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore(lean_object* v_m_2302_, lean_object* v_inst_2303_, lean_object* v_inst_2304_, lean_object* v_inst_2305_, lean_object* v_inst_2306_, lean_object* v_id_2307_, uint8_t v_allowEmpty_2308_){
_start:
{
lean_object* v___x_2309_; 
v___x_2309_ = l_Lean_resolveNamespaceCore___redArg(v_inst_2303_, v_inst_2304_, v_inst_2305_, v_inst_2306_, v_id_2307_, v_allowEmpty_2308_);
return v___x_2309_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespaceCore___boxed(lean_object* v_m_2310_, lean_object* v_inst_2311_, lean_object* v_inst_2312_, lean_object* v_inst_2313_, lean_object* v_inst_2314_, lean_object* v_id_2315_, lean_object* v_allowEmpty_2316_){
_start:
{
uint8_t v_allowEmpty_boxed_2317_; lean_object* v_res_2318_; 
v_allowEmpty_boxed_2317_ = lean_unbox(v_allowEmpty_2316_);
v_res_2318_ = l_Lean_resolveNamespaceCore(v_m_2310_, v_inst_2311_, v_inst_2312_, v_inst_2313_, v_inst_2314_, v_id_2315_, v_allowEmpty_boxed_2317_);
return v_res_2318_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespace___redArg___lam__0(lean_object* v_x_2319_){
_start:
{
if (lean_ptr_tag(v_x_2319_) == 0)
{
lean_object* v_ns_2320_; lean_object* v___x_2322_; uint8_t v_isShared_2323_; uint8_t v_isSharedCheck_2327_; 
v_ns_2320_ = lean_ctor_get(v_x_2319_, 0);
v_isSharedCheck_2327_ = !lean_is_exclusive(v_x_2319_);
if (v_isSharedCheck_2327_ == 0)
{
v___x_2322_ = v_x_2319_;
v_isShared_2323_ = v_isSharedCheck_2327_;
goto v_resetjp_2321_;
}
else
{
lean_inc(v_ns_2320_);
lean_dec(v_x_2319_);
v___x_2322_ = lean_box(0);
v_isShared_2323_ = v_isSharedCheck_2327_;
goto v_resetjp_2321_;
}
v_resetjp_2321_:
{
lean_object* v___x_2325_; 
if (v_isShared_2323_ == 0)
{
lean_ctor_set_tag(v___x_2322_, 1);
v___x_2325_ = v___x_2322_;
goto v_reusejp_2324_;
}
else
{
lean_object* v_reuseFailAlloc_2326_; 
v_reuseFailAlloc_2326_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2326_, 0, v_ns_2320_);
v___x_2325_ = v_reuseFailAlloc_2326_;
goto v_reusejp_2324_;
}
v_reusejp_2324_:
{
return v___x_2325_;
}
}
}
else
{
lean_object* v___x_2328_; 
lean_dec_ref(v_x_2319_);
v___x_2328_ = lean_box(0);
return v___x_2328_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespace___redArg___lam__1(lean_object* v_x_2329_, lean_object* v_withRef_2330_, lean_object* v___x_2331_, lean_object* v_oldRef_2332_){
_start:
{
lean_object* v_ref_2333_; lean_object* v___x_2334_; 
v_ref_2333_ = l_Lean_replaceRef(v_x_2329_, v_oldRef_2332_);
v___x_2334_ = lean_apply_3(v_withRef_2330_, lean_box(0), v_ref_2333_, v___x_2331_);
return v___x_2334_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespace___redArg___lam__1___boxed(lean_object* v_x_2335_, lean_object* v_withRef_2336_, lean_object* v___x_2337_, lean_object* v_oldRef_2338_){
_start:
{
lean_object* v_res_2339_; 
v_res_2339_ = l_Lean_resolveNamespace___redArg___lam__1(v_x_2335_, v_withRef_2336_, v___x_2337_, v_oldRef_2338_);
lean_dec(v_oldRef_2338_);
lean_dec(v_x_2335_);
return v_res_2339_;
}
}
static lean_object* _init_l_Lean_resolveNamespace___redArg___closed__4(void){
_start:
{
lean_object* v___x_2346_; lean_object* v___x_2347_; 
v___x_2346_ = ((lean_object*)(l_Lean_resolveNamespace___redArg___closed__3));
v___x_2347_ = l_Lean_MessageData_ofFormat(v___x_2346_);
return v___x_2347_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespace___redArg(lean_object* v_inst_2348_, lean_object* v_inst_2349_, lean_object* v_inst_2350_, lean_object* v_inst_2351_, lean_object* v_x_2352_){
_start:
{
if (lean_obj_tag(v_x_2352_) == 3)
{
lean_object* v_toApplicative_2353_; lean_object* v_toBind_2354_; lean_object* v_toPure_2355_; lean_object* v_toMonadRef_2356_; lean_object* v_val_2357_; lean_object* v_preresolved_2358_; lean_object* v___f_2359_; lean_object* v___x_2360_; lean_object* v_pre_2361_; uint8_t v___x_2362_; 
v_toApplicative_2353_ = lean_ctor_get(v_inst_2348_, 0);
v_toBind_2354_ = lean_ctor_get(v_inst_2348_, 1);
lean_inc(v_toBind_2354_);
v_toPure_2355_ = lean_ctor_get(v_toApplicative_2353_, 1);
v_toMonadRef_2356_ = lean_ctor_get(v_inst_2351_, 1);
v_val_2357_ = lean_ctor_get(v_x_2352_, 2);
v_preresolved_2358_ = lean_ctor_get(v_x_2352_, 3);
v___f_2359_ = ((lean_object*)(l_Lean_resolveNamespace___redArg___closed__0));
v___x_2360_ = ((lean_object*)(l_Lean_resolveNamespace___redArg___closed__1));
lean_inc(v_preresolved_2358_);
v_pre_2361_ = l_List_filterMapTR_go___redArg(v___f_2359_, v_preresolved_2358_, v___x_2360_);
v___x_2362_ = l_List_isEmpty___redArg(v_pre_2361_);
if (v___x_2362_ == 0)
{
lean_object* v___x_2363_; 
lean_inc(v_toPure_2355_);
lean_dec(v_toBind_2354_);
lean_dec_ref_known(v_x_2352_, 4);
lean_dec_ref(v_inst_2351_);
lean_dec_ref(v_inst_2350_);
lean_dec_ref(v_inst_2349_);
lean_dec_ref(v_inst_2348_);
v___x_2363_ = lean_apply_2(v_toPure_2355_, lean_box(0), v_pre_2361_);
return v___x_2363_;
}
else
{
lean_object* v_getRef_2364_; lean_object* v_withRef_2365_; uint8_t v___x_2366_; lean_object* v___x_2367_; lean_object* v___f_2368_; lean_object* v___x_2369_; 
lean_dec(v_pre_2361_);
v_getRef_2364_ = lean_ctor_get(v_toMonadRef_2356_, 0);
lean_inc(v_getRef_2364_);
v_withRef_2365_ = lean_ctor_get(v_toMonadRef_2356_, 1);
lean_inc(v_withRef_2365_);
v___x_2366_ = 0;
lean_inc(v_val_2357_);
v___x_2367_ = l_Lean_resolveNamespaceCore___redArg(v_inst_2348_, v_inst_2349_, v_inst_2350_, v_inst_2351_, v_val_2357_, v___x_2366_);
v___f_2368_ = lean_alloc_closure((void*)(l_Lean_resolveNamespace___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_2368_, 0, v_x_2352_);
lean_closure_set(v___f_2368_, 1, v_withRef_2365_);
lean_closure_set(v___f_2368_, 2, v___x_2367_);
v___x_2369_ = lean_apply_4(v_toBind_2354_, lean_box(0), lean_box(0), v_getRef_2364_, v___f_2368_);
return v___x_2369_;
}
}
else
{
lean_object* v___x_2370_; lean_object* v___x_2371_; 
lean_dec_ref(v_inst_2350_);
lean_dec_ref(v_inst_2349_);
v___x_2370_ = lean_obj_once(&l_Lean_resolveNamespace___redArg___closed__4, &l_Lean_resolveNamespace___redArg___closed__4_once, _init_l_Lean_resolveNamespace___redArg___closed__4);
v___x_2371_ = l_Lean_throwErrorAt___redArg(v_inst_2348_, v_inst_2351_, v_x_2352_, v___x_2370_);
return v___x_2371_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveNamespace(lean_object* v_m_2372_, lean_object* v_inst_2373_, lean_object* v_inst_2374_, lean_object* v_inst_2375_, lean_object* v_inst_2376_, lean_object* v_x_2377_){
_start:
{
lean_object* v___x_2378_; 
v___x_2378_ = l_Lean_resolveNamespace___redArg(v_inst_2373_, v_inst_2374_, v_inst_2375_, v_inst_2376_, v_x_2377_);
return v___x_2378_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveUniqueNamespace___redArg___lam__0(lean_object* v_id_2381_, lean_object* v___f_2382_, lean_object* v_inst_2383_, lean_object* v_inst_2384_, lean_object* v_toPure_2385_, lean_object* v_____do__lift_2386_){
_start:
{
if (lean_obj_tag(v_____do__lift_2386_) == 1)
{
lean_object* v_tail_2402_; 
v_tail_2402_ = lean_ctor_get(v_____do__lift_2386_, 1);
if (lean_obj_tag(v_tail_2402_) == 0)
{
lean_object* v_head_2403_; lean_object* v___x_2404_; 
lean_dec_ref(v_inst_2384_);
lean_dec_ref(v_inst_2383_);
lean_dec_ref(v___f_2382_);
v_head_2403_ = lean_ctor_get(v_____do__lift_2386_, 0);
lean_inc(v_head_2403_);
lean_dec_ref_known(v_____do__lift_2386_, 2);
v___x_2404_ = lean_apply_2(v_toPure_2385_, lean_box(0), v_head_2403_);
return v___x_2404_;
}
else
{
lean_dec(v_toPure_2385_);
goto v___jp_2387_;
}
}
else
{
lean_dec(v_toPure_2385_);
goto v___jp_2387_;
}
v___jp_2387_:
{
lean_object* v___x_2388_; lean_object* v___x_2389_; uint8_t v___x_2390_; lean_object* v___x_2391_; lean_object* v___x_2392_; lean_object* v___x_2393_; lean_object* v___x_2394_; lean_object* v___x_2395_; lean_object* v___x_2396_; lean_object* v___x_2397_; lean_object* v___x_2398_; lean_object* v___x_2399_; lean_object* v___x_2400_; lean_object* v___x_2401_; 
v___x_2388_ = ((lean_object*)(l_Lean_resolveUniqueNamespace___redArg___lam__0___closed__0));
v___x_2389_ = l_Lean_TSyntax_getId(v_id_2381_);
v___x_2390_ = 1;
v___x_2391_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2389_, v___x_2390_);
v___x_2392_ = lean_string_append(v___x_2388_, v___x_2391_);
lean_dec_ref(v___x_2391_);
v___x_2393_ = ((lean_object*)(l_Lean_resolveUniqueNamespace___redArg___lam__0___closed__1));
v___x_2394_ = lean_string_append(v___x_2392_, v___x_2393_);
v___x_2395_ = l_List_toString___redArg(v___f_2382_, v_____do__lift_2386_);
v___x_2396_ = lean_string_append(v___x_2394_, v___x_2395_);
lean_dec_ref(v___x_2395_);
v___x_2397_ = ((lean_object*)(l_Lean_resolveNamespaceCore___redArg___lam__1___closed__1));
v___x_2398_ = lean_string_append(v___x_2396_, v___x_2397_);
v___x_2399_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2399_, 0, v___x_2398_);
v___x_2400_ = l_Lean_MessageData_ofFormat(v___x_2399_);
v___x_2401_ = l_Lean_throwError___redArg(v_inst_2383_, v_inst_2384_, v___x_2400_);
return v___x_2401_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveUniqueNamespace___redArg___lam__0___boxed(lean_object* v_id_2405_, lean_object* v___f_2406_, lean_object* v_inst_2407_, lean_object* v_inst_2408_, lean_object* v_toPure_2409_, lean_object* v_____do__lift_2410_){
_start:
{
lean_object* v_res_2411_; 
v_res_2411_ = l_Lean_resolveUniqueNamespace___redArg___lam__0(v_id_2405_, v___f_2406_, v_inst_2407_, v_inst_2408_, v_toPure_2409_, v_____do__lift_2410_);
lean_dec(v_id_2405_);
return v_res_2411_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveUniqueNamespace___redArg(lean_object* v_inst_2413_, lean_object* v_inst_2414_, lean_object* v_inst_2415_, lean_object* v_inst_2416_, lean_object* v_id_2417_){
_start:
{
lean_object* v_toApplicative_2418_; lean_object* v_toBind_2419_; lean_object* v_toPure_2420_; lean_object* v___f_2421_; lean_object* v___x_2422_; lean_object* v___f_2423_; lean_object* v___x_2424_; 
v_toApplicative_2418_ = lean_ctor_get(v_inst_2413_, 0);
v_toBind_2419_ = lean_ctor_get(v_inst_2413_, 1);
lean_inc(v_toBind_2419_);
v_toPure_2420_ = lean_ctor_get(v_toApplicative_2418_, 1);
lean_inc(v_toPure_2420_);
v___f_2421_ = ((lean_object*)(l_Lean_resolveUniqueNamespace___redArg___closed__0));
lean_inc(v_id_2417_);
lean_inc_ref(v_inst_2416_);
lean_inc_ref(v_inst_2413_);
v___x_2422_ = l_Lean_resolveNamespace___redArg(v_inst_2413_, v_inst_2414_, v_inst_2415_, v_inst_2416_, v_id_2417_);
v___f_2423_ = lean_alloc_closure((void*)(l_Lean_resolveUniqueNamespace___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_2423_, 0, v_id_2417_);
lean_closure_set(v___f_2423_, 1, v___f_2421_);
lean_closure_set(v___f_2423_, 2, v_inst_2413_);
lean_closure_set(v___f_2423_, 3, v_inst_2416_);
lean_closure_set(v___f_2423_, 4, v_toPure_2420_);
v___x_2424_ = lean_apply_4(v_toBind_2419_, lean_box(0), lean_box(0), v___x_2422_, v___f_2423_);
return v___x_2424_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveUniqueNamespace(lean_object* v_m_2425_, lean_object* v_inst_2426_, lean_object* v_inst_2427_, lean_object* v_inst_2428_, lean_object* v_inst_2429_, lean_object* v_id_2430_){
_start:
{
lean_object* v___x_2431_; 
v___x_2431_ = l_Lean_resolveUniqueNamespace___redArg(v_inst_2426_, v_inst_2427_, v_inst_2428_, v_inst_2429_, v_id_2430_);
return v___x_2431_;
}
}
LEAN_EXPORT uint8_t l_Lean_filterFieldList___redArg___lam__0(lean_object* v_x_2432_){
_start:
{
lean_object* v_snd_2433_; uint8_t v___x_2434_; 
v_snd_2433_ = lean_ctor_get(v_x_2432_, 1);
v___x_2434_ = l_List_isEmpty___redArg(v_snd_2433_);
return v___x_2434_;
}
}
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg___lam__0___boxed(lean_object* v_x_2435_){
_start:
{
uint8_t v_res_2436_; lean_object* v_r_2437_; 
v_res_2436_ = l_Lean_filterFieldList___redArg___lam__0(v_x_2435_);
lean_dec_ref(v_x_2435_);
v_r_2437_ = lean_box(v_res_2436_);
return v_r_2437_;
}
}
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg___lam__1(lean_object* v_x_2438_){
_start:
{
lean_object* v_fst_2439_; 
v_fst_2439_ = lean_ctor_get(v_x_2438_, 0);
lean_inc(v_fst_2439_);
return v_fst_2439_;
}
}
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg___lam__1___boxed(lean_object* v_x_2440_){
_start:
{
lean_object* v_res_2441_; 
v_res_2441_ = l_Lean_filterFieldList___redArg___lam__1(v_x_2440_);
lean_dec_ref(v_x_2440_);
return v_res_2441_;
}
}
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg___lam__2(lean_object* v___f_2442_, lean_object* v_cs_2443_, lean_object* v_toPure_2444_, lean_object* v_____r_2445_){
_start:
{
lean_object* v___x_2446_; lean_object* v___x_2447_; lean_object* v___x_2448_; 
v___x_2446_ = lean_box(0);
v___x_2447_ = l_List_mapTR_loop___redArg(v___f_2442_, v_cs_2443_, v___x_2446_);
v___x_2448_ = lean_apply_2(v_toPure_2444_, lean_box(0), v___x_2447_);
return v___x_2448_;
}
}
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg___lam__3(lean_object* v___f_2449_, lean_object* v_____r_2450_){
_start:
{
lean_object* v___x_2451_; 
v___x_2451_ = lean_apply_1(v___f_2449_, v_____r_2450_);
return v___x_2451_;
}
}
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg___lam__4(lean_object* v_inst_2452_, lean_object* v_inst_2453_, lean_object* v_inst_2454_, lean_object* v_n_2455_, lean_object* v_toBind_2456_, lean_object* v___f_2457_, lean_object* v_____do__lift_2458_){
_start:
{
lean_object* v___x_2459_; lean_object* v___x_2460_; 
v___x_2459_ = l_Lean_throwUnknownConstantAt___redArg(v_inst_2452_, v_inst_2453_, v_inst_2454_, v_____do__lift_2458_, v_n_2455_);
v___x_2460_ = lean_apply_4(v_toBind_2456_, lean_box(0), lean_box(0), v___x_2459_, v___f_2457_);
return v___x_2460_;
}
}
LEAN_EXPORT lean_object* l_Lean_filterFieldList___redArg(lean_object* v_inst_2463_, lean_object* v_inst_2464_, lean_object* v_inst_2465_, lean_object* v_n_2466_, lean_object* v_cs_2467_){
_start:
{
lean_object* v_toApplicative_2468_; lean_object* v_toBind_2469_; lean_object* v_toPure_2470_; lean_object* v_toMonadRef_2471_; lean_object* v___f_2472_; lean_object* v___f_2473_; lean_object* v___x_2474_; lean_object* v_cs_2475_; lean_object* v___f_2476_; uint8_t v___x_2477_; 
v_toApplicative_2468_ = lean_ctor_get(v_inst_2463_, 0);
v_toBind_2469_ = lean_ctor_get(v_inst_2463_, 1);
lean_inc(v_toBind_2469_);
v_toPure_2470_ = lean_ctor_get(v_toApplicative_2468_, 1);
v_toMonadRef_2471_ = lean_ctor_get(v_inst_2465_, 1);
v___f_2472_ = ((lean_object*)(l_Lean_filterFieldList___redArg___closed__0));
v___f_2473_ = ((lean_object*)(l_Lean_filterFieldList___redArg___closed__1));
v___x_2474_ = lean_box(0);
v_cs_2475_ = l_List_filterTR_loop___redArg(v___f_2472_, v_cs_2467_, v___x_2474_);
lean_inc(v_toPure_2470_);
lean_inc(v_cs_2475_);
v___f_2476_ = lean_alloc_closure((void*)(l_Lean_filterFieldList___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2476_, 0, v___f_2473_);
lean_closure_set(v___f_2476_, 1, v_cs_2475_);
lean_closure_set(v___f_2476_, 2, v_toPure_2470_);
v___x_2477_ = l_List_isEmpty___redArg(v_cs_2475_);
if (v___x_2477_ == 0)
{
lean_object* v___x_2478_; lean_object* v___x_2479_; 
lean_inc(v_toPure_2470_);
lean_dec_ref(v___f_2476_);
lean_dec(v_toBind_2469_);
lean_dec(v_n_2466_);
lean_dec_ref(v_inst_2465_);
lean_dec_ref(v_inst_2464_);
lean_dec_ref(v_inst_2463_);
v___x_2478_ = lean_box(0);
v___x_2479_ = l_Lean_filterFieldList___redArg___lam__2(v___f_2473_, v_cs_2475_, v_toPure_2470_, v___x_2478_);
return v___x_2479_;
}
else
{
lean_object* v_getRef_2480_; lean_object* v___f_2481_; lean_object* v___f_2482_; lean_object* v___x_2483_; 
lean_dec(v_cs_2475_);
v_getRef_2480_ = lean_ctor_get(v_toMonadRef_2471_, 0);
lean_inc(v_getRef_2480_);
v___f_2481_ = lean_alloc_closure((void*)(l_Lean_filterFieldList___redArg___lam__3), 2, 1);
lean_closure_set(v___f_2481_, 0, v___f_2476_);
lean_inc(v_toBind_2469_);
v___f_2482_ = lean_alloc_closure((void*)(l_Lean_filterFieldList___redArg___lam__4), 7, 6);
lean_closure_set(v___f_2482_, 0, v_inst_2463_);
lean_closure_set(v___f_2482_, 1, v_inst_2464_);
lean_closure_set(v___f_2482_, 2, v_inst_2465_);
lean_closure_set(v___f_2482_, 3, v_n_2466_);
lean_closure_set(v___f_2482_, 4, v_toBind_2469_);
lean_closure_set(v___f_2482_, 5, v___f_2481_);
v___x_2483_ = lean_apply_4(v_toBind_2469_, lean_box(0), lean_box(0), v_getRef_2480_, v___f_2482_);
return v___x_2483_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_filterFieldList(lean_object* v_m_2484_, lean_object* v_inst_2485_, lean_object* v_inst_2486_, lean_object* v_inst_2487_, lean_object* v_n_2488_, lean_object* v_cs_2489_){
_start:
{
lean_object* v___x_2490_; 
v___x_2490_ = l_Lean_filterFieldList___redArg(v_inst_2485_, v_inst_2486_, v_inst_2487_, v_n_2488_, v_cs_2489_);
return v___x_2490_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___redArg___lam__0(lean_object* v_inst_2491_, lean_object* v_inst_2492_, lean_object* v_inst_2493_, lean_object* v_n_2494_, lean_object* v_cs_2495_){
_start:
{
lean_object* v___x_2496_; 
v___x_2496_ = l_Lean_filterFieldList___redArg(v_inst_2491_, v_inst_2492_, v_inst_2493_, v_n_2494_, v_cs_2495_);
return v___x_2496_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___redArg(lean_object* v_inst_2497_, lean_object* v_inst_2498_, lean_object* v_inst_2499_, lean_object* v_inst_2500_, lean_object* v_inst_2501_, lean_object* v_inst_2502_, lean_object* v_inst_2503_, lean_object* v_n_2504_){
_start:
{
lean_object* v_toBind_2505_; lean_object* v___f_2506_; uint8_t v___x_2507_; lean_object* v___x_2508_; lean_object* v___x_2509_; 
v_toBind_2505_ = lean_ctor_get(v_inst_2497_, 1);
lean_inc(v_toBind_2505_);
lean_inc(v_n_2504_);
lean_inc_ref(v_inst_2499_);
lean_inc_ref(v_inst_2497_);
v___f_2506_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___redArg___lam__0), 5, 4);
lean_closure_set(v___f_2506_, 0, v_inst_2497_);
lean_closure_set(v___f_2506_, 1, v_inst_2499_);
lean_closure_set(v___f_2506_, 2, v_inst_2503_);
lean_closure_set(v___f_2506_, 3, v_n_2504_);
v___x_2507_ = 1;
v___x_2508_ = l_Lean_resolveGlobalName___redArg(v_inst_2497_, v_inst_2498_, v_inst_2499_, v_inst_2500_, v_inst_2501_, v_inst_2502_, v_n_2504_, v___x_2507_);
v___x_2509_ = lean_apply_4(v_toBind_2505_, lean_box(0), lean_box(0), v___x_2508_, v___f_2506_);
return v___x_2509_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore(lean_object* v_m_2510_, lean_object* v_inst_2511_, lean_object* v_inst_2512_, lean_object* v_inst_2513_, lean_object* v_inst_2514_, lean_object* v_inst_2515_, lean_object* v_inst_2516_, lean_object* v_inst_2517_, lean_object* v_n_2518_){
_start:
{
lean_object* v___x_2519_; 
v___x_2519_ = l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___redArg(v_inst_2511_, v_inst_2512_, v_inst_2513_, v_inst_2514_, v_inst_2515_, v_inst_2516_, v_inst_2517_, v_n_2518_);
return v___x_2519_;
}
}
LEAN_EXPORT lean_object* l_Lean_ensureNoOverload___redArg___lam__0(lean_object* v_declName_2520_){
_start:
{
lean_object* v___x_2521_; lean_object* v___x_2522_; 
v___x_2521_ = lean_box(0);
v___x_2522_ = l_Lean_mkConst(v_declName_2520_, v___x_2521_);
return v___x_2522_;
}
}
static lean_object* _init_l_Lean_ensureNoOverload___redArg___closed__2(void){
_start:
{
lean_object* v___x_2525_; lean_object* v___x_2526_; 
v___x_2525_ = ((lean_object*)(l_Lean_ensureNoOverload___redArg___closed__1));
v___x_2526_ = l_Lean_stringToMessageData(v___x_2525_);
return v___x_2526_;
}
}
static lean_object* _init_l_Lean_ensureNoOverload___redArg___closed__4(void){
_start:
{
lean_object* v___x_2528_; lean_object* v___x_2529_; 
v___x_2528_ = ((lean_object*)(l_Lean_ensureNoOverload___redArg___closed__3));
v___x_2529_ = l_Lean_stringToMessageData(v___x_2528_);
return v___x_2529_;
}
}
LEAN_EXPORT lean_object* l_Lean_ensureNoOverload___redArg(lean_object* v_inst_2531_, lean_object* v_inst_2532_, lean_object* v_n_2533_, lean_object* v_cs_2534_){
_start:
{
lean_object* v_toApplicative_2535_; lean_object* v_toPure_2536_; lean_object* v___f_2537_; 
v_toApplicative_2535_ = lean_ctor_get(v_inst_2531_, 0);
v_toPure_2536_ = lean_ctor_get(v_toApplicative_2535_, 1);
v___f_2537_ = ((lean_object*)(l_Lean_ensureNoOverload___redArg___closed__0));
if (lean_obj_tag(v_cs_2534_) == 1)
{
lean_object* v_tail_2551_; 
v_tail_2551_ = lean_ctor_get(v_cs_2534_, 1);
if (lean_obj_tag(v_tail_2551_) == 0)
{
lean_object* v_head_2552_; lean_object* v___x_2553_; 
lean_inc(v_toPure_2536_);
lean_dec(v_n_2533_);
lean_dec_ref(v_inst_2532_);
lean_dec_ref(v_inst_2531_);
v_head_2552_ = lean_ctor_get(v_cs_2534_, 0);
lean_inc(v_head_2552_);
lean_dec_ref_known(v_cs_2534_, 2);
v___x_2553_ = lean_apply_2(v_toPure_2536_, lean_box(0), v_head_2552_);
return v___x_2553_;
}
else
{
goto v___jp_2538_;
}
}
else
{
goto v___jp_2538_;
}
v___jp_2538_:
{
lean_object* v___x_2539_; lean_object* v___x_2540_; lean_object* v___x_2541_; lean_object* v___x_2542_; lean_object* v___x_2543_; lean_object* v___x_2544_; lean_object* v___x_2545_; lean_object* v___x_2546_; lean_object* v___x_2547_; lean_object* v___x_2548_; lean_object* v___x_2549_; lean_object* v___x_2550_; 
v___x_2539_ = lean_obj_once(&l_Lean_ensureNoOverload___redArg___closed__2, &l_Lean_ensureNoOverload___redArg___closed__2_once, _init_l_Lean_ensureNoOverload___redArg___closed__2);
v___x_2540_ = l_Lean_MessageData_ofName(v_n_2533_);
v___x_2541_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2541_, 0, v___x_2539_);
lean_ctor_set(v___x_2541_, 1, v___x_2540_);
v___x_2542_ = lean_obj_once(&l_Lean_ensureNoOverload___redArg___closed__4, &l_Lean_ensureNoOverload___redArg___closed__4_once, _init_l_Lean_ensureNoOverload___redArg___closed__4);
v___x_2543_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2543_, 0, v___x_2541_);
lean_ctor_set(v___x_2543_, 1, v___x_2542_);
v___x_2544_ = lean_box(0);
v___x_2545_ = l_List_mapTR_loop___redArg(v___f_2537_, v_cs_2534_, v___x_2544_);
v___x_2546_ = ((lean_object*)(l_Lean_ensureNoOverload___redArg___closed__5));
v___x_2547_ = l_List_mapTR_loop___redArg(v___x_2546_, v___x_2545_, v___x_2544_);
v___x_2548_ = l_Lean_MessageData_ofList(v___x_2547_);
v___x_2549_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2549_, 0, v___x_2543_);
lean_ctor_set(v___x_2549_, 1, v___x_2548_);
v___x_2550_ = l_Lean_throwError___redArg(v_inst_2531_, v_inst_2532_, v___x_2549_);
return v___x_2550_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ensureNoOverload(lean_object* v_m_2554_, lean_object* v_inst_2555_, lean_object* v_inst_2556_, lean_object* v_n_2557_, lean_object* v_cs_2558_){
_start:
{
lean_object* v___x_2559_; 
v___x_2559_ = l_Lean_ensureNoOverload___redArg(v_inst_2555_, v_inst_2556_, v_n_2557_, v_cs_2558_);
return v___x_2559_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConstNoOverloadCore___redArg___lam__0(lean_object* v_inst_2560_, lean_object* v_inst_2561_, lean_object* v_n_2562_, lean_object* v_____do__lift_2563_){
_start:
{
lean_object* v___x_2564_; 
v___x_2564_ = l_Lean_ensureNoOverload___redArg(v_inst_2560_, v_inst_2561_, v_n_2562_, v_____do__lift_2563_);
return v___x_2564_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConstNoOverloadCore___redArg(lean_object* v_inst_2565_, lean_object* v_inst_2566_, lean_object* v_inst_2567_, lean_object* v_inst_2568_, lean_object* v_inst_2569_, lean_object* v_inst_2570_, lean_object* v_inst_2571_, lean_object* v_n_2572_){
_start:
{
lean_object* v_toBind_2573_; lean_object* v___f_2574_; lean_object* v___x_2575_; lean_object* v___x_2576_; 
v_toBind_2573_ = lean_ctor_get(v_inst_2565_, 1);
lean_inc(v_toBind_2573_);
lean_inc(v_n_2572_);
lean_inc_ref(v_inst_2571_);
lean_inc_ref(v_inst_2565_);
v___f_2574_ = lean_alloc_closure((void*)(l_Lean_resolveGlobalConstNoOverloadCore___redArg___lam__0), 4, 3);
lean_closure_set(v___f_2574_, 0, v_inst_2565_);
lean_closure_set(v___f_2574_, 1, v_inst_2571_);
lean_closure_set(v___f_2574_, 2, v_n_2572_);
v___x_2575_ = l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore___redArg(v_inst_2565_, v_inst_2566_, v_inst_2567_, v_inst_2568_, v_inst_2569_, v_inst_2570_, v_inst_2571_, v_n_2572_);
v___x_2576_ = lean_apply_4(v_toBind_2573_, lean_box(0), lean_box(0), v___x_2575_, v___f_2574_);
return v___x_2576_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConstNoOverloadCore(lean_object* v_m_2577_, lean_object* v_inst_2578_, lean_object* v_inst_2579_, lean_object* v_inst_2580_, lean_object* v_inst_2581_, lean_object* v_inst_2582_, lean_object* v_inst_2583_, lean_object* v_inst_2584_, lean_object* v_n_2585_){
_start:
{
lean_object* v___x_2586_; 
v___x_2586_ = l_Lean_resolveGlobalConstNoOverloadCore___redArg(v_inst_2578_, v_inst_2579_, v_inst_2580_, v_inst_2581_, v_inst_2582_, v_inst_2583_, v_inst_2584_, v_n_2585_);
return v___x_2586_;
}
}
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve___redArg___lam__0(lean_object* v_x_2587_){
_start:
{
if (lean_ptr_tag(v_x_2587_) == 1)
{
lean_object* v_fields_2588_; 
v_fields_2588_ = lean_ctor_get(v_x_2587_, 1);
if (lean_obj_tag(v_fields_2588_) == 0)
{
lean_object* v_n_2589_; lean_object* v___x_2590_; 
v_n_2589_ = lean_ctor_get(v_x_2587_, 0);
lean_inc(v_n_2589_);
v___x_2590_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2590_, 0, v_n_2589_);
return v___x_2590_;
}
else
{
lean_object* v___x_2591_; 
v___x_2591_ = lean_box(0);
return v___x_2591_;
}
}
else
{
lean_object* v___x_2592_; 
v___x_2592_ = lean_box(0);
return v___x_2592_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve___redArg___lam__0___boxed(lean_object* v_x_2593_){
_start:
{
lean_object* v_res_2594_; 
v_res_2594_ = l_Lean_preprocessSyntaxAndResolve___redArg___lam__0(v_x_2593_);
lean_dec_ref(v_x_2593_);
return v_res_2594_;
}
}
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve___redArg___lam__1(lean_object* v_stx_2595_, lean_object* v_withRef_2596_, lean_object* v___x_2597_, lean_object* v_oldRef_2598_){
_start:
{
lean_object* v_ref_2599_; lean_object* v___x_2600_; 
v_ref_2599_ = l_Lean_replaceRef(v_stx_2595_, v_oldRef_2598_);
v___x_2600_ = lean_apply_3(v_withRef_2596_, lean_box(0), v_ref_2599_, v___x_2597_);
return v___x_2600_;
}
}
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve___redArg___lam__1___boxed(lean_object* v_stx_2601_, lean_object* v_withRef_2602_, lean_object* v___x_2603_, lean_object* v_oldRef_2604_){
_start:
{
lean_object* v_res_2605_; 
v_res_2605_ = l_Lean_preprocessSyntaxAndResolve___redArg___lam__1(v_stx_2601_, v_withRef_2602_, v___x_2603_, v_oldRef_2604_);
lean_dec(v_oldRef_2604_);
lean_dec(v_stx_2601_);
return v_res_2605_;
}
}
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve___redArg(lean_object* v_inst_2607_, lean_object* v_inst_2608_, lean_object* v_stx_2609_, lean_object* v_k_2610_){
_start:
{
if (lean_obj_tag(v_stx_2609_) == 3)
{
lean_object* v_toApplicative_2611_; lean_object* v_toBind_2612_; lean_object* v_toPure_2613_; lean_object* v_toMonadRef_2614_; lean_object* v_val_2615_; lean_object* v_preresolved_2616_; lean_object* v___f_2617_; lean_object* v___x_2618_; lean_object* v_pre_2619_; uint8_t v___x_2620_; 
v_toApplicative_2611_ = lean_ctor_get(v_inst_2607_, 0);
lean_inc_ref(v_toApplicative_2611_);
v_toBind_2612_ = lean_ctor_get(v_inst_2607_, 1);
lean_inc(v_toBind_2612_);
lean_dec_ref(v_inst_2607_);
v_toPure_2613_ = lean_ctor_get(v_toApplicative_2611_, 1);
lean_inc(v_toPure_2613_);
lean_dec_ref(v_toApplicative_2611_);
v_toMonadRef_2614_ = lean_ctor_get(v_inst_2608_, 1);
lean_inc_ref(v_toMonadRef_2614_);
lean_dec_ref(v_inst_2608_);
v_val_2615_ = lean_ctor_get(v_stx_2609_, 2);
v_preresolved_2616_ = lean_ctor_get(v_stx_2609_, 3);
v___f_2617_ = ((lean_object*)(l_Lean_preprocessSyntaxAndResolve___redArg___closed__0));
v___x_2618_ = ((lean_object*)(l_Lean_resolveNamespace___redArg___closed__1));
lean_inc(v_preresolved_2616_);
v_pre_2619_ = l_List_filterMapTR_go___redArg(v___f_2617_, v_preresolved_2616_, v___x_2618_);
v___x_2620_ = l_List_isEmpty___redArg(v_pre_2619_);
if (v___x_2620_ == 0)
{
lean_object* v___x_2621_; 
lean_dec_ref(v_toMonadRef_2614_);
lean_dec(v_toBind_2612_);
lean_dec_ref_known(v_stx_2609_, 4);
lean_dec(v_k_2610_);
v___x_2621_ = lean_apply_2(v_toPure_2613_, lean_box(0), v_pre_2619_);
return v___x_2621_;
}
else
{
lean_object* v_getRef_2622_; lean_object* v_withRef_2623_; lean_object* v___x_2624_; lean_object* v___f_2625_; lean_object* v___x_2626_; 
lean_dec(v_pre_2619_);
lean_dec(v_toPure_2613_);
v_getRef_2622_ = lean_ctor_get(v_toMonadRef_2614_, 0);
lean_inc(v_getRef_2622_);
v_withRef_2623_ = lean_ctor_get(v_toMonadRef_2614_, 1);
lean_inc(v_withRef_2623_);
lean_dec_ref(v_toMonadRef_2614_);
lean_inc(v_val_2615_);
v___x_2624_ = lean_apply_1(v_k_2610_, v_val_2615_);
v___f_2625_ = lean_alloc_closure((void*)(l_Lean_preprocessSyntaxAndResolve___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_2625_, 0, v_stx_2609_);
lean_closure_set(v___f_2625_, 1, v_withRef_2623_);
lean_closure_set(v___f_2625_, 2, v___x_2624_);
v___x_2626_ = lean_apply_4(v_toBind_2612_, lean_box(0), lean_box(0), v_getRef_2622_, v___f_2625_);
return v___x_2626_;
}
}
else
{
lean_object* v___x_2627_; lean_object* v___x_2628_; 
lean_dec(v_k_2610_);
v___x_2627_ = lean_obj_once(&l_Lean_resolveNamespace___redArg___closed__4, &l_Lean_resolveNamespace___redArg___closed__4_once, _init_l_Lean_resolveNamespace___redArg___closed__4);
v___x_2628_ = l_Lean_throwErrorAt___redArg(v_inst_2607_, v_inst_2608_, v_stx_2609_, v___x_2627_);
return v___x_2628_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_preprocessSyntaxAndResolve(lean_object* v_m_2629_, lean_object* v_inst_2630_, lean_object* v_inst_2631_, lean_object* v_stx_2632_, lean_object* v_k_2633_){
_start:
{
lean_object* v___x_2634_; 
v___x_2634_ = l_Lean_preprocessSyntaxAndResolve___redArg(v_inst_2630_, v_inst_2631_, v_stx_2632_, v_k_2633_);
return v___x_2634_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConst___redArg(lean_object* v_inst_2635_, lean_object* v_inst_2636_, lean_object* v_inst_2637_, lean_object* v_inst_2638_, lean_object* v_inst_2639_, lean_object* v_inst_2640_, lean_object* v_inst_2641_, lean_object* v_stx_2642_){
_start:
{
lean_object* v___x_2643_; lean_object* v___x_2644_; 
lean_inc_ref(v_inst_2641_);
lean_inc_ref(v_inst_2635_);
v___x_2643_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_resolveGlobalConstCore), 9, 8);
lean_closure_set(v___x_2643_, 0, lean_box(0));
lean_closure_set(v___x_2643_, 1, v_inst_2635_);
lean_closure_set(v___x_2643_, 2, v_inst_2636_);
lean_closure_set(v___x_2643_, 3, v_inst_2637_);
lean_closure_set(v___x_2643_, 4, v_inst_2638_);
lean_closure_set(v___x_2643_, 5, v_inst_2639_);
lean_closure_set(v___x_2643_, 6, v_inst_2640_);
lean_closure_set(v___x_2643_, 7, v_inst_2641_);
v___x_2644_ = l_Lean_preprocessSyntaxAndResolve___redArg(v_inst_2635_, v_inst_2641_, v_stx_2642_, v___x_2643_);
return v___x_2644_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConst(lean_object* v_m_2645_, lean_object* v_inst_2646_, lean_object* v_inst_2647_, lean_object* v_inst_2648_, lean_object* v_inst_2649_, lean_object* v_inst_2650_, lean_object* v_inst_2651_, lean_object* v_inst_2652_, lean_object* v_stx_2653_){
_start:
{
lean_object* v___x_2654_; 
v___x_2654_ = l_Lean_resolveGlobalConst___redArg(v_inst_2646_, v_inst_2647_, v_inst_2648_, v_inst_2649_, v_inst_2650_, v_inst_2651_, v_inst_2652_, v_stx_2653_);
return v___x_2654_;
}
}
static lean_object* _init_l_Lean_ensureNonAmbiguous___redArg___closed__1(void){
_start:
{
lean_object* v___x_2656_; lean_object* v___x_2657_; lean_object* v___x_2658_; lean_object* v___x_2659_; lean_object* v___x_2660_; lean_object* v___x_2661_; 
v___x_2656_ = ((lean_object*)(l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__2));
v___x_2657_ = lean_unsigned_to_nat(11u);
v___x_2658_ = lean_unsigned_to_nat(457u);
v___x_2659_ = ((lean_object*)(l_Lean_ensureNonAmbiguous___redArg___closed__0));
v___x_2660_ = ((lean_object*)(l_Lean_ResolveName_resolveNamespaceUsingScope_x3f___closed__0));
v___x_2661_ = l_mkPanicMessageWithDecl(v___x_2660_, v___x_2659_, v___x_2658_, v___x_2657_, v___x_2656_);
return v___x_2661_;
}
}
LEAN_EXPORT lean_object* l_Lean_ensureNonAmbiguous___redArg(lean_object* v_inst_2665_, lean_object* v_inst_2666_, lean_object* v_id_2667_, lean_object* v_cs_2668_){
_start:
{
if (!lean_is_scalar(v_cs_2668_))
{
lean_object* v_tail_2673_; 
v_tail_2673_ = lean_ctor_get(v_cs_2668_, 1);
if (lean_obj_tag(v_tail_2673_) == 0)
{
lean_object* v_toApplicative_2674_; lean_object* v_toPure_2675_; lean_object* v_head_2676_; lean_object* v___x_2677_; 
v_toApplicative_2674_ = lean_ctor_get(v_inst_2665_, 0);
lean_inc_ref(v_toApplicative_2674_);
lean_dec(v_id_2667_);
lean_dec_ref(v_inst_2666_);
lean_dec_ref(v_inst_2665_);
v_toPure_2675_ = lean_ctor_get(v_toApplicative_2674_, 1);
lean_inc(v_toPure_2675_);
lean_dec_ref(v_toApplicative_2674_);
v_head_2676_ = lean_ctor_get(v_cs_2668_, 0);
lean_inc(v_head_2676_);
lean_dec_ref_known(v_cs_2668_, 2);
v___x_2677_ = lean_apply_2(v_toPure_2675_, lean_box(0), v_head_2676_);
return v___x_2677_;
}
else
{
lean_object* v___f_2678_; lean_object* v___x_2679_; lean_object* v___x_2680_; lean_object* v___x_2681_; uint8_t v___x_2682_; lean_object* v___x_2683_; lean_object* v___x_2684_; lean_object* v___x_2685_; lean_object* v___x_2686_; lean_object* v___x_2687_; lean_object* v___x_2688_; lean_object* v___x_2689_; lean_object* v___x_2690_; lean_object* v___x_2691_; lean_object* v___x_2692_; lean_object* v___x_2693_; lean_object* v___x_2694_; lean_object* v___x_2695_; lean_object* v___x_2696_; 
v___f_2678_ = ((lean_object*)(l_Lean_ensureNoOverload___redArg___closed__0));
v___x_2679_ = ((lean_object*)(l_Lean_ensureNonAmbiguous___redArg___closed__2));
v___x_2680_ = ((lean_object*)(l_Lean_ensureNonAmbiguous___redArg___closed__3));
v___x_2681_ = lean_box(0);
v___x_2682_ = 0;
lean_inc(v_id_2667_);
v___x_2683_ = l_Lean_Syntax_formatStx(v_id_2667_, v___x_2681_, v___x_2682_);
v___x_2684_ = l_Std_Format_defWidth;
v___x_2685_ = lean_unsigned_to_nat(0u);
v___x_2686_ = l_Std_Format_pretty(v___x_2683_, v___x_2684_, v___x_2685_, v___x_2685_);
v___x_2687_ = lean_string_append(v___x_2680_, v___x_2686_);
lean_dec_ref(v___x_2686_);
v___x_2688_ = ((lean_object*)(l_Lean_ensureNonAmbiguous___redArg___closed__4));
v___x_2689_ = lean_string_append(v___x_2687_, v___x_2688_);
v___x_2690_ = lean_box(0);
v___x_2691_ = l_List_mapTR_loop___redArg(v___f_2678_, v_cs_2668_, v___x_2690_);
v___x_2692_ = l_List_toString___redArg(v___x_2679_, v___x_2691_);
v___x_2693_ = lean_string_append(v___x_2689_, v___x_2692_);
lean_dec_ref(v___x_2692_);
v___x_2694_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2694_, 0, v___x_2693_);
v___x_2695_ = l_Lean_MessageData_ofFormat(v___x_2694_);
v___x_2696_ = l_Lean_throwErrorAt___redArg(v_inst_2665_, v_inst_2666_, v_id_2667_, v___x_2695_);
return v___x_2696_;
}
}
else
{
lean_object* v___x_2669_; lean_object* v___x_2670_; lean_object* v___x_2671_; lean_object* v___x_2672_; 
lean_dec(v_id_2667_);
lean_dec_ref(v_inst_2666_);
v___x_2669_ = lean_box(0);
v___x_2670_ = l_instInhabitedOfMonad___redArg(v_inst_2665_, v___x_2669_);
v___x_2671_ = lean_obj_once(&l_Lean_ensureNonAmbiguous___redArg___closed__1, &l_Lean_ensureNonAmbiguous___redArg___closed__1_once, _init_l_Lean_ensureNonAmbiguous___redArg___closed__1);
v___x_2672_ = l_panic___redArg(v___x_2670_, v___x_2671_);
lean_dec(v___x_2670_);
return v___x_2672_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ensureNonAmbiguous(lean_object* v_m_2697_, lean_object* v_inst_2698_, lean_object* v_inst_2699_, lean_object* v_id_2700_, lean_object* v_cs_2701_){
_start:
{
lean_object* v___x_2702_; 
v___x_2702_ = l_Lean_ensureNonAmbiguous___redArg(v_inst_2698_, v_inst_2699_, v_id_2700_, v_cs_2701_);
return v___x_2702_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConstNoOverload___redArg___lam__0(lean_object* v_inst_2703_, lean_object* v_inst_2704_, lean_object* v_id_2705_, lean_object* v_____do__lift_2706_){
_start:
{
lean_object* v___x_2707_; 
v___x_2707_ = l_Lean_ensureNonAmbiguous___redArg(v_inst_2703_, v_inst_2704_, v_id_2705_, v_____do__lift_2706_);
return v___x_2707_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConstNoOverload___redArg(lean_object* v_inst_2708_, lean_object* v_inst_2709_, lean_object* v_inst_2710_, lean_object* v_inst_2711_, lean_object* v_inst_2712_, lean_object* v_inst_2713_, lean_object* v_inst_2714_, lean_object* v_id_2715_){
_start:
{
lean_object* v_toBind_2716_; lean_object* v___f_2717_; lean_object* v___x_2718_; lean_object* v___x_2719_; 
v_toBind_2716_ = lean_ctor_get(v_inst_2708_, 1);
lean_inc(v_toBind_2716_);
lean_inc(v_id_2715_);
lean_inc_ref(v_inst_2714_);
lean_inc_ref(v_inst_2708_);
v___f_2717_ = lean_alloc_closure((void*)(l_Lean_resolveGlobalConstNoOverload___redArg___lam__0), 4, 3);
lean_closure_set(v___f_2717_, 0, v_inst_2708_);
lean_closure_set(v___f_2717_, 1, v_inst_2714_);
lean_closure_set(v___f_2717_, 2, v_id_2715_);
v___x_2718_ = l_Lean_resolveGlobalConst___redArg(v_inst_2708_, v_inst_2709_, v_inst_2710_, v_inst_2711_, v_inst_2712_, v_inst_2713_, v_inst_2714_, v_id_2715_);
v___x_2719_ = lean_apply_4(v_toBind_2716_, lean_box(0), lean_box(0), v___x_2718_, v___f_2717_);
return v___x_2719_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveGlobalConstNoOverload(lean_object* v_m_2720_, lean_object* v_inst_2721_, lean_object* v_inst_2722_, lean_object* v_inst_2723_, lean_object* v_inst_2724_, lean_object* v_inst_2725_, lean_object* v_inst_2726_, lean_object* v_inst_2727_, lean_object* v_id_2728_){
_start:
{
lean_object* v___x_2729_; 
v___x_2729_ = l_Lean_resolveGlobalConstNoOverload___redArg(v_inst_2721_, v_inst_2722_, v_inst_2723_, v_inst_2724_, v_inst_2725_, v_inst_2726_, v_inst_2727_, v_id_2728_);
return v___x_2729_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__0(lean_object* v_fst_2730_, lean_object* v_snd_2731_, lean_object* v_toPure_2732_, lean_object* v_____r_2733_){
_start:
{
lean_object* v___x_2734_; lean_object* v___x_2735_; lean_object* v___x_2736_; lean_object* v___x_2737_; 
v___x_2734_ = l_Lean_LocalDecl_toExpr(v_fst_2730_);
v___x_2735_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2735_, 0, v___x_2734_);
lean_ctor_set(v___x_2735_, 1, v_snd_2731_);
v___x_2736_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2736_, 0, v___x_2735_);
v___x_2737_ = lean_apply_2(v_toPure_2732_, lean_box(0), v___x_2736_);
return v___x_2737_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__1(lean_object* v_snd_2738_, lean_object* v_x_2739_){
_start:
{
lean_object* v_snd_2740_; lean_object* v___x_2741_; lean_object* v___x_2742_; uint8_t v___x_2743_; 
v_snd_2740_ = lean_ctor_get(v_x_2739_, 1);
v___x_2741_ = l_List_lengthTR___redArg(v_snd_2740_);
v___x_2742_ = l_List_lengthTR___redArg(v_snd_2738_);
v___x_2743_ = lean_nat_dec_lt(v___x_2741_, v___x_2742_);
lean_dec(v___x_2742_);
lean_dec(v___x_2741_);
return v___x_2743_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__1___boxed(lean_object* v_snd_2744_, lean_object* v_x_2745_){
_start:
{
uint8_t v_res_2746_; lean_object* v_r_2747_; 
v_res_2746_ = l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__1(v_snd_2744_, v_x_2745_);
lean_dec_ref(v_x_2745_);
lean_dec(v_snd_2744_);
v_r_2747_ = lean_box(v_res_2746_);
return v_r_2747_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__2(lean_object* v___f_2748_, lean_object* v___f_2749_, lean_object* v_toPure_2750_, lean_object* v_r_2751_){
_start:
{
uint8_t v___x_2752_; 
v___x_2752_ = l_List_any___redArg(v_r_2751_, v___f_2748_);
if (v___x_2752_ == 0)
{
lean_object* v___x_2753_; lean_object* v___x_2754_; 
lean_dec(v_toPure_2750_);
v___x_2753_ = lean_box(0);
v___x_2754_ = lean_apply_1(v___f_2749_, v___x_2753_);
return v___x_2754_;
}
else
{
lean_object* v___x_2755_; lean_object* v___x_2756_; 
lean_dec(v___f_2749_);
v___x_2755_ = lean_box(0);
v___x_2756_ = lean_apply_2(v_toPure_2750_, lean_box(0), v___x_2755_);
return v___x_2756_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg(lean_object* v_inst_2757_, lean_object* v_inst_2758_, lean_object* v_inst_2759_, lean_object* v_inst_2760_, lean_object* v_inst_2761_, lean_object* v_inst_2762_, lean_object* v_view_2763_, lean_object* v_findLocalDecl_x3f_2764_, lean_object* v_n_2765_, lean_object* v_projs_2766_, lean_object* v_auxDecl_x3f_2767_){
_start:
{
lean_object* v_toApplicative_2768_; lean_object* v_toBind_2769_; lean_object* v_toPure_2770_; lean_object* v_auxDecl_x3f_2772_; lean_object* v_imported_2791_; lean_object* v_ctx_2792_; lean_object* v_scopes_2793_; lean_object* v___x_2794_; lean_object* v___x_2795_; 
v_toApplicative_2768_ = lean_ctor_get(v_inst_2757_, 0);
v_toBind_2769_ = lean_ctor_get(v_inst_2757_, 1);
v_toPure_2770_ = lean_ctor_get(v_toApplicative_2768_, 1);
v_imported_2791_ = lean_ctor_get(v_view_2763_, 1);
v_ctx_2792_ = lean_ctor_get(v_view_2763_, 2);
v_scopes_2793_ = lean_ctor_get(v_view_2763_, 3);
lean_inc(v_scopes_2793_);
lean_inc(v_ctx_2792_);
lean_inc(v_imported_2791_);
lean_inc(v_n_2765_);
v___x_2794_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2794_, 0, v_n_2765_);
lean_ctor_set(v___x_2794_, 1, v_imported_2791_);
lean_ctor_set(v___x_2794_, 2, v_ctx_2792_);
lean_ctor_set(v___x_2794_, 3, v_scopes_2793_);
lean_inc_ref(v_findLocalDecl_x3f_2764_);
v___x_2795_ = lean_apply_1(v_findLocalDecl_x3f_2764_, v___x_2794_);
if (lean_obj_tag(v___x_2795_) == 1)
{
lean_object* v_val_2796_; lean_object* v___x_2798_; uint8_t v_isShared_2799_; uint8_t v_isSharedCheck_2819_; 
v_val_2796_ = lean_ctor_get(v___x_2795_, 0);
v_isSharedCheck_2819_ = !lean_is_exclusive(v___x_2795_);
if (v_isSharedCheck_2819_ == 0)
{
v___x_2798_ = v___x_2795_;
v_isShared_2799_ = v_isSharedCheck_2819_;
goto v_resetjp_2797_;
}
else
{
lean_inc(v_val_2796_);
lean_dec(v___x_2795_);
v___x_2798_ = lean_box(0);
v_isShared_2799_ = v_isSharedCheck_2819_;
goto v_resetjp_2797_;
}
v_resetjp_2797_:
{
uint8_t v___x_2800_; 
v___x_2800_ = l_Lean_LocalDecl_isAuxDecl(v_val_2796_);
if (v___x_2800_ == 0)
{
lean_object* v___x_2802_; uint8_t v_isShared_2803_; uint8_t v_isSharedCheck_2812_; 
lean_inc(v_toPure_2770_);
lean_dec(v_auxDecl_x3f_2767_);
lean_dec(v_n_2765_);
lean_dec_ref(v_findLocalDecl_x3f_2764_);
lean_dec_ref(v_view_2763_);
lean_dec(v_inst_2762_);
lean_dec_ref(v_inst_2761_);
lean_dec_ref(v_inst_2760_);
lean_dec_ref(v_inst_2759_);
lean_dec_ref(v_inst_2758_);
v_isSharedCheck_2812_ = !lean_is_exclusive(v_inst_2757_);
if (v_isSharedCheck_2812_ == 0)
{
lean_object* v_unused_2813_; lean_object* v_unused_2814_; 
v_unused_2813_ = lean_ctor_get(v_inst_2757_, 1);
lean_dec(v_unused_2813_);
v_unused_2814_ = lean_ctor_get(v_inst_2757_, 0);
lean_dec(v_unused_2814_);
v___x_2802_ = v_inst_2757_;
v_isShared_2803_ = v_isSharedCheck_2812_;
goto v_resetjp_2801_;
}
else
{
lean_dec(v_inst_2757_);
v___x_2802_ = lean_box(0);
v_isShared_2803_ = v_isSharedCheck_2812_;
goto v_resetjp_2801_;
}
v_resetjp_2801_:
{
lean_object* v___x_2804_; lean_object* v___x_2806_; 
v___x_2804_ = l_Lean_LocalDecl_toExpr(v_val_2796_);
if (v_isShared_2803_ == 0)
{
lean_ctor_set(v___x_2802_, 1, v_projs_2766_);
lean_ctor_set(v___x_2802_, 0, v___x_2804_);
v___x_2806_ = v___x_2802_;
goto v_reusejp_2805_;
}
else
{
lean_object* v_reuseFailAlloc_2811_; 
v_reuseFailAlloc_2811_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2811_, 0, v___x_2804_);
lean_ctor_set(v_reuseFailAlloc_2811_, 1, v_projs_2766_);
v___x_2806_ = v_reuseFailAlloc_2811_;
goto v_reusejp_2805_;
}
v_reusejp_2805_:
{
lean_object* v___x_2808_; 
if (v_isShared_2799_ == 0)
{
lean_ctor_set(v___x_2798_, 0, v___x_2806_);
v___x_2808_ = v___x_2798_;
goto v_reusejp_2807_;
}
else
{
lean_object* v_reuseFailAlloc_2810_; 
v_reuseFailAlloc_2810_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2810_, 0, v___x_2806_);
v___x_2808_ = v_reuseFailAlloc_2810_;
goto v_reusejp_2807_;
}
v_reusejp_2807_:
{
lean_object* v___x_2809_; 
v___x_2809_ = lean_apply_2(v_toPure_2770_, lean_box(0), v___x_2808_);
return v___x_2809_;
}
}
}
}
else
{
if (!lean_is_scalar(v_auxDecl_x3f_2767_))
{
lean_del_object(v___x_2798_);
lean_dec(v_val_2796_);
v_auxDecl_x3f_2772_ = v_auxDecl_x3f_2767_;
goto v___jp_2771_;
}
else
{
lean_object* v___x_2815_; lean_object* v___x_2817_; 
lean_inc(v_projs_2766_);
v___x_2815_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2815_, 0, v_val_2796_);
lean_ctor_set(v___x_2815_, 1, v_projs_2766_);
if (v_isShared_2799_ == 0)
{
lean_ctor_set(v___x_2798_, 0, v___x_2815_);
v___x_2817_ = v___x_2798_;
goto v_reusejp_2816_;
}
else
{
lean_object* v_reuseFailAlloc_2818_; 
v_reuseFailAlloc_2818_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2818_, 0, v___x_2815_);
v___x_2817_ = v_reuseFailAlloc_2818_;
goto v_reusejp_2816_;
}
v_reusejp_2816_:
{
v_auxDecl_x3f_2772_ = v___x_2817_;
goto v___jp_2771_;
}
}
}
}
}
else
{
lean_dec(v___x_2795_);
v_auxDecl_x3f_2772_ = v_auxDecl_x3f_2767_;
goto v___jp_2771_;
}
v___jp_2771_:
{
if (lean_obj_tag(v_n_2765_) == 1)
{
lean_object* v_pre_2773_; lean_object* v_str_2774_; lean_object* v___x_2775_; 
v_pre_2773_ = lean_ctor_get(v_n_2765_, 0);
lean_inc(v_pre_2773_);
v_str_2774_ = lean_ctor_get(v_n_2765_, 1);
lean_inc_ref(v_str_2774_);
lean_dec_ref_known(v_n_2765_, 2);
v___x_2775_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2775_, 0, v_str_2774_);
lean_ctor_set(v___x_2775_, 1, v_projs_2766_);
v_n_2765_ = v_pre_2773_;
v_projs_2766_ = v___x_2775_;
v_auxDecl_x3f_2767_ = v_auxDecl_x3f_2772_;
goto _start;
}
else
{
lean_inc(v_toBind_2769_);
lean_dec(v_projs_2766_);
lean_dec(v_n_2765_);
lean_dec_ref(v_findLocalDecl_x3f_2764_);
if (lean_obj_tag(v_auxDecl_x3f_2772_) == 1)
{
lean_object* v_val_2777_; lean_object* v_fst_2778_; lean_object* v_snd_2779_; lean_object* v___f_2780_; uint8_t v___x_2781_; 
v_val_2777_ = lean_ctor_get(v_auxDecl_x3f_2772_, 0);
lean_inc(v_val_2777_);
lean_dec_ref_known(v_auxDecl_x3f_2772_, 1);
v_fst_2778_ = lean_ctor_get(v_val_2777_, 0);
lean_inc_n(v_fst_2778_, 2);
v_snd_2779_ = lean_ctor_get(v_val_2777_, 1);
lean_inc_n(v_snd_2779_, 2);
lean_dec(v_val_2777_);
lean_inc(v_toPure_2770_);
v___f_2780_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__0), 4, 3);
lean_closure_set(v___f_2780_, 0, v_fst_2778_);
lean_closure_set(v___f_2780_, 1, v_snd_2779_);
lean_closure_set(v___f_2780_, 2, v_toPure_2770_);
v___x_2781_ = l_List_isEmpty___redArg(v_snd_2779_);
if (v___x_2781_ == 0)
{
lean_object* v___f_2782_; lean_object* v___f_2783_; lean_object* v___x_2784_; lean_object* v___x_2785_; lean_object* v___x_2786_; 
lean_dec(v_fst_2778_);
v___f_2782_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_2782_, 0, v_snd_2779_);
lean_inc(v_toPure_2770_);
v___f_2783_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__2), 4, 3);
lean_closure_set(v___f_2783_, 0, v___f_2782_);
lean_closure_set(v___f_2783_, 1, v___f_2780_);
lean_closure_set(v___f_2783_, 2, v_toPure_2770_);
v___x_2784_ = l_Lean_MacroScopesView_review(v_view_2763_);
v___x_2785_ = l_Lean_resolveGlobalName___redArg(v_inst_2757_, v_inst_2758_, v_inst_2759_, v_inst_2760_, v_inst_2761_, v_inst_2762_, v___x_2784_, v___x_2781_);
v___x_2786_ = lean_apply_4(v_toBind_2769_, lean_box(0), lean_box(0), v___x_2785_, v___f_2783_);
return v___x_2786_;
}
else
{
lean_object* v___x_2787_; lean_object* v___x_2788_; 
lean_inc(v_toPure_2770_);
lean_dec_ref(v___f_2780_);
lean_dec(v_toBind_2769_);
lean_dec_ref(v_view_2763_);
lean_dec(v_inst_2762_);
lean_dec_ref(v_inst_2761_);
lean_dec_ref(v_inst_2760_);
lean_dec_ref(v_inst_2759_);
lean_dec_ref(v_inst_2758_);
lean_dec_ref(v_inst_2757_);
v___x_2787_ = lean_box(0);
v___x_2788_ = l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg___lam__0(v_fst_2778_, v_snd_2779_, v_toPure_2770_, v___x_2787_);
return v___x_2788_;
}
}
else
{
lean_object* v___x_2789_; lean_object* v___x_2790_; 
lean_inc(v_toPure_2770_);
lean_dec(v_auxDecl_x3f_2772_);
lean_dec(v_toBind_2769_);
lean_dec_ref(v_view_2763_);
lean_dec(v_inst_2762_);
lean_dec_ref(v_inst_2761_);
lean_dec_ref(v_inst_2760_);
lean_dec_ref(v_inst_2759_);
lean_dec_ref(v_inst_2758_);
lean_dec_ref(v_inst_2757_);
v___x_2789_ = lean_box(0);
v___x_2790_ = lean_apply_2(v_toPure_2770_, lean_box(0), v___x_2789_);
return v___x_2790_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop(lean_object* v_m_2820_, lean_object* v_inst_2821_, lean_object* v_inst_2822_, lean_object* v_inst_2823_, lean_object* v_inst_2824_, lean_object* v_inst_2825_, lean_object* v_inst_2826_, lean_object* v_view_2827_, lean_object* v_findLocalDecl_x3f_2828_, lean_object* v_n_2829_, lean_object* v_projs_2830_, lean_object* v_auxDecl_x3f_2831_){
_start:
{
lean_object* v___x_2832_; 
v___x_2832_ = l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg(v_inst_2821_, v_inst_2822_, v_inst_2823_, v_inst_2824_, v_inst_2825_, v_inst_2826_, v_view_2827_, v_findLocalDecl_x3f_2828_, v_n_2829_, v_projs_2830_, v_auxDecl_x3f_2831_);
return v___x_2832_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_go(lean_object* v_localDecl_2833_, lean_object* v_givenNameView_2834_, lean_object* v_fullDeclName_2835_, lean_object* v_ns_2836_){
_start:
{
lean_object* v_name_2837_; lean_object* v_imported_2838_; lean_object* v_ctx_2839_; lean_object* v_scopes_2840_; lean_object* v___x_2841_; lean_object* v___x_2842_; lean_object* v___x_2843_; uint8_t v___x_2844_; 
v_name_2837_ = lean_ctor_get(v_givenNameView_2834_, 0);
v_imported_2838_ = lean_ctor_get(v_givenNameView_2834_, 1);
v_ctx_2839_ = lean_ctor_get(v_givenNameView_2834_, 2);
v_scopes_2840_ = lean_ctor_get(v_givenNameView_2834_, 3);
lean_inc(v_name_2837_);
lean_inc(v_ns_2836_);
v___x_2841_ = l_Lean_Name_append(v_ns_2836_, v_name_2837_);
lean_inc(v_scopes_2840_);
lean_inc(v_ctx_2839_);
lean_inc(v_imported_2838_);
v___x_2842_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2842_, 0, v___x_2841_);
lean_ctor_set(v___x_2842_, 1, v_imported_2838_);
lean_ctor_set(v___x_2842_, 2, v_ctx_2839_);
lean_ctor_set(v___x_2842_, 3, v_scopes_2840_);
v___x_2843_ = l_Lean_MacroScopesView_review(v___x_2842_);
v___x_2844_ = lean_name_eq(v___x_2843_, v_fullDeclName_2835_);
lean_dec(v___x_2843_);
if (v___x_2844_ == 0)
{
if (lean_obj_tag(v_ns_2836_) == 1)
{
lean_object* v_pre_2845_; 
v_pre_2845_ = lean_ctor_get(v_ns_2836_, 0);
lean_inc(v_pre_2845_);
lean_dec_ref_known(v_ns_2836_, 2);
v_ns_2836_ = v_pre_2845_;
goto _start;
}
else
{
lean_object* v___x_2847_; 
lean_dec(v_ns_2836_);
lean_dec_ref(v_givenNameView_2834_);
lean_dec_ref(v_localDecl_2833_);
v___x_2847_ = lean_box(0);
return v___x_2847_;
}
}
else
{
lean_object* v___x_2848_; 
lean_dec(v_ns_2836_);
lean_dec_ref(v_givenNameView_2834_);
v___x_2848_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2848_, 0, v_localDecl_2833_);
return v___x_2848_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_go___boxed(lean_object* v_localDecl_2849_, lean_object* v_givenNameView_2850_, lean_object* v_fullDeclName_2851_, lean_object* v_ns_2852_){
_start:
{
lean_object* v_res_2853_; 
v_res_2853_ = l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_go(v_localDecl_2849_, v_givenNameView_2850_, v_fullDeclName_2851_, v_ns_2852_);
lean_dec(v_fullDeclName_2851_);
return v_res_2853_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__0(lean_object* v_localDecl_2854_, lean_object* v_givenName_2855_){
_start:
{
lean_object* v___x_2856_; uint8_t v___x_2857_; 
v___x_2856_ = l_Lean_LocalDecl_userName(v_localDecl_2854_);
v___x_2857_ = lean_name_eq(v___x_2856_, v_givenName_2855_);
lean_dec(v___x_2856_);
if (v___x_2857_ == 0)
{
lean_object* v___x_2858_; 
lean_dec_ref(v_localDecl_2854_);
v___x_2858_ = lean_box(0);
return v___x_2858_;
}
else
{
lean_object* v___x_2859_; 
v___x_2859_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2859_, 0, v_localDecl_2854_);
return v___x_2859_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__0___boxed(lean_object* v_localDecl_2860_, lean_object* v_givenName_2861_){
_start:
{
lean_object* v_res_2862_; 
v_res_2862_ = l_Lean_resolveLocalNameCore___redArg___lam__0(v_localDecl_2860_, v_givenName_2861_);
lean_dec(v_givenName_2861_);
return v_res_2862_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__1(lean_object* v_matchLocalDecl_x3f_2863_, lean_object* v_givenName_2864_, lean_object* v___f_2865_, lean_object* v_auxDeclToFullName_2866_, lean_object* v_currNamespace_2867_, lean_object* v_givenNameView_2868_, lean_object* v_x_2869_){
_start:
{
if (!lean_is_scalar(v_x_2869_))
{
lean_object* v_val_2870_; uint8_t v___x_2871_; 
v_val_2870_ = lean_ctor_get(v_x_2869_, 0);
v___x_2871_ = l_Lean_LocalDecl_isAuxDecl(v_val_2870_);
if (v___x_2871_ == 0)
{
lean_object* v___x_2872_; 
lean_inc(v_val_2870_);
lean_dec_ref_known(v_x_2869_, 1);
lean_dec_ref(v_givenNameView_2868_);
lean_dec(v_currNamespace_2867_);
lean_dec(v_auxDeclToFullName_2866_);
lean_dec_ref(v___f_2865_);
v___x_2872_ = lean_apply_2(v_matchLocalDecl_x3f_2863_, v_val_2870_, v_givenName_2864_);
return v___x_2872_;
}
else
{
lean_object* v___x_2873_; lean_object* v___x_2874_; 
v___x_2873_ = l_Lean_LocalDecl_fvarId(v_val_2870_);
v___x_2874_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___redArg(v___f_2865_, v_auxDeclToFullName_2866_, v___x_2873_);
if (lean_obj_tag(v___x_2874_) == 1)
{
lean_object* v_val_2875_; lean_object* v_fullDeclView_2876_; lean_object* v_name_2877_; lean_object* v_imported_2878_; lean_object* v_ctx_2879_; lean_object* v_scopes_2880_; lean_object* v___x_2882_; uint8_t v_isShared_2883_; uint8_t v_isSharedCheck_2900_; 
lean_dec(v_givenName_2864_);
lean_dec_ref(v_matchLocalDecl_x3f_2863_);
v_val_2875_ = lean_ctor_get(v___x_2874_, 0);
lean_inc(v_val_2875_);
lean_dec_ref_known(v___x_2874_, 1);
v_fullDeclView_2876_ = l_Lean_extractMacroScopes(v_val_2875_);
v_name_2877_ = lean_ctor_get(v_fullDeclView_2876_, 0);
v_imported_2878_ = lean_ctor_get(v_fullDeclView_2876_, 1);
v_ctx_2879_ = lean_ctor_get(v_fullDeclView_2876_, 2);
v_scopes_2880_ = lean_ctor_get(v_fullDeclView_2876_, 3);
v_isSharedCheck_2900_ = !lean_is_exclusive(v_fullDeclView_2876_);
if (v_isSharedCheck_2900_ == 0)
{
v___x_2882_ = v_fullDeclView_2876_;
v_isShared_2883_ = v_isSharedCheck_2900_;
goto v_resetjp_2881_;
}
else
{
lean_inc(v_scopes_2880_);
lean_inc(v_ctx_2879_);
lean_inc(v_imported_2878_);
lean_inc(v_name_2877_);
lean_dec(v_fullDeclView_2876_);
v___x_2882_ = lean_box(0);
v_isShared_2883_ = v_isSharedCheck_2900_;
goto v_resetjp_2881_;
}
v_resetjp_2881_:
{
lean_object* v___y_2885_; lean_object* v___x_2898_; 
lean_inc(v_name_2877_);
v___x_2898_ = l_Lean_privateToUserName_x3f(v_name_2877_);
if (!lean_is_scalar(v___x_2898_))
{
lean_object* v_val_2899_; 
lean_dec(v_name_2877_);
v_val_2899_ = lean_ctor_get(v___x_2898_, 0);
lean_inc(v_val_2899_);
lean_dec_ref_known(v___x_2898_, 1);
v___y_2885_ = v_val_2899_;
goto v___jp_2884_;
}
else
{
v___y_2885_ = v_name_2877_;
goto v___jp_2884_;
}
v___jp_2884_:
{
lean_object* v_fullDeclView_2887_; 
if (v_isShared_2883_ == 0)
{
lean_ctor_set(v___x_2882_, 0, v___y_2885_);
v_fullDeclView_2887_ = v___x_2882_;
goto v_reusejp_2886_;
}
else
{
lean_object* v_reuseFailAlloc_2897_; 
v_reuseFailAlloc_2897_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_2897_, 0, v___y_2885_);
lean_ctor_set(v_reuseFailAlloc_2897_, 1, v_imported_2878_);
lean_ctor_set(v_reuseFailAlloc_2897_, 2, v_ctx_2879_);
lean_ctor_set(v_reuseFailAlloc_2897_, 3, v_scopes_2880_);
v_fullDeclView_2887_ = v_reuseFailAlloc_2897_;
goto v_reusejp_2886_;
}
v_reusejp_2886_:
{
lean_object* v_fullDeclName_2888_; uint8_t v___x_2889_; 
lean_inc_ref(v_fullDeclView_2887_);
v_fullDeclName_2888_ = l_Lean_MacroScopesView_review(v_fullDeclView_2887_);
v___x_2889_ = l_Lean_Name_isPrefixOf(v_currNamespace_2867_, v_fullDeclName_2888_);
if (v___x_2889_ == 0)
{
lean_object* v___x_2890_; 
lean_inc(v_val_2870_);
lean_dec_ref(v_fullDeclView_2887_);
lean_dec_ref_known(v_x_2869_, 1);
v___x_2890_ = l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_go(v_val_2870_, v_givenNameView_2868_, v_fullDeclName_2888_, v_currNamespace_2867_);
lean_dec(v_fullDeclName_2888_);
return v___x_2890_;
}
else
{
lean_object* v___x_2891_; lean_object* v_localDeclNameView_2892_; uint8_t v___x_2893_; 
lean_dec(v_fullDeclName_2888_);
lean_dec(v_currNamespace_2867_);
v___x_2891_ = l_Lean_LocalDecl_userName(v_val_2870_);
v_localDeclNameView_2892_ = l_Lean_extractMacroScopes(v___x_2891_);
v___x_2893_ = l_Lean_MacroScopesView_isSuffixOf(v_localDeclNameView_2892_, v_givenNameView_2868_);
lean_dec_ref(v_localDeclNameView_2892_);
if (v___x_2893_ == 0)
{
lean_object* v___x_2894_; 
lean_dec_ref(v_fullDeclView_2887_);
lean_dec_ref_known(v_x_2869_, 1);
lean_dec_ref(v_givenNameView_2868_);
v___x_2894_ = lean_box(0);
return v___x_2894_;
}
else
{
uint8_t v___x_2895_; 
v___x_2895_ = l_Lean_MacroScopesView_isSuffixOf(v_givenNameView_2868_, v_fullDeclView_2887_);
lean_dec_ref(v_fullDeclView_2887_);
lean_dec_ref(v_givenNameView_2868_);
if (v___x_2895_ == 0)
{
lean_object* v___x_2896_; 
lean_dec_ref_known(v_x_2869_, 1);
v___x_2896_ = lean_box(0);
return v___x_2896_;
}
else
{
return v_x_2869_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_2901_; 
lean_inc(v_val_2870_);
lean_dec(v___x_2874_);
lean_dec_ref_known(v_x_2869_, 1);
lean_dec_ref(v_givenNameView_2868_);
lean_dec(v_currNamespace_2867_);
v___x_2901_ = lean_apply_2(v_matchLocalDecl_x3f_2863_, v_val_2870_, v_givenName_2864_);
return v___x_2901_;
}
}
}
else
{
lean_dec_ref(v_givenNameView_2868_);
lean_dec(v_currNamespace_2867_);
lean_dec(v_auxDeclToFullName_2866_);
lean_dec_ref(v___f_2865_);
lean_dec(v_givenName_2864_);
lean_dec_ref(v_matchLocalDecl_x3f_2863_);
return v_x_2869_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__2(lean_object* v_localDecl_x3f_2902_, lean_object* v_matchLocalDecl_x3f_2903_, lean_object* v_givenName_2904_, lean_object* v_x_2905_){
_start:
{
if (!lean_is_scalar(v_x_2905_))
{
lean_object* v_val_2906_; uint8_t v___x_2907_; 
v_val_2906_ = lean_ctor_get(v_x_2905_, 0);
lean_inc(v_val_2906_);
lean_dec_ref_known(v_x_2905_, 1);
v___x_2907_ = l_Lean_LocalDecl_isAuxDecl(v_val_2906_);
if (v___x_2907_ == 0)
{
lean_dec(v_val_2906_);
lean_dec(v_givenName_2904_);
lean_dec_ref(v_matchLocalDecl_x3f_2903_);
lean_inc(v_localDecl_x3f_2902_);
return v_localDecl_x3f_2902_;
}
else
{
lean_object* v___x_2908_; 
v___x_2908_ = lean_apply_2(v_matchLocalDecl_x3f_2903_, v_val_2906_, v_givenName_2904_);
return v___x_2908_;
}
}
else
{
lean_dec(v_givenName_2904_);
lean_dec_ref(v_matchLocalDecl_x3f_2903_);
return v_x_2905_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__2___boxed(lean_object* v_localDecl_x3f_2909_, lean_object* v_matchLocalDecl_x3f_2910_, lean_object* v_givenName_2911_, lean_object* v_x_2912_){
_start:
{
lean_object* v_res_2913_; 
v_res_2913_ = l_Lean_resolveLocalNameCore___redArg___lam__2(v_localDecl_x3f_2909_, v_matchLocalDecl_x3f_2910_, v_givenName_2911_, v_x_2912_);
lean_dec(v_localDecl_x3f_2909_);
return v_res_2913_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__3(lean_object* v_matchLocalDecl_x3f_2933_, lean_object* v___f_2934_, lean_object* v_auxDeclToFullName_2935_, lean_object* v_currNamespace_2936_, lean_object* v_decls_2937_, lean_object* v_givenNameView_2938_){
_start:
{
lean_object* v_givenName_2939_; lean_object* v___f_2940_; lean_object* v___x_2941_; lean_object* v_localDecl_x3f_2942_; 
lean_inc_ref(v_givenNameView_2938_);
v_givenName_2939_ = l_Lean_MacroScopesView_review(v_givenNameView_2938_);
lean_inc(v_givenName_2939_);
lean_inc_ref(v_matchLocalDecl_x3f_2933_);
v___f_2940_ = lean_alloc_closure((void*)(l_Lean_resolveLocalNameCore___redArg___lam__1), 7, 6);
lean_closure_set(v___f_2940_, 0, v_matchLocalDecl_x3f_2933_);
lean_closure_set(v___f_2940_, 1, v_givenName_2939_);
lean_closure_set(v___f_2940_, 2, v___f_2934_);
lean_closure_set(v___f_2940_, 3, v_auxDeclToFullName_2935_);
lean_closure_set(v___f_2940_, 4, v_currNamespace_2936_);
lean_closure_set(v___f_2940_, 5, v_givenNameView_2938_);
v___x_2941_ = ((lean_object*)(l_Lean_resolveLocalNameCore___redArg___lam__3___closed__9));
lean_inc_ref(v_decls_2937_);
v_localDecl_x3f_2942_ = l_Lean_PersistentArray_findSomeRevM_x3f___redArg(v___x_2941_, v_decls_2937_, v___f_2940_);
if (!lean_is_scalar(v_localDecl_x3f_2942_))
{
lean_dec(v_givenName_2939_);
lean_dec_ref(v_decls_2937_);
lean_dec_ref(v_matchLocalDecl_x3f_2933_);
return v_localDecl_x3f_2942_;
}
else
{
lean_object* v___f_2943_; lean_object* v___x_2944_; 
v___f_2943_ = lean_alloc_closure((void*)(l_Lean_resolveLocalNameCore___redArg___lam__2___boxed), 4, 3);
lean_closure_set(v___f_2943_, 0, v_localDecl_x3f_2942_);
lean_closure_set(v___f_2943_, 1, v_matchLocalDecl_x3f_2933_);
lean_closure_set(v___f_2943_, 2, v_givenName_2939_);
v___x_2944_ = l_Lean_PersistentArray_findSomeRevM_x3f___redArg(v___x_2941_, v_decls_2937_, v___f_2943_);
return v___x_2944_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg___lam__4(lean_object* v_view_2945_, lean_object* v_matchLocalDecl_x3f_2946_, lean_object* v___f_2947_, lean_object* v_auxDeclToFullName_2948_, lean_object* v_decls_2949_, lean_object* v_inst_2950_, lean_object* v_inst_2951_, lean_object* v_inst_2952_, lean_object* v_inst_2953_, lean_object* v_inst_2954_, lean_object* v_inst_2955_, lean_object* v_currNamespace_2956_){
_start:
{
lean_object* v_name_2957_; lean_object* v_findLocalDecl_x3f_2958_; lean_object* v___x_2959_; lean_object* v___x_2960_; lean_object* v___x_2961_; 
v_name_2957_ = lean_ctor_get(v_view_2945_, 0);
lean_inc(v_name_2957_);
v_findLocalDecl_x3f_2958_ = lean_alloc_closure((void*)(l_Lean_resolveLocalNameCore___redArg___lam__3), 6, 5);
lean_closure_set(v_findLocalDecl_x3f_2958_, 0, v_matchLocalDecl_x3f_2946_);
lean_closure_set(v_findLocalDecl_x3f_2958_, 1, v___f_2947_);
lean_closure_set(v_findLocalDecl_x3f_2958_, 2, v_auxDeclToFullName_2948_);
lean_closure_set(v_findLocalDecl_x3f_2958_, 3, v_currNamespace_2956_);
lean_closure_set(v_findLocalDecl_x3f_2958_, 4, v_decls_2949_);
v___x_2959_ = lean_box(0);
v___x_2960_ = lean_box(0);
v___x_2961_ = l___private_Lean_ResolveName_0__Lean_resolveLocalNameCore_loop___redArg(v_inst_2950_, v_inst_2951_, v_inst_2952_, v_inst_2953_, v_inst_2954_, v_inst_2955_, v_view_2945_, v_findLocalDecl_x3f_2958_, v_name_2957_, v___x_2959_, v___x_2960_);
return v___x_2961_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore___redArg(lean_object* v_inst_2964_, lean_object* v_inst_2965_, lean_object* v_inst_2966_, lean_object* v_inst_2967_, lean_object* v_inst_2968_, lean_object* v_inst_2969_, lean_object* v_view_2970_, lean_object* v_decls_2971_, lean_object* v_auxDeclToFullName_2972_){
_start:
{
lean_object* v_toBind_2973_; lean_object* v_getCurrNamespace_2974_; lean_object* v___f_2975_; lean_object* v_matchLocalDecl_x3f_2976_; lean_object* v___f_2977_; lean_object* v___x_2978_; 
v_toBind_2973_ = lean_ctor_get(v_inst_2964_, 1);
lean_inc(v_toBind_2973_);
v_getCurrNamespace_2974_ = lean_ctor_get(v_inst_2965_, 0);
lean_inc(v_getCurrNamespace_2974_);
v___f_2975_ = ((lean_object*)(l_Lean_resolveLocalNameCore___redArg___closed__0));
v_matchLocalDecl_x3f_2976_ = ((lean_object*)(l_Lean_resolveLocalNameCore___redArg___closed__1));
v___f_2977_ = lean_alloc_closure((void*)(l_Lean_resolveLocalNameCore___redArg___lam__4), 12, 11);
lean_closure_set(v___f_2977_, 0, v_view_2970_);
lean_closure_set(v___f_2977_, 1, v_matchLocalDecl_x3f_2976_);
lean_closure_set(v___f_2977_, 2, v___f_2975_);
lean_closure_set(v___f_2977_, 3, v_auxDeclToFullName_2972_);
lean_closure_set(v___f_2977_, 4, v_decls_2971_);
lean_closure_set(v___f_2977_, 5, v_inst_2964_);
lean_closure_set(v___f_2977_, 6, v_inst_2965_);
lean_closure_set(v___f_2977_, 7, v_inst_2966_);
lean_closure_set(v___f_2977_, 8, v_inst_2967_);
lean_closure_set(v___f_2977_, 9, v_inst_2968_);
lean_closure_set(v___f_2977_, 10, v_inst_2969_);
v___x_2978_ = lean_apply_4(v_toBind_2973_, lean_box(0), lean_box(0), v_getCurrNamespace_2974_, v___f_2977_);
return v___x_2978_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalNameCore(lean_object* v_m_2979_, lean_object* v_inst_2980_, lean_object* v_inst_2981_, lean_object* v_inst_2982_, lean_object* v_inst_2983_, lean_object* v_inst_2984_, lean_object* v_inst_2985_, lean_object* v_view_2986_, lean_object* v_decls_2987_, lean_object* v_auxDeclToFullName_2988_){
_start:
{
lean_object* v___x_2989_; 
v___x_2989_ = l_Lean_resolveLocalNameCore___redArg(v_inst_2980_, v_inst_2981_, v_inst_2982_, v_inst_2983_, v_inst_2984_, v_inst_2985_, v_view_2986_, v_decls_2987_, v_auxDeclToFullName_2988_);
return v___x_2989_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalName___redArg___lam__0(lean_object* v_n_2990_, lean_object* v_inst_2991_, lean_object* v_inst_2992_, lean_object* v_inst_2993_, lean_object* v_inst_2994_, lean_object* v_inst_2995_, lean_object* v_inst_2996_, lean_object* v_lctx_2997_){
_start:
{
lean_object* v_decls_2998_; lean_object* v_auxDeclToFullName_2999_; lean_object* v___x_3000_; lean_object* v___x_3001_; 
v_decls_2998_ = lean_ctor_get(v_lctx_2997_, 1);
lean_inc_ref(v_decls_2998_);
v_auxDeclToFullName_2999_ = lean_ctor_get(v_lctx_2997_, 2);
lean_inc(v_auxDeclToFullName_2999_);
lean_dec_ref(v_lctx_2997_);
v___x_3000_ = l_Lean_extractMacroScopes(v_n_2990_);
v___x_3001_ = l_Lean_resolveLocalNameCore___redArg(v_inst_2991_, v_inst_2992_, v_inst_2993_, v_inst_2994_, v_inst_2995_, v_inst_2996_, v___x_3000_, v_decls_2998_, v_auxDeclToFullName_2999_);
return v___x_3001_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalName___redArg(lean_object* v_inst_3002_, lean_object* v_inst_3003_, lean_object* v_inst_3004_, lean_object* v_inst_3005_, lean_object* v_inst_3006_, lean_object* v_inst_3007_, lean_object* v_inst_3008_, lean_object* v_n_3009_){
_start:
{
lean_object* v_toBind_3010_; lean_object* v___f_3011_; lean_object* v___x_3012_; 
v_toBind_3010_ = lean_ctor_get(v_inst_3002_, 1);
lean_inc(v_toBind_3010_);
v___f_3011_ = lean_alloc_closure((void*)(l_Lean_resolveLocalName___redArg___lam__0), 8, 7);
lean_closure_set(v___f_3011_, 0, v_n_3009_);
lean_closure_set(v___f_3011_, 1, v_inst_3002_);
lean_closure_set(v___f_3011_, 2, v_inst_3003_);
lean_closure_set(v___f_3011_, 3, v_inst_3004_);
lean_closure_set(v___f_3011_, 4, v_inst_3005_);
lean_closure_set(v___f_3011_, 5, v_inst_3006_);
lean_closure_set(v___f_3011_, 6, v_inst_3007_);
v___x_3012_ = lean_apply_4(v_toBind_3010_, lean_box(0), lean_box(0), v_inst_3008_, v___f_3011_);
return v___x_3012_;
}
}
LEAN_EXPORT lean_object* l_Lean_resolveLocalName(lean_object* v_m_3013_, lean_object* v_inst_3014_, lean_object* v_inst_3015_, lean_object* v_inst_3016_, lean_object* v_inst_3017_, lean_object* v_inst_3018_, lean_object* v_inst_3019_, lean_object* v_inst_3020_, lean_object* v_n_3021_){
_start:
{
lean_object* v___x_3022_; 
v___x_3022_ = l_Lean_resolveLocalName___redArg(v_inst_3014_, v_inst_3015_, v_inst_3016_, v_inst_3017_, v_inst_3018_, v_inst_3019_, v_inst_3020_, v_n_3021_);
return v___x_3022_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__0(lean_object* v_toPure_3023_, uint8_t v_____do__lift_3024_){
_start:
{
lean_object* v___x_3025_; lean_object* v___x_3026_; lean_object* v___x_3027_; 
v___x_3025_ = lean_box(v_____do__lift_3024_);
v___x_3026_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3026_, 0, v___x_3025_);
v___x_3027_ = lean_apply_2(v_toPure_3023_, lean_box(0), v___x_3026_);
return v___x_3027_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__0___boxed(lean_object* v_toPure_3028_, lean_object* v_____do__lift_3029_){
_start:
{
uint8_t v_____do__lift_604__boxed_3030_; lean_object* v_res_3031_; 
v_____do__lift_604__boxed_3030_ = lean_unbox(v_____do__lift_3029_);
v_res_3031_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__0(v_toPure_3028_, v_____do__lift_604__boxed_3030_);
return v_res_3031_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__1(lean_object* v_toPure_3032_, lean_object* v___y_3033_, lean_object* v_____do__lift_3034_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3034_))
{
lean_object* v___x_3038_; uint8_t v_isShared_3039_; uint8_t v_isSharedCheck_3044_; 
v_isSharedCheck_3044_ = !lean_is_exclusive(v_____do__lift_3034_);
if (v_isSharedCheck_3044_ == 0)
{
lean_object* v_unused_3045_; 
v_unused_3045_ = lean_ctor_get(v_____do__lift_3034_, 0);
lean_dec(v_unused_3045_);
v___x_3038_ = v_____do__lift_3034_;
v_isShared_3039_ = v_isSharedCheck_3044_;
goto v_resetjp_3037_;
}
else
{
lean_dec(v_____do__lift_3034_);
v___x_3038_ = lean_box(0);
v_isShared_3039_ = v_isSharedCheck_3044_;
goto v_resetjp_3037_;
}
v_resetjp_3037_:
{
lean_object* v___x_3041_; 
if (v_isShared_3039_ == 0)
{
lean_ctor_set(v___x_3038_, 0, v___y_3033_);
v___x_3041_ = v___x_3038_;
goto v_reusejp_3040_;
}
else
{
lean_object* v_reuseFailAlloc_3043_; 
v_reuseFailAlloc_3043_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3043_, 0, v___y_3033_);
v___x_3041_ = v_reuseFailAlloc_3043_;
goto v_reusejp_3040_;
}
v_reusejp_3040_:
{
lean_object* v___x_3042_; 
v___x_3042_ = lean_apply_2(v_toPure_3032_, lean_box(0), v___x_3041_);
return v___x_3042_;
}
}
}
else
{
lean_object* v___x_3035_; lean_object* v___x_3036_; 
lean_dec(v___y_3033_);
v___x_3035_ = lean_box(0);
v___x_3036_ = lean_apply_2(v_toPure_3032_, lean_box(0), v___x_3035_);
return v___x_3036_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2(lean_object* v_toPure_3048_, lean_object* v_toBind_3049_, lean_object* v___f_3050_, lean_object* v_____do__lift_3051_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3051_))
{
lean_object* v_val_3054_; uint8_t v___x_3055_; 
v_val_3054_ = lean_ctor_get(v_____do__lift_3051_, 0);
v___x_3055_ = lean_unbox(v_val_3054_);
if (v___x_3055_ == 0)
{
lean_object* v___x_3056_; lean_object* v___x_3057_; lean_object* v___x_3058_; 
v___x_3056_ = lean_box(0);
v___x_3057_ = lean_apply_2(v_toPure_3048_, lean_box(0), v___x_3056_);
v___x_3058_ = lean_apply_4(v_toBind_3049_, lean_box(0), lean_box(0), v___x_3057_, v___f_3050_);
return v___x_3058_;
}
else
{
lean_object* v___x_3059_; lean_object* v___x_3060_; lean_object* v___x_3061_; 
v___x_3059_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2___closed__0));
v___x_3060_ = lean_apply_2(v_toPure_3048_, lean_box(0), v___x_3059_);
v___x_3061_ = lean_apply_4(v_toBind_3049_, lean_box(0), lean_box(0), v___x_3060_, v___f_3050_);
return v___x_3061_;
}
}
else
{
lean_object* v___x_3052_; lean_object* v___x_3053_; 
lean_dec(v___f_3050_);
lean_dec(v_toBind_3049_);
v___x_3052_ = lean_box(0);
v___x_3053_ = lean_apply_2(v_toPure_3048_, lean_box(0), v___x_3052_);
return v___x_3053_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2___boxed(lean_object* v_toPure_3062_, lean_object* v_toBind_3063_, lean_object* v___f_3064_, lean_object* v_____do__lift_3065_){
_start:
{
lean_object* v_res_3066_; 
v_res_3066_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2(v_toPure_3062_, v_toBind_3063_, v___f_3064_, v_____do__lift_3065_);
lean_dec(v_____do__lift_3065_);
return v_res_3066_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__3(lean_object* v_toPure_3067_, lean_object* v_filter_3068_, lean_object* v___y_3069_, lean_object* v_toBind_3070_, lean_object* v___f_3071_, lean_object* v___f_3072_, lean_object* v_____do__lift_3073_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3073_))
{
lean_object* v___x_3076_; lean_object* v___x_3077_; lean_object* v___x_3078_; 
lean_dec(v_toPure_3067_);
v___x_3076_ = lean_apply_1(v_filter_3068_, v___y_3069_);
lean_inc(v_toBind_3070_);
v___x_3077_ = lean_apply_4(v_toBind_3070_, lean_box(0), lean_box(0), v___x_3076_, v___f_3071_);
v___x_3078_ = lean_apply_4(v_toBind_3070_, lean_box(0), lean_box(0), v___x_3077_, v___f_3072_);
return v___x_3078_;
}
else
{
lean_object* v___x_3074_; lean_object* v___x_3075_; 
lean_dec(v___f_3072_);
lean_dec(v___f_3071_);
lean_dec(v_toBind_3070_);
lean_dec(v___y_3069_);
lean_dec(v_filter_3068_);
v___x_3074_ = lean_box(0);
v___x_3075_ = lean_apply_2(v_toPure_3067_, lean_box(0), v___x_3074_);
return v___x_3075_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__3___boxed(lean_object* v_toPure_3079_, lean_object* v_filter_3080_, lean_object* v___y_3081_, lean_object* v_toBind_3082_, lean_object* v___f_3083_, lean_object* v___f_3084_, lean_object* v_____do__lift_3085_){
_start:
{
lean_object* v_res_3086_; 
v_res_3086_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__3(v_toPure_3079_, v_filter_3080_, v___y_3081_, v_toBind_3082_, v___f_3083_, v___f_3084_, v_____do__lift_3085_);
lean_dec(v_____do__lift_3085_);
return v_res_3086_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__4(lean_object* v_toPure_3087_, lean_object* v_n_u2080_3088_, lean_object* v_toBind_3089_, lean_object* v___f_3090_, lean_object* v_____do__lift_3091_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3091_))
{
lean_object* v_val_3097_; 
v_val_3097_ = lean_ctor_get(v_____do__lift_3091_, 0);
if (lean_obj_tag(v_val_3097_) == 1)
{
lean_object* v_tail_3098_; 
v_tail_3098_ = lean_ctor_get(v_val_3097_, 1);
if (lean_obj_tag(v_tail_3098_) == 0)
{
lean_object* v_head_3099_; lean_object* v_fst_3100_; uint8_t v___x_3101_; 
v_head_3099_ = lean_ctor_get(v_val_3097_, 0);
v_fst_3100_ = lean_ctor_get(v_head_3099_, 0);
v___x_3101_ = lean_name_eq(v_fst_3100_, v_n_u2080_3088_);
if (v___x_3101_ == 0)
{
lean_object* v___x_3102_; lean_object* v___x_3103_; lean_object* v___x_3104_; 
v___x_3102_ = lean_box(0);
v___x_3103_ = lean_apply_2(v_toPure_3087_, lean_box(0), v___x_3102_);
v___x_3104_ = lean_apply_4(v_toBind_3089_, lean_box(0), lean_box(0), v___x_3103_, v___f_3090_);
return v___x_3104_;
}
else
{
lean_object* v___x_3105_; lean_object* v___x_3106_; lean_object* v___x_3107_; 
v___x_3105_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2___closed__0));
v___x_3106_ = lean_apply_2(v_toPure_3087_, lean_box(0), v___x_3105_);
v___x_3107_ = lean_apply_4(v_toBind_3089_, lean_box(0), lean_box(0), v___x_3106_, v___f_3090_);
return v___x_3107_;
}
}
else
{
lean_dec(v___f_3090_);
lean_dec(v_toBind_3089_);
goto v___jp_3092_;
}
}
else
{
lean_dec(v___f_3090_);
lean_dec(v_toBind_3089_);
goto v___jp_3092_;
}
}
else
{
lean_object* v___x_3095_; lean_object* v___x_3096_; 
lean_dec(v___f_3090_);
lean_dec(v_toBind_3089_);
v___x_3095_ = lean_box(0);
v___x_3096_ = lean_apply_2(v_toPure_3087_, lean_box(0), v___x_3095_);
return v___x_3096_;
}
v___jp_3092_:
{
lean_object* v___x_3093_; lean_object* v___x_3094_; 
v___x_3093_ = lean_box(0);
v___x_3094_ = lean_apply_2(v_toPure_3087_, lean_box(0), v___x_3093_);
return v___x_3094_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__4___boxed(lean_object* v_toPure_3108_, lean_object* v_n_u2080_3109_, lean_object* v_toBind_3110_, lean_object* v___f_3111_, lean_object* v_____do__lift_3112_){
_start:
{
lean_object* v_res_3113_; 
v_res_3113_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__4(v_toPure_3108_, v_n_u2080_3109_, v_toBind_3110_, v___f_3111_, v_____do__lift_3112_);
lean_dec(v_____do__lift_3112_);
lean_dec(v_n_u2080_3109_);
return v_res_3113_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg(lean_object* v_inst_3114_, lean_object* v_inst_3115_, lean_object* v_inst_3116_, lean_object* v_inst_3117_, lean_object* v_inst_3118_, lean_object* v_inst_3119_, lean_object* v_n_u2080_3120_, lean_object* v_filter_3121_, lean_object* v_view_x3f_3122_, lean_object* v_n_3123_){
_start:
{
lean_object* v___f_3124_; lean_object* v___f_3125_; lean_object* v___f_3126_; lean_object* v___f_3127_; lean_object* v___f_3128_; lean_object* v___x_3129_; lean_object* v___x_3130_; lean_object* v___x_3131_; lean_object* v___x_3132_; lean_object* v___x_3133_; lean_object* v___x_3134_; lean_object* v___x_3135_; lean_object* v_toApplicative_3136_; lean_object* v_getEnv_3137_; lean_object* v_modifyEnv_3138_; lean_object* v___x_3140_; uint8_t v_isShared_3141_; uint8_t v_isSharedCheck_3176_; 
lean_inc_ref_n(v_inst_3114_, 8);
v___f_3124_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__1), 5, 1);
lean_closure_set(v___f_3124_, 0, v_inst_3114_);
v___f_3125_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__3), 5, 1);
lean_closure_set(v___f_3125_, 0, v_inst_3114_);
v___f_3126_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__6), 5, 1);
lean_closure_set(v___f_3126_, 0, v_inst_3114_);
v___f_3127_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__9), 5, 1);
lean_closure_set(v___f_3127_, 0, v_inst_3114_);
v___f_3128_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__11), 5, 1);
lean_closure_set(v___f_3128_, 0, v_inst_3114_);
v___x_3129_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3129_, 0, v___f_3124_);
lean_ctor_set(v___x_3129_, 1, v___f_3125_);
v___x_3130_ = lean_alloc_closure((void*)(l_OptionT_pure), 4, 2);
lean_closure_set(v___x_3130_, 0, lean_box(0));
lean_closure_set(v___x_3130_, 1, v_inst_3114_);
v___x_3131_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3131_, 0, v___x_3129_);
lean_ctor_set(v___x_3131_, 1, v___x_3130_);
lean_ctor_set(v___x_3131_, 2, v___f_3126_);
lean_ctor_set(v___x_3131_, 3, v___f_3127_);
lean_ctor_set(v___x_3131_, 4, v___f_3128_);
v___x_3132_ = lean_alloc_closure((void*)(l_OptionT_bind), 6, 2);
lean_closure_set(v___x_3132_, 0, lean_box(0));
lean_closure_set(v___x_3132_, 1, v_inst_3114_);
v___x_3133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3133_, 0, v___x_3131_);
lean_ctor_set(v___x_3133_, 1, v___x_3132_);
v___x_3134_ = lean_alloc_closure((void*)(l_OptionT_lift), 4, 2);
lean_closure_set(v___x_3134_, 0, lean_box(0));
lean_closure_set(v___x_3134_, 1, v_inst_3114_);
lean_inc_ref(v___x_3134_);
v___x_3135_ = l_Lean_instMonadResolveNameOfMonadLift___redArg(v___x_3134_, v_inst_3115_);
v_toApplicative_3136_ = lean_ctor_get(v_inst_3114_, 0);
lean_inc_ref(v_toApplicative_3136_);
v_getEnv_3137_ = lean_ctor_get(v_inst_3116_, 0);
v_modifyEnv_3138_ = lean_ctor_get(v_inst_3116_, 1);
v_isSharedCheck_3176_ = !lean_is_exclusive(v_inst_3116_);
if (v_isSharedCheck_3176_ == 0)
{
v___x_3140_ = v_inst_3116_;
v_isShared_3141_ = v_isSharedCheck_3176_;
goto v_resetjp_3139_;
}
else
{
lean_inc(v_modifyEnv_3138_);
lean_inc(v_getEnv_3137_);
lean_dec(v_inst_3116_);
v___x_3140_ = lean_box(0);
v_isShared_3141_ = v_isSharedCheck_3176_;
goto v_resetjp_3139_;
}
v_resetjp_3139_:
{
lean_object* v_toBind_3142_; lean_object* v_toPure_3143_; lean_object* v___f_3144_; lean_object* v___f_3145_; lean_object* v___f_3146_; lean_object* v___x_3147_; lean_object* v___x_3149_; 
v_toBind_3142_ = lean_ctor_get(v_inst_3114_, 1);
lean_inc_n(v_toBind_3142_, 2);
lean_dec_ref(v_inst_3114_);
v_toPure_3143_ = lean_ctor_get(v_toApplicative_3136_, 1);
lean_inc_n(v_toPure_3143_, 3);
lean_dec_ref(v_toApplicative_3136_);
lean_inc_ref(v___x_3134_);
v___f_3144_ = lean_alloc_closure((void*)(l_Lean_instMonadEnvOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3144_, 0, v_modifyEnv_3138_);
lean_closure_set(v___f_3144_, 1, v___x_3134_);
v___f_3145_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_3145_, 0, v_toPure_3143_);
v___f_3146_ = lean_alloc_closure((void*)(l_OptionT_lift___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3146_, 0, v_toPure_3143_);
v___x_3147_ = lean_apply_4(v_toBind_3142_, lean_box(0), lean_box(0), v_getEnv_3137_, v___f_3146_);
if (v_isShared_3141_ == 0)
{
lean_ctor_set(v___x_3140_, 1, v___f_3144_);
lean_ctor_set(v___x_3140_, 0, v___x_3147_);
v___x_3149_ = v___x_3140_;
goto v_reusejp_3148_;
}
else
{
lean_object* v_reuseFailAlloc_3175_; 
v_reuseFailAlloc_3175_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3175_, 0, v___x_3147_);
lean_ctor_set(v_reuseFailAlloc_3175_, 1, v___f_3144_);
v___x_3149_ = v_reuseFailAlloc_3175_;
goto v_reusejp_3148_;
}
v_reusejp_3148_:
{
lean_object* v___x_3150_; lean_object* v___x_3151_; lean_object* v___f_3152_; lean_object* v___y_3154_; 
lean_inc_ref_n(v___x_3134_, 2);
v___x_3150_ = l_Lean_instMonadOptionsOfMonadLift___redArg(v___x_3134_, v_inst_3117_);
v___x_3151_ = l_Lean_instMonadLogOfMonadLift___redArg(v___x_3134_, v_inst_3118_);
v___f_3152_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3152_, 0, v_inst_3119_);
lean_closure_set(v___f_3152_, 1, v___x_3134_);
if (lean_obj_tag(v_view_x3f_3122_) == 1)
{
lean_object* v_val_3162_; lean_object* v_imported_3163_; lean_object* v_ctx_3164_; lean_object* v_scopes_3165_; lean_object* v___x_3167_; uint8_t v_isShared_3168_; uint8_t v_isSharedCheck_3173_; 
v_val_3162_ = lean_ctor_get(v_view_x3f_3122_, 0);
lean_inc(v_val_3162_);
lean_dec_ref_known(v_view_x3f_3122_, 1);
v_imported_3163_ = lean_ctor_get(v_val_3162_, 1);
v_ctx_3164_ = lean_ctor_get(v_val_3162_, 2);
v_scopes_3165_ = lean_ctor_get(v_val_3162_, 3);
v_isSharedCheck_3173_ = !lean_is_exclusive(v_val_3162_);
if (v_isSharedCheck_3173_ == 0)
{
lean_object* v_unused_3174_; 
v_unused_3174_ = lean_ctor_get(v_val_3162_, 0);
lean_dec(v_unused_3174_);
v___x_3167_ = v_val_3162_;
v_isShared_3168_ = v_isSharedCheck_3173_;
goto v_resetjp_3166_;
}
else
{
lean_inc(v_scopes_3165_);
lean_inc(v_ctx_3164_);
lean_inc(v_imported_3163_);
lean_dec(v_val_3162_);
v___x_3167_ = lean_box(0);
v_isShared_3168_ = v_isSharedCheck_3173_;
goto v_resetjp_3166_;
}
v_resetjp_3166_:
{
lean_object* v___x_3170_; 
if (v_isShared_3168_ == 0)
{
lean_ctor_set(v___x_3167_, 0, v_n_3123_);
v___x_3170_ = v___x_3167_;
goto v_reusejp_3169_;
}
else
{
lean_object* v_reuseFailAlloc_3172_; 
v_reuseFailAlloc_3172_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_3172_, 0, v_n_3123_);
lean_ctor_set(v_reuseFailAlloc_3172_, 1, v_imported_3163_);
lean_ctor_set(v_reuseFailAlloc_3172_, 2, v_ctx_3164_);
lean_ctor_set(v_reuseFailAlloc_3172_, 3, v_scopes_3165_);
v___x_3170_ = v_reuseFailAlloc_3172_;
goto v_reusejp_3169_;
}
v_reusejp_3169_:
{
lean_object* v___x_3171_; 
v___x_3171_ = l_Lean_MacroScopesView_review(v___x_3170_);
v___y_3154_ = v___x_3171_;
goto v___jp_3153_;
}
}
}
else
{
lean_dec(v_view_x3f_3122_);
v___y_3154_ = v_n_3123_;
goto v___jp_3153_;
}
v___jp_3153_:
{
lean_object* v___f_3155_; lean_object* v___f_3156_; lean_object* v___f_3157_; lean_object* v___f_3158_; uint8_t v___x_3159_; lean_object* v___x_3160_; lean_object* v___x_3161_; 
lean_inc_n(v___y_3154_, 2);
lean_inc_n(v_toPure_3143_, 3);
v___f_3155_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__1), 3, 2);
lean_closure_set(v___f_3155_, 0, v_toPure_3143_);
lean_closure_set(v___f_3155_, 1, v___y_3154_);
lean_inc_n(v_toBind_3142_, 3);
v___f_3156_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2___boxed), 4, 3);
lean_closure_set(v___f_3156_, 0, v_toPure_3143_);
lean_closure_set(v___f_3156_, 1, v_toBind_3142_);
lean_closure_set(v___f_3156_, 2, v___f_3155_);
v___f_3157_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__3___boxed), 7, 6);
lean_closure_set(v___f_3157_, 0, v_toPure_3143_);
lean_closure_set(v___f_3157_, 1, v_filter_3121_);
lean_closure_set(v___f_3157_, 2, v___y_3154_);
lean_closure_set(v___f_3157_, 3, v_toBind_3142_);
lean_closure_set(v___f_3157_, 4, v___f_3145_);
lean_closure_set(v___f_3157_, 5, v___f_3156_);
v___f_3158_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__4___boxed), 5, 4);
lean_closure_set(v___f_3158_, 0, v_toPure_3143_);
lean_closure_set(v___f_3158_, 1, v_n_u2080_3120_);
lean_closure_set(v___f_3158_, 2, v_toBind_3142_);
lean_closure_set(v___f_3158_, 3, v___f_3157_);
v___x_3159_ = 0;
v___x_3160_ = l_Lean_resolveGlobalName___redArg(v___x_3133_, v___x_3135_, v___x_3149_, v___x_3150_, v___x_3151_, v___f_3152_, v___y_3154_, v___x_3159_);
v___x_3161_ = lean_apply_4(v_toBind_3142_, lean_box(0), lean_box(0), v___x_3160_, v___f_3158_);
return v___x_3161_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve(lean_object* v_m_3177_, lean_object* v_inst_3178_, lean_object* v_inst_3179_, lean_object* v_inst_3180_, lean_object* v_inst_3181_, lean_object* v_inst_3182_, lean_object* v_inst_3183_, lean_object* v_n_u2080_3184_, lean_object* v_filter_3185_, lean_object* v_view_x3f_3186_, lean_object* v_n_3187_){
_start:
{
lean_object* v___x_3188_; 
v___x_3188_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg(v_inst_3178_, v_inst_3179_, v_inst_3180_, v_inst_3181_, v_inst_3182_, v_inst_3183_, v_n_u2080_3184_, v_filter_3185_, v_view_x3f_3186_, v_n_3187_);
return v___x_3188_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__0(lean_object* v_toPure_3189_, lean_object* v_____do__lift_3190_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3190_))
{
lean_object* v_val_3193_; lean_object* v___x_3195_; uint8_t v_isShared_3196_; uint8_t v_isSharedCheck_3201_; 
v_val_3193_ = lean_ctor_get(v_____do__lift_3190_, 0);
v_isSharedCheck_3201_ = !lean_is_exclusive(v_____do__lift_3190_);
if (v_isSharedCheck_3201_ == 0)
{
v___x_3195_ = v_____do__lift_3190_;
v_isShared_3196_ = v_isSharedCheck_3201_;
goto v_resetjp_3194_;
}
else
{
lean_inc(v_val_3193_);
lean_dec(v_____do__lift_3190_);
v___x_3195_ = lean_box(0);
v_isShared_3196_ = v_isSharedCheck_3201_;
goto v_resetjp_3194_;
}
v_resetjp_3194_:
{
lean_object* v___x_3198_; 
if (v_isShared_3196_ == 0)
{
v___x_3198_ = v___x_3195_;
goto v_reusejp_3197_;
}
else
{
lean_object* v_reuseFailAlloc_3200_; 
v_reuseFailAlloc_3200_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3200_, 0, v_val_3193_);
v___x_3198_ = v_reuseFailAlloc_3200_;
goto v_reusejp_3197_;
}
v_reusejp_3197_:
{
lean_object* v___x_3199_; 
v___x_3199_ = lean_apply_2(v_toPure_3189_, lean_box(0), v___x_3198_);
return v___x_3199_;
}
}
}
else
{
lean_object* v___x_3191_; lean_object* v___x_3192_; 
v___x_3191_ = lean_box(0);
v___x_3192_ = lean_apply_2(v_toPure_3189_, lean_box(0), v___x_3191_);
return v___x_3192_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__1(lean_object* v_toPure_3206_, lean_object* v_____x_3207_){
_start:
{
if (!lean_is_scalar(v_____x_3207_))
{
lean_object* v___x_3210_; 
v___x_3210_ = lean_apply_2(v_toPure_3206_, lean_box(0), v_____x_3207_);
return v___x_3210_;
}
else
{
lean_object* v___x_3208_; lean_object* v___x_3209_; 
v___x_3208_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__1___closed__1));
v___x_3209_ = lean_apply_2(v_toPure_3206_, lean_box(0), v___x_3208_);
return v___x_3209_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__2(lean_object* v_toPure_3211_, lean_object* v_____do__lift_3212_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3212_))
{
lean_object* v_val_3215_; lean_object* v___x_3217_; uint8_t v_isShared_3218_; uint8_t v_isSharedCheck_3224_; 
v_val_3215_ = lean_ctor_get(v_____do__lift_3212_, 0);
v_isSharedCheck_3224_ = !lean_is_exclusive(v_____do__lift_3212_);
if (v_isSharedCheck_3224_ == 0)
{
v___x_3217_ = v_____do__lift_3212_;
v_isShared_3218_ = v_isSharedCheck_3224_;
goto v_resetjp_3216_;
}
else
{
lean_inc(v_val_3215_);
lean_dec(v_____do__lift_3212_);
v___x_3217_ = lean_box(0);
v_isShared_3218_ = v_isSharedCheck_3224_;
goto v_resetjp_3216_;
}
v_resetjp_3216_:
{
lean_object* v___x_3219_; lean_object* v___x_3221_; 
v___x_3219_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3219_, 0, v_val_3215_);
if (v_isShared_3218_ == 0)
{
lean_ctor_set(v___x_3217_, 0, v___x_3219_);
v___x_3221_ = v___x_3217_;
goto v_reusejp_3220_;
}
else
{
lean_object* v_reuseFailAlloc_3223_; 
v_reuseFailAlloc_3223_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3223_, 0, v___x_3219_);
v___x_3221_ = v_reuseFailAlloc_3223_;
goto v_reusejp_3220_;
}
v_reusejp_3220_:
{
lean_object* v___x_3222_; 
v___x_3222_ = lean_apply_2(v_toPure_3211_, lean_box(0), v___x_3221_);
return v___x_3222_;
}
}
}
else
{
lean_object* v___x_3213_; lean_object* v___x_3214_; 
v___x_3213_ = lean_box(0);
v___x_3214_ = lean_apply_2(v_toPure_3211_, lean_box(0), v___x_3213_);
return v___x_3214_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__3(lean_object* v_toPure_3225_, lean_object* v___x_3226_, lean_object* v_____do__lift_3227_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3227_))
{
lean_object* v_val_3229_; lean_object* v_fst_3230_; lean_object* v___x_3231_; 
lean_dec(v___x_3226_);
v_val_3229_ = lean_ctor_get(v_____do__lift_3227_, 0);
lean_inc(v_val_3229_);
lean_dec_ref_known(v_____do__lift_3227_, 1);
v_fst_3230_ = lean_ctor_get(v_val_3229_, 0);
lean_inc(v_fst_3230_);
lean_dec(v_val_3229_);
v___x_3231_ = lean_apply_2(v_toPure_3225_, lean_box(0), v_fst_3230_);
return v___x_3231_;
}
else
{
lean_object* v___x_3228_; 
v___x_3228_ = lean_apply_2(v_toPure_3225_, lean_box(0), v___x_3226_);
return v___x_3228_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__4(lean_object* v_toPure_3232_, lean_object* v_recur_3233_, lean_object* v_it_3234_, lean_object* v_____do__lift_3235_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3235_))
{
lean_object* v_val_3238_; lean_object* v___x_3240_; uint8_t v_isShared_3241_; uint8_t v_isSharedCheck_3249_; 
v_val_3238_ = lean_ctor_get(v_____do__lift_3235_, 0);
v_isSharedCheck_3249_ = !lean_is_exclusive(v_____do__lift_3235_);
if (v_isSharedCheck_3249_ == 0)
{
v___x_3240_ = v_____do__lift_3235_;
v_isShared_3241_ = v_isSharedCheck_3249_;
goto v_resetjp_3239_;
}
else
{
lean_inc(v_val_3238_);
lean_dec(v_____do__lift_3235_);
v___x_3240_ = lean_box(0);
v_isShared_3241_ = v_isSharedCheck_3249_;
goto v_resetjp_3239_;
}
v_resetjp_3239_:
{
if (lean_obj_tag(v_val_3238_) == 0)
{
lean_object* v_a_3242_; lean_object* v___x_3244_; 
lean_dec(v_it_3234_);
lean_dec(v_recur_3233_);
v_a_3242_ = lean_ctor_get(v_val_3238_, 0);
lean_inc(v_a_3242_);
lean_dec_ref_known(v_val_3238_, 1);
if (v_isShared_3241_ == 0)
{
lean_ctor_set(v___x_3240_, 0, v_a_3242_);
v___x_3244_ = v___x_3240_;
goto v_reusejp_3243_;
}
else
{
lean_object* v_reuseFailAlloc_3246_; 
v_reuseFailAlloc_3246_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3246_, 0, v_a_3242_);
v___x_3244_ = v_reuseFailAlloc_3246_;
goto v_reusejp_3243_;
}
v_reusejp_3243_:
{
lean_object* v___x_3245_; 
v___x_3245_ = lean_apply_2(v_toPure_3232_, lean_box(0), v___x_3244_);
return v___x_3245_;
}
}
else
{
lean_object* v_a_3247_; lean_object* v___x_3248_; 
lean_del_object(v___x_3240_);
lean_dec(v_toPure_3232_);
v_a_3247_ = lean_ctor_get(v_val_3238_, 0);
lean_inc(v_a_3247_);
lean_dec_ref_known(v_val_3238_, 1);
v___x_3248_ = lean_apply_4(v_recur_3233_, v_it_3234_, v_a_3247_, lean_box(0), lean_box(0));
return v___x_3248_;
}
}
}
else
{
lean_object* v___x_3236_; lean_object* v___x_3237_; 
lean_dec(v_it_3234_);
lean_dec(v_recur_3233_);
v___x_3236_ = lean_box(0);
v___x_3237_ = lean_apply_2(v_toPure_3232_, lean_box(0), v___x_3236_);
return v___x_3237_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__5(lean_object* v_toPure_3250_, lean_object* v___x_3251_, lean_object* v___x_3252_, lean_object* v_____do__lift_3253_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3253_))
{
lean_object* v_val_3256_; lean_object* v___x_3258_; uint8_t v_isShared_3259_; uint8_t v_isSharedCheck_3287_; 
v_val_3256_ = lean_ctor_get(v_____do__lift_3253_, 0);
v_isSharedCheck_3287_ = !lean_is_exclusive(v_____do__lift_3253_);
if (v_isSharedCheck_3287_ == 0)
{
v___x_3258_ = v_____do__lift_3253_;
v_isShared_3259_ = v_isSharedCheck_3287_;
goto v_resetjp_3257_;
}
else
{
lean_inc(v_val_3256_);
lean_dec(v_____do__lift_3253_);
v___x_3258_ = lean_box(0);
v_isShared_3259_ = v_isSharedCheck_3287_;
goto v_resetjp_3257_;
}
v_resetjp_3257_:
{
if (lean_obj_tag(v_val_3256_) == 0)
{
lean_object* v_a_3260_; lean_object* v___x_3262_; uint8_t v_isShared_3263_; uint8_t v_isSharedCheck_3273_; 
lean_dec(v___x_3252_);
v_a_3260_ = lean_ctor_get(v_val_3256_, 0);
v_isSharedCheck_3273_ = !lean_is_exclusive(v_val_3256_);
if (v_isSharedCheck_3273_ == 0)
{
v___x_3262_ = v_val_3256_;
v_isShared_3263_ = v_isSharedCheck_3273_;
goto v_resetjp_3261_;
}
else
{
lean_inc(v_a_3260_);
lean_dec(v_val_3256_);
v___x_3262_ = lean_box(0);
v_isShared_3263_ = v_isSharedCheck_3273_;
goto v_resetjp_3261_;
}
v_resetjp_3261_:
{
lean_object* v___x_3265_; 
if (v_isShared_3259_ == 0)
{
lean_ctor_set(v___x_3258_, 0, v_a_3260_);
v___x_3265_ = v___x_3258_;
goto v_reusejp_3264_;
}
else
{
lean_object* v_reuseFailAlloc_3272_; 
v_reuseFailAlloc_3272_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3272_, 0, v_a_3260_);
v___x_3265_ = v_reuseFailAlloc_3272_;
goto v_reusejp_3264_;
}
v_reusejp_3264_:
{
lean_object* v___x_3266_; lean_object* v___x_3268_; 
v___x_3266_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3266_, 0, v___x_3265_);
lean_ctor_set(v___x_3266_, 1, v___x_3251_);
if (v_isShared_3263_ == 0)
{
lean_ctor_set(v___x_3262_, 0, v___x_3266_);
v___x_3268_ = v___x_3262_;
goto v_reusejp_3267_;
}
else
{
lean_object* v_reuseFailAlloc_3271_; 
v_reuseFailAlloc_3271_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3271_, 0, v___x_3266_);
v___x_3268_ = v_reuseFailAlloc_3271_;
goto v_reusejp_3267_;
}
v_reusejp_3267_:
{
lean_object* v___x_3269_; lean_object* v___x_3270_; 
v___x_3269_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3269_, 0, v___x_3268_);
v___x_3270_ = lean_apply_2(v_toPure_3250_, lean_box(0), v___x_3269_);
return v___x_3270_;
}
}
}
}
else
{
lean_object* v___x_3275_; uint8_t v_isShared_3276_; uint8_t v_isSharedCheck_3285_; 
v_isSharedCheck_3285_ = !lean_is_exclusive(v_val_3256_);
if (v_isSharedCheck_3285_ == 0)
{
lean_object* v_unused_3286_; 
v_unused_3286_ = lean_ctor_get(v_val_3256_, 0);
lean_dec(v_unused_3286_);
v___x_3275_ = v_val_3256_;
v_isShared_3276_ = v_isSharedCheck_3285_;
goto v_resetjp_3274_;
}
else
{
lean_dec(v_val_3256_);
v___x_3275_ = lean_box(0);
v_isShared_3276_ = v_isSharedCheck_3285_;
goto v_resetjp_3274_;
}
v_resetjp_3274_:
{
lean_object* v___x_3277_; lean_object* v___x_3279_; 
v___x_3277_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3277_, 0, v___x_3252_);
lean_ctor_set(v___x_3277_, 1, v___x_3251_);
if (v_isShared_3276_ == 0)
{
lean_ctor_set(v___x_3275_, 0, v___x_3277_);
v___x_3279_ = v___x_3275_;
goto v_reusejp_3278_;
}
else
{
lean_object* v_reuseFailAlloc_3284_; 
v_reuseFailAlloc_3284_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3284_, 0, v___x_3277_);
v___x_3279_ = v_reuseFailAlloc_3284_;
goto v_reusejp_3278_;
}
v_reusejp_3278_:
{
lean_object* v___x_3281_; 
if (v_isShared_3259_ == 0)
{
lean_ctor_set(v___x_3258_, 0, v___x_3279_);
v___x_3281_ = v___x_3258_;
goto v_reusejp_3280_;
}
else
{
lean_object* v_reuseFailAlloc_3283_; 
v_reuseFailAlloc_3283_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3283_, 0, v___x_3279_);
v___x_3281_ = v_reuseFailAlloc_3283_;
goto v_reusejp_3280_;
}
v_reusejp_3280_:
{
lean_object* v___x_3282_; 
v___x_3282_ = lean_apply_2(v_toPure_3250_, lean_box(0), v___x_3281_);
return v___x_3282_;
}
}
}
}
}
}
else
{
lean_object* v___x_3254_; lean_object* v___x_3255_; 
lean_dec(v___x_3252_);
lean_dec(v___x_3251_);
v___x_3254_ = lean_box(0);
v___x_3255_ = lean_apply_2(v_toPure_3250_, lean_box(0), v___x_3254_);
return v___x_3255_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__6(lean_object* v_toPure_3288_, lean_object* v___x_3289_, lean_object* v_inst_3290_, lean_object* v_inst_3291_, lean_object* v_inst_3292_, lean_object* v_inst_3293_, lean_object* v_inst_3294_, lean_object* v_inst_3295_, lean_object* v_n_u2080_3296_, lean_object* v_filter_3297_, lean_object* v_view_x3f_3298_, lean_object* v_toBind_3299_, lean_object* v___f_3300_, lean_object* v___f_3301_, lean_object* v___f_3302_, lean_object* v___x_3303_, lean_object* v_it_3304_, lean_object* v_acc_3305_, lean_object* v_hP_3306_, lean_object* v_recur_3307_){
_start:
{
lean_object* v_it_3309_; lean_object* v_out_3310_; 
switch(lean_obj_tag(v_it_3304_))
{
case 0:
{
lean_object* v___x_3321_; lean_object* v___x_3322_; 
lean_dec(v_recur_3307_);
lean_dec(v___x_3303_);
lean_dec(v___f_3302_);
lean_dec(v___f_3301_);
lean_dec(v___f_3300_);
lean_dec(v_toBind_3299_);
lean_dec(v_view_x3f_3298_);
lean_dec(v_filter_3297_);
lean_dec(v_n_u2080_3296_);
lean_dec(v_inst_3295_);
lean_dec_ref(v_inst_3294_);
lean_dec_ref(v_inst_3293_);
lean_dec_ref(v_inst_3292_);
lean_dec_ref(v_inst_3291_);
lean_dec_ref(v_inst_3290_);
lean_dec(v___x_3289_);
v___x_3321_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3321_, 0, v_acc_3305_);
v___x_3322_ = lean_apply_2(v_toPure_3288_, lean_box(0), v___x_3321_);
return v___x_3322_;
}
case 1:
{
lean_object* v_pre_3323_; lean_object* v_str_3324_; lean_object* v___x_3325_; 
v_pre_3323_ = lean_ctor_get(v_it_3304_, 0);
lean_inc(v_pre_3323_);
v_str_3324_ = lean_ctor_get(v_it_3304_, 1);
lean_inc_ref(v_str_3324_);
lean_dec_ref_known(v_it_3304_, 2);
v___x_3325_ = l_Lean_Name_str___override(v___x_3303_, v_str_3324_);
v_it_3309_ = v_pre_3323_;
v_out_3310_ = v___x_3325_;
goto v___jp_3308_;
}
default: 
{
lean_object* v_pre_3326_; lean_object* v_i_3327_; lean_object* v___x_3328_; 
v_pre_3326_ = lean_ctor_get(v_it_3304_, 0);
lean_inc(v_pre_3326_);
v_i_3327_ = lean_ctor_get(v_it_3304_, 1);
lean_inc(v_i_3327_);
lean_dec_ref_known(v_it_3304_, 2);
v___x_3328_ = l_Lean_Name_num___override(v___x_3303_, v_i_3327_);
v_it_3309_ = v_pre_3326_;
v_out_3310_ = v___x_3328_;
goto v___jp_3308_;
}
}
v___jp_3308_:
{
lean_object* v_snd_3311_; lean_object* v___f_3312_; lean_object* v___x_3313_; lean_object* v___f_3314_; lean_object* v___x_3315_; lean_object* v___x_3316_; lean_object* v___x_3317_; lean_object* v___x_3318_; lean_object* v___x_3319_; lean_object* v___x_3320_; 
v_snd_3311_ = lean_ctor_get(v_acc_3305_, 1);
lean_inc(v_snd_3311_);
lean_dec_ref(v_acc_3305_);
lean_inc(v_toPure_3288_);
v___f_3312_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__4), 4, 3);
lean_closure_set(v___f_3312_, 0, v_toPure_3288_);
lean_closure_set(v___f_3312_, 1, v_recur_3307_);
lean_closure_set(v___f_3312_, 2, v_it_3309_);
v___x_3313_ = l_Lean_Name_appendCore(v_out_3310_, v_snd_3311_);
lean_dec(v_out_3310_);
lean_inc(v___x_3313_);
v___f_3314_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__5), 4, 3);
lean_closure_set(v___f_3314_, 0, v_toPure_3288_);
lean_closure_set(v___f_3314_, 1, v___x_3313_);
lean_closure_set(v___f_3314_, 2, v___x_3289_);
v___x_3315_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg(v_inst_3290_, v_inst_3291_, v_inst_3292_, v_inst_3293_, v_inst_3294_, v_inst_3295_, v_n_u2080_3296_, v_filter_3297_, v_view_x3f_3298_, v___x_3313_);
lean_inc_n(v_toBind_3299_, 4);
v___x_3316_ = lean_apply_4(v_toBind_3299_, lean_box(0), lean_box(0), v___x_3315_, v___f_3300_);
v___x_3317_ = lean_apply_4(v_toBind_3299_, lean_box(0), lean_box(0), v___x_3316_, v___f_3301_);
v___x_3318_ = lean_apply_4(v_toBind_3299_, lean_box(0), lean_box(0), v___x_3317_, v___f_3314_);
v___x_3319_ = lean_apply_4(v_toBind_3299_, lean_box(0), lean_box(0), v___x_3318_, v___f_3302_);
v___x_3320_ = lean_apply_4(v_toBind_3299_, lean_box(0), lean_box(0), v___x_3319_, v___f_3312_);
return v___x_3320_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__6___boxed(lean_object** _args){
lean_object* v_toPure_3329_ = _args[0];
lean_object* v___x_3330_ = _args[1];
lean_object* v_inst_3331_ = _args[2];
lean_object* v_inst_3332_ = _args[3];
lean_object* v_inst_3333_ = _args[4];
lean_object* v_inst_3334_ = _args[5];
lean_object* v_inst_3335_ = _args[6];
lean_object* v_inst_3336_ = _args[7];
lean_object* v_n_u2080_3337_ = _args[8];
lean_object* v_filter_3338_ = _args[9];
lean_object* v_view_x3f_3339_ = _args[10];
lean_object* v_toBind_3340_ = _args[11];
lean_object* v___f_3341_ = _args[12];
lean_object* v___f_3342_ = _args[13];
lean_object* v___f_3343_ = _args[14];
lean_object* v___x_3344_ = _args[15];
lean_object* v_it_3345_ = _args[16];
lean_object* v_acc_3346_ = _args[17];
lean_object* v_hP_3347_ = _args[18];
lean_object* v_recur_3348_ = _args[19];
_start:
{
lean_object* v_res_3349_; 
v_res_3349_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__6(v_toPure_3329_, v___x_3330_, v_inst_3331_, v_inst_3332_, v_inst_3333_, v_inst_3334_, v_inst_3335_, v_inst_3336_, v_n_u2080_3337_, v_filter_3338_, v_view_x3f_3339_, v_toBind_3340_, v___f_3341_, v___f_3342_, v___f_3343_, v___x_3344_, v_it_3345_, v_acc_3346_, v_hP_3347_, v_recur_3348_);
return v_res_3349_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__7(lean_object* v_toPure_3353_, lean_object* v_n_3354_, lean_object* v_inst_3355_, lean_object* v_inst_3356_, lean_object* v_inst_3357_, lean_object* v_inst_3358_, lean_object* v_inst_3359_, lean_object* v_inst_3360_, lean_object* v_n_u2080_3361_, lean_object* v_filter_3362_, lean_object* v_view_x3f_3363_, lean_object* v_toBind_3364_, lean_object* v___f_3365_, lean_object* v___f_3366_, lean_object* v___f_3367_, lean_object* v_____do__lift_3368_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3368_))
{
lean_object* v___x_3371_; lean_object* v___x_3372_; lean_object* v___x_3373_; lean_object* v___x_3374_; lean_object* v___f_3375_; lean_object* v___f_3376_; lean_object* v___x_3377_; lean_object* v___x_3378_; lean_object* v___x_3379_; 
v___x_3371_ = l_Lean_privateToUserName(v_n_3354_);
v___x_3372_ = lean_box(0);
v___x_3373_ = l_Lean_Name_revIter(v___x_3371_);
lean_dec(v___x_3371_);
v___x_3374_ = lean_box(0);
lean_inc(v_toPure_3353_);
v___f_3375_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__3), 3, 2);
lean_closure_set(v___f_3375_, 0, v_toPure_3353_);
lean_closure_set(v___f_3375_, 1, v___x_3374_);
lean_inc(v_toBind_3364_);
v___f_3376_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__6___boxed), 20, 16);
lean_closure_set(v___f_3376_, 0, v_toPure_3353_);
lean_closure_set(v___f_3376_, 1, v___x_3374_);
lean_closure_set(v___f_3376_, 2, v_inst_3355_);
lean_closure_set(v___f_3376_, 3, v_inst_3356_);
lean_closure_set(v___f_3376_, 4, v_inst_3357_);
lean_closure_set(v___f_3376_, 5, v_inst_3358_);
lean_closure_set(v___f_3376_, 6, v_inst_3359_);
lean_closure_set(v___f_3376_, 7, v_inst_3360_);
lean_closure_set(v___f_3376_, 8, v_n_u2080_3361_);
lean_closure_set(v___f_3376_, 9, v_filter_3362_);
lean_closure_set(v___f_3376_, 10, v_view_x3f_3363_);
lean_closure_set(v___f_3376_, 11, v_toBind_3364_);
lean_closure_set(v___f_3376_, 12, v___f_3365_);
lean_closure_set(v___f_3376_, 13, v___f_3366_);
lean_closure_set(v___f_3376_, 14, v___f_3367_);
lean_closure_set(v___f_3376_, 15, v___x_3372_);
v___x_3377_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__7___closed__0));
v___x_3378_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_3376_, v___x_3373_, v___x_3377_, lean_box(0));
v___x_3379_ = lean_apply_4(v_toBind_3364_, lean_box(0), lean_box(0), v___x_3378_, v___f_3375_);
return v___x_3379_;
}
else
{
lean_object* v___x_3369_; lean_object* v___x_3370_; 
lean_dec(v___f_3367_);
lean_dec(v___f_3366_);
lean_dec(v___f_3365_);
lean_dec(v_toBind_3364_);
lean_dec(v_view_x3f_3363_);
lean_dec(v_filter_3362_);
lean_dec(v_n_u2080_3361_);
lean_dec(v_inst_3360_);
lean_dec_ref(v_inst_3359_);
lean_dec_ref(v_inst_3358_);
lean_dec_ref(v_inst_3357_);
lean_dec_ref(v_inst_3356_);
lean_dec_ref(v_inst_3355_);
lean_dec(v_n_3354_);
v___x_3369_ = lean_box(0);
v___x_3370_ = lean_apply_2(v_toPure_3353_, lean_box(0), v___x_3369_);
return v___x_3370_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__7___boxed(lean_object* v_toPure_3380_, lean_object* v_n_3381_, lean_object* v_inst_3382_, lean_object* v_inst_3383_, lean_object* v_inst_3384_, lean_object* v_inst_3385_, lean_object* v_inst_3386_, lean_object* v_inst_3387_, lean_object* v_n_u2080_3388_, lean_object* v_filter_3389_, lean_object* v_view_x3f_3390_, lean_object* v_toBind_3391_, lean_object* v___f_3392_, lean_object* v___f_3393_, lean_object* v___f_3394_, lean_object* v_____do__lift_3395_){
_start:
{
lean_object* v_res_3396_; 
v_res_3396_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__7(v_toPure_3380_, v_n_3381_, v_inst_3382_, v_inst_3383_, v_inst_3384_, v_inst_3385_, v_inst_3386_, v_inst_3387_, v_n_u2080_3388_, v_filter_3389_, v_view_x3f_3390_, v_toBind_3391_, v___f_3392_, v___f_3393_, v___f_3394_, v_____do__lift_3395_);
lean_dec(v_____do__lift_3395_);
return v_res_3396_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg(lean_object* v_inst_3397_, lean_object* v_inst_3398_, lean_object* v_inst_3399_, lean_object* v_inst_3400_, lean_object* v_inst_3401_, lean_object* v_inst_3402_, lean_object* v_n_u2080_3403_, lean_object* v_filter_3404_, lean_object* v_view_x3f_3405_, lean_object* v_n_3406_){
_start:
{
lean_object* v___y_3408_; uint8_t v___x_3417_; 
v___x_3417_ = l_Lean_Name_hasMacroScopes(v_n_3406_);
if (v___x_3417_ == 0)
{
lean_object* v_toApplicative_3418_; lean_object* v_toPure_3419_; lean_object* v___x_3420_; lean_object* v___x_3421_; 
v_toApplicative_3418_ = lean_ctor_get(v_inst_3397_, 0);
v_toPure_3419_ = lean_ctor_get(v_toApplicative_3418_, 1);
v___x_3420_ = ((lean_object*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg___lam__2___closed__0));
lean_inc(v_toPure_3419_);
v___x_3421_ = lean_apply_2(v_toPure_3419_, lean_box(0), v___x_3420_);
v___y_3408_ = v___x_3421_;
goto v___jp_3407_;
}
else
{
lean_object* v_toApplicative_3422_; lean_object* v_toPure_3423_; lean_object* v___x_3424_; lean_object* v___x_3425_; 
v_toApplicative_3422_ = lean_ctor_get(v_inst_3397_, 0);
v_toPure_3423_ = lean_ctor_get(v_toApplicative_3422_, 1);
v___x_3424_ = lean_box(0);
lean_inc(v_toPure_3423_);
v___x_3425_ = lean_apply_2(v_toPure_3423_, lean_box(0), v___x_3424_);
v___y_3408_ = v___x_3425_;
goto v___jp_3407_;
}
v___jp_3407_:
{
lean_object* v_toApplicative_3409_; lean_object* v_toBind_3410_; lean_object* v_toPure_3411_; lean_object* v___f_3412_; lean_object* v___f_3413_; lean_object* v___f_3414_; lean_object* v___f_3415_; lean_object* v___x_3416_; 
v_toApplicative_3409_ = lean_ctor_get(v_inst_3397_, 0);
v_toBind_3410_ = lean_ctor_get(v_inst_3397_, 1);
lean_inc_n(v_toBind_3410_, 2);
v_toPure_3411_ = lean_ctor_get(v_toApplicative_3409_, 1);
lean_inc_n(v_toPure_3411_, 4);
v___f_3412_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__0), 2, 1);
lean_closure_set(v___f_3412_, 0, v_toPure_3411_);
v___f_3413_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__1), 2, 1);
lean_closure_set(v___f_3413_, 0, v_toPure_3411_);
v___f_3414_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3414_, 0, v_toPure_3411_);
v___f_3415_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg___lam__7___boxed), 16, 15);
lean_closure_set(v___f_3415_, 0, v_toPure_3411_);
lean_closure_set(v___f_3415_, 1, v_n_3406_);
lean_closure_set(v___f_3415_, 2, v_inst_3397_);
lean_closure_set(v___f_3415_, 3, v_inst_3398_);
lean_closure_set(v___f_3415_, 4, v_inst_3399_);
lean_closure_set(v___f_3415_, 5, v_inst_3400_);
lean_closure_set(v___f_3415_, 6, v_inst_3401_);
lean_closure_set(v___f_3415_, 7, v_inst_3402_);
lean_closure_set(v___f_3415_, 8, v_n_u2080_3403_);
lean_closure_set(v___f_3415_, 9, v_filter_3404_);
lean_closure_set(v___f_3415_, 10, v_view_x3f_3405_);
lean_closure_set(v___f_3415_, 11, v_toBind_3410_);
lean_closure_set(v___f_3415_, 12, v___f_3414_);
lean_closure_set(v___f_3415_, 13, v___f_3413_);
lean_closure_set(v___f_3415_, 14, v___f_3412_);
v___x_3416_ = lean_apply_4(v_toBind_3410_, lean_box(0), lean_box(0), v___y_3408_, v___f_3415_);
return v___x_3416_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore(lean_object* v_m_3426_, lean_object* v_inst_3427_, lean_object* v_inst_3428_, lean_object* v_inst_3429_, lean_object* v_inst_3430_, lean_object* v_inst_3431_, lean_object* v_inst_3432_, lean_object* v_n_u2080_3433_, lean_object* v_filter_3434_, lean_object* v_view_x3f_3435_, lean_object* v_n_3436_){
_start:
{
lean_object* v___x_3437_; 
v___x_3437_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg(v_inst_3427_, v_inst_3428_, v_inst_3429_, v_inst_3430_, v_inst_3431_, v_inst_3432_, v_n_u2080_3433_, v_filter_3434_, v_view_x3f_3435_, v_n_3436_);
return v___x_3437_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__0(lean_object* v_n_u2081_3438_, lean_object* v_x1_3439_, lean_object* v_x2_3440_){
_start:
{
lean_object* v___x_3441_; lean_object* v___x_3442_; uint8_t v___x_3443_; 
v___x_3441_ = l_Lean_Name_getPrefix(v_x2_3440_);
v___x_3442_ = l_Lean_Name_getPrefix(v_n_u2081_3438_);
v___x_3443_ = l_Lean_Name_isPrefixOf(v___x_3441_, v___x_3442_);
lean_dec(v___x_3442_);
lean_dec(v___x_3441_);
if (v___x_3443_ == 0)
{
lean_dec(v_x2_3440_);
return v_x1_3439_;
}
else
{
lean_object* v___x_3444_; 
v___x_3444_ = lean_array_push(v_x1_3439_, v_x2_3440_);
return v___x_3444_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__0___boxed(lean_object* v_n_u2081_3445_, lean_object* v_x1_3446_, lean_object* v_x2_3447_){
_start:
{
lean_object* v_res_3448_; 
v_res_3448_ = l_Lean_unresolveNameGlobal_x3f___redArg___lam__0(v_n_u2081_3445_, v_x1_3446_, v_x2_3447_);
lean_dec(v_n_u2081_3445_);
return v_res_3448_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__1(lean_object* v_view_3449_, lean_object* v_n_u2081_3450_, lean_object* v_inst_3451_, lean_object* v_inst_3452_, lean_object* v_inst_3453_, lean_object* v_inst_3454_, lean_object* v_inst_3455_, lean_object* v_inst_3456_, lean_object* v_n_u2080_3457_, lean_object* v_filter_3458_, lean_object* v_toPure_3459_, lean_object* v_____do__lift_3460_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3460_))
{
lean_object* v___x_3465_; 
lean_dec(v_filter_3458_);
lean_dec(v_n_u2080_3457_);
lean_dec(v_inst_3456_);
lean_dec_ref(v_inst_3455_);
lean_dec_ref(v_inst_3454_);
lean_dec_ref(v_inst_3453_);
lean_dec_ref(v_inst_3452_);
lean_dec_ref(v_inst_3451_);
lean_dec(v_n_u2081_3450_);
lean_dec_ref(v_view_3449_);
v___x_3465_ = lean_apply_2(v_toPure_3459_, lean_box(0), v_____do__lift_3460_);
return v___x_3465_;
}
else
{
lean_object* v___x_3461_; lean_object* v___x_3462_; lean_object* v___x_3463_; lean_object* v___x_3464_; 
lean_dec(v_toPure_3459_);
v___x_3461_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3461_, 0, v_view_3449_);
v___x_3462_ = l_Lean_rootNamespace;
v___x_3463_ = l_Lean_Name_append(v___x_3462_, v_n_u2081_3450_);
v___x_3464_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore___redArg(v_inst_3451_, v_inst_3452_, v_inst_3453_, v_inst_3454_, v_inst_3455_, v_inst_3456_, v_n_u2080_3457_, v_filter_3458_, v___x_3461_, v___x_3463_);
return v___x_3464_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__2(lean_object* v_toPure_3466_, lean_object* v_inst_3467_, lean_object* v_inst_3468_, lean_object* v_inst_3469_, lean_object* v_inst_3470_, lean_object* v_inst_3471_, lean_object* v_inst_3472_, lean_object* v_n_u2080_3473_, lean_object* v_filter_3474_, lean_object* v___x_3475_, lean_object* v_toBind_3476_, lean_object* v___f_3477_, uint8_t v_allowHorizAliases_3478_, lean_object* v___f_3479_, lean_object* v_____do__lift_3480_){
_start:
{
lean_object* v_aliases_3482_; 
if (!lean_is_scalar(v_____do__lift_3480_))
{
lean_object* v_val_3490_; lean_object* v___x_3491_; lean_object* v___x_3492_; 
lean_dec(v_toPure_3466_);
v_val_3490_ = lean_ctor_get(v_____do__lift_3480_, 0);
lean_inc(v_n_u2080_3473_);
v___x_3491_ = l_Lean_getRevAliases(v_val_3490_, v_n_u2080_3473_);
v___x_3492_ = lean_array_mk(v___x_3491_);
if (v_allowHorizAliases_3478_ == 0)
{
lean_object* v___x_3493_; lean_object* v___x_3494_; lean_object* v___x_3495_; lean_object* v___x_3496_; uint8_t v___x_3497_; 
v___x_3493_ = lean_unsigned_to_nat(0u);
v___x_3494_ = lean_array_get_size(v___x_3492_);
v___x_3495_ = ((lean_object*)(l_Lean_resolveNamespace___redArg___closed__1));
v___x_3496_ = ((lean_object*)(l_Lean_resolveLocalNameCore___redArg___lam__3___closed__9));
v___x_3497_ = lean_nat_dec_lt(v___x_3493_, v___x_3494_);
if (v___x_3497_ == 0)
{
lean_dec_ref(v___x_3492_);
lean_dec_ref(v___f_3479_);
v_aliases_3482_ = v___x_3495_;
goto v___jp_3481_;
}
else
{
size_t v___x_3498_; size_t v___x_3499_; lean_object* v___x_3500_; 
v___x_3498_ = ((size_t)0ULL);
v___x_3499_ = lean_usize_of_nat(v___x_3494_);
v___x_3500_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_3496_, v___f_3479_, v___x_3492_, v___x_3498_, v___x_3499_, v___x_3495_);
v_aliases_3482_ = v___x_3500_;
goto v___jp_3481_;
}
}
else
{
lean_dec_ref(v___f_3479_);
v_aliases_3482_ = v___x_3492_;
goto v___jp_3481_;
}
}
else
{
lean_object* v___x_3488_; lean_object* v___x_3489_; 
lean_dec_ref(v___f_3479_);
lean_dec(v___f_3477_);
lean_dec(v_toBind_3476_);
lean_dec_ref(v___x_3475_);
lean_dec(v_filter_3474_);
lean_dec(v_n_u2080_3473_);
lean_dec(v_inst_3472_);
lean_dec_ref(v_inst_3471_);
lean_dec_ref(v_inst_3470_);
lean_dec_ref(v_inst_3469_);
lean_dec_ref(v_inst_3468_);
lean_dec_ref(v_inst_3467_);
v___x_3488_ = lean_box(0);
v___x_3489_ = lean_apply_2(v_toPure_3466_, lean_box(0), v___x_3488_);
return v___x_3489_;
}
v___jp_3481_:
{
lean_object* v___x_3483_; lean_object* v___x_3484_; lean_object* v___x_3485_; lean_object* v___x_3486_; lean_object* v___x_3487_; 
v___x_3483_ = lean_box(0);
v___x_3484_ = lean_alloc_closure((void*)(l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_unresolveNameCore), 11, 10);
lean_closure_set(v___x_3484_, 0, lean_box(0));
lean_closure_set(v___x_3484_, 1, v_inst_3467_);
lean_closure_set(v___x_3484_, 2, v_inst_3468_);
lean_closure_set(v___x_3484_, 3, v_inst_3469_);
lean_closure_set(v___x_3484_, 4, v_inst_3470_);
lean_closure_set(v___x_3484_, 5, v_inst_3471_);
lean_closure_set(v___x_3484_, 6, v_inst_3472_);
lean_closure_set(v___x_3484_, 7, v_n_u2080_3473_);
lean_closure_set(v___x_3484_, 8, v_filter_3474_);
lean_closure_set(v___x_3484_, 9, v___x_3483_);
v___x_3485_ = lean_unsigned_to_nat(0u);
v___x_3486_ = l___private_Init_Data_Array_Basic_0__Array_firstM_go(lean_box(0), lean_box(0), lean_box(0), v___x_3475_, v___x_3484_, v_aliases_3482_, v___x_3485_);
v___x_3487_ = lean_apply_4(v_toBind_3476_, lean_box(0), lean_box(0), v___x_3486_, v___f_3477_);
return v___x_3487_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__2___boxed(lean_object* v_toPure_3501_, lean_object* v_inst_3502_, lean_object* v_inst_3503_, lean_object* v_inst_3504_, lean_object* v_inst_3505_, lean_object* v_inst_3506_, lean_object* v_inst_3507_, lean_object* v_n_u2080_3508_, lean_object* v_filter_3509_, lean_object* v___x_3510_, lean_object* v_toBind_3511_, lean_object* v___f_3512_, lean_object* v_allowHorizAliases_3513_, lean_object* v___f_3514_, lean_object* v_____do__lift_3515_){
_start:
{
uint8_t v_allowHorizAliases_boxed_3516_; lean_object* v_res_3517_; 
v_allowHorizAliases_boxed_3516_ = lean_unbox(v_allowHorizAliases_3513_);
v_res_3517_ = l_Lean_unresolveNameGlobal_x3f___redArg___lam__2(v_toPure_3501_, v_inst_3502_, v_inst_3503_, v_inst_3504_, v_inst_3505_, v_inst_3506_, v_inst_3507_, v_n_u2080_3508_, v_filter_3509_, v___x_3510_, v_toBind_3511_, v___f_3512_, v_allowHorizAliases_boxed_3516_, v___f_3514_, v_____do__lift_3515_);
lean_dec(v_____do__lift_3515_);
return v_res_3517_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__3(lean_object* v_toPure_3518_, lean_object* v_____do__lift_3519_){
_start:
{
lean_object* v___x_3520_; lean_object* v___x_3521_; 
v___x_3520_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3520_, 0, v_____do__lift_3519_);
v___x_3521_ = lean_apply_2(v_toPure_3518_, lean_box(0), v___x_3520_);
return v___x_3521_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___lam__4(lean_object* v_n_u2081_3522_, lean_object* v_inst_3523_, lean_object* v_inst_3524_, lean_object* v_inst_3525_, lean_object* v_inst_3526_, lean_object* v_inst_3527_, lean_object* v_inst_3528_, lean_object* v_n_u2080_3529_, lean_object* v_filter_3530_, lean_object* v___x_3531_, lean_object* v_toPure_3532_, lean_object* v_____do__lift_3533_){
_start:
{
if (!lean_is_scalar(v_____do__lift_3533_))
{
lean_object* v___x_3537_; 
lean_dec(v___x_3531_);
lean_dec(v_filter_3530_);
lean_dec(v_n_u2080_3529_);
lean_dec(v_inst_3528_);
lean_dec_ref(v_inst_3527_);
lean_dec_ref(v_inst_3526_);
lean_dec_ref(v_inst_3525_);
lean_dec_ref(v_inst_3524_);
lean_dec_ref(v_inst_3523_);
lean_dec(v_n_u2081_3522_);
v___x_3537_ = lean_apply_2(v_toPure_3532_, lean_box(0), v_____do__lift_3533_);
return v___x_3537_;
}
else
{
lean_object* v___x_3534_; lean_object* v___x_3535_; lean_object* v___x_3536_; 
lean_dec(v_toPure_3532_);
v___x_3534_ = l_Lean_rootNamespace;
v___x_3535_ = l_Lean_Name_append(v___x_3534_, v_n_u2081_3522_);
v___x_3536_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg(v_inst_3523_, v_inst_3524_, v_inst_3525_, v_inst_3526_, v_inst_3527_, v_inst_3528_, v_n_u2080_3529_, v_filter_3530_, v___x_3531_, v___x_3535_);
return v___x_3536_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg(lean_object* v_inst_3538_, lean_object* v_inst_3539_, lean_object* v_inst_3540_, lean_object* v_inst_3541_, lean_object* v_inst_3542_, lean_object* v_inst_3543_, lean_object* v_n_u2080_3544_, uint8_t v_fullNames_3545_, uint8_t v_allowHorizAliases_3546_, lean_object* v_filter_3547_){
_start:
{
lean_object* v_view_3548_; lean_object* v_name_3549_; lean_object* v_n_u2081_3550_; lean_object* v___x_3551_; 
lean_inc(v_n_u2080_3544_);
v_view_3548_ = l_Lean_extractMacroScopes(v_n_u2080_3544_);
v_name_3549_ = lean_ctor_get(v_view_3548_, 0);
lean_inc(v_name_3549_);
v_n_u2081_3550_ = l_Lean_privateToUserName(v_name_3549_);
lean_inc_ref(v_inst_3538_);
v___x_3551_ = l_OptionT_instAlternative___redArg(v_inst_3538_);
if (v_fullNames_3545_ == 0)
{
lean_object* v_toApplicative_3552_; lean_object* v_getEnv_3553_; lean_object* v_toBind_3554_; lean_object* v_toPure_3555_; lean_object* v___f_3556_; lean_object* v___f_3557_; lean_object* v___x_3558_; lean_object* v___f_3559_; lean_object* v___f_3560_; lean_object* v___x_3561_; lean_object* v___x_3562_; 
v_toApplicative_3552_ = lean_ctor_get(v_inst_3538_, 0);
v_getEnv_3553_ = lean_ctor_get(v_inst_3540_, 0);
lean_inc(v_getEnv_3553_);
v_toBind_3554_ = lean_ctor_get(v_inst_3538_, 1);
lean_inc_n(v_toBind_3554_, 3);
v_toPure_3555_ = lean_ctor_get(v_toApplicative_3552_, 1);
lean_inc_n(v_toPure_3555_, 3);
lean_inc(v_n_u2081_3550_);
v___f_3556_ = lean_alloc_closure((void*)(l_Lean_unresolveNameGlobal_x3f___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_3556_, 0, v_n_u2081_3550_);
lean_inc(v_filter_3547_);
lean_inc(v_n_u2080_3544_);
lean_inc(v_inst_3543_);
lean_inc_ref(v_inst_3542_);
lean_inc_ref(v_inst_3541_);
lean_inc_ref(v_inst_3540_);
lean_inc_ref(v_inst_3539_);
lean_inc_ref(v_inst_3538_);
v___f_3557_ = lean_alloc_closure((void*)(l_Lean_unresolveNameGlobal_x3f___redArg___lam__1), 12, 11);
lean_closure_set(v___f_3557_, 0, v_view_3548_);
lean_closure_set(v___f_3557_, 1, v_n_u2081_3550_);
lean_closure_set(v___f_3557_, 2, v_inst_3538_);
lean_closure_set(v___f_3557_, 3, v_inst_3539_);
lean_closure_set(v___f_3557_, 4, v_inst_3540_);
lean_closure_set(v___f_3557_, 5, v_inst_3541_);
lean_closure_set(v___f_3557_, 6, v_inst_3542_);
lean_closure_set(v___f_3557_, 7, v_inst_3543_);
lean_closure_set(v___f_3557_, 8, v_n_u2080_3544_);
lean_closure_set(v___f_3557_, 9, v_filter_3547_);
lean_closure_set(v___f_3557_, 10, v_toPure_3555_);
v___x_3558_ = lean_box(v_allowHorizAliases_3546_);
v___f_3559_ = lean_alloc_closure((void*)(l_Lean_unresolveNameGlobal_x3f___redArg___lam__2___boxed), 15, 14);
lean_closure_set(v___f_3559_, 0, v_toPure_3555_);
lean_closure_set(v___f_3559_, 1, v_inst_3538_);
lean_closure_set(v___f_3559_, 2, v_inst_3539_);
lean_closure_set(v___f_3559_, 3, v_inst_3540_);
lean_closure_set(v___f_3559_, 4, v_inst_3541_);
lean_closure_set(v___f_3559_, 5, v_inst_3542_);
lean_closure_set(v___f_3559_, 6, v_inst_3543_);
lean_closure_set(v___f_3559_, 7, v_n_u2080_3544_);
lean_closure_set(v___f_3559_, 8, v_filter_3547_);
lean_closure_set(v___f_3559_, 9, v___x_3551_);
lean_closure_set(v___f_3559_, 10, v_toBind_3554_);
lean_closure_set(v___f_3559_, 11, v___f_3557_);
lean_closure_set(v___f_3559_, 12, v___x_3558_);
lean_closure_set(v___f_3559_, 13, v___f_3556_);
v___f_3560_ = lean_alloc_closure((void*)(l_Lean_unresolveNameGlobal_x3f___redArg___lam__3), 2, 1);
lean_closure_set(v___f_3560_, 0, v_toPure_3555_);
v___x_3561_ = lean_apply_4(v_toBind_3554_, lean_box(0), lean_box(0), v_getEnv_3553_, v___f_3560_);
v___x_3562_ = lean_apply_4(v_toBind_3554_, lean_box(0), lean_box(0), v___x_3561_, v___f_3559_);
return v___x_3562_;
}
else
{
lean_object* v_toApplicative_3563_; lean_object* v_toBind_3564_; lean_object* v_toPure_3565_; lean_object* v___x_3566_; lean_object* v___x_3567_; lean_object* v___f_3568_; lean_object* v___x_3569_; 
lean_dec_ref(v___x_3551_);
v_toApplicative_3563_ = lean_ctor_get(v_inst_3538_, 0);
v_toBind_3564_ = lean_ctor_get(v_inst_3538_, 1);
lean_inc(v_toBind_3564_);
v_toPure_3565_ = lean_ctor_get(v_toApplicative_3563_, 1);
lean_inc(v_toPure_3565_);
v___x_3566_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3566_, 0, v_view_3548_);
lean_inc(v_n_u2081_3550_);
lean_inc_ref(v___x_3566_);
lean_inc(v_filter_3547_);
lean_inc(v_n_u2080_3544_);
lean_inc(v_inst_3543_);
lean_inc_ref(v_inst_3542_);
lean_inc_ref(v_inst_3541_);
lean_inc_ref(v_inst_3540_);
lean_inc_ref(v_inst_3539_);
lean_inc_ref(v_inst_3538_);
v___x_3567_ = l___private_Lean_ResolveName_0__Lean_unresolveNameGlobal_x3f_tryResolve___redArg(v_inst_3538_, v_inst_3539_, v_inst_3540_, v_inst_3541_, v_inst_3542_, v_inst_3543_, v_n_u2080_3544_, v_filter_3547_, v___x_3566_, v_n_u2081_3550_);
v___f_3568_ = lean_alloc_closure((void*)(l_Lean_unresolveNameGlobal_x3f___redArg___lam__4), 12, 11);
lean_closure_set(v___f_3568_, 0, v_n_u2081_3550_);
lean_closure_set(v___f_3568_, 1, v_inst_3538_);
lean_closure_set(v___f_3568_, 2, v_inst_3539_);
lean_closure_set(v___f_3568_, 3, v_inst_3540_);
lean_closure_set(v___f_3568_, 4, v_inst_3541_);
lean_closure_set(v___f_3568_, 5, v_inst_3542_);
lean_closure_set(v___f_3568_, 6, v_inst_3543_);
lean_closure_set(v___f_3568_, 7, v_n_u2080_3544_);
lean_closure_set(v___f_3568_, 8, v_filter_3547_);
lean_closure_set(v___f_3568_, 9, v___x_3566_);
lean_closure_set(v___f_3568_, 10, v_toPure_3565_);
v___x_3569_ = lean_apply_4(v_toBind_3564_, lean_box(0), lean_box(0), v___x_3567_, v___f_3568_);
return v___x_3569_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___redArg___boxed(lean_object* v_inst_3570_, lean_object* v_inst_3571_, lean_object* v_inst_3572_, lean_object* v_inst_3573_, lean_object* v_inst_3574_, lean_object* v_inst_3575_, lean_object* v_n_u2080_3576_, lean_object* v_fullNames_3577_, lean_object* v_allowHorizAliases_3578_, lean_object* v_filter_3579_){
_start:
{
uint8_t v_fullNames_boxed_3580_; uint8_t v_allowHorizAliases_boxed_3581_; lean_object* v_res_3582_; 
v_fullNames_boxed_3580_ = lean_unbox(v_fullNames_3577_);
v_allowHorizAliases_boxed_3581_ = lean_unbox(v_allowHorizAliases_3578_);
v_res_3582_ = l_Lean_unresolveNameGlobal_x3f___redArg(v_inst_3570_, v_inst_3571_, v_inst_3572_, v_inst_3573_, v_inst_3574_, v_inst_3575_, v_n_u2080_3576_, v_fullNames_boxed_3580_, v_allowHorizAliases_boxed_3581_, v_filter_3579_);
return v_res_3582_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f(lean_object* v_m_3583_, lean_object* v_inst_3584_, lean_object* v_inst_3585_, lean_object* v_inst_3586_, lean_object* v_inst_3587_, lean_object* v_inst_3588_, lean_object* v_inst_3589_, lean_object* v_n_u2080_3590_, uint8_t v_fullNames_3591_, uint8_t v_allowHorizAliases_3592_, lean_object* v_filter_3593_){
_start:
{
lean_object* v___x_3594_; 
v___x_3594_ = l_Lean_unresolveNameGlobal_x3f___redArg(v_inst_3584_, v_inst_3585_, v_inst_3586_, v_inst_3587_, v_inst_3588_, v_inst_3589_, v_n_u2080_3590_, v_fullNames_3591_, v_allowHorizAliases_3592_, v_filter_3593_);
return v___x_3594_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal_x3f___boxed(lean_object* v_m_3595_, lean_object* v_inst_3596_, lean_object* v_inst_3597_, lean_object* v_inst_3598_, lean_object* v_inst_3599_, lean_object* v_inst_3600_, lean_object* v_inst_3601_, lean_object* v_n_u2080_3602_, lean_object* v_fullNames_3603_, lean_object* v_allowHorizAliases_3604_, lean_object* v_filter_3605_){
_start:
{
uint8_t v_fullNames_boxed_3606_; uint8_t v_allowHorizAliases_boxed_3607_; lean_object* v_res_3608_; 
v_fullNames_boxed_3606_ = lean_unbox(v_fullNames_3603_);
v_allowHorizAliases_boxed_3607_ = lean_unbox(v_allowHorizAliases_3604_);
v_res_3608_ = l_Lean_unresolveNameGlobal_x3f(v_m_3595_, v_inst_3596_, v_inst_3597_, v_inst_3598_, v_inst_3599_, v_inst_3600_, v_inst_3601_, v_n_u2080_3602_, v_fullNames_boxed_3606_, v_allowHorizAliases_boxed_3607_, v_filter_3605_);
return v_res_3608_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal___redArg___lam__0(lean_object* v_toPure_3609_, lean_object* v_n_u2080_3610_, lean_object* v_n_x3f_3611_){
_start:
{
if (!lean_is_scalar(v_n_x3f_3611_))
{
lean_object* v_val_3613_; lean_object* v___x_3614_; 
lean_dec(v_n_u2080_3610_);
v_val_3613_ = lean_ctor_get(v_n_x3f_3611_, 0);
lean_inc(v_val_3613_);
lean_dec_ref_known(v_n_x3f_3611_, 1);
v___x_3614_ = lean_apply_2(v_toPure_3609_, lean_box(0), v_val_3613_);
return v___x_3614_;
}
else
{
lean_object* v___x_3612_; 
v___x_3612_ = lean_apply_2(v_toPure_3609_, lean_box(0), v_n_u2080_3610_);
return v___x_3612_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal___redArg(lean_object* v_inst_3615_, lean_object* v_inst_3616_, lean_object* v_inst_3617_, lean_object* v_inst_3618_, lean_object* v_inst_3619_, lean_object* v_inst_3620_, lean_object* v_n_u2080_3621_, uint8_t v_fullNames_3622_, uint8_t v_allowHorizAliases_3623_, lean_object* v_filter_3624_){
_start:
{
lean_object* v_toApplicative_3625_; lean_object* v_toBind_3626_; lean_object* v_toPure_3627_; lean_object* v___x_3628_; lean_object* v___f_3629_; lean_object* v___x_3630_; 
v_toApplicative_3625_ = lean_ctor_get(v_inst_3615_, 0);
v_toBind_3626_ = lean_ctor_get(v_inst_3615_, 1);
lean_inc(v_toBind_3626_);
v_toPure_3627_ = lean_ctor_get(v_toApplicative_3625_, 1);
lean_inc(v_toPure_3627_);
lean_inc(v_n_u2080_3621_);
v___x_3628_ = l_Lean_unresolveNameGlobal_x3f___redArg(v_inst_3615_, v_inst_3616_, v_inst_3617_, v_inst_3618_, v_inst_3619_, v_inst_3620_, v_n_u2080_3621_, v_fullNames_3622_, v_allowHorizAliases_3623_, v_filter_3624_);
v___f_3629_ = lean_alloc_closure((void*)(l_Lean_unresolveNameGlobal___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3629_, 0, v_toPure_3627_);
lean_closure_set(v___f_3629_, 1, v_n_u2080_3621_);
v___x_3630_ = lean_apply_4(v_toBind_3626_, lean_box(0), lean_box(0), v___x_3628_, v___f_3629_);
return v___x_3630_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal___redArg___boxed(lean_object* v_inst_3631_, lean_object* v_inst_3632_, lean_object* v_inst_3633_, lean_object* v_inst_3634_, lean_object* v_inst_3635_, lean_object* v_inst_3636_, lean_object* v_n_u2080_3637_, lean_object* v_fullNames_3638_, lean_object* v_allowHorizAliases_3639_, lean_object* v_filter_3640_){
_start:
{
uint8_t v_fullNames_boxed_3641_; uint8_t v_allowHorizAliases_boxed_3642_; lean_object* v_res_3643_; 
v_fullNames_boxed_3641_ = lean_unbox(v_fullNames_3638_);
v_allowHorizAliases_boxed_3642_ = lean_unbox(v_allowHorizAliases_3639_);
v_res_3643_ = l_Lean_unresolveNameGlobal___redArg(v_inst_3631_, v_inst_3632_, v_inst_3633_, v_inst_3634_, v_inst_3635_, v_inst_3636_, v_n_u2080_3637_, v_fullNames_boxed_3641_, v_allowHorizAliases_boxed_3642_, v_filter_3640_);
return v_res_3643_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal(lean_object* v_m_3644_, lean_object* v_inst_3645_, lean_object* v_inst_3646_, lean_object* v_inst_3647_, lean_object* v_inst_3648_, lean_object* v_inst_3649_, lean_object* v_inst_3650_, lean_object* v_n_u2080_3651_, uint8_t v_fullNames_3652_, uint8_t v_allowHorizAliases_3653_, lean_object* v_filter_3654_){
_start:
{
lean_object* v___x_3655_; 
v___x_3655_ = l_Lean_unresolveNameGlobal___redArg(v_inst_3645_, v_inst_3646_, v_inst_3647_, v_inst_3648_, v_inst_3649_, v_inst_3650_, v_n_u2080_3651_, v_fullNames_3652_, v_allowHorizAliases_3653_, v_filter_3654_);
return v___x_3655_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobal___boxed(lean_object* v_m_3656_, lean_object* v_inst_3657_, lean_object* v_inst_3658_, lean_object* v_inst_3659_, lean_object* v_inst_3660_, lean_object* v_inst_3661_, lean_object* v_inst_3662_, lean_object* v_n_u2080_3663_, lean_object* v_fullNames_3664_, lean_object* v_allowHorizAliases_3665_, lean_object* v_filter_3666_){
_start:
{
uint8_t v_fullNames_boxed_3667_; uint8_t v_allowHorizAliases_boxed_3668_; lean_object* v_res_3669_; 
v_fullNames_boxed_3667_ = lean_unbox(v_fullNames_3664_);
v_allowHorizAliases_boxed_3668_ = lean_unbox(v_allowHorizAliases_3665_);
v_res_3669_ = l_Lean_unresolveNameGlobal(v_m_3656_, v_inst_3657_, v_inst_3658_, v_inst_3659_, v_inst_3660_, v_inst_3661_, v_inst_3662_, v_n_u2080_3663_, v_fullNames_boxed_3667_, v_allowHorizAliases_boxed_3668_, v_filter_3666_);
return v_res_3669_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg___lam__0(lean_object* v_toFunctor_3671_, lean_object* v_inst_3672_, lean_object* v_inst_3673_, lean_object* v_inst_3674_, lean_object* v_inst_3675_, lean_object* v_inst_3676_, lean_object* v_inst_3677_, lean_object* v_inst_3678_, lean_object* v_n_3679_){
_start:
{
lean_object* v_map_3680_; lean_object* v___x_3681_; lean_object* v___x_3682_; lean_object* v___x_3683_; 
v_map_3680_ = lean_ctor_get(v_toFunctor_3671_, 0);
lean_inc(v_map_3680_);
lean_dec_ref(v_toFunctor_3671_);
v___x_3681_ = ((lean_object*)(l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg___lam__0___closed__0));
v___x_3682_ = l_Lean_resolveLocalName___redArg(v_inst_3672_, v_inst_3673_, v_inst_3674_, v_inst_3675_, v_inst_3676_, v_inst_3677_, v_inst_3678_, v_n_3679_);
v___x_3683_ = lean_apply_4(v_map_3680_, lean_box(0), lean_box(0), v___x_3681_, v___x_3682_);
return v___x_3683_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg(lean_object* v_inst_3684_, lean_object* v_inst_3685_, lean_object* v_inst_3686_, lean_object* v_inst_3687_, lean_object* v_inst_3688_, lean_object* v_inst_3689_, lean_object* v_inst_3690_, lean_object* v_n_u2080_3691_, uint8_t v_fullNames_3692_){
_start:
{
lean_object* v_toApplicative_3693_; lean_object* v_toFunctor_3694_; uint8_t v___x_3695_; lean_object* v___f_3696_; lean_object* v___x_3697_; 
v_toApplicative_3693_ = lean_ctor_get(v_inst_3684_, 0);
v_toFunctor_3694_ = lean_ctor_get(v_toApplicative_3693_, 0);
v___x_3695_ = 0;
lean_inc(v_inst_3689_);
lean_inc_ref(v_inst_3688_);
lean_inc_ref(v_inst_3687_);
lean_inc_ref(v_inst_3686_);
lean_inc_ref(v_inst_3685_);
lean_inc_ref(v_inst_3684_);
lean_inc_ref(v_toFunctor_3694_);
v___f_3696_ = lean_alloc_closure((void*)(l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg___lam__0), 9, 8);
lean_closure_set(v___f_3696_, 0, v_toFunctor_3694_);
lean_closure_set(v___f_3696_, 1, v_inst_3684_);
lean_closure_set(v___f_3696_, 2, v_inst_3685_);
lean_closure_set(v___f_3696_, 3, v_inst_3686_);
lean_closure_set(v___f_3696_, 4, v_inst_3687_);
lean_closure_set(v___f_3696_, 5, v_inst_3688_);
lean_closure_set(v___f_3696_, 6, v_inst_3689_);
lean_closure_set(v___f_3696_, 7, v_inst_3690_);
v___x_3697_ = l_Lean_unresolveNameGlobal_x3f___redArg(v_inst_3684_, v_inst_3685_, v_inst_3686_, v_inst_3687_, v_inst_3688_, v_inst_3689_, v_n_u2080_3691_, v_fullNames_3692_, v___x_3695_, v___f_3696_);
return v___x_3697_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg___boxed(lean_object* v_inst_3698_, lean_object* v_inst_3699_, lean_object* v_inst_3700_, lean_object* v_inst_3701_, lean_object* v_inst_3702_, lean_object* v_inst_3703_, lean_object* v_inst_3704_, lean_object* v_n_u2080_3705_, lean_object* v_fullNames_3706_){
_start:
{
uint8_t v_fullNames_boxed_3707_; lean_object* v_res_3708_; 
v_fullNames_boxed_3707_ = lean_unbox(v_fullNames_3706_);
v_res_3708_ = l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg(v_inst_3698_, v_inst_3699_, v_inst_3700_, v_inst_3701_, v_inst_3702_, v_inst_3703_, v_inst_3704_, v_n_u2080_3705_, v_fullNames_boxed_3707_);
return v_res_3708_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f(lean_object* v_m_3709_, lean_object* v_inst_3710_, lean_object* v_inst_3711_, lean_object* v_inst_3712_, lean_object* v_inst_3713_, lean_object* v_inst_3714_, lean_object* v_inst_3715_, lean_object* v_inst_3716_, lean_object* v_n_u2080_3717_, uint8_t v_fullNames_3718_){
_start:
{
lean_object* v___x_3719_; 
v___x_3719_ = l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg(v_inst_3710_, v_inst_3711_, v_inst_3712_, v_inst_3713_, v_inst_3714_, v_inst_3715_, v_inst_3716_, v_n_u2080_3717_, v_fullNames_3718_);
return v___x_3719_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals_x3f___boxed(lean_object* v_m_3720_, lean_object* v_inst_3721_, lean_object* v_inst_3722_, lean_object* v_inst_3723_, lean_object* v_inst_3724_, lean_object* v_inst_3725_, lean_object* v_inst_3726_, lean_object* v_inst_3727_, lean_object* v_n_u2080_3728_, lean_object* v_fullNames_3729_){
_start:
{
uint8_t v_fullNames_boxed_3730_; lean_object* v_res_3731_; 
v_fullNames_boxed_3730_ = lean_unbox(v_fullNames_3729_);
v_res_3731_ = l_Lean_unresolveNameGlobalAvoidingLocals_x3f(v_m_3720_, v_inst_3721_, v_inst_3722_, v_inst_3723_, v_inst_3724_, v_inst_3725_, v_inst_3726_, v_inst_3727_, v_n_u2080_3728_, v_fullNames_boxed_3730_);
return v_res_3731_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals___redArg(lean_object* v_inst_3732_, lean_object* v_inst_3733_, lean_object* v_inst_3734_, lean_object* v_inst_3735_, lean_object* v_inst_3736_, lean_object* v_inst_3737_, lean_object* v_inst_3738_, lean_object* v_n_u2080_3739_, uint8_t v_fullNames_3740_){
_start:
{
lean_object* v_toApplicative_3741_; lean_object* v_toBind_3742_; lean_object* v_toPure_3743_; lean_object* v___x_3744_; lean_object* v___f_3745_; lean_object* v___x_3746_; 
v_toApplicative_3741_ = lean_ctor_get(v_inst_3732_, 0);
v_toBind_3742_ = lean_ctor_get(v_inst_3732_, 1);
lean_inc(v_toBind_3742_);
v_toPure_3743_ = lean_ctor_get(v_toApplicative_3741_, 1);
lean_inc(v_toPure_3743_);
lean_inc(v_n_u2080_3739_);
v___x_3744_ = l_Lean_unresolveNameGlobalAvoidingLocals_x3f___redArg(v_inst_3732_, v_inst_3733_, v_inst_3734_, v_inst_3735_, v_inst_3736_, v_inst_3737_, v_inst_3738_, v_n_u2080_3739_, v_fullNames_3740_);
v___f_3745_ = lean_alloc_closure((void*)(l_Lean_unresolveNameGlobal___redArg___lam__0), 3, 2);
lean_closure_set(v___f_3745_, 0, v_toPure_3743_);
lean_closure_set(v___f_3745_, 1, v_n_u2080_3739_);
v___x_3746_ = lean_apply_4(v_toBind_3742_, lean_box(0), lean_box(0), v___x_3744_, v___f_3745_);
return v___x_3746_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals___redArg___boxed(lean_object* v_inst_3747_, lean_object* v_inst_3748_, lean_object* v_inst_3749_, lean_object* v_inst_3750_, lean_object* v_inst_3751_, lean_object* v_inst_3752_, lean_object* v_inst_3753_, lean_object* v_n_u2080_3754_, lean_object* v_fullNames_3755_){
_start:
{
uint8_t v_fullNames_boxed_3756_; lean_object* v_res_3757_; 
v_fullNames_boxed_3756_ = lean_unbox(v_fullNames_3755_);
v_res_3757_ = l_Lean_unresolveNameGlobalAvoidingLocals___redArg(v_inst_3747_, v_inst_3748_, v_inst_3749_, v_inst_3750_, v_inst_3751_, v_inst_3752_, v_inst_3753_, v_n_u2080_3754_, v_fullNames_boxed_3756_);
return v_res_3757_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals(lean_object* v_m_3758_, lean_object* v_inst_3759_, lean_object* v_inst_3760_, lean_object* v_inst_3761_, lean_object* v_inst_3762_, lean_object* v_inst_3763_, lean_object* v_inst_3764_, lean_object* v_inst_3765_, lean_object* v_n_u2080_3766_, uint8_t v_fullNames_3767_){
_start:
{
lean_object* v___x_3768_; 
v___x_3768_ = l_Lean_unresolveNameGlobalAvoidingLocals___redArg(v_inst_3759_, v_inst_3760_, v_inst_3761_, v_inst_3762_, v_inst_3763_, v_inst_3764_, v_inst_3765_, v_n_u2080_3766_, v_fullNames_3767_);
return v___x_3768_;
}
}
LEAN_EXPORT lean_object* l_Lean_unresolveNameGlobalAvoidingLocals___boxed(lean_object* v_m_3769_, lean_object* v_inst_3770_, lean_object* v_inst_3771_, lean_object* v_inst_3772_, lean_object* v_inst_3773_, lean_object* v_inst_3774_, lean_object* v_inst_3775_, lean_object* v_inst_3776_, lean_object* v_n_u2080_3777_, lean_object* v_fullNames_3778_){
_start:
{
uint8_t v_fullNames_boxed_3779_; lean_object* v_res_3780_; 
v_fullNames_boxed_3779_ = lean_unbox(v_fullNames_3778_);
v_res_3780_ = l_Lean_unresolveNameGlobalAvoidingLocals(v_m_3769_, v_inst_3770_, v_inst_3771_, v_inst_3772_, v_inst_3773_, v_inst_3774_, v_inst_3775_, v_inst_3776_, v_n_u2080_3777_, v_fullNames_boxed_3779_);
return v_res_3780_;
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
res = l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_3911018964____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l___private_Lean_ResolveName_0__Lean_reservedNamePredsRef = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_ResolveName_0__Lean_reservedNamePredsRef);
lean_dec_ref(res);
res = l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1415357087____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l___private_Lean_ResolveName_0__Lean_reservedNamePredsExt = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_ResolveName_0__Lean_reservedNamePredsExt);
lean_dec_ref(res);
res = l___private_Lean_ResolveName_0__Lean_initFn_00___x40_Lean_ResolveName_1437735408____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
l_Lean_aliasExtension = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_aliasExtension);
lean_dec_ref(res);
res = l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_3045884420____hygCtx___hyg_4_();
if (lean_io_result_is_error(res)) return res;
l_Lean_ResolveName_backward_privateInPublic = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_ResolveName_backward_privateInPublic);
lean_dec_ref(res);
res = l___private_Lean_ResolveName_0__Lean_ResolveName_initFn_00___x40_Lean_ResolveName_2661638853____hygCtx___hyg_4_();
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
