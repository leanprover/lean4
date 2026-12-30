// Lean compiler output
// Module: Lean.MonadEnv
// Imports: import Init.Control.Do public import Lean.Elab.Exception public import Lean.Log public import Lean.AuxRecursor public import Lean.Compiler.Old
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
lean_object* l_Lean_Environment_findAsync_x3f(lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_throwError___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_throwUnknownConstant___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_Lean_AsyncConstantInfo_toConstantInfo(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Environment_allImportedModuleNames(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Environment_evalConst___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_ofExcept___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isProp(lean_object*);
lean_object* l_Lean_InductiveVal_numTypeFormers(lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* l_List_allM___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_findConstVal_x3f(lean_object*, lean_object*, uint8_t);
extern lean_object* l_Lean_meta_restrict;
lean_object* l_Lean_Option_get___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_throwAbortCommand___redArg(lean_object*);
extern lean_object* l_Lean_KVMap_instValueBool;
lean_object* l_instMonadExceptOfMonadExceptOf___redArg(lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_mkLevelParam(lean_object*);
lean_object* l_List_mapTR_loop___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Environment_evalConstCheck___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_unlockAsync(lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv___redArg___lam__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_withEnv___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_withEnv___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_withEnv___redArg___closed__0 = (const lean_object*)&l_Lean_withEnv___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_withEnv___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_isInductiveCore(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInductiveCore___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInductive___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInductive___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInductive___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInductive(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_isRecCore(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isRecCore___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isRec___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isRec___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isRec___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isRec(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutModifyingEnv___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutModifyingEnv___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutModifyingEnv(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutModifyingEnv_x27___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutModifyingEnv_x27___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutModifyingEnv_x27___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutModifyingEnv_x27___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutModifyingEnv_x27___redArg___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutModifyingEnv_x27___redArg___lam__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutModifyingEnv_x27___redArg___lam__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutModifyingEnv_x27___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_withoutModifyingEnv_x27___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_withoutModifyingEnv_x27___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_withoutModifyingEnv_x27___redArg___closed__0 = (const lean_object*)&l_Lean_withoutModifyingEnv_x27___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_withoutModifyingEnv_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutModifyingEnv_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_matchConst___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_matchConst___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_matchConst___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_matchConst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_matchConstInduct___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_matchConstInduct___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_matchConstInduct___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_matchConstInduct(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_matchConstCtor___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_matchConstCtor___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_matchConstCtor___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_matchConstCtor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_matchConstRec___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_matchConstRec___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_matchConstRec___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_matchConstRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_hasConst___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_hasConst___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_hasConst___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_hasConst___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_hasConst(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_hasConst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstVal___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstVal___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstVal___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstVal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getAsyncConstInfo___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getAsyncConstInfo___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getAsyncConstInfo___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_getAsyncConstInfo___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getAsyncConstInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_getAsyncConstInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_isInductiveCore_x3f_spec__0(lean_object*);
static const lean_string_object l_Lean_isInductiveCore_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Lean.MonadEnv"};
static const lean_object* l_Lean_isInductiveCore_x3f___closed__0 = (const lean_object*)&l_Lean_isInductiveCore_x3f___closed__0_value;
static const lean_string_object l_Lean_isInductiveCore_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.isInductiveCore\?"};
static const lean_object* l_Lean_isInductiveCore_x3f___closed__1 = (const lean_object*)&l_Lean_isInductiveCore_x3f___closed__1_value;
static const lean_string_object l_Lean_isInductiveCore_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_isInductiveCore_x3f___closed__2 = (const lean_object*)&l_Lean_isInductiveCore_x3f___closed__2_value;
static lean_once_cell_t l_Lean_isInductiveCore_x3f___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_isInductiveCore_x3f___closed__3;
LEAN_EXPORT lean_object* l_Lean_isInductiveCore_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInductiveCore_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInductive_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInductive_x3f___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInductive_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isInductive_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_isDefn_x3f___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Lean.isDefn\?"};
static const lean_object* l_Lean_isDefn_x3f___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_isDefn_x3f___redArg___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_isDefn_x3f___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_isDefn_x3f___redArg___lam__0___closed__1;
LEAN_EXPORT lean_object* l_Lean_isDefn_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isDefn_x3f___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isDefn_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isDefn_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_isCtor_x3f___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Lean.isCtor\?"};
static const lean_object* l_Lean_isCtor_x3f___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_isCtor_x3f___redArg___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_isCtor_x3f___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_isCtor_x3f___redArg___lam__0___closed__1;
LEAN_EXPORT lean_object* l_Lean_isCtor_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isCtor_x3f___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isCtor_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isCtor_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_isRec_x3f___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Lean.isRec\?"};
static const lean_object* l_Lean_isRec_x3f___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_isRec_x3f___redArg___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_isRec_x3f___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_isRec_x3f___redArg___lam__0___closed__1;
LEAN_EXPORT lean_object* l_Lean_isRec_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isRec_x3f___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isRec_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isRec_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_mkConstWithLevelParams___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_mkLevelParam, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_mkConstWithLevelParams___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_mkConstWithLevelParams___redArg___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_mkConstWithLevelParams___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkConstWithLevelParams___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkConstWithLevelParams(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getConstInfoDefn___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_getConstInfoDefn___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_getConstInfoDefn___redArg___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_getConstInfoDefn___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoDefn___redArg___lam__0___closed__1;
static const lean_string_object l_Lean_getConstInfoDefn___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "` is not a definition"};
static const lean_object* l_Lean_getConstInfoDefn___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_getConstInfoDefn___redArg___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_getConstInfoDefn___redArg___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoDefn___redArg___lam__0___closed__3;
LEAN_EXPORT lean_object* l_Lean_getConstInfoDefn___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoDefn___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoDefn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getConstInfoInduct___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "` is not an inductive type"};
static const lean_object* l_Lean_getConstInfoInduct___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_getConstInfoInduct___redArg___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_getConstInfoInduct___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoInduct___redArg___lam__0___closed__1;
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getConstInfoCtor___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "` is not a constructor"};
static const lean_object* l_Lean_getConstInfoCtor___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_getConstInfoCtor___redArg___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_getConstInfoCtor___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoCtor___redArg___lam__0___closed__1;
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getConstInfoRec___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "` is not a recursor"};
static const lean_object* l_Lean_getConstInfoRec___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_getConstInfoRec___redArg___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_getConstInfoRec___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoRec___redArg___lam__0___closed__1;
LEAN_EXPORT lean_object* l_Lean_getConstInfoRec___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoRec___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_matchConstStructure___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_matchConstStructure___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_matchConstStructure___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_matchConstStructure___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_matchConstStructure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_matchConstNonRecStructure___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_matchConstNonRecStructure___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_matchConstNonRecStructure___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_matchConstNonRecStructure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_has_compile_error(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_hasCompileError___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___redArg___lam__0(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_MonadEnv_0__Lean_throwCompileError___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Cannot evaluate `"};
static const lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___redArg___lam__1___closed__0 = (const lean_object*)&l___private_Lean_MonadEnv_0__Lean_throwCompileError___redArg___lam__1___closed__0_value;
static lean_once_cell_t l___private_Lean_MonadEnv_0__Lean_throwCompileError___redArg___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___redArg___lam__1___closed__1;
static const lean_string_object l___private_Lean_MonadEnv_0__Lean_throwCompileError___redArg___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "`: code generation is disabled by `meta.restrict`"};
static const lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___redArg___lam__1___closed__2 = (const lean_object*)&l___private_Lean_MonadEnv_0__Lean_throwCompileError___redArg___lam__1___closed__2_value;
static lean_once_cell_t l___private_Lean_MonadEnv_0__Lean_throwCompileError___redArg___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___redArg___lam__1___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConst___redArg___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConst___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConst___redArg___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConst___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConst___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConst___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConst___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_evalConst___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_stringToMessageData, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_evalConst___redArg___closed__0 = (const lean_object*)&l_Lean_evalConst___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_evalConst___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_evalConst___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_evalConst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConstCheck___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConstCheck___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConstCheck___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConstCheck___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_evalConstCheck(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findModuleOf_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findModuleOf_x3f___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findModuleOf_x3f___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findModuleOf_x3f___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findModuleOf_x3f___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findModuleOf_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findModuleOf_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isEnumType___redArg___lam__0(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isEnumType___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isEnumType___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isEnumType___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isEnumType___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isEnumType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___redArg___lam__0(lean_object* v_env_1_, lean_object* v_x_2_){
_start:
{
lean_inc_ref(v_env_1_);
return v_env_1_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___redArg___lam__0___boxed(lean_object* v_env_3_, lean_object* v_x_4_){
_start:
{
lean_object* v_res_5_; 
v_res_5_ = l_Lean_setEnv___redArg___lam__0(v_env_3_, v_x_4_);
lean_dec_ref(v_x_4_);
lean_dec_ref(v_env_3_);
return v_res_5_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___redArg(lean_object* v_inst_6_, lean_object* v_env_7_){
_start:
{
lean_object* v_modifyEnv_8_; lean_object* v___f_9_; lean_object* v___x_10_; 
v_modifyEnv_8_ = lean_ctor_get(v_inst_6_, 1);
lean_inc(v_modifyEnv_8_);
lean_dec_ref(v_inst_6_);
v___f_9_ = lean_alloc_closure((void*)(l_Lean_setEnv___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_9_, 0, v_env_7_);
v___x_10_ = lean_apply_1(v_modifyEnv_8_, v___f_9_);
return v___x_10_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv(lean_object* v_m_11_, lean_object* v_inst_12_, lean_object* v_env_13_){
_start:
{
lean_object* v___x_14_; 
v___x_14_ = l_Lean_setEnv___redArg(v_inst_12_, v_env_13_);
return v___x_14_;
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___redArg___lam__0(lean_object* v_x_15_){
_start:
{
lean_object* v_fst_16_; 
v_fst_16_ = lean_ctor_get(v_x_15_, 0);
lean_inc(v_fst_16_);
return v_fst_16_;
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___redArg___lam__0___boxed(lean_object* v_x_17_){
_start:
{
lean_object* v_res_18_; 
v_res_18_ = l_Lean_withEnv___redArg___lam__0(v_x_17_);
lean_dec_ref(v_x_17_);
return v_res_18_;
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___redArg___lam__1(lean_object* v_x_19_, lean_object* v_____r_20_){
_start:
{
lean_inc(v_x_19_);
return v_x_19_;
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___redArg___lam__1___boxed(lean_object* v_x_21_, lean_object* v_____r_22_){
_start:
{
lean_object* v_res_23_; 
v_res_23_ = l_Lean_withEnv___redArg___lam__1(v_x_21_, v_____r_22_);
lean_dec(v_x_21_);
return v_res_23_;
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___redArg___lam__2(lean_object* v___x_24_, lean_object* v_x_25_){
_start:
{
lean_inc(v___x_24_);
return v___x_24_;
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___redArg___lam__2___boxed(lean_object* v___x_26_, lean_object* v_x_27_){
_start:
{
lean_object* v_res_28_; 
v_res_28_ = l_Lean_withEnv___redArg___lam__2(v___x_26_, v_x_27_);
lean_dec(v_x_27_);
lean_dec(v___x_26_);
return v_res_28_;
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___redArg___lam__3(lean_object* v_toFunctor_29_, lean_object* v_inst_30_, lean_object* v_env_31_, lean_object* v_toBind_32_, lean_object* v___f_33_, lean_object* v_inst_34_, lean_object* v___f_35_, lean_object* v_saved_36_){
_start:
{
lean_object* v_map_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___f_41_; lean_object* v_y_42_; lean_object* v___x_43_; 
v_map_37_ = lean_ctor_get(v_toFunctor_29_, 0);
lean_inc(v_map_37_);
lean_dec_ref(v_toFunctor_29_);
lean_inc_ref(v_inst_30_);
v___x_38_ = l_Lean_setEnv___redArg(v_inst_30_, v_env_31_);
v___x_39_ = lean_apply_4(v_toBind_32_, lean_box(0), lean_box(0), v___x_38_, v___f_33_);
v___x_40_ = l_Lean_setEnv___redArg(v_inst_30_, v_saved_36_);
v___f_41_ = lean_alloc_closure((void*)(l_Lean_withEnv___redArg___lam__2___boxed), 2, 1);
lean_closure_set(v___f_41_, 0, v___x_40_);
v_y_42_ = lean_apply_4(v_inst_34_, lean_box(0), lean_box(0), v___x_39_, v___f_41_);
v___x_43_ = lean_apply_4(v_map_37_, lean_box(0), lean_box(0), v___f_35_, v_y_42_);
return v___x_43_;
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___redArg(lean_object* v_inst_45_, lean_object* v_inst_46_, lean_object* v_inst_47_, lean_object* v_env_48_, lean_object* v_x_49_){
_start:
{
lean_object* v_toApplicative_50_; lean_object* v_toBind_51_; lean_object* v_getEnv_52_; lean_object* v_toFunctor_53_; lean_object* v___f_54_; lean_object* v___f_55_; lean_object* v___f_56_; lean_object* v___x_57_; 
v_toApplicative_50_ = lean_ctor_get(v_inst_45_, 0);
lean_inc_ref(v_toApplicative_50_);
v_toBind_51_ = lean_ctor_get(v_inst_45_, 1);
lean_inc_n(v_toBind_51_, 2);
lean_dec_ref(v_inst_45_);
v_getEnv_52_ = lean_ctor_get(v_inst_47_, 0);
lean_inc(v_getEnv_52_);
v_toFunctor_53_ = lean_ctor_get(v_toApplicative_50_, 0);
lean_inc_ref(v_toFunctor_53_);
lean_dec_ref(v_toApplicative_50_);
v___f_54_ = ((lean_object*)(l_Lean_withEnv___redArg___closed__0));
v___f_55_ = lean_alloc_closure((void*)(l_Lean_withEnv___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_55_, 0, v_x_49_);
v___f_56_ = lean_alloc_closure((void*)(l_Lean_withEnv___redArg___lam__3), 8, 7);
lean_closure_set(v___f_56_, 0, v_toFunctor_53_);
lean_closure_set(v___f_56_, 1, v_inst_47_);
lean_closure_set(v___f_56_, 2, v_env_48_);
lean_closure_set(v___f_56_, 3, v_toBind_51_);
lean_closure_set(v___f_56_, 4, v___f_55_);
lean_closure_set(v___f_56_, 5, v_inst_46_);
lean_closure_set(v___f_56_, 6, v___f_54_);
v___x_57_ = lean_apply_4(v_toBind_51_, lean_box(0), lean_box(0), v_getEnv_52_, v___f_56_);
return v___x_57_;
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv(lean_object* v_m_58_, lean_object* v_00_u03b1_59_, lean_object* v_inst_60_, lean_object* v_inst_61_, lean_object* v_inst_62_, lean_object* v_env_63_, lean_object* v_x_64_){
_start:
{
lean_object* v___x_65_; 
v___x_65_ = l_Lean_withEnv___redArg(v_inst_60_, v_inst_61_, v_inst_62_, v_env_63_, v_x_64_);
return v___x_65_;
}
}
LEAN_EXPORT uint8_t l_Lean_isInductiveCore(lean_object* v_env_66_, lean_object* v_declName_67_){
_start:
{
uint8_t v___x_68_; lean_object* v___x_69_; 
v___x_68_ = 0;
v___x_69_ = l_Lean_Environment_findAsync_x3f(v_env_66_, v_declName_67_, v___x_68_);
if (lean_obj_tag(v___x_69_) == 1)
{
lean_object* v_val_70_; uint8_t v_kind_71_; 
v_val_70_ = lean_ctor_get(v___x_69_, 0);
lean_inc(v_val_70_);
lean_dec_ref_known(v___x_69_, 1);
v_kind_71_ = lean_ctor_get_uint8(v_val_70_, sizeof(void*)*3);
lean_dec(v_val_70_);
if (v_kind_71_ == 5)
{
uint8_t v___x_72_; 
v___x_72_ = 1;
return v___x_72_;
}
else
{
return v___x_68_;
}
}
else
{
lean_dec(v___x_69_);
return v___x_68_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isInductiveCore___boxed(lean_object* v_env_73_, lean_object* v_declName_74_){
_start:
{
uint8_t v_res_75_; lean_object* v_r_76_; 
v_res_75_ = l_Lean_isInductiveCore(v_env_73_, v_declName_74_);
lean_dec(v_declName_74_);
lean_dec_ref(v_env_73_);
v_r_76_ = lean_box(v_res_75_);
return v_r_76_;
}
}
LEAN_EXPORT lean_object* l_Lean_isInductive___redArg___lam__0(lean_object* v_declName_77_, lean_object* v_toPure_78_, lean_object* v_____do__lift_79_){
_start:
{
uint8_t v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; 
v___x_80_ = l_Lean_isInductiveCore(v_____do__lift_79_, v_declName_77_);
v___x_81_ = lean_box(v___x_80_);
v___x_82_ = lean_apply_2(v_toPure_78_, lean_box(0), v___x_81_);
return v___x_82_;
}
}
LEAN_EXPORT lean_object* l_Lean_isInductive___redArg___lam__0___boxed(lean_object* v_declName_83_, lean_object* v_toPure_84_, lean_object* v_____do__lift_85_){
_start:
{
lean_object* v_res_86_; 
v_res_86_ = l_Lean_isInductive___redArg___lam__0(v_declName_83_, v_toPure_84_, v_____do__lift_85_);
lean_dec_ref(v_____do__lift_85_);
lean_dec(v_declName_83_);
return v_res_86_;
}
}
LEAN_EXPORT lean_object* l_Lean_isInductive___redArg(lean_object* v_inst_87_, lean_object* v_inst_88_, lean_object* v_declName_89_){
_start:
{
lean_object* v_toApplicative_90_; lean_object* v_toBind_91_; lean_object* v_getEnv_92_; lean_object* v_toPure_93_; lean_object* v___f_94_; lean_object* v___x_95_; 
v_toApplicative_90_ = lean_ctor_get(v_inst_87_, 0);
lean_inc_ref(v_toApplicative_90_);
v_toBind_91_ = lean_ctor_get(v_inst_87_, 1);
lean_inc(v_toBind_91_);
lean_dec_ref(v_inst_87_);
v_getEnv_92_ = lean_ctor_get(v_inst_88_, 0);
lean_inc(v_getEnv_92_);
lean_dec_ref(v_inst_88_);
v_toPure_93_ = lean_ctor_get(v_toApplicative_90_, 1);
lean_inc(v_toPure_93_);
lean_dec_ref(v_toApplicative_90_);
v___f_94_ = lean_alloc_closure((void*)(l_Lean_isInductive___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_94_, 0, v_declName_89_);
lean_closure_set(v___f_94_, 1, v_toPure_93_);
v___x_95_ = lean_apply_4(v_toBind_91_, lean_box(0), lean_box(0), v_getEnv_92_, v___f_94_);
return v___x_95_;
}
}
LEAN_EXPORT lean_object* l_Lean_isInductive(lean_object* v_m_96_, lean_object* v_inst_97_, lean_object* v_inst_98_, lean_object* v_declName_99_){
_start:
{
lean_object* v___x_100_; 
v___x_100_ = l_Lean_isInductive___redArg(v_inst_97_, v_inst_98_, v_declName_99_);
return v___x_100_;
}
}
LEAN_EXPORT uint8_t l_Lean_isRecCore(lean_object* v_env_101_, lean_object* v_declName_102_){
_start:
{
uint8_t v___x_103_; lean_object* v___x_104_; 
v___x_103_ = 0;
v___x_104_ = l_Lean_Environment_findAsync_x3f(v_env_101_, v_declName_102_, v___x_103_);
if (lean_obj_tag(v___x_104_) == 1)
{
lean_object* v_val_105_; uint8_t v_kind_106_; 
v_val_105_ = lean_ctor_get(v___x_104_, 0);
lean_inc(v_val_105_);
lean_dec_ref_known(v___x_104_, 1);
v_kind_106_ = lean_ctor_get_uint8(v_val_105_, sizeof(void*)*3);
lean_dec(v_val_105_);
if (v_kind_106_ == 7)
{
uint8_t v___x_107_; 
v___x_107_ = 1;
return v___x_107_;
}
else
{
return v___x_103_;
}
}
else
{
lean_dec(v___x_104_);
return v___x_103_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isRecCore___boxed(lean_object* v_env_108_, lean_object* v_declName_109_){
_start:
{
uint8_t v_res_110_; lean_object* v_r_111_; 
v_res_110_ = l_Lean_isRecCore(v_env_108_, v_declName_109_);
lean_dec(v_declName_109_);
lean_dec_ref(v_env_108_);
v_r_111_ = lean_box(v_res_110_);
return v_r_111_;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___redArg___lam__0(lean_object* v_declName_112_, lean_object* v_toPure_113_, lean_object* v_____do__lift_114_){
_start:
{
uint8_t v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; 
v___x_115_ = l_Lean_isRecCore(v_____do__lift_114_, v_declName_112_);
v___x_116_ = lean_box(v___x_115_);
v___x_117_ = lean_apply_2(v_toPure_113_, lean_box(0), v___x_116_);
return v___x_117_;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___redArg___lam__0___boxed(lean_object* v_declName_118_, lean_object* v_toPure_119_, lean_object* v_____do__lift_120_){
_start:
{
lean_object* v_res_121_; 
v_res_121_ = l_Lean_isRec___redArg___lam__0(v_declName_118_, v_toPure_119_, v_____do__lift_120_);
lean_dec_ref(v_____do__lift_120_);
lean_dec(v_declName_118_);
return v_res_121_;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___redArg(lean_object* v_inst_122_, lean_object* v_inst_123_, lean_object* v_declName_124_){
_start:
{
lean_object* v_toApplicative_125_; lean_object* v_toBind_126_; lean_object* v_getEnv_127_; lean_object* v_toPure_128_; lean_object* v___f_129_; lean_object* v___x_130_; 
v_toApplicative_125_ = lean_ctor_get(v_inst_122_, 0);
lean_inc_ref(v_toApplicative_125_);
v_toBind_126_ = lean_ctor_get(v_inst_122_, 1);
lean_inc(v_toBind_126_);
lean_dec_ref(v_inst_122_);
v_getEnv_127_ = lean_ctor_get(v_inst_123_, 0);
lean_inc(v_getEnv_127_);
lean_dec_ref(v_inst_123_);
v_toPure_128_ = lean_ctor_get(v_toApplicative_125_, 1);
lean_inc(v_toPure_128_);
lean_dec_ref(v_toApplicative_125_);
v___f_129_ = lean_alloc_closure((void*)(l_Lean_isRec___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_129_, 0, v_declName_124_);
lean_closure_set(v___f_129_, 1, v_toPure_128_);
v___x_130_ = lean_apply_4(v_toBind_126_, lean_box(0), lean_box(0), v_getEnv_127_, v___f_129_);
return v___x_130_;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec(lean_object* v_m_131_, lean_object* v_inst_132_, lean_object* v_inst_133_, lean_object* v_declName_134_){
_start:
{
lean_object* v___x_135_; 
v___x_135_ = l_Lean_isRec___redArg(v_inst_132_, v_inst_133_, v_declName_134_);
return v___x_135_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutModifyingEnv___redArg___lam__0(lean_object* v_inst_136_, lean_object* v_inst_137_, lean_object* v_inst_138_, lean_object* v_x_139_, lean_object* v_____do__lift_140_){
_start:
{
lean_object* v___x_141_; lean_object* v___x_142_; 
v___x_141_ = l_Lean_Environment_unlockAsync(v_____do__lift_140_);
v___x_142_ = l_Lean_withEnv___redArg(v_inst_136_, v_inst_137_, v_inst_138_, v___x_141_, v_x_139_);
return v___x_142_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutModifyingEnv___redArg(lean_object* v_inst_143_, lean_object* v_inst_144_, lean_object* v_inst_145_, lean_object* v_x_146_){
_start:
{
lean_object* v_toBind_147_; lean_object* v_getEnv_148_; lean_object* v___f_149_; lean_object* v___x_150_; 
v_toBind_147_ = lean_ctor_get(v_inst_143_, 1);
lean_inc(v_toBind_147_);
v_getEnv_148_ = lean_ctor_get(v_inst_144_, 0);
lean_inc(v_getEnv_148_);
v___f_149_ = lean_alloc_closure((void*)(l_Lean_withoutModifyingEnv___redArg___lam__0), 5, 4);
lean_closure_set(v___f_149_, 0, v_inst_143_);
lean_closure_set(v___f_149_, 1, v_inst_145_);
lean_closure_set(v___f_149_, 2, v_inst_144_);
lean_closure_set(v___f_149_, 3, v_x_146_);
v___x_150_ = lean_apply_4(v_toBind_147_, lean_box(0), lean_box(0), v_getEnv_148_, v___f_149_);
return v___x_150_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutModifyingEnv(lean_object* v_m_151_, lean_object* v_inst_152_, lean_object* v_inst_153_, lean_object* v_inst_154_, lean_object* v_00_u03b1_155_, lean_object* v_x_156_){
_start:
{
lean_object* v_toBind_157_; lean_object* v_getEnv_158_; lean_object* v___f_159_; lean_object* v___x_160_; 
v_toBind_157_ = lean_ctor_get(v_inst_152_, 1);
lean_inc(v_toBind_157_);
v_getEnv_158_ = lean_ctor_get(v_inst_153_, 0);
lean_inc(v_getEnv_158_);
v___f_159_ = lean_alloc_closure((void*)(l_Lean_withoutModifyingEnv___redArg___lam__0), 5, 4);
lean_closure_set(v___f_159_, 0, v_inst_152_);
lean_closure_set(v___f_159_, 1, v_inst_154_);
lean_closure_set(v___f_159_, 2, v_inst_153_);
lean_closure_set(v___f_159_, 3, v_x_156_);
v___x_160_ = lean_apply_4(v_toBind_157_, lean_box(0), lean_box(0), v_getEnv_158_, v___f_159_);
return v___x_160_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutModifyingEnv_x27___redArg___lam__0(lean_object* v_x_161_){
_start:
{
lean_object* v_fst_162_; 
v_fst_162_ = lean_ctor_get(v_x_161_, 0);
lean_inc(v_fst_162_);
return v_fst_162_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutModifyingEnv_x27___redArg___lam__0___boxed(lean_object* v_x_163_){
_start:
{
lean_object* v_res_164_; 
v_res_164_ = l_Lean_withoutModifyingEnv_x27___redArg___lam__0(v_x_163_);
lean_dec_ref(v_x_163_);
return v_res_164_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutModifyingEnv_x27___redArg___lam__1(lean_object* v_a_165_, lean_object* v_toPure_166_, lean_object* v_____do__lift_167_){
_start:
{
lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; 
v___x_168_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_168_, 0, v_a_165_);
lean_ctor_set(v___x_168_, 1, v_____do__lift_167_);
v___x_169_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_169_, 0, v___x_168_);
v___x_170_ = lean_apply_2(v_toPure_166_, lean_box(0), v___x_169_);
return v___x_170_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutModifyingEnv_x27___redArg___lam__2(lean_object* v_toPure_171_, lean_object* v_toBind_172_, lean_object* v_getEnv_173_, lean_object* v_a_174_){
_start:
{
lean_object* v___f_175_; lean_object* v___x_176_; 
v___f_175_ = lean_alloc_closure((void*)(l_Lean_withoutModifyingEnv_x27___redArg___lam__1), 3, 2);
lean_closure_set(v___f_175_, 0, v_a_174_);
lean_closure_set(v___f_175_, 1, v_toPure_171_);
v___x_176_ = lean_apply_4(v_toBind_172_, lean_box(0), lean_box(0), v_getEnv_173_, v___f_175_);
return v___x_176_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutModifyingEnv_x27___redArg___lam__3(lean_object* v_toPure_177_, lean_object* v_e_178_){
_start:
{
lean_object* v_a_179_; lean_object* v___x_180_; 
v_a_179_ = lean_ctor_get(v_e_178_, 0);
lean_inc(v_a_179_);
lean_dec_ref(v_e_178_);
v___x_180_ = lean_apply_2(v_toPure_177_, lean_box(0), v_a_179_);
return v___x_180_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutModifyingEnv_x27___redArg___lam__4(lean_object* v___x_181_, lean_object* v_x_182_){
_start:
{
lean_inc(v___x_181_);
return v___x_181_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutModifyingEnv_x27___redArg___lam__4___boxed(lean_object* v___x_183_, lean_object* v_x_184_){
_start:
{
lean_object* v_res_185_; 
v_res_185_ = l_Lean_withoutModifyingEnv_x27___redArg___lam__4(v___x_183_, v_x_184_);
lean_dec(v_x_184_);
lean_dec(v___x_183_);
return v_res_185_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutModifyingEnv_x27___redArg___lam__5(lean_object* v_toFunctor_186_, lean_object* v_toBind_187_, lean_object* v_x_188_, lean_object* v___f_189_, lean_object* v_inst_190_, lean_object* v_inst_191_, lean_object* v___f_192_, lean_object* v___f_193_, lean_object* v_env_194_){
_start:
{
lean_object* v_map_195_; lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___f_198_; lean_object* v_y_199_; lean_object* v___x_200_; lean_object* v___x_201_; 
v_map_195_ = lean_ctor_get(v_toFunctor_186_, 0);
lean_inc(v_map_195_);
lean_dec_ref(v_toFunctor_186_);
lean_inc(v_toBind_187_);
v___x_196_ = lean_apply_4(v_toBind_187_, lean_box(0), lean_box(0), v_x_188_, v___f_189_);
v___x_197_ = l_Lean_setEnv___redArg(v_inst_190_, v_env_194_);
v___f_198_ = lean_alloc_closure((void*)(l_Lean_withoutModifyingEnv_x27___redArg___lam__4___boxed), 2, 1);
lean_closure_set(v___f_198_, 0, v___x_197_);
v_y_199_ = lean_apply_4(v_inst_191_, lean_box(0), lean_box(0), v___x_196_, v___f_198_);
v___x_200_ = lean_apply_4(v_map_195_, lean_box(0), lean_box(0), v___f_192_, v_y_199_);
v___x_201_ = lean_apply_4(v_toBind_187_, lean_box(0), lean_box(0), v___x_200_, v___f_193_);
return v___x_201_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutModifyingEnv_x27___redArg(lean_object* v_inst_203_, lean_object* v_inst_204_, lean_object* v_inst_205_, lean_object* v_x_206_){
_start:
{
lean_object* v_toApplicative_207_; lean_object* v_toBind_208_; lean_object* v_getEnv_209_; lean_object* v_toFunctor_210_; lean_object* v_toPure_211_; lean_object* v___f_212_; lean_object* v___f_213_; lean_object* v___f_214_; lean_object* v___f_215_; lean_object* v___x_216_; 
v_toApplicative_207_ = lean_ctor_get(v_inst_203_, 0);
lean_inc_ref(v_toApplicative_207_);
v_toBind_208_ = lean_ctor_get(v_inst_203_, 1);
lean_inc_n(v_toBind_208_, 3);
lean_dec_ref(v_inst_203_);
v_getEnv_209_ = lean_ctor_get(v_inst_204_, 0);
lean_inc_n(v_getEnv_209_, 2);
v_toFunctor_210_ = lean_ctor_get(v_toApplicative_207_, 0);
lean_inc_ref(v_toFunctor_210_);
v_toPure_211_ = lean_ctor_get(v_toApplicative_207_, 1);
lean_inc_n(v_toPure_211_, 2);
lean_dec_ref(v_toApplicative_207_);
v___f_212_ = ((lean_object*)(l_Lean_withoutModifyingEnv_x27___redArg___closed__0));
v___f_213_ = lean_alloc_closure((void*)(l_Lean_withoutModifyingEnv_x27___redArg___lam__2), 4, 3);
lean_closure_set(v___f_213_, 0, v_toPure_211_);
lean_closure_set(v___f_213_, 1, v_toBind_208_);
lean_closure_set(v___f_213_, 2, v_getEnv_209_);
v___f_214_ = lean_alloc_closure((void*)(l_Lean_withoutModifyingEnv_x27___redArg___lam__3), 2, 1);
lean_closure_set(v___f_214_, 0, v_toPure_211_);
v___f_215_ = lean_alloc_closure((void*)(l_Lean_withoutModifyingEnv_x27___redArg___lam__5), 9, 8);
lean_closure_set(v___f_215_, 0, v_toFunctor_210_);
lean_closure_set(v___f_215_, 1, v_toBind_208_);
lean_closure_set(v___f_215_, 2, v_x_206_);
lean_closure_set(v___f_215_, 3, v___f_213_);
lean_closure_set(v___f_215_, 4, v_inst_204_);
lean_closure_set(v___f_215_, 5, v_inst_205_);
lean_closure_set(v___f_215_, 6, v___f_212_);
lean_closure_set(v___f_215_, 7, v___f_214_);
v___x_216_ = lean_apply_4(v_toBind_208_, lean_box(0), lean_box(0), v_getEnv_209_, v___f_215_);
return v___x_216_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutModifyingEnv_x27(lean_object* v_m_217_, lean_object* v_inst_218_, lean_object* v_inst_219_, lean_object* v_inst_220_, lean_object* v_00_u03b1_221_, lean_object* v_x_222_){
_start:
{
lean_object* v_toApplicative_223_; lean_object* v_toBind_224_; lean_object* v_getEnv_225_; lean_object* v_toFunctor_226_; lean_object* v_toPure_227_; lean_object* v___f_228_; lean_object* v___f_229_; lean_object* v___f_230_; lean_object* v___f_231_; lean_object* v___x_232_; 
v_toApplicative_223_ = lean_ctor_get(v_inst_218_, 0);
lean_inc_ref(v_toApplicative_223_);
v_toBind_224_ = lean_ctor_get(v_inst_218_, 1);
lean_inc_n(v_toBind_224_, 3);
lean_dec_ref(v_inst_218_);
v_getEnv_225_ = lean_ctor_get(v_inst_219_, 0);
lean_inc_n(v_getEnv_225_, 2);
v_toFunctor_226_ = lean_ctor_get(v_toApplicative_223_, 0);
lean_inc_ref(v_toFunctor_226_);
v_toPure_227_ = lean_ctor_get(v_toApplicative_223_, 1);
lean_inc_n(v_toPure_227_, 2);
lean_dec_ref(v_toApplicative_223_);
v___f_228_ = ((lean_object*)(l_Lean_withoutModifyingEnv_x27___redArg___closed__0));
v___f_229_ = lean_alloc_closure((void*)(l_Lean_withoutModifyingEnv_x27___redArg___lam__2), 4, 3);
lean_closure_set(v___f_229_, 0, v_toPure_227_);
lean_closure_set(v___f_229_, 1, v_toBind_224_);
lean_closure_set(v___f_229_, 2, v_getEnv_225_);
v___f_230_ = lean_alloc_closure((void*)(l_Lean_withoutModifyingEnv_x27___redArg___lam__3), 2, 1);
lean_closure_set(v___f_230_, 0, v_toPure_227_);
v___f_231_ = lean_alloc_closure((void*)(l_Lean_withoutModifyingEnv_x27___redArg___lam__5), 9, 8);
lean_closure_set(v___f_231_, 0, v_toFunctor_226_);
lean_closure_set(v___f_231_, 1, v_toBind_224_);
lean_closure_set(v___f_231_, 2, v_x_222_);
lean_closure_set(v___f_231_, 3, v___f_229_);
lean_closure_set(v___f_231_, 4, v_inst_219_);
lean_closure_set(v___f_231_, 5, v_inst_220_);
lean_closure_set(v___f_231_, 6, v___f_228_);
lean_closure_set(v___f_231_, 7, v___f_230_);
v___x_232_ = lean_apply_4(v_toBind_224_, lean_box(0), lean_box(0), v_getEnv_225_, v___f_231_);
return v___x_232_;
}
}
LEAN_EXPORT lean_object* l_Lean_matchConst___redArg___lam__0(lean_object* v_declName_233_, lean_object* v_failK_234_, lean_object* v_k_235_, lean_object* v_us_236_, lean_object* v_____do__lift_237_){
_start:
{
uint8_t v___x_238_; lean_object* v___x_239_; 
v___x_238_ = 0;
v___x_239_ = l_Lean_Environment_find_x3f(v_____do__lift_237_, v_declName_233_, v___x_238_);
if (!lean_is_scalar(v___x_239_))
{
lean_object* v_val_242_; lean_object* v___x_243_; 
lean_dec(v_failK_234_);
v_val_242_ = lean_ctor_get(v___x_239_, 0);
lean_inc(v_val_242_);
lean_dec_ref_known(v___x_239_, 1);
v___x_243_ = lean_apply_2(v_k_235_, v_val_242_, v_us_236_);
return v___x_243_;
}
else
{
lean_object* v___x_240_; lean_object* v___x_241_; 
lean_dec(v_us_236_);
lean_dec(v_k_235_);
v___x_240_ = lean_box(0);
v___x_241_ = lean_apply_1(v_failK_234_, v___x_240_);
return v___x_241_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_matchConst___redArg___lam__0___boxed(lean_object* v_declName_244_, lean_object* v_failK_245_, lean_object* v_k_246_, lean_object* v_us_247_, lean_object* v_____do__lift_248_){
_start:
{
lean_object* v_res_249_; 
v_res_249_ = l_Lean_matchConst___redArg___lam__0(v_declName_244_, v_failK_245_, v_k_246_, v_us_247_, v_____do__lift_248_);
lean_dec_ref(v_____do__lift_248_);
lean_dec(v_declName_244_);
return v_res_249_;
}
}
LEAN_EXPORT lean_object* l_Lean_matchConst___redArg(lean_object* v_inst_250_, lean_object* v_inst_251_, lean_object* v_e_252_, lean_object* v_failK_253_, lean_object* v_k_254_){
_start:
{
if (lean_ptr_tag(v_e_252_) == 4)
{
lean_object* v_toBind_255_; lean_object* v_declName_256_; lean_object* v_us_257_; lean_object* v_getEnv_258_; lean_object* v___f_259_; lean_object* v___x_260_; 
v_toBind_255_ = lean_ctor_get(v_inst_250_, 1);
lean_inc(v_toBind_255_);
lean_dec_ref(v_inst_250_);
v_declName_256_ = lean_ctor_get(v_e_252_, 0);
lean_inc(v_declName_256_);
v_us_257_ = lean_ctor_get(v_e_252_, 1);
lean_inc(v_us_257_);
lean_dec_ref_known(v_e_252_, 2);
v_getEnv_258_ = lean_ctor_get(v_inst_251_, 0);
lean_inc(v_getEnv_258_);
lean_dec_ref(v_inst_251_);
v___f_259_ = lean_alloc_closure((void*)(l_Lean_matchConst___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_259_, 0, v_declName_256_);
lean_closure_set(v___f_259_, 1, v_failK_253_);
lean_closure_set(v___f_259_, 2, v_k_254_);
lean_closure_set(v___f_259_, 3, v_us_257_);
v___x_260_ = lean_apply_4(v_toBind_255_, lean_box(0), lean_box(0), v_getEnv_258_, v___f_259_);
return v___x_260_;
}
else
{
lean_object* v___x_261_; lean_object* v___x_262_; 
lean_dec(v_k_254_);
lean_dec_ref(v_e_252_);
lean_dec_ref(v_inst_251_);
lean_dec_ref(v_inst_250_);
v___x_261_ = lean_box(0);
v___x_262_ = lean_apply_1(v_failK_253_, v___x_261_);
return v___x_262_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_matchConst(lean_object* v_m_263_, lean_object* v_00_u03b1_264_, lean_object* v_inst_265_, lean_object* v_inst_266_, lean_object* v_e_267_, lean_object* v_failK_268_, lean_object* v_k_269_){
_start:
{
if (lean_ptr_tag(v_e_267_) == 4)
{
lean_object* v_toBind_270_; lean_object* v_declName_271_; lean_object* v_us_272_; lean_object* v_getEnv_273_; lean_object* v___f_274_; lean_object* v___x_275_; 
v_toBind_270_ = lean_ctor_get(v_inst_265_, 1);
lean_inc(v_toBind_270_);
lean_dec_ref(v_inst_265_);
v_declName_271_ = lean_ctor_get(v_e_267_, 0);
lean_inc(v_declName_271_);
v_us_272_ = lean_ctor_get(v_e_267_, 1);
lean_inc(v_us_272_);
lean_dec_ref_known(v_e_267_, 2);
v_getEnv_273_ = lean_ctor_get(v_inst_266_, 0);
lean_inc(v_getEnv_273_);
lean_dec_ref(v_inst_266_);
v___f_274_ = lean_alloc_closure((void*)(l_Lean_matchConst___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_274_, 0, v_declName_271_);
lean_closure_set(v___f_274_, 1, v_failK_268_);
lean_closure_set(v___f_274_, 2, v_k_269_);
lean_closure_set(v___f_274_, 3, v_us_272_);
v___x_275_ = lean_apply_4(v_toBind_270_, lean_box(0), lean_box(0), v_getEnv_273_, v___f_274_);
return v___x_275_;
}
else
{
lean_object* v___x_276_; lean_object* v___x_277_; 
lean_dec(v_k_269_);
lean_dec_ref(v_e_267_);
lean_dec_ref(v_inst_266_);
lean_dec_ref(v_inst_265_);
v___x_276_ = lean_box(0);
v___x_277_ = lean_apply_1(v_failK_268_, v___x_276_);
return v___x_277_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_matchConstInduct___redArg___lam__0(lean_object* v_declName_278_, lean_object* v_failK_279_, lean_object* v_k_280_, lean_object* v_us_281_, lean_object* v_____do__lift_282_){
_start:
{
uint8_t v___x_283_; lean_object* v___x_284_; 
v___x_283_ = 0;
v___x_284_ = l_Lean_Environment_find_x3f(v_____do__lift_282_, v_declName_278_, v___x_283_);
if (!lean_is_scalar(v___x_284_))
{
lean_object* v_val_287_; 
v_val_287_ = lean_ctor_get(v___x_284_, 0);
lean_inc(v_val_287_);
lean_dec_ref_known(v___x_284_, 1);
if (lean_obj_tag(v_val_287_) == 5)
{
lean_object* v_val_288_; lean_object* v___x_289_; 
lean_dec(v_failK_279_);
v_val_288_ = lean_ctor_get(v_val_287_, 0);
lean_inc_ref(v_val_288_);
lean_dec_ref_known(v_val_287_, 1);
v___x_289_ = lean_apply_2(v_k_280_, v_val_288_, v_us_281_);
return v___x_289_;
}
else
{
lean_object* v___x_290_; lean_object* v___x_291_; 
lean_dec(v_val_287_);
lean_dec(v_us_281_);
lean_dec(v_k_280_);
v___x_290_ = lean_box(0);
v___x_291_ = lean_apply_1(v_failK_279_, v___x_290_);
return v___x_291_;
}
}
else
{
lean_object* v___x_285_; lean_object* v___x_286_; 
lean_dec(v_us_281_);
lean_dec(v_k_280_);
v___x_285_ = lean_box(0);
v___x_286_ = lean_apply_1(v_failK_279_, v___x_285_);
return v___x_286_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_matchConstInduct___redArg___lam__0___boxed(lean_object* v_declName_292_, lean_object* v_failK_293_, lean_object* v_k_294_, lean_object* v_us_295_, lean_object* v_____do__lift_296_){
_start:
{
lean_object* v_res_297_; 
v_res_297_ = l_Lean_matchConstInduct___redArg___lam__0(v_declName_292_, v_failK_293_, v_k_294_, v_us_295_, v_____do__lift_296_);
lean_dec_ref(v_____do__lift_296_);
lean_dec(v_declName_292_);
return v_res_297_;
}
}
LEAN_EXPORT lean_object* l_Lean_matchConstInduct___redArg(lean_object* v_inst_298_, lean_object* v_inst_299_, lean_object* v_e_300_, lean_object* v_failK_301_, lean_object* v_k_302_){
_start:
{
if (lean_ptr_tag(v_e_300_) == 4)
{
lean_object* v_toBind_303_; lean_object* v_declName_304_; lean_object* v_us_305_; lean_object* v_getEnv_306_; lean_object* v___f_307_; lean_object* v___x_308_; 
v_toBind_303_ = lean_ctor_get(v_inst_298_, 1);
lean_inc(v_toBind_303_);
lean_dec_ref(v_inst_298_);
v_declName_304_ = lean_ctor_get(v_e_300_, 0);
lean_inc(v_declName_304_);
v_us_305_ = lean_ctor_get(v_e_300_, 1);
lean_inc(v_us_305_);
lean_dec_ref_known(v_e_300_, 2);
v_getEnv_306_ = lean_ctor_get(v_inst_299_, 0);
lean_inc(v_getEnv_306_);
lean_dec_ref(v_inst_299_);
v___f_307_ = lean_alloc_closure((void*)(l_Lean_matchConstInduct___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_307_, 0, v_declName_304_);
lean_closure_set(v___f_307_, 1, v_failK_301_);
lean_closure_set(v___f_307_, 2, v_k_302_);
lean_closure_set(v___f_307_, 3, v_us_305_);
v___x_308_ = lean_apply_4(v_toBind_303_, lean_box(0), lean_box(0), v_getEnv_306_, v___f_307_);
return v___x_308_;
}
else
{
lean_object* v___x_309_; lean_object* v___x_310_; 
lean_dec(v_k_302_);
lean_dec_ref(v_e_300_);
lean_dec_ref(v_inst_299_);
lean_dec_ref(v_inst_298_);
v___x_309_ = lean_box(0);
v___x_310_ = lean_apply_1(v_failK_301_, v___x_309_);
return v___x_310_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_matchConstInduct(lean_object* v_m_311_, lean_object* v_00_u03b1_312_, lean_object* v_inst_313_, lean_object* v_inst_314_, lean_object* v_e_315_, lean_object* v_failK_316_, lean_object* v_k_317_){
_start:
{
if (lean_ptr_tag(v_e_315_) == 4)
{
lean_object* v_toBind_318_; lean_object* v_declName_319_; lean_object* v_us_320_; lean_object* v_getEnv_321_; lean_object* v___f_322_; lean_object* v___x_323_; 
v_toBind_318_ = lean_ctor_get(v_inst_313_, 1);
lean_inc(v_toBind_318_);
lean_dec_ref(v_inst_313_);
v_declName_319_ = lean_ctor_get(v_e_315_, 0);
lean_inc(v_declName_319_);
v_us_320_ = lean_ctor_get(v_e_315_, 1);
lean_inc(v_us_320_);
lean_dec_ref_known(v_e_315_, 2);
v_getEnv_321_ = lean_ctor_get(v_inst_314_, 0);
lean_inc(v_getEnv_321_);
lean_dec_ref(v_inst_314_);
v___f_322_ = lean_alloc_closure((void*)(l_Lean_matchConstInduct___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_322_, 0, v_declName_319_);
lean_closure_set(v___f_322_, 1, v_failK_316_);
lean_closure_set(v___f_322_, 2, v_k_317_);
lean_closure_set(v___f_322_, 3, v_us_320_);
v___x_323_ = lean_apply_4(v_toBind_318_, lean_box(0), lean_box(0), v_getEnv_321_, v___f_322_);
return v___x_323_;
}
else
{
lean_object* v___x_324_; lean_object* v___x_325_; 
lean_dec(v_k_317_);
lean_dec_ref(v_e_315_);
lean_dec_ref(v_inst_314_);
lean_dec_ref(v_inst_313_);
v___x_324_ = lean_box(0);
v___x_325_ = lean_apply_1(v_failK_316_, v___x_324_);
return v___x_325_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_matchConstCtor___redArg___lam__0(lean_object* v_declName_326_, lean_object* v_failK_327_, lean_object* v_k_328_, lean_object* v_us_329_, lean_object* v_____do__lift_330_){
_start:
{
uint8_t v___x_331_; lean_object* v___x_332_; 
v___x_331_ = 0;
v___x_332_ = l_Lean_Environment_find_x3f(v_____do__lift_330_, v_declName_326_, v___x_331_);
if (!lean_is_scalar(v___x_332_))
{
lean_object* v_val_335_; 
v_val_335_ = lean_ctor_get(v___x_332_, 0);
lean_inc(v_val_335_);
lean_dec_ref_known(v___x_332_, 1);
if (lean_obj_tag(v_val_335_) == 6)
{
lean_object* v_val_336_; lean_object* v___x_337_; 
lean_dec(v_failK_327_);
v_val_336_ = lean_ctor_get(v_val_335_, 0);
lean_inc_ref(v_val_336_);
lean_dec_ref_known(v_val_335_, 1);
v___x_337_ = lean_apply_2(v_k_328_, v_val_336_, v_us_329_);
return v___x_337_;
}
else
{
lean_object* v___x_338_; lean_object* v___x_339_; 
lean_dec(v_val_335_);
lean_dec(v_us_329_);
lean_dec(v_k_328_);
v___x_338_ = lean_box(0);
v___x_339_ = lean_apply_1(v_failK_327_, v___x_338_);
return v___x_339_;
}
}
else
{
lean_object* v___x_333_; lean_object* v___x_334_; 
lean_dec(v_us_329_);
lean_dec(v_k_328_);
v___x_333_ = lean_box(0);
v___x_334_ = lean_apply_1(v_failK_327_, v___x_333_);
return v___x_334_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_matchConstCtor___redArg___lam__0___boxed(lean_object* v_declName_340_, lean_object* v_failK_341_, lean_object* v_k_342_, lean_object* v_us_343_, lean_object* v_____do__lift_344_){
_start:
{
lean_object* v_res_345_; 
v_res_345_ = l_Lean_matchConstCtor___redArg___lam__0(v_declName_340_, v_failK_341_, v_k_342_, v_us_343_, v_____do__lift_344_);
lean_dec_ref(v_____do__lift_344_);
lean_dec(v_declName_340_);
return v_res_345_;
}
}
LEAN_EXPORT lean_object* l_Lean_matchConstCtor___redArg(lean_object* v_inst_346_, lean_object* v_inst_347_, lean_object* v_e_348_, lean_object* v_failK_349_, lean_object* v_k_350_){
_start:
{
if (lean_ptr_tag(v_e_348_) == 4)
{
lean_object* v_toBind_351_; lean_object* v_declName_352_; lean_object* v_us_353_; lean_object* v_getEnv_354_; lean_object* v___f_355_; lean_object* v___x_356_; 
v_toBind_351_ = lean_ctor_get(v_inst_346_, 1);
lean_inc(v_toBind_351_);
lean_dec_ref(v_inst_346_);
v_declName_352_ = lean_ctor_get(v_e_348_, 0);
lean_inc(v_declName_352_);
v_us_353_ = lean_ctor_get(v_e_348_, 1);
lean_inc(v_us_353_);
lean_dec_ref_known(v_e_348_, 2);
v_getEnv_354_ = lean_ctor_get(v_inst_347_, 0);
lean_inc(v_getEnv_354_);
lean_dec_ref(v_inst_347_);
v___f_355_ = lean_alloc_closure((void*)(l_Lean_matchConstCtor___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_355_, 0, v_declName_352_);
lean_closure_set(v___f_355_, 1, v_failK_349_);
lean_closure_set(v___f_355_, 2, v_k_350_);
lean_closure_set(v___f_355_, 3, v_us_353_);
v___x_356_ = lean_apply_4(v_toBind_351_, lean_box(0), lean_box(0), v_getEnv_354_, v___f_355_);
return v___x_356_;
}
else
{
lean_object* v___x_357_; lean_object* v___x_358_; 
lean_dec(v_k_350_);
lean_dec_ref(v_e_348_);
lean_dec_ref(v_inst_347_);
lean_dec_ref(v_inst_346_);
v___x_357_ = lean_box(0);
v___x_358_ = lean_apply_1(v_failK_349_, v___x_357_);
return v___x_358_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_matchConstCtor(lean_object* v_m_359_, lean_object* v_00_u03b1_360_, lean_object* v_inst_361_, lean_object* v_inst_362_, lean_object* v_e_363_, lean_object* v_failK_364_, lean_object* v_k_365_){
_start:
{
if (lean_ptr_tag(v_e_363_) == 4)
{
lean_object* v_toBind_366_; lean_object* v_declName_367_; lean_object* v_us_368_; lean_object* v_getEnv_369_; lean_object* v___f_370_; lean_object* v___x_371_; 
v_toBind_366_ = lean_ctor_get(v_inst_361_, 1);
lean_inc(v_toBind_366_);
lean_dec_ref(v_inst_361_);
v_declName_367_ = lean_ctor_get(v_e_363_, 0);
lean_inc(v_declName_367_);
v_us_368_ = lean_ctor_get(v_e_363_, 1);
lean_inc(v_us_368_);
lean_dec_ref_known(v_e_363_, 2);
v_getEnv_369_ = lean_ctor_get(v_inst_362_, 0);
lean_inc(v_getEnv_369_);
lean_dec_ref(v_inst_362_);
v___f_370_ = lean_alloc_closure((void*)(l_Lean_matchConstCtor___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_370_, 0, v_declName_367_);
lean_closure_set(v___f_370_, 1, v_failK_364_);
lean_closure_set(v___f_370_, 2, v_k_365_);
lean_closure_set(v___f_370_, 3, v_us_368_);
v___x_371_ = lean_apply_4(v_toBind_366_, lean_box(0), lean_box(0), v_getEnv_369_, v___f_370_);
return v___x_371_;
}
else
{
lean_object* v___x_372_; lean_object* v___x_373_; 
lean_dec(v_k_365_);
lean_dec_ref(v_e_363_);
lean_dec_ref(v_inst_362_);
lean_dec_ref(v_inst_361_);
v___x_372_ = lean_box(0);
v___x_373_ = lean_apply_1(v_failK_364_, v___x_372_);
return v___x_373_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_matchConstRec___redArg___lam__0(lean_object* v_declName_374_, lean_object* v_failK_375_, lean_object* v_k_376_, lean_object* v_us_377_, lean_object* v_____do__lift_378_){
_start:
{
uint8_t v___x_379_; lean_object* v___x_380_; 
v___x_379_ = 0;
v___x_380_ = l_Lean_Environment_find_x3f(v_____do__lift_378_, v_declName_374_, v___x_379_);
if (!lean_is_scalar(v___x_380_))
{
lean_object* v_val_383_; 
v_val_383_ = lean_ctor_get(v___x_380_, 0);
lean_inc(v_val_383_);
lean_dec_ref_known(v___x_380_, 1);
if (lean_obj_tag(v_val_383_) == 7)
{
lean_object* v_val_384_; lean_object* v___x_385_; 
lean_dec(v_failK_375_);
v_val_384_ = lean_ctor_get(v_val_383_, 0);
lean_inc_ref(v_val_384_);
lean_dec_ref_known(v_val_383_, 1);
v___x_385_ = lean_apply_2(v_k_376_, v_val_384_, v_us_377_);
return v___x_385_;
}
else
{
lean_object* v___x_386_; lean_object* v___x_387_; 
lean_dec(v_val_383_);
lean_dec(v_us_377_);
lean_dec(v_k_376_);
v___x_386_ = lean_box(0);
v___x_387_ = lean_apply_1(v_failK_375_, v___x_386_);
return v___x_387_;
}
}
else
{
lean_object* v___x_381_; lean_object* v___x_382_; 
lean_dec(v_us_377_);
lean_dec(v_k_376_);
v___x_381_ = lean_box(0);
v___x_382_ = lean_apply_1(v_failK_375_, v___x_381_);
return v___x_382_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_matchConstRec___redArg___lam__0___boxed(lean_object* v_declName_388_, lean_object* v_failK_389_, lean_object* v_k_390_, lean_object* v_us_391_, lean_object* v_____do__lift_392_){
_start:
{
lean_object* v_res_393_; 
v_res_393_ = l_Lean_matchConstRec___redArg___lam__0(v_declName_388_, v_failK_389_, v_k_390_, v_us_391_, v_____do__lift_392_);
lean_dec_ref(v_____do__lift_392_);
lean_dec(v_declName_388_);
return v_res_393_;
}
}
LEAN_EXPORT lean_object* l_Lean_matchConstRec___redArg(lean_object* v_inst_394_, lean_object* v_inst_395_, lean_object* v_e_396_, lean_object* v_failK_397_, lean_object* v_k_398_){
_start:
{
if (lean_ptr_tag(v_e_396_) == 4)
{
lean_object* v_toBind_399_; lean_object* v_declName_400_; lean_object* v_us_401_; lean_object* v_getEnv_402_; lean_object* v___f_403_; lean_object* v___x_404_; 
v_toBind_399_ = lean_ctor_get(v_inst_394_, 1);
lean_inc(v_toBind_399_);
lean_dec_ref(v_inst_394_);
v_declName_400_ = lean_ctor_get(v_e_396_, 0);
lean_inc(v_declName_400_);
v_us_401_ = lean_ctor_get(v_e_396_, 1);
lean_inc(v_us_401_);
lean_dec_ref_known(v_e_396_, 2);
v_getEnv_402_ = lean_ctor_get(v_inst_395_, 0);
lean_inc(v_getEnv_402_);
lean_dec_ref(v_inst_395_);
v___f_403_ = lean_alloc_closure((void*)(l_Lean_matchConstRec___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_403_, 0, v_declName_400_);
lean_closure_set(v___f_403_, 1, v_failK_397_);
lean_closure_set(v___f_403_, 2, v_k_398_);
lean_closure_set(v___f_403_, 3, v_us_401_);
v___x_404_ = lean_apply_4(v_toBind_399_, lean_box(0), lean_box(0), v_getEnv_402_, v___f_403_);
return v___x_404_;
}
else
{
lean_object* v___x_405_; lean_object* v___x_406_; 
lean_dec(v_k_398_);
lean_dec_ref(v_e_396_);
lean_dec_ref(v_inst_395_);
lean_dec_ref(v_inst_394_);
v___x_405_ = lean_box(0);
v___x_406_ = lean_apply_1(v_failK_397_, v___x_405_);
return v___x_406_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_matchConstRec(lean_object* v_m_407_, lean_object* v_00_u03b1_408_, lean_object* v_inst_409_, lean_object* v_inst_410_, lean_object* v_e_411_, lean_object* v_failK_412_, lean_object* v_k_413_){
_start:
{
if (lean_ptr_tag(v_e_411_) == 4)
{
lean_object* v_toBind_414_; lean_object* v_declName_415_; lean_object* v_us_416_; lean_object* v_getEnv_417_; lean_object* v___f_418_; lean_object* v___x_419_; 
v_toBind_414_ = lean_ctor_get(v_inst_409_, 1);
lean_inc(v_toBind_414_);
lean_dec_ref(v_inst_409_);
v_declName_415_ = lean_ctor_get(v_e_411_, 0);
lean_inc(v_declName_415_);
v_us_416_ = lean_ctor_get(v_e_411_, 1);
lean_inc(v_us_416_);
lean_dec_ref_known(v_e_411_, 2);
v_getEnv_417_ = lean_ctor_get(v_inst_410_, 0);
lean_inc(v_getEnv_417_);
lean_dec_ref(v_inst_410_);
v___f_418_ = lean_alloc_closure((void*)(l_Lean_matchConstRec___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_418_, 0, v_declName_415_);
lean_closure_set(v___f_418_, 1, v_failK_412_);
lean_closure_set(v___f_418_, 2, v_k_413_);
lean_closure_set(v___f_418_, 3, v_us_416_);
v___x_419_ = lean_apply_4(v_toBind_414_, lean_box(0), lean_box(0), v_getEnv_417_, v___f_418_);
return v___x_419_;
}
else
{
lean_object* v___x_420_; lean_object* v___x_421_; 
lean_dec(v_k_413_);
lean_dec_ref(v_e_411_);
lean_dec_ref(v_inst_410_);
lean_dec_ref(v_inst_409_);
v___x_420_ = lean_box(0);
v___x_421_ = lean_apply_1(v_failK_412_, v___x_420_);
return v___x_421_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_hasConst___redArg___lam__0(lean_object* v_constName_422_, uint8_t v_skipRealize_423_, lean_object* v_toPure_424_, lean_object* v_____do__lift_425_){
_start:
{
uint8_t v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; 
v___x_426_ = l_Lean_Environment_contains(v_____do__lift_425_, v_constName_422_, v_skipRealize_423_);
v___x_427_ = lean_box(v___x_426_);
v___x_428_ = lean_apply_2(v_toPure_424_, lean_box(0), v___x_427_);
return v___x_428_;
}
}
LEAN_EXPORT lean_object* l_Lean_hasConst___redArg___lam__0___boxed(lean_object* v_constName_429_, lean_object* v_skipRealize_430_, lean_object* v_toPure_431_, lean_object* v_____do__lift_432_){
_start:
{
uint8_t v_skipRealize_boxed_433_; lean_object* v_res_434_; 
v_skipRealize_boxed_433_ = lean_unbox(v_skipRealize_430_);
v_res_434_ = l_Lean_hasConst___redArg___lam__0(v_constName_429_, v_skipRealize_boxed_433_, v_toPure_431_, v_____do__lift_432_);
lean_dec_ref(v_____do__lift_432_);
lean_dec(v_constName_429_);
return v_res_434_;
}
}
LEAN_EXPORT lean_object* l_Lean_hasConst___redArg(lean_object* v_inst_435_, lean_object* v_inst_436_, lean_object* v_constName_437_, uint8_t v_skipRealize_438_){
_start:
{
lean_object* v_toApplicative_439_; lean_object* v_toBind_440_; lean_object* v_getEnv_441_; lean_object* v_toPure_442_; lean_object* v___x_443_; lean_object* v___f_444_; lean_object* v___x_445_; 
v_toApplicative_439_ = lean_ctor_get(v_inst_435_, 0);
lean_inc_ref(v_toApplicative_439_);
v_toBind_440_ = lean_ctor_get(v_inst_435_, 1);
lean_inc(v_toBind_440_);
lean_dec_ref(v_inst_435_);
v_getEnv_441_ = lean_ctor_get(v_inst_436_, 0);
lean_inc(v_getEnv_441_);
lean_dec_ref(v_inst_436_);
v_toPure_442_ = lean_ctor_get(v_toApplicative_439_, 1);
lean_inc(v_toPure_442_);
lean_dec_ref(v_toApplicative_439_);
v___x_443_ = lean_box(v_skipRealize_438_);
v___f_444_ = lean_alloc_closure((void*)(l_Lean_hasConst___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_444_, 0, v_constName_437_);
lean_closure_set(v___f_444_, 1, v___x_443_);
lean_closure_set(v___f_444_, 2, v_toPure_442_);
v___x_445_ = lean_apply_4(v_toBind_440_, lean_box(0), lean_box(0), v_getEnv_441_, v___f_444_);
return v___x_445_;
}
}
LEAN_EXPORT lean_object* l_Lean_hasConst___redArg___boxed(lean_object* v_inst_446_, lean_object* v_inst_447_, lean_object* v_constName_448_, lean_object* v_skipRealize_449_){
_start:
{
uint8_t v_skipRealize_boxed_450_; lean_object* v_res_451_; 
v_skipRealize_boxed_450_ = lean_unbox(v_skipRealize_449_);
v_res_451_ = l_Lean_hasConst___redArg(v_inst_446_, v_inst_447_, v_constName_448_, v_skipRealize_boxed_450_);
return v_res_451_;
}
}
LEAN_EXPORT lean_object* l_Lean_hasConst(lean_object* v_m_452_, lean_object* v_inst_453_, lean_object* v_inst_454_, lean_object* v_constName_455_, uint8_t v_skipRealize_456_){
_start:
{
lean_object* v___x_457_; 
v___x_457_ = l_Lean_hasConst___redArg(v_inst_453_, v_inst_454_, v_constName_455_, v_skipRealize_456_);
return v___x_457_;
}
}
LEAN_EXPORT lean_object* l_Lean_hasConst___boxed(lean_object* v_m_458_, lean_object* v_inst_459_, lean_object* v_inst_460_, lean_object* v_constName_461_, lean_object* v_skipRealize_462_){
_start:
{
uint8_t v_skipRealize_boxed_463_; lean_object* v_res_464_; 
v_skipRealize_boxed_463_ = lean_unbox(v_skipRealize_462_);
v_res_464_ = l_Lean_hasConst(v_m_458_, v_inst_459_, v_inst_460_, v_constName_461_, v_skipRealize_boxed_463_);
return v_res_464_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___redArg___lam__0(lean_object* v_constName_465_, lean_object* v_inst_466_, lean_object* v_inst_467_, lean_object* v_inst_468_, lean_object* v_toPure_469_, lean_object* v_____do__lift_470_){
_start:
{
uint8_t v___x_471_; lean_object* v___x_472_; 
v___x_471_ = 0;
v___x_472_ = l_Lean_Environment_find_x3f(v_____do__lift_470_, v_constName_465_, v___x_471_);
if (!lean_is_scalar(v___x_472_))
{
lean_object* v_val_474_; lean_object* v___x_475_; 
lean_dec_ref(v_inst_468_);
lean_dec_ref(v_inst_467_);
lean_dec_ref(v_inst_466_);
lean_dec(v_constName_465_);
v_val_474_ = lean_ctor_get(v___x_472_, 0);
lean_inc(v_val_474_);
lean_dec_ref_known(v___x_472_, 1);
v___x_475_ = lean_apply_2(v_toPure_469_, lean_box(0), v_val_474_);
return v___x_475_;
}
else
{
lean_object* v___x_473_; 
lean_dec(v_toPure_469_);
v___x_473_ = l_Lean_throwUnknownConstant___redArg(v_inst_466_, v_inst_467_, v_inst_468_, v_constName_465_);
return v___x_473_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___redArg___lam__0___boxed(lean_object* v_constName_476_, lean_object* v_inst_477_, lean_object* v_inst_478_, lean_object* v_inst_479_, lean_object* v_toPure_480_, lean_object* v_____do__lift_481_){
_start:
{
lean_object* v_res_482_; 
v_res_482_ = l_Lean_getConstInfo___redArg___lam__0(v_constName_476_, v_inst_477_, v_inst_478_, v_inst_479_, v_toPure_480_, v_____do__lift_481_);
lean_dec_ref(v_____do__lift_481_);
return v_res_482_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___redArg(lean_object* v_inst_483_, lean_object* v_inst_484_, lean_object* v_inst_485_, lean_object* v_constName_486_){
_start:
{
lean_object* v_toApplicative_487_; lean_object* v_toBind_488_; lean_object* v_getEnv_489_; lean_object* v_toPure_490_; lean_object* v___f_491_; lean_object* v___x_492_; 
v_toApplicative_487_ = lean_ctor_get(v_inst_483_, 0);
v_toBind_488_ = lean_ctor_get(v_inst_483_, 1);
lean_inc(v_toBind_488_);
v_getEnv_489_ = lean_ctor_get(v_inst_484_, 0);
lean_inc(v_getEnv_489_);
v_toPure_490_ = lean_ctor_get(v_toApplicative_487_, 1);
lean_inc(v_toPure_490_);
v___f_491_ = lean_alloc_closure((void*)(l_Lean_getConstInfo___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_491_, 0, v_constName_486_);
lean_closure_set(v___f_491_, 1, v_inst_483_);
lean_closure_set(v___f_491_, 2, v_inst_484_);
lean_closure_set(v___f_491_, 3, v_inst_485_);
lean_closure_set(v___f_491_, 4, v_toPure_490_);
v___x_492_ = lean_apply_4(v_toBind_488_, lean_box(0), lean_box(0), v_getEnv_489_, v___f_491_);
return v___x_492_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo(lean_object* v_m_493_, lean_object* v_inst_494_, lean_object* v_inst_495_, lean_object* v_inst_496_, lean_object* v_constName_497_){
_start:
{
lean_object* v___x_498_; 
v___x_498_ = l_Lean_getConstInfo___redArg(v_inst_494_, v_inst_495_, v_inst_496_, v_constName_497_);
return v___x_498_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstVal___redArg___lam__0(lean_object* v_constName_499_, lean_object* v_inst_500_, lean_object* v_inst_501_, lean_object* v_inst_502_, lean_object* v_toPure_503_, lean_object* v_____do__lift_504_){
_start:
{
uint8_t v___x_505_; lean_object* v___x_506_; 
v___x_505_ = 0;
v___x_506_ = l_Lean_Environment_findConstVal_x3f(v_____do__lift_504_, v_constName_499_, v___x_505_);
if (!lean_is_scalar(v___x_506_))
{
lean_object* v_val_508_; lean_object* v___x_509_; 
lean_dec_ref(v_inst_502_);
lean_dec_ref(v_inst_501_);
lean_dec_ref(v_inst_500_);
lean_dec(v_constName_499_);
v_val_508_ = lean_ctor_get(v___x_506_, 0);
lean_inc(v_val_508_);
lean_dec_ref_known(v___x_506_, 1);
v___x_509_ = lean_apply_2(v_toPure_503_, lean_box(0), v_val_508_);
return v___x_509_;
}
else
{
lean_object* v___x_507_; 
lean_dec(v_toPure_503_);
v___x_507_ = l_Lean_throwUnknownConstant___redArg(v_inst_500_, v_inst_501_, v_inst_502_, v_constName_499_);
return v___x_507_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstVal___redArg___lam__0___boxed(lean_object* v_constName_510_, lean_object* v_inst_511_, lean_object* v_inst_512_, lean_object* v_inst_513_, lean_object* v_toPure_514_, lean_object* v_____do__lift_515_){
_start:
{
lean_object* v_res_516_; 
v_res_516_ = l_Lean_getConstVal___redArg___lam__0(v_constName_510_, v_inst_511_, v_inst_512_, v_inst_513_, v_toPure_514_, v_____do__lift_515_);
lean_dec_ref(v_____do__lift_515_);
return v_res_516_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstVal___redArg(lean_object* v_inst_517_, lean_object* v_inst_518_, lean_object* v_inst_519_, lean_object* v_constName_520_){
_start:
{
lean_object* v_toApplicative_521_; lean_object* v_toBind_522_; lean_object* v_getEnv_523_; lean_object* v_toPure_524_; lean_object* v___f_525_; lean_object* v___x_526_; 
v_toApplicative_521_ = lean_ctor_get(v_inst_517_, 0);
v_toBind_522_ = lean_ctor_get(v_inst_517_, 1);
lean_inc(v_toBind_522_);
v_getEnv_523_ = lean_ctor_get(v_inst_518_, 0);
lean_inc(v_getEnv_523_);
v_toPure_524_ = lean_ctor_get(v_toApplicative_521_, 1);
lean_inc(v_toPure_524_);
v___f_525_ = lean_alloc_closure((void*)(l_Lean_getConstVal___redArg___lam__0___boxed), 6, 5);
lean_closure_set(v___f_525_, 0, v_constName_520_);
lean_closure_set(v___f_525_, 1, v_inst_517_);
lean_closure_set(v___f_525_, 2, v_inst_518_);
lean_closure_set(v___f_525_, 3, v_inst_519_);
lean_closure_set(v___f_525_, 4, v_toPure_524_);
v___x_526_ = lean_apply_4(v_toBind_522_, lean_box(0), lean_box(0), v_getEnv_523_, v___f_525_);
return v___x_526_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstVal(lean_object* v_m_527_, lean_object* v_inst_528_, lean_object* v_inst_529_, lean_object* v_inst_530_, lean_object* v_constName_531_){
_start:
{
lean_object* v___x_532_; 
v___x_532_ = l_Lean_getConstVal___redArg(v_inst_528_, v_inst_529_, v_inst_530_, v_constName_531_);
return v___x_532_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAsyncConstInfo___redArg___lam__0(lean_object* v_constName_533_, uint8_t v_skipRealize_534_, lean_object* v_inst_535_, lean_object* v_inst_536_, lean_object* v_inst_537_, lean_object* v_toPure_538_, lean_object* v_____do__lift_539_){
_start:
{
lean_object* v___x_540_; 
v___x_540_ = l_Lean_Environment_findAsync_x3f(v_____do__lift_539_, v_constName_533_, v_skipRealize_534_);
if (!lean_is_scalar(v___x_540_))
{
lean_object* v_val_542_; lean_object* v___x_543_; 
lean_dec_ref(v_inst_537_);
lean_dec_ref(v_inst_536_);
lean_dec_ref(v_inst_535_);
lean_dec(v_constName_533_);
v_val_542_ = lean_ctor_get(v___x_540_, 0);
lean_inc(v_val_542_);
lean_dec_ref_known(v___x_540_, 1);
v___x_543_ = lean_apply_2(v_toPure_538_, lean_box(0), v_val_542_);
return v___x_543_;
}
else
{
lean_object* v___x_541_; 
lean_dec(v_toPure_538_);
v___x_541_ = l_Lean_throwUnknownConstant___redArg(v_inst_535_, v_inst_536_, v_inst_537_, v_constName_533_);
return v___x_541_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getAsyncConstInfo___redArg___lam__0___boxed(lean_object* v_constName_544_, lean_object* v_skipRealize_545_, lean_object* v_inst_546_, lean_object* v_inst_547_, lean_object* v_inst_548_, lean_object* v_toPure_549_, lean_object* v_____do__lift_550_){
_start:
{
uint8_t v_skipRealize_boxed_551_; lean_object* v_res_552_; 
v_skipRealize_boxed_551_ = lean_unbox(v_skipRealize_545_);
v_res_552_ = l_Lean_getAsyncConstInfo___redArg___lam__0(v_constName_544_, v_skipRealize_boxed_551_, v_inst_546_, v_inst_547_, v_inst_548_, v_toPure_549_, v_____do__lift_550_);
lean_dec_ref(v_____do__lift_550_);
return v_res_552_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAsyncConstInfo___redArg(lean_object* v_inst_553_, lean_object* v_inst_554_, lean_object* v_inst_555_, lean_object* v_constName_556_, uint8_t v_skipRealize_557_){
_start:
{
lean_object* v_toApplicative_558_; lean_object* v_toBind_559_; lean_object* v_getEnv_560_; lean_object* v_toPure_561_; lean_object* v___x_562_; lean_object* v___f_563_; lean_object* v___x_564_; 
v_toApplicative_558_ = lean_ctor_get(v_inst_553_, 0);
v_toBind_559_ = lean_ctor_get(v_inst_553_, 1);
lean_inc(v_toBind_559_);
v_getEnv_560_ = lean_ctor_get(v_inst_554_, 0);
lean_inc(v_getEnv_560_);
v_toPure_561_ = lean_ctor_get(v_toApplicative_558_, 1);
lean_inc(v_toPure_561_);
v___x_562_ = lean_box(v_skipRealize_557_);
v___f_563_ = lean_alloc_closure((void*)(l_Lean_getAsyncConstInfo___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_563_, 0, v_constName_556_);
lean_closure_set(v___f_563_, 1, v___x_562_);
lean_closure_set(v___f_563_, 2, v_inst_553_);
lean_closure_set(v___f_563_, 3, v_inst_554_);
lean_closure_set(v___f_563_, 4, v_inst_555_);
lean_closure_set(v___f_563_, 5, v_toPure_561_);
v___x_564_ = lean_apply_4(v_toBind_559_, lean_box(0), lean_box(0), v_getEnv_560_, v___f_563_);
return v___x_564_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAsyncConstInfo___redArg___boxed(lean_object* v_inst_565_, lean_object* v_inst_566_, lean_object* v_inst_567_, lean_object* v_constName_568_, lean_object* v_skipRealize_569_){
_start:
{
uint8_t v_skipRealize_boxed_570_; lean_object* v_res_571_; 
v_skipRealize_boxed_570_ = lean_unbox(v_skipRealize_569_);
v_res_571_ = l_Lean_getAsyncConstInfo___redArg(v_inst_565_, v_inst_566_, v_inst_567_, v_constName_568_, v_skipRealize_boxed_570_);
return v_res_571_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAsyncConstInfo(lean_object* v_m_572_, lean_object* v_inst_573_, lean_object* v_inst_574_, lean_object* v_inst_575_, lean_object* v_constName_576_, uint8_t v_skipRealize_577_){
_start:
{
lean_object* v___x_578_; 
v___x_578_ = l_Lean_getAsyncConstInfo___redArg(v_inst_573_, v_inst_574_, v_inst_575_, v_constName_576_, v_skipRealize_577_);
return v___x_578_;
}
}
LEAN_EXPORT lean_object* l_Lean_getAsyncConstInfo___boxed(lean_object* v_m_579_, lean_object* v_inst_580_, lean_object* v_inst_581_, lean_object* v_inst_582_, lean_object* v_constName_583_, lean_object* v_skipRealize_584_){
_start:
{
uint8_t v_skipRealize_boxed_585_; lean_object* v_res_586_; 
v_skipRealize_boxed_585_ = lean_unbox(v_skipRealize_584_);
v_res_586_ = l_Lean_getAsyncConstInfo(v_m_579_, v_inst_580_, v_inst_581_, v_inst_582_, v_constName_583_, v_skipRealize_boxed_585_);
return v_res_586_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_isInductiveCore_x3f_spec__0(lean_object* v_msg_587_){
_start:
{
lean_object* v___x_588_; lean_object* v___x_589_; 
v___x_588_ = lean_box(0);
v___x_589_ = lean_panic_fn_borrowed(v___x_588_, v_msg_587_);
return v___x_589_;
}
}
static lean_object* _init_l_Lean_isInductiveCore_x3f___closed__3(void){
_start:
{
lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; 
v___x_593_ = ((lean_object*)(l_Lean_isInductiveCore_x3f___closed__2));
v___x_594_ = lean_unsigned_to_nat(11u);
v___x_595_ = lean_unsigned_to_nat(105u);
v___x_596_ = ((lean_object*)(l_Lean_isInductiveCore_x3f___closed__1));
v___x_597_ = ((lean_object*)(l_Lean_isInductiveCore_x3f___closed__0));
v___x_598_ = l_mkPanicMessageWithDecl(v___x_597_, v___x_596_, v___x_595_, v___x_594_, v___x_593_);
return v___x_598_;
}
}
LEAN_EXPORT lean_object* l_Lean_isInductiveCore_x3f(lean_object* v_env_599_, lean_object* v_declName_600_){
_start:
{
uint8_t v___x_601_; lean_object* v___x_602_; 
v___x_601_ = 0;
v___x_602_ = l_Lean_Environment_findAsync_x3f(v_env_599_, v_declName_600_, v___x_601_);
if (lean_obj_tag(v___x_602_) == 1)
{
lean_object* v_val_603_; lean_object* v___x_605_; uint8_t v_isShared_606_; uint8_t v_isSharedCheck_616_; 
v_val_603_ = lean_ctor_get(v___x_602_, 0);
v_isSharedCheck_616_ = !lean_is_exclusive(v___x_602_);
if (v_isSharedCheck_616_ == 0)
{
v___x_605_ = v___x_602_;
v_isShared_606_ = v_isSharedCheck_616_;
goto v_resetjp_604_;
}
else
{
lean_inc(v_val_603_);
lean_dec(v___x_602_);
v___x_605_ = lean_box(0);
v_isShared_606_ = v_isSharedCheck_616_;
goto v_resetjp_604_;
}
v_resetjp_604_:
{
uint8_t v_kind_607_; 
v_kind_607_ = lean_ctor_get_uint8(v_val_603_, sizeof(void*)*3);
if (v_kind_607_ == 5)
{
lean_object* v___x_608_; 
v___x_608_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_603_);
if (lean_ptr_tag(v___x_608_) == 5)
{
lean_object* v_val_609_; lean_object* v___x_611_; 
v_val_609_ = lean_ctor_get(v___x_608_, 0);
lean_inc_ref(v_val_609_);
lean_dec_ref_known(v___x_608_, 1);
if (v_isShared_606_ == 0)
{
lean_ctor_set(v___x_605_, 0, v_val_609_);
v___x_611_ = v___x_605_;
goto v_reusejp_610_;
}
else
{
lean_object* v_reuseFailAlloc_612_; 
v_reuseFailAlloc_612_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_612_, 0, v_val_609_);
v___x_611_ = v_reuseFailAlloc_612_;
goto v_reusejp_610_;
}
v_reusejp_610_:
{
return v___x_611_;
}
}
else
{
lean_object* v___x_613_; lean_object* v___x_614_; 
lean_dec_ref(v___x_608_);
lean_del_object(v___x_605_);
v___x_613_ = lean_obj_once(&l_Lean_isInductiveCore_x3f___closed__3, &l_Lean_isInductiveCore_x3f___closed__3_once, _init_l_Lean_isInductiveCore_x3f___closed__3);
v___x_614_ = l_panic___at___00Lean_isInductiveCore_x3f_spec__0(v___x_613_);
return v___x_614_;
}
}
else
{
lean_object* v___x_615_; 
lean_del_object(v___x_605_);
lean_dec(v_val_603_);
v___x_615_ = lean_box(0);
return v___x_615_;
}
}
}
else
{
lean_object* v___x_617_; 
lean_dec(v___x_602_);
v___x_617_ = lean_box(0);
return v___x_617_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isInductiveCore_x3f___boxed(lean_object* v_env_618_, lean_object* v_declName_619_){
_start:
{
lean_object* v_res_620_; 
v_res_620_ = l_Lean_isInductiveCore_x3f(v_env_618_, v_declName_619_);
lean_dec(v_declName_619_);
lean_dec_ref(v_env_618_);
return v_res_620_;
}
}
LEAN_EXPORT lean_object* l_Lean_isInductive_x3f___redArg___lam__0(lean_object* v_declName_621_, lean_object* v_toPure_622_, lean_object* v_____do__lift_623_){
_start:
{
lean_object* v___x_624_; lean_object* v___x_625_; 
v___x_624_ = l_Lean_isInductiveCore_x3f(v_____do__lift_623_, v_declName_621_);
v___x_625_ = lean_apply_2(v_toPure_622_, lean_box(0), v___x_624_);
return v___x_625_;
}
}
LEAN_EXPORT lean_object* l_Lean_isInductive_x3f___redArg___lam__0___boxed(lean_object* v_declName_626_, lean_object* v_toPure_627_, lean_object* v_____do__lift_628_){
_start:
{
lean_object* v_res_629_; 
v_res_629_ = l_Lean_isInductive_x3f___redArg___lam__0(v_declName_626_, v_toPure_627_, v_____do__lift_628_);
lean_dec_ref(v_____do__lift_628_);
lean_dec(v_declName_626_);
return v_res_629_;
}
}
LEAN_EXPORT lean_object* l_Lean_isInductive_x3f___redArg(lean_object* v_inst_630_, lean_object* v_inst_631_, lean_object* v_declName_632_){
_start:
{
lean_object* v_toApplicative_633_; lean_object* v_toBind_634_; lean_object* v_getEnv_635_; lean_object* v_toPure_636_; lean_object* v___f_637_; lean_object* v___x_638_; 
v_toApplicative_633_ = lean_ctor_get(v_inst_630_, 0);
lean_inc_ref(v_toApplicative_633_);
v_toBind_634_ = lean_ctor_get(v_inst_630_, 1);
lean_inc(v_toBind_634_);
lean_dec_ref(v_inst_630_);
v_getEnv_635_ = lean_ctor_get(v_inst_631_, 0);
lean_inc(v_getEnv_635_);
lean_dec_ref(v_inst_631_);
v_toPure_636_ = lean_ctor_get(v_toApplicative_633_, 1);
lean_inc(v_toPure_636_);
lean_dec_ref(v_toApplicative_633_);
v___f_637_ = lean_alloc_closure((void*)(l_Lean_isInductive_x3f___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_637_, 0, v_declName_632_);
lean_closure_set(v___f_637_, 1, v_toPure_636_);
v___x_638_ = lean_apply_4(v_toBind_634_, lean_box(0), lean_box(0), v_getEnv_635_, v___f_637_);
return v___x_638_;
}
}
LEAN_EXPORT lean_object* l_Lean_isInductive_x3f(lean_object* v_m_639_, lean_object* v_inst_640_, lean_object* v_inst_641_, lean_object* v_declName_642_){
_start:
{
lean_object* v___x_643_; 
v___x_643_ = l_Lean_isInductive_x3f___redArg(v_inst_640_, v_inst_641_, v_declName_642_);
return v___x_643_;
}
}
static lean_object* _init_l_Lean_isDefn_x3f___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; 
v___x_645_ = ((lean_object*)(l_Lean_isInductiveCore_x3f___closed__2));
v___x_646_ = lean_unsigned_to_nat(11u);
v___x_647_ = lean_unsigned_to_nat(115u);
v___x_648_ = ((lean_object*)(l_Lean_isDefn_x3f___redArg___lam__0___closed__0));
v___x_649_ = ((lean_object*)(l_Lean_isInductiveCore_x3f___closed__0));
v___x_650_ = l_mkPanicMessageWithDecl(v___x_649_, v___x_648_, v___x_647_, v___x_646_, v___x_645_);
return v___x_650_;
}
}
LEAN_EXPORT lean_object* l_Lean_isDefn_x3f___redArg___lam__0(lean_object* v_toPure_651_, lean_object* v_constName_652_, lean_object* v___x_653_, lean_object* v_____do__lift_654_){
_start:
{
uint8_t v___x_658_; lean_object* v___x_659_; 
v___x_658_ = 0;
v___x_659_ = l_Lean_Environment_findAsync_x3f(v_____do__lift_654_, v_constName_652_, v___x_658_);
if (lean_obj_tag(v___x_659_) == 1)
{
lean_object* v_val_660_; lean_object* v___x_662_; uint8_t v_isShared_663_; uint8_t v_isSharedCheck_673_; 
v_val_660_ = lean_ctor_get(v___x_659_, 0);
v_isSharedCheck_673_ = !lean_is_exclusive(v___x_659_);
if (v_isSharedCheck_673_ == 0)
{
v___x_662_ = v___x_659_;
v_isShared_663_ = v_isSharedCheck_673_;
goto v_resetjp_661_;
}
else
{
lean_inc(v_val_660_);
lean_dec(v___x_659_);
v___x_662_ = lean_box(0);
v_isShared_663_ = v_isSharedCheck_673_;
goto v_resetjp_661_;
}
v_resetjp_661_:
{
uint8_t v_kind_664_; 
v_kind_664_ = lean_ctor_get_uint8(v_val_660_, sizeof(void*)*3);
if (v_kind_664_ == 0)
{
lean_object* v___x_665_; 
v___x_665_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_660_);
if (lean_ptr_tag(v___x_665_) == 1)
{
lean_object* v_val_666_; lean_object* v___x_668_; 
v_val_666_ = lean_ctor_get(v___x_665_, 0);
lean_inc_ref(v_val_666_);
lean_dec_ref_known(v___x_665_, 1);
if (v_isShared_663_ == 0)
{
lean_ctor_set(v___x_662_, 0, v_val_666_);
v___x_668_ = v___x_662_;
goto v_reusejp_667_;
}
else
{
lean_object* v_reuseFailAlloc_670_; 
v_reuseFailAlloc_670_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_670_, 0, v_val_666_);
v___x_668_ = v_reuseFailAlloc_670_;
goto v_reusejp_667_;
}
v_reusejp_667_:
{
lean_object* v___x_669_; 
v___x_669_ = lean_apply_2(v_toPure_651_, lean_box(0), v___x_668_);
return v___x_669_;
}
}
else
{
lean_object* v___x_671_; lean_object* v___x_672_; 
lean_dec_ref(v___x_665_);
lean_del_object(v___x_662_);
lean_dec(v_toPure_651_);
v___x_671_ = lean_obj_once(&l_Lean_isDefn_x3f___redArg___lam__0___closed__1, &l_Lean_isDefn_x3f___redArg___lam__0___closed__1_once, _init_l_Lean_isDefn_x3f___redArg___lam__0___closed__1);
v___x_672_ = l_panic___redArg(v___x_653_, v___x_671_);
return v___x_672_;
}
}
else
{
lean_del_object(v___x_662_);
lean_dec(v_val_660_);
goto v___jp_655_;
}
}
}
else
{
lean_dec(v___x_659_);
goto v___jp_655_;
}
v___jp_655_:
{
lean_object* v___x_656_; lean_object* v___x_657_; 
v___x_656_ = lean_box(0);
v___x_657_ = lean_apply_2(v_toPure_651_, lean_box(0), v___x_656_);
return v___x_657_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isDefn_x3f___redArg___lam__0___boxed(lean_object* v_toPure_674_, lean_object* v_constName_675_, lean_object* v___x_676_, lean_object* v_____do__lift_677_){
_start:
{
lean_object* v_res_678_; 
v_res_678_ = l_Lean_isDefn_x3f___redArg___lam__0(v_toPure_674_, v_constName_675_, v___x_676_, v_____do__lift_677_);
lean_dec_ref(v_____do__lift_677_);
lean_dec(v___x_676_);
lean_dec(v_constName_675_);
return v_res_678_;
}
}
LEAN_EXPORT lean_object* l_Lean_isDefn_x3f___redArg(lean_object* v_inst_679_, lean_object* v_inst_680_, lean_object* v_constName_681_){
_start:
{
lean_object* v_toApplicative_682_; lean_object* v_toBind_683_; lean_object* v_getEnv_684_; lean_object* v_toPure_685_; lean_object* v___x_686_; lean_object* v___x_687_; lean_object* v___f_688_; lean_object* v___x_689_; 
v_toApplicative_682_ = lean_ctor_get(v_inst_679_, 0);
v_toBind_683_ = lean_ctor_get(v_inst_679_, 1);
lean_inc(v_toBind_683_);
v_getEnv_684_ = lean_ctor_get(v_inst_680_, 0);
lean_inc(v_getEnv_684_);
lean_dec_ref(v_inst_680_);
v_toPure_685_ = lean_ctor_get(v_toApplicative_682_, 1);
lean_inc(v_toPure_685_);
v___x_686_ = lean_box(0);
v___x_687_ = l_instInhabitedOfMonad___redArg(v_inst_679_, v___x_686_);
v___f_688_ = lean_alloc_closure((void*)(l_Lean_isDefn_x3f___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_688_, 0, v_toPure_685_);
lean_closure_set(v___f_688_, 1, v_constName_681_);
lean_closure_set(v___f_688_, 2, v___x_687_);
v___x_689_ = lean_apply_4(v_toBind_683_, lean_box(0), lean_box(0), v_getEnv_684_, v___f_688_);
return v___x_689_;
}
}
LEAN_EXPORT lean_object* l_Lean_isDefn_x3f(lean_object* v_m_690_, lean_object* v_inst_691_, lean_object* v_inst_692_, lean_object* v_constName_693_){
_start:
{
lean_object* v___x_694_; 
v___x_694_ = l_Lean_isDefn_x3f___redArg(v_inst_691_, v_inst_692_, v_constName_693_);
return v___x_694_;
}
}
static lean_object* _init_l_Lean_isCtor_x3f___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v___x_701_; 
v___x_696_ = ((lean_object*)(l_Lean_isInductiveCore_x3f___closed__2));
v___x_697_ = lean_unsigned_to_nat(11u);
v___x_698_ = lean_unsigned_to_nat(122u);
v___x_699_ = ((lean_object*)(l_Lean_isCtor_x3f___redArg___lam__0___closed__0));
v___x_700_ = ((lean_object*)(l_Lean_isInductiveCore_x3f___closed__0));
v___x_701_ = l_mkPanicMessageWithDecl(v___x_700_, v___x_699_, v___x_698_, v___x_697_, v___x_696_);
return v___x_701_;
}
}
LEAN_EXPORT lean_object* l_Lean_isCtor_x3f___redArg___lam__0(lean_object* v_toPure_702_, lean_object* v_constName_703_, lean_object* v___x_704_, lean_object* v_____do__lift_705_){
_start:
{
uint8_t v___x_709_; lean_object* v___x_710_; 
v___x_709_ = 0;
v___x_710_ = l_Lean_Environment_findAsync_x3f(v_____do__lift_705_, v_constName_703_, v___x_709_);
if (lean_obj_tag(v___x_710_) == 1)
{
lean_object* v_val_711_; lean_object* v___x_713_; uint8_t v_isShared_714_; uint8_t v_isSharedCheck_724_; 
v_val_711_ = lean_ctor_get(v___x_710_, 0);
v_isSharedCheck_724_ = !lean_is_exclusive(v___x_710_);
if (v_isSharedCheck_724_ == 0)
{
v___x_713_ = v___x_710_;
v_isShared_714_ = v_isSharedCheck_724_;
goto v_resetjp_712_;
}
else
{
lean_inc(v_val_711_);
lean_dec(v___x_710_);
v___x_713_ = lean_box(0);
v_isShared_714_ = v_isSharedCheck_724_;
goto v_resetjp_712_;
}
v_resetjp_712_:
{
uint8_t v_kind_715_; 
v_kind_715_ = lean_ctor_get_uint8(v_val_711_, sizeof(void*)*3);
if (v_kind_715_ == 6)
{
lean_object* v___x_716_; 
v___x_716_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_711_);
if (lean_ptr_tag(v___x_716_) == 6)
{
lean_object* v_val_717_; lean_object* v___x_719_; 
v_val_717_ = lean_ctor_get(v___x_716_, 0);
lean_inc_ref(v_val_717_);
lean_dec_ref_known(v___x_716_, 1);
if (v_isShared_714_ == 0)
{
lean_ctor_set(v___x_713_, 0, v_val_717_);
v___x_719_ = v___x_713_;
goto v_reusejp_718_;
}
else
{
lean_object* v_reuseFailAlloc_721_; 
v_reuseFailAlloc_721_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_721_, 0, v_val_717_);
v___x_719_ = v_reuseFailAlloc_721_;
goto v_reusejp_718_;
}
v_reusejp_718_:
{
lean_object* v___x_720_; 
v___x_720_ = lean_apply_2(v_toPure_702_, lean_box(0), v___x_719_);
return v___x_720_;
}
}
else
{
lean_object* v___x_722_; lean_object* v___x_723_; 
lean_dec_ref(v___x_716_);
lean_del_object(v___x_713_);
lean_dec(v_toPure_702_);
v___x_722_ = lean_obj_once(&l_Lean_isCtor_x3f___redArg___lam__0___closed__1, &l_Lean_isCtor_x3f___redArg___lam__0___closed__1_once, _init_l_Lean_isCtor_x3f___redArg___lam__0___closed__1);
v___x_723_ = l_panic___redArg(v___x_704_, v___x_722_);
return v___x_723_;
}
}
else
{
lean_del_object(v___x_713_);
lean_dec(v_val_711_);
goto v___jp_706_;
}
}
}
else
{
lean_dec(v___x_710_);
goto v___jp_706_;
}
v___jp_706_:
{
lean_object* v___x_707_; lean_object* v___x_708_; 
v___x_707_ = lean_box(0);
v___x_708_ = lean_apply_2(v_toPure_702_, lean_box(0), v___x_707_);
return v___x_708_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isCtor_x3f___redArg___lam__0___boxed(lean_object* v_toPure_725_, lean_object* v_constName_726_, lean_object* v___x_727_, lean_object* v_____do__lift_728_){
_start:
{
lean_object* v_res_729_; 
v_res_729_ = l_Lean_isCtor_x3f___redArg___lam__0(v_toPure_725_, v_constName_726_, v___x_727_, v_____do__lift_728_);
lean_dec_ref(v_____do__lift_728_);
lean_dec(v___x_727_);
lean_dec(v_constName_726_);
return v_res_729_;
}
}
LEAN_EXPORT lean_object* l_Lean_isCtor_x3f___redArg(lean_object* v_inst_730_, lean_object* v_inst_731_, lean_object* v_constName_732_){
_start:
{
lean_object* v_toApplicative_733_; lean_object* v_toBind_734_; lean_object* v_getEnv_735_; lean_object* v_toPure_736_; lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___f_739_; lean_object* v___x_740_; 
v_toApplicative_733_ = lean_ctor_get(v_inst_730_, 0);
v_toBind_734_ = lean_ctor_get(v_inst_730_, 1);
lean_inc(v_toBind_734_);
v_getEnv_735_ = lean_ctor_get(v_inst_731_, 0);
lean_inc(v_getEnv_735_);
lean_dec_ref(v_inst_731_);
v_toPure_736_ = lean_ctor_get(v_toApplicative_733_, 1);
lean_inc(v_toPure_736_);
v___x_737_ = lean_box(0);
v___x_738_ = l_instInhabitedOfMonad___redArg(v_inst_730_, v___x_737_);
v___f_739_ = lean_alloc_closure((void*)(l_Lean_isCtor_x3f___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_739_, 0, v_toPure_736_);
lean_closure_set(v___f_739_, 1, v_constName_732_);
lean_closure_set(v___f_739_, 2, v___x_738_);
v___x_740_ = lean_apply_4(v_toBind_734_, lean_box(0), lean_box(0), v_getEnv_735_, v___f_739_);
return v___x_740_;
}
}
LEAN_EXPORT lean_object* l_Lean_isCtor_x3f(lean_object* v_m_741_, lean_object* v_inst_742_, lean_object* v_inst_743_, lean_object* v_constName_744_){
_start:
{
lean_object* v___x_745_; 
v___x_745_ = l_Lean_isCtor_x3f___redArg(v_inst_742_, v_inst_743_, v_constName_744_);
return v___x_745_;
}
}
static lean_object* _init_l_Lean_isRec_x3f___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v___x_752_; 
v___x_747_ = ((lean_object*)(l_Lean_isInductiveCore_x3f___closed__2));
v___x_748_ = lean_unsigned_to_nat(11u);
v___x_749_ = lean_unsigned_to_nat(129u);
v___x_750_ = ((lean_object*)(l_Lean_isRec_x3f___redArg___lam__0___closed__0));
v___x_751_ = ((lean_object*)(l_Lean_isInductiveCore_x3f___closed__0));
v___x_752_ = l_mkPanicMessageWithDecl(v___x_751_, v___x_750_, v___x_749_, v___x_748_, v___x_747_);
return v___x_752_;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec_x3f___redArg___lam__0(lean_object* v_toPure_753_, lean_object* v_constName_754_, lean_object* v___x_755_, lean_object* v_____do__lift_756_){
_start:
{
uint8_t v___x_760_; lean_object* v___x_761_; 
v___x_760_ = 0;
v___x_761_ = l_Lean_Environment_findAsync_x3f(v_____do__lift_756_, v_constName_754_, v___x_760_);
if (lean_obj_tag(v___x_761_) == 1)
{
lean_object* v_val_762_; lean_object* v___x_764_; uint8_t v_isShared_765_; uint8_t v_isSharedCheck_775_; 
v_val_762_ = lean_ctor_get(v___x_761_, 0);
v_isSharedCheck_775_ = !lean_is_exclusive(v___x_761_);
if (v_isSharedCheck_775_ == 0)
{
v___x_764_ = v___x_761_;
v_isShared_765_ = v_isSharedCheck_775_;
goto v_resetjp_763_;
}
else
{
lean_inc(v_val_762_);
lean_dec(v___x_761_);
v___x_764_ = lean_box(0);
v_isShared_765_ = v_isSharedCheck_775_;
goto v_resetjp_763_;
}
v_resetjp_763_:
{
uint8_t v_kind_766_; 
v_kind_766_ = lean_ctor_get_uint8(v_val_762_, sizeof(void*)*3);
if (v_kind_766_ == 7)
{
lean_object* v___x_767_; 
v___x_767_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_762_);
if (lean_ptr_tag(v___x_767_) == 7)
{
lean_object* v_val_768_; lean_object* v___x_770_; 
v_val_768_ = lean_ctor_get(v___x_767_, 0);
lean_inc_ref(v_val_768_);
lean_dec_ref_known(v___x_767_, 1);
if (v_isShared_765_ == 0)
{
lean_ctor_set(v___x_764_, 0, v_val_768_);
v___x_770_ = v___x_764_;
goto v_reusejp_769_;
}
else
{
lean_object* v_reuseFailAlloc_772_; 
v_reuseFailAlloc_772_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_772_, 0, v_val_768_);
v___x_770_ = v_reuseFailAlloc_772_;
goto v_reusejp_769_;
}
v_reusejp_769_:
{
lean_object* v___x_771_; 
v___x_771_ = lean_apply_2(v_toPure_753_, lean_box(0), v___x_770_);
return v___x_771_;
}
}
else
{
lean_object* v___x_773_; lean_object* v___x_774_; 
lean_dec_ref(v___x_767_);
lean_del_object(v___x_764_);
lean_dec(v_toPure_753_);
v___x_773_ = lean_obj_once(&l_Lean_isRec_x3f___redArg___lam__0___closed__1, &l_Lean_isRec_x3f___redArg___lam__0___closed__1_once, _init_l_Lean_isRec_x3f___redArg___lam__0___closed__1);
v___x_774_ = l_panic___redArg(v___x_755_, v___x_773_);
return v___x_774_;
}
}
else
{
lean_del_object(v___x_764_);
lean_dec(v_val_762_);
goto v___jp_757_;
}
}
}
else
{
lean_dec(v___x_761_);
goto v___jp_757_;
}
v___jp_757_:
{
lean_object* v___x_758_; lean_object* v___x_759_; 
v___x_758_ = lean_box(0);
v___x_759_ = lean_apply_2(v_toPure_753_, lean_box(0), v___x_758_);
return v___x_759_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isRec_x3f___redArg___lam__0___boxed(lean_object* v_toPure_776_, lean_object* v_constName_777_, lean_object* v___x_778_, lean_object* v_____do__lift_779_){
_start:
{
lean_object* v_res_780_; 
v_res_780_ = l_Lean_isRec_x3f___redArg___lam__0(v_toPure_776_, v_constName_777_, v___x_778_, v_____do__lift_779_);
lean_dec_ref(v_____do__lift_779_);
lean_dec(v___x_778_);
lean_dec(v_constName_777_);
return v_res_780_;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec_x3f___redArg(lean_object* v_inst_781_, lean_object* v_inst_782_, lean_object* v_constName_783_){
_start:
{
lean_object* v_toApplicative_784_; lean_object* v_toBind_785_; lean_object* v_getEnv_786_; lean_object* v_toPure_787_; lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___f_790_; lean_object* v___x_791_; 
v_toApplicative_784_ = lean_ctor_get(v_inst_781_, 0);
v_toBind_785_ = lean_ctor_get(v_inst_781_, 1);
lean_inc(v_toBind_785_);
v_getEnv_786_ = lean_ctor_get(v_inst_782_, 0);
lean_inc(v_getEnv_786_);
lean_dec_ref(v_inst_782_);
v_toPure_787_ = lean_ctor_get(v_toApplicative_784_, 1);
lean_inc(v_toPure_787_);
v___x_788_ = lean_box(0);
v___x_789_ = l_instInhabitedOfMonad___redArg(v_inst_781_, v___x_788_);
v___f_790_ = lean_alloc_closure((void*)(l_Lean_isRec_x3f___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_790_, 0, v_toPure_787_);
lean_closure_set(v___f_790_, 1, v_constName_783_);
lean_closure_set(v___f_790_, 2, v___x_789_);
v___x_791_ = lean_apply_4(v_toBind_785_, lean_box(0), lean_box(0), v_getEnv_786_, v___f_790_);
return v___x_791_;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec_x3f(lean_object* v_m_792_, lean_object* v_inst_793_, lean_object* v_inst_794_, lean_object* v_constName_795_){
_start:
{
lean_object* v___x_796_; 
v___x_796_ = l_Lean_isRec_x3f___redArg(v_inst_793_, v_inst_794_, v_constName_795_);
return v___x_796_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkConstWithLevelParams___redArg___lam__0(lean_object* v_constName_798_, lean_object* v_toPure_799_, lean_object* v_info_800_){
_start:
{
lean_object* v_levelParams_801_; lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; 
v_levelParams_801_ = lean_ctor_get(v_info_800_, 1);
lean_inc(v_levelParams_801_);
lean_dec_ref(v_info_800_);
v___x_802_ = ((lean_object*)(l_Lean_mkConstWithLevelParams___redArg___lam__0___closed__0));
v___x_803_ = lean_box(0);
v___x_804_ = l_List_mapTR_loop___redArg(v___x_802_, v_levelParams_801_, v___x_803_);
v___x_805_ = l_Lean_mkConst(v_constName_798_, v___x_804_);
v___x_806_ = lean_apply_2(v_toPure_799_, lean_box(0), v___x_805_);
return v___x_806_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkConstWithLevelParams___redArg(lean_object* v_inst_807_, lean_object* v_inst_808_, lean_object* v_inst_809_, lean_object* v_constName_810_){
_start:
{
lean_object* v_toApplicative_811_; lean_object* v_toBind_812_; lean_object* v_toPure_813_; lean_object* v___x_814_; lean_object* v___f_815_; lean_object* v___x_816_; 
v_toApplicative_811_ = lean_ctor_get(v_inst_807_, 0);
v_toBind_812_ = lean_ctor_get(v_inst_807_, 1);
lean_inc(v_toBind_812_);
v_toPure_813_ = lean_ctor_get(v_toApplicative_811_, 1);
lean_inc(v_toPure_813_);
lean_inc(v_constName_810_);
v___x_814_ = l_Lean_getConstVal___redArg(v_inst_807_, v_inst_808_, v_inst_809_, v_constName_810_);
v___f_815_ = lean_alloc_closure((void*)(l_Lean_mkConstWithLevelParams___redArg___lam__0), 3, 2);
lean_closure_set(v___f_815_, 0, v_constName_810_);
lean_closure_set(v___f_815_, 1, v_toPure_813_);
v___x_816_ = lean_apply_4(v_toBind_812_, lean_box(0), lean_box(0), v___x_814_, v___f_815_);
return v___x_816_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkConstWithLevelParams(lean_object* v_m_817_, lean_object* v_inst_818_, lean_object* v_inst_819_, lean_object* v_inst_820_, lean_object* v_constName_821_){
_start:
{
lean_object* v___x_822_; 
v___x_822_ = l_Lean_mkConstWithLevelParams___redArg(v_inst_818_, v_inst_819_, v_inst_820_, v_constName_821_);
return v___x_822_;
}
}
static lean_object* _init_l_Lean_getConstInfoDefn___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_824_; lean_object* v___x_825_; 
v___x_824_ = ((lean_object*)(l_Lean_getConstInfoDefn___redArg___lam__0___closed__0));
v___x_825_ = l_Lean_stringToMessageData(v___x_824_);
return v___x_825_;
}
}
static lean_object* _init_l_Lean_getConstInfoDefn___redArg___lam__0___closed__3(void){
_start:
{
lean_object* v___x_827_; lean_object* v___x_828_; 
v___x_827_ = ((lean_object*)(l_Lean_getConstInfoDefn___redArg___lam__0___closed__2));
v___x_828_ = l_Lean_stringToMessageData(v___x_827_);
return v___x_828_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoDefn___redArg___lam__0(lean_object* v_constName_829_, lean_object* v_inst_830_, lean_object* v_inst_831_, lean_object* v_toPure_832_, lean_object* v_____do__lift_833_){
_start:
{
if (!lean_is_scalar(v_____do__lift_833_))
{
lean_object* v_val_841_; lean_object* v___x_842_; 
lean_dec_ref(v_inst_831_);
lean_dec_ref(v_inst_830_);
lean_dec(v_constName_829_);
v_val_841_ = lean_ctor_get(v_____do__lift_833_, 0);
lean_inc(v_val_841_);
lean_dec_ref_known(v_____do__lift_833_, 1);
v___x_842_ = lean_apply_2(v_toPure_832_, lean_box(0), v_val_841_);
return v___x_842_;
}
else
{
lean_object* v___x_834_; uint8_t v___x_835_; lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; 
lean_dec(v_toPure_832_);
v___x_834_ = lean_obj_once(&l_Lean_getConstInfoDefn___redArg___lam__0___closed__1, &l_Lean_getConstInfoDefn___redArg___lam__0___closed__1_once, _init_l_Lean_getConstInfoDefn___redArg___lam__0___closed__1);
v___x_835_ = 0;
v___x_836_ = l_Lean_MessageData_ofConstName(v_constName_829_, v___x_835_);
v___x_837_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_837_, 0, v___x_834_);
lean_ctor_set(v___x_837_, 1, v___x_836_);
v___x_838_ = lean_obj_once(&l_Lean_getConstInfoDefn___redArg___lam__0___closed__3, &l_Lean_getConstInfoDefn___redArg___lam__0___closed__3_once, _init_l_Lean_getConstInfoDefn___redArg___lam__0___closed__3);
v___x_839_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_839_, 0, v___x_837_);
lean_ctor_set(v___x_839_, 1, v___x_838_);
v___x_840_ = l_Lean_throwError___redArg(v_inst_830_, v_inst_831_, v___x_839_);
return v___x_840_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoDefn___redArg(lean_object* v_inst_843_, lean_object* v_inst_844_, lean_object* v_inst_845_, lean_object* v_constName_846_){
_start:
{
lean_object* v_toApplicative_847_; lean_object* v_toBind_848_; lean_object* v_getEnv_849_; lean_object* v_toPure_850_; lean_object* v___x_851_; lean_object* v___f_852_; lean_object* v___x_853_; lean_object* v___f_854_; lean_object* v___x_855_; lean_object* v___x_856_; 
v_toApplicative_847_ = lean_ctor_get(v_inst_843_, 0);
v_toBind_848_ = lean_ctor_get(v_inst_843_, 1);
lean_inc_n(v_toBind_848_, 2);
v_getEnv_849_ = lean_ctor_get(v_inst_844_, 0);
lean_inc(v_getEnv_849_);
lean_dec_ref(v_inst_844_);
v_toPure_850_ = lean_ctor_get(v_toApplicative_847_, 1);
lean_inc_n(v_toPure_850_, 2);
v___x_851_ = lean_box(0);
lean_inc_ref(v_inst_843_);
lean_inc(v_constName_846_);
v___f_852_ = lean_alloc_closure((void*)(l_Lean_getConstInfoDefn___redArg___lam__0), 5, 4);
lean_closure_set(v___f_852_, 0, v_constName_846_);
lean_closure_set(v___f_852_, 1, v_inst_843_);
lean_closure_set(v___f_852_, 2, v_inst_845_);
lean_closure_set(v___f_852_, 3, v_toPure_850_);
v___x_853_ = l_instInhabitedOfMonad___redArg(v_inst_843_, v___x_851_);
v___f_854_ = lean_alloc_closure((void*)(l_Lean_isDefn_x3f___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_854_, 0, v_toPure_850_);
lean_closure_set(v___f_854_, 1, v_constName_846_);
lean_closure_set(v___f_854_, 2, v___x_853_);
v___x_855_ = lean_apply_4(v_toBind_848_, lean_box(0), lean_box(0), v_getEnv_849_, v___f_854_);
v___x_856_ = lean_apply_4(v_toBind_848_, lean_box(0), lean_box(0), v___x_855_, v___f_852_);
return v___x_856_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoDefn(lean_object* v_m_857_, lean_object* v_inst_858_, lean_object* v_inst_859_, lean_object* v_inst_860_, lean_object* v_constName_861_){
_start:
{
lean_object* v___x_862_; 
v___x_862_ = l_Lean_getConstInfoDefn___redArg(v_inst_858_, v_inst_859_, v_inst_860_, v_constName_861_);
return v___x_862_;
}
}
static lean_object* _init_l_Lean_getConstInfoInduct___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_864_; lean_object* v___x_865_; 
v___x_864_ = ((lean_object*)(l_Lean_getConstInfoInduct___redArg___lam__0___closed__0));
v___x_865_ = l_Lean_stringToMessageData(v___x_864_);
return v___x_865_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___redArg___lam__0(lean_object* v_constName_866_, lean_object* v_inst_867_, lean_object* v_inst_868_, lean_object* v_toPure_869_, lean_object* v_____do__lift_870_){
_start:
{
if (!lean_is_scalar(v_____do__lift_870_))
{
lean_object* v_val_878_; lean_object* v___x_879_; 
lean_dec_ref(v_inst_868_);
lean_dec_ref(v_inst_867_);
lean_dec(v_constName_866_);
v_val_878_ = lean_ctor_get(v_____do__lift_870_, 0);
lean_inc(v_val_878_);
lean_dec_ref_known(v_____do__lift_870_, 1);
v___x_879_ = lean_apply_2(v_toPure_869_, lean_box(0), v_val_878_);
return v___x_879_;
}
else
{
lean_object* v___x_871_; uint8_t v___x_872_; lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v___x_877_; 
lean_dec(v_toPure_869_);
v___x_871_ = lean_obj_once(&l_Lean_getConstInfoDefn___redArg___lam__0___closed__1, &l_Lean_getConstInfoDefn___redArg___lam__0___closed__1_once, _init_l_Lean_getConstInfoDefn___redArg___lam__0___closed__1);
v___x_872_ = 0;
v___x_873_ = l_Lean_MessageData_ofConstName(v_constName_866_, v___x_872_);
v___x_874_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_874_, 0, v___x_871_);
lean_ctor_set(v___x_874_, 1, v___x_873_);
v___x_875_ = lean_obj_once(&l_Lean_getConstInfoInduct___redArg___lam__0___closed__1, &l_Lean_getConstInfoInduct___redArg___lam__0___closed__1_once, _init_l_Lean_getConstInfoInduct___redArg___lam__0___closed__1);
v___x_876_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_876_, 0, v___x_874_);
lean_ctor_set(v___x_876_, 1, v___x_875_);
v___x_877_ = l_Lean_throwError___redArg(v_inst_867_, v_inst_868_, v___x_876_);
return v___x_877_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___redArg___lam__1(lean_object* v_constName_880_, lean_object* v_toPure_881_, lean_object* v_____do__lift_882_){
_start:
{
lean_object* v___x_883_; lean_object* v___x_884_; 
v___x_883_ = l_Lean_isInductiveCore_x3f(v_____do__lift_882_, v_constName_880_);
v___x_884_ = lean_apply_2(v_toPure_881_, lean_box(0), v___x_883_);
return v___x_884_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___redArg___lam__1___boxed(lean_object* v_constName_885_, lean_object* v_toPure_886_, lean_object* v_____do__lift_887_){
_start:
{
lean_object* v_res_888_; 
v_res_888_ = l_Lean_getConstInfoInduct___redArg___lam__1(v_constName_885_, v_toPure_886_, v_____do__lift_887_);
lean_dec_ref(v_____do__lift_887_);
lean_dec(v_constName_885_);
return v_res_888_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___redArg(lean_object* v_inst_889_, lean_object* v_inst_890_, lean_object* v_inst_891_, lean_object* v_constName_892_){
_start:
{
lean_object* v_toApplicative_893_; lean_object* v_toBind_894_; lean_object* v_getEnv_895_; lean_object* v_toPure_896_; lean_object* v___f_897_; lean_object* v___f_898_; lean_object* v___x_899_; lean_object* v___x_900_; 
v_toApplicative_893_ = lean_ctor_get(v_inst_889_, 0);
v_toBind_894_ = lean_ctor_get(v_inst_889_, 1);
lean_inc_n(v_toBind_894_, 2);
v_getEnv_895_ = lean_ctor_get(v_inst_890_, 0);
lean_inc(v_getEnv_895_);
lean_dec_ref(v_inst_890_);
v_toPure_896_ = lean_ctor_get(v_toApplicative_893_, 1);
lean_inc_n(v_toPure_896_, 2);
lean_inc(v_constName_892_);
v___f_897_ = lean_alloc_closure((void*)(l_Lean_getConstInfoInduct___redArg___lam__0), 5, 4);
lean_closure_set(v___f_897_, 0, v_constName_892_);
lean_closure_set(v___f_897_, 1, v_inst_889_);
lean_closure_set(v___f_897_, 2, v_inst_891_);
lean_closure_set(v___f_897_, 3, v_toPure_896_);
v___f_898_ = lean_alloc_closure((void*)(l_Lean_getConstInfoInduct___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_898_, 0, v_constName_892_);
lean_closure_set(v___f_898_, 1, v_toPure_896_);
v___x_899_ = lean_apply_4(v_toBind_894_, lean_box(0), lean_box(0), v_getEnv_895_, v___f_898_);
v___x_900_ = lean_apply_4(v_toBind_894_, lean_box(0), lean_box(0), v___x_899_, v___f_897_);
return v___x_900_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct(lean_object* v_m_901_, lean_object* v_inst_902_, lean_object* v_inst_903_, lean_object* v_inst_904_, lean_object* v_constName_905_){
_start:
{
lean_object* v___x_906_; 
v___x_906_ = l_Lean_getConstInfoInduct___redArg(v_inst_902_, v_inst_903_, v_inst_904_, v_constName_905_);
return v___x_906_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_908_; lean_object* v___x_909_; 
v___x_908_ = ((lean_object*)(l_Lean_getConstInfoCtor___redArg___lam__0___closed__0));
v___x_909_ = l_Lean_stringToMessageData(v___x_908_);
return v___x_909_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___redArg___lam__0(lean_object* v_constName_910_, lean_object* v_inst_911_, lean_object* v_inst_912_, lean_object* v_toPure_913_, lean_object* v_____do__lift_914_){
_start:
{
if (!lean_is_scalar(v_____do__lift_914_))
{
lean_object* v_val_922_; lean_object* v___x_923_; 
lean_dec_ref(v_inst_912_);
lean_dec_ref(v_inst_911_);
lean_dec(v_constName_910_);
v_val_922_ = lean_ctor_get(v_____do__lift_914_, 0);
lean_inc(v_val_922_);
lean_dec_ref_known(v_____do__lift_914_, 1);
v___x_923_ = lean_apply_2(v_toPure_913_, lean_box(0), v_val_922_);
return v___x_923_;
}
else
{
lean_object* v___x_915_; uint8_t v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_920_; lean_object* v___x_921_; 
lean_dec(v_toPure_913_);
v___x_915_ = lean_obj_once(&l_Lean_getConstInfoDefn___redArg___lam__0___closed__1, &l_Lean_getConstInfoDefn___redArg___lam__0___closed__1_once, _init_l_Lean_getConstInfoDefn___redArg___lam__0___closed__1);
v___x_916_ = 0;
v___x_917_ = l_Lean_MessageData_ofConstName(v_constName_910_, v___x_916_);
v___x_918_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_918_, 0, v___x_915_);
lean_ctor_set(v___x_918_, 1, v___x_917_);
v___x_919_ = lean_obj_once(&l_Lean_getConstInfoCtor___redArg___lam__0___closed__1, &l_Lean_getConstInfoCtor___redArg___lam__0___closed__1_once, _init_l_Lean_getConstInfoCtor___redArg___lam__0___closed__1);
v___x_920_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_920_, 0, v___x_918_);
lean_ctor_set(v___x_920_, 1, v___x_919_);
v___x_921_ = l_Lean_throwError___redArg(v_inst_911_, v_inst_912_, v___x_920_);
return v___x_921_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___redArg(lean_object* v_inst_924_, lean_object* v_inst_925_, lean_object* v_inst_926_, lean_object* v_constName_927_){
_start:
{
lean_object* v_toApplicative_928_; lean_object* v_toBind_929_; lean_object* v_getEnv_930_; lean_object* v_toPure_931_; lean_object* v___x_932_; lean_object* v___f_933_; lean_object* v___x_934_; lean_object* v___f_935_; lean_object* v___x_936_; lean_object* v___x_937_; 
v_toApplicative_928_ = lean_ctor_get(v_inst_924_, 0);
v_toBind_929_ = lean_ctor_get(v_inst_924_, 1);
lean_inc_n(v_toBind_929_, 2);
v_getEnv_930_ = lean_ctor_get(v_inst_925_, 0);
lean_inc(v_getEnv_930_);
lean_dec_ref(v_inst_925_);
v_toPure_931_ = lean_ctor_get(v_toApplicative_928_, 1);
lean_inc_n(v_toPure_931_, 2);
v___x_932_ = lean_box(0);
lean_inc_ref(v_inst_924_);
lean_inc(v_constName_927_);
v___f_933_ = lean_alloc_closure((void*)(l_Lean_getConstInfoCtor___redArg___lam__0), 5, 4);
lean_closure_set(v___f_933_, 0, v_constName_927_);
lean_closure_set(v___f_933_, 1, v_inst_924_);
lean_closure_set(v___f_933_, 2, v_inst_926_);
lean_closure_set(v___f_933_, 3, v_toPure_931_);
v___x_934_ = l_instInhabitedOfMonad___redArg(v_inst_924_, v___x_932_);
v___f_935_ = lean_alloc_closure((void*)(l_Lean_isCtor_x3f___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_935_, 0, v_toPure_931_);
lean_closure_set(v___f_935_, 1, v_constName_927_);
lean_closure_set(v___f_935_, 2, v___x_934_);
v___x_936_ = lean_apply_4(v_toBind_929_, lean_box(0), lean_box(0), v_getEnv_930_, v___f_935_);
v___x_937_ = lean_apply_4(v_toBind_929_, lean_box(0), lean_box(0), v___x_936_, v___f_933_);
return v___x_937_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor(lean_object* v_m_938_, lean_object* v_inst_939_, lean_object* v_inst_940_, lean_object* v_inst_941_, lean_object* v_constName_942_){
_start:
{
lean_object* v___x_943_; 
v___x_943_ = l_Lean_getConstInfoCtor___redArg(v_inst_939_, v_inst_940_, v_inst_941_, v_constName_942_);
return v___x_943_;
}
}
static lean_object* _init_l_Lean_getConstInfoRec___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_945_; lean_object* v___x_946_; 
v___x_945_ = ((lean_object*)(l_Lean_getConstInfoRec___redArg___lam__0___closed__0));
v___x_946_ = l_Lean_stringToMessageData(v___x_945_);
return v___x_946_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoRec___redArg___lam__0(lean_object* v_constName_947_, lean_object* v_inst_948_, lean_object* v_inst_949_, lean_object* v_toPure_950_, lean_object* v_____do__lift_951_){
_start:
{
if (!lean_is_scalar(v_____do__lift_951_))
{
lean_object* v_val_959_; lean_object* v___x_960_; 
lean_dec_ref(v_inst_949_);
lean_dec_ref(v_inst_948_);
lean_dec(v_constName_947_);
v_val_959_ = lean_ctor_get(v_____do__lift_951_, 0);
lean_inc(v_val_959_);
lean_dec_ref_known(v_____do__lift_951_, 1);
v___x_960_ = lean_apply_2(v_toPure_950_, lean_box(0), v_val_959_);
return v___x_960_;
}
else
{
lean_object* v___x_952_; uint8_t v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___x_958_; 
lean_dec(v_toPure_950_);
v___x_952_ = lean_obj_once(&l_Lean_getConstInfoDefn___redArg___lam__0___closed__1, &l_Lean_getConstInfoDefn___redArg___lam__0___closed__1_once, _init_l_Lean_getConstInfoDefn___redArg___lam__0___closed__1);
v___x_953_ = 0;
v___x_954_ = l_Lean_MessageData_ofConstName(v_constName_947_, v___x_953_);
v___x_955_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_955_, 0, v___x_952_);
lean_ctor_set(v___x_955_, 1, v___x_954_);
v___x_956_ = lean_obj_once(&l_Lean_getConstInfoRec___redArg___lam__0___closed__1, &l_Lean_getConstInfoRec___redArg___lam__0___closed__1_once, _init_l_Lean_getConstInfoRec___redArg___lam__0___closed__1);
v___x_957_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_957_, 0, v___x_955_);
lean_ctor_set(v___x_957_, 1, v___x_956_);
v___x_958_ = l_Lean_throwError___redArg(v_inst_948_, v_inst_949_, v___x_957_);
return v___x_958_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoRec___redArg(lean_object* v_inst_961_, lean_object* v_inst_962_, lean_object* v_inst_963_, lean_object* v_constName_964_){
_start:
{
lean_object* v_toApplicative_965_; lean_object* v_toBind_966_; lean_object* v_getEnv_967_; lean_object* v_toPure_968_; lean_object* v___x_969_; lean_object* v___f_970_; lean_object* v___x_971_; lean_object* v___f_972_; lean_object* v___x_973_; lean_object* v___x_974_; 
v_toApplicative_965_ = lean_ctor_get(v_inst_961_, 0);
v_toBind_966_ = lean_ctor_get(v_inst_961_, 1);
lean_inc_n(v_toBind_966_, 2);
v_getEnv_967_ = lean_ctor_get(v_inst_962_, 0);
lean_inc(v_getEnv_967_);
lean_dec_ref(v_inst_962_);
v_toPure_968_ = lean_ctor_get(v_toApplicative_965_, 1);
lean_inc_n(v_toPure_968_, 2);
v___x_969_ = lean_box(0);
lean_inc_ref(v_inst_961_);
lean_inc(v_constName_964_);
v___f_970_ = lean_alloc_closure((void*)(l_Lean_getConstInfoRec___redArg___lam__0), 5, 4);
lean_closure_set(v___f_970_, 0, v_constName_964_);
lean_closure_set(v___f_970_, 1, v_inst_961_);
lean_closure_set(v___f_970_, 2, v_inst_963_);
lean_closure_set(v___f_970_, 3, v_toPure_968_);
v___x_971_ = l_instInhabitedOfMonad___redArg(v_inst_961_, v___x_969_);
v___f_972_ = lean_alloc_closure((void*)(l_Lean_isRec_x3f___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_972_, 0, v_toPure_968_);
lean_closure_set(v___f_972_, 1, v_constName_964_);
lean_closure_set(v___f_972_, 2, v___x_971_);
v___x_973_ = lean_apply_4(v_toBind_966_, lean_box(0), lean_box(0), v_getEnv_967_, v___f_972_);
v___x_974_ = lean_apply_4(v_toBind_966_, lean_box(0), lean_box(0), v___x_973_, v___f_970_);
return v___x_974_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoRec(lean_object* v_m_975_, lean_object* v_inst_976_, lean_object* v_inst_977_, lean_object* v_inst_978_, lean_object* v_constName_979_){
_start:
{
lean_object* v___x_980_; 
v___x_980_ = l_Lean_getConstInfoRec___redArg(v_inst_976_, v_inst_977_, v_inst_978_, v_constName_979_);
return v___x_980_;
}
}
LEAN_EXPORT lean_object* l_Lean_matchConstStructure___redArg___lam__0(lean_object* v_k_981_, lean_object* v_val_982_, lean_object* v_us_983_, lean_object* v_failK_984_, lean_object* v_____do__lift_985_){
_start:
{
if (lean_ptr_tag(v_____do__lift_985_) == 6)
{
lean_object* v_val_986_; lean_object* v___x_987_; 
lean_dec(v_failK_984_);
v_val_986_ = lean_ctor_get(v_____do__lift_985_, 0);
lean_inc_ref(v_val_986_);
lean_dec_ref_known(v_____do__lift_985_, 1);
v___x_987_ = lean_apply_3(v_k_981_, v_val_982_, v_us_983_, v_val_986_);
return v___x_987_;
}
else
{
lean_object* v___x_988_; lean_object* v___x_989_; 
lean_dec_ref(v_____do__lift_985_);
lean_dec(v_us_983_);
lean_dec_ref(v_val_982_);
lean_dec(v_k_981_);
v___x_988_ = lean_box(0);
v___x_989_ = lean_apply_1(v_failK_984_, v___x_988_);
return v___x_989_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_matchConstStructure___redArg___lam__1(lean_object* v_declName_990_, lean_object* v_failK_991_, lean_object* v_k_992_, lean_object* v_us_993_, lean_object* v_inst_994_, lean_object* v_inst_995_, lean_object* v_inst_996_, lean_object* v_toBind_997_, lean_object* v_____do__lift_998_){
_start:
{
uint8_t v___x_1002_; lean_object* v___x_1003_; 
v___x_1002_ = 0;
v___x_1003_ = l_Lean_Environment_find_x3f(v_____do__lift_998_, v_declName_990_, v___x_1002_);
if (!lean_is_scalar(v___x_1003_))
{
lean_object* v_val_1006_; 
v_val_1006_ = lean_ctor_get(v___x_1003_, 0);
lean_inc(v_val_1006_);
lean_dec_ref_known(v___x_1003_, 1);
if (lean_obj_tag(v_val_1006_) == 5)
{
lean_object* v_val_1007_; lean_object* v_ctors_1008_; 
v_val_1007_ = lean_ctor_get(v_val_1006_, 0);
lean_inc_ref(v_val_1007_);
lean_dec_ref_known(v_val_1006_, 1);
v_ctors_1008_ = lean_ctor_get(v_val_1007_, 4);
if (lean_obj_tag(v_ctors_1008_) == 1)
{
lean_object* v_tail_1009_; 
v_tail_1009_ = lean_ctor_get(v_ctors_1008_, 1);
if (lean_obj_tag(v_tail_1009_) == 0)
{
lean_object* v_head_1010_; lean_object* v___f_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; 
v_head_1010_ = lean_ctor_get(v_ctors_1008_, 0);
lean_inc(v_head_1010_);
v___f_1011_ = lean_alloc_closure((void*)(l_Lean_matchConstStructure___redArg___lam__0), 5, 4);
lean_closure_set(v___f_1011_, 0, v_k_992_);
lean_closure_set(v___f_1011_, 1, v_val_1007_);
lean_closure_set(v___f_1011_, 2, v_us_993_);
lean_closure_set(v___f_1011_, 3, v_failK_991_);
v___x_1012_ = l_Lean_getConstInfo___redArg(v_inst_994_, v_inst_995_, v_inst_996_, v_head_1010_);
v___x_1013_ = lean_apply_4(v_toBind_997_, lean_box(0), lean_box(0), v___x_1012_, v___f_1011_);
return v___x_1013_;
}
else
{
lean_dec_ref(v_val_1007_);
lean_dec(v_toBind_997_);
lean_dec_ref(v_inst_996_);
lean_dec_ref(v_inst_995_);
lean_dec_ref(v_inst_994_);
lean_dec(v_us_993_);
lean_dec(v_k_992_);
goto v___jp_999_;
}
}
else
{
lean_dec_ref(v_val_1007_);
lean_dec(v_toBind_997_);
lean_dec_ref(v_inst_996_);
lean_dec_ref(v_inst_995_);
lean_dec_ref(v_inst_994_);
lean_dec(v_us_993_);
lean_dec(v_k_992_);
goto v___jp_999_;
}
}
else
{
lean_object* v___x_1014_; lean_object* v___x_1015_; 
lean_dec(v_val_1006_);
lean_dec(v_toBind_997_);
lean_dec_ref(v_inst_996_);
lean_dec_ref(v_inst_995_);
lean_dec_ref(v_inst_994_);
lean_dec(v_us_993_);
lean_dec(v_k_992_);
v___x_1014_ = lean_box(0);
v___x_1015_ = lean_apply_1(v_failK_991_, v___x_1014_);
return v___x_1015_;
}
}
else
{
lean_object* v___x_1004_; lean_object* v___x_1005_; 
lean_dec(v_toBind_997_);
lean_dec_ref(v_inst_996_);
lean_dec_ref(v_inst_995_);
lean_dec_ref(v_inst_994_);
lean_dec(v_us_993_);
lean_dec(v_k_992_);
v___x_1004_ = lean_box(0);
v___x_1005_ = lean_apply_1(v_failK_991_, v___x_1004_);
return v___x_1005_;
}
v___jp_999_:
{
lean_object* v___x_1000_; lean_object* v___x_1001_; 
v___x_1000_ = lean_box(0);
v___x_1001_ = lean_apply_1(v_failK_991_, v___x_1000_);
return v___x_1001_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_matchConstStructure___redArg___lam__1___boxed(lean_object* v_declName_1016_, lean_object* v_failK_1017_, lean_object* v_k_1018_, lean_object* v_us_1019_, lean_object* v_inst_1020_, lean_object* v_inst_1021_, lean_object* v_inst_1022_, lean_object* v_toBind_1023_, lean_object* v_____do__lift_1024_){
_start:
{
lean_object* v_res_1025_; 
v_res_1025_ = l_Lean_matchConstStructure___redArg___lam__1(v_declName_1016_, v_failK_1017_, v_k_1018_, v_us_1019_, v_inst_1020_, v_inst_1021_, v_inst_1022_, v_toBind_1023_, v_____do__lift_1024_);
lean_dec_ref(v_____do__lift_1024_);
lean_dec(v_declName_1016_);
return v_res_1025_;
}
}
LEAN_EXPORT lean_object* l_Lean_matchConstStructure___redArg(lean_object* v_inst_1026_, lean_object* v_inst_1027_, lean_object* v_inst_1028_, lean_object* v_e_1029_, lean_object* v_failK_1030_, lean_object* v_k_1031_){
_start:
{
if (lean_ptr_tag(v_e_1029_) == 4)
{
lean_object* v_toBind_1032_; lean_object* v_declName_1033_; lean_object* v_us_1034_; lean_object* v_getEnv_1035_; lean_object* v___f_1036_; lean_object* v___x_1037_; 
v_toBind_1032_ = lean_ctor_get(v_inst_1026_, 1);
lean_inc_n(v_toBind_1032_, 2);
v_declName_1033_ = lean_ctor_get(v_e_1029_, 0);
lean_inc(v_declName_1033_);
v_us_1034_ = lean_ctor_get(v_e_1029_, 1);
lean_inc(v_us_1034_);
lean_dec_ref_known(v_e_1029_, 2);
v_getEnv_1035_ = lean_ctor_get(v_inst_1027_, 0);
lean_inc(v_getEnv_1035_);
v___f_1036_ = lean_alloc_closure((void*)(l_Lean_matchConstStructure___redArg___lam__1___boxed), 9, 8);
lean_closure_set(v___f_1036_, 0, v_declName_1033_);
lean_closure_set(v___f_1036_, 1, v_failK_1030_);
lean_closure_set(v___f_1036_, 2, v_k_1031_);
lean_closure_set(v___f_1036_, 3, v_us_1034_);
lean_closure_set(v___f_1036_, 4, v_inst_1026_);
lean_closure_set(v___f_1036_, 5, v_inst_1027_);
lean_closure_set(v___f_1036_, 6, v_inst_1028_);
lean_closure_set(v___f_1036_, 7, v_toBind_1032_);
v___x_1037_ = lean_apply_4(v_toBind_1032_, lean_box(0), lean_box(0), v_getEnv_1035_, v___f_1036_);
return v___x_1037_;
}
else
{
lean_object* v___x_1038_; lean_object* v___x_1039_; 
lean_dec(v_k_1031_);
lean_dec_ref(v_e_1029_);
lean_dec_ref(v_inst_1028_);
lean_dec_ref(v_inst_1027_);
lean_dec_ref(v_inst_1026_);
v___x_1038_ = lean_box(0);
v___x_1039_ = lean_apply_1(v_failK_1030_, v___x_1038_);
return v___x_1039_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_matchConstStructure(lean_object* v_m_1040_, lean_object* v_00_u03b1_1041_, lean_object* v_inst_1042_, lean_object* v_inst_1043_, lean_object* v_inst_1044_, lean_object* v_e_1045_, lean_object* v_failK_1046_, lean_object* v_k_1047_){
_start:
{
if (lean_ptr_tag(v_e_1045_) == 4)
{
lean_object* v_toBind_1048_; lean_object* v_declName_1049_; lean_object* v_us_1050_; lean_object* v_getEnv_1051_; lean_object* v___f_1052_; lean_object* v___x_1053_; 
v_toBind_1048_ = lean_ctor_get(v_inst_1042_, 1);
lean_inc_n(v_toBind_1048_, 2);
v_declName_1049_ = lean_ctor_get(v_e_1045_, 0);
lean_inc(v_declName_1049_);
v_us_1050_ = lean_ctor_get(v_e_1045_, 1);
lean_inc(v_us_1050_);
lean_dec_ref_known(v_e_1045_, 2);
v_getEnv_1051_ = lean_ctor_get(v_inst_1043_, 0);
lean_inc(v_getEnv_1051_);
v___f_1052_ = lean_alloc_closure((void*)(l_Lean_matchConstStructure___redArg___lam__1___boxed), 9, 8);
lean_closure_set(v___f_1052_, 0, v_declName_1049_);
lean_closure_set(v___f_1052_, 1, v_failK_1046_);
lean_closure_set(v___f_1052_, 2, v_k_1047_);
lean_closure_set(v___f_1052_, 3, v_us_1050_);
lean_closure_set(v___f_1052_, 4, v_inst_1042_);
lean_closure_set(v___f_1052_, 5, v_inst_1043_);
lean_closure_set(v___f_1052_, 6, v_inst_1044_);
lean_closure_set(v___f_1052_, 7, v_toBind_1048_);
v___x_1053_ = lean_apply_4(v_toBind_1048_, lean_box(0), lean_box(0), v_getEnv_1051_, v___f_1052_);
return v___x_1053_;
}
else
{
lean_object* v___x_1054_; lean_object* v___x_1055_; 
lean_dec(v_k_1047_);
lean_dec_ref(v_e_1045_);
lean_dec_ref(v_inst_1044_);
lean_dec_ref(v_inst_1043_);
lean_dec_ref(v_inst_1042_);
v___x_1054_ = lean_box(0);
v___x_1055_ = lean_apply_1(v_failK_1046_, v___x_1054_);
return v___x_1055_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_matchConstNonRecStructure___redArg___lam__1(lean_object* v_declName_1056_, lean_object* v_failK_1057_, lean_object* v_k_1058_, lean_object* v_us_1059_, lean_object* v_inst_1060_, lean_object* v_inst_1061_, lean_object* v_inst_1062_, lean_object* v_toBind_1063_, lean_object* v_____do__lift_1064_){
_start:
{
uint8_t v___x_1071_; lean_object* v___x_1072_; 
v___x_1071_ = 0;
v___x_1072_ = l_Lean_Environment_find_x3f(v_____do__lift_1064_, v_declName_1056_, v___x_1071_);
if (!lean_is_scalar(v___x_1072_))
{
lean_object* v_val_1075_; 
v_val_1075_ = lean_ctor_get(v___x_1072_, 0);
lean_inc(v_val_1075_);
lean_dec_ref_known(v___x_1072_, 1);
if (lean_obj_tag(v_val_1075_) == 5)
{
lean_object* v_val_1076_; uint8_t v_isRec_1077_; 
v_val_1076_ = lean_ctor_get(v_val_1075_, 0);
lean_inc_ref(v_val_1076_);
lean_dec_ref_known(v_val_1075_, 1);
v_isRec_1077_ = lean_ctor_get_uint8(v_val_1076_, sizeof(void*)*6);
if (v_isRec_1077_ == 0)
{
lean_object* v_numIndices_1078_; lean_object* v_ctors_1079_; lean_object* v___x_1080_; uint8_t v___x_1081_; 
v_numIndices_1078_ = lean_ctor_get(v_val_1076_, 2);
v_ctors_1079_ = lean_ctor_get(v_val_1076_, 4);
v___x_1080_ = lean_unsigned_to_nat(0u);
v___x_1081_ = lean_nat_dec_eq(v_numIndices_1078_, v___x_1080_);
if (v___x_1081_ == 0)
{
lean_dec_ref(v_val_1076_);
lean_dec(v_toBind_1063_);
lean_dec_ref(v_inst_1062_);
lean_dec_ref(v_inst_1061_);
lean_dec_ref(v_inst_1060_);
lean_dec(v_us_1059_);
lean_dec(v_k_1058_);
goto v___jp_1065_;
}
else
{
if (lean_obj_tag(v_ctors_1079_) == 1)
{
lean_object* v_tail_1082_; 
v_tail_1082_ = lean_ctor_get(v_ctors_1079_, 1);
if (lean_obj_tag(v_tail_1082_) == 0)
{
lean_object* v_head_1083_; lean_object* v___f_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; 
v_head_1083_ = lean_ctor_get(v_ctors_1079_, 0);
lean_inc(v_head_1083_);
v___f_1084_ = lean_alloc_closure((void*)(l_Lean_matchConstStructure___redArg___lam__0), 5, 4);
lean_closure_set(v___f_1084_, 0, v_k_1058_);
lean_closure_set(v___f_1084_, 1, v_val_1076_);
lean_closure_set(v___f_1084_, 2, v_us_1059_);
lean_closure_set(v___f_1084_, 3, v_failK_1057_);
v___x_1085_ = l_Lean_getConstInfo___redArg(v_inst_1060_, v_inst_1061_, v_inst_1062_, v_head_1083_);
v___x_1086_ = lean_apply_4(v_toBind_1063_, lean_box(0), lean_box(0), v___x_1085_, v___f_1084_);
return v___x_1086_;
}
else
{
lean_dec_ref(v_val_1076_);
lean_dec(v_toBind_1063_);
lean_dec_ref(v_inst_1062_);
lean_dec_ref(v_inst_1061_);
lean_dec_ref(v_inst_1060_);
lean_dec(v_us_1059_);
lean_dec(v_k_1058_);
goto v___jp_1068_;
}
}
else
{
lean_dec_ref(v_val_1076_);
lean_dec(v_toBind_1063_);
lean_dec_ref(v_inst_1062_);
lean_dec_ref(v_inst_1061_);
lean_dec_ref(v_inst_1060_);
lean_dec(v_us_1059_);
lean_dec(v_k_1058_);
goto v___jp_1068_;
}
}
}
else
{
lean_dec_ref(v_val_1076_);
lean_dec(v_toBind_1063_);
lean_dec_ref(v_inst_1062_);
lean_dec_ref(v_inst_1061_);
lean_dec_ref(v_inst_1060_);
lean_dec(v_us_1059_);
lean_dec(v_k_1058_);
goto v___jp_1065_;
}
}
else
{
lean_object* v___x_1087_; lean_object* v___x_1088_; 
lean_dec(v_val_1075_);
lean_dec(v_toBind_1063_);
lean_dec_ref(v_inst_1062_);
lean_dec_ref(v_inst_1061_);
lean_dec_ref(v_inst_1060_);
lean_dec(v_us_1059_);
lean_dec(v_k_1058_);
v___x_1087_ = lean_box(0);
v___x_1088_ = lean_apply_1(v_failK_1057_, v___x_1087_);
return v___x_1088_;
}
}
else
{
lean_object* v___x_1073_; lean_object* v___x_1074_; 
lean_dec(v_toBind_1063_);
lean_dec_ref(v_inst_1062_);
lean_dec_ref(v_inst_1061_);
lean_dec_ref(v_inst_1060_);
lean_dec(v_us_1059_);
lean_dec(v_k_1058_);
v___x_1073_ = lean_box(0);
v___x_1074_ = lean_apply_1(v_failK_1057_, v___x_1073_);
return v___x_1074_;
}
v___jp_1065_:
{
lean_object* v___x_1066_; lean_object* v___x_1067_; 
v___x_1066_ = lean_box(0);
v___x_1067_ = lean_apply_1(v_failK_1057_, v___x_1066_);
return v___x_1067_;
}
v___jp_1068_:
{
lean_object* v___x_1069_; lean_object* v___x_1070_; 
v___x_1069_ = lean_box(0);
v___x_1070_ = lean_apply_1(v_failK_1057_, v___x_1069_);
return v___x_1070_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_matchConstNonRecStructure___redArg___lam__1___boxed(lean_object* v_declName_1089_, lean_object* v_failK_1090_, lean_object* v_k_1091_, lean_object* v_us_1092_, lean_object* v_inst_1093_, lean_object* v_inst_1094_, lean_object* v_inst_1095_, lean_object* v_toBind_1096_, lean_object* v_____do__lift_1097_){
_start:
{
lean_object* v_res_1098_; 
v_res_1098_ = l_Lean_matchConstNonRecStructure___redArg___lam__1(v_declName_1089_, v_failK_1090_, v_k_1091_, v_us_1092_, v_inst_1093_, v_inst_1094_, v_inst_1095_, v_toBind_1096_, v_____do__lift_1097_);
lean_dec_ref(v_____do__lift_1097_);
lean_dec(v_declName_1089_);
return v_res_1098_;
}
}
LEAN_EXPORT lean_object* l_Lean_matchConstNonRecStructure___redArg(lean_object* v_inst_1099_, lean_object* v_inst_1100_, lean_object* v_inst_1101_, lean_object* v_e_1102_, lean_object* v_failK_1103_, lean_object* v_k_1104_){
_start:
{
if (lean_ptr_tag(v_e_1102_) == 4)
{
lean_object* v_toBind_1105_; lean_object* v_declName_1106_; lean_object* v_us_1107_; lean_object* v_getEnv_1108_; lean_object* v___f_1109_; lean_object* v___x_1110_; 
v_toBind_1105_ = lean_ctor_get(v_inst_1099_, 1);
lean_inc_n(v_toBind_1105_, 2);
v_declName_1106_ = lean_ctor_get(v_e_1102_, 0);
lean_inc(v_declName_1106_);
v_us_1107_ = lean_ctor_get(v_e_1102_, 1);
lean_inc(v_us_1107_);
lean_dec_ref_known(v_e_1102_, 2);
v_getEnv_1108_ = lean_ctor_get(v_inst_1100_, 0);
lean_inc(v_getEnv_1108_);
v___f_1109_ = lean_alloc_closure((void*)(l_Lean_matchConstNonRecStructure___redArg___lam__1___boxed), 9, 8);
lean_closure_set(v___f_1109_, 0, v_declName_1106_);
lean_closure_set(v___f_1109_, 1, v_failK_1103_);
lean_closure_set(v___f_1109_, 2, v_k_1104_);
lean_closure_set(v___f_1109_, 3, v_us_1107_);
lean_closure_set(v___f_1109_, 4, v_inst_1099_);
lean_closure_set(v___f_1109_, 5, v_inst_1100_);
lean_closure_set(v___f_1109_, 6, v_inst_1101_);
lean_closure_set(v___f_1109_, 7, v_toBind_1105_);
v___x_1110_ = lean_apply_4(v_toBind_1105_, lean_box(0), lean_box(0), v_getEnv_1108_, v___f_1109_);
return v___x_1110_;
}
else
{
lean_object* v___x_1111_; lean_object* v___x_1112_; 
lean_dec(v_k_1104_);
lean_dec_ref(v_e_1102_);
lean_dec_ref(v_inst_1101_);
lean_dec_ref(v_inst_1100_);
lean_dec_ref(v_inst_1099_);
v___x_1111_ = lean_box(0);
v___x_1112_ = lean_apply_1(v_failK_1103_, v___x_1111_);
return v___x_1112_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_matchConstNonRecStructure(lean_object* v_m_1113_, lean_object* v_00_u03b1_1114_, lean_object* v_inst_1115_, lean_object* v_inst_1116_, lean_object* v_inst_1117_, lean_object* v_e_1118_, lean_object* v_failK_1119_, lean_object* v_k_1120_){
_start:
{
if (lean_ptr_tag(v_e_1118_) == 4)
{
lean_object* v_toBind_1121_; lean_object* v_declName_1122_; lean_object* v_us_1123_; lean_object* v_getEnv_1124_; lean_object* v___f_1125_; lean_object* v___x_1126_; 
v_toBind_1121_ = lean_ctor_get(v_inst_1115_, 1);
lean_inc_n(v_toBind_1121_, 2);
v_declName_1122_ = lean_ctor_get(v_e_1118_, 0);
lean_inc(v_declName_1122_);
v_us_1123_ = lean_ctor_get(v_e_1118_, 1);
lean_inc(v_us_1123_);
lean_dec_ref_known(v_e_1118_, 2);
v_getEnv_1124_ = lean_ctor_get(v_inst_1116_, 0);
lean_inc(v_getEnv_1124_);
v___f_1125_ = lean_alloc_closure((void*)(l_Lean_matchConstNonRecStructure___redArg___lam__1___boxed), 9, 8);
lean_closure_set(v___f_1125_, 0, v_declName_1122_);
lean_closure_set(v___f_1125_, 1, v_failK_1119_);
lean_closure_set(v___f_1125_, 2, v_k_1120_);
lean_closure_set(v___f_1125_, 3, v_us_1123_);
lean_closure_set(v___f_1125_, 4, v_inst_1115_);
lean_closure_set(v___f_1125_, 5, v_inst_1116_);
lean_closure_set(v___f_1125_, 6, v_inst_1117_);
lean_closure_set(v___f_1125_, 7, v_toBind_1121_);
v___x_1126_ = lean_apply_4(v_toBind_1121_, lean_box(0), lean_box(0), v_getEnv_1124_, v___f_1125_);
return v___x_1126_;
}
else
{
lean_object* v___x_1127_; lean_object* v___x_1128_; 
lean_dec(v_k_1120_);
lean_dec_ref(v_e_1118_);
lean_dec_ref(v_inst_1117_);
lean_dec_ref(v_inst_1116_);
lean_dec_ref(v_inst_1115_);
v___x_1127_ = lean_box(0);
v___x_1128_ = lean_apply_1(v_failK_1119_, v___x_1127_);
return v___x_1128_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_hasCompileError___boxed(lean_object* v_env_1131_, lean_object* v_constName_1132_){
_start:
{
uint8_t v_res_1133_; lean_object* v_r_1134_; 
v_res_1133_ = lean_has_compile_error(v_env_1131_, v_constName_1132_);
lean_dec(v_constName_1132_);
lean_dec_ref(v_env_1131_);
v_r_1134_ = lean_box(v_res_1133_);
return v_r_1134_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___redArg___lam__0(lean_object* v___x_1135_, lean_object* v_____r_1136_){
_start:
{
lean_object* v___x_1137_; 
v___x_1137_ = l_Lean_Elab_throwAbortCommand___redArg(v___x_1135_);
return v___x_1137_;
}
}
static lean_object* _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___redArg___lam__1___closed__1(void){
_start:
{
lean_object* v___x_1139_; lean_object* v___x_1140_; 
v___x_1139_ = ((lean_object*)(l___private_Lean_MonadEnv_0__Lean_throwCompileError___redArg___lam__1___closed__0));
v___x_1140_ = l_Lean_stringToMessageData(v___x_1139_);
return v___x_1140_;
}
}
static lean_object* _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___redArg___lam__1___closed__3(void){
_start:
{
lean_object* v___x_1142_; lean_object* v___x_1143_; 
v___x_1142_ = ((lean_object*)(l___private_Lean_MonadEnv_0__Lean_throwCompileError___redArg___lam__1___closed__2));
v___x_1143_ = l_Lean_stringToMessageData(v___x_1142_);
return v___x_1143_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___redArg___lam__1(lean_object* v___x_1144_, lean_object* v___x_1145_, lean_object* v_constName_1146_, lean_object* v_inst_1147_, lean_object* v_inst_1148_, lean_object* v_toBind_1149_, lean_object* v___f_1150_, lean_object* v_____do__lift_1151_){
_start:
{
lean_object* v___x_1152_; lean_object* v___x_1153_; uint8_t v___x_1154_; 
v___x_1152_ = l_Lean_meta_restrict;
v___x_1153_ = l_Lean_Option_get___redArg(v___x_1144_, v_____do__lift_1151_, v___x_1152_);
v___x_1154_ = lean_unbox(v___x_1153_);
lean_dec(v___x_1153_);
if (v___x_1154_ == 0)
{
lean_object* v___x_1155_; 
lean_dec(v___f_1150_);
lean_dec(v_toBind_1149_);
lean_dec_ref(v_inst_1148_);
lean_dec_ref(v_inst_1147_);
lean_dec(v_constName_1146_);
v___x_1155_ = l_Lean_Elab_throwAbortCommand___redArg(v___x_1145_);
return v___x_1155_;
}
else
{
lean_object* v___x_1156_; uint8_t v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; 
lean_dec_ref(v___x_1145_);
v___x_1156_ = lean_obj_once(&l___private_Lean_MonadEnv_0__Lean_throwCompileError___redArg___lam__1___closed__1, &l___private_Lean_MonadEnv_0__Lean_throwCompileError___redArg___lam__1___closed__1_once, _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___redArg___lam__1___closed__1);
v___x_1157_ = 0;
v___x_1158_ = l_Lean_MessageData_ofConstName(v_constName_1146_, v___x_1157_);
v___x_1159_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1159_, 0, v___x_1156_);
lean_ctor_set(v___x_1159_, 1, v___x_1158_);
v___x_1160_ = lean_obj_once(&l___private_Lean_MonadEnv_0__Lean_throwCompileError___redArg___lam__1___closed__3, &l___private_Lean_MonadEnv_0__Lean_throwCompileError___redArg___lam__1___closed__3_once, _init_l___private_Lean_MonadEnv_0__Lean_throwCompileError___redArg___lam__1___closed__3);
v___x_1161_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1161_, 0, v___x_1159_);
lean_ctor_set(v___x_1161_, 1, v___x_1160_);
v___x_1162_ = l_Lean_throwError___redArg(v_inst_1147_, v_inst_1148_, v___x_1161_);
v___x_1163_ = lean_apply_4(v_toBind_1149_, lean_box(0), lean_box(0), v___x_1162_, v___f_1150_);
return v___x_1163_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___redArg___lam__1___boxed(lean_object* v___x_1164_, lean_object* v___x_1165_, lean_object* v_constName_1166_, lean_object* v_inst_1167_, lean_object* v_inst_1168_, lean_object* v_toBind_1169_, lean_object* v___f_1170_, lean_object* v_____do__lift_1171_){
_start:
{
lean_object* v_res_1172_; 
v_res_1172_ = l___private_Lean_MonadEnv_0__Lean_throwCompileError___redArg___lam__1(v___x_1164_, v___x_1165_, v_constName_1166_, v_inst_1167_, v_inst_1168_, v_toBind_1169_, v___f_1170_, v_____do__lift_1171_);
lean_dec_ref(v_____do__lift_1171_);
return v_res_1172_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError___redArg(lean_object* v_inst_1173_, lean_object* v_inst_1174_, lean_object* v_inst_1175_, lean_object* v_constName_1176_){
_start:
{
lean_object* v___x_1177_; lean_object* v_toBind_1178_; lean_object* v_getOptions_1179_; lean_object* v_toMonadExceptOf_1180_; lean_object* v___x_1181_; lean_object* v___f_1182_; lean_object* v___f_1183_; lean_object* v___x_1184_; 
v___x_1177_ = l_Lean_KVMap_instValueBool;
v_toBind_1178_ = lean_ctor_get(v_inst_1173_, 1);
lean_inc_n(v_toBind_1178_, 2);
v_getOptions_1179_ = lean_ctor_get(v_inst_1175_, 0);
lean_inc(v_getOptions_1179_);
lean_dec_ref(v_inst_1175_);
v_toMonadExceptOf_1180_ = lean_ctor_get(v_inst_1174_, 0);
lean_inc_ref(v_toMonadExceptOf_1180_);
v___x_1181_ = l_instMonadExceptOfMonadExceptOf___redArg(v_toMonadExceptOf_1180_);
lean_inc_ref(v___x_1181_);
v___f_1182_ = lean_alloc_closure((void*)(l___private_Lean_MonadEnv_0__Lean_throwCompileError___redArg___lam__0), 2, 1);
lean_closure_set(v___f_1182_, 0, v___x_1181_);
v___f_1183_ = lean_alloc_closure((void*)(l___private_Lean_MonadEnv_0__Lean_throwCompileError___redArg___lam__1___boxed), 8, 7);
lean_closure_set(v___f_1183_, 0, v___x_1177_);
lean_closure_set(v___f_1183_, 1, v___x_1181_);
lean_closure_set(v___f_1183_, 2, v_constName_1176_);
lean_closure_set(v___f_1183_, 3, v_inst_1173_);
lean_closure_set(v___f_1183_, 4, v_inst_1174_);
lean_closure_set(v___f_1183_, 5, v_toBind_1178_);
lean_closure_set(v___f_1183_, 6, v___f_1182_);
v___x_1184_ = lean_apply_4(v_toBind_1178_, lean_box(0), lean_box(0), v_getOptions_1179_, v___f_1183_);
return v___x_1184_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_MonadEnv_0__Lean_throwCompileError(lean_object* v_m_1185_, lean_object* v_00_u03b1_1186_, lean_object* v_inst_1187_, lean_object* v_inst_1188_, lean_object* v_inst_1189_, lean_object* v_constName_1190_){
_start:
{
lean_object* v___x_1191_; 
v___x_1191_ = l___private_Lean_MonadEnv_0__Lean_throwCompileError___redArg(v_inst_1187_, v_inst_1188_, v_inst_1189_, v_constName_1190_);
return v___x_1191_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalConst___redArg___lam__0(lean_object* v_____do__lift_1192_, lean_object* v_constName_1193_, uint8_t v_checkMeta_1194_, lean_object* v_inst_1195_, lean_object* v_inst_1196_, lean_object* v___x_1197_, lean_object* v_____do__lift_1198_){
_start:
{
lean_object* v___x_1199_; lean_object* v___x_1200_; 
{
struct lean_results_1 _res = l_Lean_Environment_evalConst___redArg(v_____do__lift_1192_, v_____do__lift_1198_, v_constName_1193_, v_checkMeta_1194_);
v___x_1199_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1199_, 0, _res.v0);
}
v___x_1200_ = l_Lean_ofExcept___redArg(v_inst_1195_, v_inst_1196_, v___x_1197_, v___x_1199_);
return v___x_1200_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalConst___redArg___lam__0___boxed(lean_object* v_____do__lift_1201_, lean_object* v_constName_1202_, lean_object* v_checkMeta_1203_, lean_object* v_inst_1204_, lean_object* v_inst_1205_, lean_object* v___x_1206_, lean_object* v_____do__lift_1207_){
_start:
{
uint8_t v_checkMeta_boxed_1208_; lean_object* v_res_1209_; 
v_checkMeta_boxed_1208_ = lean_unbox(v_checkMeta_1203_);
v_res_1209_ = l_Lean_evalConst___redArg___lam__0(v_____do__lift_1201_, v_constName_1202_, v_checkMeta_boxed_1208_, v_inst_1204_, v_inst_1205_, v___x_1206_, v_____do__lift_1207_);
lean_dec_ref(v_____do__lift_1207_);
lean_dec(v_constName_1202_);
lean_dec_ref(v_____do__lift_1201_);
return v_res_1209_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalConst___redArg___lam__1(lean_object* v_inst_1210_, lean_object* v_constName_1211_, uint8_t v_checkMeta_1212_, lean_object* v_inst_1213_, lean_object* v_inst_1214_, lean_object* v___x_1215_, lean_object* v_toBind_1216_, lean_object* v_____do__lift_1217_){
_start:
{
lean_object* v_getOptions_1218_; lean_object* v___x_1219_; lean_object* v___f_1220_; lean_object* v___x_1221_; 
v_getOptions_1218_ = lean_ctor_get(v_inst_1210_, 0);
lean_inc(v_getOptions_1218_);
lean_dec_ref(v_inst_1210_);
v___x_1219_ = lean_box(v_checkMeta_1212_);
v___f_1220_ = lean_alloc_closure((void*)(l_Lean_evalConst___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_1220_, 0, v_____do__lift_1217_);
lean_closure_set(v___f_1220_, 1, v_constName_1211_);
lean_closure_set(v___f_1220_, 2, v___x_1219_);
lean_closure_set(v___f_1220_, 3, v_inst_1213_);
lean_closure_set(v___f_1220_, 4, v_inst_1214_);
lean_closure_set(v___f_1220_, 5, v___x_1215_);
v___x_1221_ = lean_apply_4(v_toBind_1216_, lean_box(0), lean_box(0), v_getOptions_1218_, v___f_1220_);
return v___x_1221_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalConst___redArg___lam__1___boxed(lean_object* v_inst_1222_, lean_object* v_constName_1223_, lean_object* v_checkMeta_1224_, lean_object* v_inst_1225_, lean_object* v_inst_1226_, lean_object* v___x_1227_, lean_object* v_toBind_1228_, lean_object* v_____do__lift_1229_){
_start:
{
uint8_t v_checkMeta_boxed_1230_; lean_object* v_res_1231_; 
v_checkMeta_boxed_1230_ = lean_unbox(v_checkMeta_1224_);
v_res_1231_ = l_Lean_evalConst___redArg___lam__1(v_inst_1222_, v_constName_1223_, v_checkMeta_boxed_1230_, v_inst_1225_, v_inst_1226_, v___x_1227_, v_toBind_1228_, v_____do__lift_1229_);
return v_res_1231_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalConst___redArg___lam__2(lean_object* v_toBind_1232_, lean_object* v_getEnv_1233_, lean_object* v___f_1234_, lean_object* v_____r_1235_){
_start:
{
lean_object* v___x_1236_; 
v___x_1236_ = lean_apply_4(v_toBind_1232_, lean_box(0), lean_box(0), v_getEnv_1233_, v___f_1234_);
return v___x_1236_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalConst___redArg___lam__3(lean_object* v_constName_1237_, lean_object* v_toBind_1238_, lean_object* v_getEnv_1239_, lean_object* v___f_1240_, lean_object* v_inst_1241_, lean_object* v_inst_1242_, lean_object* v_inst_1243_, lean_object* v___f_1244_, lean_object* v_____do__lift_1245_){
_start:
{
uint8_t v___x_1246_; 
v___x_1246_ = lean_has_compile_error(v_____do__lift_1245_, v_constName_1237_);
if (v___x_1246_ == 0)
{
lean_object* v___x_1247_; 
lean_dec(v___f_1244_);
lean_dec_ref(v_inst_1243_);
lean_dec_ref(v_inst_1242_);
lean_dec_ref(v_inst_1241_);
lean_dec(v_constName_1237_);
v___x_1247_ = lean_apply_4(v_toBind_1238_, lean_box(0), lean_box(0), v_getEnv_1239_, v___f_1240_);
return v___x_1247_;
}
else
{
lean_object* v___x_1248_; lean_object* v___x_1249_; 
lean_dec(v___f_1240_);
lean_dec(v_getEnv_1239_);
v___x_1248_ = l___private_Lean_MonadEnv_0__Lean_throwCompileError___redArg(v_inst_1241_, v_inst_1242_, v_inst_1243_, v_constName_1237_);
v___x_1249_ = lean_apply_4(v_toBind_1238_, lean_box(0), lean_box(0), v___x_1248_, v___f_1244_);
return v___x_1249_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_evalConst___redArg___lam__3___boxed(lean_object* v_constName_1250_, lean_object* v_toBind_1251_, lean_object* v_getEnv_1252_, lean_object* v___f_1253_, lean_object* v_inst_1254_, lean_object* v_inst_1255_, lean_object* v_inst_1256_, lean_object* v___f_1257_, lean_object* v_____do__lift_1258_){
_start:
{
lean_object* v_res_1259_; 
v_res_1259_ = l_Lean_evalConst___redArg___lam__3(v_constName_1250_, v_toBind_1251_, v_getEnv_1252_, v___f_1253_, v_inst_1254_, v_inst_1255_, v_inst_1256_, v___f_1257_, v_____do__lift_1258_);
lean_dec_ref(v_____do__lift_1258_);
return v_res_1259_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalConst___redArg(lean_object* v_inst_1261_, lean_object* v_inst_1262_, lean_object* v_inst_1263_, lean_object* v_inst_1264_, lean_object* v_constName_1265_, uint8_t v_checkMeta_1266_){
_start:
{
lean_object* v_toBind_1267_; lean_object* v_getEnv_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v___f_1271_; lean_object* v___f_1272_; lean_object* v___f_1273_; lean_object* v___x_1274_; 
v_toBind_1267_ = lean_ctor_get(v_inst_1261_, 1);
lean_inc_n(v_toBind_1267_, 4);
v_getEnv_1268_ = lean_ctor_get(v_inst_1262_, 0);
lean_inc_n(v_getEnv_1268_, 3);
lean_dec_ref(v_inst_1262_);
v___x_1269_ = ((lean_object*)(l_Lean_evalConst___redArg___closed__0));
v___x_1270_ = lean_box(v_checkMeta_1266_);
lean_inc_ref(v_inst_1263_);
lean_inc_ref(v_inst_1261_);
lean_inc(v_constName_1265_);
lean_inc_ref(v_inst_1264_);
v___f_1271_ = lean_alloc_closure((void*)(l_Lean_evalConst___redArg___lam__1___boxed), 8, 7);
lean_closure_set(v___f_1271_, 0, v_inst_1264_);
lean_closure_set(v___f_1271_, 1, v_constName_1265_);
lean_closure_set(v___f_1271_, 2, v___x_1270_);
lean_closure_set(v___f_1271_, 3, v_inst_1261_);
lean_closure_set(v___f_1271_, 4, v_inst_1263_);
lean_closure_set(v___f_1271_, 5, v___x_1269_);
lean_closure_set(v___f_1271_, 6, v_toBind_1267_);
lean_inc_ref(v___f_1271_);
v___f_1272_ = lean_alloc_closure((void*)(l_Lean_evalConst___redArg___lam__2), 4, 3);
lean_closure_set(v___f_1272_, 0, v_toBind_1267_);
lean_closure_set(v___f_1272_, 1, v_getEnv_1268_);
lean_closure_set(v___f_1272_, 2, v___f_1271_);
v___f_1273_ = lean_alloc_closure((void*)(l_Lean_evalConst___redArg___lam__3___boxed), 9, 8);
lean_closure_set(v___f_1273_, 0, v_constName_1265_);
lean_closure_set(v___f_1273_, 1, v_toBind_1267_);
lean_closure_set(v___f_1273_, 2, v_getEnv_1268_);
lean_closure_set(v___f_1273_, 3, v___f_1271_);
lean_closure_set(v___f_1273_, 4, v_inst_1261_);
lean_closure_set(v___f_1273_, 5, v_inst_1263_);
lean_closure_set(v___f_1273_, 6, v_inst_1264_);
lean_closure_set(v___f_1273_, 7, v___f_1272_);
v___x_1274_ = lean_apply_4(v_toBind_1267_, lean_box(0), lean_box(0), v_getEnv_1268_, v___f_1273_);
return v___x_1274_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalConst___redArg___boxed(lean_object* v_inst_1275_, lean_object* v_inst_1276_, lean_object* v_inst_1277_, lean_object* v_inst_1278_, lean_object* v_constName_1279_, lean_object* v_checkMeta_1280_){
_start:
{
uint8_t v_checkMeta_boxed_1281_; lean_object* v_res_1282_; 
v_checkMeta_boxed_1281_ = lean_unbox(v_checkMeta_1280_);
v_res_1282_ = l_Lean_evalConst___redArg(v_inst_1275_, v_inst_1276_, v_inst_1277_, v_inst_1278_, v_constName_1279_, v_checkMeta_boxed_1281_);
return v_res_1282_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalConst(lean_object* v_m_1283_, lean_object* v_inst_1284_, lean_object* v_inst_1285_, lean_object* v_inst_1286_, lean_object* v_inst_1287_, lean_object* v_00_u03b1_1288_, lean_object* v_constName_1289_, uint8_t v_checkMeta_1290_){
_start:
{
lean_object* v___x_1291_; 
v___x_1291_ = l_Lean_evalConst___redArg(v_inst_1284_, v_inst_1285_, v_inst_1286_, v_inst_1287_, v_constName_1289_, v_checkMeta_1290_);
return v___x_1291_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalConst___boxed(lean_object* v_m_1292_, lean_object* v_inst_1293_, lean_object* v_inst_1294_, lean_object* v_inst_1295_, lean_object* v_inst_1296_, lean_object* v_00_u03b1_1297_, lean_object* v_constName_1298_, lean_object* v_checkMeta_1299_){
_start:
{
uint8_t v_checkMeta_boxed_1300_; lean_object* v_res_1301_; 
v_checkMeta_boxed_1300_ = lean_unbox(v_checkMeta_1299_);
v_res_1301_ = l_Lean_evalConst(v_m_1292_, v_inst_1293_, v_inst_1294_, v_inst_1295_, v_inst_1296_, v_00_u03b1_1297_, v_constName_1298_, v_checkMeta_boxed_1300_);
return v_res_1301_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalConstCheck___redArg___lam__0(lean_object* v_____do__lift_1302_, lean_object* v_typeName_1303_, lean_object* v_constName_1304_, lean_object* v_inst_1305_, lean_object* v_inst_1306_, lean_object* v___x_1307_, lean_object* v_____do__lift_1308_){
_start:
{
lean_object* v___x_1309_; lean_object* v___x_1310_; 
{
struct lean_results_1 _res = l_Lean_Environment_evalConstCheck___redArg(v_____do__lift_1302_, v_____do__lift_1308_, v_typeName_1303_, v_constName_1304_);
v___x_1309_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1309_, 0, _res.v0);
}
v___x_1310_ = l_Lean_ofExcept___redArg(v_inst_1305_, v_inst_1306_, v___x_1307_, v___x_1309_);
return v___x_1310_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalConstCheck___redArg___lam__0___boxed(lean_object* v_____do__lift_1311_, lean_object* v_typeName_1312_, lean_object* v_constName_1313_, lean_object* v_inst_1314_, lean_object* v_inst_1315_, lean_object* v___x_1316_, lean_object* v_____do__lift_1317_){
_start:
{
lean_object* v_res_1318_; 
v_res_1318_ = l_Lean_evalConstCheck___redArg___lam__0(v_____do__lift_1311_, v_typeName_1312_, v_constName_1313_, v_inst_1314_, v_inst_1315_, v___x_1316_, v_____do__lift_1317_);
lean_dec_ref(v_____do__lift_1317_);
lean_dec_ref(v_____do__lift_1311_);
return v_res_1318_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalConstCheck___redArg___lam__1(lean_object* v_inst_1319_, lean_object* v_typeName_1320_, lean_object* v_constName_1321_, lean_object* v_inst_1322_, lean_object* v_inst_1323_, lean_object* v___x_1324_, lean_object* v_toBind_1325_, lean_object* v_____do__lift_1326_){
_start:
{
lean_object* v_getOptions_1327_; lean_object* v___f_1328_; lean_object* v___x_1329_; 
v_getOptions_1327_ = lean_ctor_get(v_inst_1319_, 0);
lean_inc(v_getOptions_1327_);
lean_dec_ref(v_inst_1319_);
v___f_1328_ = lean_alloc_closure((void*)(l_Lean_evalConstCheck___redArg___lam__0___boxed), 7, 6);
lean_closure_set(v___f_1328_, 0, v_____do__lift_1326_);
lean_closure_set(v___f_1328_, 1, v_typeName_1320_);
lean_closure_set(v___f_1328_, 2, v_constName_1321_);
lean_closure_set(v___f_1328_, 3, v_inst_1322_);
lean_closure_set(v___f_1328_, 4, v_inst_1323_);
lean_closure_set(v___f_1328_, 5, v___x_1324_);
v___x_1329_ = lean_apply_4(v_toBind_1325_, lean_box(0), lean_box(0), v_getOptions_1327_, v___f_1328_);
return v___x_1329_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalConstCheck___redArg(lean_object* v_inst_1330_, lean_object* v_inst_1331_, lean_object* v_inst_1332_, lean_object* v_inst_1333_, lean_object* v_typeName_1334_, lean_object* v_constName_1335_){
_start:
{
lean_object* v_toBind_1336_; lean_object* v_getEnv_1337_; lean_object* v___x_1338_; lean_object* v___f_1339_; lean_object* v___f_1340_; lean_object* v___f_1341_; lean_object* v___x_1342_; 
v_toBind_1336_ = lean_ctor_get(v_inst_1330_, 1);
lean_inc_n(v_toBind_1336_, 4);
v_getEnv_1337_ = lean_ctor_get(v_inst_1331_, 0);
lean_inc_n(v_getEnv_1337_, 3);
lean_dec_ref(v_inst_1331_);
v___x_1338_ = ((lean_object*)(l_Lean_evalConst___redArg___closed__0));
lean_inc_ref(v_inst_1332_);
lean_inc_ref(v_inst_1330_);
lean_inc(v_constName_1335_);
lean_inc_ref(v_inst_1333_);
v___f_1339_ = lean_alloc_closure((void*)(l_Lean_evalConstCheck___redArg___lam__1), 8, 7);
lean_closure_set(v___f_1339_, 0, v_inst_1333_);
lean_closure_set(v___f_1339_, 1, v_typeName_1334_);
lean_closure_set(v___f_1339_, 2, v_constName_1335_);
lean_closure_set(v___f_1339_, 3, v_inst_1330_);
lean_closure_set(v___f_1339_, 4, v_inst_1332_);
lean_closure_set(v___f_1339_, 5, v___x_1338_);
lean_closure_set(v___f_1339_, 6, v_toBind_1336_);
lean_inc_ref(v___f_1339_);
v___f_1340_ = lean_alloc_closure((void*)(l_Lean_evalConst___redArg___lam__2), 4, 3);
lean_closure_set(v___f_1340_, 0, v_toBind_1336_);
lean_closure_set(v___f_1340_, 1, v_getEnv_1337_);
lean_closure_set(v___f_1340_, 2, v___f_1339_);
v___f_1341_ = lean_alloc_closure((void*)(l_Lean_evalConst___redArg___lam__3___boxed), 9, 8);
lean_closure_set(v___f_1341_, 0, v_constName_1335_);
lean_closure_set(v___f_1341_, 1, v_toBind_1336_);
lean_closure_set(v___f_1341_, 2, v_getEnv_1337_);
lean_closure_set(v___f_1341_, 3, v___f_1339_);
lean_closure_set(v___f_1341_, 4, v_inst_1330_);
lean_closure_set(v___f_1341_, 5, v_inst_1332_);
lean_closure_set(v___f_1341_, 6, v_inst_1333_);
lean_closure_set(v___f_1341_, 7, v___f_1340_);
v___x_1342_ = lean_apply_4(v_toBind_1336_, lean_box(0), lean_box(0), v_getEnv_1337_, v___f_1341_);
return v___x_1342_;
}
}
LEAN_EXPORT lean_object* l_Lean_evalConstCheck(lean_object* v_m_1343_, lean_object* v_inst_1344_, lean_object* v_inst_1345_, lean_object* v_inst_1346_, lean_object* v_inst_1347_, lean_object* v_00_u03b1_1348_, lean_object* v_typeName_1349_, lean_object* v_constName_1350_){
_start:
{
lean_object* v___x_1351_; 
v___x_1351_ = l_Lean_evalConstCheck___redArg(v_inst_1344_, v_inst_1345_, v_inst_1346_, v_inst_1347_, v_typeName_1349_, v_constName_1350_);
return v___x_1351_;
}
}
LEAN_EXPORT lean_object* l_Lean_findModuleOf_x3f___redArg___lam__0(lean_object* v___x_1352_, lean_object* v_val_1353_, lean_object* v_toPure_1354_, lean_object* v_____do__lift_1355_){
_start:
{
lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; 
v___x_1356_ = l_Lean_Environment_allImportedModuleNames(v_____do__lift_1355_);
v___x_1357_ = lean_array_get(v___x_1352_, v___x_1356_, v_val_1353_);
lean_dec_ref(v___x_1356_);
v___x_1358_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1358_, 0, v___x_1357_);
v___x_1359_ = lean_apply_2(v_toPure_1354_, lean_box(0), v___x_1358_);
return v___x_1359_;
}
}
LEAN_EXPORT lean_object* l_Lean_findModuleOf_x3f___redArg___lam__0___boxed(lean_object* v___x_1360_, lean_object* v_val_1361_, lean_object* v_toPure_1362_, lean_object* v_____do__lift_1363_){
_start:
{
lean_object* v_res_1364_; 
v_res_1364_ = l_Lean_findModuleOf_x3f___redArg___lam__0(v___x_1360_, v_val_1361_, v_toPure_1362_, v_____do__lift_1363_);
lean_dec_ref(v_____do__lift_1363_);
lean_dec(v_val_1361_);
lean_dec(v___x_1360_);
return v_res_1364_;
}
}
LEAN_EXPORT lean_object* l_Lean_findModuleOf_x3f___redArg___lam__1(lean_object* v_declName_1365_, lean_object* v_toPure_1366_, lean_object* v___x_1367_, lean_object* v_toBind_1368_, lean_object* v_getEnv_1369_, lean_object* v_____do__lift_1370_){
_start:
{
lean_object* v___x_1371_; 
v___x_1371_ = l_Lean_Environment_getModuleIdxFor_x3f(v_____do__lift_1370_, v_declName_1365_);
if (!lean_is_scalar(v___x_1371_))
{
lean_object* v_val_1374_; lean_object* v___f_1375_; lean_object* v___x_1376_; 
v_val_1374_ = lean_ctor_get(v___x_1371_, 0);
lean_inc(v_val_1374_);
lean_dec_ref_known(v___x_1371_, 1);
v___f_1375_ = lean_alloc_closure((void*)(l_Lean_findModuleOf_x3f___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1375_, 0, v___x_1367_);
lean_closure_set(v___f_1375_, 1, v_val_1374_);
lean_closure_set(v___f_1375_, 2, v_toPure_1366_);
v___x_1376_ = lean_apply_4(v_toBind_1368_, lean_box(0), lean_box(0), v_getEnv_1369_, v___f_1375_);
return v___x_1376_;
}
else
{
lean_object* v___x_1372_; lean_object* v___x_1373_; 
lean_dec(v_getEnv_1369_);
lean_dec(v_toBind_1368_);
lean_dec(v___x_1367_);
v___x_1372_ = lean_box(0);
v___x_1373_ = lean_apply_2(v_toPure_1366_, lean_box(0), v___x_1372_);
return v___x_1373_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_findModuleOf_x3f___redArg___lam__1___boxed(lean_object* v_declName_1377_, lean_object* v_toPure_1378_, lean_object* v___x_1379_, lean_object* v_toBind_1380_, lean_object* v_getEnv_1381_, lean_object* v_____do__lift_1382_){
_start:
{
lean_object* v_res_1383_; 
v_res_1383_ = l_Lean_findModuleOf_x3f___redArg___lam__1(v_declName_1377_, v_toPure_1378_, v___x_1379_, v_toBind_1380_, v_getEnv_1381_, v_____do__lift_1382_);
lean_dec_ref(v_____do__lift_1382_);
lean_dec(v_declName_1377_);
return v_res_1383_;
}
}
LEAN_EXPORT lean_object* l_Lean_findModuleOf_x3f___redArg___lam__2(lean_object* v_inst_1384_, lean_object* v_declName_1385_, lean_object* v_toPure_1386_, lean_object* v___x_1387_, lean_object* v_toBind_1388_, lean_object* v_____r_1389_){
_start:
{
lean_object* v_getEnv_1390_; lean_object* v___f_1391_; lean_object* v___x_1392_; 
v_getEnv_1390_ = lean_ctor_get(v_inst_1384_, 0);
lean_inc_n(v_getEnv_1390_, 2);
lean_dec_ref(v_inst_1384_);
lean_inc(v_toBind_1388_);
v___f_1391_ = lean_alloc_closure((void*)(l_Lean_findModuleOf_x3f___redArg___lam__1___boxed), 6, 5);
lean_closure_set(v___f_1391_, 0, v_declName_1385_);
lean_closure_set(v___f_1391_, 1, v_toPure_1386_);
lean_closure_set(v___f_1391_, 2, v___x_1387_);
lean_closure_set(v___f_1391_, 3, v_toBind_1388_);
lean_closure_set(v___f_1391_, 4, v_getEnv_1390_);
v___x_1392_ = lean_apply_4(v_toBind_1388_, lean_box(0), lean_box(0), v_getEnv_1390_, v___f_1391_);
return v___x_1392_;
}
}
LEAN_EXPORT lean_object* l_Lean_findModuleOf_x3f___redArg(lean_object* v_inst_1393_, lean_object* v_inst_1394_, lean_object* v_inst_1395_, lean_object* v_declName_1396_){
_start:
{
lean_object* v_toApplicative_1397_; lean_object* v_toFunctor_1398_; lean_object* v_toBind_1399_; lean_object* v_toPure_1400_; lean_object* v_mapConst_1401_; lean_object* v___x_1402_; lean_object* v___f_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; 
v_toApplicative_1397_ = lean_ctor_get(v_inst_1393_, 0);
v_toFunctor_1398_ = lean_ctor_get(v_toApplicative_1397_, 0);
v_toBind_1399_ = lean_ctor_get(v_inst_1393_, 1);
lean_inc_n(v_toBind_1399_, 2);
v_toPure_1400_ = lean_ctor_get(v_toApplicative_1397_, 1);
v_mapConst_1401_ = lean_ctor_get(v_toFunctor_1398_, 1);
lean_inc(v_mapConst_1401_);
v___x_1402_ = lean_box(0);
lean_inc(v_toPure_1400_);
lean_inc(v_declName_1396_);
lean_inc_ref(v_inst_1394_);
v___f_1403_ = lean_alloc_closure((void*)(l_Lean_findModuleOf_x3f___redArg___lam__2), 6, 5);
lean_closure_set(v___f_1403_, 0, v_inst_1394_);
lean_closure_set(v___f_1403_, 1, v_declName_1396_);
lean_closure_set(v___f_1403_, 2, v_toPure_1400_);
lean_closure_set(v___f_1403_, 3, v___x_1402_);
lean_closure_set(v___f_1403_, 4, v_toBind_1399_);
v___x_1404_ = l_Lean_getConstInfo___redArg(v_inst_1393_, v_inst_1394_, v_inst_1395_, v_declName_1396_);
v___x_1405_ = lean_box(0);
v___x_1406_ = lean_apply_4(v_mapConst_1401_, lean_box(0), lean_box(0), v___x_1405_, v___x_1404_);
v___x_1407_ = lean_apply_4(v_toBind_1399_, lean_box(0), lean_box(0), v___x_1406_, v___f_1403_);
return v___x_1407_;
}
}
LEAN_EXPORT lean_object* l_Lean_findModuleOf_x3f(lean_object* v_m_1408_, lean_object* v_inst_1409_, lean_object* v_inst_1410_, lean_object* v_inst_1411_, lean_object* v_declName_1412_){
_start:
{
lean_object* v___x_1413_; 
v___x_1413_ = l_Lean_findModuleOf_x3f___redArg(v_inst_1409_, v_inst_1410_, v_inst_1411_, v_declName_1412_);
return v___x_1413_;
}
}
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___redArg___lam__0(lean_object* v_toPure_1414_, lean_object* v_____x_1415_){
_start:
{
if (lean_ptr_tag(v_____x_1415_) == 5)
{
lean_object* v_val_1416_; uint8_t v_hasLargeElim_1417_; lean_object* v___x_1418_; lean_object* v___x_1419_; 
v_val_1416_ = lean_ctor_get(v_____x_1415_, 0);
v_hasLargeElim_1417_ = lean_ctor_get_uint8(v_val_1416_, sizeof(void*)*6 + 6);
v___x_1418_ = lean_box(v_hasLargeElim_1417_);
v___x_1419_ = lean_apply_2(v_toPure_1414_, lean_box(0), v___x_1418_);
return v___x_1419_;
}
else
{
uint8_t v___x_1420_; lean_object* v___x_1421_; lean_object* v___x_1422_; 
v___x_1420_ = 0;
v___x_1421_ = lean_box(v___x_1420_);
v___x_1422_ = lean_apply_2(v_toPure_1414_, lean_box(0), v___x_1421_);
return v___x_1422_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___redArg___lam__0___boxed(lean_object* v_toPure_1423_, lean_object* v_____x_1424_){
_start:
{
lean_object* v_res_1425_; 
v_res_1425_ = l_Lean_isLargeEliminating___redArg___lam__0(v_toPure_1423_, v_____x_1424_);
lean_dec_ref(v_____x_1424_);
return v_res_1425_;
}
}
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___redArg(lean_object* v_inst_1426_, lean_object* v_inst_1427_, lean_object* v_inst_1428_, lean_object* v_declName_1429_){
_start:
{
lean_object* v_toApplicative_1430_; lean_object* v_toBind_1431_; lean_object* v_toPure_1432_; lean_object* v___x_1433_; lean_object* v___f_1434_; lean_object* v___x_1435_; 
v_toApplicative_1430_ = lean_ctor_get(v_inst_1426_, 0);
v_toBind_1431_ = lean_ctor_get(v_inst_1426_, 1);
lean_inc(v_toBind_1431_);
v_toPure_1432_ = lean_ctor_get(v_toApplicative_1430_, 1);
lean_inc(v_toPure_1432_);
v___x_1433_ = l_Lean_getConstInfo___redArg(v_inst_1426_, v_inst_1427_, v_inst_1428_, v_declName_1429_);
v___f_1434_ = lean_alloc_closure((void*)(l_Lean_isLargeEliminating___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1434_, 0, v_toPure_1432_);
v___x_1435_ = lean_apply_4(v_toBind_1431_, lean_box(0), lean_box(0), v___x_1433_, v___f_1434_);
return v___x_1435_;
}
}
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating(lean_object* v_m_1436_, lean_object* v_inst_1437_, lean_object* v_inst_1438_, lean_object* v_inst_1439_, lean_object* v_declName_1440_){
_start:
{
lean_object* v___x_1441_; 
v___x_1441_ = l_Lean_isLargeEliminating___redArg(v_inst_1437_, v_inst_1438_, v_inst_1439_, v_declName_1440_);
return v___x_1441_;
}
}
LEAN_EXPORT lean_object* l_Lean_isEnumType___redArg___lam__0(lean_object* v___x_1442_, lean_object* v_toPure_1443_, uint8_t v_isUnsafe_1444_, lean_object* v_____x_1445_){
_start:
{
if (lean_ptr_tag(v_____x_1445_) == 6)
{
lean_object* v_val_1446_; lean_object* v_numFields_1447_; uint8_t v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; 
v_val_1446_ = lean_ctor_get(v_____x_1445_, 0);
v_numFields_1447_ = lean_ctor_get(v_val_1446_, 4);
v___x_1448_ = lean_nat_dec_eq(v_numFields_1447_, v___x_1442_);
v___x_1449_ = lean_box(v___x_1448_);
v___x_1450_ = lean_apply_2(v_toPure_1443_, lean_box(0), v___x_1449_);
return v___x_1450_;
}
else
{
lean_object* v___x_1451_; lean_object* v___x_1452_; 
v___x_1451_ = lean_box(v_isUnsafe_1444_);
v___x_1452_ = lean_apply_2(v_toPure_1443_, lean_box(0), v___x_1451_);
return v___x_1452_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isEnumType___redArg___lam__0___boxed(lean_object* v___x_1453_, lean_object* v_toPure_1454_, lean_object* v_isUnsafe_1455_, lean_object* v_____x_1456_){
_start:
{
uint8_t v_isUnsafe_boxed_1457_; lean_object* v_res_1458_; 
v_isUnsafe_boxed_1457_ = lean_unbox(v_isUnsafe_1455_);
v_res_1458_ = l_Lean_isEnumType___redArg___lam__0(v___x_1453_, v_toPure_1454_, v_isUnsafe_boxed_1457_, v_____x_1456_);
lean_dec_ref(v_____x_1456_);
lean_dec(v___x_1453_);
return v_res_1458_;
}
}
LEAN_EXPORT lean_object* l_Lean_isEnumType___redArg___lam__1(lean_object* v_inst_1459_, lean_object* v_inst_1460_, lean_object* v_inst_1461_, lean_object* v_toBind_1462_, lean_object* v___f_1463_, lean_object* v_ctorName_1464_){
_start:
{
lean_object* v___x_1465_; lean_object* v___x_1466_; 
v___x_1465_ = l_Lean_getConstInfo___redArg(v_inst_1459_, v_inst_1460_, v_inst_1461_, v_ctorName_1464_);
v___x_1466_ = lean_apply_4(v_toBind_1462_, lean_box(0), lean_box(0), v___x_1465_, v___f_1463_);
return v___x_1466_;
}
}
LEAN_EXPORT lean_object* l_Lean_isEnumType___redArg___lam__2(lean_object* v_toPure_1467_, lean_object* v_inst_1468_, lean_object* v_inst_1469_, lean_object* v_inst_1470_, lean_object* v_toBind_1471_, lean_object* v_____do__lift_1472_){
_start:
{
if (lean_ptr_tag(v_____do__lift_1472_) == 5)
{
lean_object* v_val_1473_; lean_object* v_toConstantVal_1474_; lean_object* v_numParams_1475_; lean_object* v_numIndices_1476_; lean_object* v_ctors_1477_; uint8_t v_isRec_1478_; uint8_t v_isUnsafe_1479_; lean_object* v_type_1480_; uint8_t v___x_1481_; 
v_val_1473_ = lean_ctor_get(v_____do__lift_1472_, 0);
lean_inc_ref(v_val_1473_);
lean_dec_ref_known(v_____do__lift_1472_, 1);
v_toConstantVal_1474_ = lean_ctor_get(v_val_1473_, 0);
v_numParams_1475_ = lean_ctor_get(v_val_1473_, 1);
lean_inc(v_numParams_1475_);
v_numIndices_1476_ = lean_ctor_get(v_val_1473_, 2);
lean_inc(v_numIndices_1476_);
v_ctors_1477_ = lean_ctor_get(v_val_1473_, 4);
lean_inc(v_ctors_1477_);
v_isRec_1478_ = lean_ctor_get_uint8(v_val_1473_, sizeof(void*)*6);
v_isUnsafe_1479_ = lean_ctor_get_uint8(v_val_1473_, sizeof(void*)*6 + 1);
v_type_1480_ = lean_ctor_get(v_toConstantVal_1474_, 2);
v___x_1481_ = l_Lean_Expr_isProp(v_type_1480_);
if (v___x_1481_ == 0)
{
lean_object* v___x_1482_; lean_object* v___x_1483_; uint8_t v___x_1484_; 
v___x_1482_ = l_Lean_InductiveVal_numTypeFormers(v_val_1473_);
lean_dec_ref(v_val_1473_);
v___x_1483_ = lean_unsigned_to_nat(1u);
v___x_1484_ = lean_nat_dec_eq(v___x_1482_, v___x_1483_);
lean_dec(v___x_1482_);
if (v___x_1484_ == 0)
{
lean_object* v___x_1485_; lean_object* v___x_1486_; 
lean_dec(v_ctors_1477_);
lean_dec(v_numIndices_1476_);
lean_dec(v_numParams_1475_);
lean_dec(v_toBind_1471_);
lean_dec_ref(v_inst_1470_);
lean_dec_ref(v_inst_1469_);
lean_dec_ref(v_inst_1468_);
v___x_1485_ = lean_box(v___x_1484_);
v___x_1486_ = lean_apply_2(v_toPure_1467_, lean_box(0), v___x_1485_);
return v___x_1486_;
}
else
{
lean_object* v___x_1487_; uint8_t v___x_1488_; 
v___x_1487_ = lean_unsigned_to_nat(0u);
v___x_1488_ = lean_nat_dec_eq(v_numIndices_1476_, v___x_1487_);
lean_dec(v_numIndices_1476_);
if (v___x_1488_ == 0)
{
lean_object* v___x_1489_; lean_object* v___x_1490_; 
lean_dec(v_ctors_1477_);
lean_dec(v_numParams_1475_);
lean_dec(v_toBind_1471_);
lean_dec_ref(v_inst_1470_);
lean_dec_ref(v_inst_1469_);
lean_dec_ref(v_inst_1468_);
v___x_1489_ = lean_box(v___x_1488_);
v___x_1490_ = lean_apply_2(v_toPure_1467_, lean_box(0), v___x_1489_);
return v___x_1490_;
}
else
{
uint8_t v___x_1491_; 
v___x_1491_ = lean_nat_dec_eq(v_numParams_1475_, v___x_1487_);
lean_dec(v_numParams_1475_);
if (v___x_1491_ == 0)
{
lean_object* v___x_1492_; lean_object* v___x_1493_; 
lean_dec(v_ctors_1477_);
lean_dec(v_toBind_1471_);
lean_dec_ref(v_inst_1470_);
lean_dec_ref(v_inst_1469_);
lean_dec_ref(v_inst_1468_);
v___x_1492_ = lean_box(v___x_1491_);
v___x_1493_ = lean_apply_2(v_toPure_1467_, lean_box(0), v___x_1492_);
return v___x_1493_;
}
else
{
uint8_t v___x_1494_; 
v___x_1494_ = l_List_isEmpty___redArg(v_ctors_1477_);
if (v___x_1494_ == 0)
{
if (v_isRec_1478_ == 0)
{
if (v_isUnsafe_1479_ == 0)
{
lean_object* v___x_1495_; lean_object* v___f_1496_; lean_object* v___f_1497_; lean_object* v___x_1498_; 
v___x_1495_ = lean_box(v_isUnsafe_1479_);
v___f_1496_ = lean_alloc_closure((void*)(l_Lean_isEnumType___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1496_, 0, v___x_1487_);
lean_closure_set(v___f_1496_, 1, v_toPure_1467_);
lean_closure_set(v___f_1496_, 2, v___x_1495_);
lean_inc_ref(v_inst_1468_);
v___f_1497_ = lean_alloc_closure((void*)(l_Lean_isEnumType___redArg___lam__1), 6, 5);
lean_closure_set(v___f_1497_, 0, v_inst_1468_);
lean_closure_set(v___f_1497_, 1, v_inst_1469_);
lean_closure_set(v___f_1497_, 2, v_inst_1470_);
lean_closure_set(v___f_1497_, 3, v_toBind_1471_);
lean_closure_set(v___f_1497_, 4, v___f_1496_);
v___x_1498_ = l_List_allM___redArg(v_inst_1468_, v___f_1497_, v_ctors_1477_);
return v___x_1498_;
}
else
{
lean_object* v___x_1499_; lean_object* v___x_1500_; 
lean_dec(v_ctors_1477_);
lean_dec(v_toBind_1471_);
lean_dec_ref(v_inst_1470_);
lean_dec_ref(v_inst_1469_);
lean_dec_ref(v_inst_1468_);
v___x_1499_ = lean_box(v_isRec_1478_);
v___x_1500_ = lean_apply_2(v_toPure_1467_, lean_box(0), v___x_1499_);
return v___x_1500_;
}
}
else
{
lean_object* v___x_1501_; lean_object* v___x_1502_; 
lean_dec(v_ctors_1477_);
lean_dec(v_toBind_1471_);
lean_dec_ref(v_inst_1470_);
lean_dec_ref(v_inst_1469_);
lean_dec_ref(v_inst_1468_);
v___x_1501_ = lean_box(v___x_1494_);
v___x_1502_ = lean_apply_2(v_toPure_1467_, lean_box(0), v___x_1501_);
return v___x_1502_;
}
}
else
{
lean_object* v___x_1503_; lean_object* v___x_1504_; 
lean_dec(v_ctors_1477_);
lean_dec(v_toBind_1471_);
lean_dec_ref(v_inst_1470_);
lean_dec_ref(v_inst_1469_);
lean_dec_ref(v_inst_1468_);
v___x_1503_ = lean_box(v___x_1481_);
v___x_1504_ = lean_apply_2(v_toPure_1467_, lean_box(0), v___x_1503_);
return v___x_1504_;
}
}
}
}
}
else
{
uint8_t v___x_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; 
lean_dec(v_ctors_1477_);
lean_dec(v_numIndices_1476_);
lean_dec(v_numParams_1475_);
lean_dec_ref(v_val_1473_);
lean_dec(v_toBind_1471_);
lean_dec_ref(v_inst_1470_);
lean_dec_ref(v_inst_1469_);
lean_dec_ref(v_inst_1468_);
v___x_1505_ = 0;
v___x_1506_ = lean_box(v___x_1505_);
v___x_1507_ = lean_apply_2(v_toPure_1467_, lean_box(0), v___x_1506_);
return v___x_1507_;
}
}
else
{
uint8_t v___x_1508_; lean_object* v___x_1509_; lean_object* v___x_1510_; 
lean_dec_ref(v_____do__lift_1472_);
lean_dec(v_toBind_1471_);
lean_dec_ref(v_inst_1470_);
lean_dec_ref(v_inst_1469_);
lean_dec_ref(v_inst_1468_);
v___x_1508_ = 0;
v___x_1509_ = lean_box(v___x_1508_);
v___x_1510_ = lean_apply_2(v_toPure_1467_, lean_box(0), v___x_1509_);
return v___x_1510_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isEnumType___redArg(lean_object* v_inst_1511_, lean_object* v_inst_1512_, lean_object* v_inst_1513_, lean_object* v_declName_1514_){
_start:
{
lean_object* v_toApplicative_1515_; lean_object* v_toBind_1516_; lean_object* v_toPure_1517_; lean_object* v___x_1518_; lean_object* v___f_1519_; lean_object* v___x_1520_; 
v_toApplicative_1515_ = lean_ctor_get(v_inst_1511_, 0);
v_toBind_1516_ = lean_ctor_get(v_inst_1511_, 1);
lean_inc_n(v_toBind_1516_, 2);
v_toPure_1517_ = lean_ctor_get(v_toApplicative_1515_, 1);
lean_inc(v_toPure_1517_);
lean_inc_ref(v_inst_1513_);
lean_inc_ref(v_inst_1512_);
lean_inc_ref(v_inst_1511_);
v___x_1518_ = l_Lean_getConstInfo___redArg(v_inst_1511_, v_inst_1512_, v_inst_1513_, v_declName_1514_);
v___f_1519_ = lean_alloc_closure((void*)(l_Lean_isEnumType___redArg___lam__2), 6, 5);
lean_closure_set(v___f_1519_, 0, v_toPure_1517_);
lean_closure_set(v___f_1519_, 1, v_inst_1511_);
lean_closure_set(v___f_1519_, 2, v_inst_1512_);
lean_closure_set(v___f_1519_, 3, v_inst_1513_);
lean_closure_set(v___f_1519_, 4, v_toBind_1516_);
v___x_1520_ = lean_apply_4(v_toBind_1516_, lean_box(0), lean_box(0), v___x_1518_, v___f_1519_);
return v___x_1520_;
}
}
LEAN_EXPORT lean_object* l_Lean_isEnumType(lean_object* v_m_1521_, lean_object* v_inst_1522_, lean_object* v_inst_1523_, lean_object* v_inst_1524_, lean_object* v_declName_1525_){
_start:
{
lean_object* v___x_1526_; 
v___x_1526_ = l_Lean_isEnumType___redArg(v_inst_1522_, v_inst_1523_, v_inst_1524_, v_declName_1525_);
return v___x_1526_;
}
}
lean_object* runtime_initialize_Init_Control_Do(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Exception(uint8_t builtin);
lean_object* runtime_initialize_Lean_Log(uint8_t builtin);
lean_object* runtime_initialize_Lean_AuxRecursor(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_Old(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_MonadEnv(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Control_Do(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Exception(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Log(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_AuxRecursor(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_Old(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_MonadEnv(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Control_Do(uint8_t builtin);
lean_object* initialize_Lean_Elab_Exception(uint8_t builtin);
lean_object* initialize_Lean_Log(uint8_t builtin);
lean_object* initialize_Lean_AuxRecursor(uint8_t builtin);
lean_object* initialize_Lean_Compiler_Old(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_MonadEnv(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Control_Do(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Exception(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Log(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_AuxRecursor(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_Old(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_MonadEnv(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_MonadEnv(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_MonadEnv(builtin);
}
#ifdef __cplusplus
}
#endif
