// Lean compiler output
// Module: Lean.Compiler.LCNF.Bind
// Imports: public import Lean.Compiler.LCNF.InferType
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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Compiler_LCNF_Code_inferParamType(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_FVarIdSet_insert(lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_st_ref_get_field(lean_object*, uint32_t);
lean_object* lean_st_ref_get(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getPurity___redArg(lean_object*);
lean_object* l_Lean_Compiler_LCNF_LCtx_toLocalContext(lean_object*, uint8_t);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
struct lean_results_1 l_Lean_Compiler_LCNF_mkCasesResultType(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_mkAuxParam(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Code_inferType(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_eraseCode___redArg(uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_eraseParam___redArg(uint8_t, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_mkFVar(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_instantiateForall(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
uint8_t l_Lean_isMarkedBorrowed(lean_object*);
lean_object* l_Lean_Expr_fvar___override(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Expr_headBeta(lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_mkAuxLetDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_getArrowArity(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_bind___redArg(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_bind___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_bind(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_bind___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg___closed__0;
static lean_once_cell_t l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg___closed__1;
static lean_once_cell_t l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 59, .m_capacity = 59, .m_length = 58, .m_data = "`Code.bind` failed, it contains an out-of-scope join point"};
static const lean_object* l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__0_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__1;
static const lean_string_object l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "`Code.bind` failed, empty `cases` found"};
static const lean_object* l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__2_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__3;
static const lean_string_object l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "`Code.bind` expected a single return value"};
static const lean_object* l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__4 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__4_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__2(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CompilerM_codeBind(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CompilerM_codeBind___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_instMonadCodeBindCompilerM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_CompilerM_codeBind___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_instMonadCodeBindCompilerM___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_instMonadCodeBindCompilerM___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Compiler_LCNF_instMonadCodeBindCompilerM = (const lean_object*)&l_Lean_Compiler_LCNF_instMonadCodeBindCompilerM___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCodeBindReaderT___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCodeBindReaderT___redArg___lam__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCodeBindReaderT___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCodeBindReaderT___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCodeBindReaderT(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCodeBindStateRefT_x27OfSTWorld___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCodeBindStateRefT_x27OfSTWorld___redArg___lam__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCodeBindStateRefT_x27OfSTWorld___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCodeBindStateRefT_x27OfSTWorld___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCodeBindStateRefT_x27OfSTWorld(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_mkNewParams_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_mkNewParams_go___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_mkNewParams_go___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_mkNewParams_go(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_mkNewParams_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_mkNewParams(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkNewParams___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_isEtaExpandCandidateCore(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isEtaExpandCandidateCore___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_FunDecl_isEtaExpandCandidate(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_isEtaExpandCandidate___boxed(lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_etaExpandCore___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_x"};
static const lean_object* l_Lean_Compiler_LCNF_etaExpandCore___lam__0___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_etaExpandCore___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_etaExpandCore___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_etaExpandCore___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(181, 1, 28, 251, 11, 9, 217, 106)}};
static const lean_object* l_Lean_Compiler_LCNF_etaExpandCore___lam__0___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_etaExpandCore___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_etaExpandCore___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_etaExpandCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_etaExpandCore_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_etaExpandCore_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_etaExpandCore_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_etaExpandCore_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_etaExpandCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_etaExpandCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_etaExpandCore_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_etaExpandCore_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FunDecl_etaExpand(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_etaExpand___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_etaExpand(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_etaExpand___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_bind___redArg(uint8_t v_pu_1_, lean_object* v_inst_2_, lean_object* v_c_3_, lean_object* v_f_4_){
_start:
{
lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_5_ = lean_box(v_pu_1_);
v___x_6_ = lean_apply_3(v_inst_2_, v___x_5_, v_c_3_, v_f_4_);
return v___x_6_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_bind___redArg___boxed(lean_object* v_pu_7_, lean_object* v_inst_8_, lean_object* v_c_9_, lean_object* v_f_10_){
_start:
{
uint8_t v_pu_boxed_11_; lean_object* v_res_12_; 
v_pu_boxed_11_ = lean_unbox(v_pu_7_);
v_res_12_ = l_Lean_Compiler_LCNF_Code_bind___redArg(v_pu_boxed_11_, v_inst_8_, v_c_9_, v_f_10_);
return v_res_12_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_bind(lean_object* v_m_13_, uint8_t v_pu_14_, lean_object* v_inst_15_, lean_object* v_c_16_, lean_object* v_f_17_){
_start:
{
lean_object* v___x_18_; lean_object* v___x_19_; 
v___x_18_ = lean_box(v_pu_14_);
v___x_19_ = lean_apply_3(v_inst_15_, v___x_18_, v_c_16_, v_f_17_);
return v___x_19_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Code_bind___boxed(lean_object* v_m_20_, lean_object* v_pu_21_, lean_object* v_inst_22_, lean_object* v_c_23_, lean_object* v_f_24_){
_start:
{
uint8_t v_pu_boxed_25_; lean_object* v_res_26_; 
v_pu_boxed_25_ = lean_unbox(v_pu_21_);
v_res_26_ = l_Lean_Compiler_LCNF_Code_bind(v_m_20_, v_pu_boxed_25_, v_inst_22_, v_c_23_, v_f_24_);
return v_res_26_;
}
}
static lean_object* _init_l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_27_; 
v___x_27_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_27_;
}
}
static lean_object* _init_l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_28_; lean_object* v___x_29_; 
v___x_28_ = lean_obj_once(&l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg___closed__0, &l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg___closed__0_once, _init_l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg___closed__0);
v___x_29_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_29_, 0, v___x_28_);
return v___x_29_;
}
}
static lean_object* _init_l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg___closed__2(void){
_start:
{
lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; 
v___x_30_ = lean_obj_once(&l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg___closed__1, &l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg___closed__1_once, _init_l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg___closed__1);
v___x_31_ = lean_unsigned_to_nat(0u);
v___x_32_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_32_, 0, v___x_31_);
lean_ctor_set(v___x_32_, 1, v___x_31_);
lean_ctor_set(v___x_32_, 2, v___x_31_);
lean_ctor_set(v___x_32_, 3, v___x_31_);
lean_ctor_set(v___x_32_, 4, v___x_30_);
lean_ctor_set(v___x_32_, 5, v___x_30_);
lean_ctor_set(v___x_32_, 6, v___x_30_);
lean_ctor_set(v___x_32_, 7, v___x_30_);
lean_ctor_set(v___x_32_, 8, v___x_30_);
lean_ctor_set(v___x_32_, 9, v___x_30_);
lean_ctor_set(v___x_32_, 10, v___x_30_);
return v___x_32_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg(lean_object* v_msg_33_, lean_object* v___y_34_, lean_object* v___y_35_, lean_object* v___y_36_, lean_object* v___y_37_){
_start:
{
lean_object* v_ref_39_; uint32_t v_idx_40_; lean_object* v_env_41_; lean_object* v___x_42_; lean_object* v___y_43_; uint8_t v___y_44_; 
v_ref_39_ = lean_ctor_get(v___y_36_, 2);
v_idx_40_ = 0;
v_env_41_ = lean_st_ref_get_field(v___y_37_, v_idx_40_);
v___x_42_ = lean_st_ref_get(v___y_35_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPurity___redArg(v___y_34_);
v___y_43_ = _res.v0;
v___y_44_ = _res.v1;
}
if (v___y_44_ == 0)
{
lean_object* v_lctx_45_; lean_object* v___x_47_; uint8_t v_isShared_48_; uint8_t v_isSharedCheck_59_; 
v_lctx_45_ = lean_ctor_get(v___x_42_, 0);
v_isSharedCheck_59_ = !lean_is_exclusive(v___x_42_);
if (v_isSharedCheck_59_ == 0)
{
lean_object* v_unused_60_; 
v_unused_60_ = lean_ctor_get(v___x_42_, 1);
lean_dec(v_unused_60_);
v___x_47_ = v___x_42_;
v_isShared_48_ = v_isSharedCheck_59_;
goto v_resetjp_46_;
}
else
{
lean_inc(v_lctx_45_);
lean_dec(v___x_42_);
v___x_47_ = lean_box(0);
v_isShared_48_ = v_isSharedCheck_59_;
goto v_resetjp_46_;
}
v_resetjp_46_:
{
uint8_t v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_55_; 
v___x_49_ = lean_unbox(v___y_43_);
lean_dec(v___y_43_);
v___x_50_ = l_Lean_Compiler_LCNF_LCtx_toLocalContext(v_lctx_45_, v___x_49_);
lean_dec_ref(v_lctx_45_);
v___x_51_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_36_);
v___x_52_ = lean_obj_once(&l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg___closed__2, &l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg___closed__2_once, _init_l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg___closed__2);
v___x_53_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_53_, 0, v_env_41_);
lean_ctor_set(v___x_53_, 1, v___x_52_);
lean_ctor_set(v___x_53_, 2, v___x_50_);
lean_ctor_set(v___x_53_, 3, v___x_51_);
if (v_isShared_48_ == 0)
{
lean_ctor_set_tag(v___x_47_, 4);
lean_ctor_set(v___x_47_, 1, v_msg_33_);
lean_ctor_set(v___x_47_, 0, v___x_53_);
v___x_55_ = v___x_47_;
goto v_reusejp_54_;
}
else
{
lean_object* v_reuseFailAlloc_58_; 
v_reuseFailAlloc_58_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_58_, 0, v___x_53_);
lean_ctor_set(v_reuseFailAlloc_58_, 1, v_msg_33_);
v___x_55_ = v_reuseFailAlloc_58_;
goto v_reusejp_54_;
}
v_reusejp_54_:
{
lean_object* v___x_56_; uint8_t v_tag_57_; 
lean_inc(v_ref_39_);
v___x_56_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_56_, 0, v_ref_39_);
lean_ctor_set(v___x_56_, 1, v___x_55_);
v_tag_57_ = 1;
struct lean_results_1 _res = {v___x_56_, v_tag_57_};
return _res;
}
}
}
else
{
uint8_t v_tag_61_; 
lean_dec(v___x_42_);
lean_dec_ref(v_env_41_);
lean_dec_ref(v_msg_33_);
v_tag_61_ = 1;
struct lean_results_1 _res = {v___y_43_, v_tag_61_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg___boxed(lean_object* v_msg_62_, lean_object* v___y_63_, lean_object* v___y_64_, lean_object* v___y_65_, lean_object* v___y_66_, lean_object* v___y_67_){
_start:
{
lean_object* v_res_68_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg(v_msg_62_, v___y_63_, v___y_64_, v___y_65_, v___y_66_);
v_res_68_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_68_, 0, _res.v0);
}
lean_dec(v___y_66_);
lean_dec_ref(v___y_65_);
lean_dec(v___y_64_);
lean_dec_ref(v___y_63_);
return v_res_68_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1(lean_object* v_00_u03b1_69_, lean_object* v_msg_70_, lean_object* v___y_71_, lean_object* v___y_72_, lean_object* v___y_73_, lean_object* v___y_74_, lean_object* v___y_75_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg(v_msg_70_, v___y_72_, v___y_73_, v___y_74_, v___y_75_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___boxed(lean_object* v_00_u03b1_79_, lean_object* v_msg_80_, lean_object* v___y_81_, lean_object* v___y_82_, lean_object* v___y_83_, lean_object* v___y_84_, lean_object* v___y_85_, lean_object* v___y_86_){
_start:
{
lean_object* v_res_87_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1(v_00_u03b1_79_, v_msg_80_, v___y_81_, v___y_82_, v___y_83_, v___y_84_, v___y_85_);
v_res_87_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_87_, 0, _res.v0);
}
lean_dec(v___y_85_);
lean_dec_ref(v___y_84_);
lean_dec(v___y_83_);
lean_dec_ref(v___y_82_);
lean_dec(v___y_81_);
return v_res_87_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__0___redArg(lean_object* v_k_88_, lean_object* v_t_89_){
_start:
{
if (!lean_is_scalar(v_t_89_))
{
lean_object* v_k_90_; lean_object* v_l_91_; lean_object* v_r_92_; uint8_t v___x_93_; 
v_k_90_ = lean_ctor_get(v_t_89_, 1);
v_l_91_ = lean_ctor_get(v_t_89_, 3);
v_r_92_ = lean_ctor_get(v_t_89_, 4);
v___x_93_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_88_, v_k_90_);
switch(v___x_93_)
{
case 0:
{
v_t_89_ = v_l_91_;
goto _start;
}
case 1:
{
uint8_t v___x_95_; 
v___x_95_ = 1;
return v___x_95_;
}
case 2:
{
v_t_89_ = v_r_92_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_97_; 
v___x_97_ = 0;
return v___x_97_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__0___redArg___boxed(lean_object* v_k_98_, lean_object* v_t_99_){
_start:
{
uint8_t v_res_100_; lean_object* v_r_101_; 
v_res_100_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__0___redArg(v_k_98_, v_t_99_);
lean_dec(v_t_99_);
lean_dec(v_k_98_);
v_r_101_ = lean_box(v_res_100_);
return v_r_101_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__1(void){
_start:
{
lean_object* v___x_103_; lean_object* v___x_104_; 
v___x_103_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__0));
v___x_104_ = l_Lean_stringToMessageData(v___x_103_);
return v___x_104_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__3(void){
_start:
{
lean_object* v___x_106_; lean_object* v___x_107_; 
v___x_106_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__2));
v___x_107_ = l_Lean_stringToMessageData(v___x_106_);
return v___x_107_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__5(void){
_start:
{
lean_object* v___x_109_; lean_object* v___x_110_; 
v___x_109_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__4));
v___x_110_ = l_Lean_stringToMessageData(v___x_109_);
return v___x_110_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(uint8_t v_pu_111_, lean_object* v_f_112_, lean_object* v_c_113_, lean_object* v_a_114_, lean_object* v_a_115_, lean_object* v_a_116_, lean_object* v_a_117_, lean_object* v_a_118_){
_start:
{
switch(lean_ptr_tag(v_c_113_))
{
case 0:
{
lean_object* v_decl_120_; lean_object* v_k_121_; lean_object* v___x_123_; uint8_t v_isShared_124_; uint8_t v_isSharedCheck_131_; 
v_decl_120_ = lean_ctor_get(v_c_113_, 0);
v_k_121_ = lean_ctor_get(v_c_113_, 1);
v_isSharedCheck_131_ = !lean_is_exclusive(v_c_113_);
if (v_isSharedCheck_131_ == 0)
{
v___x_123_ = v_c_113_;
v_isShared_124_ = v_isSharedCheck_131_;
goto v_resetjp_122_;
}
else
{
lean_inc(v_k_121_);
lean_inc(v_decl_120_);
lean_dec(v_c_113_);
v___x_123_ = lean_box(0);
v_isShared_124_ = v_isSharedCheck_131_;
goto v_resetjp_122_;
}
v_resetjp_122_:
{
lean_object* v___y_125_; uint8_t v___y_126_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(v_pu_111_, v_f_112_, v_k_121_, v_a_114_, v_a_115_, v_a_116_, v_a_117_, v_a_118_);
v___y_125_ = _res.v0;
v___y_126_ = _res.v1;
}
if (v___y_126_ == 0)
{
lean_object* v___x_128_; 
if (v_isShared_124_ == 0)
{
lean_ctor_set(v___x_123_, 1, v___y_125_);
v___x_128_ = v___x_123_;
goto v_reusejp_127_;
}
else
{
lean_object* v_reuseFailAlloc_130_; 
v_reuseFailAlloc_130_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_130_, 0, v_decl_120_);
lean_ctor_set(v_reuseFailAlloc_130_, 1, v___y_125_);
v___x_128_ = v_reuseFailAlloc_130_;
goto v_reusejp_127_;
}
v_reusejp_127_:
{
uint8_t v_tag_129_; 
v_tag_129_ = 0;
struct lean_results_1 _res = {v___x_128_, v_tag_129_};
return _res;
}
}
else
{
lean_del_object(v___x_123_);
lean_dec_ref(v_decl_120_);
struct lean_results_1 _res = {v___y_125_, v___y_126_};
return _res;
}
}
}
case 1:
{
lean_object* v_decl_132_; lean_object* v_k_133_; lean_object* v___x_135_; uint8_t v_isShared_136_; uint8_t v_isSharedCheck_143_; 
v_decl_132_ = lean_ctor_get(v_c_113_, 0);
v_k_133_ = lean_ctor_get(v_c_113_, 1);
v_isSharedCheck_143_ = !lean_is_exclusive(v_c_113_);
if (v_isSharedCheck_143_ == 0)
{
v___x_135_ = v_c_113_;
v_isShared_136_ = v_isSharedCheck_143_;
goto v_resetjp_134_;
}
else
{
lean_inc(v_k_133_);
lean_inc(v_decl_132_);
lean_dec(v_c_113_);
v___x_135_ = lean_box(0);
v_isShared_136_ = v_isSharedCheck_143_;
goto v_resetjp_134_;
}
v_resetjp_134_:
{
lean_object* v___y_137_; uint8_t v___y_138_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(v_pu_111_, v_f_112_, v_k_133_, v_a_114_, v_a_115_, v_a_116_, v_a_117_, v_a_118_);
v___y_137_ = _res.v0;
v___y_138_ = _res.v1;
}
if (v___y_138_ == 0)
{
lean_object* v___x_140_; 
if (v_isShared_136_ == 0)
{
lean_ctor_set(v___x_135_, 1, v___y_137_);
v___x_140_ = v___x_135_;
goto v_reusejp_139_;
}
else
{
lean_object* v_reuseFailAlloc_142_; 
v_reuseFailAlloc_142_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_142_, 0, v_decl_132_);
lean_ctor_set(v_reuseFailAlloc_142_, 1, v___y_137_);
v___x_140_ = v_reuseFailAlloc_142_;
goto v_reusejp_139_;
}
v_reusejp_139_:
{
uint8_t v_tag_141_; 
v_tag_141_ = 0;
struct lean_results_1 _res = {v___x_140_, v_tag_141_};
return _res;
}
}
else
{
lean_del_object(v___x_135_);
lean_dec_ref(v_decl_132_);
struct lean_results_1 _res = {v___y_137_, v___y_138_};
return _res;
}
}
}
case 2:
{
lean_object* v_decl_144_; lean_object* v_k_145_; lean_object* v___x_147_; uint8_t v_isShared_148_; uint8_t v_isSharedCheck_167_; 
v_decl_144_ = lean_ctor_get(v_c_113_, 0);
v_k_145_ = lean_ctor_get(v_c_113_, 1);
v_isSharedCheck_167_ = !lean_is_exclusive(v_c_113_);
if (v_isSharedCheck_167_ == 0)
{
v___x_147_ = v_c_113_;
v_isShared_148_ = v_isSharedCheck_167_;
goto v_resetjp_146_;
}
else
{
lean_inc(v_k_145_);
lean_inc(v_decl_144_);
lean_dec(v_c_113_);
v___x_147_ = lean_box(0);
v_isShared_148_ = v_isSharedCheck_167_;
goto v_resetjp_146_;
}
v_resetjp_146_:
{
lean_object* v_params_149_; lean_object* v_value_150_; lean_object* v___y_151_; uint8_t v___y_152_; 
v_params_149_ = lean_ctor_get(v_decl_144_, 2);
lean_inc_ref(v_params_149_);
v_value_150_ = lean_ctor_get(v_decl_144_, 4);
lean_inc_ref(v_value_150_);
lean_inc_ref(v_f_112_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(v_pu_111_, v_f_112_, v_value_150_, v_a_114_, v_a_115_, v_a_116_, v_a_117_, v_a_118_);
v___y_151_ = _res.v0;
v___y_152_ = _res.v1;
}
if (v___y_152_ == 0)
{
lean_object* v___y_153_; uint8_t v___y_154_; 
lean_inc(v___y_151_);
lean_inc_ref(v_params_149_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_inferParamType(v_pu_111_, v_params_149_, v___y_151_, v_a_115_, v_a_116_, v_a_117_, v_a_118_);
v___y_153_ = _res.v0;
v___y_154_ = _res.v1;
}
if (v___y_154_ == 0)
{
lean_object* v___y_155_; uint8_t v___y_156_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v_pu_111_, v_decl_144_, v___y_153_, v_params_149_, v___y_151_, v_a_116_);
v___y_155_ = _res.v0;
v___y_156_ = _res.v1;
}
if (v___y_156_ == 0)
{
lean_object* v_fvarId_157_; lean_object* v___x_158_; lean_object* v___y_159_; uint8_t v___y_160_; 
v_fvarId_157_ = lean_ctor_get(v___y_155_, 0);
lean_inc(v_fvarId_157_);
lean_inc(v_a_114_);
v___x_158_ = l_Lean_FVarIdSet_insert(v_a_114_, v_fvarId_157_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(v_pu_111_, v_f_112_, v_k_145_, v___x_158_, v_a_115_, v_a_116_, v_a_117_, v_a_118_);
v___y_159_ = _res.v0;
v___y_160_ = _res.v1;
}
lean_dec(v___x_158_);
if (v___y_160_ == 0)
{
lean_object* v___x_162_; 
if (v_isShared_148_ == 0)
{
lean_ctor_set(v___x_147_, 1, v___y_159_);
lean_ctor_set(v___x_147_, 0, v___y_155_);
v___x_162_ = v___x_147_;
goto v_reusejp_161_;
}
else
{
lean_object* v_reuseFailAlloc_164_; 
v_reuseFailAlloc_164_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_164_, 0, v___y_155_);
lean_ctor_set(v_reuseFailAlloc_164_, 1, v___y_159_);
v___x_162_ = v_reuseFailAlloc_164_;
goto v_reusejp_161_;
}
v_reusejp_161_:
{
uint8_t v_tag_163_; 
v_tag_163_ = 0;
struct lean_results_1 _res = {v___x_162_, v_tag_163_};
return _res;
}
}
else
{
lean_dec(v___y_155_);
lean_del_object(v___x_147_);
struct lean_results_1 _res = {v___y_159_, v___y_160_};
return _res;
}
}
else
{
uint8_t v_tag_165_; 
lean_del_object(v___x_147_);
lean_dec_ref(v_k_145_);
lean_dec_ref(v_f_112_);
v_tag_165_ = 1;
struct lean_results_1 _res = {v___y_155_, v_tag_165_};
return _res;
}
}
else
{
uint8_t v_tag_166_; 
lean_dec(v___y_151_);
lean_dec_ref(v_params_149_);
lean_del_object(v___x_147_);
lean_dec_ref(v_k_145_);
lean_dec_ref(v_decl_144_);
lean_dec_ref(v_f_112_);
v_tag_166_ = 1;
struct lean_results_1 _res = {v___y_153_, v_tag_166_};
return _res;
}
}
else
{
lean_dec_ref(v_params_149_);
lean_del_object(v___x_147_);
lean_dec_ref(v_k_145_);
lean_dec_ref(v_decl_144_);
lean_dec_ref(v_f_112_);
struct lean_results_1 _res = {v___y_151_, v___y_152_};
return _res;
}
}
}
case 3:
{
lean_object* v_fvarId_168_; uint8_t v___x_169_; 
lean_dec_ref(v_f_112_);
v_fvarId_168_ = lean_ctor_get(v_c_113_, 0);
v___x_169_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__0___redArg(v_fvarId_168_, v_a_114_);
if (v___x_169_ == 0)
{
lean_object* v___x_170_; lean_object* v___y_171_; uint8_t v___y_172_; 
v___x_170_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__1, &l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__1_once, _init_l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg(v___x_170_, v_a_115_, v_a_116_, v_a_117_, v_a_118_);
v___y_171_ = _res.v0;
v___y_172_ = _res.v1;
}
if (v___y_172_ == 0)
{
uint8_t v_tag_173_; 
lean_dec(v___y_171_);
v_tag_173_ = 0;
struct lean_results_1 _res = {v_c_113_, v_tag_173_};
return _res;
}
else
{
uint8_t v_tag_174_; 
lean_dec_ref_known(v_c_113_, 2);
v_tag_174_ = 1;
struct lean_results_1 _res = {v___y_171_, v_tag_174_};
return _res;
}
}
else
{
uint8_t v_tag_175_; 
v_tag_175_ = 0;
struct lean_results_1 _res = {v_c_113_, v_tag_175_};
return _res;
}
}
case 4:
{
lean_object* v_cases_176_; lean_object* v___x_178_; uint8_t v_isShared_179_; uint8_t v_isSharedCheck_215_; 
v_cases_176_ = lean_ctor_get(v_c_113_, 0);
v_isSharedCheck_215_ = !lean_is_exclusive(v_c_113_);
if (v_isSharedCheck_215_ == 0)
{
v___x_178_ = v_c_113_;
v_isShared_179_ = v_isSharedCheck_215_;
goto v_resetjp_177_;
}
else
{
lean_inc(v_cases_176_);
lean_dec(v_c_113_);
v___x_178_ = lean_box(0);
v_isShared_179_ = v_isSharedCheck_215_;
goto v_resetjp_177_;
}
v_resetjp_177_:
{
lean_object* v_typeName_180_; lean_object* v_discr_181_; lean_object* v_alts_182_; lean_object* v___x_184_; uint8_t v_isShared_185_; uint8_t v_isSharedCheck_213_; 
v_typeName_180_ = lean_ctor_get(v_cases_176_, 0);
v_discr_181_ = lean_ctor_get(v_cases_176_, 2);
v_alts_182_ = lean_ctor_get(v_cases_176_, 3);
v_isSharedCheck_213_ = !lean_is_exclusive(v_cases_176_);
if (v_isSharedCheck_213_ == 0)
{
lean_object* v_unused_214_; 
v_unused_214_ = lean_ctor_get(v_cases_176_, 1);
lean_dec(v_unused_214_);
v___x_184_ = v_cases_176_;
v_isShared_185_ = v_isSharedCheck_213_;
goto v_resetjp_183_;
}
else
{
lean_inc(v_alts_182_);
lean_inc(v_discr_181_);
lean_inc(v_typeName_180_);
lean_dec(v_cases_176_);
v___x_184_ = lean_box(0);
v_isShared_185_ = v_isSharedCheck_213_;
goto v_resetjp_183_;
}
v_resetjp_183_:
{
size_t v_sz_186_; size_t v___x_187_; lean_object* v___y_188_; uint8_t v___y_189_; 
v_sz_186_ = lean_array_size(v_alts_182_);
v___x_187_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__2(v_pu_111_, v_f_112_, v_sz_186_, v___x_187_, v_alts_182_, v_a_114_, v_a_115_, v_a_116_, v_a_117_, v_a_118_);
v___y_188_ = _res.v0;
v___y_189_ = _res.v1;
}
if (v___y_189_ == 0)
{
lean_object* v___y_191_; lean_object* v___y_192_; lean_object* v___y_193_; lean_object* v___y_194_; lean_object* v___x_205_; lean_object* v___x_206_; uint8_t v___x_207_; 
v___x_205_ = lean_array_get_size(v___y_188_);
v___x_206_ = lean_unsigned_to_nat(0u);
v___x_207_ = lean_nat_dec_eq(v___x_205_, v___x_206_);
if (v___x_207_ == 0)
{
v___y_191_ = v_a_115_;
v___y_192_ = v_a_116_;
v___y_193_ = v_a_117_;
v___y_194_ = v_a_118_;
goto v___jp_190_;
}
else
{
lean_object* v___x_208_; lean_object* v___y_209_; uint8_t v___y_210_; 
v___x_208_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__3, &l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__3_once, _init_l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__3);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg(v___x_208_, v_a_115_, v_a_116_, v_a_117_, v_a_118_);
v___y_209_ = _res.v0;
v___y_210_ = _res.v1;
}
if (v___y_210_ == 0)
{
lean_dec(v___y_209_);
v___y_191_ = v_a_115_;
v___y_192_ = v_a_116_;
v___y_193_ = v_a_117_;
v___y_194_ = v_a_118_;
goto v___jp_190_;
}
else
{
uint8_t v_tag_211_; 
lean_dec(v___y_188_);
lean_del_object(v___x_184_);
lean_dec(v_discr_181_);
lean_dec(v_typeName_180_);
lean_del_object(v___x_178_);
v_tag_211_ = 1;
struct lean_results_1 _res = {v___y_209_, v_tag_211_};
return _res;
}
}
v___jp_190_:
{
lean_object* v___y_195_; uint8_t v___y_196_; 
lean_inc(v___y_188_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkCasesResultType(v_pu_111_, v___y_188_, v___y_191_, v___y_192_, v___y_193_, v___y_194_);
v___y_195_ = _res.v0;
v___y_196_ = _res.v1;
}
if (v___y_196_ == 0)
{
lean_object* v___x_198_; 
if (v_isShared_185_ == 0)
{
lean_ctor_set(v___x_184_, 3, v___y_188_);
lean_ctor_set(v___x_184_, 1, v___y_195_);
v___x_198_ = v___x_184_;
goto v_reusejp_197_;
}
else
{
lean_object* v_reuseFailAlloc_203_; 
v_reuseFailAlloc_203_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_203_, 0, v_typeName_180_);
lean_ctor_set(v_reuseFailAlloc_203_, 1, v___y_195_);
lean_ctor_set(v_reuseFailAlloc_203_, 2, v_discr_181_);
lean_ctor_set(v_reuseFailAlloc_203_, 3, v___y_188_);
v___x_198_ = v_reuseFailAlloc_203_;
goto v_reusejp_197_;
}
v_reusejp_197_:
{
lean_object* v___x_200_; 
if (v_isShared_179_ == 0)
{
lean_ctor_set(v___x_178_, 0, v___x_198_);
v___x_200_ = v___x_178_;
goto v_reusejp_199_;
}
else
{
lean_object* v_reuseFailAlloc_202_; 
v_reuseFailAlloc_202_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_202_, 0, v___x_198_);
v___x_200_ = v_reuseFailAlloc_202_;
goto v_reusejp_199_;
}
v_reusejp_199_:
{
uint8_t v_tag_201_; 
v_tag_201_ = 0;
struct lean_results_1 _res = {v___x_200_, v_tag_201_};
return _res;
}
}
}
else
{
uint8_t v_tag_204_; 
lean_dec(v___y_188_);
lean_del_object(v___x_184_);
lean_dec(v_discr_181_);
lean_dec(v_typeName_180_);
lean_del_object(v___x_178_);
v_tag_204_ = 1;
struct lean_results_1 _res = {v___y_195_, v_tag_204_};
return _res;
}
}
}
else
{
uint8_t v_tag_212_; 
lean_del_object(v___x_184_);
lean_dec(v_discr_181_);
lean_dec(v_typeName_180_);
lean_del_object(v___x_178_);
v_tag_212_ = 1;
struct lean_results_1 _res = {v___y_188_, v_tag_212_};
return _res;
}
}
}
}
case 5:
{
lean_object* v_fvarId_216_; lean_object* v___x_217_; 
v_fvarId_216_ = lean_ctor_get(v_c_113_, 0);
lean_inc(v_fvarId_216_);
lean_dec_ref_known(v_c_113_, 1);
lean_inc(v_a_118_);
lean_inc_ref(v_a_117_);
lean_inc(v_a_116_);
lean_inc_ref(v_a_115_);
v___x_217_ = lean_apply_6(v_f_112_, v_fvarId_216_, v_a_115_, v_a_116_, v_a_117_, v_a_118_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_217_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_217_);
lean_dec_ref(v___x_217_);
return _res;
}
case 6:
{
lean_object* v_type_218_; lean_object* v___x_220_; uint8_t v_isShared_221_; uint8_t v_isSharedCheck_242_; 
v_type_218_ = lean_ctor_get(v_c_113_, 0);
v_isSharedCheck_242_ = !lean_is_exclusive(v_c_113_);
if (v_isSharedCheck_242_ == 0)
{
v___x_220_ = v_c_113_;
v_isShared_221_ = v_isSharedCheck_242_;
goto v_resetjp_219_;
}
else
{
lean_inc(v_type_218_);
lean_dec(v_c_113_);
v___x_220_ = lean_box(0);
v_isShared_221_ = v_isSharedCheck_242_;
goto v_resetjp_219_;
}
v_resetjp_219_:
{
uint8_t v___x_222_; lean_object* v___y_223_; uint8_t v___y_224_; 
v___x_222_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkAuxParam(v_pu_111_, v_type_218_, v___x_222_, v_a_115_, v_a_116_, v_a_117_, v_a_118_);
v___y_223_ = _res.v0;
v___y_224_ = _res.v1;
}
if (v___y_224_ == 0)
{
lean_object* v_fvarId_225_; lean_object* v___x_226_; 
v_fvarId_225_ = lean_ctor_get(v___y_223_, 0);
lean_inc(v_a_118_);
lean_inc_ref(v_a_117_);
lean_inc(v_a_116_);
lean_inc_ref(v_a_115_);
lean_inc(v_fvarId_225_);
v___x_226_ = lean_apply_6(v_f_112_, v_fvarId_225_, v_a_115_, v_a_116_, v_a_117_, v_a_118_, lean_box(0));
if (lean_ptr_tag(v___x_226_) == 0)
{
lean_object* v_a_227_; lean_object* v___y_228_; uint8_t v___y_229_; 
v_a_227_ = lean_ctor_get(v___x_226_, 0);
lean_inc_n(v_a_227_, 2);
lean_dec_ref_known(v___x_226_, 1);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_inferType(v_pu_111_, v_a_227_, v_a_115_, v_a_116_, v_a_117_, v_a_118_);
v___y_228_ = _res.v0;
v___y_229_ = _res.v1;
}
if (v___y_229_ == 0)
{
lean_object* v___y_230_; uint8_t v___y_231_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseCode___redArg(v_pu_111_, v_a_227_, v_a_116_);
v___y_230_ = _res.v0;
v___y_231_ = _res.v1;
}
lean_dec(v_a_227_);
if (v___y_231_ == 0)
{
lean_object* v___y_232_; uint8_t v___y_233_; 
lean_dec(v___y_230_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseParam___redArg(v_pu_111_, v___y_223_, v_a_116_);
v___y_232_ = _res.v0;
v___y_233_ = _res.v1;
}
lean_dec(v___y_223_);
if (v___y_233_ == 0)
{
lean_object* v___x_235_; 
lean_dec(v___y_232_);
if (v_isShared_221_ == 0)
{
lean_ctor_set(v___x_220_, 0, v___y_228_);
v___x_235_ = v___x_220_;
goto v_reusejp_234_;
}
else
{
lean_object* v_reuseFailAlloc_237_; 
v_reuseFailAlloc_237_ = lean_alloc_ctor(6, 1, 0);
lean_ctor_set(v_reuseFailAlloc_237_, 0, v___y_228_);
v___x_235_ = v_reuseFailAlloc_237_;
goto v_reusejp_234_;
}
v_reusejp_234_:
{
uint8_t v_tag_236_; 
v_tag_236_ = 0;
struct lean_results_1 _res = {v___x_235_, v_tag_236_};
return _res;
}
}
else
{
uint8_t v_tag_238_; 
lean_dec(v___y_228_);
lean_del_object(v___x_220_);
v_tag_238_ = 1;
struct lean_results_1 _res = {v___y_232_, v_tag_238_};
return _res;
}
}
else
{
uint8_t v_tag_239_; 
lean_dec(v___y_228_);
lean_dec(v___y_223_);
lean_del_object(v___x_220_);
v_tag_239_ = 1;
struct lean_results_1 _res = {v___y_230_, v_tag_239_};
return _res;
}
}
else
{
uint8_t v_tag_240_; 
lean_dec(v_a_227_);
lean_dec(v___y_223_);
lean_del_object(v___x_220_);
v_tag_240_ = 1;
struct lean_results_1 _res = {v___y_228_, v_tag_240_};
return _res;
}
}
else
{
lean_dec(v___y_223_);
lean_del_object(v___x_220_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_226_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_226_);
lean_dec_ref(v___x_226_);
return _res;
}
}
else
{
uint8_t v_tag_241_; 
lean_del_object(v___x_220_);
lean_dec_ref(v_f_112_);
v_tag_241_ = 1;
struct lean_results_1 _res = {v___y_223_, v_tag_241_};
return _res;
}
}
}
case 7:
{
lean_object* v_fvarId_243_; lean_object* v_i_244_; lean_object* v_y_245_; lean_object* v_k_246_; lean_object* v___y_247_; uint8_t v___y_248_; 
v_fvarId_243_ = lean_ctor_get(v_c_113_, 0);
v_i_244_ = lean_ctor_get(v_c_113_, 1);
v_y_245_ = lean_ctor_get(v_c_113_, 2);
v_k_246_ = lean_ctor_get(v_c_113_, 3);
lean_inc_ref(v_k_246_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(v_pu_111_, v_f_112_, v_k_246_, v_a_114_, v_a_115_, v_a_116_, v_a_117_, v_a_118_);
v___y_247_ = _res.v0;
v___y_248_ = _res.v1;
}
if (v___y_248_ == 0)
{
size_t v___x_249_; size_t v___x_250_; uint8_t v___x_251_; 
v___x_249_ = lean_ptr_addr(v_k_246_);
v___x_250_ = lean_ptr_addr(v___y_247_);
v___x_251_ = lean_usize_dec_eq(v___x_249_, v___x_250_);
if (v___x_251_ == 0)
{
lean_object* v___x_253_; uint8_t v_isShared_254_; uint8_t v_isSharedCheck_259_; 
lean_inc(v_y_245_);
lean_inc(v_i_244_);
lean_inc(v_fvarId_243_);
v_isSharedCheck_259_ = !lean_is_exclusive(v_c_113_);
if (v_isSharedCheck_259_ == 0)
{
lean_object* v_unused_260_; lean_object* v_unused_261_; lean_object* v_unused_262_; lean_object* v_unused_263_; 
v_unused_260_ = lean_ctor_get(v_c_113_, 3);
lean_dec(v_unused_260_);
v_unused_261_ = lean_ctor_get(v_c_113_, 2);
lean_dec(v_unused_261_);
v_unused_262_ = lean_ctor_get(v_c_113_, 1);
lean_dec(v_unused_262_);
v_unused_263_ = lean_ctor_get(v_c_113_, 0);
lean_dec(v_unused_263_);
v___x_253_ = v_c_113_;
v_isShared_254_ = v_isSharedCheck_259_;
goto v_resetjp_252_;
}
else
{
lean_dec(v_c_113_);
v___x_253_ = lean_box(0);
v_isShared_254_ = v_isSharedCheck_259_;
goto v_resetjp_252_;
}
v_resetjp_252_:
{
lean_object* v___x_256_; 
if (v_isShared_254_ == 0)
{
lean_ctor_set(v___x_253_, 3, v___y_247_);
v___x_256_ = v___x_253_;
goto v_reusejp_255_;
}
else
{
lean_object* v_reuseFailAlloc_258_; 
v_reuseFailAlloc_258_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v_reuseFailAlloc_258_, 0, v_fvarId_243_);
lean_ctor_set(v_reuseFailAlloc_258_, 1, v_i_244_);
lean_ctor_set(v_reuseFailAlloc_258_, 2, v_y_245_);
lean_ctor_set(v_reuseFailAlloc_258_, 3, v___y_247_);
v___x_256_ = v_reuseFailAlloc_258_;
goto v_reusejp_255_;
}
v_reusejp_255_:
{
uint8_t v_tag_257_; 
v_tag_257_ = 0;
struct lean_results_1 _res = {v___x_256_, v_tag_257_};
return _res;
}
}
}
else
{
uint8_t v_tag_264_; 
lean_dec(v___y_247_);
v_tag_264_ = 0;
struct lean_results_1 _res = {v_c_113_, v_tag_264_};
return _res;
}
}
else
{
lean_dec_ref_known(v_c_113_, 4);
struct lean_results_1 _res = {v___y_247_, v___y_248_};
return _res;
}
}
case 8:
{
lean_object* v_fvarId_265_; lean_object* v_i_266_; lean_object* v_y_267_; lean_object* v_k_268_; lean_object* v___y_269_; uint8_t v___y_270_; 
v_fvarId_265_ = lean_ctor_get(v_c_113_, 0);
v_i_266_ = lean_ctor_get(v_c_113_, 1);
v_y_267_ = lean_ctor_get(v_c_113_, 2);
v_k_268_ = lean_ctor_get(v_c_113_, 3);
lean_inc_ref(v_k_268_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(v_pu_111_, v_f_112_, v_k_268_, v_a_114_, v_a_115_, v_a_116_, v_a_117_, v_a_118_);
v___y_269_ = _res.v0;
v___y_270_ = _res.v1;
}
if (v___y_270_ == 0)
{
size_t v___x_271_; size_t v___x_272_; uint8_t v___x_273_; 
v___x_271_ = lean_ptr_addr(v_k_268_);
v___x_272_ = lean_ptr_addr(v___y_269_);
v___x_273_ = lean_usize_dec_eq(v___x_271_, v___x_272_);
if (v___x_273_ == 0)
{
lean_object* v___x_275_; uint8_t v_isShared_276_; uint8_t v_isSharedCheck_281_; 
lean_inc(v_y_267_);
lean_inc(v_i_266_);
lean_inc(v_fvarId_265_);
v_isSharedCheck_281_ = !lean_is_exclusive(v_c_113_);
if (v_isSharedCheck_281_ == 0)
{
lean_object* v_unused_282_; lean_object* v_unused_283_; lean_object* v_unused_284_; lean_object* v_unused_285_; 
v_unused_282_ = lean_ctor_get(v_c_113_, 3);
lean_dec(v_unused_282_);
v_unused_283_ = lean_ctor_get(v_c_113_, 2);
lean_dec(v_unused_283_);
v_unused_284_ = lean_ctor_get(v_c_113_, 1);
lean_dec(v_unused_284_);
v_unused_285_ = lean_ctor_get(v_c_113_, 0);
lean_dec(v_unused_285_);
v___x_275_ = v_c_113_;
v_isShared_276_ = v_isSharedCheck_281_;
goto v_resetjp_274_;
}
else
{
lean_dec(v_c_113_);
v___x_275_ = lean_box(0);
v_isShared_276_ = v_isSharedCheck_281_;
goto v_resetjp_274_;
}
v_resetjp_274_:
{
lean_object* v___x_278_; 
if (v_isShared_276_ == 0)
{
lean_ctor_set(v___x_275_, 3, v___y_269_);
v___x_278_ = v___x_275_;
goto v_reusejp_277_;
}
else
{
lean_object* v_reuseFailAlloc_280_; 
v_reuseFailAlloc_280_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_280_, 0, v_fvarId_265_);
lean_ctor_set(v_reuseFailAlloc_280_, 1, v_i_266_);
lean_ctor_set(v_reuseFailAlloc_280_, 2, v_y_267_);
lean_ctor_set(v_reuseFailAlloc_280_, 3, v___y_269_);
v___x_278_ = v_reuseFailAlloc_280_;
goto v_reusejp_277_;
}
v_reusejp_277_:
{
uint8_t v_tag_279_; 
v_tag_279_ = 0;
struct lean_results_1 _res = {v___x_278_, v_tag_279_};
return _res;
}
}
}
else
{
uint8_t v_tag_286_; 
lean_dec(v___y_269_);
v_tag_286_ = 0;
struct lean_results_1 _res = {v_c_113_, v_tag_286_};
return _res;
}
}
else
{
lean_dec_ref_known(v_c_113_, 4);
struct lean_results_1 _res = {v___y_269_, v___y_270_};
return _res;
}
}
case 9:
{
lean_object* v_fvarId_287_; lean_object* v_i_288_; lean_object* v_offset_289_; lean_object* v_y_290_; lean_object* v_ty_291_; lean_object* v_k_292_; lean_object* v___y_293_; uint8_t v___y_294_; 
v_fvarId_287_ = lean_ctor_get(v_c_113_, 0);
v_i_288_ = lean_ctor_get(v_c_113_, 1);
v_offset_289_ = lean_ctor_get(v_c_113_, 2);
v_y_290_ = lean_ctor_get(v_c_113_, 3);
v_ty_291_ = lean_ctor_get(v_c_113_, 4);
v_k_292_ = lean_ctor_get(v_c_113_, 5);
lean_inc_ref(v_k_292_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(v_pu_111_, v_f_112_, v_k_292_, v_a_114_, v_a_115_, v_a_116_, v_a_117_, v_a_118_);
v___y_293_ = _res.v0;
v___y_294_ = _res.v1;
}
if (v___y_294_ == 0)
{
size_t v___x_295_; size_t v___x_296_; uint8_t v___x_297_; 
v___x_295_ = lean_ptr_addr(v_k_292_);
v___x_296_ = lean_ptr_addr(v___y_293_);
v___x_297_ = lean_usize_dec_eq(v___x_295_, v___x_296_);
if (v___x_297_ == 0)
{
lean_object* v___x_299_; uint8_t v_isShared_300_; uint8_t v_isSharedCheck_305_; 
lean_inc_ref(v_ty_291_);
lean_inc(v_y_290_);
lean_inc(v_offset_289_);
lean_inc(v_i_288_);
lean_inc(v_fvarId_287_);
v_isSharedCheck_305_ = !lean_is_exclusive(v_c_113_);
if (v_isSharedCheck_305_ == 0)
{
lean_object* v_unused_306_; lean_object* v_unused_307_; lean_object* v_unused_308_; lean_object* v_unused_309_; lean_object* v_unused_310_; lean_object* v_unused_311_; 
v_unused_306_ = lean_ctor_get(v_c_113_, 5);
lean_dec(v_unused_306_);
v_unused_307_ = lean_ctor_get(v_c_113_, 4);
lean_dec(v_unused_307_);
v_unused_308_ = lean_ctor_get(v_c_113_, 3);
lean_dec(v_unused_308_);
v_unused_309_ = lean_ctor_get(v_c_113_, 2);
lean_dec(v_unused_309_);
v_unused_310_ = lean_ctor_get(v_c_113_, 1);
lean_dec(v_unused_310_);
v_unused_311_ = lean_ctor_get(v_c_113_, 0);
lean_dec(v_unused_311_);
v___x_299_ = v_c_113_;
v_isShared_300_ = v_isSharedCheck_305_;
goto v_resetjp_298_;
}
else
{
lean_dec(v_c_113_);
v___x_299_ = lean_box(0);
v_isShared_300_ = v_isSharedCheck_305_;
goto v_resetjp_298_;
}
v_resetjp_298_:
{
lean_object* v___x_302_; 
if (v_isShared_300_ == 0)
{
lean_ctor_set(v___x_299_, 5, v___y_293_);
v___x_302_ = v___x_299_;
goto v_reusejp_301_;
}
else
{
lean_object* v_reuseFailAlloc_304_; 
v_reuseFailAlloc_304_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_304_, 0, v_fvarId_287_);
lean_ctor_set(v_reuseFailAlloc_304_, 1, v_i_288_);
lean_ctor_set(v_reuseFailAlloc_304_, 2, v_offset_289_);
lean_ctor_set(v_reuseFailAlloc_304_, 3, v_y_290_);
lean_ctor_set(v_reuseFailAlloc_304_, 4, v_ty_291_);
lean_ctor_set(v_reuseFailAlloc_304_, 5, v___y_293_);
v___x_302_ = v_reuseFailAlloc_304_;
goto v_reusejp_301_;
}
v_reusejp_301_:
{
uint8_t v_tag_303_; 
v_tag_303_ = 0;
struct lean_results_1 _res = {v___x_302_, v_tag_303_};
return _res;
}
}
}
else
{
uint8_t v_tag_312_; 
lean_dec(v___y_293_);
v_tag_312_ = 0;
struct lean_results_1 _res = {v_c_113_, v_tag_312_};
return _res;
}
}
else
{
lean_dec_ref_known(v_c_113_, 6);
struct lean_results_1 _res = {v___y_293_, v___y_294_};
return _res;
}
}
case 10:
{
lean_object* v_fvarId_313_; lean_object* v_cidx_314_; lean_object* v_k_315_; lean_object* v___y_316_; uint8_t v___y_317_; 
v_fvarId_313_ = lean_ctor_get(v_c_113_, 0);
v_cidx_314_ = lean_ctor_get(v_c_113_, 1);
v_k_315_ = lean_ctor_get(v_c_113_, 2);
lean_inc_ref(v_k_315_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(v_pu_111_, v_f_112_, v_k_315_, v_a_114_, v_a_115_, v_a_116_, v_a_117_, v_a_118_);
v___y_316_ = _res.v0;
v___y_317_ = _res.v1;
}
if (v___y_317_ == 0)
{
size_t v___x_318_; size_t v___x_319_; uint8_t v___x_320_; 
v___x_318_ = lean_ptr_addr(v_k_315_);
v___x_319_ = lean_ptr_addr(v___y_316_);
v___x_320_ = lean_usize_dec_eq(v___x_318_, v___x_319_);
if (v___x_320_ == 0)
{
lean_object* v___x_322_; uint8_t v_isShared_323_; uint8_t v_isSharedCheck_328_; 
lean_inc(v_cidx_314_);
lean_inc(v_fvarId_313_);
v_isSharedCheck_328_ = !lean_is_exclusive(v_c_113_);
if (v_isSharedCheck_328_ == 0)
{
lean_object* v_unused_329_; lean_object* v_unused_330_; lean_object* v_unused_331_; 
v_unused_329_ = lean_ctor_get(v_c_113_, 2);
lean_dec(v_unused_329_);
v_unused_330_ = lean_ctor_get(v_c_113_, 1);
lean_dec(v_unused_330_);
v_unused_331_ = lean_ctor_get(v_c_113_, 0);
lean_dec(v_unused_331_);
v___x_322_ = v_c_113_;
v_isShared_323_ = v_isSharedCheck_328_;
goto v_resetjp_321_;
}
else
{
lean_dec(v_c_113_);
v___x_322_ = lean_box(0);
v_isShared_323_ = v_isSharedCheck_328_;
goto v_resetjp_321_;
}
v_resetjp_321_:
{
lean_object* v___x_325_; 
if (v_isShared_323_ == 0)
{
lean_ctor_set(v___x_322_, 2, v___y_316_);
v___x_325_ = v___x_322_;
goto v_reusejp_324_;
}
else
{
lean_object* v_reuseFailAlloc_327_; 
v_reuseFailAlloc_327_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_reuseFailAlloc_327_, 0, v_fvarId_313_);
lean_ctor_set(v_reuseFailAlloc_327_, 1, v_cidx_314_);
lean_ctor_set(v_reuseFailAlloc_327_, 2, v___y_316_);
v___x_325_ = v_reuseFailAlloc_327_;
goto v_reusejp_324_;
}
v_reusejp_324_:
{
uint8_t v_tag_326_; 
v_tag_326_ = 0;
struct lean_results_1 _res = {v___x_325_, v_tag_326_};
return _res;
}
}
}
else
{
uint8_t v_tag_332_; 
lean_dec(v___y_316_);
v_tag_332_ = 0;
struct lean_results_1 _res = {v_c_113_, v_tag_332_};
return _res;
}
}
else
{
lean_dec_ref_known(v_c_113_, 3);
struct lean_results_1 _res = {v___y_316_, v___y_317_};
return _res;
}
}
case 11:
{
lean_object* v_fvarId_333_; lean_object* v_n_334_; uint8_t v_check_335_; uint8_t v_persistent_336_; lean_object* v_k_337_; lean_object* v___y_338_; uint8_t v___y_339_; 
v_fvarId_333_ = lean_ctor_get(v_c_113_, 0);
v_n_334_ = lean_ctor_get(v_c_113_, 1);
v_check_335_ = lean_ctor_get_uint8(v_c_113_, sizeof(void*)*3);
v_persistent_336_ = lean_ctor_get_uint8(v_c_113_, sizeof(void*)*3 + 1);
v_k_337_ = lean_ctor_get(v_c_113_, 2);
lean_inc_ref(v_k_337_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(v_pu_111_, v_f_112_, v_k_337_, v_a_114_, v_a_115_, v_a_116_, v_a_117_, v_a_118_);
v___y_338_ = _res.v0;
v___y_339_ = _res.v1;
}
if (v___y_339_ == 0)
{
size_t v___x_340_; size_t v___x_341_; uint8_t v___x_342_; 
v___x_340_ = lean_ptr_addr(v_k_337_);
v___x_341_ = lean_ptr_addr(v___y_338_);
v___x_342_ = lean_usize_dec_eq(v___x_340_, v___x_341_);
if (v___x_342_ == 0)
{
lean_object* v___x_344_; uint8_t v_isShared_345_; uint8_t v_isSharedCheck_350_; 
lean_inc(v_n_334_);
lean_inc(v_fvarId_333_);
v_isSharedCheck_350_ = !lean_is_exclusive(v_c_113_);
if (v_isSharedCheck_350_ == 0)
{
lean_object* v_unused_351_; lean_object* v_unused_352_; lean_object* v_unused_353_; 
v_unused_351_ = lean_ctor_get(v_c_113_, 2);
lean_dec(v_unused_351_);
v_unused_352_ = lean_ctor_get(v_c_113_, 1);
lean_dec(v_unused_352_);
v_unused_353_ = lean_ctor_get(v_c_113_, 0);
lean_dec(v_unused_353_);
v___x_344_ = v_c_113_;
v_isShared_345_ = v_isSharedCheck_350_;
goto v_resetjp_343_;
}
else
{
lean_dec(v_c_113_);
v___x_344_ = lean_box(0);
v_isShared_345_ = v_isSharedCheck_350_;
goto v_resetjp_343_;
}
v_resetjp_343_:
{
lean_object* v___x_347_; 
if (v_isShared_345_ == 0)
{
lean_ctor_set(v___x_344_, 2, v___y_338_);
v___x_347_ = v___x_344_;
goto v_reusejp_346_;
}
else
{
lean_object* v_reuseFailAlloc_349_; 
v_reuseFailAlloc_349_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v_reuseFailAlloc_349_, 0, v_fvarId_333_);
lean_ctor_set(v_reuseFailAlloc_349_, 1, v_n_334_);
lean_ctor_set(v_reuseFailAlloc_349_, 2, v___y_338_);
lean_ctor_set_uint8(v_reuseFailAlloc_349_, sizeof(void*)*3, v_check_335_);
lean_ctor_set_uint8(v_reuseFailAlloc_349_, sizeof(void*)*3 + 1, v_persistent_336_);
v___x_347_ = v_reuseFailAlloc_349_;
goto v_reusejp_346_;
}
v_reusejp_346_:
{
uint8_t v_tag_348_; 
v_tag_348_ = 0;
struct lean_results_1 _res = {v___x_347_, v_tag_348_};
return _res;
}
}
}
else
{
uint8_t v_tag_354_; 
lean_dec(v___y_338_);
v_tag_354_ = 0;
struct lean_results_1 _res = {v_c_113_, v_tag_354_};
return _res;
}
}
else
{
lean_dec_ref_known(v_c_113_, 3);
struct lean_results_1 _res = {v___y_338_, v___y_339_};
return _res;
}
}
case 12:
{
lean_object* v_fvarId_355_; lean_object* v_n_356_; uint8_t v_check_357_; uint8_t v_persistent_358_; lean_object* v_objs_x3f_359_; lean_object* v_k_360_; lean_object* v___y_361_; uint8_t v___y_362_; 
v_fvarId_355_ = lean_ctor_get(v_c_113_, 0);
v_n_356_ = lean_ctor_get(v_c_113_, 1);
v_check_357_ = lean_ctor_get_uint8(v_c_113_, sizeof(void*)*4);
v_persistent_358_ = lean_ctor_get_uint8(v_c_113_, sizeof(void*)*4 + 1);
v_objs_x3f_359_ = lean_ctor_get(v_c_113_, 2);
v_k_360_ = lean_ctor_get(v_c_113_, 3);
lean_inc_ref(v_k_360_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(v_pu_111_, v_f_112_, v_k_360_, v_a_114_, v_a_115_, v_a_116_, v_a_117_, v_a_118_);
v___y_361_ = _res.v0;
v___y_362_ = _res.v1;
}
if (v___y_362_ == 0)
{
size_t v___x_363_; size_t v___x_364_; uint8_t v___x_365_; 
v___x_363_ = lean_ptr_addr(v_k_360_);
v___x_364_ = lean_ptr_addr(v___y_361_);
v___x_365_ = lean_usize_dec_eq(v___x_363_, v___x_364_);
if (v___x_365_ == 0)
{
lean_object* v___x_367_; uint8_t v_isShared_368_; uint8_t v_isSharedCheck_373_; 
lean_inc(v_objs_x3f_359_);
lean_inc(v_n_356_);
lean_inc(v_fvarId_355_);
v_isSharedCheck_373_ = !lean_is_exclusive(v_c_113_);
if (v_isSharedCheck_373_ == 0)
{
lean_object* v_unused_374_; lean_object* v_unused_375_; lean_object* v_unused_376_; lean_object* v_unused_377_; 
v_unused_374_ = lean_ctor_get(v_c_113_, 3);
lean_dec(v_unused_374_);
v_unused_375_ = lean_ctor_get(v_c_113_, 2);
lean_dec(v_unused_375_);
v_unused_376_ = lean_ctor_get(v_c_113_, 1);
lean_dec(v_unused_376_);
v_unused_377_ = lean_ctor_get(v_c_113_, 0);
lean_dec(v_unused_377_);
v___x_367_ = v_c_113_;
v_isShared_368_ = v_isSharedCheck_373_;
goto v_resetjp_366_;
}
else
{
lean_dec(v_c_113_);
v___x_367_ = lean_box(0);
v_isShared_368_ = v_isSharedCheck_373_;
goto v_resetjp_366_;
}
v_resetjp_366_:
{
lean_object* v___x_370_; 
if (v_isShared_368_ == 0)
{
lean_ctor_set(v___x_367_, 3, v___y_361_);
v___x_370_ = v___x_367_;
goto v_reusejp_369_;
}
else
{
lean_object* v_reuseFailAlloc_372_; 
v_reuseFailAlloc_372_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v_reuseFailAlloc_372_, 0, v_fvarId_355_);
lean_ctor_set(v_reuseFailAlloc_372_, 1, v_n_356_);
lean_ctor_set(v_reuseFailAlloc_372_, 2, v_objs_x3f_359_);
lean_ctor_set(v_reuseFailAlloc_372_, 3, v___y_361_);
lean_ctor_set_uint8(v_reuseFailAlloc_372_, sizeof(void*)*4, v_check_357_);
lean_ctor_set_uint8(v_reuseFailAlloc_372_, sizeof(void*)*4 + 1, v_persistent_358_);
v___x_370_ = v_reuseFailAlloc_372_;
goto v_reusejp_369_;
}
v_reusejp_369_:
{
uint8_t v_tag_371_; 
v_tag_371_ = 0;
struct lean_results_1 _res = {v___x_370_, v_tag_371_};
return _res;
}
}
}
else
{
uint8_t v_tag_378_; 
lean_dec(v___y_361_);
v_tag_378_ = 0;
struct lean_results_1 _res = {v_c_113_, v_tag_378_};
return _res;
}
}
else
{
lean_dec_ref_known(v_c_113_, 4);
struct lean_results_1 _res = {v___y_361_, v___y_362_};
return _res;
}
}
case 13:
{
lean_object* v_fvarId_379_; lean_object* v_k_380_; lean_object* v___y_381_; uint8_t v___y_382_; 
v_fvarId_379_ = lean_ctor_get(v_c_113_, 0);
v_k_380_ = lean_ctor_get(v_c_113_, 1);
lean_inc_ref(v_k_380_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(v_pu_111_, v_f_112_, v_k_380_, v_a_114_, v_a_115_, v_a_116_, v_a_117_, v_a_118_);
v___y_381_ = _res.v0;
v___y_382_ = _res.v1;
}
if (v___y_382_ == 0)
{
size_t v___x_383_; size_t v___x_384_; uint8_t v___x_385_; 
v___x_383_ = lean_ptr_addr(v_k_380_);
v___x_384_ = lean_ptr_addr(v___y_381_);
v___x_385_ = lean_usize_dec_eq(v___x_383_, v___x_384_);
if (v___x_385_ == 0)
{
lean_object* v___x_387_; uint8_t v_isShared_388_; uint8_t v_isSharedCheck_393_; 
lean_inc(v_fvarId_379_);
v_isSharedCheck_393_ = !lean_is_exclusive(v_c_113_);
if (v_isSharedCheck_393_ == 0)
{
lean_object* v_unused_394_; lean_object* v_unused_395_; 
v_unused_394_ = lean_ctor_get(v_c_113_, 1);
lean_dec(v_unused_394_);
v_unused_395_ = lean_ctor_get(v_c_113_, 0);
lean_dec(v_unused_395_);
v___x_387_ = v_c_113_;
v_isShared_388_ = v_isSharedCheck_393_;
goto v_resetjp_386_;
}
else
{
lean_dec(v_c_113_);
v___x_387_ = lean_box(0);
v_isShared_388_ = v_isSharedCheck_393_;
goto v_resetjp_386_;
}
v_resetjp_386_:
{
lean_object* v___x_390_; 
if (v_isShared_388_ == 0)
{
lean_ctor_set(v___x_387_, 1, v___y_381_);
v___x_390_ = v___x_387_;
goto v_reusejp_389_;
}
else
{
lean_object* v_reuseFailAlloc_392_; 
v_reuseFailAlloc_392_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v_reuseFailAlloc_392_, 0, v_fvarId_379_);
lean_ctor_set(v_reuseFailAlloc_392_, 1, v___y_381_);
v___x_390_ = v_reuseFailAlloc_392_;
goto v_reusejp_389_;
}
v_reusejp_389_:
{
uint8_t v_tag_391_; 
v_tag_391_ = 0;
struct lean_results_1 _res = {v___x_390_, v_tag_391_};
return _res;
}
}
}
else
{
uint8_t v_tag_396_; 
lean_dec(v___y_381_);
v_tag_396_ = 0;
struct lean_results_1 _res = {v_c_113_, v_tag_396_};
return _res;
}
}
else
{
lean_dec_ref_known(v_c_113_, 2);
struct lean_results_1 _res = {v___y_381_, v___y_382_};
return _res;
}
}
case 14:
{
lean_object* v_results_397_; lean_object* v_fn_398_; lean_object* v_args_399_; lean_object* v_k_400_; lean_object* v___y_401_; uint8_t v___y_402_; 
v_results_397_ = lean_ctor_get(v_c_113_, 0);
v_fn_398_ = lean_ctor_get(v_c_113_, 1);
v_args_399_ = lean_ctor_get(v_c_113_, 2);
v_k_400_ = lean_ctor_get(v_c_113_, 3);
lean_inc_ref(v_k_400_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(v_pu_111_, v_f_112_, v_k_400_, v_a_114_, v_a_115_, v_a_116_, v_a_117_, v_a_118_);
v___y_401_ = _res.v0;
v___y_402_ = _res.v1;
}
if (v___y_402_ == 0)
{
size_t v___x_403_; size_t v___x_404_; uint8_t v___x_405_; 
v___x_403_ = lean_ptr_addr(v_k_400_);
v___x_404_ = lean_ptr_addr(v___y_401_);
v___x_405_ = lean_usize_dec_eq(v___x_403_, v___x_404_);
if (v___x_405_ == 0)
{
lean_object* v___x_407_; uint8_t v_isShared_408_; uint8_t v_isSharedCheck_413_; 
lean_inc_ref(v_args_399_);
lean_inc(v_fn_398_);
lean_inc_ref(v_results_397_);
v_isSharedCheck_413_ = !lean_is_exclusive(v_c_113_);
if (v_isSharedCheck_413_ == 0)
{
lean_object* v_unused_414_; lean_object* v_unused_415_; lean_object* v_unused_416_; lean_object* v_unused_417_; 
v_unused_414_ = lean_ctor_get(v_c_113_, 3);
lean_dec(v_unused_414_);
v_unused_415_ = lean_ctor_get(v_c_113_, 2);
lean_dec(v_unused_415_);
v_unused_416_ = lean_ctor_get(v_c_113_, 1);
lean_dec(v_unused_416_);
v_unused_417_ = lean_ctor_get(v_c_113_, 0);
lean_dec(v_unused_417_);
v___x_407_ = v_c_113_;
v_isShared_408_ = v_isSharedCheck_413_;
goto v_resetjp_406_;
}
else
{
lean_dec(v_c_113_);
v___x_407_ = lean_box(0);
v_isShared_408_ = v_isSharedCheck_413_;
goto v_resetjp_406_;
}
v_resetjp_406_:
{
lean_object* v___x_410_; 
if (v_isShared_408_ == 0)
{
lean_ctor_set(v___x_407_, 3, v___y_401_);
v___x_410_ = v___x_407_;
goto v_reusejp_409_;
}
else
{
lean_object* v_reuseFailAlloc_412_; 
v_reuseFailAlloc_412_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_412_, 0, v_results_397_);
lean_ctor_set(v_reuseFailAlloc_412_, 1, v_fn_398_);
lean_ctor_set(v_reuseFailAlloc_412_, 2, v_args_399_);
lean_ctor_set(v_reuseFailAlloc_412_, 3, v___y_401_);
v___x_410_ = v_reuseFailAlloc_412_;
goto v_reusejp_409_;
}
v_reusejp_409_:
{
uint8_t v_tag_411_; 
v_tag_411_ = 0;
struct lean_results_1 _res = {v___x_410_, v_tag_411_};
return _res;
}
}
}
else
{
uint8_t v_tag_418_; 
lean_dec(v___y_401_);
v_tag_418_ = 0;
struct lean_results_1 _res = {v_c_113_, v_tag_418_};
return _res;
}
}
else
{
lean_dec_ref_known(v_c_113_, 4);
struct lean_results_1 _res = {v___y_401_, v___y_402_};
return _res;
}
}
case 15:
{
lean_object* v___x_419_; 
lean_dec_ref_known(v_c_113_, 1);
lean_dec_ref(v_f_112_);
v___x_419_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__5, &l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__5_once, _init_l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__5);
return l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg(v___x_419_, v_a_115_, v_a_116_, v_a_117_, v_a_118_);
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__2(uint8_t v_pu_422_, lean_object* v_f_423_, size_t v_sz_424_, size_t v_i_425_, lean_object* v_bs_426_, lean_object* v___y_427_, lean_object* v___y_428_, lean_object* v___y_429_, lean_object* v___y_430_, lean_object* v___y_431_){
_start:
{
uint8_t v___x_433_; 
v___x_433_ = lean_usize_dec_lt(v_i_425_, v_sz_424_);
if (v___x_433_ == 0)
{
uint8_t v_tag_434_; 
lean_dec_ref(v_f_423_);
v_tag_434_ = 0;
struct lean_results_1 _res = {v_bs_426_, v_tag_434_};
return _res;
}
else
{
lean_object* v_v_435_; lean_object* v___x_436_; lean_object* v_bs_x27_437_; lean_object* v_a_439_; 
v_v_435_ = lean_array_uget(v_bs_426_, v_i_425_);
v___x_436_ = lean_unsigned_to_nat(0u);
v_bs_x27_437_ = lean_array_uset(v_bs_426_, v_i_425_, v___x_436_);
switch(lean_obj_tag(v_v_435_))
{
case 0:
{
lean_object* v_ctorName_445_; lean_object* v_params_446_; lean_object* v_code_447_; lean_object* v___x_449_; uint8_t v_isShared_450_; uint8_t v_isSharedCheck_457_; 
v_ctorName_445_ = lean_ctor_get(v_v_435_, 0);
v_params_446_ = lean_ctor_get(v_v_435_, 1);
v_code_447_ = lean_ctor_get(v_v_435_, 2);
v_isSharedCheck_457_ = !lean_is_exclusive(v_v_435_);
if (v_isSharedCheck_457_ == 0)
{
v___x_449_ = v_v_435_;
v_isShared_450_ = v_isSharedCheck_457_;
goto v_resetjp_448_;
}
else
{
lean_inc(v_code_447_);
lean_inc(v_params_446_);
lean_inc(v_ctorName_445_);
lean_dec(v_v_435_);
v___x_449_ = lean_box(0);
v_isShared_450_ = v_isSharedCheck_457_;
goto v_resetjp_448_;
}
v_resetjp_448_:
{
lean_object* v___y_451_; uint8_t v___y_452_; 
lean_inc_ref(v_f_423_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(v_pu_422_, v_f_423_, v_code_447_, v___y_427_, v___y_428_, v___y_429_, v___y_430_, v___y_431_);
v___y_451_ = _res.v0;
v___y_452_ = _res.v1;
}
if (v___y_452_ == 0)
{
lean_object* v___x_454_; 
if (v_isShared_450_ == 0)
{
lean_ctor_set(v___x_449_, 2, v___y_451_);
v___x_454_ = v___x_449_;
goto v_reusejp_453_;
}
else
{
lean_object* v_reuseFailAlloc_455_; 
v_reuseFailAlloc_455_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_455_, 0, v_ctorName_445_);
lean_ctor_set(v_reuseFailAlloc_455_, 1, v_params_446_);
lean_ctor_set(v_reuseFailAlloc_455_, 2, v___y_451_);
v___x_454_ = v_reuseFailAlloc_455_;
goto v_reusejp_453_;
}
v_reusejp_453_:
{
v_a_439_ = v___x_454_;
goto v___jp_438_;
}
}
else
{
uint8_t v_tag_456_; 
lean_del_object(v___x_449_);
lean_dec_ref(v_params_446_);
lean_dec(v_ctorName_445_);
lean_dec_ref(v_bs_x27_437_);
lean_dec_ref(v_f_423_);
v_tag_456_ = 1;
struct lean_results_1 _res = {v___y_451_, v_tag_456_};
return _res;
}
}
}
case 1:
{
lean_object* v_info_458_; lean_object* v_code_459_; lean_object* v___x_461_; uint8_t v_isShared_462_; uint8_t v_isSharedCheck_469_; 
v_info_458_ = lean_ctor_get(v_v_435_, 0);
v_code_459_ = lean_ctor_get(v_v_435_, 1);
v_isSharedCheck_469_ = !lean_is_exclusive(v_v_435_);
if (v_isSharedCheck_469_ == 0)
{
v___x_461_ = v_v_435_;
v_isShared_462_ = v_isSharedCheck_469_;
goto v_resetjp_460_;
}
else
{
lean_inc(v_code_459_);
lean_inc(v_info_458_);
lean_dec(v_v_435_);
v___x_461_ = lean_box(0);
v_isShared_462_ = v_isSharedCheck_469_;
goto v_resetjp_460_;
}
v_resetjp_460_:
{
lean_object* v___y_463_; uint8_t v___y_464_; 
lean_inc_ref(v_f_423_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(v_pu_422_, v_f_423_, v_code_459_, v___y_427_, v___y_428_, v___y_429_, v___y_430_, v___y_431_);
v___y_463_ = _res.v0;
v___y_464_ = _res.v1;
}
if (v___y_464_ == 0)
{
lean_object* v___x_466_; 
if (v_isShared_462_ == 0)
{
lean_ctor_set(v___x_461_, 1, v___y_463_);
v___x_466_ = v___x_461_;
goto v_reusejp_465_;
}
else
{
lean_object* v_reuseFailAlloc_467_; 
v_reuseFailAlloc_467_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_467_, 0, v_info_458_);
lean_ctor_set(v_reuseFailAlloc_467_, 1, v___y_463_);
v___x_466_ = v_reuseFailAlloc_467_;
goto v_reusejp_465_;
}
v_reusejp_465_:
{
v_a_439_ = v___x_466_;
goto v___jp_438_;
}
}
else
{
uint8_t v_tag_468_; 
lean_del_object(v___x_461_);
lean_dec_ref(v_info_458_);
lean_dec_ref(v_bs_x27_437_);
lean_dec_ref(v_f_423_);
v_tag_468_ = 1;
struct lean_results_1 _res = {v___y_463_, v_tag_468_};
return _res;
}
}
}
case 2:
{
lean_object* v_code_470_; lean_object* v___x_472_; uint8_t v_isShared_473_; uint8_t v_isSharedCheck_480_; 
v_code_470_ = lean_ctor_get(v_v_435_, 0);
v_isSharedCheck_480_ = !lean_is_exclusive(v_v_435_);
if (v_isSharedCheck_480_ == 0)
{
v___x_472_ = v_v_435_;
v_isShared_473_ = v_isSharedCheck_480_;
goto v_resetjp_471_;
}
else
{
lean_inc(v_code_470_);
lean_dec(v_v_435_);
v___x_472_ = lean_box(0);
v_isShared_473_ = v_isSharedCheck_480_;
goto v_resetjp_471_;
}
v_resetjp_471_:
{
lean_object* v___y_474_; uint8_t v___y_475_; 
lean_inc_ref(v_f_423_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(v_pu_422_, v_f_423_, v_code_470_, v___y_427_, v___y_428_, v___y_429_, v___y_430_, v___y_431_);
v___y_474_ = _res.v0;
v___y_475_ = _res.v1;
}
if (v___y_475_ == 0)
{
lean_object* v___x_477_; 
if (v_isShared_473_ == 0)
{
lean_ctor_set(v___x_472_, 0, v___y_474_);
v___x_477_ = v___x_472_;
goto v_reusejp_476_;
}
else
{
lean_object* v_reuseFailAlloc_478_; 
v_reuseFailAlloc_478_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_478_, 0, v___y_474_);
v___x_477_ = v_reuseFailAlloc_478_;
goto v_reusejp_476_;
}
v_reusejp_476_:
{
v_a_439_ = v___x_477_;
goto v___jp_438_;
}
}
else
{
uint8_t v_tag_479_; 
lean_del_object(v___x_472_);
lean_dec_ref(v_bs_x27_437_);
lean_dec_ref(v_f_423_);
v_tag_479_ = 1;
struct lean_results_1 _res = {v___y_474_, v_tag_479_};
return _res;
}
}
}
default: LEAN_UNREACHABLE();
}
v___jp_438_:
{
size_t v___x_440_; size_t v___x_441_; lean_object* v___x_442_; 
v___x_440_ = ((size_t)1ULL);
v___x_441_ = lean_usize_add(v_i_425_, v___x_440_);
v___x_442_ = lean_array_uset(v_bs_x27_437_, v_i_425_, v_a_439_);
v_i_425_ = v___x_441_;
v_bs_426_ = v___x_442_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__2___boxed(lean_object* v_pu_481_, lean_object* v_f_482_, lean_object* v_sz_483_, lean_object* v_i_484_, lean_object* v_bs_485_, lean_object* v___y_486_, lean_object* v___y_487_, lean_object* v___y_488_, lean_object* v___y_489_, lean_object* v___y_490_, lean_object* v___y_491_){
_start:
{
uint8_t v_pu_boxed_492_; size_t v_sz_boxed_493_; size_t v_i_boxed_494_; lean_object* v_res_495_; 
v_pu_boxed_492_ = lean_unbox(v_pu_481_);
v_sz_boxed_493_ = lean_unbox_usize(v_sz_483_);
lean_dec(v_sz_483_);
v_i_boxed_494_ = lean_unbox_usize(v_i_484_);
lean_dec(v_i_484_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__2(v_pu_boxed_492_, v_f_482_, v_sz_boxed_493_, v_i_boxed_494_, v_bs_485_, v___y_486_, v___y_487_, v___y_488_, v___y_489_, v___y_490_);
v_res_495_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_495_, 0, _res.v0);
}
lean_dec(v___y_490_);
lean_dec_ref(v___y_489_);
lean_dec(v___y_488_);
lean_dec_ref(v___y_487_);
lean_dec(v___y_486_);
return v_res_495_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___boxed(lean_object* v_pu_496_, lean_object* v_f_497_, lean_object* v_c_498_, lean_object* v_a_499_, lean_object* v_a_500_, lean_object* v_a_501_, lean_object* v_a_502_, lean_object* v_a_503_, lean_object* v_a_504_){
_start:
{
uint8_t v_pu_boxed_505_; lean_object* v_res_506_; 
v_pu_boxed_505_ = lean_unbox(v_pu_496_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(v_pu_boxed_505_, v_f_497_, v_c_498_, v_a_499_, v_a_500_, v_a_501_, v_a_502_, v_a_503_);
v_res_506_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_506_, 0, _res.v0);
}
lean_dec(v_a_503_);
lean_dec_ref(v_a_502_);
lean_dec(v_a_501_);
lean_dec_ref(v_a_500_);
lean_dec(v_a_499_);
return v_res_506_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__0(lean_object* v_00_u03b2_507_, lean_object* v_k_508_, lean_object* v_t_509_){
_start:
{
uint8_t v___x_510_; 
v___x_510_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__0___redArg(v_k_508_, v_t_509_);
return v___x_510_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__0___boxed(lean_object* v_00_u03b2_511_, lean_object* v_k_512_, lean_object* v_t_513_){
_start:
{
uint8_t v_res_514_; lean_object* v_r_515_; 
v_res_514_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__0(v_00_u03b2_511_, v_k_512_, v_t_513_);
lean_dec(v_t_513_);
lean_dec(v_k_512_);
v_r_515_ = lean_box(v_res_514_);
return v_r_515_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_CompilerM_codeBind(uint8_t v_pu_516_, lean_object* v_c_517_, lean_object* v_f_518_, lean_object* v_a_519_, lean_object* v_a_520_, lean_object* v_a_521_, lean_object* v_a_522_){
_start:
{
lean_object* v___x_524_; 
v___x_524_ = lean_box(1);
return l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(v_pu_516_, v_f_518_, v_c_517_, v___x_524_, v_a_519_, v_a_520_, v_a_521_, v_a_522_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CompilerM_codeBind___boxed(lean_object* v_pu_527_, lean_object* v_c_528_, lean_object* v_f_529_, lean_object* v_a_530_, lean_object* v_a_531_, lean_object* v_a_532_, lean_object* v_a_533_, lean_object* v_a_534_){
_start:
{
uint8_t v_pu_boxed_535_; lean_object* v_res_536_; 
v_pu_boxed_535_ = lean_unbox(v_pu_527_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_CompilerM_codeBind(v_pu_boxed_535_, v_c_528_, v_f_529_, v_a_530_, v_a_531_, v_a_532_, v_a_533_);
v_res_536_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_536_, 0, _res.v0);
}
lean_dec(v_a_533_);
lean_dec_ref(v_a_532_);
lean_dec(v_a_531_);
lean_dec_ref(v_a_530_);
return v_res_536_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCodeBindReaderT___redArg___lam__0(lean_object* v_f_539_, lean_object* v_ctx_540_, lean_object* v_fvarId_541_){
_start:
{
lean_object* v___x_542_; 
v___x_542_ = lean_apply_2(v_f_539_, v_fvarId_541_, v_ctx_540_);
return v___x_542_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCodeBindReaderT___redArg___lam__1(lean_object* v_inst_543_, uint8_t v_pu_544_, lean_object* v_c_545_, lean_object* v_f_546_, lean_object* v_ctx_547_){
_start:
{
lean_object* v___f_548_; lean_object* v___x_549_; lean_object* v___x_550_; 
v___f_548_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instMonadCodeBindReaderT___redArg___lam__0), 3, 2);
lean_closure_set(v___f_548_, 0, v_f_546_);
lean_closure_set(v___f_548_, 1, v_ctx_547_);
v___x_549_ = lean_box(v_pu_544_);
v___x_550_ = lean_apply_3(v_inst_543_, v___x_549_, v_c_545_, v___f_548_);
return v___x_550_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCodeBindReaderT___redArg___lam__1___boxed(lean_object* v_inst_551_, lean_object* v_pu_552_, lean_object* v_c_553_, lean_object* v_f_554_, lean_object* v_ctx_555_){
_start:
{
uint8_t v_pu_21__boxed_556_; lean_object* v_res_557_; 
v_pu_21__boxed_556_ = lean_unbox(v_pu_552_);
v_res_557_ = l_Lean_Compiler_LCNF_instMonadCodeBindReaderT___redArg___lam__1(v_inst_551_, v_pu_21__boxed_556_, v_c_553_, v_f_554_, v_ctx_555_);
return v_res_557_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCodeBindReaderT___redArg(lean_object* v_inst_558_){
_start:
{
lean_object* v___f_559_; 
v___f_559_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instMonadCodeBindReaderT___redArg___lam__1___boxed), 5, 1);
lean_closure_set(v___f_559_, 0, v_inst_558_);
return v___f_559_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCodeBindReaderT(lean_object* v_m_560_, lean_object* v_00_u03c1_561_, lean_object* v_inst_562_){
_start:
{
lean_object* v___f_563_; 
v___f_563_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instMonadCodeBindReaderT___redArg___lam__1___boxed), 5, 1);
lean_closure_set(v___f_563_, 0, v_inst_562_);
return v___f_563_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCodeBindStateRefT_x27OfSTWorld___redArg___lam__0(lean_object* v_f_564_, lean_object* v_sref_565_, lean_object* v_fvarId_566_){
_start:
{
lean_object* v___x_567_; 
v___x_567_ = lean_apply_2(v_f_564_, v_fvarId_566_, v_sref_565_);
return v___x_567_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCodeBindStateRefT_x27OfSTWorld___redArg___lam__1(lean_object* v_inst_568_, uint8_t v_pu_569_, lean_object* v_c_570_, lean_object* v_f_571_, lean_object* v_sref_572_){
_start:
{
lean_object* v___f_573_; lean_object* v___x_574_; lean_object* v___x_575_; 
v___f_573_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instMonadCodeBindStateRefT_x27OfSTWorld___redArg___lam__0), 3, 2);
lean_closure_set(v___f_573_, 0, v_f_571_);
lean_closure_set(v___f_573_, 1, v_sref_572_);
v___x_574_ = lean_box(v_pu_569_);
v___x_575_ = lean_apply_3(v_inst_568_, v___x_574_, v_c_570_, v___f_573_);
return v___x_575_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCodeBindStateRefT_x27OfSTWorld___redArg___lam__1___boxed(lean_object* v_inst_576_, lean_object* v_pu_577_, lean_object* v_c_578_, lean_object* v_f_579_, lean_object* v_sref_580_){
_start:
{
uint8_t v_pu_23__boxed_581_; lean_object* v_res_582_; 
v_pu_23__boxed_581_ = lean_unbox(v_pu_577_);
v_res_582_ = l_Lean_Compiler_LCNF_instMonadCodeBindStateRefT_x27OfSTWorld___redArg___lam__1(v_inst_576_, v_pu_23__boxed_581_, v_c_578_, v_f_579_, v_sref_580_);
return v_res_582_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCodeBindStateRefT_x27OfSTWorld___redArg(lean_object* v_inst_583_){
_start:
{
lean_object* v___f_584_; 
v___f_584_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instMonadCodeBindStateRefT_x27OfSTWorld___redArg___lam__1___boxed), 5, 1);
lean_closure_set(v___f_584_, 0, v_inst_583_);
return v___f_584_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCodeBindStateRefT_x27OfSTWorld(lean_object* v_00_u03c9_585_, lean_object* v_m_586_, lean_object* v_00_u03c3_587_, lean_object* v_inst_588_, lean_object* v_inst_589_){
_start:
{
lean_object* v___f_590_; 
v___f_590_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instMonadCodeBindStateRefT_x27OfSTWorld___redArg___lam__1___boxed), 5, 1);
lean_closure_set(v___f_590_, 0, v_inst_589_);
return v___f_590_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_mkNewParams_go(uint8_t v_pu_593_, lean_object* v_type_594_, lean_object* v_xs_595_, lean_object* v_ps_596_, lean_object* v_a_597_, lean_object* v_a_598_, lean_object* v_a_599_, lean_object* v_a_600_){
_start:
{
if (lean_ptr_tag(v_type_594_) == 7)
{
lean_object* v_binderType_602_; lean_object* v_body_603_; lean_object* v_d_604_; uint8_t v___x_605_; lean_object* v___y_606_; uint8_t v___y_607_; 
v_binderType_602_ = lean_ctor_get(v_type_594_, 1);
lean_inc_ref(v_binderType_602_);
v_body_603_ = lean_ctor_get(v_type_594_, 2);
lean_inc_ref(v_body_603_);
lean_dec_ref_known(v_type_594_, 3);
v_d_604_ = lean_expr_instantiate_rev(v_binderType_602_, v_xs_595_);
lean_dec_ref(v_binderType_602_);
v___x_605_ = l_Lean_isMarkedBorrowed(v_d_604_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkAuxParam(v_pu_593_, v_d_604_, v___x_605_, v_a_597_, v_a_598_, v_a_599_, v_a_600_);
v___y_606_ = _res.v0;
v___y_607_ = _res.v1;
}
if (v___y_607_ == 0)
{
lean_object* v_fvarId_608_; lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; 
v_fvarId_608_ = lean_ctor_get(v___y_606_, 0);
lean_inc(v_fvarId_608_);
v___x_609_ = l_Lean_Expr_fvar___override(v_fvarId_608_);
v___x_610_ = lean_array_push(v_xs_595_, v___x_609_);
v___x_611_ = lean_array_push(v_ps_596_, v___y_606_);
v_type_594_ = v_body_603_;
v_xs_595_ = v___x_610_;
v_ps_596_ = v___x_611_;
goto _start;
}
else
{
uint8_t v_tag_614_; 
lean_dec_ref(v_body_603_);
lean_dec_ref(v_ps_596_);
lean_dec_ref(v_xs_595_);
v_tag_614_ = 1;
struct lean_results_1 _res = {v___y_606_, v_tag_614_};
return _res;
}
}
else
{
lean_object* v_type_615_; lean_object* v_type_x27_616_; uint8_t v___x_617_; 
v_type_615_ = lean_expr_instantiate_rev(v_type_594_, v_xs_595_);
lean_dec_ref(v_xs_595_);
lean_dec_ref(v_type_594_);
v_type_x27_616_ = l_Lean_Expr_headBeta(v_type_615_);
v___x_617_ = lean_expr_eqv(v_type_x27_616_, v_type_615_);
lean_dec_ref(v_type_615_);
if (v___x_617_ == 0)
{
lean_object* v___x_618_; 
v___x_618_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_mkNewParams_go___closed__0));
v_type_594_ = v_type_x27_616_;
v_xs_595_ = v___x_618_;
goto _start;
}
else
{
uint8_t v_tag_621_; 
lean_dec_ref(v_type_x27_616_);
v_tag_621_ = 0;
struct lean_results_1 _res = {v_ps_596_, v_tag_621_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_mkNewParams_go___boxed(lean_object* v_pu_622_, lean_object* v_type_623_, lean_object* v_xs_624_, lean_object* v_ps_625_, lean_object* v_a_626_, lean_object* v_a_627_, lean_object* v_a_628_, lean_object* v_a_629_, lean_object* v_a_630_){
_start:
{
uint8_t v_pu_boxed_631_; lean_object* v_res_632_; 
v_pu_boxed_631_ = lean_unbox(v_pu_622_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_mkNewParams_go(v_pu_boxed_631_, v_type_623_, v_xs_624_, v_ps_625_, v_a_626_, v_a_627_, v_a_628_, v_a_629_);
v_res_632_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_632_, 0, _res.v0);
}
lean_dec(v_a_629_);
lean_dec_ref(v_a_628_);
lean_dec(v_a_627_);
lean_dec_ref(v_a_626_);
return v_res_632_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_mkNewParams(uint8_t v_pu_633_, lean_object* v_type_634_, lean_object* v_a_635_, lean_object* v_a_636_, lean_object* v_a_637_, lean_object* v_a_638_){
_start:
{
lean_object* v___x_640_; 
v___x_640_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_mkNewParams_go___closed__0));
return l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_mkNewParams_go(v_pu_633_, v_type_634_, v___x_640_, v___x_640_, v_a_635_, v_a_636_, v_a_637_, v_a_638_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkNewParams___boxed(lean_object* v_pu_643_, lean_object* v_type_644_, lean_object* v_a_645_, lean_object* v_a_646_, lean_object* v_a_647_, lean_object* v_a_648_, lean_object* v_a_649_){
_start:
{
uint8_t v_pu_boxed_650_; lean_object* v_res_651_; 
v_pu_boxed_650_ = lean_unbox(v_pu_643_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkNewParams(v_pu_boxed_650_, v_type_644_, v_a_645_, v_a_646_, v_a_647_, v_a_648_);
v_res_651_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_651_, 0, _res.v0);
}
lean_dec(v_a_648_);
lean_dec_ref(v_a_647_);
lean_dec(v_a_646_);
lean_dec_ref(v_a_645_);
return v_res_651_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_isEtaExpandCandidateCore(lean_object* v_type_652_, lean_object* v_params_653_){
_start:
{
lean_object* v_typeArity_654_; lean_object* v_valueArity_655_; uint8_t v___x_656_; 
v_typeArity_654_ = l_Lean_Compiler_LCNF_getArrowArity(v_type_652_);
v_valueArity_655_ = lean_array_get_size(v_params_653_);
v___x_656_ = lean_nat_dec_lt(v_valueArity_655_, v_typeArity_654_);
lean_dec(v_typeArity_654_);
return v___x_656_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isEtaExpandCandidateCore___boxed(lean_object* v_type_657_, lean_object* v_params_658_){
_start:
{
uint8_t v_res_659_; lean_object* v_r_660_; 
v_res_659_ = l_Lean_Compiler_LCNF_isEtaExpandCandidateCore(v_type_657_, v_params_658_);
lean_dec_ref(v_params_658_);
lean_dec_ref(v_type_657_);
v_r_660_ = lean_box(v_res_659_);
return v_r_660_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_FunDecl_isEtaExpandCandidate(lean_object* v_decl_661_){
_start:
{
lean_object* v_params_662_; lean_object* v_type_663_; uint8_t v___x_664_; 
v_params_662_ = lean_ctor_get(v_decl_661_, 2);
v_type_663_ = lean_ctor_get(v_decl_661_, 3);
v___x_664_ = l_Lean_Compiler_LCNF_isEtaExpandCandidateCore(v_type_663_, v_params_662_);
return v___x_664_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_isEtaExpandCandidate___boxed(lean_object* v_decl_665_){
_start:
{
uint8_t v_res_666_; lean_object* v_r_667_; 
v_res_666_ = l_Lean_Compiler_LCNF_FunDecl_isEtaExpandCandidate(v_decl_665_);
lean_dec_ref(v_decl_665_);
v_r_667_ = lean_box(v_res_666_);
return v_r_667_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_etaExpandCore___lam__0(lean_object* v___x_671_, uint8_t v___x_672_, lean_object* v_fvarId_673_, lean_object* v___y_674_, lean_object* v___y_675_, lean_object* v___y_676_, lean_object* v___y_677_){
_start:
{
lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___y_681_; uint8_t v___y_682_; 
v___x_679_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_679_, 0, v_fvarId_673_);
lean_ctor_set(v___x_679_, 1, v___x_671_);
v___x_680_ = ((lean_object*)(l_Lean_Compiler_LCNF_etaExpandCore___lam__0___closed__1));
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkAuxLetDecl(v___x_672_, v___x_679_, v___x_680_, v___y_674_, v___y_675_, v___y_676_, v___y_677_);
v___y_681_ = _res.v0;
v___y_682_ = _res.v1;
}
if (v___y_682_ == 0)
{
lean_object* v_fvarId_683_; lean_object* v___x_684_; lean_object* v___x_685_; uint8_t v_tag_686_; 
v_fvarId_683_ = lean_ctor_get(v___y_681_, 0);
lean_inc(v_fvarId_683_);
v___x_684_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_684_, 0, v_fvarId_683_);
v___x_685_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_685_, 0, v___y_681_);
lean_ctor_set(v___x_685_, 1, v___x_684_);
v_tag_686_ = 0;
struct lean_results_1 _res = {v___x_685_, v_tag_686_};
return _res;
}
else
{
uint8_t v_tag_687_; 
v_tag_687_ = 1;
struct lean_results_1 _res = {v___y_681_, v_tag_687_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_etaExpandCore___lam__0___boxed(lean_object* v___x_688_, lean_object* v___x_689_, lean_object* v_fvarId_690_, lean_object* v___y_691_, lean_object* v___y_692_, lean_object* v___y_693_, lean_object* v___y_694_, lean_object* v___y_695_){
_start:
{
uint8_t v___x_616__boxed_696_; lean_object* v_res_697_; 
v___x_616__boxed_696_ = lean_unbox(v___x_689_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_etaExpandCore___lam__0(v___x_688_, v___x_616__boxed_696_, v_fvarId_690_, v___y_691_, v___y_692_, v___y_693_, v___y_694_);
v_res_697_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_697_, 0, _res.v0);
}
lean_dec(v___y_694_);
lean_dec_ref(v___y_693_);
lean_dec(v___y_692_);
lean_dec_ref(v___y_691_);
return v_res_697_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_etaExpandCore_spec__1(size_t v_sz_698_, size_t v_i_699_, lean_object* v_bs_700_){
_start:
{
uint8_t v___x_701_; 
v___x_701_ = lean_usize_dec_lt(v_i_699_, v_sz_698_);
if (v___x_701_ == 0)
{
return v_bs_700_;
}
else
{
lean_object* v_v_702_; lean_object* v_fvarId_703_; lean_object* v___x_704_; lean_object* v_bs_x27_705_; lean_object* v___x_706_; size_t v___x_707_; size_t v___x_708_; lean_object* v___x_709_; 
v_v_702_ = lean_array_uget_borrowed(v_bs_700_, v_i_699_);
v_fvarId_703_ = lean_ctor_get(v_v_702_, 0);
lean_inc(v_fvarId_703_);
v___x_704_ = lean_unsigned_to_nat(0u);
v_bs_x27_705_ = lean_array_uset(v_bs_700_, v_i_699_, v___x_704_);
v___x_706_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_706_, 0, v_fvarId_703_);
v___x_707_ = ((size_t)1ULL);
v___x_708_ = lean_usize_add(v_i_699_, v___x_707_);
v___x_709_ = lean_array_uset(v_bs_x27_705_, v_i_699_, v___x_706_);
v_i_699_ = v___x_708_;
v_bs_700_ = v___x_709_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_etaExpandCore_spec__1___boxed(lean_object* v_sz_711_, lean_object* v_i_712_, lean_object* v_bs_713_){
_start:
{
size_t v_sz_boxed_714_; size_t v_i_boxed_715_; lean_object* v_res_716_; 
v_sz_boxed_714_ = lean_unbox_usize(v_sz_711_);
lean_dec(v_sz_711_);
v_i_boxed_715_ = lean_unbox_usize(v_i_712_);
lean_dec(v_i_712_);
v_res_716_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_etaExpandCore_spec__1(v_sz_boxed_714_, v_i_boxed_715_, v_bs_713_);
return v_res_716_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_etaExpandCore_spec__0(size_t v_sz_717_, size_t v_i_718_, lean_object* v_bs_719_){
_start:
{
uint8_t v___x_720_; 
v___x_720_ = lean_usize_dec_lt(v_i_718_, v_sz_717_);
if (v___x_720_ == 0)
{
return v_bs_719_;
}
else
{
lean_object* v_v_721_; lean_object* v_fvarId_722_; lean_object* v___x_723_; lean_object* v_bs_x27_724_; lean_object* v___x_725_; size_t v___x_726_; size_t v___x_727_; lean_object* v___x_728_; 
v_v_721_ = lean_array_uget_borrowed(v_bs_719_, v_i_718_);
v_fvarId_722_ = lean_ctor_get(v_v_721_, 0);
lean_inc(v_fvarId_722_);
v___x_723_ = lean_unsigned_to_nat(0u);
v_bs_x27_724_ = lean_array_uset(v_bs_719_, v_i_718_, v___x_723_);
v___x_725_ = l_Lean_mkFVar(v_fvarId_722_);
v___x_726_ = ((size_t)1ULL);
v___x_727_ = lean_usize_add(v_i_718_, v___x_726_);
v___x_728_ = lean_array_uset(v_bs_x27_724_, v_i_718_, v___x_725_);
v_i_718_ = v___x_727_;
v_bs_719_ = v___x_728_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_etaExpandCore_spec__0___boxed(lean_object* v_sz_730_, lean_object* v_i_731_, lean_object* v_bs_732_){
_start:
{
size_t v_sz_boxed_733_; size_t v_i_boxed_734_; lean_object* v_res_735_; 
v_sz_boxed_733_ = lean_unbox_usize(v_sz_730_);
lean_dec(v_sz_730_);
v_i_boxed_734_ = lean_unbox_usize(v_i_731_);
lean_dec(v_i_731_);
v_res_735_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_etaExpandCore_spec__0(v_sz_boxed_733_, v_i_boxed_734_, v_bs_732_);
return v_res_735_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_etaExpandCore(lean_object* v_type_736_, lean_object* v_params_737_, lean_object* v_value_738_, lean_object* v_a_739_, lean_object* v_a_740_, lean_object* v_a_741_, lean_object* v_a_742_){
_start:
{
size_t v_sz_744_; size_t v___x_745_; lean_object* v___x_746_; lean_object* v___y_747_; uint8_t v___y_748_; 
v_sz_744_ = lean_array_size(v_params_737_);
v___x_745_ = ((size_t)0ULL);
lean_inc_ref(v_params_737_);
v___x_746_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_etaExpandCore_spec__0(v_sz_744_, v___x_745_, v_params_737_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_instantiateForall(v_type_736_, v___x_746_, v_a_741_, v_a_742_);
v___y_747_ = _res.v0;
v___y_748_ = _res.v1;
}
lean_dec_ref(v___x_746_);
if (v___y_748_ == 0)
{
uint8_t v___x_749_; lean_object* v___y_750_; uint8_t v___y_751_; 
v___x_749_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_mkNewParams(v___x_749_, v___y_747_, v_a_739_, v_a_740_, v_a_741_, v_a_742_);
v___y_750_ = _res.v0;
v___y_751_ = _res.v1;
}
if (v___y_751_ == 0)
{
lean_object* v___x_752_; size_t v_sz_753_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___f_756_; lean_object* v___y_757_; uint8_t v___y_758_; 
v___x_752_ = l_Array_append___redArg(v_params_737_, v___y_750_);
v_sz_753_ = lean_array_size(v___y_750_);
v___x_754_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_etaExpandCore_spec__1(v_sz_753_, v___x_745_, v___y_750_);
v___x_755_ = lean_box(v___x_749_);
v___f_756_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_etaExpandCore___lam__0___boxed), 8, 2);
lean_closure_set(v___f_756_, 0, v___x_754_);
lean_closure_set(v___f_756_, 1, v___x_755_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_CompilerM_codeBind(v___x_749_, v_value_738_, v___f_756_, v_a_739_, v_a_740_, v_a_741_, v_a_742_);
v___y_757_ = _res.v0;
v___y_758_ = _res.v1;
}
if (v___y_758_ == 0)
{
lean_object* v___x_759_; uint8_t v_tag_760_; 
v___x_759_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_759_, 0, v___x_752_);
lean_ctor_set(v___x_759_, 1, v___y_757_);
v_tag_760_ = 0;
struct lean_results_1 _res = {v___x_759_, v_tag_760_};
return _res;
}
else
{
uint8_t v_tag_761_; 
lean_dec_ref(v___x_752_);
v_tag_761_ = 1;
struct lean_results_1 _res = {v___y_757_, v_tag_761_};
return _res;
}
}
else
{
uint8_t v_tag_762_; 
lean_dec_ref(v_value_738_);
lean_dec_ref(v_params_737_);
v_tag_762_ = 1;
struct lean_results_1 _res = {v___y_750_, v_tag_762_};
return _res;
}
}
else
{
uint8_t v_tag_763_; 
lean_dec_ref(v_value_738_);
lean_dec_ref(v_params_737_);
v_tag_763_ = 1;
struct lean_results_1 _res = {v___y_747_, v_tag_763_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_etaExpandCore___boxed(lean_object* v_type_764_, lean_object* v_params_765_, lean_object* v_value_766_, lean_object* v_a_767_, lean_object* v_a_768_, lean_object* v_a_769_, lean_object* v_a_770_, lean_object* v_a_771_){
_start:
{
lean_object* v_res_772_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_etaExpandCore(v_type_764_, v_params_765_, v_value_766_, v_a_767_, v_a_768_, v_a_769_, v_a_770_);
v_res_772_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_772_, 0, _res.v0);
}
lean_dec(v_a_770_);
lean_dec_ref(v_a_769_);
lean_dec(v_a_768_);
lean_dec_ref(v_a_767_);
return v_res_772_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_etaExpandCore_x3f(lean_object* v_type_773_, lean_object* v_params_774_, lean_object* v_value_775_, lean_object* v_a_776_, lean_object* v_a_777_, lean_object* v_a_778_, lean_object* v_a_779_){
_start:
{
uint8_t v___x_781_; 
v___x_781_ = l_Lean_Compiler_LCNF_isEtaExpandCandidateCore(v_type_773_, v_params_774_);
if (v___x_781_ == 0)
{
lean_object* v___x_782_; uint8_t v_tag_783_; 
lean_dec_ref(v_value_775_);
lean_dec_ref(v_params_774_);
lean_dec_ref(v_type_773_);
v___x_782_ = lean_box(0);
v_tag_783_ = 0;
struct lean_results_1 _res = {v___x_782_, v_tag_783_};
return _res;
}
else
{
lean_object* v___y_784_; uint8_t v___y_785_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_etaExpandCore(v_type_773_, v_params_774_, v_value_775_, v_a_776_, v_a_777_, v_a_778_, v_a_779_);
v___y_784_ = _res.v0;
v___y_785_ = _res.v1;
}
if (v___y_785_ == 0)
{
lean_object* v___x_786_; uint8_t v_tag_787_; 
v___x_786_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_786_, 0, v___y_784_);
v_tag_787_ = 0;
struct lean_results_1 _res = {v___x_786_, v_tag_787_};
return _res;
}
else
{
uint8_t v_tag_788_; 
v_tag_788_ = 1;
struct lean_results_1 _res = {v___y_784_, v_tag_788_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_etaExpandCore_x3f___boxed(lean_object* v_type_789_, lean_object* v_params_790_, lean_object* v_value_791_, lean_object* v_a_792_, lean_object* v_a_793_, lean_object* v_a_794_, lean_object* v_a_795_, lean_object* v_a_796_){
_start:
{
lean_object* v_res_797_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_etaExpandCore_x3f(v_type_789_, v_params_790_, v_value_791_, v_a_792_, v_a_793_, v_a_794_, v_a_795_);
v_res_797_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_797_, 0, _res.v0);
}
lean_dec(v_a_795_);
lean_dec_ref(v_a_794_);
lean_dec(v_a_793_);
lean_dec_ref(v_a_792_);
return v_res_797_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_FunDecl_etaExpand(lean_object* v_decl_798_, lean_object* v_a_799_, lean_object* v_a_800_, lean_object* v_a_801_, lean_object* v_a_802_){
_start:
{
lean_object* v_params_804_; lean_object* v_type_805_; lean_object* v_value_806_; uint8_t v___x_807_; lean_object* v___y_808_; uint8_t v___y_809_; 
v_params_804_ = lean_ctor_get(v_decl_798_, 2);
v_type_805_ = lean_ctor_get(v_decl_798_, 3);
v_value_806_ = lean_ctor_get(v_decl_798_, 4);
v___x_807_ = 0;
lean_inc_ref(v_value_806_);
lean_inc_ref(v_params_804_);
lean_inc_ref(v_type_805_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_etaExpandCore_x3f(v_type_805_, v_params_804_, v_value_806_, v_a_799_, v_a_800_, v_a_801_, v_a_802_);
v___y_808_ = _res.v0;
v___y_809_ = _res.v1;
}
if (v___y_809_ == 0)
{
if (lean_obj_tag(v___y_808_) == 1)
{
lean_object* v_val_810_; lean_object* v_fst_811_; lean_object* v_snd_812_; 
lean_inc_ref(v_type_805_);
v_val_810_ = lean_ctor_get(v___y_808_, 0);
lean_inc(v_val_810_);
lean_dec_ref_known(v___y_808_, 1);
v_fst_811_ = lean_ctor_get(v_val_810_, 0);
lean_inc(v_fst_811_);
v_snd_812_ = lean_ctor_get(v_val_810_, 1);
lean_inc(v_snd_812_);
lean_dec(v_val_810_);
return l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_807_, v_decl_798_, v_type_805_, v_fst_811_, v_snd_812_, v_a_800_);
}
else
{
uint8_t v_tag_815_; 
lean_dec(v___y_808_);
v_tag_815_ = 0;
struct lean_results_1 _res = {v_decl_798_, v_tag_815_};
return _res;
}
}
else
{
uint8_t v_tag_816_; 
lean_dec_ref(v_decl_798_);
v_tag_816_ = 1;
struct lean_results_1 _res = {v___y_808_, v_tag_816_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_etaExpand___boxed(lean_object* v_decl_817_, lean_object* v_a_818_, lean_object* v_a_819_, lean_object* v_a_820_, lean_object* v_a_821_, lean_object* v_a_822_){
_start:
{
lean_object* v_res_823_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_FunDecl_etaExpand(v_decl_817_, v_a_818_, v_a_819_, v_a_820_, v_a_821_);
v_res_823_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_823_, 0, _res.v0);
}
lean_dec(v_a_821_);
lean_dec_ref(v_a_820_);
lean_dec(v_a_819_);
lean_dec_ref(v_a_818_);
return v_res_823_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Decl_etaExpand(lean_object* v_decl_824_, lean_object* v_a_825_, lean_object* v_a_826_, lean_object* v_a_827_, lean_object* v_a_828_){
_start:
{
lean_object* v_value_830_; 
v_value_830_ = lean_ctor_get(v_decl_824_, 1);
lean_inc_ref(v_value_830_);
if (lean_ptr_tag(v_value_830_) == 0)
{
lean_object* v_toSignature_831_; uint8_t v_recursive_832_; lean_object* v_inlineAttr_x3f_833_; lean_object* v_code_834_; lean_object* v___x_836_; uint8_t v_isShared_837_; uint8_t v_isSharedCheck_871_; 
v_toSignature_831_ = lean_ctor_get(v_decl_824_, 0);
lean_inc_ref(v_toSignature_831_);
v_recursive_832_ = lean_ctor_get_uint8(v_decl_824_, sizeof(void*)*3);
v_inlineAttr_x3f_833_ = lean_ctor_get(v_decl_824_, 2);
v_code_834_ = lean_ctor_get(v_value_830_, 0);
v_isSharedCheck_871_ = !lean_is_exclusive(v_value_830_);
if (v_isSharedCheck_871_ == 0)
{
v___x_836_ = v_value_830_;
v_isShared_837_ = v_isSharedCheck_871_;
goto v_resetjp_835_;
}
else
{
lean_inc(v_code_834_);
lean_dec(v_value_830_);
v___x_836_ = lean_box(0);
v_isShared_837_ = v_isSharedCheck_871_;
goto v_resetjp_835_;
}
v_resetjp_835_:
{
lean_object* v_name_838_; lean_object* v_levelParams_839_; lean_object* v_type_840_; lean_object* v_params_841_; uint8_t v_safe_842_; lean_object* v___x_844_; uint8_t v_isShared_845_; uint8_t v_isSharedCheck_870_; 
v_name_838_ = lean_ctor_get(v_toSignature_831_, 0);
v_levelParams_839_ = lean_ctor_get(v_toSignature_831_, 1);
v_type_840_ = lean_ctor_get(v_toSignature_831_, 2);
v_params_841_ = lean_ctor_get(v_toSignature_831_, 3);
v_safe_842_ = lean_ctor_get_uint8(v_toSignature_831_, sizeof(void*)*4);
v_isSharedCheck_870_ = !lean_is_exclusive(v_toSignature_831_);
if (v_isSharedCheck_870_ == 0)
{
v___x_844_ = v_toSignature_831_;
v_isShared_845_ = v_isSharedCheck_870_;
goto v_resetjp_843_;
}
else
{
lean_inc(v_params_841_);
lean_inc(v_type_840_);
lean_inc(v_levelParams_839_);
lean_inc(v_name_838_);
lean_dec(v_toSignature_831_);
v___x_844_ = lean_box(0);
v_isShared_845_ = v_isSharedCheck_870_;
goto v_resetjp_843_;
}
v_resetjp_843_:
{
lean_object* v___y_846_; uint8_t v___y_847_; 
lean_inc_ref(v_type_840_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_etaExpandCore_x3f(v_type_840_, v_params_841_, v_code_834_, v_a_825_, v_a_826_, v_a_827_, v_a_828_);
v___y_846_ = _res.v0;
v___y_847_ = _res.v1;
}
if (v___y_847_ == 0)
{
if (lean_obj_tag(v___y_846_) == 1)
{
lean_object* v___x_849_; uint8_t v_isShared_850_; uint8_t v_isSharedCheck_864_; 
lean_inc(v_inlineAttr_x3f_833_);
v_isSharedCheck_864_ = !lean_is_exclusive(v_decl_824_);
if (v_isSharedCheck_864_ == 0)
{
lean_object* v_unused_865_; lean_object* v_unused_866_; lean_object* v_unused_867_; 
v_unused_865_ = lean_ctor_get(v_decl_824_, 2);
lean_dec(v_unused_865_);
v_unused_866_ = lean_ctor_get(v_decl_824_, 1);
lean_dec(v_unused_866_);
v_unused_867_ = lean_ctor_get(v_decl_824_, 0);
lean_dec(v_unused_867_);
v___x_849_ = v_decl_824_;
v_isShared_850_ = v_isSharedCheck_864_;
goto v_resetjp_848_;
}
else
{
lean_dec(v_decl_824_);
v___x_849_ = lean_box(0);
v_isShared_850_ = v_isSharedCheck_864_;
goto v_resetjp_848_;
}
v_resetjp_848_:
{
lean_object* v_val_851_; lean_object* v_fst_852_; lean_object* v_snd_853_; lean_object* v___x_855_; 
v_val_851_ = lean_ctor_get(v___y_846_, 0);
lean_inc(v_val_851_);
lean_dec_ref_known(v___y_846_, 1);
v_fst_852_ = lean_ctor_get(v_val_851_, 0);
lean_inc(v_fst_852_);
v_snd_853_ = lean_ctor_get(v_val_851_, 1);
lean_inc(v_snd_853_);
lean_dec(v_val_851_);
if (v_isShared_845_ == 0)
{
lean_ctor_set(v___x_844_, 3, v_fst_852_);
v___x_855_ = v___x_844_;
goto v_reusejp_854_;
}
else
{
lean_object* v_reuseFailAlloc_863_; 
v_reuseFailAlloc_863_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_863_, 0, v_name_838_);
lean_ctor_set(v_reuseFailAlloc_863_, 1, v_levelParams_839_);
lean_ctor_set(v_reuseFailAlloc_863_, 2, v_type_840_);
lean_ctor_set(v_reuseFailAlloc_863_, 3, v_fst_852_);
lean_ctor_set_uint8(v_reuseFailAlloc_863_, sizeof(void*)*4, v_safe_842_);
v___x_855_ = v_reuseFailAlloc_863_;
goto v_reusejp_854_;
}
v_reusejp_854_:
{
lean_object* v___x_857_; 
if (v_isShared_837_ == 0)
{
lean_ctor_set(v___x_836_, 0, v_snd_853_);
v___x_857_ = v___x_836_;
goto v_reusejp_856_;
}
else
{
lean_object* v_reuseFailAlloc_862_; 
v_reuseFailAlloc_862_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_862_, 0, v_snd_853_);
v___x_857_ = v_reuseFailAlloc_862_;
goto v_reusejp_856_;
}
v_reusejp_856_:
{
lean_object* v___x_859_; 
if (v_isShared_850_ == 0)
{
lean_ctor_set(v___x_849_, 1, v___x_857_);
lean_ctor_set(v___x_849_, 0, v___x_855_);
v___x_859_ = v___x_849_;
goto v_reusejp_858_;
}
else
{
lean_object* v_reuseFailAlloc_861_; 
v_reuseFailAlloc_861_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_861_, 0, v___x_855_);
lean_ctor_set(v_reuseFailAlloc_861_, 1, v___x_857_);
lean_ctor_set(v_reuseFailAlloc_861_, 2, v_inlineAttr_x3f_833_);
lean_ctor_set_uint8(v_reuseFailAlloc_861_, sizeof(void*)*3, v_recursive_832_);
v___x_859_ = v_reuseFailAlloc_861_;
goto v_reusejp_858_;
}
v_reusejp_858_:
{
uint8_t v_tag_860_; 
v_tag_860_ = 0;
struct lean_results_1 _res = {v___x_859_, v_tag_860_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_868_; 
lean_dec(v___y_846_);
lean_del_object(v___x_844_);
lean_dec_ref(v_type_840_);
lean_dec(v_levelParams_839_);
lean_dec(v_name_838_);
lean_del_object(v___x_836_);
v_tag_868_ = 0;
struct lean_results_1 _res = {v_decl_824_, v_tag_868_};
return _res;
}
}
else
{
uint8_t v_tag_869_; 
lean_del_object(v___x_844_);
lean_dec_ref(v_type_840_);
lean_dec(v_levelParams_839_);
lean_dec(v_name_838_);
lean_del_object(v___x_836_);
lean_dec_ref(v_decl_824_);
v_tag_869_ = 1;
struct lean_results_1 _res = {v___y_846_, v_tag_869_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_872_; 
lean_dec_ref_known(v_value_830_, 1);
v_tag_872_ = 0;
struct lean_results_1 _res = {v_decl_824_, v_tag_872_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_etaExpand___boxed(lean_object* v_decl_873_, lean_object* v_a_874_, lean_object* v_a_875_, lean_object* v_a_876_, lean_object* v_a_877_, lean_object* v_a_878_){
_start:
{
lean_object* v_res_879_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Decl_etaExpand(v_decl_873_, v_a_874_, v_a_875_, v_a_876_, v_a_877_);
v_res_879_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_879_, 0, _res.v0);
}
lean_dec(v_a_877_);
lean_dec_ref(v_a_876_);
lean_dec(v_a_875_);
lean_dec_ref(v_a_874_);
return v_res_879_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_InferType(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_Bind(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_Bind(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_InferType(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_Bind(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_Bind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_Bind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_Bind(builtin);
}
#ifdef __cplusplus
}
#endif
