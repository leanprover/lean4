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
lean_object* l_Lean_Compiler_LCNF_Code_inferParamType(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_FVarIdSet_insert(lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Compiler_LCNF_getPurity___redArg(lean_object*);
lean_object* l_Lean_Compiler_LCNF_LCtx_toLocalContext(lean_object*, uint8_t);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Compiler_LCNF_mkCasesResultType(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_mkAuxParam(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Code_inferType(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_eraseCode___redArg(uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_eraseParam___redArg(uint8_t, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* l_Lean_Compiler_LCNF_instantiateForall(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
uint8_t l_Lean_isMarkedBorrowed(lean_object*);
lean_object* l_Lean_Expr_fvar___override(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Expr_headBeta(lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Compiler_LCNF_mkAuxLetDecl(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__2(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CompilerM_codeBind(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_mkNewParams_go(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_mkNewParams_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkNewParams(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkNewParams___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_isEtaExpandCandidateCore(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isEtaExpandCandidateCore___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_FunDecl_isEtaExpandCandidate(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_isEtaExpandCandidate___boxed(lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_etaExpandCore___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_x"};
static const lean_object* l_Lean_Compiler_LCNF_etaExpandCore___lam__0___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_etaExpandCore___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_etaExpandCore___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_etaExpandCore___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(181, 1, 28, 251, 11, 9, 217, 106)}};
static const lean_object* l_Lean_Compiler_LCNF_etaExpandCore___lam__0___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_etaExpandCore___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_etaExpandCore___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_etaExpandCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_etaExpandCore_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_etaExpandCore_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_etaExpandCore_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_etaExpandCore_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_etaExpandCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_etaExpandCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_etaExpandCore_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_etaExpandCore_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_etaExpand(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_etaExpand___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_etaExpand(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg(lean_object* v_msg_33_, lean_object* v___y_34_, lean_object* v___y_35_, lean_object* v___y_36_, lean_object* v___y_37_){
_start:
{
lean_object* v_ref_39_; lean_object* v___x_40_; lean_object* v_env_41_; lean_object* v___x_42_; lean_object* v___x_43_; 
v_ref_39_ = lean_ctor_get(v___y_36_, 2);
v___x_40_ = lean_st_ref_get(v___y_37_);
v_env_41_ = lean_ctor_get(v___x_40_, 0);
lean_inc_ref(v_env_41_);
lean_dec(v___x_40_);
v___x_42_ = lean_st_ref_get(v___y_35_);
v___x_43_ = l_Lean_Compiler_LCNF_getPurity___redArg(v___y_34_);
if (lean_ptr_tag(v___x_43_) == 0)
{
lean_object* v_a_44_; lean_object* v___x_46_; uint8_t v_isShared_47_; uint8_t v_isSharedCheck_66_; 
v_a_44_ = lean_ctor_get(v___x_43_, 0);
v_isSharedCheck_66_ = !lean_is_exclusive(v___x_43_);
if (v_isSharedCheck_66_ == 0)
{
v___x_46_ = v___x_43_;
v_isShared_47_ = v_isSharedCheck_66_;
goto v_resetjp_45_;
}
else
{
lean_inc(v_a_44_);
lean_dec(v___x_43_);
v___x_46_ = lean_box(0);
v_isShared_47_ = v_isSharedCheck_66_;
goto v_resetjp_45_;
}
v_resetjp_45_:
{
lean_object* v_lctx_48_; lean_object* v___x_50_; uint8_t v_isShared_51_; uint8_t v_isSharedCheck_64_; 
v_lctx_48_ = lean_ctor_get(v___x_42_, 0);
v_isSharedCheck_64_ = !lean_is_exclusive(v___x_42_);
if (v_isSharedCheck_64_ == 0)
{
lean_object* v_unused_65_; 
v_unused_65_ = lean_ctor_get(v___x_42_, 1);
lean_dec(v_unused_65_);
v___x_50_ = v___x_42_;
v_isShared_51_ = v_isSharedCheck_64_;
goto v_resetjp_49_;
}
else
{
lean_inc(v_lctx_48_);
lean_dec(v___x_42_);
v___x_50_ = lean_box(0);
v_isShared_51_ = v_isSharedCheck_64_;
goto v_resetjp_49_;
}
v_resetjp_49_:
{
uint8_t v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; lean_object* v___x_58_; 
v___x_52_ = lean_unbox(v_a_44_);
lean_dec(v_a_44_);
v___x_53_ = l_Lean_Compiler_LCNF_LCtx_toLocalContext(v_lctx_48_, v___x_52_);
lean_dec_ref(v_lctx_48_);
v___x_54_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_36_);
v___x_55_ = lean_obj_once(&l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg___closed__2, &l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg___closed__2_once, _init_l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg___closed__2);
v___x_56_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_56_, 0, v_env_41_);
lean_ctor_set(v___x_56_, 1, v___x_55_);
lean_ctor_set(v___x_56_, 2, v___x_53_);
lean_ctor_set(v___x_56_, 3, v___x_54_);
if (v_isShared_51_ == 0)
{
lean_ctor_set_tag(v___x_50_, 4);
lean_ctor_set(v___x_50_, 1, v_msg_33_);
lean_ctor_set(v___x_50_, 0, v___x_56_);
v___x_58_ = v___x_50_;
goto v_reusejp_57_;
}
else
{
lean_object* v_reuseFailAlloc_63_; 
v_reuseFailAlloc_63_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_63_, 0, v___x_56_);
lean_ctor_set(v_reuseFailAlloc_63_, 1, v_msg_33_);
v___x_58_ = v_reuseFailAlloc_63_;
goto v_reusejp_57_;
}
v_reusejp_57_:
{
lean_object* v___x_59_; lean_object* v___x_61_; 
lean_inc(v_ref_39_);
v___x_59_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_59_, 0, v_ref_39_);
lean_ctor_set(v___x_59_, 1, v___x_58_);
if (v_isShared_47_ == 0)
{
lean_ctor_set_tag(v___x_46_, 1);
lean_ctor_set(v___x_46_, 0, v___x_59_);
v___x_61_ = v___x_46_;
goto v_reusejp_60_;
}
else
{
lean_object* v_reuseFailAlloc_62_; 
v_reuseFailAlloc_62_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_62_, 0, v___x_59_);
v___x_61_ = v_reuseFailAlloc_62_;
goto v_reusejp_60_;
}
v_reusejp_60_:
{
return v___x_61_;
}
}
}
}
}
else
{
lean_object* v_a_67_; lean_object* v___x_69_; uint8_t v_isShared_70_; uint8_t v_isSharedCheck_74_; 
lean_dec(v___x_42_);
lean_dec_ref(v_env_41_);
lean_dec_ref(v_msg_33_);
v_a_67_ = lean_ctor_get(v___x_43_, 0);
v_isSharedCheck_74_ = !lean_is_exclusive(v___x_43_);
if (v_isSharedCheck_74_ == 0)
{
v___x_69_ = v___x_43_;
v_isShared_70_ = v_isSharedCheck_74_;
goto v_resetjp_68_;
}
else
{
lean_inc(v_a_67_);
lean_dec(v___x_43_);
v___x_69_ = lean_box(0);
v_isShared_70_ = v_isSharedCheck_74_;
goto v_resetjp_68_;
}
v_resetjp_68_:
{
lean_object* v___x_72_; 
if (v_isShared_70_ == 0)
{
v___x_72_ = v___x_69_;
goto v_reusejp_71_;
}
else
{
lean_object* v_reuseFailAlloc_73_; 
v_reuseFailAlloc_73_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_73_, 0, v_a_67_);
v___x_72_ = v_reuseFailAlloc_73_;
goto v_reusejp_71_;
}
v_reusejp_71_:
{
return v___x_72_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg___boxed(lean_object* v_msg_75_, lean_object* v___y_76_, lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_, lean_object* v___y_80_){
_start:
{
lean_object* v_res_81_; 
v_res_81_ = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg(v_msg_75_, v___y_76_, v___y_77_, v___y_78_, v___y_79_);
lean_dec(v___y_79_);
lean_dec_ref(v___y_78_);
lean_dec(v___y_77_);
lean_dec_ref(v___y_76_);
return v_res_81_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1(lean_object* v_00_u03b1_82_, lean_object* v_msg_83_, lean_object* v___y_84_, lean_object* v___y_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_){
_start:
{
lean_object* v___x_90_; 
v___x_90_ = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg(v_msg_83_, v___y_85_, v___y_86_, v___y_87_, v___y_88_);
return v___x_90_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___boxed(lean_object* v_00_u03b1_91_, lean_object* v_msg_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_, lean_object* v___y_97_, lean_object* v___y_98_){
_start:
{
lean_object* v_res_99_; 
v_res_99_ = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1(v_00_u03b1_91_, v_msg_92_, v___y_93_, v___y_94_, v___y_95_, v___y_96_, v___y_97_);
lean_dec(v___y_97_);
lean_dec_ref(v___y_96_);
lean_dec(v___y_95_);
lean_dec_ref(v___y_94_);
lean_dec(v___y_93_);
return v_res_99_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__0___redArg(lean_object* v_k_100_, lean_object* v_t_101_){
_start:
{
if (!lean_is_scalar(v_t_101_))
{
lean_object* v_k_102_; lean_object* v_l_103_; lean_object* v_r_104_; uint8_t v___x_105_; 
v_k_102_ = lean_ctor_get(v_t_101_, 1);
v_l_103_ = lean_ctor_get(v_t_101_, 3);
v_r_104_ = lean_ctor_get(v_t_101_, 4);
v___x_105_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_100_, v_k_102_);
switch(v___x_105_)
{
case 0:
{
v_t_101_ = v_l_103_;
goto _start;
}
case 1:
{
uint8_t v___x_107_; 
v___x_107_ = 1;
return v___x_107_;
}
case 2:
{
v_t_101_ = v_r_104_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_109_; 
v___x_109_ = 0;
return v___x_109_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__0___redArg___boxed(lean_object* v_k_110_, lean_object* v_t_111_){
_start:
{
uint8_t v_res_112_; lean_object* v_r_113_; 
v_res_112_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__0___redArg(v_k_110_, v_t_111_);
lean_dec(v_t_111_);
lean_dec(v_k_110_);
v_r_113_ = lean_box(v_res_112_);
return v_r_113_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__1(void){
_start:
{
lean_object* v___x_115_; lean_object* v___x_116_; 
v___x_115_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__0));
v___x_116_ = l_Lean_stringToMessageData(v___x_115_);
return v___x_116_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__3(void){
_start:
{
lean_object* v___x_118_; lean_object* v___x_119_; 
v___x_118_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__2));
v___x_119_ = l_Lean_stringToMessageData(v___x_118_);
return v___x_119_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__5(void){
_start:
{
lean_object* v___x_121_; lean_object* v___x_122_; 
v___x_121_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__4));
v___x_122_ = l_Lean_stringToMessageData(v___x_121_);
return v___x_122_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(uint8_t v_pu_123_, lean_object* v_f_124_, lean_object* v_c_125_, lean_object* v_a_126_, lean_object* v_a_127_, lean_object* v_a_128_, lean_object* v_a_129_, lean_object* v_a_130_){
_start:
{
switch(lean_ptr_tag(v_c_125_))
{
case 0:
{
lean_object* v_decl_132_; lean_object* v_k_133_; lean_object* v___x_135_; uint8_t v_isShared_136_; uint8_t v_isSharedCheck_149_; 
v_decl_132_ = lean_ctor_get(v_c_125_, 0);
v_k_133_ = lean_ctor_get(v_c_125_, 1);
v_isSharedCheck_149_ = !lean_is_exclusive(v_c_125_);
if (v_isSharedCheck_149_ == 0)
{
v___x_135_ = v_c_125_;
v_isShared_136_ = v_isSharedCheck_149_;
goto v_resetjp_134_;
}
else
{
lean_inc(v_k_133_);
lean_inc(v_decl_132_);
lean_dec(v_c_125_);
v___x_135_ = lean_box(0);
v_isShared_136_ = v_isSharedCheck_149_;
goto v_resetjp_134_;
}
v_resetjp_134_:
{
lean_object* v___x_137_; 
v___x_137_ = l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(v_pu_123_, v_f_124_, v_k_133_, v_a_126_, v_a_127_, v_a_128_, v_a_129_, v_a_130_);
if (lean_ptr_tag(v___x_137_) == 0)
{
lean_object* v_a_138_; lean_object* v___x_140_; uint8_t v_isShared_141_; uint8_t v_isSharedCheck_148_; 
v_a_138_ = lean_ctor_get(v___x_137_, 0);
v_isSharedCheck_148_ = !lean_is_exclusive(v___x_137_);
if (v_isSharedCheck_148_ == 0)
{
v___x_140_ = v___x_137_;
v_isShared_141_ = v_isSharedCheck_148_;
goto v_resetjp_139_;
}
else
{
lean_inc(v_a_138_);
lean_dec(v___x_137_);
v___x_140_ = lean_box(0);
v_isShared_141_ = v_isSharedCheck_148_;
goto v_resetjp_139_;
}
v_resetjp_139_:
{
lean_object* v___x_143_; 
if (v_isShared_136_ == 0)
{
lean_ctor_set(v___x_135_, 1, v_a_138_);
v___x_143_ = v___x_135_;
goto v_reusejp_142_;
}
else
{
lean_object* v_reuseFailAlloc_147_; 
v_reuseFailAlloc_147_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_147_, 0, v_decl_132_);
lean_ctor_set(v_reuseFailAlloc_147_, 1, v_a_138_);
v___x_143_ = v_reuseFailAlloc_147_;
goto v_reusejp_142_;
}
v_reusejp_142_:
{
lean_object* v___x_145_; 
if (v_isShared_141_ == 0)
{
lean_ctor_set(v___x_140_, 0, v___x_143_);
v___x_145_ = v___x_140_;
goto v_reusejp_144_;
}
else
{
lean_object* v_reuseFailAlloc_146_; 
v_reuseFailAlloc_146_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_146_, 0, v___x_143_);
v___x_145_ = v_reuseFailAlloc_146_;
goto v_reusejp_144_;
}
v_reusejp_144_:
{
return v___x_145_;
}
}
}
}
else
{
lean_del_object(v___x_135_);
lean_dec_ref(v_decl_132_);
return v___x_137_;
}
}
}
case 1:
{
lean_object* v_decl_150_; lean_object* v_k_151_; lean_object* v___x_153_; uint8_t v_isShared_154_; uint8_t v_isSharedCheck_167_; 
v_decl_150_ = lean_ctor_get(v_c_125_, 0);
v_k_151_ = lean_ctor_get(v_c_125_, 1);
v_isSharedCheck_167_ = !lean_is_exclusive(v_c_125_);
if (v_isSharedCheck_167_ == 0)
{
v___x_153_ = v_c_125_;
v_isShared_154_ = v_isSharedCheck_167_;
goto v_resetjp_152_;
}
else
{
lean_inc(v_k_151_);
lean_inc(v_decl_150_);
lean_dec(v_c_125_);
v___x_153_ = lean_box(0);
v_isShared_154_ = v_isSharedCheck_167_;
goto v_resetjp_152_;
}
v_resetjp_152_:
{
lean_object* v___x_155_; 
v___x_155_ = l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(v_pu_123_, v_f_124_, v_k_151_, v_a_126_, v_a_127_, v_a_128_, v_a_129_, v_a_130_);
if (lean_ptr_tag(v___x_155_) == 0)
{
lean_object* v_a_156_; lean_object* v___x_158_; uint8_t v_isShared_159_; uint8_t v_isSharedCheck_166_; 
v_a_156_ = lean_ctor_get(v___x_155_, 0);
v_isSharedCheck_166_ = !lean_is_exclusive(v___x_155_);
if (v_isSharedCheck_166_ == 0)
{
v___x_158_ = v___x_155_;
v_isShared_159_ = v_isSharedCheck_166_;
goto v_resetjp_157_;
}
else
{
lean_inc(v_a_156_);
lean_dec(v___x_155_);
v___x_158_ = lean_box(0);
v_isShared_159_ = v_isSharedCheck_166_;
goto v_resetjp_157_;
}
v_resetjp_157_:
{
lean_object* v___x_161_; 
if (v_isShared_154_ == 0)
{
lean_ctor_set(v___x_153_, 1, v_a_156_);
v___x_161_ = v___x_153_;
goto v_reusejp_160_;
}
else
{
lean_object* v_reuseFailAlloc_165_; 
v_reuseFailAlloc_165_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_165_, 0, v_decl_150_);
lean_ctor_set(v_reuseFailAlloc_165_, 1, v_a_156_);
v___x_161_ = v_reuseFailAlloc_165_;
goto v_reusejp_160_;
}
v_reusejp_160_:
{
lean_object* v___x_163_; 
if (v_isShared_159_ == 0)
{
lean_ctor_set(v___x_158_, 0, v___x_161_);
v___x_163_ = v___x_158_;
goto v_reusejp_162_;
}
else
{
lean_object* v_reuseFailAlloc_164_; 
v_reuseFailAlloc_164_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_164_, 0, v___x_161_);
v___x_163_ = v_reuseFailAlloc_164_;
goto v_reusejp_162_;
}
v_reusejp_162_:
{
return v___x_163_;
}
}
}
}
else
{
lean_del_object(v___x_153_);
lean_dec_ref(v_decl_150_);
return v___x_155_;
}
}
}
case 2:
{
lean_object* v_decl_168_; lean_object* v_k_169_; lean_object* v___x_171_; uint8_t v_isShared_172_; uint8_t v_isSharedCheck_211_; 
v_decl_168_ = lean_ctor_get(v_c_125_, 0);
v_k_169_ = lean_ctor_get(v_c_125_, 1);
v_isSharedCheck_211_ = !lean_is_exclusive(v_c_125_);
if (v_isSharedCheck_211_ == 0)
{
v___x_171_ = v_c_125_;
v_isShared_172_ = v_isSharedCheck_211_;
goto v_resetjp_170_;
}
else
{
lean_inc(v_k_169_);
lean_inc(v_decl_168_);
lean_dec(v_c_125_);
v___x_171_ = lean_box(0);
v_isShared_172_ = v_isSharedCheck_211_;
goto v_resetjp_170_;
}
v_resetjp_170_:
{
lean_object* v_params_173_; lean_object* v_value_174_; lean_object* v___x_175_; 
v_params_173_ = lean_ctor_get(v_decl_168_, 2);
lean_inc_ref(v_params_173_);
v_value_174_ = lean_ctor_get(v_decl_168_, 4);
lean_inc_ref(v_value_174_);
lean_inc_ref(v_f_124_);
v___x_175_ = l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(v_pu_123_, v_f_124_, v_value_174_, v_a_126_, v_a_127_, v_a_128_, v_a_129_, v_a_130_);
if (lean_ptr_tag(v___x_175_) == 0)
{
lean_object* v_a_176_; lean_object* v___x_177_; 
v_a_176_ = lean_ctor_get(v___x_175_, 0);
lean_inc_n(v_a_176_, 2);
lean_dec_ref_known(v___x_175_, 1);
lean_inc_ref(v_params_173_);
v___x_177_ = l_Lean_Compiler_LCNF_Code_inferParamType(v_pu_123_, v_params_173_, v_a_176_, v_a_127_, v_a_128_, v_a_129_, v_a_130_);
if (lean_ptr_tag(v___x_177_) == 0)
{
lean_object* v_a_178_; lean_object* v___x_179_; 
v_a_178_ = lean_ctor_get(v___x_177_, 0);
lean_inc(v_a_178_);
lean_dec_ref_known(v___x_177_, 1);
v___x_179_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v_pu_123_, v_decl_168_, v_a_178_, v_params_173_, v_a_176_, v_a_128_);
if (lean_ptr_tag(v___x_179_) == 0)
{
lean_object* v_a_180_; lean_object* v_fvarId_181_; lean_object* v___x_182_; lean_object* v___x_183_; 
v_a_180_ = lean_ctor_get(v___x_179_, 0);
lean_inc(v_a_180_);
lean_dec_ref_known(v___x_179_, 1);
v_fvarId_181_ = lean_ctor_get(v_a_180_, 0);
lean_inc(v_fvarId_181_);
lean_inc(v_a_126_);
v___x_182_ = l_Lean_FVarIdSet_insert(v_a_126_, v_fvarId_181_);
v___x_183_ = l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(v_pu_123_, v_f_124_, v_k_169_, v___x_182_, v_a_127_, v_a_128_, v_a_129_, v_a_130_);
lean_dec(v___x_182_);
if (lean_ptr_tag(v___x_183_) == 0)
{
lean_object* v_a_184_; lean_object* v___x_186_; uint8_t v_isShared_187_; uint8_t v_isSharedCheck_194_; 
v_a_184_ = lean_ctor_get(v___x_183_, 0);
v_isSharedCheck_194_ = !lean_is_exclusive(v___x_183_);
if (v_isSharedCheck_194_ == 0)
{
v___x_186_ = v___x_183_;
v_isShared_187_ = v_isSharedCheck_194_;
goto v_resetjp_185_;
}
else
{
lean_inc(v_a_184_);
lean_dec(v___x_183_);
v___x_186_ = lean_box(0);
v_isShared_187_ = v_isSharedCheck_194_;
goto v_resetjp_185_;
}
v_resetjp_185_:
{
lean_object* v___x_189_; 
if (v_isShared_172_ == 0)
{
lean_ctor_set(v___x_171_, 1, v_a_184_);
lean_ctor_set(v___x_171_, 0, v_a_180_);
v___x_189_ = v___x_171_;
goto v_reusejp_188_;
}
else
{
lean_object* v_reuseFailAlloc_193_; 
v_reuseFailAlloc_193_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_193_, 0, v_a_180_);
lean_ctor_set(v_reuseFailAlloc_193_, 1, v_a_184_);
v___x_189_ = v_reuseFailAlloc_193_;
goto v_reusejp_188_;
}
v_reusejp_188_:
{
lean_object* v___x_191_; 
if (v_isShared_187_ == 0)
{
lean_ctor_set(v___x_186_, 0, v___x_189_);
v___x_191_ = v___x_186_;
goto v_reusejp_190_;
}
else
{
lean_object* v_reuseFailAlloc_192_; 
v_reuseFailAlloc_192_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_192_, 0, v___x_189_);
v___x_191_ = v_reuseFailAlloc_192_;
goto v_reusejp_190_;
}
v_reusejp_190_:
{
return v___x_191_;
}
}
}
}
else
{
lean_dec(v_a_180_);
lean_del_object(v___x_171_);
return v___x_183_;
}
}
else
{
lean_object* v_a_195_; lean_object* v___x_197_; uint8_t v_isShared_198_; uint8_t v_isSharedCheck_202_; 
lean_del_object(v___x_171_);
lean_dec_ref(v_k_169_);
lean_dec_ref(v_f_124_);
v_a_195_ = lean_ctor_get(v___x_179_, 0);
v_isSharedCheck_202_ = !lean_is_exclusive(v___x_179_);
if (v_isSharedCheck_202_ == 0)
{
v___x_197_ = v___x_179_;
v_isShared_198_ = v_isSharedCheck_202_;
goto v_resetjp_196_;
}
else
{
lean_inc(v_a_195_);
lean_dec(v___x_179_);
v___x_197_ = lean_box(0);
v_isShared_198_ = v_isSharedCheck_202_;
goto v_resetjp_196_;
}
v_resetjp_196_:
{
lean_object* v___x_200_; 
if (v_isShared_198_ == 0)
{
v___x_200_ = v___x_197_;
goto v_reusejp_199_;
}
else
{
lean_object* v_reuseFailAlloc_201_; 
v_reuseFailAlloc_201_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_201_, 0, v_a_195_);
v___x_200_ = v_reuseFailAlloc_201_;
goto v_reusejp_199_;
}
v_reusejp_199_:
{
return v___x_200_;
}
}
}
}
else
{
lean_object* v_a_203_; lean_object* v___x_205_; uint8_t v_isShared_206_; uint8_t v_isSharedCheck_210_; 
lean_dec(v_a_176_);
lean_dec_ref(v_params_173_);
lean_del_object(v___x_171_);
lean_dec_ref(v_k_169_);
lean_dec_ref(v_decl_168_);
lean_dec_ref(v_f_124_);
v_a_203_ = lean_ctor_get(v___x_177_, 0);
v_isSharedCheck_210_ = !lean_is_exclusive(v___x_177_);
if (v_isSharedCheck_210_ == 0)
{
v___x_205_ = v___x_177_;
v_isShared_206_ = v_isSharedCheck_210_;
goto v_resetjp_204_;
}
else
{
lean_inc(v_a_203_);
lean_dec(v___x_177_);
v___x_205_ = lean_box(0);
v_isShared_206_ = v_isSharedCheck_210_;
goto v_resetjp_204_;
}
v_resetjp_204_:
{
lean_object* v___x_208_; 
if (v_isShared_206_ == 0)
{
v___x_208_ = v___x_205_;
goto v_reusejp_207_;
}
else
{
lean_object* v_reuseFailAlloc_209_; 
v_reuseFailAlloc_209_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_209_, 0, v_a_203_);
v___x_208_ = v_reuseFailAlloc_209_;
goto v_reusejp_207_;
}
v_reusejp_207_:
{
return v___x_208_;
}
}
}
}
else
{
lean_dec_ref(v_params_173_);
lean_del_object(v___x_171_);
lean_dec_ref(v_k_169_);
lean_dec_ref(v_decl_168_);
lean_dec_ref(v_f_124_);
return v___x_175_;
}
}
}
case 3:
{
lean_object* v_fvarId_212_; uint8_t v___x_213_; 
lean_dec_ref(v_f_124_);
v_fvarId_212_ = lean_ctor_get(v_c_125_, 0);
v___x_213_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__0___redArg(v_fvarId_212_, v_a_126_);
if (v___x_213_ == 0)
{
lean_object* v___x_214_; lean_object* v___x_215_; 
v___x_214_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__1, &l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__1_once, _init_l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__1);
v___x_215_ = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg(v___x_214_, v_a_127_, v_a_128_, v_a_129_, v_a_130_);
if (lean_ptr_tag(v___x_215_) == 0)
{
lean_object* v___x_217_; uint8_t v_isShared_218_; uint8_t v_isSharedCheck_222_; 
v_isSharedCheck_222_ = !lean_is_exclusive(v___x_215_);
if (v_isSharedCheck_222_ == 0)
{
lean_object* v_unused_223_; 
v_unused_223_ = lean_ctor_get(v___x_215_, 0);
lean_dec(v_unused_223_);
v___x_217_ = v___x_215_;
v_isShared_218_ = v_isSharedCheck_222_;
goto v_resetjp_216_;
}
else
{
lean_dec(v___x_215_);
v___x_217_ = lean_box(0);
v_isShared_218_ = v_isSharedCheck_222_;
goto v_resetjp_216_;
}
v_resetjp_216_:
{
lean_object* v___x_220_; 
if (v_isShared_218_ == 0)
{
lean_ctor_set(v___x_217_, 0, v_c_125_);
v___x_220_ = v___x_217_;
goto v_reusejp_219_;
}
else
{
lean_object* v_reuseFailAlloc_221_; 
v_reuseFailAlloc_221_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_221_, 0, v_c_125_);
v___x_220_ = v_reuseFailAlloc_221_;
goto v_reusejp_219_;
}
v_reusejp_219_:
{
return v___x_220_;
}
}
}
else
{
lean_object* v_a_224_; lean_object* v___x_226_; uint8_t v_isShared_227_; uint8_t v_isSharedCheck_231_; 
lean_dec_ref_known(v_c_125_, 2);
v_a_224_ = lean_ctor_get(v___x_215_, 0);
v_isSharedCheck_231_ = !lean_is_exclusive(v___x_215_);
if (v_isSharedCheck_231_ == 0)
{
v___x_226_ = v___x_215_;
v_isShared_227_ = v_isSharedCheck_231_;
goto v_resetjp_225_;
}
else
{
lean_inc(v_a_224_);
lean_dec(v___x_215_);
v___x_226_ = lean_box(0);
v_isShared_227_ = v_isSharedCheck_231_;
goto v_resetjp_225_;
}
v_resetjp_225_:
{
lean_object* v___x_229_; 
if (v_isShared_227_ == 0)
{
v___x_229_ = v___x_226_;
goto v_reusejp_228_;
}
else
{
lean_object* v_reuseFailAlloc_230_; 
v_reuseFailAlloc_230_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_230_, 0, v_a_224_);
v___x_229_ = v_reuseFailAlloc_230_;
goto v_reusejp_228_;
}
v_reusejp_228_:
{
return v___x_229_;
}
}
}
}
else
{
lean_object* v___x_232_; 
v___x_232_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_232_, 0, v_c_125_);
return v___x_232_;
}
}
case 4:
{
lean_object* v_cases_233_; lean_object* v___x_235_; uint8_t v_isShared_236_; uint8_t v_isSharedCheck_298_; 
v_cases_233_ = lean_ctor_get(v_c_125_, 0);
v_isSharedCheck_298_ = !lean_is_exclusive(v_c_125_);
if (v_isSharedCheck_298_ == 0)
{
v___x_235_ = v_c_125_;
v_isShared_236_ = v_isSharedCheck_298_;
goto v_resetjp_234_;
}
else
{
lean_inc(v_cases_233_);
lean_dec(v_c_125_);
v___x_235_ = lean_box(0);
v_isShared_236_ = v_isSharedCheck_298_;
goto v_resetjp_234_;
}
v_resetjp_234_:
{
lean_object* v_typeName_237_; lean_object* v_discr_238_; lean_object* v_alts_239_; lean_object* v___x_241_; uint8_t v_isShared_242_; uint8_t v_isSharedCheck_296_; 
v_typeName_237_ = lean_ctor_get(v_cases_233_, 0);
v_discr_238_ = lean_ctor_get(v_cases_233_, 2);
v_alts_239_ = lean_ctor_get(v_cases_233_, 3);
v_isSharedCheck_296_ = !lean_is_exclusive(v_cases_233_);
if (v_isSharedCheck_296_ == 0)
{
lean_object* v_unused_297_; 
v_unused_297_ = lean_ctor_get(v_cases_233_, 1);
lean_dec(v_unused_297_);
v___x_241_ = v_cases_233_;
v_isShared_242_ = v_isSharedCheck_296_;
goto v_resetjp_240_;
}
else
{
lean_inc(v_alts_239_);
lean_inc(v_discr_238_);
lean_inc(v_typeName_237_);
lean_dec(v_cases_233_);
v___x_241_ = lean_box(0);
v_isShared_242_ = v_isSharedCheck_296_;
goto v_resetjp_240_;
}
v_resetjp_240_:
{
size_t v_sz_243_; size_t v___x_244_; lean_object* v___x_245_; 
v_sz_243_ = lean_array_size(v_alts_239_);
v___x_244_ = ((size_t)0ULL);
v___x_245_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__2(v_pu_123_, v_f_124_, v_sz_243_, v___x_244_, v_alts_239_, v_a_126_, v_a_127_, v_a_128_, v_a_129_, v_a_130_);
if (lean_ptr_tag(v___x_245_) == 0)
{
lean_object* v_a_246_; lean_object* v___y_248_; lean_object* v___y_249_; lean_object* v___y_250_; lean_object* v___y_251_; lean_object* v___x_275_; lean_object* v___x_276_; uint8_t v___x_277_; 
v_a_246_ = lean_ctor_get(v___x_245_, 0);
lean_inc(v_a_246_);
lean_dec_ref_known(v___x_245_, 1);
v___x_275_ = lean_array_get_size(v_a_246_);
v___x_276_ = lean_unsigned_to_nat(0u);
v___x_277_ = lean_nat_dec_eq(v___x_275_, v___x_276_);
if (v___x_277_ == 0)
{
v___y_248_ = v_a_127_;
v___y_249_ = v_a_128_;
v___y_250_ = v_a_129_;
v___y_251_ = v_a_130_;
goto v___jp_247_;
}
else
{
lean_object* v___x_278_; lean_object* v___x_279_; 
v___x_278_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__3, &l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__3_once, _init_l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__3);
v___x_279_ = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg(v___x_278_, v_a_127_, v_a_128_, v_a_129_, v_a_130_);
if (lean_ptr_tag(v___x_279_) == 0)
{
lean_dec_ref_known(v___x_279_, 1);
v___y_248_ = v_a_127_;
v___y_249_ = v_a_128_;
v___y_250_ = v_a_129_;
v___y_251_ = v_a_130_;
goto v___jp_247_;
}
else
{
lean_object* v_a_280_; lean_object* v___x_282_; uint8_t v_isShared_283_; uint8_t v_isSharedCheck_287_; 
lean_dec(v_a_246_);
lean_del_object(v___x_241_);
lean_dec(v_discr_238_);
lean_dec(v_typeName_237_);
lean_del_object(v___x_235_);
v_a_280_ = lean_ctor_get(v___x_279_, 0);
v_isSharedCheck_287_ = !lean_is_exclusive(v___x_279_);
if (v_isSharedCheck_287_ == 0)
{
v___x_282_ = v___x_279_;
v_isShared_283_ = v_isSharedCheck_287_;
goto v_resetjp_281_;
}
else
{
lean_inc(v_a_280_);
lean_dec(v___x_279_);
v___x_282_ = lean_box(0);
v_isShared_283_ = v_isSharedCheck_287_;
goto v_resetjp_281_;
}
v_resetjp_281_:
{
lean_object* v___x_285_; 
if (v_isShared_283_ == 0)
{
v___x_285_ = v___x_282_;
goto v_reusejp_284_;
}
else
{
lean_object* v_reuseFailAlloc_286_; 
v_reuseFailAlloc_286_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_286_, 0, v_a_280_);
v___x_285_ = v_reuseFailAlloc_286_;
goto v_reusejp_284_;
}
v_reusejp_284_:
{
return v___x_285_;
}
}
}
}
v___jp_247_:
{
lean_object* v___x_252_; 
lean_inc(v_a_246_);
v___x_252_ = l_Lean_Compiler_LCNF_mkCasesResultType(v_pu_123_, v_a_246_, v___y_248_, v___y_249_, v___y_250_, v___y_251_);
if (lean_ptr_tag(v___x_252_) == 0)
{
lean_object* v_a_253_; lean_object* v___x_255_; uint8_t v_isShared_256_; uint8_t v_isSharedCheck_266_; 
v_a_253_ = lean_ctor_get(v___x_252_, 0);
v_isSharedCheck_266_ = !lean_is_exclusive(v___x_252_);
if (v_isSharedCheck_266_ == 0)
{
v___x_255_ = v___x_252_;
v_isShared_256_ = v_isSharedCheck_266_;
goto v_resetjp_254_;
}
else
{
lean_inc(v_a_253_);
lean_dec(v___x_252_);
v___x_255_ = lean_box(0);
v_isShared_256_ = v_isSharedCheck_266_;
goto v_resetjp_254_;
}
v_resetjp_254_:
{
lean_object* v___x_258_; 
if (v_isShared_242_ == 0)
{
lean_ctor_set(v___x_241_, 3, v_a_246_);
lean_ctor_set(v___x_241_, 1, v_a_253_);
v___x_258_ = v___x_241_;
goto v_reusejp_257_;
}
else
{
lean_object* v_reuseFailAlloc_265_; 
v_reuseFailAlloc_265_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_265_, 0, v_typeName_237_);
lean_ctor_set(v_reuseFailAlloc_265_, 1, v_a_253_);
lean_ctor_set(v_reuseFailAlloc_265_, 2, v_discr_238_);
lean_ctor_set(v_reuseFailAlloc_265_, 3, v_a_246_);
v___x_258_ = v_reuseFailAlloc_265_;
goto v_reusejp_257_;
}
v_reusejp_257_:
{
lean_object* v___x_260_; 
if (v_isShared_236_ == 0)
{
lean_ctor_set(v___x_235_, 0, v___x_258_);
v___x_260_ = v___x_235_;
goto v_reusejp_259_;
}
else
{
lean_object* v_reuseFailAlloc_264_; 
v_reuseFailAlloc_264_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_264_, 0, v___x_258_);
v___x_260_ = v_reuseFailAlloc_264_;
goto v_reusejp_259_;
}
v_reusejp_259_:
{
lean_object* v___x_262_; 
if (v_isShared_256_ == 0)
{
lean_ctor_set(v___x_255_, 0, v___x_260_);
v___x_262_ = v___x_255_;
goto v_reusejp_261_;
}
else
{
lean_object* v_reuseFailAlloc_263_; 
v_reuseFailAlloc_263_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_263_, 0, v___x_260_);
v___x_262_ = v_reuseFailAlloc_263_;
goto v_reusejp_261_;
}
v_reusejp_261_:
{
return v___x_262_;
}
}
}
}
}
else
{
lean_object* v_a_267_; lean_object* v___x_269_; uint8_t v_isShared_270_; uint8_t v_isSharedCheck_274_; 
lean_dec(v_a_246_);
lean_del_object(v___x_241_);
lean_dec(v_discr_238_);
lean_dec(v_typeName_237_);
lean_del_object(v___x_235_);
v_a_267_ = lean_ctor_get(v___x_252_, 0);
v_isSharedCheck_274_ = !lean_is_exclusive(v___x_252_);
if (v_isSharedCheck_274_ == 0)
{
v___x_269_ = v___x_252_;
v_isShared_270_ = v_isSharedCheck_274_;
goto v_resetjp_268_;
}
else
{
lean_inc(v_a_267_);
lean_dec(v___x_252_);
v___x_269_ = lean_box(0);
v_isShared_270_ = v_isSharedCheck_274_;
goto v_resetjp_268_;
}
v_resetjp_268_:
{
lean_object* v___x_272_; 
if (v_isShared_270_ == 0)
{
v___x_272_ = v___x_269_;
goto v_reusejp_271_;
}
else
{
lean_object* v_reuseFailAlloc_273_; 
v_reuseFailAlloc_273_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_273_, 0, v_a_267_);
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
lean_object* v_a_288_; lean_object* v___x_290_; uint8_t v_isShared_291_; uint8_t v_isSharedCheck_295_; 
lean_del_object(v___x_241_);
lean_dec(v_discr_238_);
lean_dec(v_typeName_237_);
lean_del_object(v___x_235_);
v_a_288_ = lean_ctor_get(v___x_245_, 0);
v_isSharedCheck_295_ = !lean_is_exclusive(v___x_245_);
if (v_isSharedCheck_295_ == 0)
{
v___x_290_ = v___x_245_;
v_isShared_291_ = v_isSharedCheck_295_;
goto v_resetjp_289_;
}
else
{
lean_inc(v_a_288_);
lean_dec(v___x_245_);
v___x_290_ = lean_box(0);
v_isShared_291_ = v_isSharedCheck_295_;
goto v_resetjp_289_;
}
v_resetjp_289_:
{
lean_object* v___x_293_; 
if (v_isShared_291_ == 0)
{
v___x_293_ = v___x_290_;
goto v_reusejp_292_;
}
else
{
lean_object* v_reuseFailAlloc_294_; 
v_reuseFailAlloc_294_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_294_, 0, v_a_288_);
v___x_293_ = v_reuseFailAlloc_294_;
goto v_reusejp_292_;
}
v_reusejp_292_:
{
return v___x_293_;
}
}
}
}
}
}
case 5:
{
lean_object* v_fvarId_299_; lean_object* v___x_300_; 
v_fvarId_299_ = lean_ctor_get(v_c_125_, 0);
lean_inc(v_fvarId_299_);
lean_dec_ref_known(v_c_125_, 1);
lean_inc(v_a_130_);
lean_inc_ref(v_a_129_);
lean_inc(v_a_128_);
lean_inc_ref(v_a_127_);
v___x_300_ = lean_apply_6(v_f_124_, v_fvarId_299_, v_a_127_, v_a_128_, v_a_129_, v_a_130_, lean_box(0));
return v___x_300_;
}
case 6:
{
lean_object* v_type_301_; lean_object* v___x_303_; uint8_t v_isShared_304_; uint8_t v_isSharedCheck_358_; 
v_type_301_ = lean_ctor_get(v_c_125_, 0);
v_isSharedCheck_358_ = !lean_is_exclusive(v_c_125_);
if (v_isSharedCheck_358_ == 0)
{
v___x_303_ = v_c_125_;
v_isShared_304_ = v_isSharedCheck_358_;
goto v_resetjp_302_;
}
else
{
lean_inc(v_type_301_);
lean_dec(v_c_125_);
v___x_303_ = lean_box(0);
v_isShared_304_ = v_isSharedCheck_358_;
goto v_resetjp_302_;
}
v_resetjp_302_:
{
uint8_t v___x_305_; lean_object* v___x_306_; 
v___x_305_ = 0;
v___x_306_ = l_Lean_Compiler_LCNF_mkAuxParam(v_pu_123_, v_type_301_, v___x_305_, v_a_127_, v_a_128_, v_a_129_, v_a_130_);
if (lean_ptr_tag(v___x_306_) == 0)
{
lean_object* v_a_307_; lean_object* v_fvarId_308_; lean_object* v___x_309_; 
v_a_307_ = lean_ctor_get(v___x_306_, 0);
lean_inc(v_a_307_);
lean_dec_ref_known(v___x_306_, 1);
v_fvarId_308_ = lean_ctor_get(v_a_307_, 0);
lean_inc(v_a_130_);
lean_inc_ref(v_a_129_);
lean_inc(v_a_128_);
lean_inc_ref(v_a_127_);
lean_inc(v_fvarId_308_);
v___x_309_ = lean_apply_6(v_f_124_, v_fvarId_308_, v_a_127_, v_a_128_, v_a_129_, v_a_130_, lean_box(0));
if (lean_ptr_tag(v___x_309_) == 0)
{
lean_object* v_a_310_; lean_object* v___x_311_; 
v_a_310_ = lean_ctor_get(v___x_309_, 0);
lean_inc_n(v_a_310_, 2);
lean_dec_ref_known(v___x_309_, 1);
v___x_311_ = l_Lean_Compiler_LCNF_Code_inferType(v_pu_123_, v_a_310_, v_a_127_, v_a_128_, v_a_129_, v_a_130_);
if (lean_ptr_tag(v___x_311_) == 0)
{
lean_object* v_a_312_; lean_object* v___x_313_; 
v_a_312_ = lean_ctor_get(v___x_311_, 0);
lean_inc(v_a_312_);
lean_dec_ref_known(v___x_311_, 1);
v___x_313_ = l_Lean_Compiler_LCNF_eraseCode___redArg(v_pu_123_, v_a_310_, v_a_128_);
lean_dec(v_a_310_);
if (lean_ptr_tag(v___x_313_) == 0)
{
lean_object* v___x_314_; 
lean_dec_ref_known(v___x_313_, 1);
v___x_314_ = l_Lean_Compiler_LCNF_eraseParam___redArg(v_pu_123_, v_a_307_, v_a_128_);
lean_dec(v_a_307_);
if (lean_ptr_tag(v___x_314_) == 0)
{
lean_object* v___x_316_; uint8_t v_isShared_317_; uint8_t v_isSharedCheck_324_; 
v_isSharedCheck_324_ = !lean_is_exclusive(v___x_314_);
if (v_isSharedCheck_324_ == 0)
{
lean_object* v_unused_325_; 
v_unused_325_ = lean_ctor_get(v___x_314_, 0);
lean_dec(v_unused_325_);
v___x_316_ = v___x_314_;
v_isShared_317_ = v_isSharedCheck_324_;
goto v_resetjp_315_;
}
else
{
lean_dec(v___x_314_);
v___x_316_ = lean_box(0);
v_isShared_317_ = v_isSharedCheck_324_;
goto v_resetjp_315_;
}
v_resetjp_315_:
{
lean_object* v___x_319_; 
if (v_isShared_304_ == 0)
{
lean_ctor_set(v___x_303_, 0, v_a_312_);
v___x_319_ = v___x_303_;
goto v_reusejp_318_;
}
else
{
lean_object* v_reuseFailAlloc_323_; 
v_reuseFailAlloc_323_ = lean_alloc_ctor(6, 1, 0);
lean_ctor_set(v_reuseFailAlloc_323_, 0, v_a_312_);
v___x_319_ = v_reuseFailAlloc_323_;
goto v_reusejp_318_;
}
v_reusejp_318_:
{
lean_object* v___x_321_; 
if (v_isShared_317_ == 0)
{
lean_ctor_set(v___x_316_, 0, v___x_319_);
v___x_321_ = v___x_316_;
goto v_reusejp_320_;
}
else
{
lean_object* v_reuseFailAlloc_322_; 
v_reuseFailAlloc_322_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_322_, 0, v___x_319_);
v___x_321_ = v_reuseFailAlloc_322_;
goto v_reusejp_320_;
}
v_reusejp_320_:
{
return v___x_321_;
}
}
}
}
else
{
lean_object* v_a_326_; lean_object* v___x_328_; uint8_t v_isShared_329_; uint8_t v_isSharedCheck_333_; 
lean_dec(v_a_312_);
lean_del_object(v___x_303_);
v_a_326_ = lean_ctor_get(v___x_314_, 0);
v_isSharedCheck_333_ = !lean_is_exclusive(v___x_314_);
if (v_isSharedCheck_333_ == 0)
{
v___x_328_ = v___x_314_;
v_isShared_329_ = v_isSharedCheck_333_;
goto v_resetjp_327_;
}
else
{
lean_inc(v_a_326_);
lean_dec(v___x_314_);
v___x_328_ = lean_box(0);
v_isShared_329_ = v_isSharedCheck_333_;
goto v_resetjp_327_;
}
v_resetjp_327_:
{
lean_object* v___x_331_; 
if (v_isShared_329_ == 0)
{
v___x_331_ = v___x_328_;
goto v_reusejp_330_;
}
else
{
lean_object* v_reuseFailAlloc_332_; 
v_reuseFailAlloc_332_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_332_, 0, v_a_326_);
v___x_331_ = v_reuseFailAlloc_332_;
goto v_reusejp_330_;
}
v_reusejp_330_:
{
return v___x_331_;
}
}
}
}
else
{
lean_object* v_a_334_; lean_object* v___x_336_; uint8_t v_isShared_337_; uint8_t v_isSharedCheck_341_; 
lean_dec(v_a_312_);
lean_dec(v_a_307_);
lean_del_object(v___x_303_);
v_a_334_ = lean_ctor_get(v___x_313_, 0);
v_isSharedCheck_341_ = !lean_is_exclusive(v___x_313_);
if (v_isSharedCheck_341_ == 0)
{
v___x_336_ = v___x_313_;
v_isShared_337_ = v_isSharedCheck_341_;
goto v_resetjp_335_;
}
else
{
lean_inc(v_a_334_);
lean_dec(v___x_313_);
v___x_336_ = lean_box(0);
v_isShared_337_ = v_isSharedCheck_341_;
goto v_resetjp_335_;
}
v_resetjp_335_:
{
lean_object* v___x_339_; 
if (v_isShared_337_ == 0)
{
v___x_339_ = v___x_336_;
goto v_reusejp_338_;
}
else
{
lean_object* v_reuseFailAlloc_340_; 
v_reuseFailAlloc_340_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_340_, 0, v_a_334_);
v___x_339_ = v_reuseFailAlloc_340_;
goto v_reusejp_338_;
}
v_reusejp_338_:
{
return v___x_339_;
}
}
}
}
else
{
lean_object* v_a_342_; lean_object* v___x_344_; uint8_t v_isShared_345_; uint8_t v_isSharedCheck_349_; 
lean_dec(v_a_310_);
lean_dec(v_a_307_);
lean_del_object(v___x_303_);
v_a_342_ = lean_ctor_get(v___x_311_, 0);
v_isSharedCheck_349_ = !lean_is_exclusive(v___x_311_);
if (v_isSharedCheck_349_ == 0)
{
v___x_344_ = v___x_311_;
v_isShared_345_ = v_isSharedCheck_349_;
goto v_resetjp_343_;
}
else
{
lean_inc(v_a_342_);
lean_dec(v___x_311_);
v___x_344_ = lean_box(0);
v_isShared_345_ = v_isSharedCheck_349_;
goto v_resetjp_343_;
}
v_resetjp_343_:
{
lean_object* v___x_347_; 
if (v_isShared_345_ == 0)
{
v___x_347_ = v___x_344_;
goto v_reusejp_346_;
}
else
{
lean_object* v_reuseFailAlloc_348_; 
v_reuseFailAlloc_348_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_348_, 0, v_a_342_);
v___x_347_ = v_reuseFailAlloc_348_;
goto v_reusejp_346_;
}
v_reusejp_346_:
{
return v___x_347_;
}
}
}
}
else
{
lean_dec(v_a_307_);
lean_del_object(v___x_303_);
return v___x_309_;
}
}
else
{
lean_object* v_a_350_; lean_object* v___x_352_; uint8_t v_isShared_353_; uint8_t v_isSharedCheck_357_; 
lean_del_object(v___x_303_);
lean_dec_ref(v_f_124_);
v_a_350_ = lean_ctor_get(v___x_306_, 0);
v_isSharedCheck_357_ = !lean_is_exclusive(v___x_306_);
if (v_isSharedCheck_357_ == 0)
{
v___x_352_ = v___x_306_;
v_isShared_353_ = v_isSharedCheck_357_;
goto v_resetjp_351_;
}
else
{
lean_inc(v_a_350_);
lean_dec(v___x_306_);
v___x_352_ = lean_box(0);
v_isShared_353_ = v_isSharedCheck_357_;
goto v_resetjp_351_;
}
v_resetjp_351_:
{
lean_object* v___x_355_; 
if (v_isShared_353_ == 0)
{
v___x_355_ = v___x_352_;
goto v_reusejp_354_;
}
else
{
lean_object* v_reuseFailAlloc_356_; 
v_reuseFailAlloc_356_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_356_, 0, v_a_350_);
v___x_355_ = v_reuseFailAlloc_356_;
goto v_reusejp_354_;
}
v_reusejp_354_:
{
return v___x_355_;
}
}
}
}
}
case 7:
{
lean_object* v_fvarId_359_; lean_object* v_i_360_; lean_object* v_y_361_; lean_object* v_k_362_; lean_object* v___x_363_; 
v_fvarId_359_ = lean_ctor_get(v_c_125_, 0);
v_i_360_ = lean_ctor_get(v_c_125_, 1);
v_y_361_ = lean_ctor_get(v_c_125_, 2);
v_k_362_ = lean_ctor_get(v_c_125_, 3);
lean_inc_ref(v_k_362_);
v___x_363_ = l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(v_pu_123_, v_f_124_, v_k_362_, v_a_126_, v_a_127_, v_a_128_, v_a_129_, v_a_130_);
if (lean_ptr_tag(v___x_363_) == 0)
{
lean_object* v_a_364_; lean_object* v___x_366_; uint8_t v_isShared_367_; uint8_t v_isSharedCheck_388_; 
v_a_364_ = lean_ctor_get(v___x_363_, 0);
v_isSharedCheck_388_ = !lean_is_exclusive(v___x_363_);
if (v_isSharedCheck_388_ == 0)
{
v___x_366_ = v___x_363_;
v_isShared_367_ = v_isSharedCheck_388_;
goto v_resetjp_365_;
}
else
{
lean_inc(v_a_364_);
lean_dec(v___x_363_);
v___x_366_ = lean_box(0);
v_isShared_367_ = v_isSharedCheck_388_;
goto v_resetjp_365_;
}
v_resetjp_365_:
{
size_t v___x_368_; size_t v___x_369_; uint8_t v___x_370_; 
v___x_368_ = lean_ptr_addr(v_k_362_);
v___x_369_ = lean_ptr_addr(v_a_364_);
v___x_370_ = lean_usize_dec_eq(v___x_368_, v___x_369_);
if (v___x_370_ == 0)
{
lean_object* v___x_372_; uint8_t v_isShared_373_; uint8_t v_isSharedCheck_380_; 
lean_inc(v_y_361_);
lean_inc(v_i_360_);
lean_inc(v_fvarId_359_);
v_isSharedCheck_380_ = !lean_is_exclusive(v_c_125_);
if (v_isSharedCheck_380_ == 0)
{
lean_object* v_unused_381_; lean_object* v_unused_382_; lean_object* v_unused_383_; lean_object* v_unused_384_; 
v_unused_381_ = lean_ctor_get(v_c_125_, 3);
lean_dec(v_unused_381_);
v_unused_382_ = lean_ctor_get(v_c_125_, 2);
lean_dec(v_unused_382_);
v_unused_383_ = lean_ctor_get(v_c_125_, 1);
lean_dec(v_unused_383_);
v_unused_384_ = lean_ctor_get(v_c_125_, 0);
lean_dec(v_unused_384_);
v___x_372_ = v_c_125_;
v_isShared_373_ = v_isSharedCheck_380_;
goto v_resetjp_371_;
}
else
{
lean_dec(v_c_125_);
v___x_372_ = lean_box(0);
v_isShared_373_ = v_isSharedCheck_380_;
goto v_resetjp_371_;
}
v_resetjp_371_:
{
lean_object* v___x_375_; 
if (v_isShared_373_ == 0)
{
lean_ctor_set(v___x_372_, 3, v_a_364_);
v___x_375_ = v___x_372_;
goto v_reusejp_374_;
}
else
{
lean_object* v_reuseFailAlloc_379_; 
v_reuseFailAlloc_379_ = lean_alloc_ctor(7, 4, 0);
lean_ctor_set(v_reuseFailAlloc_379_, 0, v_fvarId_359_);
lean_ctor_set(v_reuseFailAlloc_379_, 1, v_i_360_);
lean_ctor_set(v_reuseFailAlloc_379_, 2, v_y_361_);
lean_ctor_set(v_reuseFailAlloc_379_, 3, v_a_364_);
v___x_375_ = v_reuseFailAlloc_379_;
goto v_reusejp_374_;
}
v_reusejp_374_:
{
lean_object* v___x_377_; 
if (v_isShared_367_ == 0)
{
lean_ctor_set(v___x_366_, 0, v___x_375_);
v___x_377_ = v___x_366_;
goto v_reusejp_376_;
}
else
{
lean_object* v_reuseFailAlloc_378_; 
v_reuseFailAlloc_378_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_378_, 0, v___x_375_);
v___x_377_ = v_reuseFailAlloc_378_;
goto v_reusejp_376_;
}
v_reusejp_376_:
{
return v___x_377_;
}
}
}
}
else
{
lean_object* v___x_386_; 
lean_dec(v_a_364_);
if (v_isShared_367_ == 0)
{
lean_ctor_set(v___x_366_, 0, v_c_125_);
v___x_386_ = v___x_366_;
goto v_reusejp_385_;
}
else
{
lean_object* v_reuseFailAlloc_387_; 
v_reuseFailAlloc_387_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_387_, 0, v_c_125_);
v___x_386_ = v_reuseFailAlloc_387_;
goto v_reusejp_385_;
}
v_reusejp_385_:
{
return v___x_386_;
}
}
}
}
else
{
lean_dec_ref_known(v_c_125_, 4);
return v___x_363_;
}
}
case 8:
{
lean_object* v_fvarId_389_; lean_object* v_i_390_; lean_object* v_y_391_; lean_object* v_k_392_; lean_object* v___x_393_; 
v_fvarId_389_ = lean_ctor_get(v_c_125_, 0);
v_i_390_ = lean_ctor_get(v_c_125_, 1);
v_y_391_ = lean_ctor_get(v_c_125_, 2);
v_k_392_ = lean_ctor_get(v_c_125_, 3);
lean_inc_ref(v_k_392_);
v___x_393_ = l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(v_pu_123_, v_f_124_, v_k_392_, v_a_126_, v_a_127_, v_a_128_, v_a_129_, v_a_130_);
if (lean_ptr_tag(v___x_393_) == 0)
{
lean_object* v_a_394_; lean_object* v___x_396_; uint8_t v_isShared_397_; uint8_t v_isSharedCheck_418_; 
v_a_394_ = lean_ctor_get(v___x_393_, 0);
v_isSharedCheck_418_ = !lean_is_exclusive(v___x_393_);
if (v_isSharedCheck_418_ == 0)
{
v___x_396_ = v___x_393_;
v_isShared_397_ = v_isSharedCheck_418_;
goto v_resetjp_395_;
}
else
{
lean_inc(v_a_394_);
lean_dec(v___x_393_);
v___x_396_ = lean_box(0);
v_isShared_397_ = v_isSharedCheck_418_;
goto v_resetjp_395_;
}
v_resetjp_395_:
{
size_t v___x_398_; size_t v___x_399_; uint8_t v___x_400_; 
v___x_398_ = lean_ptr_addr(v_k_392_);
v___x_399_ = lean_ptr_addr(v_a_394_);
v___x_400_ = lean_usize_dec_eq(v___x_398_, v___x_399_);
if (v___x_400_ == 0)
{
lean_object* v___x_402_; uint8_t v_isShared_403_; uint8_t v_isSharedCheck_410_; 
lean_inc(v_y_391_);
lean_inc(v_i_390_);
lean_inc(v_fvarId_389_);
v_isSharedCheck_410_ = !lean_is_exclusive(v_c_125_);
if (v_isSharedCheck_410_ == 0)
{
lean_object* v_unused_411_; lean_object* v_unused_412_; lean_object* v_unused_413_; lean_object* v_unused_414_; 
v_unused_411_ = lean_ctor_get(v_c_125_, 3);
lean_dec(v_unused_411_);
v_unused_412_ = lean_ctor_get(v_c_125_, 2);
lean_dec(v_unused_412_);
v_unused_413_ = lean_ctor_get(v_c_125_, 1);
lean_dec(v_unused_413_);
v_unused_414_ = lean_ctor_get(v_c_125_, 0);
lean_dec(v_unused_414_);
v___x_402_ = v_c_125_;
v_isShared_403_ = v_isSharedCheck_410_;
goto v_resetjp_401_;
}
else
{
lean_dec(v_c_125_);
v___x_402_ = lean_box(0);
v_isShared_403_ = v_isSharedCheck_410_;
goto v_resetjp_401_;
}
v_resetjp_401_:
{
lean_object* v___x_405_; 
if (v_isShared_403_ == 0)
{
lean_ctor_set(v___x_402_, 3, v_a_394_);
v___x_405_ = v___x_402_;
goto v_reusejp_404_;
}
else
{
lean_object* v_reuseFailAlloc_409_; 
v_reuseFailAlloc_409_ = lean_alloc_ctor(8, 4, 0);
lean_ctor_set(v_reuseFailAlloc_409_, 0, v_fvarId_389_);
lean_ctor_set(v_reuseFailAlloc_409_, 1, v_i_390_);
lean_ctor_set(v_reuseFailAlloc_409_, 2, v_y_391_);
lean_ctor_set(v_reuseFailAlloc_409_, 3, v_a_394_);
v___x_405_ = v_reuseFailAlloc_409_;
goto v_reusejp_404_;
}
v_reusejp_404_:
{
lean_object* v___x_407_; 
if (v_isShared_397_ == 0)
{
lean_ctor_set(v___x_396_, 0, v___x_405_);
v___x_407_ = v___x_396_;
goto v_reusejp_406_;
}
else
{
lean_object* v_reuseFailAlloc_408_; 
v_reuseFailAlloc_408_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_408_, 0, v___x_405_);
v___x_407_ = v_reuseFailAlloc_408_;
goto v_reusejp_406_;
}
v_reusejp_406_:
{
return v___x_407_;
}
}
}
}
else
{
lean_object* v___x_416_; 
lean_dec(v_a_394_);
if (v_isShared_397_ == 0)
{
lean_ctor_set(v___x_396_, 0, v_c_125_);
v___x_416_ = v___x_396_;
goto v_reusejp_415_;
}
else
{
lean_object* v_reuseFailAlloc_417_; 
v_reuseFailAlloc_417_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_417_, 0, v_c_125_);
v___x_416_ = v_reuseFailAlloc_417_;
goto v_reusejp_415_;
}
v_reusejp_415_:
{
return v___x_416_;
}
}
}
}
else
{
lean_dec_ref_known(v_c_125_, 4);
return v___x_393_;
}
}
case 9:
{
lean_object* v_fvarId_419_; lean_object* v_i_420_; lean_object* v_offset_421_; lean_object* v_y_422_; lean_object* v_ty_423_; lean_object* v_k_424_; lean_object* v___x_425_; 
v_fvarId_419_ = lean_ctor_get(v_c_125_, 0);
v_i_420_ = lean_ctor_get(v_c_125_, 1);
v_offset_421_ = lean_ctor_get(v_c_125_, 2);
v_y_422_ = lean_ctor_get(v_c_125_, 3);
v_ty_423_ = lean_ctor_get(v_c_125_, 4);
v_k_424_ = lean_ctor_get(v_c_125_, 5);
lean_inc_ref(v_k_424_);
v___x_425_ = l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(v_pu_123_, v_f_124_, v_k_424_, v_a_126_, v_a_127_, v_a_128_, v_a_129_, v_a_130_);
if (lean_ptr_tag(v___x_425_) == 0)
{
lean_object* v_a_426_; lean_object* v___x_428_; uint8_t v_isShared_429_; uint8_t v_isSharedCheck_452_; 
v_a_426_ = lean_ctor_get(v___x_425_, 0);
v_isSharedCheck_452_ = !lean_is_exclusive(v___x_425_);
if (v_isSharedCheck_452_ == 0)
{
v___x_428_ = v___x_425_;
v_isShared_429_ = v_isSharedCheck_452_;
goto v_resetjp_427_;
}
else
{
lean_inc(v_a_426_);
lean_dec(v___x_425_);
v___x_428_ = lean_box(0);
v_isShared_429_ = v_isSharedCheck_452_;
goto v_resetjp_427_;
}
v_resetjp_427_:
{
size_t v___x_430_; size_t v___x_431_; uint8_t v___x_432_; 
v___x_430_ = lean_ptr_addr(v_k_424_);
v___x_431_ = lean_ptr_addr(v_a_426_);
v___x_432_ = lean_usize_dec_eq(v___x_430_, v___x_431_);
if (v___x_432_ == 0)
{
lean_object* v___x_434_; uint8_t v_isShared_435_; uint8_t v_isSharedCheck_442_; 
lean_inc_ref(v_ty_423_);
lean_inc(v_y_422_);
lean_inc(v_offset_421_);
lean_inc(v_i_420_);
lean_inc(v_fvarId_419_);
v_isSharedCheck_442_ = !lean_is_exclusive(v_c_125_);
if (v_isSharedCheck_442_ == 0)
{
lean_object* v_unused_443_; lean_object* v_unused_444_; lean_object* v_unused_445_; lean_object* v_unused_446_; lean_object* v_unused_447_; lean_object* v_unused_448_; 
v_unused_443_ = lean_ctor_get(v_c_125_, 5);
lean_dec(v_unused_443_);
v_unused_444_ = lean_ctor_get(v_c_125_, 4);
lean_dec(v_unused_444_);
v_unused_445_ = lean_ctor_get(v_c_125_, 3);
lean_dec(v_unused_445_);
v_unused_446_ = lean_ctor_get(v_c_125_, 2);
lean_dec(v_unused_446_);
v_unused_447_ = lean_ctor_get(v_c_125_, 1);
lean_dec(v_unused_447_);
v_unused_448_ = lean_ctor_get(v_c_125_, 0);
lean_dec(v_unused_448_);
v___x_434_ = v_c_125_;
v_isShared_435_ = v_isSharedCheck_442_;
goto v_resetjp_433_;
}
else
{
lean_dec(v_c_125_);
v___x_434_ = lean_box(0);
v_isShared_435_ = v_isSharedCheck_442_;
goto v_resetjp_433_;
}
v_resetjp_433_:
{
lean_object* v___x_437_; 
if (v_isShared_435_ == 0)
{
lean_ctor_set(v___x_434_, 5, v_a_426_);
v___x_437_ = v___x_434_;
goto v_reusejp_436_;
}
else
{
lean_object* v_reuseFailAlloc_441_; 
v_reuseFailAlloc_441_ = lean_alloc_ctor(9, 6, 0);
lean_ctor_set(v_reuseFailAlloc_441_, 0, v_fvarId_419_);
lean_ctor_set(v_reuseFailAlloc_441_, 1, v_i_420_);
lean_ctor_set(v_reuseFailAlloc_441_, 2, v_offset_421_);
lean_ctor_set(v_reuseFailAlloc_441_, 3, v_y_422_);
lean_ctor_set(v_reuseFailAlloc_441_, 4, v_ty_423_);
lean_ctor_set(v_reuseFailAlloc_441_, 5, v_a_426_);
v___x_437_ = v_reuseFailAlloc_441_;
goto v_reusejp_436_;
}
v_reusejp_436_:
{
lean_object* v___x_439_; 
if (v_isShared_429_ == 0)
{
lean_ctor_set(v___x_428_, 0, v___x_437_);
v___x_439_ = v___x_428_;
goto v_reusejp_438_;
}
else
{
lean_object* v_reuseFailAlloc_440_; 
v_reuseFailAlloc_440_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_440_, 0, v___x_437_);
v___x_439_ = v_reuseFailAlloc_440_;
goto v_reusejp_438_;
}
v_reusejp_438_:
{
return v___x_439_;
}
}
}
}
else
{
lean_object* v___x_450_; 
lean_dec(v_a_426_);
if (v_isShared_429_ == 0)
{
lean_ctor_set(v___x_428_, 0, v_c_125_);
v___x_450_ = v___x_428_;
goto v_reusejp_449_;
}
else
{
lean_object* v_reuseFailAlloc_451_; 
v_reuseFailAlloc_451_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_451_, 0, v_c_125_);
v___x_450_ = v_reuseFailAlloc_451_;
goto v_reusejp_449_;
}
v_reusejp_449_:
{
return v___x_450_;
}
}
}
}
else
{
lean_dec_ref_known(v_c_125_, 6);
return v___x_425_;
}
}
case 10:
{
lean_object* v_fvarId_453_; lean_object* v_cidx_454_; lean_object* v_k_455_; lean_object* v___x_456_; 
v_fvarId_453_ = lean_ctor_get(v_c_125_, 0);
v_cidx_454_ = lean_ctor_get(v_c_125_, 1);
v_k_455_ = lean_ctor_get(v_c_125_, 2);
lean_inc_ref(v_k_455_);
v___x_456_ = l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(v_pu_123_, v_f_124_, v_k_455_, v_a_126_, v_a_127_, v_a_128_, v_a_129_, v_a_130_);
if (lean_ptr_tag(v___x_456_) == 0)
{
lean_object* v_a_457_; lean_object* v___x_459_; uint8_t v_isShared_460_; uint8_t v_isSharedCheck_480_; 
v_a_457_ = lean_ctor_get(v___x_456_, 0);
v_isSharedCheck_480_ = !lean_is_exclusive(v___x_456_);
if (v_isSharedCheck_480_ == 0)
{
v___x_459_ = v___x_456_;
v_isShared_460_ = v_isSharedCheck_480_;
goto v_resetjp_458_;
}
else
{
lean_inc(v_a_457_);
lean_dec(v___x_456_);
v___x_459_ = lean_box(0);
v_isShared_460_ = v_isSharedCheck_480_;
goto v_resetjp_458_;
}
v_resetjp_458_:
{
size_t v___x_461_; size_t v___x_462_; uint8_t v___x_463_; 
v___x_461_ = lean_ptr_addr(v_k_455_);
v___x_462_ = lean_ptr_addr(v_a_457_);
v___x_463_ = lean_usize_dec_eq(v___x_461_, v___x_462_);
if (v___x_463_ == 0)
{
lean_object* v___x_465_; uint8_t v_isShared_466_; uint8_t v_isSharedCheck_473_; 
lean_inc(v_cidx_454_);
lean_inc(v_fvarId_453_);
v_isSharedCheck_473_ = !lean_is_exclusive(v_c_125_);
if (v_isSharedCheck_473_ == 0)
{
lean_object* v_unused_474_; lean_object* v_unused_475_; lean_object* v_unused_476_; 
v_unused_474_ = lean_ctor_get(v_c_125_, 2);
lean_dec(v_unused_474_);
v_unused_475_ = lean_ctor_get(v_c_125_, 1);
lean_dec(v_unused_475_);
v_unused_476_ = lean_ctor_get(v_c_125_, 0);
lean_dec(v_unused_476_);
v___x_465_ = v_c_125_;
v_isShared_466_ = v_isSharedCheck_473_;
goto v_resetjp_464_;
}
else
{
lean_dec(v_c_125_);
v___x_465_ = lean_box(0);
v_isShared_466_ = v_isSharedCheck_473_;
goto v_resetjp_464_;
}
v_resetjp_464_:
{
lean_object* v___x_468_; 
if (v_isShared_466_ == 0)
{
lean_ctor_set(v___x_465_, 2, v_a_457_);
v___x_468_ = v___x_465_;
goto v_reusejp_467_;
}
else
{
lean_object* v_reuseFailAlloc_472_; 
v_reuseFailAlloc_472_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_reuseFailAlloc_472_, 0, v_fvarId_453_);
lean_ctor_set(v_reuseFailAlloc_472_, 1, v_cidx_454_);
lean_ctor_set(v_reuseFailAlloc_472_, 2, v_a_457_);
v___x_468_ = v_reuseFailAlloc_472_;
goto v_reusejp_467_;
}
v_reusejp_467_:
{
lean_object* v___x_470_; 
if (v_isShared_460_ == 0)
{
lean_ctor_set(v___x_459_, 0, v___x_468_);
v___x_470_ = v___x_459_;
goto v_reusejp_469_;
}
else
{
lean_object* v_reuseFailAlloc_471_; 
v_reuseFailAlloc_471_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_471_, 0, v___x_468_);
v___x_470_ = v_reuseFailAlloc_471_;
goto v_reusejp_469_;
}
v_reusejp_469_:
{
return v___x_470_;
}
}
}
}
else
{
lean_object* v___x_478_; 
lean_dec(v_a_457_);
if (v_isShared_460_ == 0)
{
lean_ctor_set(v___x_459_, 0, v_c_125_);
v___x_478_ = v___x_459_;
goto v_reusejp_477_;
}
else
{
lean_object* v_reuseFailAlloc_479_; 
v_reuseFailAlloc_479_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_479_, 0, v_c_125_);
v___x_478_ = v_reuseFailAlloc_479_;
goto v_reusejp_477_;
}
v_reusejp_477_:
{
return v___x_478_;
}
}
}
}
else
{
lean_dec_ref_known(v_c_125_, 3);
return v___x_456_;
}
}
case 11:
{
lean_object* v_fvarId_481_; lean_object* v_n_482_; uint8_t v_check_483_; uint8_t v_persistent_484_; lean_object* v_k_485_; lean_object* v___x_486_; 
v_fvarId_481_ = lean_ctor_get(v_c_125_, 0);
v_n_482_ = lean_ctor_get(v_c_125_, 1);
v_check_483_ = lean_ctor_get_uint8(v_c_125_, sizeof(void*)*3);
v_persistent_484_ = lean_ctor_get_uint8(v_c_125_, sizeof(void*)*3 + 1);
v_k_485_ = lean_ctor_get(v_c_125_, 2);
lean_inc_ref(v_k_485_);
v___x_486_ = l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(v_pu_123_, v_f_124_, v_k_485_, v_a_126_, v_a_127_, v_a_128_, v_a_129_, v_a_130_);
if (lean_ptr_tag(v___x_486_) == 0)
{
lean_object* v_a_487_; lean_object* v___x_489_; uint8_t v_isShared_490_; uint8_t v_isSharedCheck_510_; 
v_a_487_ = lean_ctor_get(v___x_486_, 0);
v_isSharedCheck_510_ = !lean_is_exclusive(v___x_486_);
if (v_isSharedCheck_510_ == 0)
{
v___x_489_ = v___x_486_;
v_isShared_490_ = v_isSharedCheck_510_;
goto v_resetjp_488_;
}
else
{
lean_inc(v_a_487_);
lean_dec(v___x_486_);
v___x_489_ = lean_box(0);
v_isShared_490_ = v_isSharedCheck_510_;
goto v_resetjp_488_;
}
v_resetjp_488_:
{
size_t v___x_491_; size_t v___x_492_; uint8_t v___x_493_; 
v___x_491_ = lean_ptr_addr(v_k_485_);
v___x_492_ = lean_ptr_addr(v_a_487_);
v___x_493_ = lean_usize_dec_eq(v___x_491_, v___x_492_);
if (v___x_493_ == 0)
{
lean_object* v___x_495_; uint8_t v_isShared_496_; uint8_t v_isSharedCheck_503_; 
lean_inc(v_n_482_);
lean_inc(v_fvarId_481_);
v_isSharedCheck_503_ = !lean_is_exclusive(v_c_125_);
if (v_isSharedCheck_503_ == 0)
{
lean_object* v_unused_504_; lean_object* v_unused_505_; lean_object* v_unused_506_; 
v_unused_504_ = lean_ctor_get(v_c_125_, 2);
lean_dec(v_unused_504_);
v_unused_505_ = lean_ctor_get(v_c_125_, 1);
lean_dec(v_unused_505_);
v_unused_506_ = lean_ctor_get(v_c_125_, 0);
lean_dec(v_unused_506_);
v___x_495_ = v_c_125_;
v_isShared_496_ = v_isSharedCheck_503_;
goto v_resetjp_494_;
}
else
{
lean_dec(v_c_125_);
v___x_495_ = lean_box(0);
v_isShared_496_ = v_isSharedCheck_503_;
goto v_resetjp_494_;
}
v_resetjp_494_:
{
lean_object* v___x_498_; 
if (v_isShared_496_ == 0)
{
lean_ctor_set(v___x_495_, 2, v_a_487_);
v___x_498_ = v___x_495_;
goto v_reusejp_497_;
}
else
{
lean_object* v_reuseFailAlloc_502_; 
v_reuseFailAlloc_502_ = lean_alloc_ctor(11, 3, 2);
lean_ctor_set(v_reuseFailAlloc_502_, 0, v_fvarId_481_);
lean_ctor_set(v_reuseFailAlloc_502_, 1, v_n_482_);
lean_ctor_set(v_reuseFailAlloc_502_, 2, v_a_487_);
lean_ctor_set_uint8(v_reuseFailAlloc_502_, sizeof(void*)*3, v_check_483_);
lean_ctor_set_uint8(v_reuseFailAlloc_502_, sizeof(void*)*3 + 1, v_persistent_484_);
v___x_498_ = v_reuseFailAlloc_502_;
goto v_reusejp_497_;
}
v_reusejp_497_:
{
lean_object* v___x_500_; 
if (v_isShared_490_ == 0)
{
lean_ctor_set(v___x_489_, 0, v___x_498_);
v___x_500_ = v___x_489_;
goto v_reusejp_499_;
}
else
{
lean_object* v_reuseFailAlloc_501_; 
v_reuseFailAlloc_501_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_501_, 0, v___x_498_);
v___x_500_ = v_reuseFailAlloc_501_;
goto v_reusejp_499_;
}
v_reusejp_499_:
{
return v___x_500_;
}
}
}
}
else
{
lean_object* v___x_508_; 
lean_dec(v_a_487_);
if (v_isShared_490_ == 0)
{
lean_ctor_set(v___x_489_, 0, v_c_125_);
v___x_508_ = v___x_489_;
goto v_reusejp_507_;
}
else
{
lean_object* v_reuseFailAlloc_509_; 
v_reuseFailAlloc_509_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_509_, 0, v_c_125_);
v___x_508_ = v_reuseFailAlloc_509_;
goto v_reusejp_507_;
}
v_reusejp_507_:
{
return v___x_508_;
}
}
}
}
else
{
lean_dec_ref_known(v_c_125_, 3);
return v___x_486_;
}
}
case 12:
{
lean_object* v_fvarId_511_; lean_object* v_n_512_; uint8_t v_check_513_; uint8_t v_persistent_514_; lean_object* v_objs_x3f_515_; lean_object* v_k_516_; lean_object* v___x_517_; 
v_fvarId_511_ = lean_ctor_get(v_c_125_, 0);
v_n_512_ = lean_ctor_get(v_c_125_, 1);
v_check_513_ = lean_ctor_get_uint8(v_c_125_, sizeof(void*)*4);
v_persistent_514_ = lean_ctor_get_uint8(v_c_125_, sizeof(void*)*4 + 1);
v_objs_x3f_515_ = lean_ctor_get(v_c_125_, 2);
v_k_516_ = lean_ctor_get(v_c_125_, 3);
lean_inc_ref(v_k_516_);
v___x_517_ = l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(v_pu_123_, v_f_124_, v_k_516_, v_a_126_, v_a_127_, v_a_128_, v_a_129_, v_a_130_);
if (lean_ptr_tag(v___x_517_) == 0)
{
lean_object* v_a_518_; lean_object* v___x_520_; uint8_t v_isShared_521_; uint8_t v_isSharedCheck_542_; 
v_a_518_ = lean_ctor_get(v___x_517_, 0);
v_isSharedCheck_542_ = !lean_is_exclusive(v___x_517_);
if (v_isSharedCheck_542_ == 0)
{
v___x_520_ = v___x_517_;
v_isShared_521_ = v_isSharedCheck_542_;
goto v_resetjp_519_;
}
else
{
lean_inc(v_a_518_);
lean_dec(v___x_517_);
v___x_520_ = lean_box(0);
v_isShared_521_ = v_isSharedCheck_542_;
goto v_resetjp_519_;
}
v_resetjp_519_:
{
size_t v___x_522_; size_t v___x_523_; uint8_t v___x_524_; 
v___x_522_ = lean_ptr_addr(v_k_516_);
v___x_523_ = lean_ptr_addr(v_a_518_);
v___x_524_ = lean_usize_dec_eq(v___x_522_, v___x_523_);
if (v___x_524_ == 0)
{
lean_object* v___x_526_; uint8_t v_isShared_527_; uint8_t v_isSharedCheck_534_; 
lean_inc(v_objs_x3f_515_);
lean_inc(v_n_512_);
lean_inc(v_fvarId_511_);
v_isSharedCheck_534_ = !lean_is_exclusive(v_c_125_);
if (v_isSharedCheck_534_ == 0)
{
lean_object* v_unused_535_; lean_object* v_unused_536_; lean_object* v_unused_537_; lean_object* v_unused_538_; 
v_unused_535_ = lean_ctor_get(v_c_125_, 3);
lean_dec(v_unused_535_);
v_unused_536_ = lean_ctor_get(v_c_125_, 2);
lean_dec(v_unused_536_);
v_unused_537_ = lean_ctor_get(v_c_125_, 1);
lean_dec(v_unused_537_);
v_unused_538_ = lean_ctor_get(v_c_125_, 0);
lean_dec(v_unused_538_);
v___x_526_ = v_c_125_;
v_isShared_527_ = v_isSharedCheck_534_;
goto v_resetjp_525_;
}
else
{
lean_dec(v_c_125_);
v___x_526_ = lean_box(0);
v_isShared_527_ = v_isSharedCheck_534_;
goto v_resetjp_525_;
}
v_resetjp_525_:
{
lean_object* v___x_529_; 
if (v_isShared_527_ == 0)
{
lean_ctor_set(v___x_526_, 3, v_a_518_);
v___x_529_ = v___x_526_;
goto v_reusejp_528_;
}
else
{
lean_object* v_reuseFailAlloc_533_; 
v_reuseFailAlloc_533_ = lean_alloc_ctor(12, 4, 2);
lean_ctor_set(v_reuseFailAlloc_533_, 0, v_fvarId_511_);
lean_ctor_set(v_reuseFailAlloc_533_, 1, v_n_512_);
lean_ctor_set(v_reuseFailAlloc_533_, 2, v_objs_x3f_515_);
lean_ctor_set(v_reuseFailAlloc_533_, 3, v_a_518_);
lean_ctor_set_uint8(v_reuseFailAlloc_533_, sizeof(void*)*4, v_check_513_);
lean_ctor_set_uint8(v_reuseFailAlloc_533_, sizeof(void*)*4 + 1, v_persistent_514_);
v___x_529_ = v_reuseFailAlloc_533_;
goto v_reusejp_528_;
}
v_reusejp_528_:
{
lean_object* v___x_531_; 
if (v_isShared_521_ == 0)
{
lean_ctor_set(v___x_520_, 0, v___x_529_);
v___x_531_ = v___x_520_;
goto v_reusejp_530_;
}
else
{
lean_object* v_reuseFailAlloc_532_; 
v_reuseFailAlloc_532_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_532_, 0, v___x_529_);
v___x_531_ = v_reuseFailAlloc_532_;
goto v_reusejp_530_;
}
v_reusejp_530_:
{
return v___x_531_;
}
}
}
}
else
{
lean_object* v___x_540_; 
lean_dec(v_a_518_);
if (v_isShared_521_ == 0)
{
lean_ctor_set(v___x_520_, 0, v_c_125_);
v___x_540_ = v___x_520_;
goto v_reusejp_539_;
}
else
{
lean_object* v_reuseFailAlloc_541_; 
v_reuseFailAlloc_541_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_541_, 0, v_c_125_);
v___x_540_ = v_reuseFailAlloc_541_;
goto v_reusejp_539_;
}
v_reusejp_539_:
{
return v___x_540_;
}
}
}
}
else
{
lean_dec_ref_known(v_c_125_, 4);
return v___x_517_;
}
}
case 13:
{
lean_object* v_fvarId_543_; lean_object* v_k_544_; lean_object* v___x_545_; 
v_fvarId_543_ = lean_ctor_get(v_c_125_, 0);
v_k_544_ = lean_ctor_get(v_c_125_, 1);
lean_inc_ref(v_k_544_);
v___x_545_ = l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(v_pu_123_, v_f_124_, v_k_544_, v_a_126_, v_a_127_, v_a_128_, v_a_129_, v_a_130_);
if (lean_ptr_tag(v___x_545_) == 0)
{
lean_object* v_a_546_; lean_object* v___x_548_; uint8_t v_isShared_549_; uint8_t v_isSharedCheck_568_; 
v_a_546_ = lean_ctor_get(v___x_545_, 0);
v_isSharedCheck_568_ = !lean_is_exclusive(v___x_545_);
if (v_isSharedCheck_568_ == 0)
{
v___x_548_ = v___x_545_;
v_isShared_549_ = v_isSharedCheck_568_;
goto v_resetjp_547_;
}
else
{
lean_inc(v_a_546_);
lean_dec(v___x_545_);
v___x_548_ = lean_box(0);
v_isShared_549_ = v_isSharedCheck_568_;
goto v_resetjp_547_;
}
v_resetjp_547_:
{
size_t v___x_550_; size_t v___x_551_; uint8_t v___x_552_; 
v___x_550_ = lean_ptr_addr(v_k_544_);
v___x_551_ = lean_ptr_addr(v_a_546_);
v___x_552_ = lean_usize_dec_eq(v___x_550_, v___x_551_);
if (v___x_552_ == 0)
{
lean_object* v___x_554_; uint8_t v_isShared_555_; uint8_t v_isSharedCheck_562_; 
lean_inc(v_fvarId_543_);
v_isSharedCheck_562_ = !lean_is_exclusive(v_c_125_);
if (v_isSharedCheck_562_ == 0)
{
lean_object* v_unused_563_; lean_object* v_unused_564_; 
v_unused_563_ = lean_ctor_get(v_c_125_, 1);
lean_dec(v_unused_563_);
v_unused_564_ = lean_ctor_get(v_c_125_, 0);
lean_dec(v_unused_564_);
v___x_554_ = v_c_125_;
v_isShared_555_ = v_isSharedCheck_562_;
goto v_resetjp_553_;
}
else
{
lean_dec(v_c_125_);
v___x_554_ = lean_box(0);
v_isShared_555_ = v_isSharedCheck_562_;
goto v_resetjp_553_;
}
v_resetjp_553_:
{
lean_object* v___x_557_; 
if (v_isShared_555_ == 0)
{
lean_ctor_set(v___x_554_, 1, v_a_546_);
v___x_557_ = v___x_554_;
goto v_reusejp_556_;
}
else
{
lean_object* v_reuseFailAlloc_561_; 
v_reuseFailAlloc_561_ = lean_alloc_ctor(13, 2, 0);
lean_ctor_set(v_reuseFailAlloc_561_, 0, v_fvarId_543_);
lean_ctor_set(v_reuseFailAlloc_561_, 1, v_a_546_);
v___x_557_ = v_reuseFailAlloc_561_;
goto v_reusejp_556_;
}
v_reusejp_556_:
{
lean_object* v___x_559_; 
if (v_isShared_549_ == 0)
{
lean_ctor_set(v___x_548_, 0, v___x_557_);
v___x_559_ = v___x_548_;
goto v_reusejp_558_;
}
else
{
lean_object* v_reuseFailAlloc_560_; 
v_reuseFailAlloc_560_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_560_, 0, v___x_557_);
v___x_559_ = v_reuseFailAlloc_560_;
goto v_reusejp_558_;
}
v_reusejp_558_:
{
return v___x_559_;
}
}
}
}
else
{
lean_object* v___x_566_; 
lean_dec(v_a_546_);
if (v_isShared_549_ == 0)
{
lean_ctor_set(v___x_548_, 0, v_c_125_);
v___x_566_ = v___x_548_;
goto v_reusejp_565_;
}
else
{
lean_object* v_reuseFailAlloc_567_; 
v_reuseFailAlloc_567_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_567_, 0, v_c_125_);
v___x_566_ = v_reuseFailAlloc_567_;
goto v_reusejp_565_;
}
v_reusejp_565_:
{
return v___x_566_;
}
}
}
}
else
{
lean_dec_ref_known(v_c_125_, 2);
return v___x_545_;
}
}
case 14:
{
lean_object* v_results_569_; lean_object* v_fn_570_; lean_object* v_args_571_; lean_object* v_k_572_; lean_object* v___x_573_; 
v_results_569_ = lean_ctor_get(v_c_125_, 0);
v_fn_570_ = lean_ctor_get(v_c_125_, 1);
v_args_571_ = lean_ctor_get(v_c_125_, 2);
v_k_572_ = lean_ctor_get(v_c_125_, 3);
lean_inc_ref(v_k_572_);
v___x_573_ = l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(v_pu_123_, v_f_124_, v_k_572_, v_a_126_, v_a_127_, v_a_128_, v_a_129_, v_a_130_);
if (lean_ptr_tag(v___x_573_) == 0)
{
lean_object* v_a_574_; lean_object* v___x_576_; uint8_t v_isShared_577_; uint8_t v_isSharedCheck_598_; 
v_a_574_ = lean_ctor_get(v___x_573_, 0);
v_isSharedCheck_598_ = !lean_is_exclusive(v___x_573_);
if (v_isSharedCheck_598_ == 0)
{
v___x_576_ = v___x_573_;
v_isShared_577_ = v_isSharedCheck_598_;
goto v_resetjp_575_;
}
else
{
lean_inc(v_a_574_);
lean_dec(v___x_573_);
v___x_576_ = lean_box(0);
v_isShared_577_ = v_isSharedCheck_598_;
goto v_resetjp_575_;
}
v_resetjp_575_:
{
size_t v___x_578_; size_t v___x_579_; uint8_t v___x_580_; 
v___x_578_ = lean_ptr_addr(v_k_572_);
v___x_579_ = lean_ptr_addr(v_a_574_);
v___x_580_ = lean_usize_dec_eq(v___x_578_, v___x_579_);
if (v___x_580_ == 0)
{
lean_object* v___x_582_; uint8_t v_isShared_583_; uint8_t v_isSharedCheck_590_; 
lean_inc_ref(v_args_571_);
lean_inc(v_fn_570_);
lean_inc_ref(v_results_569_);
v_isSharedCheck_590_ = !lean_is_exclusive(v_c_125_);
if (v_isSharedCheck_590_ == 0)
{
lean_object* v_unused_591_; lean_object* v_unused_592_; lean_object* v_unused_593_; lean_object* v_unused_594_; 
v_unused_591_ = lean_ctor_get(v_c_125_, 3);
lean_dec(v_unused_591_);
v_unused_592_ = lean_ctor_get(v_c_125_, 2);
lean_dec(v_unused_592_);
v_unused_593_ = lean_ctor_get(v_c_125_, 1);
lean_dec(v_unused_593_);
v_unused_594_ = lean_ctor_get(v_c_125_, 0);
lean_dec(v_unused_594_);
v___x_582_ = v_c_125_;
v_isShared_583_ = v_isSharedCheck_590_;
goto v_resetjp_581_;
}
else
{
lean_dec(v_c_125_);
v___x_582_ = lean_box(0);
v_isShared_583_ = v_isSharedCheck_590_;
goto v_resetjp_581_;
}
v_resetjp_581_:
{
lean_object* v___x_585_; 
if (v_isShared_583_ == 0)
{
lean_ctor_set(v___x_582_, 3, v_a_574_);
v___x_585_ = v___x_582_;
goto v_reusejp_584_;
}
else
{
lean_object* v_reuseFailAlloc_589_; 
v_reuseFailAlloc_589_ = lean_alloc_ctor(14, 4, 0);
lean_ctor_set(v_reuseFailAlloc_589_, 0, v_results_569_);
lean_ctor_set(v_reuseFailAlloc_589_, 1, v_fn_570_);
lean_ctor_set(v_reuseFailAlloc_589_, 2, v_args_571_);
lean_ctor_set(v_reuseFailAlloc_589_, 3, v_a_574_);
v___x_585_ = v_reuseFailAlloc_589_;
goto v_reusejp_584_;
}
v_reusejp_584_:
{
lean_object* v___x_587_; 
if (v_isShared_577_ == 0)
{
lean_ctor_set(v___x_576_, 0, v___x_585_);
v___x_587_ = v___x_576_;
goto v_reusejp_586_;
}
else
{
lean_object* v_reuseFailAlloc_588_; 
v_reuseFailAlloc_588_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_588_, 0, v___x_585_);
v___x_587_ = v_reuseFailAlloc_588_;
goto v_reusejp_586_;
}
v_reusejp_586_:
{
return v___x_587_;
}
}
}
}
else
{
lean_object* v___x_596_; 
lean_dec(v_a_574_);
if (v_isShared_577_ == 0)
{
lean_ctor_set(v___x_576_, 0, v_c_125_);
v___x_596_ = v___x_576_;
goto v_reusejp_595_;
}
else
{
lean_object* v_reuseFailAlloc_597_; 
v_reuseFailAlloc_597_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_597_, 0, v_c_125_);
v___x_596_ = v_reuseFailAlloc_597_;
goto v_reusejp_595_;
}
v_reusejp_595_:
{
return v___x_596_;
}
}
}
}
else
{
lean_dec_ref_known(v_c_125_, 4);
return v___x_573_;
}
}
case 15:
{
lean_object* v___x_599_; lean_object* v___x_600_; 
lean_dec_ref_known(v_c_125_, 1);
lean_dec_ref(v_f_124_);
v___x_599_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__5, &l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__5_once, _init_l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___closed__5);
v___x_600_ = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__1___redArg(v___x_599_, v_a_127_, v_a_128_, v_a_129_, v_a_130_);
return v___x_600_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__2(uint8_t v_pu_601_, lean_object* v_f_602_, size_t v_sz_603_, size_t v_i_604_, lean_object* v_bs_605_, lean_object* v___y_606_, lean_object* v___y_607_, lean_object* v___y_608_, lean_object* v___y_609_, lean_object* v___y_610_){
_start:
{
uint8_t v___x_612_; 
v___x_612_ = lean_usize_dec_lt(v_i_604_, v_sz_603_);
if (v___x_612_ == 0)
{
lean_object* v___x_613_; 
lean_dec_ref(v_f_602_);
v___x_613_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_613_, 0, v_bs_605_);
return v___x_613_;
}
else
{
lean_object* v_v_614_; lean_object* v___x_615_; lean_object* v_bs_x27_616_; lean_object* v_a_618_; 
v_v_614_ = lean_array_uget(v_bs_605_, v_i_604_);
v___x_615_ = lean_unsigned_to_nat(0u);
v_bs_x27_616_ = lean_array_uset(v_bs_605_, v_i_604_, v___x_615_);
switch(lean_obj_tag(v_v_614_))
{
case 0:
{
lean_object* v_ctorName_623_; lean_object* v_params_624_; lean_object* v_code_625_; lean_object* v___x_627_; uint8_t v_isShared_628_; uint8_t v_isSharedCheck_642_; 
v_ctorName_623_ = lean_ctor_get(v_v_614_, 0);
v_params_624_ = lean_ctor_get(v_v_614_, 1);
v_code_625_ = lean_ctor_get(v_v_614_, 2);
v_isSharedCheck_642_ = !lean_is_exclusive(v_v_614_);
if (v_isSharedCheck_642_ == 0)
{
v___x_627_ = v_v_614_;
v_isShared_628_ = v_isSharedCheck_642_;
goto v_resetjp_626_;
}
else
{
lean_inc(v_code_625_);
lean_inc(v_params_624_);
lean_inc(v_ctorName_623_);
lean_dec(v_v_614_);
v___x_627_ = lean_box(0);
v_isShared_628_ = v_isSharedCheck_642_;
goto v_resetjp_626_;
}
v_resetjp_626_:
{
lean_object* v___x_629_; 
lean_inc_ref(v_f_602_);
v___x_629_ = l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(v_pu_601_, v_f_602_, v_code_625_, v___y_606_, v___y_607_, v___y_608_, v___y_609_, v___y_610_);
if (lean_ptr_tag(v___x_629_) == 0)
{
lean_object* v_a_630_; lean_object* v___x_632_; 
v_a_630_ = lean_ctor_get(v___x_629_, 0);
lean_inc(v_a_630_);
lean_dec_ref_known(v___x_629_, 1);
if (v_isShared_628_ == 0)
{
lean_ctor_set(v___x_627_, 2, v_a_630_);
v___x_632_ = v___x_627_;
goto v_reusejp_631_;
}
else
{
lean_object* v_reuseFailAlloc_633_; 
v_reuseFailAlloc_633_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_633_, 0, v_ctorName_623_);
lean_ctor_set(v_reuseFailAlloc_633_, 1, v_params_624_);
lean_ctor_set(v_reuseFailAlloc_633_, 2, v_a_630_);
v___x_632_ = v_reuseFailAlloc_633_;
goto v_reusejp_631_;
}
v_reusejp_631_:
{
v_a_618_ = v___x_632_;
goto v___jp_617_;
}
}
else
{
lean_object* v_a_634_; lean_object* v___x_636_; uint8_t v_isShared_637_; uint8_t v_isSharedCheck_641_; 
lean_del_object(v___x_627_);
lean_dec_ref(v_params_624_);
lean_dec(v_ctorName_623_);
lean_dec_ref(v_bs_x27_616_);
lean_dec_ref(v_f_602_);
v_a_634_ = lean_ctor_get(v___x_629_, 0);
v_isSharedCheck_641_ = !lean_is_exclusive(v___x_629_);
if (v_isSharedCheck_641_ == 0)
{
v___x_636_ = v___x_629_;
v_isShared_637_ = v_isSharedCheck_641_;
goto v_resetjp_635_;
}
else
{
lean_inc(v_a_634_);
lean_dec(v___x_629_);
v___x_636_ = lean_box(0);
v_isShared_637_ = v_isSharedCheck_641_;
goto v_resetjp_635_;
}
v_resetjp_635_:
{
lean_object* v___x_639_; 
if (v_isShared_637_ == 0)
{
v___x_639_ = v___x_636_;
goto v_reusejp_638_;
}
else
{
lean_object* v_reuseFailAlloc_640_; 
v_reuseFailAlloc_640_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_640_, 0, v_a_634_);
v___x_639_ = v_reuseFailAlloc_640_;
goto v_reusejp_638_;
}
v_reusejp_638_:
{
return v___x_639_;
}
}
}
}
}
case 1:
{
lean_object* v_info_643_; lean_object* v_code_644_; lean_object* v___x_646_; uint8_t v_isShared_647_; uint8_t v_isSharedCheck_661_; 
v_info_643_ = lean_ctor_get(v_v_614_, 0);
v_code_644_ = lean_ctor_get(v_v_614_, 1);
v_isSharedCheck_661_ = !lean_is_exclusive(v_v_614_);
if (v_isSharedCheck_661_ == 0)
{
v___x_646_ = v_v_614_;
v_isShared_647_ = v_isSharedCheck_661_;
goto v_resetjp_645_;
}
else
{
lean_inc(v_code_644_);
lean_inc(v_info_643_);
lean_dec(v_v_614_);
v___x_646_ = lean_box(0);
v_isShared_647_ = v_isSharedCheck_661_;
goto v_resetjp_645_;
}
v_resetjp_645_:
{
lean_object* v___x_648_; 
lean_inc_ref(v_f_602_);
v___x_648_ = l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(v_pu_601_, v_f_602_, v_code_644_, v___y_606_, v___y_607_, v___y_608_, v___y_609_, v___y_610_);
if (lean_ptr_tag(v___x_648_) == 0)
{
lean_object* v_a_649_; lean_object* v___x_651_; 
v_a_649_ = lean_ctor_get(v___x_648_, 0);
lean_inc(v_a_649_);
lean_dec_ref_known(v___x_648_, 1);
if (v_isShared_647_ == 0)
{
lean_ctor_set(v___x_646_, 1, v_a_649_);
v___x_651_ = v___x_646_;
goto v_reusejp_650_;
}
else
{
lean_object* v_reuseFailAlloc_652_; 
v_reuseFailAlloc_652_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_652_, 0, v_info_643_);
lean_ctor_set(v_reuseFailAlloc_652_, 1, v_a_649_);
v___x_651_ = v_reuseFailAlloc_652_;
goto v_reusejp_650_;
}
v_reusejp_650_:
{
v_a_618_ = v___x_651_;
goto v___jp_617_;
}
}
else
{
lean_object* v_a_653_; lean_object* v___x_655_; uint8_t v_isShared_656_; uint8_t v_isSharedCheck_660_; 
lean_del_object(v___x_646_);
lean_dec_ref(v_info_643_);
lean_dec_ref(v_bs_x27_616_);
lean_dec_ref(v_f_602_);
v_a_653_ = lean_ctor_get(v___x_648_, 0);
v_isSharedCheck_660_ = !lean_is_exclusive(v___x_648_);
if (v_isSharedCheck_660_ == 0)
{
v___x_655_ = v___x_648_;
v_isShared_656_ = v_isSharedCheck_660_;
goto v_resetjp_654_;
}
else
{
lean_inc(v_a_653_);
lean_dec(v___x_648_);
v___x_655_ = lean_box(0);
v_isShared_656_ = v_isSharedCheck_660_;
goto v_resetjp_654_;
}
v_resetjp_654_:
{
lean_object* v___x_658_; 
if (v_isShared_656_ == 0)
{
v___x_658_ = v___x_655_;
goto v_reusejp_657_;
}
else
{
lean_object* v_reuseFailAlloc_659_; 
v_reuseFailAlloc_659_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_659_, 0, v_a_653_);
v___x_658_ = v_reuseFailAlloc_659_;
goto v_reusejp_657_;
}
v_reusejp_657_:
{
return v___x_658_;
}
}
}
}
}
case 2:
{
lean_object* v_code_662_; lean_object* v___x_664_; uint8_t v_isShared_665_; uint8_t v_isSharedCheck_679_; 
v_code_662_ = lean_ctor_get(v_v_614_, 0);
v_isSharedCheck_679_ = !lean_is_exclusive(v_v_614_);
if (v_isSharedCheck_679_ == 0)
{
v___x_664_ = v_v_614_;
v_isShared_665_ = v_isSharedCheck_679_;
goto v_resetjp_663_;
}
else
{
lean_inc(v_code_662_);
lean_dec(v_v_614_);
v___x_664_ = lean_box(0);
v_isShared_665_ = v_isSharedCheck_679_;
goto v_resetjp_663_;
}
v_resetjp_663_:
{
lean_object* v___x_666_; 
lean_inc_ref(v_f_602_);
v___x_666_ = l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(v_pu_601_, v_f_602_, v_code_662_, v___y_606_, v___y_607_, v___y_608_, v___y_609_, v___y_610_);
if (lean_ptr_tag(v___x_666_) == 0)
{
lean_object* v_a_667_; lean_object* v___x_669_; 
v_a_667_ = lean_ctor_get(v___x_666_, 0);
lean_inc(v_a_667_);
lean_dec_ref_known(v___x_666_, 1);
if (v_isShared_665_ == 0)
{
lean_ctor_set(v___x_664_, 0, v_a_667_);
v___x_669_ = v___x_664_;
goto v_reusejp_668_;
}
else
{
lean_object* v_reuseFailAlloc_670_; 
v_reuseFailAlloc_670_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_670_, 0, v_a_667_);
v___x_669_ = v_reuseFailAlloc_670_;
goto v_reusejp_668_;
}
v_reusejp_668_:
{
v_a_618_ = v___x_669_;
goto v___jp_617_;
}
}
else
{
lean_object* v_a_671_; lean_object* v___x_673_; uint8_t v_isShared_674_; uint8_t v_isSharedCheck_678_; 
lean_del_object(v___x_664_);
lean_dec_ref(v_bs_x27_616_);
lean_dec_ref(v_f_602_);
v_a_671_ = lean_ctor_get(v___x_666_, 0);
v_isSharedCheck_678_ = !lean_is_exclusive(v___x_666_);
if (v_isSharedCheck_678_ == 0)
{
v___x_673_ = v___x_666_;
v_isShared_674_ = v_isSharedCheck_678_;
goto v_resetjp_672_;
}
else
{
lean_inc(v_a_671_);
lean_dec(v___x_666_);
v___x_673_ = lean_box(0);
v_isShared_674_ = v_isSharedCheck_678_;
goto v_resetjp_672_;
}
v_resetjp_672_:
{
lean_object* v___x_676_; 
if (v_isShared_674_ == 0)
{
v___x_676_ = v___x_673_;
goto v_reusejp_675_;
}
else
{
lean_object* v_reuseFailAlloc_677_; 
v_reuseFailAlloc_677_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_677_, 0, v_a_671_);
v___x_676_ = v_reuseFailAlloc_677_;
goto v_reusejp_675_;
}
v_reusejp_675_:
{
return v___x_676_;
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
v___jp_617_:
{
size_t v___x_619_; size_t v___x_620_; lean_object* v___x_621_; 
v___x_619_ = ((size_t)1ULL);
v___x_620_ = lean_usize_add(v_i_604_, v___x_619_);
v___x_621_ = lean_array_uset(v_bs_x27_616_, v_i_604_, v_a_618_);
v_i_604_ = v___x_620_;
v_bs_605_ = v___x_621_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__2___boxed(lean_object* v_pu_680_, lean_object* v_f_681_, lean_object* v_sz_682_, lean_object* v_i_683_, lean_object* v_bs_684_, lean_object* v___y_685_, lean_object* v___y_686_, lean_object* v___y_687_, lean_object* v___y_688_, lean_object* v___y_689_, lean_object* v___y_690_){
_start:
{
uint8_t v_pu_boxed_691_; size_t v_sz_boxed_692_; size_t v_i_boxed_693_; lean_object* v_res_694_; 
v_pu_boxed_691_ = lean_unbox(v_pu_680_);
v_sz_boxed_692_ = lean_unbox_usize(v_sz_682_);
lean_dec(v_sz_682_);
v_i_boxed_693_ = lean_unbox_usize(v_i_683_);
lean_dec(v_i_683_);
v_res_694_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__2(v_pu_boxed_691_, v_f_681_, v_sz_boxed_692_, v_i_boxed_693_, v_bs_684_, v___y_685_, v___y_686_, v___y_687_, v___y_688_, v___y_689_);
lean_dec(v___y_689_);
lean_dec_ref(v___y_688_);
lean_dec(v___y_687_);
lean_dec_ref(v___y_686_);
lean_dec(v___y_685_);
return v_res_694_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go___boxed(lean_object* v_pu_695_, lean_object* v_f_696_, lean_object* v_c_697_, lean_object* v_a_698_, lean_object* v_a_699_, lean_object* v_a_700_, lean_object* v_a_701_, lean_object* v_a_702_, lean_object* v_a_703_){
_start:
{
uint8_t v_pu_boxed_704_; lean_object* v_res_705_; 
v_pu_boxed_704_ = lean_unbox(v_pu_695_);
v_res_705_ = l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(v_pu_boxed_704_, v_f_696_, v_c_697_, v_a_698_, v_a_699_, v_a_700_, v_a_701_, v_a_702_);
lean_dec(v_a_702_);
lean_dec_ref(v_a_701_);
lean_dec(v_a_700_);
lean_dec_ref(v_a_699_);
lean_dec(v_a_698_);
return v_res_705_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__0(lean_object* v_00_u03b2_706_, lean_object* v_k_707_, lean_object* v_t_708_){
_start:
{
uint8_t v___x_709_; 
v___x_709_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__0___redArg(v_k_707_, v_t_708_);
return v___x_709_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__0___boxed(lean_object* v_00_u03b2_710_, lean_object* v_k_711_, lean_object* v_t_712_){
_start:
{
uint8_t v_res_713_; lean_object* v_r_714_; 
v_res_713_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go_spec__0(v_00_u03b2_710_, v_k_711_, v_t_712_);
lean_dec(v_t_712_);
lean_dec(v_k_711_);
v_r_714_ = lean_box(v_res_713_);
return v_r_714_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CompilerM_codeBind(uint8_t v_pu_715_, lean_object* v_c_716_, lean_object* v_f_717_, lean_object* v_a_718_, lean_object* v_a_719_, lean_object* v_a_720_, lean_object* v_a_721_){
_start:
{
lean_object* v___x_723_; lean_object* v___x_724_; 
v___x_723_ = lean_box(1);
v___x_724_ = l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_CompilerM_codeBind_go(v_pu_715_, v_f_717_, v_c_716_, v___x_723_, v_a_718_, v_a_719_, v_a_720_, v_a_721_);
return v___x_724_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_CompilerM_codeBind___boxed(lean_object* v_pu_725_, lean_object* v_c_726_, lean_object* v_f_727_, lean_object* v_a_728_, lean_object* v_a_729_, lean_object* v_a_730_, lean_object* v_a_731_, lean_object* v_a_732_){
_start:
{
uint8_t v_pu_boxed_733_; lean_object* v_res_734_; 
v_pu_boxed_733_ = lean_unbox(v_pu_725_);
v_res_734_ = l_Lean_Compiler_LCNF_CompilerM_codeBind(v_pu_boxed_733_, v_c_726_, v_f_727_, v_a_728_, v_a_729_, v_a_730_, v_a_731_);
lean_dec(v_a_731_);
lean_dec_ref(v_a_730_);
lean_dec(v_a_729_);
lean_dec_ref(v_a_728_);
return v_res_734_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCodeBindReaderT___redArg___lam__0(lean_object* v_f_737_, lean_object* v_ctx_738_, lean_object* v_fvarId_739_){
_start:
{
lean_object* v___x_740_; 
v___x_740_ = lean_apply_2(v_f_737_, v_fvarId_739_, v_ctx_738_);
return v___x_740_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCodeBindReaderT___redArg___lam__1(lean_object* v_inst_741_, uint8_t v_pu_742_, lean_object* v_c_743_, lean_object* v_f_744_, lean_object* v_ctx_745_){
_start:
{
lean_object* v___f_746_; lean_object* v___x_747_; lean_object* v___x_748_; 
v___f_746_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instMonadCodeBindReaderT___redArg___lam__0), 3, 2);
lean_closure_set(v___f_746_, 0, v_f_744_);
lean_closure_set(v___f_746_, 1, v_ctx_745_);
v___x_747_ = lean_box(v_pu_742_);
v___x_748_ = lean_apply_3(v_inst_741_, v___x_747_, v_c_743_, v___f_746_);
return v___x_748_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCodeBindReaderT___redArg___lam__1___boxed(lean_object* v_inst_749_, lean_object* v_pu_750_, lean_object* v_c_751_, lean_object* v_f_752_, lean_object* v_ctx_753_){
_start:
{
uint8_t v_pu_21__boxed_754_; lean_object* v_res_755_; 
v_pu_21__boxed_754_ = lean_unbox(v_pu_750_);
v_res_755_ = l_Lean_Compiler_LCNF_instMonadCodeBindReaderT___redArg___lam__1(v_inst_749_, v_pu_21__boxed_754_, v_c_751_, v_f_752_, v_ctx_753_);
return v_res_755_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCodeBindReaderT___redArg(lean_object* v_inst_756_){
_start:
{
lean_object* v___f_757_; 
v___f_757_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instMonadCodeBindReaderT___redArg___lam__1___boxed), 5, 1);
lean_closure_set(v___f_757_, 0, v_inst_756_);
return v___f_757_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCodeBindReaderT(lean_object* v_m_758_, lean_object* v_00_u03c1_759_, lean_object* v_inst_760_){
_start:
{
lean_object* v___f_761_; 
v___f_761_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instMonadCodeBindReaderT___redArg___lam__1___boxed), 5, 1);
lean_closure_set(v___f_761_, 0, v_inst_760_);
return v___f_761_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCodeBindStateRefT_x27OfSTWorld___redArg___lam__0(lean_object* v_f_762_, lean_object* v_sref_763_, lean_object* v_fvarId_764_){
_start:
{
lean_object* v___x_765_; 
v___x_765_ = lean_apply_2(v_f_762_, v_fvarId_764_, v_sref_763_);
return v___x_765_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCodeBindStateRefT_x27OfSTWorld___redArg___lam__1(lean_object* v_inst_766_, uint8_t v_pu_767_, lean_object* v_c_768_, lean_object* v_f_769_, lean_object* v_sref_770_){
_start:
{
lean_object* v___f_771_; lean_object* v___x_772_; lean_object* v___x_773_; 
v___f_771_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instMonadCodeBindStateRefT_x27OfSTWorld___redArg___lam__0), 3, 2);
lean_closure_set(v___f_771_, 0, v_f_769_);
lean_closure_set(v___f_771_, 1, v_sref_770_);
v___x_772_ = lean_box(v_pu_767_);
v___x_773_ = lean_apply_3(v_inst_766_, v___x_772_, v_c_768_, v___f_771_);
return v___x_773_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCodeBindStateRefT_x27OfSTWorld___redArg___lam__1___boxed(lean_object* v_inst_774_, lean_object* v_pu_775_, lean_object* v_c_776_, lean_object* v_f_777_, lean_object* v_sref_778_){
_start:
{
uint8_t v_pu_23__boxed_779_; lean_object* v_res_780_; 
v_pu_23__boxed_779_ = lean_unbox(v_pu_775_);
v_res_780_ = l_Lean_Compiler_LCNF_instMonadCodeBindStateRefT_x27OfSTWorld___redArg___lam__1(v_inst_774_, v_pu_23__boxed_779_, v_c_776_, v_f_777_, v_sref_778_);
return v_res_780_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCodeBindStateRefT_x27OfSTWorld___redArg(lean_object* v_inst_781_){
_start:
{
lean_object* v___f_782_; 
v___f_782_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instMonadCodeBindStateRefT_x27OfSTWorld___redArg___lam__1___boxed), 5, 1);
lean_closure_set(v___f_782_, 0, v_inst_781_);
return v___f_782_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instMonadCodeBindStateRefT_x27OfSTWorld(lean_object* v_00_u03c9_783_, lean_object* v_m_784_, lean_object* v_00_u03c3_785_, lean_object* v_inst_786_, lean_object* v_inst_787_){
_start:
{
lean_object* v___f_788_; 
v___f_788_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instMonadCodeBindStateRefT_x27OfSTWorld___redArg___lam__1___boxed), 5, 1);
lean_closure_set(v___f_788_, 0, v_inst_787_);
return v___f_788_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_mkNewParams_go(uint8_t v_pu_791_, lean_object* v_type_792_, lean_object* v_xs_793_, lean_object* v_ps_794_, lean_object* v_a_795_, lean_object* v_a_796_, lean_object* v_a_797_, lean_object* v_a_798_){
_start:
{
if (lean_ptr_tag(v_type_792_) == 7)
{
lean_object* v_binderType_800_; lean_object* v_body_801_; lean_object* v_d_802_; uint8_t v___x_803_; lean_object* v___x_804_; 
v_binderType_800_ = lean_ctor_get(v_type_792_, 1);
lean_inc_ref(v_binderType_800_);
v_body_801_ = lean_ctor_get(v_type_792_, 2);
lean_inc_ref(v_body_801_);
lean_dec_ref_known(v_type_792_, 3);
v_d_802_ = lean_expr_instantiate_rev(v_binderType_800_, v_xs_793_);
lean_dec_ref(v_binderType_800_);
v___x_803_ = l_Lean_isMarkedBorrowed(v_d_802_);
v___x_804_ = l_Lean_Compiler_LCNF_mkAuxParam(v_pu_791_, v_d_802_, v___x_803_, v_a_795_, v_a_796_, v_a_797_, v_a_798_);
if (lean_ptr_tag(v___x_804_) == 0)
{
lean_object* v_a_805_; lean_object* v_fvarId_806_; lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_809_; 
v_a_805_ = lean_ctor_get(v___x_804_, 0);
lean_inc(v_a_805_);
lean_dec_ref_known(v___x_804_, 1);
v_fvarId_806_ = lean_ctor_get(v_a_805_, 0);
lean_inc(v_fvarId_806_);
v___x_807_ = l_Lean_Expr_fvar___override(v_fvarId_806_);
v___x_808_ = lean_array_push(v_xs_793_, v___x_807_);
v___x_809_ = lean_array_push(v_ps_794_, v_a_805_);
v_type_792_ = v_body_801_;
v_xs_793_ = v___x_808_;
v_ps_794_ = v___x_809_;
goto _start;
}
else
{
lean_object* v_a_811_; lean_object* v___x_813_; uint8_t v_isShared_814_; uint8_t v_isSharedCheck_818_; 
lean_dec_ref(v_body_801_);
lean_dec_ref(v_ps_794_);
lean_dec_ref(v_xs_793_);
v_a_811_ = lean_ctor_get(v___x_804_, 0);
v_isSharedCheck_818_ = !lean_is_exclusive(v___x_804_);
if (v_isSharedCheck_818_ == 0)
{
v___x_813_ = v___x_804_;
v_isShared_814_ = v_isSharedCheck_818_;
goto v_resetjp_812_;
}
else
{
lean_inc(v_a_811_);
lean_dec(v___x_804_);
v___x_813_ = lean_box(0);
v_isShared_814_ = v_isSharedCheck_818_;
goto v_resetjp_812_;
}
v_resetjp_812_:
{
lean_object* v___x_816_; 
if (v_isShared_814_ == 0)
{
v___x_816_ = v___x_813_;
goto v_reusejp_815_;
}
else
{
lean_object* v_reuseFailAlloc_817_; 
v_reuseFailAlloc_817_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_817_, 0, v_a_811_);
v___x_816_ = v_reuseFailAlloc_817_;
goto v_reusejp_815_;
}
v_reusejp_815_:
{
return v___x_816_;
}
}
}
}
else
{
lean_object* v_type_819_; lean_object* v_type_x27_820_; uint8_t v___x_821_; 
v_type_819_ = lean_expr_instantiate_rev(v_type_792_, v_xs_793_);
lean_dec_ref(v_xs_793_);
lean_dec_ref(v_type_792_);
v_type_x27_820_ = l_Lean_Expr_headBeta(v_type_819_);
v___x_821_ = lean_expr_eqv(v_type_x27_820_, v_type_819_);
lean_dec_ref(v_type_819_);
if (v___x_821_ == 0)
{
lean_object* v___x_822_; 
v___x_822_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_mkNewParams_go___closed__0));
v_type_792_ = v_type_x27_820_;
v_xs_793_ = v___x_822_;
goto _start;
}
else
{
lean_object* v___x_824_; 
lean_dec_ref(v_type_x27_820_);
v___x_824_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_824_, 0, v_ps_794_);
return v___x_824_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_mkNewParams_go___boxed(lean_object* v_pu_825_, lean_object* v_type_826_, lean_object* v_xs_827_, lean_object* v_ps_828_, lean_object* v_a_829_, lean_object* v_a_830_, lean_object* v_a_831_, lean_object* v_a_832_, lean_object* v_a_833_){
_start:
{
uint8_t v_pu_boxed_834_; lean_object* v_res_835_; 
v_pu_boxed_834_ = lean_unbox(v_pu_825_);
v_res_835_ = l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_mkNewParams_go(v_pu_boxed_834_, v_type_826_, v_xs_827_, v_ps_828_, v_a_829_, v_a_830_, v_a_831_, v_a_832_);
lean_dec(v_a_832_);
lean_dec_ref(v_a_831_);
lean_dec(v_a_830_);
lean_dec_ref(v_a_829_);
return v_res_835_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkNewParams(uint8_t v_pu_836_, lean_object* v_type_837_, lean_object* v_a_838_, lean_object* v_a_839_, lean_object* v_a_840_, lean_object* v_a_841_){
_start:
{
lean_object* v___x_843_; lean_object* v___x_844_; 
v___x_843_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_mkNewParams_go___closed__0));
v___x_844_ = l___private_Lean_Compiler_LCNF_Bind_0__Lean_Compiler_LCNF_mkNewParams_go(v_pu_836_, v_type_837_, v___x_843_, v___x_843_, v_a_838_, v_a_839_, v_a_840_, v_a_841_);
return v___x_844_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkNewParams___boxed(lean_object* v_pu_845_, lean_object* v_type_846_, lean_object* v_a_847_, lean_object* v_a_848_, lean_object* v_a_849_, lean_object* v_a_850_, lean_object* v_a_851_){
_start:
{
uint8_t v_pu_boxed_852_; lean_object* v_res_853_; 
v_pu_boxed_852_ = lean_unbox(v_pu_845_);
v_res_853_ = l_Lean_Compiler_LCNF_mkNewParams(v_pu_boxed_852_, v_type_846_, v_a_847_, v_a_848_, v_a_849_, v_a_850_);
lean_dec(v_a_850_);
lean_dec_ref(v_a_849_);
lean_dec(v_a_848_);
lean_dec_ref(v_a_847_);
return v_res_853_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_isEtaExpandCandidateCore(lean_object* v_type_854_, lean_object* v_params_855_){
_start:
{
lean_object* v_typeArity_856_; lean_object* v_valueArity_857_; uint8_t v___x_858_; 
v_typeArity_856_ = l_Lean_Compiler_LCNF_getArrowArity(v_type_854_);
v_valueArity_857_ = lean_array_get_size(v_params_855_);
v___x_858_ = lean_nat_dec_lt(v_valueArity_857_, v_typeArity_856_);
lean_dec(v_typeArity_856_);
return v___x_858_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isEtaExpandCandidateCore___boxed(lean_object* v_type_859_, lean_object* v_params_860_){
_start:
{
uint8_t v_res_861_; lean_object* v_r_862_; 
v_res_861_ = l_Lean_Compiler_LCNF_isEtaExpandCandidateCore(v_type_859_, v_params_860_);
lean_dec_ref(v_params_860_);
lean_dec_ref(v_type_859_);
v_r_862_ = lean_box(v_res_861_);
return v_r_862_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_FunDecl_isEtaExpandCandidate(lean_object* v_decl_863_){
_start:
{
lean_object* v_params_864_; lean_object* v_type_865_; uint8_t v___x_866_; 
v_params_864_ = lean_ctor_get(v_decl_863_, 2);
v_type_865_ = lean_ctor_get(v_decl_863_, 3);
v___x_866_ = l_Lean_Compiler_LCNF_isEtaExpandCandidateCore(v_type_865_, v_params_864_);
return v___x_866_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_isEtaExpandCandidate___boxed(lean_object* v_decl_867_){
_start:
{
uint8_t v_res_868_; lean_object* v_r_869_; 
v_res_868_ = l_Lean_Compiler_LCNF_FunDecl_isEtaExpandCandidate(v_decl_867_);
lean_dec_ref(v_decl_867_);
v_r_869_ = lean_box(v_res_868_);
return v_r_869_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_etaExpandCore___lam__0(lean_object* v___x_873_, uint8_t v___x_874_, lean_object* v_fvarId_875_, lean_object* v___y_876_, lean_object* v___y_877_, lean_object* v___y_878_, lean_object* v___y_879_){
_start:
{
lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; 
v___x_881_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_881_, 0, v_fvarId_875_);
lean_ctor_set(v___x_881_, 1, v___x_873_);
v___x_882_ = ((lean_object*)(l_Lean_Compiler_LCNF_etaExpandCore___lam__0___closed__1));
v___x_883_ = l_Lean_Compiler_LCNF_mkAuxLetDecl(v___x_874_, v___x_881_, v___x_882_, v___y_876_, v___y_877_, v___y_878_, v___y_879_);
if (lean_ptr_tag(v___x_883_) == 0)
{
lean_object* v_a_884_; lean_object* v___x_886_; uint8_t v_isShared_887_; uint8_t v_isSharedCheck_894_; 
v_a_884_ = lean_ctor_get(v___x_883_, 0);
v_isSharedCheck_894_ = !lean_is_exclusive(v___x_883_);
if (v_isSharedCheck_894_ == 0)
{
v___x_886_ = v___x_883_;
v_isShared_887_ = v_isSharedCheck_894_;
goto v_resetjp_885_;
}
else
{
lean_inc(v_a_884_);
lean_dec(v___x_883_);
v___x_886_ = lean_box(0);
v_isShared_887_ = v_isSharedCheck_894_;
goto v_resetjp_885_;
}
v_resetjp_885_:
{
lean_object* v_fvarId_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_892_; 
v_fvarId_888_ = lean_ctor_get(v_a_884_, 0);
lean_inc(v_fvarId_888_);
v___x_889_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_889_, 0, v_fvarId_888_);
v___x_890_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_890_, 0, v_a_884_);
lean_ctor_set(v___x_890_, 1, v___x_889_);
if (v_isShared_887_ == 0)
{
lean_ctor_set(v___x_886_, 0, v___x_890_);
v___x_892_ = v___x_886_;
goto v_reusejp_891_;
}
else
{
lean_object* v_reuseFailAlloc_893_; 
v_reuseFailAlloc_893_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_893_, 0, v___x_890_);
v___x_892_ = v_reuseFailAlloc_893_;
goto v_reusejp_891_;
}
v_reusejp_891_:
{
return v___x_892_;
}
}
}
else
{
lean_object* v_a_895_; lean_object* v___x_897_; uint8_t v_isShared_898_; uint8_t v_isSharedCheck_902_; 
v_a_895_ = lean_ctor_get(v___x_883_, 0);
v_isSharedCheck_902_ = !lean_is_exclusive(v___x_883_);
if (v_isSharedCheck_902_ == 0)
{
v___x_897_ = v___x_883_;
v_isShared_898_ = v_isSharedCheck_902_;
goto v_resetjp_896_;
}
else
{
lean_inc(v_a_895_);
lean_dec(v___x_883_);
v___x_897_ = lean_box(0);
v_isShared_898_ = v_isSharedCheck_902_;
goto v_resetjp_896_;
}
v_resetjp_896_:
{
lean_object* v___x_900_; 
if (v_isShared_898_ == 0)
{
v___x_900_ = v___x_897_;
goto v_reusejp_899_;
}
else
{
lean_object* v_reuseFailAlloc_901_; 
v_reuseFailAlloc_901_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_901_, 0, v_a_895_);
v___x_900_ = v_reuseFailAlloc_901_;
goto v_reusejp_899_;
}
v_reusejp_899_:
{
return v___x_900_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_etaExpandCore___lam__0___boxed(lean_object* v___x_903_, lean_object* v___x_904_, lean_object* v_fvarId_905_, lean_object* v___y_906_, lean_object* v___y_907_, lean_object* v___y_908_, lean_object* v___y_909_, lean_object* v___y_910_){
_start:
{
uint8_t v___x_612__boxed_911_; lean_object* v_res_912_; 
v___x_612__boxed_911_ = lean_unbox(v___x_904_);
v_res_912_ = l_Lean_Compiler_LCNF_etaExpandCore___lam__0(v___x_903_, v___x_612__boxed_911_, v_fvarId_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_);
lean_dec(v___y_909_);
lean_dec_ref(v___y_908_);
lean_dec(v___y_907_);
lean_dec_ref(v___y_906_);
return v_res_912_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_etaExpandCore_spec__1(size_t v_sz_913_, size_t v_i_914_, lean_object* v_bs_915_){
_start:
{
uint8_t v___x_916_; 
v___x_916_ = lean_usize_dec_lt(v_i_914_, v_sz_913_);
if (v___x_916_ == 0)
{
return v_bs_915_;
}
else
{
lean_object* v_v_917_; lean_object* v_fvarId_918_; lean_object* v___x_919_; lean_object* v_bs_x27_920_; lean_object* v___x_921_; size_t v___x_922_; size_t v___x_923_; lean_object* v___x_924_; 
v_v_917_ = lean_array_uget_borrowed(v_bs_915_, v_i_914_);
v_fvarId_918_ = lean_ctor_get(v_v_917_, 0);
lean_inc(v_fvarId_918_);
v___x_919_ = lean_unsigned_to_nat(0u);
v_bs_x27_920_ = lean_array_uset(v_bs_915_, v_i_914_, v___x_919_);
v___x_921_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_921_, 0, v_fvarId_918_);
v___x_922_ = ((size_t)1ULL);
v___x_923_ = lean_usize_add(v_i_914_, v___x_922_);
v___x_924_ = lean_array_uset(v_bs_x27_920_, v_i_914_, v___x_921_);
v_i_914_ = v___x_923_;
v_bs_915_ = v___x_924_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_etaExpandCore_spec__1___boxed(lean_object* v_sz_926_, lean_object* v_i_927_, lean_object* v_bs_928_){
_start:
{
size_t v_sz_boxed_929_; size_t v_i_boxed_930_; lean_object* v_res_931_; 
v_sz_boxed_929_ = lean_unbox_usize(v_sz_926_);
lean_dec(v_sz_926_);
v_i_boxed_930_ = lean_unbox_usize(v_i_927_);
lean_dec(v_i_927_);
v_res_931_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_etaExpandCore_spec__1(v_sz_boxed_929_, v_i_boxed_930_, v_bs_928_);
return v_res_931_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_etaExpandCore_spec__0(size_t v_sz_932_, size_t v_i_933_, lean_object* v_bs_934_){
_start:
{
uint8_t v___x_935_; 
v___x_935_ = lean_usize_dec_lt(v_i_933_, v_sz_932_);
if (v___x_935_ == 0)
{
return v_bs_934_;
}
else
{
lean_object* v_v_936_; lean_object* v_fvarId_937_; lean_object* v___x_938_; lean_object* v_bs_x27_939_; lean_object* v___x_940_; size_t v___x_941_; size_t v___x_942_; lean_object* v___x_943_; 
v_v_936_ = lean_array_uget_borrowed(v_bs_934_, v_i_933_);
v_fvarId_937_ = lean_ctor_get(v_v_936_, 0);
lean_inc(v_fvarId_937_);
v___x_938_ = lean_unsigned_to_nat(0u);
v_bs_x27_939_ = lean_array_uset(v_bs_934_, v_i_933_, v___x_938_);
v___x_940_ = l_Lean_mkFVar(v_fvarId_937_);
v___x_941_ = ((size_t)1ULL);
v___x_942_ = lean_usize_add(v_i_933_, v___x_941_);
v___x_943_ = lean_array_uset(v_bs_x27_939_, v_i_933_, v___x_940_);
v_i_933_ = v___x_942_;
v_bs_934_ = v___x_943_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_etaExpandCore_spec__0___boxed(lean_object* v_sz_945_, lean_object* v_i_946_, lean_object* v_bs_947_){
_start:
{
size_t v_sz_boxed_948_; size_t v_i_boxed_949_; lean_object* v_res_950_; 
v_sz_boxed_948_ = lean_unbox_usize(v_sz_945_);
lean_dec(v_sz_945_);
v_i_boxed_949_ = lean_unbox_usize(v_i_946_);
lean_dec(v_i_946_);
v_res_950_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_etaExpandCore_spec__0(v_sz_boxed_948_, v_i_boxed_949_, v_bs_947_);
return v_res_950_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_etaExpandCore(lean_object* v_type_951_, lean_object* v_params_952_, lean_object* v_value_953_, lean_object* v_a_954_, lean_object* v_a_955_, lean_object* v_a_956_, lean_object* v_a_957_){
_start:
{
size_t v_sz_959_; size_t v___x_960_; lean_object* v___x_961_; lean_object* v___x_962_; 
v_sz_959_ = lean_array_size(v_params_952_);
v___x_960_ = ((size_t)0ULL);
lean_inc_ref(v_params_952_);
v___x_961_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_etaExpandCore_spec__0(v_sz_959_, v___x_960_, v_params_952_);
v___x_962_ = l_Lean_Compiler_LCNF_instantiateForall(v_type_951_, v___x_961_, v_a_956_, v_a_957_);
lean_dec_ref(v___x_961_);
if (lean_ptr_tag(v___x_962_) == 0)
{
lean_object* v_a_963_; uint8_t v___x_964_; lean_object* v___x_965_; 
v_a_963_ = lean_ctor_get(v___x_962_, 0);
lean_inc(v_a_963_);
lean_dec_ref_known(v___x_962_, 1);
v___x_964_ = 0;
v___x_965_ = l_Lean_Compiler_LCNF_mkNewParams(v___x_964_, v_a_963_, v_a_954_, v_a_955_, v_a_956_, v_a_957_);
if (lean_ptr_tag(v___x_965_) == 0)
{
lean_object* v_a_966_; lean_object* v___x_967_; size_t v_sz_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___f_971_; lean_object* v___x_972_; 
v_a_966_ = lean_ctor_get(v___x_965_, 0);
lean_inc(v_a_966_);
lean_dec_ref_known(v___x_965_, 1);
v___x_967_ = l_Array_append___redArg(v_params_952_, v_a_966_);
v_sz_968_ = lean_array_size(v_a_966_);
v___x_969_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Compiler_LCNF_etaExpandCore_spec__1(v_sz_968_, v___x_960_, v_a_966_);
v___x_970_ = lean_box(v___x_964_);
v___f_971_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_etaExpandCore___lam__0___boxed), 8, 2);
lean_closure_set(v___f_971_, 0, v___x_969_);
lean_closure_set(v___f_971_, 1, v___x_970_);
v___x_972_ = l_Lean_Compiler_LCNF_CompilerM_codeBind(v___x_964_, v_value_953_, v___f_971_, v_a_954_, v_a_955_, v_a_956_, v_a_957_);
if (lean_ptr_tag(v___x_972_) == 0)
{
lean_object* v_a_973_; lean_object* v___x_975_; uint8_t v_isShared_976_; uint8_t v_isSharedCheck_981_; 
v_a_973_ = lean_ctor_get(v___x_972_, 0);
v_isSharedCheck_981_ = !lean_is_exclusive(v___x_972_);
if (v_isSharedCheck_981_ == 0)
{
v___x_975_ = v___x_972_;
v_isShared_976_ = v_isSharedCheck_981_;
goto v_resetjp_974_;
}
else
{
lean_inc(v_a_973_);
lean_dec(v___x_972_);
v___x_975_ = lean_box(0);
v_isShared_976_ = v_isSharedCheck_981_;
goto v_resetjp_974_;
}
v_resetjp_974_:
{
lean_object* v___x_977_; lean_object* v___x_979_; 
v___x_977_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_977_, 0, v___x_967_);
lean_ctor_set(v___x_977_, 1, v_a_973_);
if (v_isShared_976_ == 0)
{
lean_ctor_set(v___x_975_, 0, v___x_977_);
v___x_979_ = v___x_975_;
goto v_reusejp_978_;
}
else
{
lean_object* v_reuseFailAlloc_980_; 
v_reuseFailAlloc_980_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_980_, 0, v___x_977_);
v___x_979_ = v_reuseFailAlloc_980_;
goto v_reusejp_978_;
}
v_reusejp_978_:
{
return v___x_979_;
}
}
}
else
{
lean_object* v_a_982_; lean_object* v___x_984_; uint8_t v_isShared_985_; uint8_t v_isSharedCheck_989_; 
lean_dec_ref(v___x_967_);
v_a_982_ = lean_ctor_get(v___x_972_, 0);
v_isSharedCheck_989_ = !lean_is_exclusive(v___x_972_);
if (v_isSharedCheck_989_ == 0)
{
v___x_984_ = v___x_972_;
v_isShared_985_ = v_isSharedCheck_989_;
goto v_resetjp_983_;
}
else
{
lean_inc(v_a_982_);
lean_dec(v___x_972_);
v___x_984_ = lean_box(0);
v_isShared_985_ = v_isSharedCheck_989_;
goto v_resetjp_983_;
}
v_resetjp_983_:
{
lean_object* v___x_987_; 
if (v_isShared_985_ == 0)
{
v___x_987_ = v___x_984_;
goto v_reusejp_986_;
}
else
{
lean_object* v_reuseFailAlloc_988_; 
v_reuseFailAlloc_988_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_988_, 0, v_a_982_);
v___x_987_ = v_reuseFailAlloc_988_;
goto v_reusejp_986_;
}
v_reusejp_986_:
{
return v___x_987_;
}
}
}
}
else
{
lean_object* v_a_990_; lean_object* v___x_992_; uint8_t v_isShared_993_; uint8_t v_isSharedCheck_997_; 
lean_dec_ref(v_value_953_);
lean_dec_ref(v_params_952_);
v_a_990_ = lean_ctor_get(v___x_965_, 0);
v_isSharedCheck_997_ = !lean_is_exclusive(v___x_965_);
if (v_isSharedCheck_997_ == 0)
{
v___x_992_ = v___x_965_;
v_isShared_993_ = v_isSharedCheck_997_;
goto v_resetjp_991_;
}
else
{
lean_inc(v_a_990_);
lean_dec(v___x_965_);
v___x_992_ = lean_box(0);
v_isShared_993_ = v_isSharedCheck_997_;
goto v_resetjp_991_;
}
v_resetjp_991_:
{
lean_object* v___x_995_; 
if (v_isShared_993_ == 0)
{
v___x_995_ = v___x_992_;
goto v_reusejp_994_;
}
else
{
lean_object* v_reuseFailAlloc_996_; 
v_reuseFailAlloc_996_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_996_, 0, v_a_990_);
v___x_995_ = v_reuseFailAlloc_996_;
goto v_reusejp_994_;
}
v_reusejp_994_:
{
return v___x_995_;
}
}
}
}
else
{
lean_object* v_a_998_; lean_object* v___x_1000_; uint8_t v_isShared_1001_; uint8_t v_isSharedCheck_1005_; 
lean_dec_ref(v_value_953_);
lean_dec_ref(v_params_952_);
v_a_998_ = lean_ctor_get(v___x_962_, 0);
v_isSharedCheck_1005_ = !lean_is_exclusive(v___x_962_);
if (v_isSharedCheck_1005_ == 0)
{
v___x_1000_ = v___x_962_;
v_isShared_1001_ = v_isSharedCheck_1005_;
goto v_resetjp_999_;
}
else
{
lean_inc(v_a_998_);
lean_dec(v___x_962_);
v___x_1000_ = lean_box(0);
v_isShared_1001_ = v_isSharedCheck_1005_;
goto v_resetjp_999_;
}
v_resetjp_999_:
{
lean_object* v___x_1003_; 
if (v_isShared_1001_ == 0)
{
v___x_1003_ = v___x_1000_;
goto v_reusejp_1002_;
}
else
{
lean_object* v_reuseFailAlloc_1004_; 
v_reuseFailAlloc_1004_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1004_, 0, v_a_998_);
v___x_1003_ = v_reuseFailAlloc_1004_;
goto v_reusejp_1002_;
}
v_reusejp_1002_:
{
return v___x_1003_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_etaExpandCore___boxed(lean_object* v_type_1006_, lean_object* v_params_1007_, lean_object* v_value_1008_, lean_object* v_a_1009_, lean_object* v_a_1010_, lean_object* v_a_1011_, lean_object* v_a_1012_, lean_object* v_a_1013_){
_start:
{
lean_object* v_res_1014_; 
v_res_1014_ = l_Lean_Compiler_LCNF_etaExpandCore(v_type_1006_, v_params_1007_, v_value_1008_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_);
lean_dec(v_a_1012_);
lean_dec_ref(v_a_1011_);
lean_dec(v_a_1010_);
lean_dec_ref(v_a_1009_);
return v_res_1014_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_etaExpandCore_x3f(lean_object* v_type_1015_, lean_object* v_params_1016_, lean_object* v_value_1017_, lean_object* v_a_1018_, lean_object* v_a_1019_, lean_object* v_a_1020_, lean_object* v_a_1021_){
_start:
{
uint8_t v___x_1023_; 
v___x_1023_ = l_Lean_Compiler_LCNF_isEtaExpandCandidateCore(v_type_1015_, v_params_1016_);
if (v___x_1023_ == 0)
{
lean_object* v___x_1024_; lean_object* v___x_1025_; 
lean_dec_ref(v_value_1017_);
lean_dec_ref(v_params_1016_);
lean_dec_ref(v_type_1015_);
v___x_1024_ = lean_box(0);
v___x_1025_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1025_, 0, v___x_1024_);
return v___x_1025_;
}
else
{
lean_object* v___x_1026_; 
v___x_1026_ = l_Lean_Compiler_LCNF_etaExpandCore(v_type_1015_, v_params_1016_, v_value_1017_, v_a_1018_, v_a_1019_, v_a_1020_, v_a_1021_);
if (lean_ptr_tag(v___x_1026_) == 0)
{
lean_object* v_a_1027_; lean_object* v___x_1029_; uint8_t v_isShared_1030_; uint8_t v_isSharedCheck_1035_; 
v_a_1027_ = lean_ctor_get(v___x_1026_, 0);
v_isSharedCheck_1035_ = !lean_is_exclusive(v___x_1026_);
if (v_isSharedCheck_1035_ == 0)
{
v___x_1029_ = v___x_1026_;
v_isShared_1030_ = v_isSharedCheck_1035_;
goto v_resetjp_1028_;
}
else
{
lean_inc(v_a_1027_);
lean_dec(v___x_1026_);
v___x_1029_ = lean_box(0);
v_isShared_1030_ = v_isSharedCheck_1035_;
goto v_resetjp_1028_;
}
v_resetjp_1028_:
{
lean_object* v___x_1031_; lean_object* v___x_1033_; 
v___x_1031_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1031_, 0, v_a_1027_);
if (v_isShared_1030_ == 0)
{
lean_ctor_set(v___x_1029_, 0, v___x_1031_);
v___x_1033_ = v___x_1029_;
goto v_reusejp_1032_;
}
else
{
lean_object* v_reuseFailAlloc_1034_; 
v_reuseFailAlloc_1034_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1034_, 0, v___x_1031_);
v___x_1033_ = v_reuseFailAlloc_1034_;
goto v_reusejp_1032_;
}
v_reusejp_1032_:
{
return v___x_1033_;
}
}
}
else
{
lean_object* v_a_1036_; lean_object* v___x_1038_; uint8_t v_isShared_1039_; uint8_t v_isSharedCheck_1043_; 
v_a_1036_ = lean_ctor_get(v___x_1026_, 0);
v_isSharedCheck_1043_ = !lean_is_exclusive(v___x_1026_);
if (v_isSharedCheck_1043_ == 0)
{
v___x_1038_ = v___x_1026_;
v_isShared_1039_ = v_isSharedCheck_1043_;
goto v_resetjp_1037_;
}
else
{
lean_inc(v_a_1036_);
lean_dec(v___x_1026_);
v___x_1038_ = lean_box(0);
v_isShared_1039_ = v_isSharedCheck_1043_;
goto v_resetjp_1037_;
}
v_resetjp_1037_:
{
lean_object* v___x_1041_; 
if (v_isShared_1039_ == 0)
{
v___x_1041_ = v___x_1038_;
goto v_reusejp_1040_;
}
else
{
lean_object* v_reuseFailAlloc_1042_; 
v_reuseFailAlloc_1042_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1042_, 0, v_a_1036_);
v___x_1041_ = v_reuseFailAlloc_1042_;
goto v_reusejp_1040_;
}
v_reusejp_1040_:
{
return v___x_1041_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_etaExpandCore_x3f___boxed(lean_object* v_type_1044_, lean_object* v_params_1045_, lean_object* v_value_1046_, lean_object* v_a_1047_, lean_object* v_a_1048_, lean_object* v_a_1049_, lean_object* v_a_1050_, lean_object* v_a_1051_){
_start:
{
lean_object* v_res_1052_; 
v_res_1052_ = l_Lean_Compiler_LCNF_etaExpandCore_x3f(v_type_1044_, v_params_1045_, v_value_1046_, v_a_1047_, v_a_1048_, v_a_1049_, v_a_1050_);
lean_dec(v_a_1050_);
lean_dec_ref(v_a_1049_);
lean_dec(v_a_1048_);
lean_dec_ref(v_a_1047_);
return v_res_1052_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_etaExpand(lean_object* v_decl_1053_, lean_object* v_a_1054_, lean_object* v_a_1055_, lean_object* v_a_1056_, lean_object* v_a_1057_){
_start:
{
lean_object* v_params_1059_; lean_object* v_type_1060_; lean_object* v_value_1061_; uint8_t v___x_1062_; lean_object* v___x_1063_; 
v_params_1059_ = lean_ctor_get(v_decl_1053_, 2);
v_type_1060_ = lean_ctor_get(v_decl_1053_, 3);
v_value_1061_ = lean_ctor_get(v_decl_1053_, 4);
v___x_1062_ = 0;
lean_inc_ref(v_value_1061_);
lean_inc_ref(v_params_1059_);
lean_inc_ref(v_type_1060_);
v___x_1063_ = l_Lean_Compiler_LCNF_etaExpandCore_x3f(v_type_1060_, v_params_1059_, v_value_1061_, v_a_1054_, v_a_1055_, v_a_1056_, v_a_1057_);
if (lean_ptr_tag(v___x_1063_) == 0)
{
lean_object* v_a_1064_; lean_object* v___x_1066_; uint8_t v_isShared_1067_; uint8_t v_isSharedCheck_1075_; 
v_a_1064_ = lean_ctor_get(v___x_1063_, 0);
v_isSharedCheck_1075_ = !lean_is_exclusive(v___x_1063_);
if (v_isSharedCheck_1075_ == 0)
{
v___x_1066_ = v___x_1063_;
v_isShared_1067_ = v_isSharedCheck_1075_;
goto v_resetjp_1065_;
}
else
{
lean_inc(v_a_1064_);
lean_dec(v___x_1063_);
v___x_1066_ = lean_box(0);
v_isShared_1067_ = v_isSharedCheck_1075_;
goto v_resetjp_1065_;
}
v_resetjp_1065_:
{
if (lean_obj_tag(v_a_1064_) == 1)
{
lean_object* v_val_1068_; lean_object* v_fst_1069_; lean_object* v_snd_1070_; lean_object* v___x_1071_; 
lean_inc_ref(v_type_1060_);
lean_del_object(v___x_1066_);
v_val_1068_ = lean_ctor_get(v_a_1064_, 0);
lean_inc(v_val_1068_);
lean_dec_ref_known(v_a_1064_, 1);
v_fst_1069_ = lean_ctor_get(v_val_1068_, 0);
lean_inc(v_fst_1069_);
v_snd_1070_ = lean_ctor_get(v_val_1068_, 1);
lean_inc(v_snd_1070_);
lean_dec(v_val_1068_);
v___x_1071_ = l___private_Lean_Compiler_LCNF_CompilerM_0__Lean_Compiler_LCNF_updateFunDeclImp___redArg(v___x_1062_, v_decl_1053_, v_type_1060_, v_fst_1069_, v_snd_1070_, v_a_1055_);
return v___x_1071_;
}
else
{
lean_object* v___x_1073_; 
lean_dec(v_a_1064_);
if (v_isShared_1067_ == 0)
{
lean_ctor_set(v___x_1066_, 0, v_decl_1053_);
v___x_1073_ = v___x_1066_;
goto v_reusejp_1072_;
}
else
{
lean_object* v_reuseFailAlloc_1074_; 
v_reuseFailAlloc_1074_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1074_, 0, v_decl_1053_);
v___x_1073_ = v_reuseFailAlloc_1074_;
goto v_reusejp_1072_;
}
v_reusejp_1072_:
{
return v___x_1073_;
}
}
}
}
else
{
lean_object* v_a_1076_; lean_object* v___x_1078_; uint8_t v_isShared_1079_; uint8_t v_isSharedCheck_1083_; 
lean_dec_ref(v_decl_1053_);
v_a_1076_ = lean_ctor_get(v___x_1063_, 0);
v_isSharedCheck_1083_ = !lean_is_exclusive(v___x_1063_);
if (v_isSharedCheck_1083_ == 0)
{
v___x_1078_ = v___x_1063_;
v_isShared_1079_ = v_isSharedCheck_1083_;
goto v_resetjp_1077_;
}
else
{
lean_inc(v_a_1076_);
lean_dec(v___x_1063_);
v___x_1078_ = lean_box(0);
v_isShared_1079_ = v_isSharedCheck_1083_;
goto v_resetjp_1077_;
}
v_resetjp_1077_:
{
lean_object* v___x_1081_; 
if (v_isShared_1079_ == 0)
{
v___x_1081_ = v___x_1078_;
goto v_reusejp_1080_;
}
else
{
lean_object* v_reuseFailAlloc_1082_; 
v_reuseFailAlloc_1082_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1082_, 0, v_a_1076_);
v___x_1081_ = v_reuseFailAlloc_1082_;
goto v_reusejp_1080_;
}
v_reusejp_1080_:
{
return v___x_1081_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_FunDecl_etaExpand___boxed(lean_object* v_decl_1084_, lean_object* v_a_1085_, lean_object* v_a_1086_, lean_object* v_a_1087_, lean_object* v_a_1088_, lean_object* v_a_1089_){
_start:
{
lean_object* v_res_1090_; 
v_res_1090_ = l_Lean_Compiler_LCNF_FunDecl_etaExpand(v_decl_1084_, v_a_1085_, v_a_1086_, v_a_1087_, v_a_1088_);
lean_dec(v_a_1088_);
lean_dec_ref(v_a_1087_);
lean_dec(v_a_1086_);
lean_dec_ref(v_a_1085_);
return v_res_1090_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_etaExpand(lean_object* v_decl_1091_, lean_object* v_a_1092_, lean_object* v_a_1093_, lean_object* v_a_1094_, lean_object* v_a_1095_){
_start:
{
lean_object* v_value_1097_; 
v_value_1097_ = lean_ctor_get(v_decl_1091_, 1);
lean_inc_ref(v_value_1097_);
if (lean_ptr_tag(v_value_1097_) == 0)
{
lean_object* v_toSignature_1098_; uint8_t v_recursive_1099_; lean_object* v_inlineAttr_x3f_1100_; lean_object* v_code_1101_; lean_object* v___x_1103_; uint8_t v_isShared_1104_; uint8_t v_isSharedCheck_1153_; 
v_toSignature_1098_ = lean_ctor_get(v_decl_1091_, 0);
lean_inc_ref(v_toSignature_1098_);
v_recursive_1099_ = lean_ctor_get_uint8(v_decl_1091_, sizeof(void*)*3);
v_inlineAttr_x3f_1100_ = lean_ctor_get(v_decl_1091_, 2);
v_code_1101_ = lean_ctor_get(v_value_1097_, 0);
v_isSharedCheck_1153_ = !lean_is_exclusive(v_value_1097_);
if (v_isSharedCheck_1153_ == 0)
{
v___x_1103_ = v_value_1097_;
v_isShared_1104_ = v_isSharedCheck_1153_;
goto v_resetjp_1102_;
}
else
{
lean_inc(v_code_1101_);
lean_dec(v_value_1097_);
v___x_1103_ = lean_box(0);
v_isShared_1104_ = v_isSharedCheck_1153_;
goto v_resetjp_1102_;
}
v_resetjp_1102_:
{
lean_object* v_name_1105_; lean_object* v_levelParams_1106_; lean_object* v_type_1107_; lean_object* v_params_1108_; uint8_t v_safe_1109_; lean_object* v___x_1111_; uint8_t v_isShared_1112_; uint8_t v_isSharedCheck_1152_; 
v_name_1105_ = lean_ctor_get(v_toSignature_1098_, 0);
v_levelParams_1106_ = lean_ctor_get(v_toSignature_1098_, 1);
v_type_1107_ = lean_ctor_get(v_toSignature_1098_, 2);
v_params_1108_ = lean_ctor_get(v_toSignature_1098_, 3);
v_safe_1109_ = lean_ctor_get_uint8(v_toSignature_1098_, sizeof(void*)*4);
v_isSharedCheck_1152_ = !lean_is_exclusive(v_toSignature_1098_);
if (v_isSharedCheck_1152_ == 0)
{
v___x_1111_ = v_toSignature_1098_;
v_isShared_1112_ = v_isSharedCheck_1152_;
goto v_resetjp_1110_;
}
else
{
lean_inc(v_params_1108_);
lean_inc(v_type_1107_);
lean_inc(v_levelParams_1106_);
lean_inc(v_name_1105_);
lean_dec(v_toSignature_1098_);
v___x_1111_ = lean_box(0);
v_isShared_1112_ = v_isSharedCheck_1152_;
goto v_resetjp_1110_;
}
v_resetjp_1110_:
{
lean_object* v___x_1113_; 
lean_inc_ref(v_type_1107_);
v___x_1113_ = l_Lean_Compiler_LCNF_etaExpandCore_x3f(v_type_1107_, v_params_1108_, v_code_1101_, v_a_1092_, v_a_1093_, v_a_1094_, v_a_1095_);
if (lean_ptr_tag(v___x_1113_) == 0)
{
lean_object* v_a_1114_; lean_object* v___x_1116_; uint8_t v_isShared_1117_; uint8_t v_isSharedCheck_1143_; 
v_a_1114_ = lean_ctor_get(v___x_1113_, 0);
v_isSharedCheck_1143_ = !lean_is_exclusive(v___x_1113_);
if (v_isSharedCheck_1143_ == 0)
{
v___x_1116_ = v___x_1113_;
v_isShared_1117_ = v_isSharedCheck_1143_;
goto v_resetjp_1115_;
}
else
{
lean_inc(v_a_1114_);
lean_dec(v___x_1113_);
v___x_1116_ = lean_box(0);
v_isShared_1117_ = v_isSharedCheck_1143_;
goto v_resetjp_1115_;
}
v_resetjp_1115_:
{
if (lean_obj_tag(v_a_1114_) == 1)
{
lean_object* v___x_1119_; uint8_t v_isShared_1120_; uint8_t v_isSharedCheck_1136_; 
lean_inc(v_inlineAttr_x3f_1100_);
v_isSharedCheck_1136_ = !lean_is_exclusive(v_decl_1091_);
if (v_isSharedCheck_1136_ == 0)
{
lean_object* v_unused_1137_; lean_object* v_unused_1138_; lean_object* v_unused_1139_; 
v_unused_1137_ = lean_ctor_get(v_decl_1091_, 2);
lean_dec(v_unused_1137_);
v_unused_1138_ = lean_ctor_get(v_decl_1091_, 1);
lean_dec(v_unused_1138_);
v_unused_1139_ = lean_ctor_get(v_decl_1091_, 0);
lean_dec(v_unused_1139_);
v___x_1119_ = v_decl_1091_;
v_isShared_1120_ = v_isSharedCheck_1136_;
goto v_resetjp_1118_;
}
else
{
lean_dec(v_decl_1091_);
v___x_1119_ = lean_box(0);
v_isShared_1120_ = v_isSharedCheck_1136_;
goto v_resetjp_1118_;
}
v_resetjp_1118_:
{
lean_object* v_val_1121_; lean_object* v_fst_1122_; lean_object* v_snd_1123_; lean_object* v___x_1125_; 
v_val_1121_ = lean_ctor_get(v_a_1114_, 0);
lean_inc(v_val_1121_);
lean_dec_ref_known(v_a_1114_, 1);
v_fst_1122_ = lean_ctor_get(v_val_1121_, 0);
lean_inc(v_fst_1122_);
v_snd_1123_ = lean_ctor_get(v_val_1121_, 1);
lean_inc(v_snd_1123_);
lean_dec(v_val_1121_);
if (v_isShared_1112_ == 0)
{
lean_ctor_set(v___x_1111_, 3, v_fst_1122_);
v___x_1125_ = v___x_1111_;
goto v_reusejp_1124_;
}
else
{
lean_object* v_reuseFailAlloc_1135_; 
v_reuseFailAlloc_1135_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1135_, 0, v_name_1105_);
lean_ctor_set(v_reuseFailAlloc_1135_, 1, v_levelParams_1106_);
lean_ctor_set(v_reuseFailAlloc_1135_, 2, v_type_1107_);
lean_ctor_set(v_reuseFailAlloc_1135_, 3, v_fst_1122_);
lean_ctor_set_uint8(v_reuseFailAlloc_1135_, sizeof(void*)*4, v_safe_1109_);
v___x_1125_ = v_reuseFailAlloc_1135_;
goto v_reusejp_1124_;
}
v_reusejp_1124_:
{
lean_object* v___x_1127_; 
if (v_isShared_1104_ == 0)
{
lean_ctor_set(v___x_1103_, 0, v_snd_1123_);
v___x_1127_ = v___x_1103_;
goto v_reusejp_1126_;
}
else
{
lean_object* v_reuseFailAlloc_1134_; 
v_reuseFailAlloc_1134_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1134_, 0, v_snd_1123_);
v___x_1127_ = v_reuseFailAlloc_1134_;
goto v_reusejp_1126_;
}
v_reusejp_1126_:
{
lean_object* v___x_1129_; 
if (v_isShared_1120_ == 0)
{
lean_ctor_set(v___x_1119_, 1, v___x_1127_);
lean_ctor_set(v___x_1119_, 0, v___x_1125_);
v___x_1129_ = v___x_1119_;
goto v_reusejp_1128_;
}
else
{
lean_object* v_reuseFailAlloc_1133_; 
v_reuseFailAlloc_1133_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1133_, 0, v___x_1125_);
lean_ctor_set(v_reuseFailAlloc_1133_, 1, v___x_1127_);
lean_ctor_set(v_reuseFailAlloc_1133_, 2, v_inlineAttr_x3f_1100_);
lean_ctor_set_uint8(v_reuseFailAlloc_1133_, sizeof(void*)*3, v_recursive_1099_);
v___x_1129_ = v_reuseFailAlloc_1133_;
goto v_reusejp_1128_;
}
v_reusejp_1128_:
{
lean_object* v___x_1131_; 
if (v_isShared_1117_ == 0)
{
lean_ctor_set(v___x_1116_, 0, v___x_1129_);
v___x_1131_ = v___x_1116_;
goto v_reusejp_1130_;
}
else
{
lean_object* v_reuseFailAlloc_1132_; 
v_reuseFailAlloc_1132_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1132_, 0, v___x_1129_);
v___x_1131_ = v_reuseFailAlloc_1132_;
goto v_reusejp_1130_;
}
v_reusejp_1130_:
{
return v___x_1131_;
}
}
}
}
}
}
else
{
lean_object* v___x_1141_; 
lean_dec(v_a_1114_);
lean_del_object(v___x_1111_);
lean_dec_ref(v_type_1107_);
lean_dec(v_levelParams_1106_);
lean_dec(v_name_1105_);
lean_del_object(v___x_1103_);
if (v_isShared_1117_ == 0)
{
lean_ctor_set(v___x_1116_, 0, v_decl_1091_);
v___x_1141_ = v___x_1116_;
goto v_reusejp_1140_;
}
else
{
lean_object* v_reuseFailAlloc_1142_; 
v_reuseFailAlloc_1142_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1142_, 0, v_decl_1091_);
v___x_1141_ = v_reuseFailAlloc_1142_;
goto v_reusejp_1140_;
}
v_reusejp_1140_:
{
return v___x_1141_;
}
}
}
}
else
{
lean_object* v_a_1144_; lean_object* v___x_1146_; uint8_t v_isShared_1147_; uint8_t v_isSharedCheck_1151_; 
lean_del_object(v___x_1111_);
lean_dec_ref(v_type_1107_);
lean_dec(v_levelParams_1106_);
lean_dec(v_name_1105_);
lean_del_object(v___x_1103_);
lean_dec_ref(v_decl_1091_);
v_a_1144_ = lean_ctor_get(v___x_1113_, 0);
v_isSharedCheck_1151_ = !lean_is_exclusive(v___x_1113_);
if (v_isSharedCheck_1151_ == 0)
{
v___x_1146_ = v___x_1113_;
v_isShared_1147_ = v_isSharedCheck_1151_;
goto v_resetjp_1145_;
}
else
{
lean_inc(v_a_1144_);
lean_dec(v___x_1113_);
v___x_1146_ = lean_box(0);
v_isShared_1147_ = v_isSharedCheck_1151_;
goto v_resetjp_1145_;
}
v_resetjp_1145_:
{
lean_object* v___x_1149_; 
if (v_isShared_1147_ == 0)
{
v___x_1149_ = v___x_1146_;
goto v_reusejp_1148_;
}
else
{
lean_object* v_reuseFailAlloc_1150_; 
v_reuseFailAlloc_1150_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1150_, 0, v_a_1144_);
v___x_1149_ = v_reuseFailAlloc_1150_;
goto v_reusejp_1148_;
}
v_reusejp_1148_:
{
return v___x_1149_;
}
}
}
}
}
}
else
{
lean_object* v___x_1154_; 
lean_dec_ref_known(v_value_1097_, 1);
v___x_1154_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1154_, 0, v_decl_1091_);
return v___x_1154_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Decl_etaExpand___boxed(lean_object* v_decl_1155_, lean_object* v_a_1156_, lean_object* v_a_1157_, lean_object* v_a_1158_, lean_object* v_a_1159_, lean_object* v_a_1160_){
_start:
{
lean_object* v_res_1161_; 
v_res_1161_ = l_Lean_Compiler_LCNF_Decl_etaExpand(v_decl_1155_, v_a_1156_, v_a_1157_, v_a_1158_, v_a_1159_);
lean_dec(v_a_1159_);
lean_dec_ref(v_a_1158_);
lean_dec(v_a_1157_);
lean_dec_ref(v_a_1156_);
return v_res_1161_;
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
