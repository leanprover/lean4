// Lean compiler output
// Module: Std.Data.Internal.List.Associative
// Imports: public import Init.Data.Option.Attach public import Init.Data.List.Perm public import Std.Data.Internal.List.Defs import all Std.Data.Internal.List.Defs public import Init.Data.Order.LemmasExtra public import Init.Data.Bool import Init.ByCases import Init.Data.List.Count import Init.Data.List.Erase import Init.Data.List.Find import Init.Data.List.MinMax import Init.Data.List.Pairwise import Init.Data.List.Sublist import Init.Data.Prod import Init.Omega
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
lean_object* l_Ord_opposite___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_List_min_x3f___redArg(lean_object*, lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t l_instBEqOption_beq___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_List_all___redArg(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_List_mapTR_loop___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_List_foldl___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getEntry_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getEntry_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getEntryD___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getEntryD___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getEntryD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getEntryD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_List_getEntry_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "Std.Data.Internal.List.Associative"};
static const lean_object* l_Std_Internal_List_getEntry_x21___redArg___closed__0 = (const lean_object*)&l_Std_Internal_List_getEntry_x21___redArg___closed__0_value;
static const lean_string_object l_Std_Internal_List_getEntry_x21___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Std.Internal.List.getEntry!"};
static const lean_object* l_Std_Internal_List_getEntry_x21___redArg___closed__1 = (const lean_object*)&l_Std_Internal_List_getEntry_x21___redArg___closed__1_value;
static const lean_string_object l_Std_Internal_List_getEntry_x21___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "key is not present in associative list"};
static const lean_object* l_Std_Internal_List_getEntry_x21___redArg___closed__2 = (const lean_object*)&l_Std_Internal_List_getEntry_x21___redArg___closed__2_value;
static lean_once_cell_t l_Std_Internal_List_getEntry_x21___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_List_getEntry_x21___redArg___closed__3;
LEAN_EXPORT lean_object* l_Std_Internal_List_getEntry_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getEntry_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getEntry_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getEntry_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getValue_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCast_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCast_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Internal_List_beqModel___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_beqModel___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Internal_List_beqModel___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_beqModel___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Internal_List_beqModel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_beqModel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Internal_List_Const_beqModel___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_Const_beqModel___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Internal_List_Const_beqModel___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_Const_beqModel___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Internal_List_Const_beqModel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_Const_beqModel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_Option_dmap___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_Option_dmap(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Internal_List_containsKey___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_containsKey___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Internal_List_containsKey(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_containsKey___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getEntry___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getEntry(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getValue___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCast___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCast(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCastD___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCastD___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCastD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCastD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_Internal_List_getValueCast_x21___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l_Std_Internal_List_getValueCast_x21___redArg___closed__0 = (const lean_object*)&l_Std_Internal_List_getValueCast_x21___redArg___closed__0_value;
static const lean_string_object l_Std_Internal_List_getValueCast_x21___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l_Std_Internal_List_getValueCast_x21___redArg___closed__1 = (const lean_object*)&l_Std_Internal_List_getValueCast_x21___redArg___closed__1_value;
static const lean_string_object l_Std_Internal_List_getValueCast_x21___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l_Std_Internal_List_getValueCast_x21___redArg___closed__2 = (const lean_object*)&l_Std_Internal_List_getValueCast_x21___redArg___closed__2_value;
static lean_once_cell_t l_Std_Internal_List_getValueCast_x21___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Internal_List_getValueCast_x21___redArg___closed__3;
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCast_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCast_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCast_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCast_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueD___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueD___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getValue_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getValue_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getValue_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getValue_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getKey_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getKey_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getKey___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getKey(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getKeyD___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getKeyD___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getKeyD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getKeyD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getKey_x21___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getKey_x21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getKey_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getKey_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_replaceEntry___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_replaceEntry(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_eraseKey___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_eraseKey(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_insertEntry___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_insertEntry(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_insertEntryIfNew___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_insertEntryIfNew(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_insertList___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_insertList(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_insertListIfNew___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_insertListIfNew(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_insertSmallerList___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_insertSmallerList(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_Prod_toSigma___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_Prod_toSigma(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Std_Internal_List_insertListConst___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Internal_List_Prod_toSigma, .m_arity = 3, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Std_Internal_List_insertListConst___redArg___closed__0 = (const lean_object*)&l_Std_Internal_List_insertListConst___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Internal_List_insertListConst___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_insertListConst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_insertListIfNewUnit___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_insertListIfNewUnit(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_alterKey___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_alterKey(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_Const_alterKey___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_Const_alterKey(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_modifyKey___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_modifyKey(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_Const_modifyKey___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_Const_modifyKey(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_eraseList___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_eraseList(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_leSigmaOfOrd___redArg();
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_leSigmaOfOrd___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_leSigmaOfOrd(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_leSigmaOfOrd___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_instDecidableLESigma__std___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_instDecidableLESigma__std___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_instDecidableLESigma__std(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_instDecidableLESigma__std___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_minSigmaOfOrd___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_minSigmaOfOrd___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_minSigmaOfOrd(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_minEntry_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_minEntry_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_minKey_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_minKey_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_minKey___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_minKey(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_minKey_x21___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_minKey_x21___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_minKey_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_minKey_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_minKeyD___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_minKeyD___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_minKeyD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_minKeyD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_maxKey_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_maxKey_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_maxKey___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_maxKey(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_maxKey_x21___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_maxKey_x21___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_maxKey_x21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_maxKey_x21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_maxKeyD___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_maxKeyD___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_maxKeyD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_maxKeyD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_interSmallerFn___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_interSmallerFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_interSmaller___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_interSmaller___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_interSmaller(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getEntry_x3f___redArg(lean_object* v_inst_1_, lean_object* v_a_2_, lean_object* v_x_3_){
_start:
{
if (lean_obj_tag(v_x_3_) == 0)
{
lean_object* v___x_4_; 
lean_dec(v_a_2_);
lean_dec_ref(v_inst_1_);
v___x_4_ = lean_box(0);
return v___x_4_;
}
else
{
lean_object* v_head_5_; lean_object* v_tail_6_; lean_object* v_fst_7_; lean_object* v___x_8_; uint8_t v___x_9_; 
v_head_5_ = lean_ctor_get(v_x_3_, 0);
lean_inc(v_head_5_);
v_tail_6_ = lean_ctor_get(v_x_3_, 1);
lean_inc(v_tail_6_);
lean_dec_ref_known(v_x_3_, 2);
v_fst_7_ = lean_ctor_get(v_head_5_, 0);
lean_inc_ref(v_inst_1_);
lean_inc(v_a_2_);
lean_inc(v_fst_7_);
v___x_8_ = lean_apply_2(v_inst_1_, v_fst_7_, v_a_2_);
v___x_9_ = lean_unbox(v___x_8_);
if (v___x_9_ == 0)
{
lean_dec(v_head_5_);
v_x_3_ = v_tail_6_;
goto _start;
}
else
{
lean_object* v___x_11_; 
lean_dec(v_tail_6_);
lean_dec(v_a_2_);
lean_dec_ref(v_inst_1_);
v___x_11_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_11_, 0, v_head_5_);
return v___x_11_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getEntry_x3f(lean_object* v_00_u03b1_12_, lean_object* v_00_u03b2_13_, lean_object* v_inst_14_, lean_object* v_a_15_, lean_object* v_x_16_){
_start:
{
lean_object* v___x_17_; 
v___x_17_ = l_Std_Internal_List_getEntry_x3f___redArg(v_inst_14_, v_a_15_, v_x_16_);
return v___x_17_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getEntryD___redArg(lean_object* v_inst_18_, lean_object* v_a_19_, lean_object* v_fallback_20_, lean_object* v_x_21_){
_start:
{
if (lean_obj_tag(v_x_21_) == 0)
{
lean_dec(v_a_19_);
lean_dec_ref(v_inst_18_);
lean_inc_ref(v_fallback_20_);
return v_fallback_20_;
}
else
{
lean_object* v_head_22_; lean_object* v_tail_23_; lean_object* v_fst_24_; lean_object* v___x_25_; uint8_t v___x_26_; 
v_head_22_ = lean_ctor_get(v_x_21_, 0);
lean_inc(v_head_22_);
v_tail_23_ = lean_ctor_get(v_x_21_, 1);
lean_inc(v_tail_23_);
lean_dec_ref_known(v_x_21_, 2);
v_fst_24_ = lean_ctor_get(v_head_22_, 0);
lean_inc_ref(v_inst_18_);
lean_inc(v_a_19_);
lean_inc(v_fst_24_);
v___x_25_ = lean_apply_2(v_inst_18_, v_fst_24_, v_a_19_);
v___x_26_ = lean_unbox(v___x_25_);
if (v___x_26_ == 0)
{
lean_dec(v_head_22_);
v_x_21_ = v_tail_23_;
goto _start;
}
else
{
lean_dec(v_tail_23_);
lean_dec(v_a_19_);
lean_dec_ref(v_inst_18_);
return v_head_22_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getEntryD___redArg___boxed(lean_object* v_inst_28_, lean_object* v_a_29_, lean_object* v_fallback_30_, lean_object* v_x_31_){
_start:
{
lean_object* v_res_32_; 
v_res_32_ = l_Std_Internal_List_getEntryD___redArg(v_inst_28_, v_a_29_, v_fallback_30_, v_x_31_);
lean_dec_ref(v_fallback_30_);
return v_res_32_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getEntryD(lean_object* v_00_u03b1_33_, lean_object* v_00_u03b2_34_, lean_object* v_inst_35_, lean_object* v_a_36_, lean_object* v_fallback_37_, lean_object* v_x_38_){
_start:
{
lean_object* v___x_39_; 
v___x_39_ = l_Std_Internal_List_getEntryD___redArg(v_inst_35_, v_a_36_, v_fallback_37_, v_x_38_);
return v___x_39_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getEntryD___boxed(lean_object* v_00_u03b1_40_, lean_object* v_00_u03b2_41_, lean_object* v_inst_42_, lean_object* v_a_43_, lean_object* v_fallback_44_, lean_object* v_x_45_){
_start:
{
lean_object* v_res_46_; 
v_res_46_ = l_Std_Internal_List_getEntryD(v_00_u03b1_40_, v_00_u03b2_41_, v_inst_42_, v_a_43_, v_fallback_44_, v_x_45_);
lean_dec_ref(v_fallback_44_);
return v_res_46_;
}
}
static lean_object* _init_l_Std_Internal_List_getEntry_x21___redArg___closed__3(void){
_start:
{
lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; 
v___x_50_ = ((lean_object*)(l_Std_Internal_List_getEntry_x21___redArg___closed__2));
v___x_51_ = lean_unsigned_to_nat(10u);
v___x_52_ = lean_unsigned_to_nat(67u);
v___x_53_ = ((lean_object*)(l_Std_Internal_List_getEntry_x21___redArg___closed__1));
v___x_54_ = ((lean_object*)(l_Std_Internal_List_getEntry_x21___redArg___closed__0));
v___x_55_ = l_mkPanicMessageWithDecl(v___x_54_, v___x_53_, v___x_52_, v___x_51_, v___x_50_);
return v___x_55_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getEntry_x21___redArg(lean_object* v_inst_56_, lean_object* v_a_57_, lean_object* v_inst_58_, lean_object* v_x_59_){
_start:
{
if (lean_obj_tag(v_x_59_) == 0)
{
lean_object* v___x_60_; lean_object* v___x_61_; 
lean_dec(v_a_57_);
lean_dec_ref(v_inst_56_);
v___x_60_ = lean_obj_once(&l_Std_Internal_List_getEntry_x21___redArg___closed__3, &l_Std_Internal_List_getEntry_x21___redArg___closed__3_once, _init_l_Std_Internal_List_getEntry_x21___redArg___closed__3);
v___x_61_ = l_panic___redArg(v_inst_58_, v___x_60_);
return v___x_61_;
}
else
{
lean_object* v_head_62_; lean_object* v_tail_63_; lean_object* v_fst_64_; lean_object* v___x_65_; uint8_t v___x_66_; 
v_head_62_ = lean_ctor_get(v_x_59_, 0);
lean_inc(v_head_62_);
v_tail_63_ = lean_ctor_get(v_x_59_, 1);
lean_inc(v_tail_63_);
lean_dec_ref_known(v_x_59_, 2);
v_fst_64_ = lean_ctor_get(v_head_62_, 0);
lean_inc_ref(v_inst_56_);
lean_inc(v_a_57_);
lean_inc(v_fst_64_);
v___x_65_ = lean_apply_2(v_inst_56_, v_fst_64_, v_a_57_);
v___x_66_ = lean_unbox(v___x_65_);
if (v___x_66_ == 0)
{
lean_dec(v_head_62_);
v_x_59_ = v_tail_63_;
goto _start;
}
else
{
lean_dec(v_tail_63_);
lean_dec(v_a_57_);
lean_dec_ref(v_inst_56_);
return v_head_62_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getEntry_x21___redArg___boxed(lean_object* v_inst_68_, lean_object* v_a_69_, lean_object* v_inst_70_, lean_object* v_x_71_){
_start:
{
lean_object* v_res_72_; 
v_res_72_ = l_Std_Internal_List_getEntry_x21___redArg(v_inst_68_, v_a_69_, v_inst_70_, v_x_71_);
lean_dec_ref(v_inst_70_);
return v_res_72_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getEntry_x21(lean_object* v_00_u03b1_73_, lean_object* v_00_u03b2_74_, lean_object* v_inst_75_, lean_object* v_a_76_, lean_object* v_inst_77_, lean_object* v_x_78_){
_start:
{
lean_object* v___x_79_; 
v___x_79_ = l_Std_Internal_List_getEntry_x21___redArg(v_inst_75_, v_a_76_, v_inst_77_, v_x_78_);
return v___x_79_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getEntry_x21___boxed(lean_object* v_00_u03b1_80_, lean_object* v_00_u03b2_81_, lean_object* v_inst_82_, lean_object* v_a_83_, lean_object* v_inst_84_, lean_object* v_x_85_){
_start:
{
lean_object* v_res_86_; 
v_res_86_ = l_Std_Internal_List_getEntry_x21(v_00_u03b1_80_, v_00_u03b2_81_, v_inst_82_, v_a_83_, v_inst_84_, v_x_85_);
lean_dec_ref(v_inst_84_);
return v_res_86_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValue_x3f___redArg(lean_object* v_inst_87_, lean_object* v_a_88_, lean_object* v_x_89_){
_start:
{
if (lean_obj_tag(v_x_89_) == 0)
{
lean_object* v___x_90_; 
lean_dec(v_a_88_);
lean_dec_ref(v_inst_87_);
v___x_90_ = lean_box(0);
return v___x_90_;
}
else
{
lean_object* v_head_91_; lean_object* v_tail_92_; lean_object* v_fst_93_; lean_object* v_snd_94_; lean_object* v___x_95_; uint8_t v___x_96_; 
v_head_91_ = lean_ctor_get(v_x_89_, 0);
lean_inc(v_head_91_);
v_tail_92_ = lean_ctor_get(v_x_89_, 1);
lean_inc(v_tail_92_);
lean_dec_ref_known(v_x_89_, 2);
v_fst_93_ = lean_ctor_get(v_head_91_, 0);
lean_inc(v_fst_93_);
v_snd_94_ = lean_ctor_get(v_head_91_, 1);
lean_inc(v_snd_94_);
lean_dec(v_head_91_);
lean_inc_ref(v_inst_87_);
lean_inc(v_a_88_);
v___x_95_ = lean_apply_2(v_inst_87_, v_fst_93_, v_a_88_);
v___x_96_ = lean_unbox(v___x_95_);
if (v___x_96_ == 0)
{
lean_dec(v_snd_94_);
v_x_89_ = v_tail_92_;
goto _start;
}
else
{
lean_object* v___x_98_; 
lean_dec(v_tail_92_);
lean_dec(v_a_88_);
lean_dec_ref(v_inst_87_);
v___x_98_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_98_, 0, v_snd_94_);
return v___x_98_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValue_x3f(lean_object* v_00_u03b1_99_, lean_object* v_00_u03b2_100_, lean_object* v_inst_101_, lean_object* v_a_102_, lean_object* v_x_103_){
_start:
{
lean_object* v___x_104_; 
v___x_104_ = l_Std_Internal_List_getValue_x3f___redArg(v_inst_101_, v_a_102_, v_x_103_);
return v___x_104_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCast_x3f___redArg(lean_object* v_inst_105_, lean_object* v_a_106_, lean_object* v_x_107_){
_start:
{
if (lean_obj_tag(v_x_107_) == 0)
{
lean_object* v___x_108_; 
lean_dec(v_a_106_);
lean_dec_ref(v_inst_105_);
v___x_108_ = lean_box(0);
return v___x_108_;
}
else
{
lean_object* v_head_109_; lean_object* v_tail_110_; lean_object* v_fst_111_; lean_object* v_snd_112_; lean_object* v___x_113_; uint8_t v___x_114_; 
v_head_109_ = lean_ctor_get(v_x_107_, 0);
lean_inc(v_head_109_);
v_tail_110_ = lean_ctor_get(v_x_107_, 1);
lean_inc(v_tail_110_);
lean_dec_ref_known(v_x_107_, 2);
v_fst_111_ = lean_ctor_get(v_head_109_, 0);
lean_inc(v_fst_111_);
v_snd_112_ = lean_ctor_get(v_head_109_, 1);
lean_inc(v_snd_112_);
lean_dec(v_head_109_);
lean_inc_ref(v_inst_105_);
lean_inc(v_a_106_);
v___x_113_ = lean_apply_2(v_inst_105_, v_fst_111_, v_a_106_);
v___x_114_ = lean_unbox(v___x_113_);
if (v___x_114_ == 0)
{
lean_dec(v_snd_112_);
v_x_107_ = v_tail_110_;
goto _start;
}
else
{
lean_object* v___x_116_; 
lean_dec(v_tail_110_);
lean_dec(v_a_106_);
lean_dec_ref(v_inst_105_);
v___x_116_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_116_, 0, v_snd_112_);
return v___x_116_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCast_x3f(lean_object* v_00_u03b1_117_, lean_object* v_00_u03b2_118_, lean_object* v_inst_119_, lean_object* v_inst_120_, lean_object* v_a_121_, lean_object* v_x_122_){
_start:
{
lean_object* v___x_123_; 
v___x_123_ = l_Std_Internal_List_getValueCast_x3f___redArg(v_inst_119_, v_a_121_, v_x_122_);
return v___x_123_;
}
}
LEAN_EXPORT uint8_t l_Std_Internal_List_beqModel___redArg___lam__0(lean_object* v_inst_124_, lean_object* v_inst_125_, lean_object* v_l_u2082_126_, lean_object* v_x_127_){
_start:
{
lean_object* v_fst_128_; lean_object* v_snd_129_; lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_132_; uint8_t v___x_133_; 
v_fst_128_ = lean_ctor_get(v_x_127_, 0);
lean_inc_n(v_fst_128_, 2);
v_snd_129_ = lean_ctor_get(v_x_127_, 1);
lean_inc(v_snd_129_);
lean_dec_ref(v_x_127_);
v___x_130_ = lean_apply_1(v_inst_124_, v_fst_128_);
v___x_131_ = l_Std_Internal_List_getValueCast_x3f___redArg(v_inst_125_, v_fst_128_, v_l_u2082_126_);
v___x_132_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_132_, 0, v_snd_129_);
v___x_133_ = l_instBEqOption_beq___redArg(v___x_130_, v___x_131_, v___x_132_);
return v___x_133_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_beqModel___redArg___lam__0___boxed(lean_object* v_inst_134_, lean_object* v_inst_135_, lean_object* v_l_u2082_136_, lean_object* v_x_137_){
_start:
{
uint8_t v_res_138_; lean_object* v_r_139_; 
v_res_138_ = l_Std_Internal_List_beqModel___redArg___lam__0(v_inst_134_, v_inst_135_, v_l_u2082_136_, v_x_137_);
v_r_139_ = lean_box(v_res_138_);
return v_r_139_;
}
}
LEAN_EXPORT uint8_t l_Std_Internal_List_beqModel___redArg(lean_object* v_inst_140_, lean_object* v_inst_141_, lean_object* v_l_u2081_142_, lean_object* v_l_u2082_143_){
_start:
{
lean_object* v___x_144_; lean_object* v___x_145_; uint8_t v___x_146_; 
v___x_144_ = l_List_lengthTR___redArg(v_l_u2081_142_);
v___x_145_ = l_List_lengthTR___redArg(v_l_u2082_143_);
v___x_146_ = lean_nat_dec_eq(v___x_144_, v___x_145_);
lean_dec(v___x_145_);
lean_dec(v___x_144_);
if (v___x_146_ == 0)
{
lean_dec(v_l_u2082_143_);
lean_dec(v_l_u2081_142_);
lean_dec_ref(v_inst_141_);
lean_dec_ref(v_inst_140_);
return v___x_146_;
}
else
{
lean_object* v___f_147_; uint8_t v___x_148_; 
v___f_147_ = lean_alloc_closure((void*)(l_Std_Internal_List_beqModel___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_147_, 0, v_inst_141_);
lean_closure_set(v___f_147_, 1, v_inst_140_);
lean_closure_set(v___f_147_, 2, v_l_u2082_143_);
v___x_148_ = l_List_all___redArg(v_l_u2081_142_, v___f_147_);
return v___x_148_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_beqModel___redArg___boxed(lean_object* v_inst_149_, lean_object* v_inst_150_, lean_object* v_l_u2081_151_, lean_object* v_l_u2082_152_){
_start:
{
uint8_t v_res_153_; lean_object* v_r_154_; 
v_res_153_ = l_Std_Internal_List_beqModel___redArg(v_inst_149_, v_inst_150_, v_l_u2081_151_, v_l_u2082_152_);
v_r_154_ = lean_box(v_res_153_);
return v_r_154_;
}
}
LEAN_EXPORT uint8_t l_Std_Internal_List_beqModel(lean_object* v_00_u03b1_155_, lean_object* v_00_u03b2_156_, lean_object* v_inst_157_, lean_object* v_inst_158_, lean_object* v_inst_159_, lean_object* v_l_u2081_160_, lean_object* v_l_u2082_161_){
_start:
{
uint8_t v___x_162_; 
v___x_162_ = l_Std_Internal_List_beqModel___redArg(v_inst_157_, v_inst_159_, v_l_u2081_160_, v_l_u2082_161_);
return v___x_162_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_beqModel___boxed(lean_object* v_00_u03b1_163_, lean_object* v_00_u03b2_164_, lean_object* v_inst_165_, lean_object* v_inst_166_, lean_object* v_inst_167_, lean_object* v_l_u2081_168_, lean_object* v_l_u2082_169_){
_start:
{
uint8_t v_res_170_; lean_object* v_r_171_; 
v_res_170_ = l_Std_Internal_List_beqModel(v_00_u03b1_163_, v_00_u03b2_164_, v_inst_165_, v_inst_166_, v_inst_167_, v_l_u2081_168_, v_l_u2082_169_);
v_r_171_ = lean_box(v_res_170_);
return v_r_171_;
}
}
LEAN_EXPORT uint8_t l_Std_Internal_List_Const_beqModel___redArg___lam__0(lean_object* v_inst_172_, lean_object* v_l_u2082_173_, lean_object* v_inst_174_, lean_object* v_x_175_){
_start:
{
lean_object* v_fst_176_; lean_object* v_snd_177_; lean_object* v___x_178_; lean_object* v___x_179_; uint8_t v___x_180_; 
v_fst_176_ = lean_ctor_get(v_x_175_, 0);
lean_inc(v_fst_176_);
v_snd_177_ = lean_ctor_get(v_x_175_, 1);
lean_inc(v_snd_177_);
lean_dec_ref(v_x_175_);
v___x_178_ = l_Std_Internal_List_getValue_x3f___redArg(v_inst_172_, v_fst_176_, v_l_u2082_173_);
v___x_179_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_179_, 0, v_snd_177_);
v___x_180_ = l_instBEqOption_beq___redArg(v_inst_174_, v___x_178_, v___x_179_);
return v___x_180_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_Const_beqModel___redArg___lam__0___boxed(lean_object* v_inst_181_, lean_object* v_l_u2082_182_, lean_object* v_inst_183_, lean_object* v_x_184_){
_start:
{
uint8_t v_res_185_; lean_object* v_r_186_; 
v_res_185_ = l_Std_Internal_List_Const_beqModel___redArg___lam__0(v_inst_181_, v_l_u2082_182_, v_inst_183_, v_x_184_);
v_r_186_ = lean_box(v_res_185_);
return v_r_186_;
}
}
LEAN_EXPORT uint8_t l_Std_Internal_List_Const_beqModel___redArg(lean_object* v_inst_187_, lean_object* v_inst_188_, lean_object* v_l_u2081_189_, lean_object* v_l_u2082_190_){
_start:
{
lean_object* v___x_191_; lean_object* v___x_192_; uint8_t v___x_193_; 
v___x_191_ = l_List_lengthTR___redArg(v_l_u2081_189_);
v___x_192_ = l_List_lengthTR___redArg(v_l_u2082_190_);
v___x_193_ = lean_nat_dec_eq(v___x_191_, v___x_192_);
lean_dec(v___x_192_);
lean_dec(v___x_191_);
if (v___x_193_ == 0)
{
lean_dec(v_l_u2082_190_);
lean_dec(v_l_u2081_189_);
lean_dec_ref(v_inst_188_);
lean_dec_ref(v_inst_187_);
return v___x_193_;
}
else
{
lean_object* v___f_194_; uint8_t v___x_195_; 
v___f_194_ = lean_alloc_closure((void*)(l_Std_Internal_List_Const_beqModel___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_194_, 0, v_inst_187_);
lean_closure_set(v___f_194_, 1, v_l_u2082_190_);
lean_closure_set(v___f_194_, 2, v_inst_188_);
v___x_195_ = l_List_all___redArg(v_l_u2081_189_, v___f_194_);
return v___x_195_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_Const_beqModel___redArg___boxed(lean_object* v_inst_196_, lean_object* v_inst_197_, lean_object* v_l_u2081_198_, lean_object* v_l_u2082_199_){
_start:
{
uint8_t v_res_200_; lean_object* v_r_201_; 
v_res_200_ = l_Std_Internal_List_Const_beqModel___redArg(v_inst_196_, v_inst_197_, v_l_u2081_198_, v_l_u2082_199_);
v_r_201_ = lean_box(v_res_200_);
return v_r_201_;
}
}
LEAN_EXPORT uint8_t l_Std_Internal_List_Const_beqModel(lean_object* v_00_u03b1_202_, lean_object* v_00_u03b2_203_, lean_object* v_inst_204_, lean_object* v_inst_205_, lean_object* v_l_u2081_206_, lean_object* v_l_u2082_207_){
_start:
{
uint8_t v___x_208_; 
v___x_208_ = l_Std_Internal_List_Const_beqModel___redArg(v_inst_204_, v_inst_205_, v_l_u2081_206_, v_l_u2082_207_);
return v___x_208_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_Const_beqModel___boxed(lean_object* v_00_u03b1_209_, lean_object* v_00_u03b2_210_, lean_object* v_inst_211_, lean_object* v_inst_212_, lean_object* v_l_u2081_213_, lean_object* v_l_u2082_214_){
_start:
{
uint8_t v_res_215_; lean_object* v_r_216_; 
v_res_215_ = l_Std_Internal_List_Const_beqModel(v_00_u03b1_209_, v_00_u03b2_210_, v_inst_211_, v_inst_212_, v_l_u2081_213_, v_l_u2082_214_);
v_r_216_ = lean_box(v_res_215_);
return v_r_216_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_Option_dmap___redArg(lean_object* v_x_217_, lean_object* v_x_218_){
_start:
{
if (lean_obj_tag(v_x_217_) == 0)
{
lean_object* v___x_219_; 
lean_dec(v_x_218_);
v___x_219_ = lean_box(0);
return v___x_219_;
}
else
{
lean_object* v_val_220_; lean_object* v___x_222_; uint8_t v_isShared_223_; uint8_t v_isSharedCheck_228_; 
v_val_220_ = lean_ctor_get(v_x_217_, 0);
v_isSharedCheck_228_ = !lean_is_exclusive(v_x_217_);
if (v_isSharedCheck_228_ == 0)
{
v___x_222_ = v_x_217_;
v_isShared_223_ = v_isSharedCheck_228_;
goto v_resetjp_221_;
}
else
{
lean_inc(v_val_220_);
lean_dec(v_x_217_);
v___x_222_ = lean_box(0);
v_isShared_223_ = v_isSharedCheck_228_;
goto v_resetjp_221_;
}
v_resetjp_221_:
{
lean_object* v___x_224_; lean_object* v___x_226_; 
v___x_224_ = lean_apply_2(v_x_218_, v_val_220_, lean_box(0));
if (v_isShared_223_ == 0)
{
lean_ctor_set(v___x_222_, 0, v___x_224_);
v___x_226_ = v___x_222_;
goto v_reusejp_225_;
}
else
{
lean_object* v_reuseFailAlloc_227_; 
v_reuseFailAlloc_227_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_227_, 0, v___x_224_);
v___x_226_ = v_reuseFailAlloc_227_;
goto v_reusejp_225_;
}
v_reusejp_225_:
{
return v___x_226_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_Option_dmap(lean_object* v_00_u03b1_229_, lean_object* v_00_u03b2_230_, lean_object* v_x_231_, lean_object* v_x_232_){
_start:
{
lean_object* v___x_233_; 
v___x_233_ = l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_Option_dmap___redArg(v_x_231_, v_x_232_);
return v___x_233_;
}
}
LEAN_EXPORT uint8_t l_Std_Internal_List_containsKey___redArg(lean_object* v_inst_234_, lean_object* v_a_235_, lean_object* v_x_236_){
_start:
{
if (lean_obj_tag(v_x_236_) == 0)
{
uint8_t v___x_237_; 
lean_dec(v_a_235_);
lean_dec_ref(v_inst_234_);
v___x_237_ = 0;
return v___x_237_;
}
else
{
lean_object* v_head_238_; lean_object* v_tail_239_; lean_object* v_fst_240_; lean_object* v___x_241_; uint8_t v___x_242_; 
v_head_238_ = lean_ctor_get(v_x_236_, 0);
lean_inc(v_head_238_);
v_tail_239_ = lean_ctor_get(v_x_236_, 1);
lean_inc(v_tail_239_);
lean_dec_ref_known(v_x_236_, 2);
v_fst_240_ = lean_ctor_get(v_head_238_, 0);
lean_inc(v_fst_240_);
lean_dec(v_head_238_);
lean_inc_ref(v_inst_234_);
lean_inc(v_a_235_);
v___x_241_ = lean_apply_2(v_inst_234_, v_fst_240_, v_a_235_);
v___x_242_ = lean_unbox(v___x_241_);
if (v___x_242_ == 0)
{
v_x_236_ = v_tail_239_;
goto _start;
}
else
{
uint8_t v___x_244_; 
lean_dec(v_tail_239_);
lean_dec(v_a_235_);
lean_dec_ref(v_inst_234_);
v___x_244_ = lean_unbox(v___x_241_);
return v___x_244_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_containsKey___redArg___boxed(lean_object* v_inst_245_, lean_object* v_a_246_, lean_object* v_x_247_){
_start:
{
uint8_t v_res_248_; lean_object* v_r_249_; 
v_res_248_ = l_Std_Internal_List_containsKey___redArg(v_inst_245_, v_a_246_, v_x_247_);
v_r_249_ = lean_box(v_res_248_);
return v_r_249_;
}
}
LEAN_EXPORT uint8_t l_Std_Internal_List_containsKey(lean_object* v_00_u03b1_250_, lean_object* v_00_u03b2_251_, lean_object* v_inst_252_, lean_object* v_a_253_, lean_object* v_x_254_){
_start:
{
uint8_t v___x_255_; 
v___x_255_ = l_Std_Internal_List_containsKey___redArg(v_inst_252_, v_a_253_, v_x_254_);
return v___x_255_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_containsKey___boxed(lean_object* v_00_u03b1_256_, lean_object* v_00_u03b2_257_, lean_object* v_inst_258_, lean_object* v_a_259_, lean_object* v_x_260_){
_start:
{
uint8_t v_res_261_; lean_object* v_r_262_; 
v_res_261_ = l_Std_Internal_List_containsKey(v_00_u03b1_256_, v_00_u03b2_257_, v_inst_258_, v_a_259_, v_x_260_);
v_r_262_ = lean_box(v_res_261_);
return v_r_262_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getEntry___redArg(lean_object* v_inst_263_, lean_object* v_a_264_, lean_object* v_l_265_){
_start:
{
lean_object* v___x_266_; lean_object* v_val_267_; 
v___x_266_ = l_Std_Internal_List_getEntry_x3f___redArg(v_inst_263_, v_a_264_, v_l_265_);
v_val_267_ = lean_ctor_get(v___x_266_, 0);
lean_inc(v_val_267_);
lean_dec(v___x_266_);
return v_val_267_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getEntry(lean_object* v_00_u03b1_268_, lean_object* v_00_u03b2_269_, lean_object* v_inst_270_, lean_object* v_a_271_, lean_object* v_l_272_, lean_object* v_h_273_){
_start:
{
lean_object* v___x_274_; 
v___x_274_ = l_Std_Internal_List_getEntry___redArg(v_inst_270_, v_a_271_, v_l_272_);
return v___x_274_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValue___redArg(lean_object* v_inst_275_, lean_object* v_a_276_, lean_object* v_l_277_){
_start:
{
lean_object* v___x_278_; lean_object* v_val_279_; 
v___x_278_ = l_Std_Internal_List_getValue_x3f___redArg(v_inst_275_, v_a_276_, v_l_277_);
v_val_279_ = lean_ctor_get(v___x_278_, 0);
lean_inc(v_val_279_);
lean_dec(v___x_278_);
return v_val_279_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValue(lean_object* v_00_u03b1_280_, lean_object* v_00_u03b2_281_, lean_object* v_inst_282_, lean_object* v_a_283_, lean_object* v_l_284_, lean_object* v_h_285_){
_start:
{
lean_object* v___x_286_; 
v___x_286_ = l_Std_Internal_List_getValue___redArg(v_inst_282_, v_a_283_, v_l_284_);
return v___x_286_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCast___redArg(lean_object* v_inst_287_, lean_object* v_a_288_, lean_object* v_l_289_){
_start:
{
lean_object* v___x_290_; lean_object* v_val_291_; 
v___x_290_ = l_Std_Internal_List_getValueCast_x3f___redArg(v_inst_287_, v_a_288_, v_l_289_);
v_val_291_ = lean_ctor_get(v___x_290_, 0);
lean_inc(v_val_291_);
lean_dec(v___x_290_);
return v_val_291_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCast(lean_object* v_00_u03b1_292_, lean_object* v_00_u03b2_293_, lean_object* v_inst_294_, lean_object* v_inst_295_, lean_object* v_a_296_, lean_object* v_l_297_, lean_object* v_h_298_){
_start:
{
lean_object* v___x_299_; 
v___x_299_ = l_Std_Internal_List_getValueCast___redArg(v_inst_294_, v_a_296_, v_l_297_);
return v___x_299_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCastD___redArg(lean_object* v_inst_300_, lean_object* v_a_301_, lean_object* v_l_302_, lean_object* v_fallback_303_){
_start:
{
lean_object* v___x_304_; 
v___x_304_ = l_Std_Internal_List_getValueCast_x3f___redArg(v_inst_300_, v_a_301_, v_l_302_);
if (lean_obj_tag(v___x_304_) == 0)
{
lean_inc(v_fallback_303_);
return v_fallback_303_;
}
else
{
lean_object* v_val_305_; 
v_val_305_ = lean_ctor_get(v___x_304_, 0);
lean_inc(v_val_305_);
lean_dec_ref_known(v___x_304_, 1);
return v_val_305_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCastD___redArg___boxed(lean_object* v_inst_306_, lean_object* v_a_307_, lean_object* v_l_308_, lean_object* v_fallback_309_){
_start:
{
lean_object* v_res_310_; 
v_res_310_ = l_Std_Internal_List_getValueCastD___redArg(v_inst_306_, v_a_307_, v_l_308_, v_fallback_309_);
lean_dec(v_fallback_309_);
return v_res_310_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCastD(lean_object* v_00_u03b1_311_, lean_object* v_00_u03b2_312_, lean_object* v_inst_313_, lean_object* v_inst_314_, lean_object* v_a_315_, lean_object* v_l_316_, lean_object* v_fallback_317_){
_start:
{
lean_object* v___x_318_; 
v___x_318_ = l_Std_Internal_List_getValueCastD___redArg(v_inst_313_, v_a_315_, v_l_316_, v_fallback_317_);
return v___x_318_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCastD___boxed(lean_object* v_00_u03b1_319_, lean_object* v_00_u03b2_320_, lean_object* v_inst_321_, lean_object* v_inst_322_, lean_object* v_a_323_, lean_object* v_l_324_, lean_object* v_fallback_325_){
_start:
{
lean_object* v_res_326_; 
v_res_326_ = l_Std_Internal_List_getValueCastD(v_00_u03b1_319_, v_00_u03b2_320_, v_inst_321_, v_inst_322_, v_a_323_, v_l_324_, v_fallback_325_);
lean_dec(v_fallback_325_);
return v_res_326_;
}
}
static lean_object* _init_l_Std_Internal_List_getValueCast_x21___redArg___closed__3(void){
_start:
{
lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; 
v___x_330_ = ((lean_object*)(l_Std_Internal_List_getValueCast_x21___redArg___closed__2));
v___x_331_ = lean_unsigned_to_nat(14u);
v___x_332_ = lean_unsigned_to_nat(22u);
v___x_333_ = ((lean_object*)(l_Std_Internal_List_getValueCast_x21___redArg___closed__1));
v___x_334_ = ((lean_object*)(l_Std_Internal_List_getValueCast_x21___redArg___closed__0));
v___x_335_ = l_mkPanicMessageWithDecl(v___x_334_, v___x_333_, v___x_332_, v___x_331_, v___x_330_);
return v___x_335_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCast_x21___redArg(lean_object* v_inst_336_, lean_object* v_a_337_, lean_object* v_inst_338_, lean_object* v_l_339_){
_start:
{
lean_object* v___x_340_; 
v___x_340_ = l_Std_Internal_List_getValueCast_x3f___redArg(v_inst_336_, v_a_337_, v_l_339_);
if (lean_obj_tag(v___x_340_) == 0)
{
lean_object* v___x_341_; lean_object* v___x_342_; 
v___x_341_ = lean_obj_once(&l_Std_Internal_List_getValueCast_x21___redArg___closed__3, &l_Std_Internal_List_getValueCast_x21___redArg___closed__3_once, _init_l_Std_Internal_List_getValueCast_x21___redArg___closed__3);
v___x_342_ = l_panic___redArg(v_inst_338_, v___x_341_);
return v___x_342_;
}
else
{
lean_object* v_val_343_; 
v_val_343_ = lean_ctor_get(v___x_340_, 0);
lean_inc(v_val_343_);
lean_dec_ref_known(v___x_340_, 1);
return v_val_343_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCast_x21___redArg___boxed(lean_object* v_inst_344_, lean_object* v_a_345_, lean_object* v_inst_346_, lean_object* v_l_347_){
_start:
{
lean_object* v_res_348_; 
v_res_348_ = l_Std_Internal_List_getValueCast_x21___redArg(v_inst_344_, v_a_345_, v_inst_346_, v_l_347_);
lean_dec(v_inst_346_);
return v_res_348_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCast_x21(lean_object* v_00_u03b1_349_, lean_object* v_00_u03b2_350_, lean_object* v_inst_351_, lean_object* v_inst_352_, lean_object* v_a_353_, lean_object* v_inst_354_, lean_object* v_l_355_){
_start:
{
lean_object* v___x_356_; 
v___x_356_ = l_Std_Internal_List_getValueCast_x21___redArg(v_inst_351_, v_a_353_, v_inst_354_, v_l_355_);
return v___x_356_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCast_x21___boxed(lean_object* v_00_u03b1_357_, lean_object* v_00_u03b2_358_, lean_object* v_inst_359_, lean_object* v_inst_360_, lean_object* v_a_361_, lean_object* v_inst_362_, lean_object* v_l_363_){
_start:
{
lean_object* v_res_364_; 
v_res_364_ = l_Std_Internal_List_getValueCast_x21(v_00_u03b1_357_, v_00_u03b2_358_, v_inst_359_, v_inst_360_, v_a_361_, v_inst_362_, v_l_363_);
lean_dec(v_inst_362_);
return v_res_364_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueD___redArg(lean_object* v_inst_365_, lean_object* v_a_366_, lean_object* v_l_367_, lean_object* v_fallback_368_){
_start:
{
lean_object* v___x_369_; 
v___x_369_ = l_Std_Internal_List_getValue_x3f___redArg(v_inst_365_, v_a_366_, v_l_367_);
if (lean_obj_tag(v___x_369_) == 0)
{
lean_inc(v_fallback_368_);
return v_fallback_368_;
}
else
{
lean_object* v_val_370_; 
v_val_370_ = lean_ctor_get(v___x_369_, 0);
lean_inc(v_val_370_);
lean_dec_ref_known(v___x_369_, 1);
return v_val_370_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueD___redArg___boxed(lean_object* v_inst_371_, lean_object* v_a_372_, lean_object* v_l_373_, lean_object* v_fallback_374_){
_start:
{
lean_object* v_res_375_; 
v_res_375_ = l_Std_Internal_List_getValueD___redArg(v_inst_371_, v_a_372_, v_l_373_, v_fallback_374_);
lean_dec(v_fallback_374_);
return v_res_375_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueD(lean_object* v_00_u03b1_376_, lean_object* v_00_u03b2_377_, lean_object* v_inst_378_, lean_object* v_a_379_, lean_object* v_l_380_, lean_object* v_fallback_381_){
_start:
{
lean_object* v___x_382_; 
v___x_382_ = l_Std_Internal_List_getValueD___redArg(v_inst_378_, v_a_379_, v_l_380_, v_fallback_381_);
return v___x_382_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueD___boxed(lean_object* v_00_u03b1_383_, lean_object* v_00_u03b2_384_, lean_object* v_inst_385_, lean_object* v_a_386_, lean_object* v_l_387_, lean_object* v_fallback_388_){
_start:
{
lean_object* v_res_389_; 
v_res_389_ = l_Std_Internal_List_getValueD(v_00_u03b1_383_, v_00_u03b2_384_, v_inst_385_, v_a_386_, v_l_387_, v_fallback_388_);
lean_dec(v_fallback_388_);
return v_res_389_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValue_x21___redArg(lean_object* v_inst_390_, lean_object* v_inst_391_, lean_object* v_a_392_, lean_object* v_l_393_){
_start:
{
lean_object* v___x_394_; 
v___x_394_ = l_Std_Internal_List_getValue_x3f___redArg(v_inst_390_, v_a_392_, v_l_393_);
if (lean_obj_tag(v___x_394_) == 0)
{
lean_object* v___x_395_; lean_object* v___x_396_; 
v___x_395_ = lean_obj_once(&l_Std_Internal_List_getValueCast_x21___redArg___closed__3, &l_Std_Internal_List_getValueCast_x21___redArg___closed__3_once, _init_l_Std_Internal_List_getValueCast_x21___redArg___closed__3);
v___x_396_ = l_panic___redArg(v_inst_391_, v___x_395_);
return v___x_396_;
}
else
{
lean_object* v_val_397_; 
v_val_397_ = lean_ctor_get(v___x_394_, 0);
lean_inc(v_val_397_);
lean_dec_ref_known(v___x_394_, 1);
return v_val_397_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValue_x21___redArg___boxed(lean_object* v_inst_398_, lean_object* v_inst_399_, lean_object* v_a_400_, lean_object* v_l_401_){
_start:
{
lean_object* v_res_402_; 
v_res_402_ = l_Std_Internal_List_getValue_x21___redArg(v_inst_398_, v_inst_399_, v_a_400_, v_l_401_);
lean_dec(v_inst_399_);
return v_res_402_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValue_x21(lean_object* v_00_u03b1_403_, lean_object* v_00_u03b2_404_, lean_object* v_inst_405_, lean_object* v_inst_406_, lean_object* v_a_407_, lean_object* v_l_408_){
_start:
{
lean_object* v___x_409_; 
v___x_409_ = l_Std_Internal_List_getValue_x21___redArg(v_inst_405_, v_inst_406_, v_a_407_, v_l_408_);
return v___x_409_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValue_x21___boxed(lean_object* v_00_u03b1_410_, lean_object* v_00_u03b2_411_, lean_object* v_inst_412_, lean_object* v_inst_413_, lean_object* v_a_414_, lean_object* v_l_415_){
_start:
{
lean_object* v_res_416_; 
v_res_416_ = l_Std_Internal_List_getValue_x21(v_00_u03b1_410_, v_00_u03b2_411_, v_inst_412_, v_inst_413_, v_a_414_, v_l_415_);
lean_dec(v_inst_413_);
return v_res_416_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getKey_x3f___redArg(lean_object* v_inst_417_, lean_object* v_a_418_, lean_object* v_x_419_){
_start:
{
if (lean_obj_tag(v_x_419_) == 0)
{
lean_object* v___x_420_; 
lean_dec(v_a_418_);
lean_dec_ref(v_inst_417_);
v___x_420_ = lean_box(0);
return v___x_420_;
}
else
{
lean_object* v_head_421_; lean_object* v_tail_422_; lean_object* v_fst_423_; lean_object* v___x_424_; uint8_t v___x_425_; 
v_head_421_ = lean_ctor_get(v_x_419_, 0);
lean_inc(v_head_421_);
v_tail_422_ = lean_ctor_get(v_x_419_, 1);
lean_inc(v_tail_422_);
lean_dec_ref_known(v_x_419_, 2);
v_fst_423_ = lean_ctor_get(v_head_421_, 0);
lean_inc_n(v_fst_423_, 2);
lean_dec(v_head_421_);
lean_inc_ref(v_inst_417_);
lean_inc(v_a_418_);
v___x_424_ = lean_apply_2(v_inst_417_, v_fst_423_, v_a_418_);
v___x_425_ = lean_unbox(v___x_424_);
if (v___x_425_ == 0)
{
lean_dec(v_fst_423_);
v_x_419_ = v_tail_422_;
goto _start;
}
else
{
lean_object* v___x_427_; 
lean_dec(v_tail_422_);
lean_dec(v_a_418_);
lean_dec_ref(v_inst_417_);
v___x_427_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_427_, 0, v_fst_423_);
return v___x_427_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getKey_x3f(lean_object* v_00_u03b1_428_, lean_object* v_00_u03b2_429_, lean_object* v_inst_430_, lean_object* v_a_431_, lean_object* v_x_432_){
_start:
{
lean_object* v___x_433_; 
v___x_433_ = l_Std_Internal_List_getKey_x3f___redArg(v_inst_430_, v_a_431_, v_x_432_);
return v___x_433_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getKey___redArg(lean_object* v_inst_434_, lean_object* v_a_435_, lean_object* v_l_436_){
_start:
{
lean_object* v___x_437_; lean_object* v_val_438_; 
v___x_437_ = l_Std_Internal_List_getKey_x3f___redArg(v_inst_434_, v_a_435_, v_l_436_);
v_val_438_ = lean_ctor_get(v___x_437_, 0);
lean_inc(v_val_438_);
lean_dec(v___x_437_);
return v_val_438_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getKey(lean_object* v_00_u03b1_439_, lean_object* v_00_u03b2_440_, lean_object* v_inst_441_, lean_object* v_a_442_, lean_object* v_l_443_, lean_object* v_h_444_){
_start:
{
lean_object* v___x_445_; 
v___x_445_ = l_Std_Internal_List_getKey___redArg(v_inst_441_, v_a_442_, v_l_443_);
return v___x_445_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getKeyD___redArg(lean_object* v_inst_446_, lean_object* v_a_447_, lean_object* v_l_448_, lean_object* v_fallback_449_){
_start:
{
lean_object* v___x_450_; 
v___x_450_ = l_Std_Internal_List_getKey_x3f___redArg(v_inst_446_, v_a_447_, v_l_448_);
if (lean_obj_tag(v___x_450_) == 0)
{
lean_inc(v_fallback_449_);
return v_fallback_449_;
}
else
{
lean_object* v_val_451_; 
v_val_451_ = lean_ctor_get(v___x_450_, 0);
lean_inc(v_val_451_);
lean_dec_ref_known(v___x_450_, 1);
return v_val_451_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getKeyD___redArg___boxed(lean_object* v_inst_452_, lean_object* v_a_453_, lean_object* v_l_454_, lean_object* v_fallback_455_){
_start:
{
lean_object* v_res_456_; 
v_res_456_ = l_Std_Internal_List_getKeyD___redArg(v_inst_452_, v_a_453_, v_l_454_, v_fallback_455_);
lean_dec(v_fallback_455_);
return v_res_456_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getKeyD(lean_object* v_00_u03b1_457_, lean_object* v_00_u03b2_458_, lean_object* v_inst_459_, lean_object* v_a_460_, lean_object* v_l_461_, lean_object* v_fallback_462_){
_start:
{
lean_object* v___x_463_; 
v___x_463_ = l_Std_Internal_List_getKeyD___redArg(v_inst_459_, v_a_460_, v_l_461_, v_fallback_462_);
return v___x_463_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getKeyD___boxed(lean_object* v_00_u03b1_464_, lean_object* v_00_u03b2_465_, lean_object* v_inst_466_, lean_object* v_a_467_, lean_object* v_l_468_, lean_object* v_fallback_469_){
_start:
{
lean_object* v_res_470_; 
v_res_470_ = l_Std_Internal_List_getKeyD(v_00_u03b1_464_, v_00_u03b2_465_, v_inst_466_, v_a_467_, v_l_468_, v_fallback_469_);
lean_dec(v_fallback_469_);
return v_res_470_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getKey_x21___redArg(lean_object* v_inst_471_, lean_object* v_inst_472_, lean_object* v_a_473_, lean_object* v_l_474_){
_start:
{
lean_object* v___x_475_; 
v___x_475_ = l_Std_Internal_List_getKey_x3f___redArg(v_inst_471_, v_a_473_, v_l_474_);
if (lean_obj_tag(v___x_475_) == 0)
{
lean_object* v___x_476_; lean_object* v___x_477_; 
v___x_476_ = lean_obj_once(&l_Std_Internal_List_getValueCast_x21___redArg___closed__3, &l_Std_Internal_List_getValueCast_x21___redArg___closed__3_once, _init_l_Std_Internal_List_getValueCast_x21___redArg___closed__3);
v___x_477_ = l_panic___redArg(v_inst_472_, v___x_476_);
return v___x_477_;
}
else
{
lean_object* v_val_478_; 
v_val_478_ = lean_ctor_get(v___x_475_, 0);
lean_inc(v_val_478_);
lean_dec_ref_known(v___x_475_, 1);
return v_val_478_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getKey_x21___redArg___boxed(lean_object* v_inst_479_, lean_object* v_inst_480_, lean_object* v_a_481_, lean_object* v_l_482_){
_start:
{
lean_object* v_res_483_; 
v_res_483_ = l_Std_Internal_List_getKey_x21___redArg(v_inst_479_, v_inst_480_, v_a_481_, v_l_482_);
lean_dec(v_inst_480_);
return v_res_483_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getKey_x21(lean_object* v_00_u03b1_484_, lean_object* v_00_u03b2_485_, lean_object* v_inst_486_, lean_object* v_inst_487_, lean_object* v_a_488_, lean_object* v_l_489_){
_start:
{
lean_object* v___x_490_; 
v___x_490_ = l_Std_Internal_List_getKey_x21___redArg(v_inst_486_, v_inst_487_, v_a_488_, v_l_489_);
return v___x_490_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getKey_x21___boxed(lean_object* v_00_u03b1_491_, lean_object* v_00_u03b2_492_, lean_object* v_inst_493_, lean_object* v_inst_494_, lean_object* v_a_495_, lean_object* v_l_496_){
_start:
{
lean_object* v_res_497_; 
v_res_497_ = l_Std_Internal_List_getKey_x21(v_00_u03b1_491_, v_00_u03b2_492_, v_inst_493_, v_inst_494_, v_a_495_, v_l_496_);
lean_dec(v_inst_494_);
return v_res_497_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_replaceEntry___redArg(lean_object* v_inst_498_, lean_object* v_k_499_, lean_object* v_v_500_, lean_object* v_x_501_){
_start:
{
if (lean_obj_tag(v_x_501_) == 0)
{
lean_object* v___x_502_; 
lean_dec(v_v_500_);
lean_dec(v_k_499_);
lean_dec_ref(v_inst_498_);
v___x_502_ = lean_box(0);
return v___x_502_;
}
else
{
lean_object* v_head_503_; lean_object* v_tail_504_; lean_object* v___x_506_; uint8_t v_isShared_507_; uint8_t v_isSharedCheck_527_; 
v_head_503_ = lean_ctor_get(v_x_501_, 0);
v_tail_504_ = lean_ctor_get(v_x_501_, 1);
v_isSharedCheck_527_ = !lean_is_exclusive(v_x_501_);
if (v_isSharedCheck_527_ == 0)
{
v___x_506_ = v_x_501_;
v_isShared_507_ = v_isSharedCheck_527_;
goto v_resetjp_505_;
}
else
{
lean_inc(v_tail_504_);
lean_inc(v_head_503_);
lean_dec(v_x_501_);
v___x_506_ = lean_box(0);
v_isShared_507_ = v_isSharedCheck_527_;
goto v_resetjp_505_;
}
v_resetjp_505_:
{
lean_object* v_fst_508_; lean_object* v___x_509_; uint8_t v___x_510_; 
v_fst_508_ = lean_ctor_get(v_head_503_, 0);
lean_inc_ref(v_inst_498_);
lean_inc(v_k_499_);
lean_inc(v_fst_508_);
v___x_509_ = lean_apply_2(v_inst_498_, v_fst_508_, v_k_499_);
v___x_510_ = lean_unbox(v___x_509_);
if (v___x_510_ == 0)
{
lean_object* v___x_511_; lean_object* v___x_513_; 
v___x_511_ = l_Std_Internal_List_replaceEntry___redArg(v_inst_498_, v_k_499_, v_v_500_, v_tail_504_);
if (v_isShared_507_ == 0)
{
lean_ctor_set(v___x_506_, 1, v___x_511_);
v___x_513_ = v___x_506_;
goto v_reusejp_512_;
}
else
{
lean_object* v_reuseFailAlloc_514_; 
v_reuseFailAlloc_514_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_514_, 0, v_head_503_);
lean_ctor_set(v_reuseFailAlloc_514_, 1, v___x_511_);
v___x_513_ = v_reuseFailAlloc_514_;
goto v_reusejp_512_;
}
v_reusejp_512_:
{
return v___x_513_;
}
}
else
{
lean_object* v___x_516_; uint8_t v_isShared_517_; uint8_t v_isSharedCheck_524_; 
lean_dec_ref(v_inst_498_);
v_isSharedCheck_524_ = !lean_is_exclusive(v_head_503_);
if (v_isSharedCheck_524_ == 0)
{
lean_object* v_unused_525_; lean_object* v_unused_526_; 
v_unused_525_ = lean_ctor_get(v_head_503_, 1);
lean_dec(v_unused_525_);
v_unused_526_ = lean_ctor_get(v_head_503_, 0);
lean_dec(v_unused_526_);
v___x_516_ = v_head_503_;
v_isShared_517_ = v_isSharedCheck_524_;
goto v_resetjp_515_;
}
else
{
lean_dec(v_head_503_);
v___x_516_ = lean_box(0);
v_isShared_517_ = v_isSharedCheck_524_;
goto v_resetjp_515_;
}
v_resetjp_515_:
{
lean_object* v___x_519_; 
if (v_isShared_517_ == 0)
{
lean_ctor_set(v___x_516_, 1, v_v_500_);
lean_ctor_set(v___x_516_, 0, v_k_499_);
v___x_519_ = v___x_516_;
goto v_reusejp_518_;
}
else
{
lean_object* v_reuseFailAlloc_523_; 
v_reuseFailAlloc_523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_523_, 0, v_k_499_);
lean_ctor_set(v_reuseFailAlloc_523_, 1, v_v_500_);
v___x_519_ = v_reuseFailAlloc_523_;
goto v_reusejp_518_;
}
v_reusejp_518_:
{
lean_object* v___x_521_; 
if (v_isShared_507_ == 0)
{
lean_ctor_set(v___x_506_, 0, v___x_519_);
v___x_521_ = v___x_506_;
goto v_reusejp_520_;
}
else
{
lean_object* v_reuseFailAlloc_522_; 
v_reuseFailAlloc_522_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_522_, 0, v___x_519_);
lean_ctor_set(v_reuseFailAlloc_522_, 1, v_tail_504_);
v___x_521_ = v_reuseFailAlloc_522_;
goto v_reusejp_520_;
}
v_reusejp_520_:
{
return v___x_521_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_replaceEntry(lean_object* v_00_u03b1_528_, lean_object* v_00_u03b2_529_, lean_object* v_inst_530_, lean_object* v_k_531_, lean_object* v_v_532_, lean_object* v_x_533_){
_start:
{
lean_object* v___x_534_; 
v___x_534_ = l_Std_Internal_List_replaceEntry___redArg(v_inst_530_, v_k_531_, v_v_532_, v_x_533_);
return v___x_534_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_eraseKey___redArg(lean_object* v_inst_535_, lean_object* v_k_536_, lean_object* v_x_537_){
_start:
{
if (lean_obj_tag(v_x_537_) == 0)
{
lean_object* v___x_538_; 
lean_dec(v_k_536_);
lean_dec_ref(v_inst_535_);
v___x_538_ = lean_box(0);
return v___x_538_;
}
else
{
lean_object* v_head_539_; lean_object* v_tail_540_; lean_object* v___x_542_; uint8_t v_isShared_543_; uint8_t v_isSharedCheck_551_; 
v_head_539_ = lean_ctor_get(v_x_537_, 0);
v_tail_540_ = lean_ctor_get(v_x_537_, 1);
v_isSharedCheck_551_ = !lean_is_exclusive(v_x_537_);
if (v_isSharedCheck_551_ == 0)
{
v___x_542_ = v_x_537_;
v_isShared_543_ = v_isSharedCheck_551_;
goto v_resetjp_541_;
}
else
{
lean_inc(v_tail_540_);
lean_inc(v_head_539_);
lean_dec(v_x_537_);
v___x_542_ = lean_box(0);
v_isShared_543_ = v_isSharedCheck_551_;
goto v_resetjp_541_;
}
v_resetjp_541_:
{
lean_object* v_fst_544_; lean_object* v___x_545_; uint8_t v___x_546_; 
v_fst_544_ = lean_ctor_get(v_head_539_, 0);
lean_inc_ref(v_inst_535_);
lean_inc(v_k_536_);
lean_inc(v_fst_544_);
v___x_545_ = lean_apply_2(v_inst_535_, v_fst_544_, v_k_536_);
v___x_546_ = lean_unbox(v___x_545_);
if (v___x_546_ == 0)
{
lean_object* v___x_547_; lean_object* v___x_549_; 
v___x_547_ = l_Std_Internal_List_eraseKey___redArg(v_inst_535_, v_k_536_, v_tail_540_);
if (v_isShared_543_ == 0)
{
lean_ctor_set(v___x_542_, 1, v___x_547_);
v___x_549_ = v___x_542_;
goto v_reusejp_548_;
}
else
{
lean_object* v_reuseFailAlloc_550_; 
v_reuseFailAlloc_550_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_550_, 0, v_head_539_);
lean_ctor_set(v_reuseFailAlloc_550_, 1, v___x_547_);
v___x_549_ = v_reuseFailAlloc_550_;
goto v_reusejp_548_;
}
v_reusejp_548_:
{
return v___x_549_;
}
}
else
{
lean_del_object(v___x_542_);
lean_dec(v_head_539_);
lean_dec(v_k_536_);
lean_dec_ref(v_inst_535_);
return v_tail_540_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_eraseKey(lean_object* v_00_u03b1_552_, lean_object* v_00_u03b2_553_, lean_object* v_inst_554_, lean_object* v_k_555_, lean_object* v_x_556_){
_start:
{
lean_object* v___x_557_; 
v___x_557_ = l_Std_Internal_List_eraseKey___redArg(v_inst_554_, v_k_555_, v_x_556_);
return v___x_557_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_insertEntry___redArg(lean_object* v_inst_558_, lean_object* v_k_559_, lean_object* v_v_560_, lean_object* v_l_561_){
_start:
{
uint8_t v___x_562_; 
lean_inc(v_l_561_);
lean_inc(v_k_559_);
lean_inc_ref(v_inst_558_);
v___x_562_ = l_Std_Internal_List_containsKey___redArg(v_inst_558_, v_k_559_, v_l_561_);
if (v___x_562_ == 0)
{
lean_object* v___x_563_; lean_object* v___x_564_; 
lean_dec_ref(v_inst_558_);
v___x_563_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_563_, 0, v_k_559_);
lean_ctor_set(v___x_563_, 1, v_v_560_);
v___x_564_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_564_, 0, v___x_563_);
lean_ctor_set(v___x_564_, 1, v_l_561_);
return v___x_564_;
}
else
{
lean_object* v___x_565_; 
v___x_565_ = l_Std_Internal_List_replaceEntry___redArg(v_inst_558_, v_k_559_, v_v_560_, v_l_561_);
return v___x_565_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_insertEntry(lean_object* v_00_u03b1_566_, lean_object* v_00_u03b2_567_, lean_object* v_inst_568_, lean_object* v_k_569_, lean_object* v_v_570_, lean_object* v_l_571_){
_start:
{
lean_object* v___x_572_; 
v___x_572_ = l_Std_Internal_List_insertEntry___redArg(v_inst_568_, v_k_569_, v_v_570_, v_l_571_);
return v___x_572_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_insertEntryIfNew___redArg(lean_object* v_inst_573_, lean_object* v_k_574_, lean_object* v_v_575_, lean_object* v_l_576_){
_start:
{
uint8_t v___x_577_; 
lean_inc(v_l_576_);
lean_inc(v_k_574_);
v___x_577_ = l_Std_Internal_List_containsKey___redArg(v_inst_573_, v_k_574_, v_l_576_);
if (v___x_577_ == 0)
{
lean_object* v___x_578_; lean_object* v___x_579_; 
v___x_578_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_578_, 0, v_k_574_);
lean_ctor_set(v___x_578_, 1, v_v_575_);
v___x_579_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_579_, 0, v___x_578_);
lean_ctor_set(v___x_579_, 1, v_l_576_);
return v___x_579_;
}
else
{
lean_dec(v_v_575_);
lean_dec(v_k_574_);
return v_l_576_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_insertEntryIfNew(lean_object* v_00_u03b1_580_, lean_object* v_00_u03b2_581_, lean_object* v_inst_582_, lean_object* v_k_583_, lean_object* v_v_584_, lean_object* v_l_585_){
_start:
{
lean_object* v___x_586_; 
v___x_586_ = l_Std_Internal_List_insertEntryIfNew___redArg(v_inst_582_, v_k_583_, v_v_584_, v_l_585_);
return v___x_586_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_insertList___redArg(lean_object* v_inst_587_, lean_object* v_l_588_, lean_object* v_toInsert_589_){
_start:
{
if (lean_obj_tag(v_toInsert_589_) == 0)
{
lean_dec_ref(v_inst_587_);
return v_l_588_;
}
else
{
lean_object* v_head_590_; lean_object* v_tail_591_; lean_object* v_fst_592_; lean_object* v_snd_593_; lean_object* v___x_594_; 
v_head_590_ = lean_ctor_get(v_toInsert_589_, 0);
lean_inc(v_head_590_);
v_tail_591_ = lean_ctor_get(v_toInsert_589_, 1);
lean_inc(v_tail_591_);
lean_dec_ref_known(v_toInsert_589_, 2);
v_fst_592_ = lean_ctor_get(v_head_590_, 0);
lean_inc(v_fst_592_);
v_snd_593_ = lean_ctor_get(v_head_590_, 1);
lean_inc(v_snd_593_);
lean_dec(v_head_590_);
lean_inc_ref(v_inst_587_);
v___x_594_ = l_Std_Internal_List_insertEntry___redArg(v_inst_587_, v_fst_592_, v_snd_593_, v_l_588_);
v_l_588_ = v___x_594_;
v_toInsert_589_ = v_tail_591_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_insertList(lean_object* v_00_u03b1_596_, lean_object* v_00_u03b2_597_, lean_object* v_inst_598_, lean_object* v_l_599_, lean_object* v_toInsert_600_){
_start:
{
lean_object* v___x_601_; 
v___x_601_ = l_Std_Internal_List_insertList___redArg(v_inst_598_, v_l_599_, v_toInsert_600_);
return v___x_601_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_insertListIfNew___redArg(lean_object* v_inst_602_, lean_object* v_l_603_, lean_object* v_toInsert_604_){
_start:
{
if (lean_obj_tag(v_toInsert_604_) == 0)
{
lean_dec_ref(v_inst_602_);
return v_l_603_;
}
else
{
lean_object* v_head_605_; lean_object* v_tail_606_; lean_object* v_fst_607_; lean_object* v_snd_608_; lean_object* v___x_609_; 
v_head_605_ = lean_ctor_get(v_toInsert_604_, 0);
lean_inc(v_head_605_);
v_tail_606_ = lean_ctor_get(v_toInsert_604_, 1);
lean_inc(v_tail_606_);
lean_dec_ref_known(v_toInsert_604_, 2);
v_fst_607_ = lean_ctor_get(v_head_605_, 0);
lean_inc(v_fst_607_);
v_snd_608_ = lean_ctor_get(v_head_605_, 1);
lean_inc(v_snd_608_);
lean_dec(v_head_605_);
lean_inc_ref(v_inst_602_);
v___x_609_ = l_Std_Internal_List_insertEntryIfNew___redArg(v_inst_602_, v_fst_607_, v_snd_608_, v_l_603_);
v_l_603_ = v___x_609_;
v_toInsert_604_ = v_tail_606_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_insertListIfNew(lean_object* v_00_u03b1_611_, lean_object* v_00_u03b2_612_, lean_object* v_inst_613_, lean_object* v_l_614_, lean_object* v_toInsert_615_){
_start:
{
lean_object* v___x_616_; 
v___x_616_ = l_Std_Internal_List_insertListIfNew___redArg(v_inst_613_, v_l_614_, v_toInsert_615_);
return v___x_616_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_insertSmallerList___redArg(lean_object* v_inst_617_, lean_object* v_l_u2081_618_, lean_object* v_l_u2082_619_){
_start:
{
lean_object* v___x_620_; lean_object* v___x_621_; uint8_t v___x_622_; 
v___x_620_ = l_List_lengthTR___redArg(v_l_u2081_618_);
v___x_621_ = l_List_lengthTR___redArg(v_l_u2082_619_);
v___x_622_ = lean_nat_dec_le(v___x_620_, v___x_621_);
lean_dec(v___x_621_);
lean_dec(v___x_620_);
if (v___x_622_ == 0)
{
lean_object* v___x_623_; 
v___x_623_ = l_Std_Internal_List_insertList___redArg(v_inst_617_, v_l_u2081_618_, v_l_u2082_619_);
return v___x_623_;
}
else
{
lean_object* v___x_624_; 
v___x_624_ = l_Std_Internal_List_insertListIfNew___redArg(v_inst_617_, v_l_u2082_619_, v_l_u2081_618_);
return v___x_624_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_insertSmallerList(lean_object* v_00_u03b1_625_, lean_object* v_00_u03b2_626_, lean_object* v_inst_627_, lean_object* v_l_u2081_628_, lean_object* v_l_u2082_629_){
_start:
{
lean_object* v___x_630_; 
v___x_630_ = l_Std_Internal_List_insertSmallerList___redArg(v_inst_627_, v_l_u2081_628_, v_l_u2082_629_);
return v___x_630_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_Prod_toSigma___redArg(lean_object* v_p_631_){
_start:
{
lean_object* v_fst_632_; lean_object* v_snd_633_; lean_object* v___x_635_; uint8_t v_isShared_636_; uint8_t v_isSharedCheck_640_; 
v_fst_632_ = lean_ctor_get(v_p_631_, 0);
v_snd_633_ = lean_ctor_get(v_p_631_, 1);
v_isSharedCheck_640_ = !lean_is_exclusive(v_p_631_);
if (v_isSharedCheck_640_ == 0)
{
v___x_635_ = v_p_631_;
v_isShared_636_ = v_isSharedCheck_640_;
goto v_resetjp_634_;
}
else
{
lean_inc(v_snd_633_);
lean_inc(v_fst_632_);
lean_dec(v_p_631_);
v___x_635_ = lean_box(0);
v_isShared_636_ = v_isSharedCheck_640_;
goto v_resetjp_634_;
}
v_resetjp_634_:
{
lean_object* v___x_638_; 
if (v_isShared_636_ == 0)
{
v___x_638_ = v___x_635_;
goto v_reusejp_637_;
}
else
{
lean_object* v_reuseFailAlloc_639_; 
v_reuseFailAlloc_639_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_639_, 0, v_fst_632_);
lean_ctor_set(v_reuseFailAlloc_639_, 1, v_snd_633_);
v___x_638_ = v_reuseFailAlloc_639_;
goto v_reusejp_637_;
}
v_reusejp_637_:
{
return v___x_638_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_Prod_toSigma(lean_object* v_00_u03b1_641_, lean_object* v_00_u03b2_642_, lean_object* v_p_643_){
_start:
{
lean_object* v___x_644_; 
v___x_644_ = l_Std_Internal_List_Prod_toSigma___redArg(v_p_643_);
return v___x_644_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_insertListConst___redArg(lean_object* v_inst_646_, lean_object* v_l_647_, lean_object* v_toInsert_648_){
_start:
{
lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; 
v___x_649_ = ((lean_object*)(l_Std_Internal_List_insertListConst___redArg___closed__0));
v___x_650_ = lean_box(0);
v___x_651_ = l_List_mapTR_loop___redArg(v___x_649_, v_toInsert_648_, v___x_650_);
v___x_652_ = l_Std_Internal_List_insertList___redArg(v_inst_646_, v_l_647_, v___x_651_);
return v___x_652_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_insertListConst(lean_object* v_00_u03b1_653_, lean_object* v_00_u03b2_654_, lean_object* v_inst_655_, lean_object* v_l_656_, lean_object* v_toInsert_657_){
_start:
{
lean_object* v___x_658_; 
v___x_658_ = l_Std_Internal_List_insertListConst___redArg(v_inst_655_, v_l_656_, v_toInsert_657_);
return v___x_658_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_insertListIfNewUnit___redArg(lean_object* v_inst_659_, lean_object* v_l_660_, lean_object* v_toInsert_661_){
_start:
{
if (lean_obj_tag(v_toInsert_661_) == 0)
{
lean_dec_ref(v_inst_659_);
return v_l_660_;
}
else
{
lean_object* v_head_662_; lean_object* v_tail_663_; lean_object* v___x_664_; lean_object* v___x_665_; 
v_head_662_ = lean_ctor_get(v_toInsert_661_, 0);
lean_inc(v_head_662_);
v_tail_663_ = lean_ctor_get(v_toInsert_661_, 1);
lean_inc(v_tail_663_);
lean_dec_ref_known(v_toInsert_661_, 2);
v___x_664_ = lean_box(0);
lean_inc_ref(v_inst_659_);
v___x_665_ = l_Std_Internal_List_insertEntryIfNew___redArg(v_inst_659_, v_head_662_, v___x_664_, v_l_660_);
v_l_660_ = v___x_665_;
v_toInsert_661_ = v_tail_663_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_insertListIfNewUnit(lean_object* v_00_u03b1_667_, lean_object* v_inst_668_, lean_object* v_l_669_, lean_object* v_toInsert_670_){
_start:
{
lean_object* v___x_671_; 
v___x_671_ = l_Std_Internal_List_insertListIfNewUnit___redArg(v_inst_668_, v_l_669_, v_toInsert_670_);
return v___x_671_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_alterKey___redArg(lean_object* v_inst_672_, lean_object* v_k_673_, lean_object* v_f_674_, lean_object* v_l_675_){
_start:
{
lean_object* v___x_676_; lean_object* v___x_677_; 
lean_inc(v_l_675_);
lean_inc(v_k_673_);
lean_inc_ref(v_inst_672_);
v___x_676_ = l_Std_Internal_List_getValueCast_x3f___redArg(v_inst_672_, v_k_673_, v_l_675_);
v___x_677_ = lean_apply_1(v_f_674_, v___x_676_);
if (lean_obj_tag(v___x_677_) == 0)
{
lean_object* v___x_678_; 
v___x_678_ = l_Std_Internal_List_eraseKey___redArg(v_inst_672_, v_k_673_, v_l_675_);
return v___x_678_;
}
else
{
lean_object* v_val_679_; lean_object* v___x_680_; 
v_val_679_ = lean_ctor_get(v___x_677_, 0);
lean_inc(v_val_679_);
lean_dec_ref_known(v___x_677_, 1);
v___x_680_ = l_Std_Internal_List_insertEntry___redArg(v_inst_672_, v_k_673_, v_val_679_, v_l_675_);
return v___x_680_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_alterKey(lean_object* v_00_u03b1_681_, lean_object* v_00_u03b2_682_, lean_object* v_inst_683_, lean_object* v_inst_684_, lean_object* v_k_685_, lean_object* v_f_686_, lean_object* v_l_687_){
_start:
{
lean_object* v___x_688_; 
v___x_688_ = l_Std_Internal_List_alterKey___redArg(v_inst_683_, v_k_685_, v_f_686_, v_l_687_);
return v___x_688_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_Const_alterKey___redArg(lean_object* v_inst_689_, lean_object* v_k_690_, lean_object* v_f_691_, lean_object* v_l_692_){
_start:
{
lean_object* v___x_693_; lean_object* v___x_694_; 
lean_inc(v_l_692_);
lean_inc(v_k_690_);
lean_inc_ref(v_inst_689_);
v___x_693_ = l_Std_Internal_List_getValue_x3f___redArg(v_inst_689_, v_k_690_, v_l_692_);
v___x_694_ = lean_apply_1(v_f_691_, v___x_693_);
if (lean_obj_tag(v___x_694_) == 0)
{
lean_object* v___x_695_; 
v___x_695_ = l_Std_Internal_List_eraseKey___redArg(v_inst_689_, v_k_690_, v_l_692_);
return v___x_695_;
}
else
{
lean_object* v_val_696_; lean_object* v___x_697_; 
v_val_696_ = lean_ctor_get(v___x_694_, 0);
lean_inc(v_val_696_);
lean_dec_ref_known(v___x_694_, 1);
v___x_697_ = l_Std_Internal_List_insertEntry___redArg(v_inst_689_, v_k_690_, v_val_696_, v_l_692_);
return v___x_697_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_Const_alterKey(lean_object* v_00_u03b1_698_, lean_object* v_00_u03b2_699_, lean_object* v_inst_700_, lean_object* v_k_701_, lean_object* v_f_702_, lean_object* v_l_703_){
_start:
{
lean_object* v___x_704_; 
v___x_704_ = l_Std_Internal_List_Const_alterKey___redArg(v_inst_700_, v_k_701_, v_f_702_, v_l_703_);
return v___x_704_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_modifyKey___redArg(lean_object* v_inst_705_, lean_object* v_k_706_, lean_object* v_f_707_, lean_object* v_l_708_){
_start:
{
lean_object* v___x_709_; 
lean_inc(v_l_708_);
lean_inc(v_k_706_);
lean_inc_ref(v_inst_705_);
v___x_709_ = l_Std_Internal_List_getValueCast_x3f___redArg(v_inst_705_, v_k_706_, v_l_708_);
if (lean_obj_tag(v___x_709_) == 0)
{
lean_dec(v_f_707_);
lean_dec(v_k_706_);
lean_dec_ref(v_inst_705_);
return v_l_708_;
}
else
{
lean_object* v_val_710_; lean_object* v___x_711_; lean_object* v___x_712_; 
v_val_710_ = lean_ctor_get(v___x_709_, 0);
lean_inc(v_val_710_);
lean_dec_ref_known(v___x_709_, 1);
v___x_711_ = lean_apply_1(v_f_707_, v_val_710_);
v___x_712_ = l_Std_Internal_List_replaceEntry___redArg(v_inst_705_, v_k_706_, v___x_711_, v_l_708_);
return v___x_712_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_modifyKey(lean_object* v_00_u03b1_713_, lean_object* v_00_u03b2_714_, lean_object* v_inst_715_, lean_object* v_inst_716_, lean_object* v_k_717_, lean_object* v_f_718_, lean_object* v_l_719_){
_start:
{
lean_object* v___x_720_; 
v___x_720_ = l_Std_Internal_List_modifyKey___redArg(v_inst_715_, v_k_717_, v_f_718_, v_l_719_);
return v___x_720_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_Const_modifyKey___redArg(lean_object* v_inst_721_, lean_object* v_k_722_, lean_object* v_f_723_, lean_object* v_l_724_){
_start:
{
lean_object* v___x_725_; 
lean_inc(v_l_724_);
lean_inc(v_k_722_);
lean_inc_ref(v_inst_721_);
v___x_725_ = l_Std_Internal_List_getValue_x3f___redArg(v_inst_721_, v_k_722_, v_l_724_);
if (lean_obj_tag(v___x_725_) == 0)
{
lean_dec(v_f_723_);
lean_dec(v_k_722_);
lean_dec_ref(v_inst_721_);
return v_l_724_;
}
else
{
lean_object* v_val_726_; lean_object* v___x_727_; lean_object* v___x_728_; 
v_val_726_ = lean_ctor_get(v___x_725_, 0);
lean_inc(v_val_726_);
lean_dec_ref_known(v___x_725_, 1);
v___x_727_ = lean_apply_1(v_f_723_, v_val_726_);
v___x_728_ = l_Std_Internal_List_replaceEntry___redArg(v_inst_721_, v_k_722_, v___x_727_, v_l_724_);
return v___x_728_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_Const_modifyKey(lean_object* v_00_u03b1_729_, lean_object* v_00_u03b2_730_, lean_object* v_inst_731_, lean_object* v_k_732_, lean_object* v_f_733_, lean_object* v_l_734_){
_start:
{
lean_object* v___x_735_; 
v___x_735_ = l_Std_Internal_List_Const_modifyKey___redArg(v_inst_731_, v_k_732_, v_f_733_, v_l_734_);
return v___x_735_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_eraseList___redArg(lean_object* v_inst_736_, lean_object* v_l_737_, lean_object* v_toErase_738_){
_start:
{
if (lean_obj_tag(v_toErase_738_) == 0)
{
lean_dec_ref(v_inst_736_);
return v_l_737_;
}
else
{
lean_object* v_head_739_; lean_object* v_tail_740_; lean_object* v___x_741_; 
v_head_739_ = lean_ctor_get(v_toErase_738_, 0);
lean_inc(v_head_739_);
v_tail_740_ = lean_ctor_get(v_toErase_738_, 1);
lean_inc(v_tail_740_);
lean_dec_ref_known(v_toErase_738_, 2);
lean_inc_ref(v_inst_736_);
v___x_741_ = l_Std_Internal_List_eraseKey___redArg(v_inst_736_, v_head_739_, v_l_737_);
v_l_737_ = v___x_741_;
v_toErase_738_ = v_tail_740_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_eraseList(lean_object* v_00_u03b1_743_, lean_object* v_00_u03b2_744_, lean_object* v_inst_745_, lean_object* v_l_746_, lean_object* v_toErase_747_){
_start:
{
lean_object* v___x_748_; 
v___x_748_ = l_Std_Internal_List_eraseList___redArg(v_inst_745_, v_l_746_, v_toErase_747_);
return v___x_748_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_leSigmaOfOrd___redArg(){
_start:
{
lean_object* v___x_750_; 
v___x_750_ = lean_box(0);
return v___x_750_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_leSigmaOfOrd___redArg___boxed(lean_object* v___dummy_751_){
_start:
{
lean_object* v_res_752_; 
v_res_752_ = l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_leSigmaOfOrd___redArg();
return v_res_752_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_leSigmaOfOrd(lean_object* v_00_u03b1_753_, lean_object* v_00_u03b2_754_, lean_object* v_inst_755_){
_start:
{
lean_object* v___x_756_; 
v___x_756_ = lean_box(0);
return v___x_756_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_leSigmaOfOrd___boxed(lean_object* v_00_u03b1_757_, lean_object* v_00_u03b2_758_, lean_object* v_inst_759_){
_start:
{
lean_object* v_res_760_; 
v_res_760_ = l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_leSigmaOfOrd(v_00_u03b1_757_, v_00_u03b2_758_, v_inst_759_);
lean_dec_ref(v_inst_759_);
return v_res_760_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_instDecidableLESigma__std___redArg(lean_object* v_inst_761_, lean_object* v_a_762_, lean_object* v_b_763_){
_start:
{
lean_object* v_fst_764_; lean_object* v_fst_765_; lean_object* v___x_766_; uint8_t v___x_767_; 
v_fst_764_ = lean_ctor_get(v_a_762_, 0);
lean_inc(v_fst_764_);
lean_dec_ref(v_a_762_);
v_fst_765_ = lean_ctor_get(v_b_763_, 0);
lean_inc(v_fst_765_);
lean_dec_ref(v_b_763_);
v___x_766_ = lean_apply_2(v_inst_761_, v_fst_764_, v_fst_765_);
v___x_767_ = lean_unbox(v___x_766_);
if (v___x_767_ == 2)
{
uint8_t v___x_768_; 
v___x_768_ = 0;
return v___x_768_;
}
else
{
uint8_t v___x_769_; 
v___x_769_ = 1;
return v___x_769_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_instDecidableLESigma__std___redArg___boxed(lean_object* v_inst_770_, lean_object* v_a_771_, lean_object* v_b_772_){
_start:
{
uint8_t v_res_773_; lean_object* v_r_774_; 
v_res_773_ = l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_instDecidableLESigma__std___redArg(v_inst_770_, v_a_771_, v_b_772_);
v_r_774_ = lean_box(v_res_773_);
return v_r_774_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_instDecidableLESigma__std(lean_object* v_00_u03b1_775_, lean_object* v_00_u03b2_776_, lean_object* v_inst_777_, lean_object* v_a_778_, lean_object* v_b_779_){
_start:
{
uint8_t v___x_780_; 
v___x_780_ = l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_instDecidableLESigma__std___redArg(v_inst_777_, v_a_778_, v_b_779_);
return v___x_780_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_instDecidableLESigma__std___boxed(lean_object* v_00_u03b1_781_, lean_object* v_00_u03b2_782_, lean_object* v_inst_783_, lean_object* v_a_784_, lean_object* v_b_785_){
_start:
{
uint8_t v_res_786_; lean_object* v_r_787_; 
v_res_786_ = l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_instDecidableLESigma__std(v_00_u03b1_781_, v_00_u03b2_782_, v_inst_783_, v_a_784_, v_b_785_);
v_r_787_ = lean_box(v_res_786_);
return v_r_787_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_minSigmaOfOrd___redArg___lam__0(lean_object* v_inst_788_, lean_object* v_a_789_, lean_object* v_b_790_){
_start:
{
lean_object* v_fst_791_; lean_object* v_fst_792_; lean_object* v___x_793_; uint8_t v___x_794_; 
v_fst_791_ = lean_ctor_get(v_a_789_, 0);
v_fst_792_ = lean_ctor_get(v_b_790_, 0);
lean_inc(v_fst_792_);
lean_inc(v_fst_791_);
v___x_793_ = lean_apply_2(v_inst_788_, v_fst_791_, v_fst_792_);
v___x_794_ = lean_unbox(v___x_793_);
if (v___x_794_ == 2)
{
lean_dec_ref(v_a_789_);
return v_b_790_;
}
else
{
lean_dec_ref(v_b_790_);
return v_a_789_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_minSigmaOfOrd___redArg(lean_object* v_inst_795_){
_start:
{
lean_object* v___f_796_; 
v___f_796_ = lean_alloc_closure((void*)(l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_minSigmaOfOrd___redArg___lam__0), 3, 1);
lean_closure_set(v___f_796_, 0, v_inst_795_);
return v___f_796_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_minSigmaOfOrd(lean_object* v_00_u03b1_797_, lean_object* v_00_u03b2_798_, lean_object* v_inst_799_){
_start:
{
lean_object* v___f_800_; 
v___f_800_ = lean_alloc_closure((void*)(l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_minSigmaOfOrd___redArg___lam__0), 3, 1);
lean_closure_set(v___f_800_, 0, v_inst_799_);
return v___f_800_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_minEntry_x3f___redArg(lean_object* v_inst_801_, lean_object* v_xs_802_){
_start:
{
lean_object* v___f_803_; lean_object* v___x_804_; 
v___f_803_ = lean_alloc_closure((void*)(l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_minSigmaOfOrd___redArg___lam__0), 3, 1);
lean_closure_set(v___f_803_, 0, v_inst_801_);
v___x_804_ = l_List_min_x3f___redArg(v___f_803_, v_xs_802_);
return v___x_804_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_minEntry_x3f(lean_object* v_00_u03b1_805_, lean_object* v_00_u03b2_806_, lean_object* v_inst_807_, lean_object* v_xs_808_){
_start:
{
lean_object* v___x_809_; 
v___x_809_ = l_Std_Internal_List_minEntry_x3f___redArg(v_inst_807_, v_xs_808_);
return v___x_809_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_minKey_x3f___redArg(lean_object* v_inst_810_, lean_object* v_xs_811_){
_start:
{
lean_object* v___x_812_; 
v___x_812_ = l_Std_Internal_List_minEntry_x3f___redArg(v_inst_810_, v_xs_811_);
if (lean_obj_tag(v___x_812_) == 0)
{
lean_object* v___x_813_; 
v___x_813_ = lean_box(0);
return v___x_813_;
}
else
{
lean_object* v_val_814_; lean_object* v___x_816_; uint8_t v_isShared_817_; uint8_t v_isSharedCheck_822_; 
v_val_814_ = lean_ctor_get(v___x_812_, 0);
v_isSharedCheck_822_ = !lean_is_exclusive(v___x_812_);
if (v_isSharedCheck_822_ == 0)
{
v___x_816_ = v___x_812_;
v_isShared_817_ = v_isSharedCheck_822_;
goto v_resetjp_815_;
}
else
{
lean_inc(v_val_814_);
lean_dec(v___x_812_);
v___x_816_ = lean_box(0);
v_isShared_817_ = v_isSharedCheck_822_;
goto v_resetjp_815_;
}
v_resetjp_815_:
{
lean_object* v_fst_818_; lean_object* v___x_820_; 
v_fst_818_ = lean_ctor_get(v_val_814_, 0);
lean_inc(v_fst_818_);
lean_dec(v_val_814_);
if (v_isShared_817_ == 0)
{
lean_ctor_set(v___x_816_, 0, v_fst_818_);
v___x_820_ = v___x_816_;
goto v_reusejp_819_;
}
else
{
lean_object* v_reuseFailAlloc_821_; 
v_reuseFailAlloc_821_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_821_, 0, v_fst_818_);
v___x_820_ = v_reuseFailAlloc_821_;
goto v_reusejp_819_;
}
v_reusejp_819_:
{
return v___x_820_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_minKey_x3f(lean_object* v_00_u03b1_823_, lean_object* v_00_u03b2_824_, lean_object* v_inst_825_, lean_object* v_xs_826_){
_start:
{
lean_object* v___x_827_; 
v___x_827_ = l_Std_Internal_List_minKey_x3f___redArg(v_inst_825_, v_xs_826_);
return v___x_827_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_minKey___redArg(lean_object* v_inst_828_, lean_object* v_xs_829_){
_start:
{
lean_object* v___x_830_; lean_object* v_val_831_; 
v___x_830_ = l_Std_Internal_List_minKey_x3f___redArg(v_inst_828_, v_xs_829_);
v_val_831_ = lean_ctor_get(v___x_830_, 0);
lean_inc(v_val_831_);
lean_dec(v___x_830_);
return v_val_831_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_minKey(lean_object* v_00_u03b1_832_, lean_object* v_00_u03b2_833_, lean_object* v_inst_834_, lean_object* v_xs_835_, lean_object* v_h_836_){
_start:
{
lean_object* v___x_837_; 
v___x_837_ = l_Std_Internal_List_minKey___redArg(v_inst_834_, v_xs_835_);
return v___x_837_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_minKey_x21___redArg(lean_object* v_inst_838_, lean_object* v_inst_839_, lean_object* v_xs_840_){
_start:
{
lean_object* v___x_841_; 
v___x_841_ = l_Std_Internal_List_minKey_x3f___redArg(v_inst_838_, v_xs_840_);
if (lean_obj_tag(v___x_841_) == 0)
{
lean_object* v___x_842_; lean_object* v___x_843_; 
v___x_842_ = lean_obj_once(&l_Std_Internal_List_getValueCast_x21___redArg___closed__3, &l_Std_Internal_List_getValueCast_x21___redArg___closed__3_once, _init_l_Std_Internal_List_getValueCast_x21___redArg___closed__3);
v___x_843_ = l_panic___redArg(v_inst_839_, v___x_842_);
return v___x_843_;
}
else
{
lean_object* v_val_844_; 
v_val_844_ = lean_ctor_get(v___x_841_, 0);
lean_inc(v_val_844_);
lean_dec_ref_known(v___x_841_, 1);
return v_val_844_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_minKey_x21___redArg___boxed(lean_object* v_inst_845_, lean_object* v_inst_846_, lean_object* v_xs_847_){
_start:
{
lean_object* v_res_848_; 
v_res_848_ = l_Std_Internal_List_minKey_x21___redArg(v_inst_845_, v_inst_846_, v_xs_847_);
lean_dec(v_inst_846_);
return v_res_848_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_minKey_x21(lean_object* v_00_u03b1_849_, lean_object* v_00_u03b2_850_, lean_object* v_inst_851_, lean_object* v_inst_852_, lean_object* v_xs_853_){
_start:
{
lean_object* v___x_854_; 
v___x_854_ = l_Std_Internal_List_minKey_x21___redArg(v_inst_851_, v_inst_852_, v_xs_853_);
return v___x_854_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_minKey_x21___boxed(lean_object* v_00_u03b1_855_, lean_object* v_00_u03b2_856_, lean_object* v_inst_857_, lean_object* v_inst_858_, lean_object* v_xs_859_){
_start:
{
lean_object* v_res_860_; 
v_res_860_ = l_Std_Internal_List_minKey_x21(v_00_u03b1_855_, v_00_u03b2_856_, v_inst_857_, v_inst_858_, v_xs_859_);
lean_dec(v_inst_858_);
return v_res_860_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_minKeyD___redArg(lean_object* v_inst_861_, lean_object* v_xs_862_, lean_object* v_fallback_863_){
_start:
{
lean_object* v___x_864_; 
v___x_864_ = l_Std_Internal_List_minKey_x3f___redArg(v_inst_861_, v_xs_862_);
if (lean_obj_tag(v___x_864_) == 0)
{
lean_inc(v_fallback_863_);
return v_fallback_863_;
}
else
{
lean_object* v_val_865_; 
v_val_865_ = lean_ctor_get(v___x_864_, 0);
lean_inc(v_val_865_);
lean_dec_ref_known(v___x_864_, 1);
return v_val_865_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_minKeyD___redArg___boxed(lean_object* v_inst_866_, lean_object* v_xs_867_, lean_object* v_fallback_868_){
_start:
{
lean_object* v_res_869_; 
v_res_869_ = l_Std_Internal_List_minKeyD___redArg(v_inst_866_, v_xs_867_, v_fallback_868_);
lean_dec(v_fallback_868_);
return v_res_869_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_minKeyD(lean_object* v_00_u03b1_870_, lean_object* v_00_u03b2_871_, lean_object* v_inst_872_, lean_object* v_xs_873_, lean_object* v_fallback_874_){
_start:
{
lean_object* v___x_875_; 
v___x_875_ = l_Std_Internal_List_minKeyD___redArg(v_inst_872_, v_xs_873_, v_fallback_874_);
return v___x_875_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_minKeyD___boxed(lean_object* v_00_u03b1_876_, lean_object* v_00_u03b2_877_, lean_object* v_inst_878_, lean_object* v_xs_879_, lean_object* v_fallback_880_){
_start:
{
lean_object* v_res_881_; 
v_res_881_ = l_Std_Internal_List_minKeyD(v_00_u03b1_876_, v_00_u03b2_877_, v_inst_878_, v_xs_879_, v_fallback_880_);
lean_dec(v_fallback_880_);
return v_res_881_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_maxKey_x3f___redArg(lean_object* v_inst_882_, lean_object* v_xs_883_){
_start:
{
lean_object* v___f_884_; lean_object* v___x_885_; 
v___f_884_ = lean_alloc_closure((void*)(l_Ord_opposite___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_884_, 0, v_inst_882_);
v___x_885_ = l_Std_Internal_List_minKey_x3f___redArg(v___f_884_, v_xs_883_);
return v___x_885_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_maxKey_x3f(lean_object* v_00_u03b1_886_, lean_object* v_00_u03b2_887_, lean_object* v_inst_888_, lean_object* v_xs_889_){
_start:
{
lean_object* v___f_890_; lean_object* v___x_891_; 
v___f_890_ = lean_alloc_closure((void*)(l_Ord_opposite___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_890_, 0, v_inst_888_);
v___x_891_ = l_Std_Internal_List_minKey_x3f___redArg(v___f_890_, v_xs_889_);
return v___x_891_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_maxKey___redArg(lean_object* v_inst_892_, lean_object* v_xs_893_){
_start:
{
lean_object* v___f_894_; lean_object* v___x_895_; 
v___f_894_ = lean_alloc_closure((void*)(l_Ord_opposite___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_894_, 0, v_inst_892_);
v___x_895_ = l_Std_Internal_List_minKey___redArg(v___f_894_, v_xs_893_);
return v___x_895_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_maxKey(lean_object* v_00_u03b1_896_, lean_object* v_00_u03b2_897_, lean_object* v_inst_898_, lean_object* v_xs_899_, lean_object* v_h_900_){
_start:
{
lean_object* v___f_901_; lean_object* v___x_902_; 
v___f_901_ = lean_alloc_closure((void*)(l_Ord_opposite___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_901_, 0, v_inst_898_);
v___x_902_ = l_Std_Internal_List_minKey___redArg(v___f_901_, v_xs_899_);
return v___x_902_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_maxKey_x21___redArg(lean_object* v_inst_903_, lean_object* v_inst_904_, lean_object* v_xs_905_){
_start:
{
lean_object* v___f_906_; lean_object* v___x_907_; 
v___f_906_ = lean_alloc_closure((void*)(l_Ord_opposite___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_906_, 0, v_inst_903_);
v___x_907_ = l_Std_Internal_List_minKey_x3f___redArg(v___f_906_, v_xs_905_);
if (lean_obj_tag(v___x_907_) == 0)
{
lean_object* v___x_908_; lean_object* v___x_909_; 
v___x_908_ = lean_obj_once(&l_Std_Internal_List_getValueCast_x21___redArg___closed__3, &l_Std_Internal_List_getValueCast_x21___redArg___closed__3_once, _init_l_Std_Internal_List_getValueCast_x21___redArg___closed__3);
v___x_909_ = l_panic___redArg(v_inst_904_, v___x_908_);
return v___x_909_;
}
else
{
lean_object* v_val_910_; 
v_val_910_ = lean_ctor_get(v___x_907_, 0);
lean_inc(v_val_910_);
lean_dec_ref_known(v___x_907_, 1);
return v_val_910_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_maxKey_x21___redArg___boxed(lean_object* v_inst_911_, lean_object* v_inst_912_, lean_object* v_xs_913_){
_start:
{
lean_object* v_res_914_; 
v_res_914_ = l_Std_Internal_List_maxKey_x21___redArg(v_inst_911_, v_inst_912_, v_xs_913_);
lean_dec(v_inst_912_);
return v_res_914_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_maxKey_x21(lean_object* v_00_u03b1_915_, lean_object* v_00_u03b2_916_, lean_object* v_inst_917_, lean_object* v_inst_918_, lean_object* v_xs_919_){
_start:
{
lean_object* v___x_920_; 
v___x_920_ = l_Std_Internal_List_maxKey_x21___redArg(v_inst_917_, v_inst_918_, v_xs_919_);
return v___x_920_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_maxKey_x21___boxed(lean_object* v_00_u03b1_921_, lean_object* v_00_u03b2_922_, lean_object* v_inst_923_, lean_object* v_inst_924_, lean_object* v_xs_925_){
_start:
{
lean_object* v_res_926_; 
v_res_926_ = l_Std_Internal_List_maxKey_x21(v_00_u03b1_921_, v_00_u03b2_922_, v_inst_923_, v_inst_924_, v_xs_925_);
lean_dec(v_inst_924_);
return v_res_926_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_maxKeyD___redArg(lean_object* v_inst_927_, lean_object* v_xs_928_, lean_object* v_fallback_929_){
_start:
{
lean_object* v___f_930_; lean_object* v___x_931_; 
v___f_930_ = lean_alloc_closure((void*)(l_Ord_opposite___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_930_, 0, v_inst_927_);
v___x_931_ = l_Std_Internal_List_minKeyD___redArg(v___f_930_, v_xs_928_, v_fallback_929_);
return v___x_931_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_maxKeyD___redArg___boxed(lean_object* v_inst_932_, lean_object* v_xs_933_, lean_object* v_fallback_934_){
_start:
{
lean_object* v_res_935_; 
v_res_935_ = l_Std_Internal_List_maxKeyD___redArg(v_inst_932_, v_xs_933_, v_fallback_934_);
lean_dec(v_fallback_934_);
return v_res_935_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_maxKeyD(lean_object* v_00_u03b1_936_, lean_object* v_00_u03b2_937_, lean_object* v_inst_938_, lean_object* v_xs_939_, lean_object* v_fallback_940_){
_start:
{
lean_object* v___f_941_; lean_object* v___x_942_; 
v___f_941_ = lean_alloc_closure((void*)(l_Ord_opposite___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_941_, 0, v_inst_938_);
v___x_942_ = l_Std_Internal_List_minKeyD___redArg(v___f_941_, v_xs_939_, v_fallback_940_);
return v___x_942_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_maxKeyD___boxed(lean_object* v_00_u03b1_943_, lean_object* v_00_u03b2_944_, lean_object* v_inst_945_, lean_object* v_xs_946_, lean_object* v_fallback_947_){
_start:
{
lean_object* v_res_948_; 
v_res_948_ = l_Std_Internal_List_maxKeyD(v_00_u03b1_943_, v_00_u03b2_944_, v_inst_945_, v_xs_946_, v_fallback_947_);
lean_dec(v_fallback_947_);
return v_res_948_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_interSmallerFn___redArg(lean_object* v_inst_949_, lean_object* v_l_950_, lean_object* v_sofar_951_, lean_object* v_k_952_){
_start:
{
lean_object* v___x_953_; 
lean_inc_ref(v_inst_949_);
v___x_953_ = l_Std_Internal_List_getEntry_x3f___redArg(v_inst_949_, v_k_952_, v_l_950_);
if (lean_obj_tag(v___x_953_) == 0)
{
lean_dec_ref(v_inst_949_);
return v_sofar_951_;
}
else
{
lean_object* v_val_954_; lean_object* v_fst_955_; lean_object* v_snd_956_; lean_object* v___x_957_; 
v_val_954_ = lean_ctor_get(v___x_953_, 0);
lean_inc(v_val_954_);
lean_dec_ref_known(v___x_953_, 1);
v_fst_955_ = lean_ctor_get(v_val_954_, 0);
lean_inc(v_fst_955_);
v_snd_956_ = lean_ctor_get(v_val_954_, 1);
lean_inc(v_snd_956_);
lean_dec(v_val_954_);
v___x_957_ = l_Std_Internal_List_insertEntry___redArg(v_inst_949_, v_fst_955_, v_snd_956_, v_sofar_951_);
return v___x_957_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_interSmallerFn(lean_object* v_00_u03b1_958_, lean_object* v_00_u03b2_959_, lean_object* v_inst_960_, lean_object* v_l_961_, lean_object* v_sofar_962_, lean_object* v_k_963_){
_start:
{
lean_object* v___x_964_; 
v___x_964_ = l_Std_Internal_List_interSmallerFn___redArg(v_inst_960_, v_l_961_, v_sofar_962_, v_k_963_);
return v___x_964_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_interSmaller___redArg___lam__0(lean_object* v_inst_965_, lean_object* v_l_u2081_966_, lean_object* v_sofar_967_, lean_object* v_kv_968_){
_start:
{
lean_object* v_fst_969_; lean_object* v___x_970_; 
v_fst_969_ = lean_ctor_get(v_kv_968_, 0);
lean_inc(v_fst_969_);
lean_dec_ref(v_kv_968_);
v___x_970_ = l_Std_Internal_List_interSmallerFn___redArg(v_inst_965_, v_l_u2081_966_, v_sofar_967_, v_fst_969_);
return v___x_970_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_interSmaller___redArg(lean_object* v_inst_971_, lean_object* v_l_u2081_972_, lean_object* v_l_u2082_973_){
_start:
{
lean_object* v___f_974_; lean_object* v___x_975_; lean_object* v___x_976_; 
v___f_974_ = lean_alloc_closure((void*)(l_Std_Internal_List_interSmaller___redArg___lam__0), 4, 2);
lean_closure_set(v___f_974_, 0, v_inst_971_);
lean_closure_set(v___f_974_, 1, v_l_u2081_972_);
v___x_975_ = lean_box(0);
v___x_976_ = l_List_foldl___redArg(v___f_974_, v___x_975_, v_l_u2082_973_);
return v___x_976_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_interSmaller(lean_object* v_00_u03b1_977_, lean_object* v_00_u03b2_978_, lean_object* v_inst_979_, lean_object* v_l_u2081_980_, lean_object* v_l_u2082_981_){
_start:
{
lean_object* v___x_982_; 
v___x_982_ = l_Std_Internal_List_interSmaller___redArg(v_inst_979_, v_l_u2081_980_, v_l_u2082_981_);
return v___x_982_;
}
}
lean_object* runtime_initialize_Init_Data_Option_Attach(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Perm(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_Internal_List_Defs(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_Internal_List_Defs(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Order_LemmasExtra(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Bool(uint8_t builtin);
lean_object* runtime_initialize_Init_ByCases(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Count(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Erase(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Find(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_MinMax(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Pairwise(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Sublist(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Prod(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Data_Internal_List_Associative(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Option_Attach(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Perm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_Internal_List_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_Internal_List_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Order_LemmasExtra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Bool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Count(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Erase(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Find(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_MinMax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Pairwise(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Sublist(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Prod(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Data_Internal_List_Associative(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Option_Attach(uint8_t builtin);
lean_object* initialize_Init_Data_List_Perm(uint8_t builtin);
lean_object* initialize_Std_Data_Internal_List_Defs(uint8_t builtin);
lean_object* initialize_Std_Data_Internal_List_Defs(uint8_t builtin);
lean_object* initialize_Init_Data_Order_LemmasExtra(uint8_t builtin);
lean_object* initialize_Init_Data_Bool(uint8_t builtin);
lean_object* initialize_Init_ByCases(uint8_t builtin);
lean_object* initialize_Init_Data_List_Count(uint8_t builtin);
lean_object* initialize_Init_Data_List_Erase(uint8_t builtin);
lean_object* initialize_Init_Data_List_Find(uint8_t builtin);
lean_object* initialize_Init_Data_List_MinMax(uint8_t builtin);
lean_object* initialize_Init_Data_List_Pairwise(uint8_t builtin);
lean_object* initialize_Init_Data_List_Sublist(uint8_t builtin);
lean_object* initialize_Init_Data_Prod(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Data_Internal_List_Associative(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Option_Attach(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Perm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_Internal_List_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_Internal_List_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Order_LemmasExtra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Bool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Count(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Erase(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Find(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_MinMax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Pairwise(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Sublist(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Prod(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_Internal_List_Associative(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Data_Internal_List_Associative(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Data_Internal_List_Associative(builtin);
}
#ifdef __cplusplus
}
#endif
