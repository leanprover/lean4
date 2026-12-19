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
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_getEntry_x3f_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_getEntry_x3f_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_keys_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_keys_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_values_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_values_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getValue_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_getValue_x3f_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_getValue_x3f_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCast_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCast_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Internal_List_beqModel___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_beqModel___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Internal_List_beqModel___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_beqModel___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Internal_List_beqModel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_beqModel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_getValueCast_x3f_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_getValueCast_x3f_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Internal_List_Const_beqModel___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_Const_beqModel___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Internal_List_Const_beqModel___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_Const_beqModel___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Internal_List_Const_beqModel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_Const_beqModel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_Option_dmap___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_Option_dmap(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_Option_dmap_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_Option_dmap_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_insertListIfNewUnit_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_insertListIfNewUnit_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_alterKey___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_alterKey(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_alterKey_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_alterKey_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_alterKey_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_Const_alterKey___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_Const_alterKey(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_Const_alterKey_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_Const_alterKey_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_Const_alterKey__cons__perm_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_Const_alterKey__cons__perm_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_modifyKey___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_modifyKey(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_Const_modifyKey___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_Const_modifyKey(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__List_filterMap_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__List_filterMap_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Option_isSome_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Option_isSome_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_eraseList___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Internal_List_eraseList(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__List_getLast_x3f_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__List_getLast_x3f_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Option_getD_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Option_getD_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_minEntry_x3f__cons_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_minEntry_x3f__cons_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_interSmallerFn_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_interSmallerFn_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_getEntry_x3f_match__1_splitter___redArg(lean_object* v_x_87_, lean_object* v_h__1_88_, lean_object* v_h__2_89_){
_start:
{
if (lean_obj_tag(v_x_87_) == 0)
{
lean_object* v___x_90_; lean_object* v___x_91_; 
lean_dec(v_h__2_89_);
v___x_90_ = lean_box(0);
v___x_91_ = lean_apply_1(v_h__1_88_, v___x_90_);
return v___x_91_;
}
else
{
lean_object* v_head_92_; lean_object* v_tail_93_; lean_object* v_fst_94_; lean_object* v_snd_95_; lean_object* v___x_96_; 
lean_dec(v_h__1_88_);
v_head_92_ = lean_ctor_get(v_x_87_, 0);
lean_inc(v_head_92_);
v_tail_93_ = lean_ctor_get(v_x_87_, 1);
lean_inc(v_tail_93_);
lean_dec_ref_known(v_x_87_, 2);
v_fst_94_ = lean_ctor_get(v_head_92_, 0);
lean_inc(v_fst_94_);
v_snd_95_ = lean_ctor_get(v_head_92_, 1);
lean_inc(v_snd_95_);
lean_dec(v_head_92_);
v___x_96_ = lean_apply_3(v_h__2_89_, v_fst_94_, v_snd_95_, v_tail_93_);
return v___x_96_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_getEntry_x3f_match__1_splitter(lean_object* v_00_u03b1_97_, lean_object* v_00_u03b2_98_, lean_object* v_motive_99_, lean_object* v_x_100_, lean_object* v_h__1_101_, lean_object* v_h__2_102_){
_start:
{
if (lean_obj_tag(v_x_100_) == 0)
{
lean_object* v___x_103_; lean_object* v___x_104_; 
lean_dec(v_h__2_102_);
v___x_103_ = lean_box(0);
v___x_104_ = lean_apply_1(v_h__1_101_, v___x_103_);
return v___x_104_;
}
else
{
lean_object* v_head_105_; lean_object* v_tail_106_; lean_object* v_fst_107_; lean_object* v_snd_108_; lean_object* v___x_109_; 
lean_dec(v_h__1_101_);
v_head_105_ = lean_ctor_get(v_x_100_, 0);
lean_inc(v_head_105_);
v_tail_106_ = lean_ctor_get(v_x_100_, 1);
lean_inc(v_tail_106_);
lean_dec_ref_known(v_x_100_, 2);
v_fst_107_ = lean_ctor_get(v_head_105_, 0);
lean_inc(v_fst_107_);
v_snd_108_ = lean_ctor_get(v_head_105_, 1);
lean_inc(v_snd_108_);
lean_dec(v_head_105_);
v___x_109_ = lean_apply_3(v_h__2_102_, v_fst_107_, v_snd_108_, v_tail_106_);
return v___x_109_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_keys_match__1_splitter___redArg(lean_object* v_x_110_, lean_object* v_h__1_111_, lean_object* v_h__2_112_){
_start:
{
if (lean_obj_tag(v_x_110_) == 0)
{
lean_object* v___x_113_; lean_object* v___x_114_; 
lean_dec(v_h__2_112_);
v___x_113_ = lean_box(0);
v___x_114_ = lean_apply_1(v_h__1_111_, v___x_113_);
return v___x_114_;
}
else
{
lean_object* v_head_115_; lean_object* v_tail_116_; lean_object* v_fst_117_; lean_object* v_snd_118_; lean_object* v___x_119_; 
lean_dec(v_h__1_111_);
v_head_115_ = lean_ctor_get(v_x_110_, 0);
lean_inc(v_head_115_);
v_tail_116_ = lean_ctor_get(v_x_110_, 1);
lean_inc(v_tail_116_);
lean_dec_ref_known(v_x_110_, 2);
v_fst_117_ = lean_ctor_get(v_head_115_, 0);
lean_inc(v_fst_117_);
v_snd_118_ = lean_ctor_get(v_head_115_, 1);
lean_inc(v_snd_118_);
lean_dec(v_head_115_);
v___x_119_ = lean_apply_3(v_h__2_112_, v_fst_117_, v_snd_118_, v_tail_116_);
return v___x_119_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_keys_match__1_splitter(lean_object* v_00_u03b1_120_, lean_object* v_00_u03b2_121_, lean_object* v_motive_122_, lean_object* v_x_123_, lean_object* v_h__1_124_, lean_object* v_h__2_125_){
_start:
{
if (lean_obj_tag(v_x_123_) == 0)
{
lean_object* v___x_126_; lean_object* v___x_127_; 
lean_dec(v_h__2_125_);
v___x_126_ = lean_box(0);
v___x_127_ = lean_apply_1(v_h__1_124_, v___x_126_);
return v___x_127_;
}
else
{
lean_object* v_head_128_; lean_object* v_tail_129_; lean_object* v_fst_130_; lean_object* v_snd_131_; lean_object* v___x_132_; 
lean_dec(v_h__1_124_);
v_head_128_ = lean_ctor_get(v_x_123_, 0);
lean_inc(v_head_128_);
v_tail_129_ = lean_ctor_get(v_x_123_, 1);
lean_inc(v_tail_129_);
lean_dec_ref_known(v_x_123_, 2);
v_fst_130_ = lean_ctor_get(v_head_128_, 0);
lean_inc(v_fst_130_);
v_snd_131_ = lean_ctor_get(v_head_128_, 1);
lean_inc(v_snd_131_);
lean_dec(v_head_128_);
v___x_132_ = lean_apply_3(v_h__2_125_, v_fst_130_, v_snd_131_, v_tail_129_);
return v___x_132_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_values_match__1_splitter___redArg(lean_object* v_x_133_, lean_object* v_h__1_134_, lean_object* v_h__2_135_){
_start:
{
if (lean_obj_tag(v_x_133_) == 0)
{
lean_object* v___x_136_; lean_object* v___x_137_; 
lean_dec(v_h__2_135_);
v___x_136_ = lean_box(0);
v___x_137_ = lean_apply_1(v_h__1_134_, v___x_136_);
return v___x_137_;
}
else
{
lean_object* v_head_138_; lean_object* v_tail_139_; lean_object* v_fst_140_; lean_object* v_snd_141_; lean_object* v___x_142_; 
lean_dec(v_h__1_134_);
v_head_138_ = lean_ctor_get(v_x_133_, 0);
lean_inc(v_head_138_);
v_tail_139_ = lean_ctor_get(v_x_133_, 1);
lean_inc(v_tail_139_);
lean_dec_ref_known(v_x_133_, 2);
v_fst_140_ = lean_ctor_get(v_head_138_, 0);
lean_inc(v_fst_140_);
v_snd_141_ = lean_ctor_get(v_head_138_, 1);
lean_inc(v_snd_141_);
lean_dec(v_head_138_);
v___x_142_ = lean_apply_3(v_h__2_135_, v_fst_140_, v_snd_141_, v_tail_139_);
return v___x_142_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_values_match__1_splitter(lean_object* v_00_u03b1_143_, lean_object* v_00_u03b2_144_, lean_object* v_motive_145_, lean_object* v_x_146_, lean_object* v_h__1_147_, lean_object* v_h__2_148_){
_start:
{
if (lean_obj_tag(v_x_146_) == 0)
{
lean_object* v___x_149_; lean_object* v___x_150_; 
lean_dec(v_h__2_148_);
v___x_149_ = lean_box(0);
v___x_150_ = lean_apply_1(v_h__1_147_, v___x_149_);
return v___x_150_;
}
else
{
lean_object* v_head_151_; lean_object* v_tail_152_; lean_object* v_fst_153_; lean_object* v_snd_154_; lean_object* v___x_155_; 
lean_dec(v_h__1_147_);
v_head_151_ = lean_ctor_get(v_x_146_, 0);
lean_inc(v_head_151_);
v_tail_152_ = lean_ctor_get(v_x_146_, 1);
lean_inc(v_tail_152_);
lean_dec_ref_known(v_x_146_, 2);
v_fst_153_ = lean_ctor_get(v_head_151_, 0);
lean_inc(v_fst_153_);
v_snd_154_ = lean_ctor_get(v_head_151_, 1);
lean_inc(v_snd_154_);
lean_dec(v_head_151_);
v___x_155_ = lean_apply_3(v_h__2_148_, v_fst_153_, v_snd_154_, v_tail_152_);
return v___x_155_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValue_x3f___redArg(lean_object* v_inst_156_, lean_object* v_a_157_, lean_object* v_x_158_){
_start:
{
if (lean_obj_tag(v_x_158_) == 0)
{
lean_object* v___x_159_; 
lean_dec(v_a_157_);
lean_dec_ref(v_inst_156_);
v___x_159_ = lean_box(0);
return v___x_159_;
}
else
{
lean_object* v_head_160_; lean_object* v_tail_161_; lean_object* v_fst_162_; lean_object* v_snd_163_; lean_object* v___x_164_; uint8_t v___x_165_; 
v_head_160_ = lean_ctor_get(v_x_158_, 0);
lean_inc(v_head_160_);
v_tail_161_ = lean_ctor_get(v_x_158_, 1);
lean_inc(v_tail_161_);
lean_dec_ref_known(v_x_158_, 2);
v_fst_162_ = lean_ctor_get(v_head_160_, 0);
lean_inc(v_fst_162_);
v_snd_163_ = lean_ctor_get(v_head_160_, 1);
lean_inc(v_snd_163_);
lean_dec(v_head_160_);
lean_inc_ref(v_inst_156_);
lean_inc(v_a_157_);
v___x_164_ = lean_apply_2(v_inst_156_, v_fst_162_, v_a_157_);
v___x_165_ = lean_unbox(v___x_164_);
if (v___x_165_ == 0)
{
lean_dec(v_snd_163_);
v_x_158_ = v_tail_161_;
goto _start;
}
else
{
lean_object* v___x_167_; 
lean_dec(v_tail_161_);
lean_dec(v_a_157_);
lean_dec_ref(v_inst_156_);
v___x_167_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_167_, 0, v_snd_163_);
return v___x_167_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValue_x3f(lean_object* v_00_u03b1_168_, lean_object* v_00_u03b2_169_, lean_object* v_inst_170_, lean_object* v_a_171_, lean_object* v_x_172_){
_start:
{
lean_object* v___x_173_; 
v___x_173_ = l_Std_Internal_List_getValue_x3f___redArg(v_inst_170_, v_a_171_, v_x_172_);
return v___x_173_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_getValue_x3f_match__1_splitter___redArg(lean_object* v_x_174_, lean_object* v_h__1_175_, lean_object* v_h__2_176_){
_start:
{
if (lean_obj_tag(v_x_174_) == 0)
{
lean_object* v___x_177_; lean_object* v___x_178_; 
lean_dec(v_h__2_176_);
v___x_177_ = lean_box(0);
v___x_178_ = lean_apply_1(v_h__1_175_, v___x_177_);
return v___x_178_;
}
else
{
lean_object* v_head_179_; lean_object* v_tail_180_; lean_object* v_fst_181_; lean_object* v_snd_182_; lean_object* v___x_183_; 
lean_dec(v_h__1_175_);
v_head_179_ = lean_ctor_get(v_x_174_, 0);
lean_inc(v_head_179_);
v_tail_180_ = lean_ctor_get(v_x_174_, 1);
lean_inc(v_tail_180_);
lean_dec_ref_known(v_x_174_, 2);
v_fst_181_ = lean_ctor_get(v_head_179_, 0);
lean_inc(v_fst_181_);
v_snd_182_ = lean_ctor_get(v_head_179_, 1);
lean_inc(v_snd_182_);
lean_dec(v_head_179_);
v___x_183_ = lean_apply_3(v_h__2_176_, v_fst_181_, v_snd_182_, v_tail_180_);
return v___x_183_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_getValue_x3f_match__1_splitter(lean_object* v_00_u03b1_184_, lean_object* v_00_u03b2_185_, lean_object* v_motive_186_, lean_object* v_x_187_, lean_object* v_h__1_188_, lean_object* v_h__2_189_){
_start:
{
if (lean_obj_tag(v_x_187_) == 0)
{
lean_object* v___x_190_; lean_object* v___x_191_; 
lean_dec(v_h__2_189_);
v___x_190_ = lean_box(0);
v___x_191_ = lean_apply_1(v_h__1_188_, v___x_190_);
return v___x_191_;
}
else
{
lean_object* v_head_192_; lean_object* v_tail_193_; lean_object* v_fst_194_; lean_object* v_snd_195_; lean_object* v___x_196_; 
lean_dec(v_h__1_188_);
v_head_192_ = lean_ctor_get(v_x_187_, 0);
lean_inc(v_head_192_);
v_tail_193_ = lean_ctor_get(v_x_187_, 1);
lean_inc(v_tail_193_);
lean_dec_ref_known(v_x_187_, 2);
v_fst_194_ = lean_ctor_get(v_head_192_, 0);
lean_inc(v_fst_194_);
v_snd_195_ = lean_ctor_get(v_head_192_, 1);
lean_inc(v_snd_195_);
lean_dec(v_head_192_);
v___x_196_ = lean_apply_3(v_h__2_189_, v_fst_194_, v_snd_195_, v_tail_193_);
return v___x_196_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCast_x3f___redArg(lean_object* v_inst_197_, lean_object* v_a_198_, lean_object* v_x_199_){
_start:
{
if (lean_obj_tag(v_x_199_) == 0)
{
lean_object* v___x_200_; 
lean_dec(v_a_198_);
lean_dec_ref(v_inst_197_);
v___x_200_ = lean_box(0);
return v___x_200_;
}
else
{
lean_object* v_head_201_; lean_object* v_tail_202_; lean_object* v_fst_203_; lean_object* v_snd_204_; lean_object* v___x_205_; uint8_t v___x_206_; 
v_head_201_ = lean_ctor_get(v_x_199_, 0);
lean_inc(v_head_201_);
v_tail_202_ = lean_ctor_get(v_x_199_, 1);
lean_inc(v_tail_202_);
lean_dec_ref_known(v_x_199_, 2);
v_fst_203_ = lean_ctor_get(v_head_201_, 0);
lean_inc(v_fst_203_);
v_snd_204_ = lean_ctor_get(v_head_201_, 1);
lean_inc(v_snd_204_);
lean_dec(v_head_201_);
lean_inc_ref(v_inst_197_);
lean_inc(v_a_198_);
v___x_205_ = lean_apply_2(v_inst_197_, v_fst_203_, v_a_198_);
v___x_206_ = lean_unbox(v___x_205_);
if (v___x_206_ == 0)
{
lean_dec(v_snd_204_);
v_x_199_ = v_tail_202_;
goto _start;
}
else
{
lean_object* v___x_208_; 
lean_dec(v_tail_202_);
lean_dec(v_a_198_);
lean_dec_ref(v_inst_197_);
v___x_208_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_208_, 0, v_snd_204_);
return v___x_208_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCast_x3f(lean_object* v_00_u03b1_209_, lean_object* v_00_u03b2_210_, lean_object* v_inst_211_, lean_object* v_inst_212_, lean_object* v_a_213_, lean_object* v_x_214_){
_start:
{
lean_object* v___x_215_; 
v___x_215_ = l_Std_Internal_List_getValueCast_x3f___redArg(v_inst_211_, v_a_213_, v_x_214_);
return v___x_215_;
}
}
LEAN_EXPORT uint8_t l_Std_Internal_List_beqModel___redArg___lam__0(lean_object* v_inst_216_, lean_object* v_inst_217_, lean_object* v_l_u2082_218_, lean_object* v_x_219_){
_start:
{
lean_object* v_fst_220_; lean_object* v_snd_221_; lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; uint8_t v___x_225_; 
v_fst_220_ = lean_ctor_get(v_x_219_, 0);
lean_inc_n(v_fst_220_, 2);
v_snd_221_ = lean_ctor_get(v_x_219_, 1);
lean_inc(v_snd_221_);
lean_dec_ref(v_x_219_);
v___x_222_ = lean_apply_1(v_inst_216_, v_fst_220_);
v___x_223_ = l_Std_Internal_List_getValueCast_x3f___redArg(v_inst_217_, v_fst_220_, v_l_u2082_218_);
v___x_224_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_224_, 0, v_snd_221_);
v___x_225_ = l_instBEqOption_beq___redArg(v___x_222_, v___x_223_, v___x_224_);
return v___x_225_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_beqModel___redArg___lam__0___boxed(lean_object* v_inst_226_, lean_object* v_inst_227_, lean_object* v_l_u2082_228_, lean_object* v_x_229_){
_start:
{
uint8_t v_res_230_; lean_object* v_r_231_; 
v_res_230_ = l_Std_Internal_List_beqModel___redArg___lam__0(v_inst_226_, v_inst_227_, v_l_u2082_228_, v_x_229_);
v_r_231_ = lean_box(v_res_230_);
return v_r_231_;
}
}
LEAN_EXPORT uint8_t l_Std_Internal_List_beqModel___redArg(lean_object* v_inst_232_, lean_object* v_inst_233_, lean_object* v_l_u2081_234_, lean_object* v_l_u2082_235_){
_start:
{
lean_object* v___x_236_; lean_object* v___x_237_; uint8_t v___x_238_; 
v___x_236_ = l_List_lengthTR___redArg(v_l_u2081_234_);
v___x_237_ = l_List_lengthTR___redArg(v_l_u2082_235_);
v___x_238_ = lean_nat_dec_eq(v___x_236_, v___x_237_);
lean_dec(v___x_237_);
lean_dec(v___x_236_);
if (v___x_238_ == 0)
{
lean_dec(v_l_u2082_235_);
lean_dec(v_l_u2081_234_);
lean_dec_ref(v_inst_233_);
lean_dec_ref(v_inst_232_);
return v___x_238_;
}
else
{
lean_object* v___f_239_; uint8_t v___x_240_; 
v___f_239_ = lean_alloc_closure((void*)(l_Std_Internal_List_beqModel___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_239_, 0, v_inst_233_);
lean_closure_set(v___f_239_, 1, v_inst_232_);
lean_closure_set(v___f_239_, 2, v_l_u2082_235_);
v___x_240_ = l_List_all___redArg(v_l_u2081_234_, v___f_239_);
return v___x_240_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_beqModel___redArg___boxed(lean_object* v_inst_241_, lean_object* v_inst_242_, lean_object* v_l_u2081_243_, lean_object* v_l_u2082_244_){
_start:
{
uint8_t v_res_245_; lean_object* v_r_246_; 
v_res_245_ = l_Std_Internal_List_beqModel___redArg(v_inst_241_, v_inst_242_, v_l_u2081_243_, v_l_u2082_244_);
v_r_246_ = lean_box(v_res_245_);
return v_r_246_;
}
}
LEAN_EXPORT uint8_t l_Std_Internal_List_beqModel(lean_object* v_00_u03b1_247_, lean_object* v_00_u03b2_248_, lean_object* v_inst_249_, lean_object* v_inst_250_, lean_object* v_inst_251_, lean_object* v_l_u2081_252_, lean_object* v_l_u2082_253_){
_start:
{
uint8_t v___x_254_; 
v___x_254_ = l_Std_Internal_List_beqModel___redArg(v_inst_249_, v_inst_251_, v_l_u2081_252_, v_l_u2082_253_);
return v___x_254_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_beqModel___boxed(lean_object* v_00_u03b1_255_, lean_object* v_00_u03b2_256_, lean_object* v_inst_257_, lean_object* v_inst_258_, lean_object* v_inst_259_, lean_object* v_l_u2081_260_, lean_object* v_l_u2082_261_){
_start:
{
uint8_t v_res_262_; lean_object* v_r_263_; 
v_res_262_ = l_Std_Internal_List_beqModel(v_00_u03b1_255_, v_00_u03b2_256_, v_inst_257_, v_inst_258_, v_inst_259_, v_l_u2081_260_, v_l_u2082_261_);
v_r_263_ = lean_box(v_res_262_);
return v_r_263_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_getValueCast_x3f_match__1_splitter___redArg(lean_object* v_x_264_, lean_object* v_h__1_265_, lean_object* v_h__2_266_){
_start:
{
if (lean_obj_tag(v_x_264_) == 0)
{
lean_object* v___x_267_; lean_object* v___x_268_; 
lean_dec(v_h__2_266_);
v___x_267_ = lean_box(0);
v___x_268_ = lean_apply_1(v_h__1_265_, v___x_267_);
return v___x_268_;
}
else
{
lean_object* v_head_269_; lean_object* v_tail_270_; lean_object* v_fst_271_; lean_object* v_snd_272_; lean_object* v___x_273_; 
lean_dec(v_h__1_265_);
v_head_269_ = lean_ctor_get(v_x_264_, 0);
lean_inc(v_head_269_);
v_tail_270_ = lean_ctor_get(v_x_264_, 1);
lean_inc(v_tail_270_);
lean_dec_ref_known(v_x_264_, 2);
v_fst_271_ = lean_ctor_get(v_head_269_, 0);
lean_inc(v_fst_271_);
v_snd_272_ = lean_ctor_get(v_head_269_, 1);
lean_inc(v_snd_272_);
lean_dec(v_head_269_);
v___x_273_ = lean_apply_3(v_h__2_266_, v_fst_271_, v_snd_272_, v_tail_270_);
return v___x_273_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_getValueCast_x3f_match__1_splitter(lean_object* v_00_u03b1_274_, lean_object* v_00_u03b2_275_, lean_object* v_motive_276_, lean_object* v_x_277_, lean_object* v_h__1_278_, lean_object* v_h__2_279_){
_start:
{
if (lean_obj_tag(v_x_277_) == 0)
{
lean_object* v___x_280_; lean_object* v___x_281_; 
lean_dec(v_h__2_279_);
v___x_280_ = lean_box(0);
v___x_281_ = lean_apply_1(v_h__1_278_, v___x_280_);
return v___x_281_;
}
else
{
lean_object* v_head_282_; lean_object* v_tail_283_; lean_object* v_fst_284_; lean_object* v_snd_285_; lean_object* v___x_286_; 
lean_dec(v_h__1_278_);
v_head_282_ = lean_ctor_get(v_x_277_, 0);
lean_inc(v_head_282_);
v_tail_283_ = lean_ctor_get(v_x_277_, 1);
lean_inc(v_tail_283_);
lean_dec_ref_known(v_x_277_, 2);
v_fst_284_ = lean_ctor_get(v_head_282_, 0);
lean_inc(v_fst_284_);
v_snd_285_ = lean_ctor_get(v_head_282_, 1);
lean_inc(v_snd_285_);
lean_dec(v_head_282_);
v___x_286_ = lean_apply_3(v_h__2_279_, v_fst_284_, v_snd_285_, v_tail_283_);
return v___x_286_;
}
}
}
LEAN_EXPORT uint8_t l_Std_Internal_List_Const_beqModel___redArg___lam__0(lean_object* v_inst_287_, lean_object* v_l_u2082_288_, lean_object* v_inst_289_, lean_object* v_x_290_){
_start:
{
lean_object* v_fst_291_; lean_object* v_snd_292_; lean_object* v___x_293_; lean_object* v___x_294_; uint8_t v___x_295_; 
v_fst_291_ = lean_ctor_get(v_x_290_, 0);
lean_inc(v_fst_291_);
v_snd_292_ = lean_ctor_get(v_x_290_, 1);
lean_inc(v_snd_292_);
lean_dec_ref(v_x_290_);
v___x_293_ = l_Std_Internal_List_getValue_x3f___redArg(v_inst_287_, v_fst_291_, v_l_u2082_288_);
v___x_294_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_294_, 0, v_snd_292_);
v___x_295_ = l_instBEqOption_beq___redArg(v_inst_289_, v___x_293_, v___x_294_);
return v___x_295_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_Const_beqModel___redArg___lam__0___boxed(lean_object* v_inst_296_, lean_object* v_l_u2082_297_, lean_object* v_inst_298_, lean_object* v_x_299_){
_start:
{
uint8_t v_res_300_; lean_object* v_r_301_; 
v_res_300_ = l_Std_Internal_List_Const_beqModel___redArg___lam__0(v_inst_296_, v_l_u2082_297_, v_inst_298_, v_x_299_);
v_r_301_ = lean_box(v_res_300_);
return v_r_301_;
}
}
LEAN_EXPORT uint8_t l_Std_Internal_List_Const_beqModel___redArg(lean_object* v_inst_302_, lean_object* v_inst_303_, lean_object* v_l_u2081_304_, lean_object* v_l_u2082_305_){
_start:
{
lean_object* v___x_306_; lean_object* v___x_307_; uint8_t v___x_308_; 
v___x_306_ = l_List_lengthTR___redArg(v_l_u2081_304_);
v___x_307_ = l_List_lengthTR___redArg(v_l_u2082_305_);
v___x_308_ = lean_nat_dec_eq(v___x_306_, v___x_307_);
lean_dec(v___x_307_);
lean_dec(v___x_306_);
if (v___x_308_ == 0)
{
lean_dec(v_l_u2082_305_);
lean_dec(v_l_u2081_304_);
lean_dec_ref(v_inst_303_);
lean_dec_ref(v_inst_302_);
return v___x_308_;
}
else
{
lean_object* v___f_309_; uint8_t v___x_310_; 
v___f_309_ = lean_alloc_closure((void*)(l_Std_Internal_List_Const_beqModel___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_309_, 0, v_inst_302_);
lean_closure_set(v___f_309_, 1, v_l_u2082_305_);
lean_closure_set(v___f_309_, 2, v_inst_303_);
v___x_310_ = l_List_all___redArg(v_l_u2081_304_, v___f_309_);
return v___x_310_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_Const_beqModel___redArg___boxed(lean_object* v_inst_311_, lean_object* v_inst_312_, lean_object* v_l_u2081_313_, lean_object* v_l_u2082_314_){
_start:
{
uint8_t v_res_315_; lean_object* v_r_316_; 
v_res_315_ = l_Std_Internal_List_Const_beqModel___redArg(v_inst_311_, v_inst_312_, v_l_u2081_313_, v_l_u2082_314_);
v_r_316_ = lean_box(v_res_315_);
return v_r_316_;
}
}
LEAN_EXPORT uint8_t l_Std_Internal_List_Const_beqModel(lean_object* v_00_u03b1_317_, lean_object* v_00_u03b2_318_, lean_object* v_inst_319_, lean_object* v_inst_320_, lean_object* v_l_u2081_321_, lean_object* v_l_u2082_322_){
_start:
{
uint8_t v___x_323_; 
v___x_323_ = l_Std_Internal_List_Const_beqModel___redArg(v_inst_319_, v_inst_320_, v_l_u2081_321_, v_l_u2082_322_);
return v___x_323_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_Const_beqModel___boxed(lean_object* v_00_u03b1_324_, lean_object* v_00_u03b2_325_, lean_object* v_inst_326_, lean_object* v_inst_327_, lean_object* v_l_u2081_328_, lean_object* v_l_u2082_329_){
_start:
{
uint8_t v_res_330_; lean_object* v_r_331_; 
v_res_330_ = l_Std_Internal_List_Const_beqModel(v_00_u03b1_324_, v_00_u03b2_325_, v_inst_326_, v_inst_327_, v_l_u2081_328_, v_l_u2082_329_);
v_r_331_ = lean_box(v_res_330_);
return v_r_331_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_Option_dmap___redArg(lean_object* v_x_332_, lean_object* v_x_333_){
_start:
{
if (lean_obj_tag(v_x_332_) == 0)
{
lean_object* v___x_334_; 
lean_dec(v_x_333_);
v___x_334_ = lean_box(0);
return v___x_334_;
}
else
{
lean_object* v_val_335_; lean_object* v___x_337_; uint8_t v_isShared_338_; uint8_t v_isSharedCheck_343_; 
v_val_335_ = lean_ctor_get(v_x_332_, 0);
v_isSharedCheck_343_ = !lean_is_exclusive(v_x_332_);
if (v_isSharedCheck_343_ == 0)
{
v___x_337_ = v_x_332_;
v_isShared_338_ = v_isSharedCheck_343_;
goto v_resetjp_336_;
}
else
{
lean_inc(v_val_335_);
lean_dec(v_x_332_);
v___x_337_ = lean_box(0);
v_isShared_338_ = v_isSharedCheck_343_;
goto v_resetjp_336_;
}
v_resetjp_336_:
{
lean_object* v___x_339_; lean_object* v___x_341_; 
v___x_339_ = lean_apply_2(v_x_333_, v_val_335_, lean_box(0));
if (v_isShared_338_ == 0)
{
lean_ctor_set(v___x_337_, 0, v___x_339_);
v___x_341_ = v___x_337_;
goto v_reusejp_340_;
}
else
{
lean_object* v_reuseFailAlloc_342_; 
v_reuseFailAlloc_342_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_342_, 0, v___x_339_);
v___x_341_ = v_reuseFailAlloc_342_;
goto v_reusejp_340_;
}
v_reusejp_340_:
{
return v___x_341_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_Option_dmap(lean_object* v_00_u03b1_344_, lean_object* v_00_u03b2_345_, lean_object* v_x_346_, lean_object* v_x_347_){
_start:
{
lean_object* v___x_348_; 
v___x_348_ = l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_Option_dmap___redArg(v_x_346_, v_x_347_);
return v___x_348_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_Option_dmap_match__1_splitter___redArg(lean_object* v_x_349_, lean_object* v_x_350_, lean_object* v_h__1_351_, lean_object* v_h__2_352_){
_start:
{
if (lean_obj_tag(v_x_349_) == 0)
{
lean_object* v___x_353_; 
lean_dec(v_h__2_352_);
v___x_353_ = lean_apply_1(v_h__1_351_, v_x_350_);
return v___x_353_;
}
else
{
lean_object* v_val_354_; lean_object* v___x_355_; 
lean_dec(v_h__1_351_);
v_val_354_ = lean_ctor_get(v_x_349_, 0);
lean_inc(v_val_354_);
lean_dec_ref_known(v_x_349_, 1);
v___x_355_ = lean_apply_2(v_h__2_352_, v_val_354_, v_x_350_);
return v___x_355_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_Option_dmap_match__1_splitter(lean_object* v_00_u03b1_356_, lean_object* v_00_u03b2_357_, lean_object* v_motive_358_, lean_object* v_x_359_, lean_object* v_x_360_, lean_object* v_h__1_361_, lean_object* v_h__2_362_){
_start:
{
if (lean_obj_tag(v_x_359_) == 0)
{
lean_object* v___x_363_; 
lean_dec(v_h__2_362_);
v___x_363_ = lean_apply_1(v_h__1_361_, v_x_360_);
return v___x_363_;
}
else
{
lean_object* v_val_364_; lean_object* v___x_365_; 
lean_dec(v_h__1_361_);
v_val_364_ = lean_ctor_get(v_x_359_, 0);
lean_inc(v_val_364_);
lean_dec_ref_known(v_x_359_, 1);
v___x_365_ = lean_apply_2(v_h__2_362_, v_val_364_, v_x_360_);
return v___x_365_;
}
}
}
LEAN_EXPORT uint8_t l_Std_Internal_List_containsKey___redArg(lean_object* v_inst_366_, lean_object* v_a_367_, lean_object* v_x_368_){
_start:
{
if (lean_obj_tag(v_x_368_) == 0)
{
uint8_t v___x_369_; 
lean_dec(v_a_367_);
lean_dec_ref(v_inst_366_);
v___x_369_ = 0;
return v___x_369_;
}
else
{
lean_object* v_head_370_; lean_object* v_tail_371_; lean_object* v_fst_372_; lean_object* v___x_373_; uint8_t v___x_374_; 
v_head_370_ = lean_ctor_get(v_x_368_, 0);
lean_inc(v_head_370_);
v_tail_371_ = lean_ctor_get(v_x_368_, 1);
lean_inc(v_tail_371_);
lean_dec_ref_known(v_x_368_, 2);
v_fst_372_ = lean_ctor_get(v_head_370_, 0);
lean_inc(v_fst_372_);
lean_dec(v_head_370_);
lean_inc_ref(v_inst_366_);
lean_inc(v_a_367_);
v___x_373_ = lean_apply_2(v_inst_366_, v_fst_372_, v_a_367_);
v___x_374_ = lean_unbox(v___x_373_);
if (v___x_374_ == 0)
{
v_x_368_ = v_tail_371_;
goto _start;
}
else
{
uint8_t v___x_376_; 
lean_dec(v_tail_371_);
lean_dec(v_a_367_);
lean_dec_ref(v_inst_366_);
v___x_376_ = lean_unbox(v___x_373_);
return v___x_376_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_containsKey___redArg___boxed(lean_object* v_inst_377_, lean_object* v_a_378_, lean_object* v_x_379_){
_start:
{
uint8_t v_res_380_; lean_object* v_r_381_; 
v_res_380_ = l_Std_Internal_List_containsKey___redArg(v_inst_377_, v_a_378_, v_x_379_);
v_r_381_ = lean_box(v_res_380_);
return v_r_381_;
}
}
LEAN_EXPORT uint8_t l_Std_Internal_List_containsKey(lean_object* v_00_u03b1_382_, lean_object* v_00_u03b2_383_, lean_object* v_inst_384_, lean_object* v_a_385_, lean_object* v_x_386_){
_start:
{
uint8_t v___x_387_; 
v___x_387_ = l_Std_Internal_List_containsKey___redArg(v_inst_384_, v_a_385_, v_x_386_);
return v___x_387_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_containsKey___boxed(lean_object* v_00_u03b1_388_, lean_object* v_00_u03b2_389_, lean_object* v_inst_390_, lean_object* v_a_391_, lean_object* v_x_392_){
_start:
{
uint8_t v_res_393_; lean_object* v_r_394_; 
v_res_393_ = l_Std_Internal_List_containsKey(v_00_u03b1_388_, v_00_u03b2_389_, v_inst_390_, v_a_391_, v_x_392_);
v_r_394_ = lean_box(v_res_393_);
return v_r_394_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getEntry___redArg(lean_object* v_inst_395_, lean_object* v_a_396_, lean_object* v_l_397_){
_start:
{
lean_object* v___x_398_; lean_object* v_val_399_; 
v___x_398_ = l_Std_Internal_List_getEntry_x3f___redArg(v_inst_395_, v_a_396_, v_l_397_);
v_val_399_ = lean_ctor_get(v___x_398_, 0);
lean_inc(v_val_399_);
lean_dec(v___x_398_);
return v_val_399_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getEntry(lean_object* v_00_u03b1_400_, lean_object* v_00_u03b2_401_, lean_object* v_inst_402_, lean_object* v_a_403_, lean_object* v_l_404_, lean_object* v_h_405_){
_start:
{
lean_object* v___x_406_; 
v___x_406_ = l_Std_Internal_List_getEntry___redArg(v_inst_402_, v_a_403_, v_l_404_);
return v___x_406_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValue___redArg(lean_object* v_inst_407_, lean_object* v_a_408_, lean_object* v_l_409_){
_start:
{
lean_object* v___x_410_; lean_object* v_val_411_; 
v___x_410_ = l_Std_Internal_List_getValue_x3f___redArg(v_inst_407_, v_a_408_, v_l_409_);
v_val_411_ = lean_ctor_get(v___x_410_, 0);
lean_inc(v_val_411_);
lean_dec(v___x_410_);
return v_val_411_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValue(lean_object* v_00_u03b1_412_, lean_object* v_00_u03b2_413_, lean_object* v_inst_414_, lean_object* v_a_415_, lean_object* v_l_416_, lean_object* v_h_417_){
_start:
{
lean_object* v___x_418_; 
v___x_418_ = l_Std_Internal_List_getValue___redArg(v_inst_414_, v_a_415_, v_l_416_);
return v___x_418_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCast___redArg(lean_object* v_inst_419_, lean_object* v_a_420_, lean_object* v_l_421_){
_start:
{
lean_object* v___x_422_; lean_object* v_val_423_; 
v___x_422_ = l_Std_Internal_List_getValueCast_x3f___redArg(v_inst_419_, v_a_420_, v_l_421_);
v_val_423_ = lean_ctor_get(v___x_422_, 0);
lean_inc(v_val_423_);
lean_dec(v___x_422_);
return v_val_423_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCast(lean_object* v_00_u03b1_424_, lean_object* v_00_u03b2_425_, lean_object* v_inst_426_, lean_object* v_inst_427_, lean_object* v_a_428_, lean_object* v_l_429_, lean_object* v_h_430_){
_start:
{
lean_object* v___x_431_; 
v___x_431_ = l_Std_Internal_List_getValueCast___redArg(v_inst_426_, v_a_428_, v_l_429_);
return v___x_431_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCastD___redArg(lean_object* v_inst_432_, lean_object* v_a_433_, lean_object* v_l_434_, lean_object* v_fallback_435_){
_start:
{
lean_object* v___x_436_; 
v___x_436_ = l_Std_Internal_List_getValueCast_x3f___redArg(v_inst_432_, v_a_433_, v_l_434_);
if (lean_obj_tag(v___x_436_) == 0)
{
lean_inc(v_fallback_435_);
return v_fallback_435_;
}
else
{
lean_object* v_val_437_; 
v_val_437_ = lean_ctor_get(v___x_436_, 0);
lean_inc(v_val_437_);
lean_dec_ref_known(v___x_436_, 1);
return v_val_437_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCastD___redArg___boxed(lean_object* v_inst_438_, lean_object* v_a_439_, lean_object* v_l_440_, lean_object* v_fallback_441_){
_start:
{
lean_object* v_res_442_; 
v_res_442_ = l_Std_Internal_List_getValueCastD___redArg(v_inst_438_, v_a_439_, v_l_440_, v_fallback_441_);
lean_dec(v_fallback_441_);
return v_res_442_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCastD(lean_object* v_00_u03b1_443_, lean_object* v_00_u03b2_444_, lean_object* v_inst_445_, lean_object* v_inst_446_, lean_object* v_a_447_, lean_object* v_l_448_, lean_object* v_fallback_449_){
_start:
{
lean_object* v___x_450_; 
v___x_450_ = l_Std_Internal_List_getValueCastD___redArg(v_inst_445_, v_a_447_, v_l_448_, v_fallback_449_);
return v___x_450_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCastD___boxed(lean_object* v_00_u03b1_451_, lean_object* v_00_u03b2_452_, lean_object* v_inst_453_, lean_object* v_inst_454_, lean_object* v_a_455_, lean_object* v_l_456_, lean_object* v_fallback_457_){
_start:
{
lean_object* v_res_458_; 
v_res_458_ = l_Std_Internal_List_getValueCastD(v_00_u03b1_451_, v_00_u03b2_452_, v_inst_453_, v_inst_454_, v_a_455_, v_l_456_, v_fallback_457_);
lean_dec(v_fallback_457_);
return v_res_458_;
}
}
static lean_object* _init_l_Std_Internal_List_getValueCast_x21___redArg___closed__3(void){
_start:
{
lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; 
v___x_462_ = ((lean_object*)(l_Std_Internal_List_getValueCast_x21___redArg___closed__2));
v___x_463_ = lean_unsigned_to_nat(14u);
v___x_464_ = lean_unsigned_to_nat(22u);
v___x_465_ = ((lean_object*)(l_Std_Internal_List_getValueCast_x21___redArg___closed__1));
v___x_466_ = ((lean_object*)(l_Std_Internal_List_getValueCast_x21___redArg___closed__0));
v___x_467_ = l_mkPanicMessageWithDecl(v___x_466_, v___x_465_, v___x_464_, v___x_463_, v___x_462_);
return v___x_467_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCast_x21___redArg(lean_object* v_inst_468_, lean_object* v_a_469_, lean_object* v_inst_470_, lean_object* v_l_471_){
_start:
{
lean_object* v___x_472_; 
v___x_472_ = l_Std_Internal_List_getValueCast_x3f___redArg(v_inst_468_, v_a_469_, v_l_471_);
if (lean_obj_tag(v___x_472_) == 0)
{
lean_object* v___x_473_; lean_object* v___x_474_; 
v___x_473_ = lean_obj_once(&l_Std_Internal_List_getValueCast_x21___redArg___closed__3, &l_Std_Internal_List_getValueCast_x21___redArg___closed__3_once, _init_l_Std_Internal_List_getValueCast_x21___redArg___closed__3);
v___x_474_ = l_panic___redArg(v_inst_470_, v___x_473_);
return v___x_474_;
}
else
{
lean_object* v_val_475_; 
v_val_475_ = lean_ctor_get(v___x_472_, 0);
lean_inc(v_val_475_);
lean_dec_ref_known(v___x_472_, 1);
return v_val_475_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCast_x21___redArg___boxed(lean_object* v_inst_476_, lean_object* v_a_477_, lean_object* v_inst_478_, lean_object* v_l_479_){
_start:
{
lean_object* v_res_480_; 
v_res_480_ = l_Std_Internal_List_getValueCast_x21___redArg(v_inst_476_, v_a_477_, v_inst_478_, v_l_479_);
lean_dec(v_inst_478_);
return v_res_480_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCast_x21(lean_object* v_00_u03b1_481_, lean_object* v_00_u03b2_482_, lean_object* v_inst_483_, lean_object* v_inst_484_, lean_object* v_a_485_, lean_object* v_inst_486_, lean_object* v_l_487_){
_start:
{
lean_object* v___x_488_; 
v___x_488_ = l_Std_Internal_List_getValueCast_x21___redArg(v_inst_483_, v_a_485_, v_inst_486_, v_l_487_);
return v___x_488_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueCast_x21___boxed(lean_object* v_00_u03b1_489_, lean_object* v_00_u03b2_490_, lean_object* v_inst_491_, lean_object* v_inst_492_, lean_object* v_a_493_, lean_object* v_inst_494_, lean_object* v_l_495_){
_start:
{
lean_object* v_res_496_; 
v_res_496_ = l_Std_Internal_List_getValueCast_x21(v_00_u03b1_489_, v_00_u03b2_490_, v_inst_491_, v_inst_492_, v_a_493_, v_inst_494_, v_l_495_);
lean_dec(v_inst_494_);
return v_res_496_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueD___redArg(lean_object* v_inst_497_, lean_object* v_a_498_, lean_object* v_l_499_, lean_object* v_fallback_500_){
_start:
{
lean_object* v___x_501_; 
v___x_501_ = l_Std_Internal_List_getValue_x3f___redArg(v_inst_497_, v_a_498_, v_l_499_);
if (lean_obj_tag(v___x_501_) == 0)
{
lean_inc(v_fallback_500_);
return v_fallback_500_;
}
else
{
lean_object* v_val_502_; 
v_val_502_ = lean_ctor_get(v___x_501_, 0);
lean_inc(v_val_502_);
lean_dec_ref_known(v___x_501_, 1);
return v_val_502_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueD___redArg___boxed(lean_object* v_inst_503_, lean_object* v_a_504_, lean_object* v_l_505_, lean_object* v_fallback_506_){
_start:
{
lean_object* v_res_507_; 
v_res_507_ = l_Std_Internal_List_getValueD___redArg(v_inst_503_, v_a_504_, v_l_505_, v_fallback_506_);
lean_dec(v_fallback_506_);
return v_res_507_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueD(lean_object* v_00_u03b1_508_, lean_object* v_00_u03b2_509_, lean_object* v_inst_510_, lean_object* v_a_511_, lean_object* v_l_512_, lean_object* v_fallback_513_){
_start:
{
lean_object* v___x_514_; 
v___x_514_ = l_Std_Internal_List_getValueD___redArg(v_inst_510_, v_a_511_, v_l_512_, v_fallback_513_);
return v___x_514_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValueD___boxed(lean_object* v_00_u03b1_515_, lean_object* v_00_u03b2_516_, lean_object* v_inst_517_, lean_object* v_a_518_, lean_object* v_l_519_, lean_object* v_fallback_520_){
_start:
{
lean_object* v_res_521_; 
v_res_521_ = l_Std_Internal_List_getValueD(v_00_u03b1_515_, v_00_u03b2_516_, v_inst_517_, v_a_518_, v_l_519_, v_fallback_520_);
lean_dec(v_fallback_520_);
return v_res_521_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValue_x21___redArg(lean_object* v_inst_522_, lean_object* v_inst_523_, lean_object* v_a_524_, lean_object* v_l_525_){
_start:
{
lean_object* v___x_526_; 
v___x_526_ = l_Std_Internal_List_getValue_x3f___redArg(v_inst_522_, v_a_524_, v_l_525_);
if (lean_obj_tag(v___x_526_) == 0)
{
lean_object* v___x_527_; lean_object* v___x_528_; 
v___x_527_ = lean_obj_once(&l_Std_Internal_List_getValueCast_x21___redArg___closed__3, &l_Std_Internal_List_getValueCast_x21___redArg___closed__3_once, _init_l_Std_Internal_List_getValueCast_x21___redArg___closed__3);
v___x_528_ = l_panic___redArg(v_inst_523_, v___x_527_);
return v___x_528_;
}
else
{
lean_object* v_val_529_; 
v_val_529_ = lean_ctor_get(v___x_526_, 0);
lean_inc(v_val_529_);
lean_dec_ref_known(v___x_526_, 1);
return v_val_529_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValue_x21___redArg___boxed(lean_object* v_inst_530_, lean_object* v_inst_531_, lean_object* v_a_532_, lean_object* v_l_533_){
_start:
{
lean_object* v_res_534_; 
v_res_534_ = l_Std_Internal_List_getValue_x21___redArg(v_inst_530_, v_inst_531_, v_a_532_, v_l_533_);
lean_dec(v_inst_531_);
return v_res_534_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValue_x21(lean_object* v_00_u03b1_535_, lean_object* v_00_u03b2_536_, lean_object* v_inst_537_, lean_object* v_inst_538_, lean_object* v_a_539_, lean_object* v_l_540_){
_start:
{
lean_object* v___x_541_; 
v___x_541_ = l_Std_Internal_List_getValue_x21___redArg(v_inst_537_, v_inst_538_, v_a_539_, v_l_540_);
return v___x_541_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getValue_x21___boxed(lean_object* v_00_u03b1_542_, lean_object* v_00_u03b2_543_, lean_object* v_inst_544_, lean_object* v_inst_545_, lean_object* v_a_546_, lean_object* v_l_547_){
_start:
{
lean_object* v_res_548_; 
v_res_548_ = l_Std_Internal_List_getValue_x21(v_00_u03b1_542_, v_00_u03b2_543_, v_inst_544_, v_inst_545_, v_a_546_, v_l_547_);
lean_dec(v_inst_545_);
return v_res_548_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getKey_x3f___redArg(lean_object* v_inst_549_, lean_object* v_a_550_, lean_object* v_x_551_){
_start:
{
if (lean_obj_tag(v_x_551_) == 0)
{
lean_object* v___x_552_; 
lean_dec(v_a_550_);
lean_dec_ref(v_inst_549_);
v___x_552_ = lean_box(0);
return v___x_552_;
}
else
{
lean_object* v_head_553_; lean_object* v_tail_554_; lean_object* v_fst_555_; lean_object* v___x_556_; uint8_t v___x_557_; 
v_head_553_ = lean_ctor_get(v_x_551_, 0);
lean_inc(v_head_553_);
v_tail_554_ = lean_ctor_get(v_x_551_, 1);
lean_inc(v_tail_554_);
lean_dec_ref_known(v_x_551_, 2);
v_fst_555_ = lean_ctor_get(v_head_553_, 0);
lean_inc_n(v_fst_555_, 2);
lean_dec(v_head_553_);
lean_inc_ref(v_inst_549_);
lean_inc(v_a_550_);
v___x_556_ = lean_apply_2(v_inst_549_, v_fst_555_, v_a_550_);
v___x_557_ = lean_unbox(v___x_556_);
if (v___x_557_ == 0)
{
lean_dec(v_fst_555_);
v_x_551_ = v_tail_554_;
goto _start;
}
else
{
lean_object* v___x_559_; 
lean_dec(v_tail_554_);
lean_dec(v_a_550_);
lean_dec_ref(v_inst_549_);
v___x_559_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_559_, 0, v_fst_555_);
return v___x_559_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getKey_x3f(lean_object* v_00_u03b1_560_, lean_object* v_00_u03b2_561_, lean_object* v_inst_562_, lean_object* v_a_563_, lean_object* v_x_564_){
_start:
{
lean_object* v___x_565_; 
v___x_565_ = l_Std_Internal_List_getKey_x3f___redArg(v_inst_562_, v_a_563_, v_x_564_);
return v___x_565_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getKey___redArg(lean_object* v_inst_566_, lean_object* v_a_567_, lean_object* v_l_568_){
_start:
{
lean_object* v___x_569_; lean_object* v_val_570_; 
v___x_569_ = l_Std_Internal_List_getKey_x3f___redArg(v_inst_566_, v_a_567_, v_l_568_);
v_val_570_ = lean_ctor_get(v___x_569_, 0);
lean_inc(v_val_570_);
lean_dec(v___x_569_);
return v_val_570_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getKey(lean_object* v_00_u03b1_571_, lean_object* v_00_u03b2_572_, lean_object* v_inst_573_, lean_object* v_a_574_, lean_object* v_l_575_, lean_object* v_h_576_){
_start:
{
lean_object* v___x_577_; 
v___x_577_ = l_Std_Internal_List_getKey___redArg(v_inst_573_, v_a_574_, v_l_575_);
return v___x_577_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getKeyD___redArg(lean_object* v_inst_578_, lean_object* v_a_579_, lean_object* v_l_580_, lean_object* v_fallback_581_){
_start:
{
lean_object* v___x_582_; 
v___x_582_ = l_Std_Internal_List_getKey_x3f___redArg(v_inst_578_, v_a_579_, v_l_580_);
if (lean_obj_tag(v___x_582_) == 0)
{
lean_inc(v_fallback_581_);
return v_fallback_581_;
}
else
{
lean_object* v_val_583_; 
v_val_583_ = lean_ctor_get(v___x_582_, 0);
lean_inc(v_val_583_);
lean_dec_ref_known(v___x_582_, 1);
return v_val_583_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getKeyD___redArg___boxed(lean_object* v_inst_584_, lean_object* v_a_585_, lean_object* v_l_586_, lean_object* v_fallback_587_){
_start:
{
lean_object* v_res_588_; 
v_res_588_ = l_Std_Internal_List_getKeyD___redArg(v_inst_584_, v_a_585_, v_l_586_, v_fallback_587_);
lean_dec(v_fallback_587_);
return v_res_588_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getKeyD(lean_object* v_00_u03b1_589_, lean_object* v_00_u03b2_590_, lean_object* v_inst_591_, lean_object* v_a_592_, lean_object* v_l_593_, lean_object* v_fallback_594_){
_start:
{
lean_object* v___x_595_; 
v___x_595_ = l_Std_Internal_List_getKeyD___redArg(v_inst_591_, v_a_592_, v_l_593_, v_fallback_594_);
return v___x_595_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getKeyD___boxed(lean_object* v_00_u03b1_596_, lean_object* v_00_u03b2_597_, lean_object* v_inst_598_, lean_object* v_a_599_, lean_object* v_l_600_, lean_object* v_fallback_601_){
_start:
{
lean_object* v_res_602_; 
v_res_602_ = l_Std_Internal_List_getKeyD(v_00_u03b1_596_, v_00_u03b2_597_, v_inst_598_, v_a_599_, v_l_600_, v_fallback_601_);
lean_dec(v_fallback_601_);
return v_res_602_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getKey_x21___redArg(lean_object* v_inst_603_, lean_object* v_inst_604_, lean_object* v_a_605_, lean_object* v_l_606_){
_start:
{
lean_object* v___x_607_; 
v___x_607_ = l_Std_Internal_List_getKey_x3f___redArg(v_inst_603_, v_a_605_, v_l_606_);
if (lean_obj_tag(v___x_607_) == 0)
{
lean_object* v___x_608_; lean_object* v___x_609_; 
v___x_608_ = lean_obj_once(&l_Std_Internal_List_getValueCast_x21___redArg___closed__3, &l_Std_Internal_List_getValueCast_x21___redArg___closed__3_once, _init_l_Std_Internal_List_getValueCast_x21___redArg___closed__3);
v___x_609_ = l_panic___redArg(v_inst_604_, v___x_608_);
return v___x_609_;
}
else
{
lean_object* v_val_610_; 
v_val_610_ = lean_ctor_get(v___x_607_, 0);
lean_inc(v_val_610_);
lean_dec_ref_known(v___x_607_, 1);
return v_val_610_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getKey_x21___redArg___boxed(lean_object* v_inst_611_, lean_object* v_inst_612_, lean_object* v_a_613_, lean_object* v_l_614_){
_start:
{
lean_object* v_res_615_; 
v_res_615_ = l_Std_Internal_List_getKey_x21___redArg(v_inst_611_, v_inst_612_, v_a_613_, v_l_614_);
lean_dec(v_inst_612_);
return v_res_615_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getKey_x21(lean_object* v_00_u03b1_616_, lean_object* v_00_u03b2_617_, lean_object* v_inst_618_, lean_object* v_inst_619_, lean_object* v_a_620_, lean_object* v_l_621_){
_start:
{
lean_object* v___x_622_; 
v___x_622_ = l_Std_Internal_List_getKey_x21___redArg(v_inst_618_, v_inst_619_, v_a_620_, v_l_621_);
return v___x_622_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_getKey_x21___boxed(lean_object* v_00_u03b1_623_, lean_object* v_00_u03b2_624_, lean_object* v_inst_625_, lean_object* v_inst_626_, lean_object* v_a_627_, lean_object* v_l_628_){
_start:
{
lean_object* v_res_629_; 
v_res_629_ = l_Std_Internal_List_getKey_x21(v_00_u03b1_623_, v_00_u03b2_624_, v_inst_625_, v_inst_626_, v_a_627_, v_l_628_);
lean_dec(v_inst_626_);
return v_res_629_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_replaceEntry___redArg(lean_object* v_inst_630_, lean_object* v_k_631_, lean_object* v_v_632_, lean_object* v_x_633_){
_start:
{
if (lean_obj_tag(v_x_633_) == 0)
{
lean_object* v___x_634_; 
lean_dec(v_v_632_);
lean_dec(v_k_631_);
lean_dec_ref(v_inst_630_);
v___x_634_ = lean_box(0);
return v___x_634_;
}
else
{
lean_object* v_head_635_; lean_object* v_tail_636_; lean_object* v___x_638_; uint8_t v_isShared_639_; uint8_t v_isSharedCheck_659_; 
v_head_635_ = lean_ctor_get(v_x_633_, 0);
v_tail_636_ = lean_ctor_get(v_x_633_, 1);
v_isSharedCheck_659_ = !lean_is_exclusive(v_x_633_);
if (v_isSharedCheck_659_ == 0)
{
v___x_638_ = v_x_633_;
v_isShared_639_ = v_isSharedCheck_659_;
goto v_resetjp_637_;
}
else
{
lean_inc(v_tail_636_);
lean_inc(v_head_635_);
lean_dec(v_x_633_);
v___x_638_ = lean_box(0);
v_isShared_639_ = v_isSharedCheck_659_;
goto v_resetjp_637_;
}
v_resetjp_637_:
{
lean_object* v_fst_640_; lean_object* v___x_641_; uint8_t v___x_642_; 
v_fst_640_ = lean_ctor_get(v_head_635_, 0);
lean_inc_ref(v_inst_630_);
lean_inc(v_k_631_);
lean_inc(v_fst_640_);
v___x_641_ = lean_apply_2(v_inst_630_, v_fst_640_, v_k_631_);
v___x_642_ = lean_unbox(v___x_641_);
if (v___x_642_ == 0)
{
lean_object* v___x_643_; lean_object* v___x_645_; 
v___x_643_ = l_Std_Internal_List_replaceEntry___redArg(v_inst_630_, v_k_631_, v_v_632_, v_tail_636_);
if (v_isShared_639_ == 0)
{
lean_ctor_set(v___x_638_, 1, v___x_643_);
v___x_645_ = v___x_638_;
goto v_reusejp_644_;
}
else
{
lean_object* v_reuseFailAlloc_646_; 
v_reuseFailAlloc_646_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_646_, 0, v_head_635_);
lean_ctor_set(v_reuseFailAlloc_646_, 1, v___x_643_);
v___x_645_ = v_reuseFailAlloc_646_;
goto v_reusejp_644_;
}
v_reusejp_644_:
{
return v___x_645_;
}
}
else
{
lean_object* v___x_648_; uint8_t v_isShared_649_; uint8_t v_isSharedCheck_656_; 
lean_dec_ref(v_inst_630_);
v_isSharedCheck_656_ = !lean_is_exclusive(v_head_635_);
if (v_isSharedCheck_656_ == 0)
{
lean_object* v_unused_657_; lean_object* v_unused_658_; 
v_unused_657_ = lean_ctor_get(v_head_635_, 1);
lean_dec(v_unused_657_);
v_unused_658_ = lean_ctor_get(v_head_635_, 0);
lean_dec(v_unused_658_);
v___x_648_ = v_head_635_;
v_isShared_649_ = v_isSharedCheck_656_;
goto v_resetjp_647_;
}
else
{
lean_dec(v_head_635_);
v___x_648_ = lean_box(0);
v_isShared_649_ = v_isSharedCheck_656_;
goto v_resetjp_647_;
}
v_resetjp_647_:
{
lean_object* v___x_651_; 
if (v_isShared_649_ == 0)
{
lean_ctor_set(v___x_648_, 1, v_v_632_);
lean_ctor_set(v___x_648_, 0, v_k_631_);
v___x_651_ = v___x_648_;
goto v_reusejp_650_;
}
else
{
lean_object* v_reuseFailAlloc_655_; 
v_reuseFailAlloc_655_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_655_, 0, v_k_631_);
lean_ctor_set(v_reuseFailAlloc_655_, 1, v_v_632_);
v___x_651_ = v_reuseFailAlloc_655_;
goto v_reusejp_650_;
}
v_reusejp_650_:
{
lean_object* v___x_653_; 
if (v_isShared_639_ == 0)
{
lean_ctor_set(v___x_638_, 0, v___x_651_);
v___x_653_ = v___x_638_;
goto v_reusejp_652_;
}
else
{
lean_object* v_reuseFailAlloc_654_; 
v_reuseFailAlloc_654_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_654_, 0, v___x_651_);
lean_ctor_set(v_reuseFailAlloc_654_, 1, v_tail_636_);
v___x_653_ = v_reuseFailAlloc_654_;
goto v_reusejp_652_;
}
v_reusejp_652_:
{
return v___x_653_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_replaceEntry(lean_object* v_00_u03b1_660_, lean_object* v_00_u03b2_661_, lean_object* v_inst_662_, lean_object* v_k_663_, lean_object* v_v_664_, lean_object* v_x_665_){
_start:
{
lean_object* v___x_666_; 
v___x_666_ = l_Std_Internal_List_replaceEntry___redArg(v_inst_662_, v_k_663_, v_v_664_, v_x_665_);
return v___x_666_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_eraseKey___redArg(lean_object* v_inst_667_, lean_object* v_k_668_, lean_object* v_x_669_){
_start:
{
if (lean_obj_tag(v_x_669_) == 0)
{
lean_object* v___x_670_; 
lean_dec(v_k_668_);
lean_dec_ref(v_inst_667_);
v___x_670_ = lean_box(0);
return v___x_670_;
}
else
{
lean_object* v_head_671_; lean_object* v_tail_672_; lean_object* v___x_674_; uint8_t v_isShared_675_; uint8_t v_isSharedCheck_683_; 
v_head_671_ = lean_ctor_get(v_x_669_, 0);
v_tail_672_ = lean_ctor_get(v_x_669_, 1);
v_isSharedCheck_683_ = !lean_is_exclusive(v_x_669_);
if (v_isSharedCheck_683_ == 0)
{
v___x_674_ = v_x_669_;
v_isShared_675_ = v_isSharedCheck_683_;
goto v_resetjp_673_;
}
else
{
lean_inc(v_tail_672_);
lean_inc(v_head_671_);
lean_dec(v_x_669_);
v___x_674_ = lean_box(0);
v_isShared_675_ = v_isSharedCheck_683_;
goto v_resetjp_673_;
}
v_resetjp_673_:
{
lean_object* v_fst_676_; lean_object* v___x_677_; uint8_t v___x_678_; 
v_fst_676_ = lean_ctor_get(v_head_671_, 0);
lean_inc_ref(v_inst_667_);
lean_inc(v_k_668_);
lean_inc(v_fst_676_);
v___x_677_ = lean_apply_2(v_inst_667_, v_fst_676_, v_k_668_);
v___x_678_ = lean_unbox(v___x_677_);
if (v___x_678_ == 0)
{
lean_object* v___x_679_; lean_object* v___x_681_; 
v___x_679_ = l_Std_Internal_List_eraseKey___redArg(v_inst_667_, v_k_668_, v_tail_672_);
if (v_isShared_675_ == 0)
{
lean_ctor_set(v___x_674_, 1, v___x_679_);
v___x_681_ = v___x_674_;
goto v_reusejp_680_;
}
else
{
lean_object* v_reuseFailAlloc_682_; 
v_reuseFailAlloc_682_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_682_, 0, v_head_671_);
lean_ctor_set(v_reuseFailAlloc_682_, 1, v___x_679_);
v___x_681_ = v_reuseFailAlloc_682_;
goto v_reusejp_680_;
}
v_reusejp_680_:
{
return v___x_681_;
}
}
else
{
lean_del_object(v___x_674_);
lean_dec(v_head_671_);
lean_dec(v_k_668_);
lean_dec_ref(v_inst_667_);
return v_tail_672_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_eraseKey(lean_object* v_00_u03b1_684_, lean_object* v_00_u03b2_685_, lean_object* v_inst_686_, lean_object* v_k_687_, lean_object* v_x_688_){
_start:
{
lean_object* v___x_689_; 
v___x_689_ = l_Std_Internal_List_eraseKey___redArg(v_inst_686_, v_k_687_, v_x_688_);
return v___x_689_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_insertEntry___redArg(lean_object* v_inst_690_, lean_object* v_k_691_, lean_object* v_v_692_, lean_object* v_l_693_){
_start:
{
uint8_t v___x_694_; 
lean_inc(v_l_693_);
lean_inc(v_k_691_);
lean_inc_ref(v_inst_690_);
v___x_694_ = l_Std_Internal_List_containsKey___redArg(v_inst_690_, v_k_691_, v_l_693_);
if (v___x_694_ == 0)
{
lean_object* v___x_695_; lean_object* v___x_696_; 
lean_dec_ref(v_inst_690_);
v___x_695_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_695_, 0, v_k_691_);
lean_ctor_set(v___x_695_, 1, v_v_692_);
v___x_696_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_696_, 0, v___x_695_);
lean_ctor_set(v___x_696_, 1, v_l_693_);
return v___x_696_;
}
else
{
lean_object* v___x_697_; 
v___x_697_ = l_Std_Internal_List_replaceEntry___redArg(v_inst_690_, v_k_691_, v_v_692_, v_l_693_);
return v___x_697_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_insertEntry(lean_object* v_00_u03b1_698_, lean_object* v_00_u03b2_699_, lean_object* v_inst_700_, lean_object* v_k_701_, lean_object* v_v_702_, lean_object* v_l_703_){
_start:
{
lean_object* v___x_704_; 
v___x_704_ = l_Std_Internal_List_insertEntry___redArg(v_inst_700_, v_k_701_, v_v_702_, v_l_703_);
return v___x_704_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_insertEntryIfNew___redArg(lean_object* v_inst_705_, lean_object* v_k_706_, lean_object* v_v_707_, lean_object* v_l_708_){
_start:
{
uint8_t v___x_709_; 
lean_inc(v_l_708_);
lean_inc(v_k_706_);
v___x_709_ = l_Std_Internal_List_containsKey___redArg(v_inst_705_, v_k_706_, v_l_708_);
if (v___x_709_ == 0)
{
lean_object* v___x_710_; lean_object* v___x_711_; 
v___x_710_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_710_, 0, v_k_706_);
lean_ctor_set(v___x_710_, 1, v_v_707_);
v___x_711_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_711_, 0, v___x_710_);
lean_ctor_set(v___x_711_, 1, v_l_708_);
return v___x_711_;
}
else
{
lean_dec(v_v_707_);
lean_dec(v_k_706_);
return v_l_708_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_insertEntryIfNew(lean_object* v_00_u03b1_712_, lean_object* v_00_u03b2_713_, lean_object* v_inst_714_, lean_object* v_k_715_, lean_object* v_v_716_, lean_object* v_l_717_){
_start:
{
lean_object* v___x_718_; 
v___x_718_ = l_Std_Internal_List_insertEntryIfNew___redArg(v_inst_714_, v_k_715_, v_v_716_, v_l_717_);
return v___x_718_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_insertList___redArg(lean_object* v_inst_719_, lean_object* v_l_720_, lean_object* v_toInsert_721_){
_start:
{
if (lean_obj_tag(v_toInsert_721_) == 0)
{
lean_dec_ref(v_inst_719_);
return v_l_720_;
}
else
{
lean_object* v_head_722_; lean_object* v_tail_723_; lean_object* v_fst_724_; lean_object* v_snd_725_; lean_object* v___x_726_; 
v_head_722_ = lean_ctor_get(v_toInsert_721_, 0);
lean_inc(v_head_722_);
v_tail_723_ = lean_ctor_get(v_toInsert_721_, 1);
lean_inc(v_tail_723_);
lean_dec_ref_known(v_toInsert_721_, 2);
v_fst_724_ = lean_ctor_get(v_head_722_, 0);
lean_inc(v_fst_724_);
v_snd_725_ = lean_ctor_get(v_head_722_, 1);
lean_inc(v_snd_725_);
lean_dec(v_head_722_);
lean_inc_ref(v_inst_719_);
v___x_726_ = l_Std_Internal_List_insertEntry___redArg(v_inst_719_, v_fst_724_, v_snd_725_, v_l_720_);
v_l_720_ = v___x_726_;
v_toInsert_721_ = v_tail_723_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_insertList(lean_object* v_00_u03b1_728_, lean_object* v_00_u03b2_729_, lean_object* v_inst_730_, lean_object* v_l_731_, lean_object* v_toInsert_732_){
_start:
{
lean_object* v___x_733_; 
v___x_733_ = l_Std_Internal_List_insertList___redArg(v_inst_730_, v_l_731_, v_toInsert_732_);
return v___x_733_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_insertListIfNew___redArg(lean_object* v_inst_734_, lean_object* v_l_735_, lean_object* v_toInsert_736_){
_start:
{
if (lean_obj_tag(v_toInsert_736_) == 0)
{
lean_dec_ref(v_inst_734_);
return v_l_735_;
}
else
{
lean_object* v_head_737_; lean_object* v_tail_738_; lean_object* v_fst_739_; lean_object* v_snd_740_; lean_object* v___x_741_; 
v_head_737_ = lean_ctor_get(v_toInsert_736_, 0);
lean_inc(v_head_737_);
v_tail_738_ = lean_ctor_get(v_toInsert_736_, 1);
lean_inc(v_tail_738_);
lean_dec_ref_known(v_toInsert_736_, 2);
v_fst_739_ = lean_ctor_get(v_head_737_, 0);
lean_inc(v_fst_739_);
v_snd_740_ = lean_ctor_get(v_head_737_, 1);
lean_inc(v_snd_740_);
lean_dec(v_head_737_);
lean_inc_ref(v_inst_734_);
v___x_741_ = l_Std_Internal_List_insertEntryIfNew___redArg(v_inst_734_, v_fst_739_, v_snd_740_, v_l_735_);
v_l_735_ = v___x_741_;
v_toInsert_736_ = v_tail_738_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_insertListIfNew(lean_object* v_00_u03b1_743_, lean_object* v_00_u03b2_744_, lean_object* v_inst_745_, lean_object* v_l_746_, lean_object* v_toInsert_747_){
_start:
{
lean_object* v___x_748_; 
v___x_748_ = l_Std_Internal_List_insertListIfNew___redArg(v_inst_745_, v_l_746_, v_toInsert_747_);
return v___x_748_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_insertSmallerList___redArg(lean_object* v_inst_749_, lean_object* v_l_u2081_750_, lean_object* v_l_u2082_751_){
_start:
{
lean_object* v___x_752_; lean_object* v___x_753_; uint8_t v___x_754_; 
v___x_752_ = l_List_lengthTR___redArg(v_l_u2081_750_);
v___x_753_ = l_List_lengthTR___redArg(v_l_u2082_751_);
v___x_754_ = lean_nat_dec_le(v___x_752_, v___x_753_);
lean_dec(v___x_753_);
lean_dec(v___x_752_);
if (v___x_754_ == 0)
{
lean_object* v___x_755_; 
v___x_755_ = l_Std_Internal_List_insertList___redArg(v_inst_749_, v_l_u2081_750_, v_l_u2082_751_);
return v___x_755_;
}
else
{
lean_object* v___x_756_; 
v___x_756_ = l_Std_Internal_List_insertListIfNew___redArg(v_inst_749_, v_l_u2082_751_, v_l_u2081_750_);
return v___x_756_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_insertSmallerList(lean_object* v_00_u03b1_757_, lean_object* v_00_u03b2_758_, lean_object* v_inst_759_, lean_object* v_l_u2081_760_, lean_object* v_l_u2082_761_){
_start:
{
lean_object* v___x_762_; 
v___x_762_ = l_Std_Internal_List_insertSmallerList___redArg(v_inst_759_, v_l_u2081_760_, v_l_u2082_761_);
return v___x_762_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_Prod_toSigma___redArg(lean_object* v_p_763_){
_start:
{
lean_object* v_fst_764_; lean_object* v_snd_765_; lean_object* v___x_767_; uint8_t v_isShared_768_; uint8_t v_isSharedCheck_772_; 
v_fst_764_ = lean_ctor_get(v_p_763_, 0);
v_snd_765_ = lean_ctor_get(v_p_763_, 1);
v_isSharedCheck_772_ = !lean_is_exclusive(v_p_763_);
if (v_isSharedCheck_772_ == 0)
{
v___x_767_ = v_p_763_;
v_isShared_768_ = v_isSharedCheck_772_;
goto v_resetjp_766_;
}
else
{
lean_inc(v_snd_765_);
lean_inc(v_fst_764_);
lean_dec(v_p_763_);
v___x_767_ = lean_box(0);
v_isShared_768_ = v_isSharedCheck_772_;
goto v_resetjp_766_;
}
v_resetjp_766_:
{
lean_object* v___x_770_; 
if (v_isShared_768_ == 0)
{
v___x_770_ = v___x_767_;
goto v_reusejp_769_;
}
else
{
lean_object* v_reuseFailAlloc_771_; 
v_reuseFailAlloc_771_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_771_, 0, v_fst_764_);
lean_ctor_set(v_reuseFailAlloc_771_, 1, v_snd_765_);
v___x_770_ = v_reuseFailAlloc_771_;
goto v_reusejp_769_;
}
v_reusejp_769_:
{
return v___x_770_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_Prod_toSigma(lean_object* v_00_u03b1_773_, lean_object* v_00_u03b2_774_, lean_object* v_p_775_){
_start:
{
lean_object* v___x_776_; 
v___x_776_ = l_Std_Internal_List_Prod_toSigma___redArg(v_p_775_);
return v___x_776_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_insertListConst___redArg(lean_object* v_inst_778_, lean_object* v_l_779_, lean_object* v_toInsert_780_){
_start:
{
lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; 
v___x_781_ = ((lean_object*)(l_Std_Internal_List_insertListConst___redArg___closed__0));
v___x_782_ = lean_box(0);
v___x_783_ = l_List_mapTR_loop___redArg(v___x_781_, v_toInsert_780_, v___x_782_);
v___x_784_ = l_Std_Internal_List_insertList___redArg(v_inst_778_, v_l_779_, v___x_783_);
return v___x_784_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_insertListConst(lean_object* v_00_u03b1_785_, lean_object* v_00_u03b2_786_, lean_object* v_inst_787_, lean_object* v_l_788_, lean_object* v_toInsert_789_){
_start:
{
lean_object* v___x_790_; 
v___x_790_ = l_Std_Internal_List_insertListConst___redArg(v_inst_787_, v_l_788_, v_toInsert_789_);
return v___x_790_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_insertListIfNewUnit___redArg(lean_object* v_inst_791_, lean_object* v_l_792_, lean_object* v_toInsert_793_){
_start:
{
if (lean_obj_tag(v_toInsert_793_) == 0)
{
lean_dec_ref(v_inst_791_);
return v_l_792_;
}
else
{
lean_object* v_head_794_; lean_object* v_tail_795_; lean_object* v___x_796_; lean_object* v___x_797_; 
v_head_794_ = lean_ctor_get(v_toInsert_793_, 0);
lean_inc(v_head_794_);
v_tail_795_ = lean_ctor_get(v_toInsert_793_, 1);
lean_inc(v_tail_795_);
lean_dec_ref_known(v_toInsert_793_, 2);
v___x_796_ = lean_box(0);
lean_inc_ref(v_inst_791_);
v___x_797_ = l_Std_Internal_List_insertEntryIfNew___redArg(v_inst_791_, v_head_794_, v___x_796_, v_l_792_);
v_l_792_ = v___x_797_;
v_toInsert_793_ = v_tail_795_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_insertListIfNewUnit(lean_object* v_00_u03b1_799_, lean_object* v_inst_800_, lean_object* v_l_801_, lean_object* v_toInsert_802_){
_start:
{
lean_object* v___x_803_; 
v___x_803_ = l_Std_Internal_List_insertListIfNewUnit___redArg(v_inst_800_, v_l_801_, v_toInsert_802_);
return v___x_803_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_insertListIfNewUnit_match__1_splitter___redArg(lean_object* v_toInsert_804_, lean_object* v_h__1_805_, lean_object* v_h__2_806_){
_start:
{
if (lean_obj_tag(v_toInsert_804_) == 0)
{
lean_object* v___x_807_; lean_object* v___x_808_; 
lean_dec(v_h__2_806_);
v___x_807_ = lean_box(0);
v___x_808_ = lean_apply_1(v_h__1_805_, v___x_807_);
return v___x_808_;
}
else
{
lean_object* v_head_809_; lean_object* v_tail_810_; lean_object* v___x_811_; 
lean_dec(v_h__1_805_);
v_head_809_ = lean_ctor_get(v_toInsert_804_, 0);
lean_inc(v_head_809_);
v_tail_810_ = lean_ctor_get(v_toInsert_804_, 1);
lean_inc(v_tail_810_);
lean_dec_ref_known(v_toInsert_804_, 2);
v___x_811_ = lean_apply_2(v_h__2_806_, v_head_809_, v_tail_810_);
return v___x_811_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_insertListIfNewUnit_match__1_splitter(lean_object* v_00_u03b1_812_, lean_object* v_motive_813_, lean_object* v_toInsert_814_, lean_object* v_h__1_815_, lean_object* v_h__2_816_){
_start:
{
if (lean_obj_tag(v_toInsert_814_) == 0)
{
lean_object* v___x_817_; lean_object* v___x_818_; 
lean_dec(v_h__2_816_);
v___x_817_ = lean_box(0);
v___x_818_ = lean_apply_1(v_h__1_815_, v___x_817_);
return v___x_818_;
}
else
{
lean_object* v_head_819_; lean_object* v_tail_820_; lean_object* v___x_821_; 
lean_dec(v_h__1_815_);
v_head_819_ = lean_ctor_get(v_toInsert_814_, 0);
lean_inc(v_head_819_);
v_tail_820_ = lean_ctor_get(v_toInsert_814_, 1);
lean_inc(v_tail_820_);
lean_dec_ref_known(v_toInsert_814_, 2);
v___x_821_ = lean_apply_2(v_h__2_816_, v_head_819_, v_tail_820_);
return v___x_821_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_alterKey___redArg(lean_object* v_inst_822_, lean_object* v_k_823_, lean_object* v_f_824_, lean_object* v_l_825_){
_start:
{
lean_object* v___x_826_; lean_object* v___x_827_; 
lean_inc(v_l_825_);
lean_inc(v_k_823_);
lean_inc_ref(v_inst_822_);
v___x_826_ = l_Std_Internal_List_getValueCast_x3f___redArg(v_inst_822_, v_k_823_, v_l_825_);
v___x_827_ = lean_apply_1(v_f_824_, v___x_826_);
if (lean_obj_tag(v___x_827_) == 0)
{
lean_object* v___x_828_; 
v___x_828_ = l_Std_Internal_List_eraseKey___redArg(v_inst_822_, v_k_823_, v_l_825_);
return v___x_828_;
}
else
{
lean_object* v_val_829_; lean_object* v___x_830_; 
v_val_829_ = lean_ctor_get(v___x_827_, 0);
lean_inc(v_val_829_);
lean_dec_ref_known(v___x_827_, 1);
v___x_830_ = l_Std_Internal_List_insertEntry___redArg(v_inst_822_, v_k_823_, v_val_829_, v_l_825_);
return v___x_830_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_alterKey(lean_object* v_00_u03b1_831_, lean_object* v_00_u03b2_832_, lean_object* v_inst_833_, lean_object* v_inst_834_, lean_object* v_k_835_, lean_object* v_f_836_, lean_object* v_l_837_){
_start:
{
lean_object* v___x_838_; 
v___x_838_ = l_Std_Internal_List_alterKey___redArg(v_inst_833_, v_k_835_, v_f_836_, v_l_837_);
return v___x_838_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_alterKey_match__1_splitter___redArg(lean_object* v_x_839_, lean_object* v_h__1_840_, lean_object* v_h__2_841_){
_start:
{
if (lean_obj_tag(v_x_839_) == 0)
{
lean_object* v___x_842_; lean_object* v___x_843_; 
lean_dec(v_h__2_841_);
v___x_842_ = lean_box(0);
v___x_843_ = lean_apply_1(v_h__1_840_, v___x_842_);
return v___x_843_;
}
else
{
lean_object* v_val_844_; lean_object* v___x_845_; 
lean_dec(v_h__1_840_);
v_val_844_ = lean_ctor_get(v_x_839_, 0);
lean_inc(v_val_844_);
lean_dec_ref_known(v_x_839_, 1);
v___x_845_ = lean_apply_1(v_h__2_841_, v_val_844_);
return v___x_845_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_alterKey_match__1_splitter(lean_object* v_00_u03b1_846_, lean_object* v_00_u03b2_847_, lean_object* v_k_848_, lean_object* v_motive_849_, lean_object* v_x_850_, lean_object* v_h__1_851_, lean_object* v_h__2_852_){
_start:
{
if (lean_obj_tag(v_x_850_) == 0)
{
lean_object* v___x_853_; lean_object* v___x_854_; 
lean_dec(v_h__2_852_);
v___x_853_ = lean_box(0);
v___x_854_ = lean_apply_1(v_h__1_851_, v___x_853_);
return v___x_854_;
}
else
{
lean_object* v_val_855_; lean_object* v___x_856_; 
lean_dec(v_h__1_851_);
v_val_855_ = lean_ctor_get(v_x_850_, 0);
lean_inc(v_val_855_);
lean_dec_ref_known(v_x_850_, 1);
v___x_856_ = lean_apply_1(v_h__2_852_, v_val_855_);
return v___x_856_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_alterKey_match__1_splitter___boxed(lean_object* v_00_u03b1_857_, lean_object* v_00_u03b2_858_, lean_object* v_k_859_, lean_object* v_motive_860_, lean_object* v_x_861_, lean_object* v_h__1_862_, lean_object* v_h__2_863_){
_start:
{
lean_object* v_res_864_; 
v_res_864_ = l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_alterKey_match__1_splitter(v_00_u03b1_857_, v_00_u03b2_858_, v_k_859_, v_motive_860_, v_x_861_, v_h__1_862_, v_h__2_863_);
lean_dec(v_k_859_);
return v_res_864_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_Const_alterKey___redArg(lean_object* v_inst_865_, lean_object* v_k_866_, lean_object* v_f_867_, lean_object* v_l_868_){
_start:
{
lean_object* v___x_869_; lean_object* v___x_870_; 
lean_inc(v_l_868_);
lean_inc(v_k_866_);
lean_inc_ref(v_inst_865_);
v___x_869_ = l_Std_Internal_List_getValue_x3f___redArg(v_inst_865_, v_k_866_, v_l_868_);
v___x_870_ = lean_apply_1(v_f_867_, v___x_869_);
if (lean_obj_tag(v___x_870_) == 0)
{
lean_object* v___x_871_; 
v___x_871_ = l_Std_Internal_List_eraseKey___redArg(v_inst_865_, v_k_866_, v_l_868_);
return v___x_871_;
}
else
{
lean_object* v_val_872_; lean_object* v___x_873_; 
v_val_872_ = lean_ctor_get(v___x_870_, 0);
lean_inc(v_val_872_);
lean_dec_ref_known(v___x_870_, 1);
v___x_873_ = l_Std_Internal_List_insertEntry___redArg(v_inst_865_, v_k_866_, v_val_872_, v_l_868_);
return v___x_873_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_Const_alterKey(lean_object* v_00_u03b1_874_, lean_object* v_00_u03b2_875_, lean_object* v_inst_876_, lean_object* v_k_877_, lean_object* v_f_878_, lean_object* v_l_879_){
_start:
{
lean_object* v___x_880_; 
v___x_880_ = l_Std_Internal_List_Const_alterKey___redArg(v_inst_876_, v_k_877_, v_f_878_, v_l_879_);
return v___x_880_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_Const_alterKey_match__1_splitter___redArg(lean_object* v_x_881_, lean_object* v_h__1_882_, lean_object* v_h__2_883_){
_start:
{
if (lean_obj_tag(v_x_881_) == 0)
{
lean_object* v___x_884_; lean_object* v___x_885_; 
lean_dec(v_h__2_883_);
v___x_884_ = lean_box(0);
v___x_885_ = lean_apply_1(v_h__1_882_, v___x_884_);
return v___x_885_;
}
else
{
lean_object* v_val_886_; lean_object* v___x_887_; 
lean_dec(v_h__1_882_);
v_val_886_ = lean_ctor_get(v_x_881_, 0);
lean_inc(v_val_886_);
lean_dec_ref_known(v_x_881_, 1);
v___x_887_ = lean_apply_1(v_h__2_883_, v_val_886_);
return v___x_887_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_Const_alterKey_match__1_splitter(lean_object* v_00_u03b2_888_, lean_object* v_motive_889_, lean_object* v_x_890_, lean_object* v_h__1_891_, lean_object* v_h__2_892_){
_start:
{
if (lean_obj_tag(v_x_890_) == 0)
{
lean_object* v___x_893_; lean_object* v___x_894_; 
lean_dec(v_h__2_892_);
v___x_893_ = lean_box(0);
v___x_894_ = lean_apply_1(v_h__1_891_, v___x_893_);
return v___x_894_;
}
else
{
lean_object* v_val_895_; lean_object* v___x_896_; 
lean_dec(v_h__1_891_);
v_val_895_ = lean_ctor_get(v_x_890_, 0);
lean_inc(v_val_895_);
lean_dec_ref_known(v_x_890_, 1);
v___x_896_ = lean_apply_1(v_h__2_892_, v_val_895_);
return v___x_896_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_Const_alterKey__cons__perm_match__1_splitter___redArg(lean_object* v_x_897_, lean_object* v_h__1_898_, lean_object* v_h__2_899_){
_start:
{
if (lean_obj_tag(v_x_897_) == 0)
{
lean_object* v___x_900_; lean_object* v___x_901_; 
lean_dec(v_h__2_899_);
v___x_900_ = lean_box(0);
v___x_901_ = lean_apply_1(v_h__1_898_, v___x_900_);
return v___x_901_;
}
else
{
lean_object* v_val_902_; lean_object* v___x_903_; 
lean_dec(v_h__1_898_);
v_val_902_ = lean_ctor_get(v_x_897_, 0);
lean_inc(v_val_902_);
lean_dec_ref_known(v_x_897_, 1);
v___x_903_ = lean_apply_1(v_h__2_899_, v_val_902_);
return v___x_903_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_Const_alterKey__cons__perm_match__1_splitter(lean_object* v_00_u03b2_904_, lean_object* v_motive_905_, lean_object* v_x_906_, lean_object* v_h__1_907_, lean_object* v_h__2_908_){
_start:
{
if (lean_obj_tag(v_x_906_) == 0)
{
lean_object* v___x_909_; lean_object* v___x_910_; 
lean_dec(v_h__2_908_);
v___x_909_ = lean_box(0);
v___x_910_ = lean_apply_1(v_h__1_907_, v___x_909_);
return v___x_910_;
}
else
{
lean_object* v_val_911_; lean_object* v___x_912_; 
lean_dec(v_h__1_907_);
v_val_911_ = lean_ctor_get(v_x_906_, 0);
lean_inc(v_val_911_);
lean_dec_ref_known(v_x_906_, 1);
v___x_912_ = lean_apply_1(v_h__2_908_, v_val_911_);
return v___x_912_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_modifyKey___redArg(lean_object* v_inst_913_, lean_object* v_k_914_, lean_object* v_f_915_, lean_object* v_l_916_){
_start:
{
lean_object* v___x_917_; 
lean_inc(v_l_916_);
lean_inc(v_k_914_);
lean_inc_ref(v_inst_913_);
v___x_917_ = l_Std_Internal_List_getValueCast_x3f___redArg(v_inst_913_, v_k_914_, v_l_916_);
if (lean_obj_tag(v___x_917_) == 0)
{
lean_dec(v_f_915_);
lean_dec(v_k_914_);
lean_dec_ref(v_inst_913_);
return v_l_916_;
}
else
{
lean_object* v_val_918_; lean_object* v___x_919_; lean_object* v___x_920_; 
v_val_918_ = lean_ctor_get(v___x_917_, 0);
lean_inc(v_val_918_);
lean_dec_ref_known(v___x_917_, 1);
v___x_919_ = lean_apply_1(v_f_915_, v_val_918_);
v___x_920_ = l_Std_Internal_List_replaceEntry___redArg(v_inst_913_, v_k_914_, v___x_919_, v_l_916_);
return v___x_920_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_modifyKey(lean_object* v_00_u03b1_921_, lean_object* v_00_u03b2_922_, lean_object* v_inst_923_, lean_object* v_inst_924_, lean_object* v_k_925_, lean_object* v_f_926_, lean_object* v_l_927_){
_start:
{
lean_object* v___x_928_; 
v___x_928_ = l_Std_Internal_List_modifyKey___redArg(v_inst_923_, v_k_925_, v_f_926_, v_l_927_);
return v___x_928_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_Const_modifyKey___redArg(lean_object* v_inst_929_, lean_object* v_k_930_, lean_object* v_f_931_, lean_object* v_l_932_){
_start:
{
lean_object* v___x_933_; 
lean_inc(v_l_932_);
lean_inc(v_k_930_);
lean_inc_ref(v_inst_929_);
v___x_933_ = l_Std_Internal_List_getValue_x3f___redArg(v_inst_929_, v_k_930_, v_l_932_);
if (lean_obj_tag(v___x_933_) == 0)
{
lean_dec(v_f_931_);
lean_dec(v_k_930_);
lean_dec_ref(v_inst_929_);
return v_l_932_;
}
else
{
lean_object* v_val_934_; lean_object* v___x_935_; lean_object* v___x_936_; 
v_val_934_ = lean_ctor_get(v___x_933_, 0);
lean_inc(v_val_934_);
lean_dec_ref_known(v___x_933_, 1);
v___x_935_ = lean_apply_1(v_f_931_, v_val_934_);
v___x_936_ = l_Std_Internal_List_replaceEntry___redArg(v_inst_929_, v_k_930_, v___x_935_, v_l_932_);
return v___x_936_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_Const_modifyKey(lean_object* v_00_u03b1_937_, lean_object* v_00_u03b2_938_, lean_object* v_inst_939_, lean_object* v_k_940_, lean_object* v_f_941_, lean_object* v_l_942_){
_start:
{
lean_object* v___x_943_; 
v___x_943_ = l_Std_Internal_List_Const_modifyKey___redArg(v_inst_939_, v_k_940_, v_f_941_, v_l_942_);
return v___x_943_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__List_filterMap_match__1_splitter___redArg(lean_object* v_x_944_, lean_object* v_h__1_945_, lean_object* v_h__2_946_){
_start:
{
if (lean_obj_tag(v_x_944_) == 0)
{
lean_object* v___x_947_; lean_object* v___x_948_; 
lean_dec(v_h__2_946_);
v___x_947_ = lean_box(0);
v___x_948_ = lean_apply_1(v_h__1_945_, v___x_947_);
return v___x_948_;
}
else
{
lean_object* v_val_949_; lean_object* v___x_950_; 
lean_dec(v_h__1_945_);
v_val_949_ = lean_ctor_get(v_x_944_, 0);
lean_inc(v_val_949_);
lean_dec_ref_known(v_x_944_, 1);
v___x_950_ = lean_apply_1(v_h__2_946_, v_val_949_);
return v___x_950_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__List_filterMap_match__1_splitter(lean_object* v_00_u03b2_951_, lean_object* v_motive_952_, lean_object* v_x_953_, lean_object* v_h__1_954_, lean_object* v_h__2_955_){
_start:
{
if (lean_obj_tag(v_x_953_) == 0)
{
lean_object* v___x_956_; lean_object* v___x_957_; 
lean_dec(v_h__2_955_);
v___x_956_ = lean_box(0);
v___x_957_ = lean_apply_1(v_h__1_954_, v___x_956_);
return v___x_957_;
}
else
{
lean_object* v_val_958_; lean_object* v___x_959_; 
lean_dec(v_h__1_954_);
v_val_958_ = lean_ctor_get(v_x_953_, 0);
lean_inc(v_val_958_);
lean_dec_ref_known(v_x_953_, 1);
v___x_959_ = lean_apply_1(v_h__2_955_, v_val_958_);
return v___x_959_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Option_isSome_match__1_splitter___redArg(lean_object* v_x_960_, lean_object* v_h__1_961_, lean_object* v_h__2_962_){
_start:
{
if (lean_obj_tag(v_x_960_) == 0)
{
lean_object* v___x_963_; lean_object* v___x_964_; 
lean_dec(v_h__1_961_);
v___x_963_ = lean_box(0);
v___x_964_ = lean_apply_1(v_h__2_962_, v___x_963_);
return v___x_964_;
}
else
{
lean_object* v_val_965_; lean_object* v___x_966_; 
lean_dec(v_h__2_962_);
v_val_965_ = lean_ctor_get(v_x_960_, 0);
lean_inc(v_val_965_);
lean_dec_ref_known(v_x_960_, 1);
v___x_966_ = lean_apply_1(v_h__1_961_, v_val_965_);
return v___x_966_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Option_isSome_match__1_splitter(lean_object* v_00_u03b1_967_, lean_object* v_motive_968_, lean_object* v_x_969_, lean_object* v_h__1_970_, lean_object* v_h__2_971_){
_start:
{
if (lean_obj_tag(v_x_969_) == 0)
{
lean_object* v___x_972_; lean_object* v___x_973_; 
lean_dec(v_h__1_970_);
v___x_972_ = lean_box(0);
v___x_973_ = lean_apply_1(v_h__2_971_, v___x_972_);
return v___x_973_;
}
else
{
lean_object* v_val_974_; lean_object* v___x_975_; 
lean_dec(v_h__2_971_);
v_val_974_ = lean_ctor_get(v_x_969_, 0);
lean_inc(v_val_974_);
lean_dec_ref_known(v_x_969_, 1);
v___x_975_ = lean_apply_1(v_h__1_970_, v_val_974_);
return v___x_975_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_eraseList___redArg(lean_object* v_inst_976_, lean_object* v_l_977_, lean_object* v_toErase_978_){
_start:
{
if (lean_obj_tag(v_toErase_978_) == 0)
{
lean_dec_ref(v_inst_976_);
return v_l_977_;
}
else
{
lean_object* v_head_979_; lean_object* v_tail_980_; lean_object* v___x_981_; 
v_head_979_ = lean_ctor_get(v_toErase_978_, 0);
lean_inc(v_head_979_);
v_tail_980_ = lean_ctor_get(v_toErase_978_, 1);
lean_inc(v_tail_980_);
lean_dec_ref_known(v_toErase_978_, 2);
lean_inc_ref(v_inst_976_);
v___x_981_ = l_Std_Internal_List_eraseKey___redArg(v_inst_976_, v_head_979_, v_l_977_);
v_l_977_ = v___x_981_;
v_toErase_978_ = v_tail_980_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_eraseList(lean_object* v_00_u03b1_983_, lean_object* v_00_u03b2_984_, lean_object* v_inst_985_, lean_object* v_l_986_, lean_object* v_toErase_987_){
_start:
{
lean_object* v___x_988_; 
v___x_988_ = l_Std_Internal_List_eraseList___redArg(v_inst_985_, v_l_986_, v_toErase_987_);
return v___x_988_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__List_getLast_x3f_match__1_splitter___redArg(lean_object* v_x_989_, lean_object* v_h__1_990_, lean_object* v_h__2_991_){
_start:
{
if (lean_obj_tag(v_x_989_) == 0)
{
lean_object* v___x_992_; lean_object* v___x_993_; 
lean_dec(v_h__2_991_);
v___x_992_ = lean_box(0);
v___x_993_ = lean_apply_1(v_h__1_990_, v___x_992_);
return v___x_993_;
}
else
{
lean_object* v_head_994_; lean_object* v_tail_995_; lean_object* v___x_996_; 
lean_dec(v_h__1_990_);
v_head_994_ = lean_ctor_get(v_x_989_, 0);
lean_inc(v_head_994_);
v_tail_995_ = lean_ctor_get(v_x_989_, 1);
lean_inc(v_tail_995_);
lean_dec_ref_known(v_x_989_, 2);
v___x_996_ = lean_apply_2(v_h__2_991_, v_head_994_, v_tail_995_);
return v___x_996_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__List_getLast_x3f_match__1_splitter(lean_object* v_00_u03b1_997_, lean_object* v_motive_998_, lean_object* v_x_999_, lean_object* v_h__1_1000_, lean_object* v_h__2_1001_){
_start:
{
if (lean_obj_tag(v_x_999_) == 0)
{
lean_object* v___x_1002_; lean_object* v___x_1003_; 
lean_dec(v_h__2_1001_);
v___x_1002_ = lean_box(0);
v___x_1003_ = lean_apply_1(v_h__1_1000_, v___x_1002_);
return v___x_1003_;
}
else
{
lean_object* v_head_1004_; lean_object* v_tail_1005_; lean_object* v___x_1006_; 
lean_dec(v_h__1_1000_);
v_head_1004_ = lean_ctor_get(v_x_999_, 0);
lean_inc(v_head_1004_);
v_tail_1005_ = lean_ctor_get(v_x_999_, 1);
lean_inc(v_tail_1005_);
lean_dec_ref_known(v_x_999_, 2);
v___x_1006_ = lean_apply_2(v_h__2_1001_, v_head_1004_, v_tail_1005_);
return v___x_1006_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Option_getD_match__1_splitter___redArg(lean_object* v_opt_1007_, lean_object* v_h__1_1008_, lean_object* v_h__2_1009_){
_start:
{
if (lean_obj_tag(v_opt_1007_) == 0)
{
lean_object* v___x_1010_; lean_object* v___x_1011_; 
lean_dec(v_h__1_1008_);
v___x_1010_ = lean_box(0);
v___x_1011_ = lean_apply_1(v_h__2_1009_, v___x_1010_);
return v___x_1011_;
}
else
{
lean_object* v_val_1012_; lean_object* v___x_1013_; 
lean_dec(v_h__2_1009_);
v_val_1012_ = lean_ctor_get(v_opt_1007_, 0);
lean_inc(v_val_1012_);
lean_dec_ref_known(v_opt_1007_, 1);
v___x_1013_ = lean_apply_1(v_h__1_1008_, v_val_1012_);
return v___x_1013_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Option_getD_match__1_splitter(lean_object* v_00_u03b1_1014_, lean_object* v_motive_1015_, lean_object* v_opt_1016_, lean_object* v_h__1_1017_, lean_object* v_h__2_1018_){
_start:
{
if (lean_obj_tag(v_opt_1016_) == 0)
{
lean_object* v___x_1019_; lean_object* v___x_1020_; 
lean_dec(v_h__1_1017_);
v___x_1019_ = lean_box(0);
v___x_1020_ = lean_apply_1(v_h__2_1018_, v___x_1019_);
return v___x_1020_;
}
else
{
lean_object* v_val_1021_; lean_object* v___x_1022_; 
lean_dec(v_h__2_1018_);
v_val_1021_ = lean_ctor_get(v_opt_1016_, 0);
lean_inc(v_val_1021_);
lean_dec_ref_known(v_opt_1016_, 1);
v___x_1022_ = lean_apply_1(v_h__1_1017_, v_val_1021_);
return v___x_1022_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_leSigmaOfOrd___redArg(){
_start:
{
lean_object* v___x_1024_; 
v___x_1024_ = lean_box(0);
return v___x_1024_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_leSigmaOfOrd___redArg___boxed(lean_object* v___dummy_1025_){
_start:
{
lean_object* v_res_1026_; 
v_res_1026_ = l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_leSigmaOfOrd___redArg();
return v_res_1026_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_leSigmaOfOrd(lean_object* v_00_u03b1_1027_, lean_object* v_00_u03b2_1028_, lean_object* v_inst_1029_){
_start:
{
lean_object* v___x_1030_; 
v___x_1030_ = lean_box(0);
return v___x_1030_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_leSigmaOfOrd___boxed(lean_object* v_00_u03b1_1031_, lean_object* v_00_u03b2_1032_, lean_object* v_inst_1033_){
_start:
{
lean_object* v_res_1034_; 
v_res_1034_ = l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_leSigmaOfOrd(v_00_u03b1_1031_, v_00_u03b2_1032_, v_inst_1033_);
lean_dec_ref(v_inst_1033_);
return v_res_1034_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_instDecidableLESigma__std___redArg(lean_object* v_inst_1035_, lean_object* v_a_1036_, lean_object* v_b_1037_){
_start:
{
lean_object* v_fst_1038_; lean_object* v_fst_1039_; lean_object* v___x_1040_; uint8_t v___x_1041_; 
v_fst_1038_ = lean_ctor_get(v_a_1036_, 0);
lean_inc(v_fst_1038_);
lean_dec_ref(v_a_1036_);
v_fst_1039_ = lean_ctor_get(v_b_1037_, 0);
lean_inc(v_fst_1039_);
lean_dec_ref(v_b_1037_);
v___x_1040_ = lean_apply_2(v_inst_1035_, v_fst_1038_, v_fst_1039_);
v___x_1041_ = lean_unbox(v___x_1040_);
if (v___x_1041_ == 2)
{
uint8_t v___x_1042_; 
v___x_1042_ = 0;
return v___x_1042_;
}
else
{
uint8_t v___x_1043_; 
v___x_1043_ = 1;
return v___x_1043_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_instDecidableLESigma__std___redArg___boxed(lean_object* v_inst_1044_, lean_object* v_a_1045_, lean_object* v_b_1046_){
_start:
{
uint8_t v_res_1047_; lean_object* v_r_1048_; 
v_res_1047_ = l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_instDecidableLESigma__std___redArg(v_inst_1044_, v_a_1045_, v_b_1046_);
v_r_1048_ = lean_box(v_res_1047_);
return v_r_1048_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_instDecidableLESigma__std(lean_object* v_00_u03b1_1049_, lean_object* v_00_u03b2_1050_, lean_object* v_inst_1051_, lean_object* v_a_1052_, lean_object* v_b_1053_){
_start:
{
uint8_t v___x_1054_; 
v___x_1054_ = l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_instDecidableLESigma__std___redArg(v_inst_1051_, v_a_1052_, v_b_1053_);
return v___x_1054_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_instDecidableLESigma__std___boxed(lean_object* v_00_u03b1_1055_, lean_object* v_00_u03b2_1056_, lean_object* v_inst_1057_, lean_object* v_a_1058_, lean_object* v_b_1059_){
_start:
{
uint8_t v_res_1060_; lean_object* v_r_1061_; 
v_res_1060_ = l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_instDecidableLESigma__std(v_00_u03b1_1055_, v_00_u03b2_1056_, v_inst_1057_, v_a_1058_, v_b_1059_);
v_r_1061_ = lean_box(v_res_1060_);
return v_r_1061_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_minSigmaOfOrd___redArg___lam__0(lean_object* v_inst_1062_, lean_object* v_a_1063_, lean_object* v_b_1064_){
_start:
{
lean_object* v_fst_1065_; lean_object* v_fst_1066_; lean_object* v___x_1067_; uint8_t v___x_1068_; 
v_fst_1065_ = lean_ctor_get(v_a_1063_, 0);
v_fst_1066_ = lean_ctor_get(v_b_1064_, 0);
lean_inc(v_fst_1066_);
lean_inc(v_fst_1065_);
v___x_1067_ = lean_apply_2(v_inst_1062_, v_fst_1065_, v_fst_1066_);
v___x_1068_ = lean_unbox(v___x_1067_);
if (v___x_1068_ == 2)
{
lean_dec_ref(v_a_1063_);
return v_b_1064_;
}
else
{
lean_dec_ref(v_b_1064_);
return v_a_1063_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_minSigmaOfOrd___redArg(lean_object* v_inst_1069_){
_start:
{
lean_object* v___f_1070_; 
v___f_1070_ = lean_alloc_closure((void*)(l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_minSigmaOfOrd___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1070_, 0, v_inst_1069_);
return v___f_1070_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_minSigmaOfOrd(lean_object* v_00_u03b1_1071_, lean_object* v_00_u03b2_1072_, lean_object* v_inst_1073_){
_start:
{
lean_object* v___f_1074_; 
v___f_1074_ = lean_alloc_closure((void*)(l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_minSigmaOfOrd___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1074_, 0, v_inst_1073_);
return v___f_1074_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_minEntry_x3f___redArg(lean_object* v_inst_1075_, lean_object* v_xs_1076_){
_start:
{
lean_object* v___f_1077_; lean_object* v___x_1078_; 
v___f_1077_ = lean_alloc_closure((void*)(l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_minSigmaOfOrd___redArg___lam__0), 3, 1);
lean_closure_set(v___f_1077_, 0, v_inst_1075_);
v___x_1078_ = l_List_min_x3f___redArg(v___f_1077_, v_xs_1076_);
return v___x_1078_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_minEntry_x3f(lean_object* v_00_u03b1_1079_, lean_object* v_00_u03b2_1080_, lean_object* v_inst_1081_, lean_object* v_xs_1082_){
_start:
{
lean_object* v___x_1083_; 
v___x_1083_ = l_Std_Internal_List_minEntry_x3f___redArg(v_inst_1081_, v_xs_1082_);
return v___x_1083_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_minKey_x3f___redArg(lean_object* v_inst_1084_, lean_object* v_xs_1085_){
_start:
{
lean_object* v___x_1086_; 
v___x_1086_ = l_Std_Internal_List_minEntry_x3f___redArg(v_inst_1084_, v_xs_1085_);
if (lean_obj_tag(v___x_1086_) == 0)
{
lean_object* v___x_1087_; 
v___x_1087_ = lean_box(0);
return v___x_1087_;
}
else
{
lean_object* v_val_1088_; lean_object* v___x_1090_; uint8_t v_isShared_1091_; uint8_t v_isSharedCheck_1096_; 
v_val_1088_ = lean_ctor_get(v___x_1086_, 0);
v_isSharedCheck_1096_ = !lean_is_exclusive(v___x_1086_);
if (v_isSharedCheck_1096_ == 0)
{
v___x_1090_ = v___x_1086_;
v_isShared_1091_ = v_isSharedCheck_1096_;
goto v_resetjp_1089_;
}
else
{
lean_inc(v_val_1088_);
lean_dec(v___x_1086_);
v___x_1090_ = lean_box(0);
v_isShared_1091_ = v_isSharedCheck_1096_;
goto v_resetjp_1089_;
}
v_resetjp_1089_:
{
lean_object* v_fst_1092_; lean_object* v___x_1094_; 
v_fst_1092_ = lean_ctor_get(v_val_1088_, 0);
lean_inc(v_fst_1092_);
lean_dec(v_val_1088_);
if (v_isShared_1091_ == 0)
{
lean_ctor_set(v___x_1090_, 0, v_fst_1092_);
v___x_1094_ = v___x_1090_;
goto v_reusejp_1093_;
}
else
{
lean_object* v_reuseFailAlloc_1095_; 
v_reuseFailAlloc_1095_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1095_, 0, v_fst_1092_);
v___x_1094_ = v_reuseFailAlloc_1095_;
goto v_reusejp_1093_;
}
v_reusejp_1093_:
{
return v___x_1094_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_minKey_x3f(lean_object* v_00_u03b1_1097_, lean_object* v_00_u03b2_1098_, lean_object* v_inst_1099_, lean_object* v_xs_1100_){
_start:
{
lean_object* v___x_1101_; 
v___x_1101_ = l_Std_Internal_List_minKey_x3f___redArg(v_inst_1099_, v_xs_1100_);
return v___x_1101_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_minEntry_x3f__cons_match__1_splitter___redArg(lean_object* v_x_1102_, lean_object* v_h__1_1103_, lean_object* v_h__2_1104_){
_start:
{
if (lean_obj_tag(v_x_1102_) == 0)
{
lean_object* v___x_1105_; lean_object* v___x_1106_; 
lean_dec(v_h__2_1104_);
v___x_1105_ = lean_box(0);
v___x_1106_ = lean_apply_1(v_h__1_1103_, v___x_1105_);
return v___x_1106_;
}
else
{
lean_object* v_val_1107_; lean_object* v___x_1108_; 
lean_dec(v_h__1_1103_);
v_val_1107_ = lean_ctor_get(v_x_1102_, 0);
lean_inc(v_val_1107_);
lean_dec_ref_known(v_x_1102_, 1);
v___x_1108_ = lean_apply_1(v_h__2_1104_, v_val_1107_);
return v___x_1108_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_minEntry_x3f__cons_match__1_splitter(lean_object* v_00_u03b1_1109_, lean_object* v_00_u03b2_1110_, lean_object* v_motive_1111_, lean_object* v_x_1112_, lean_object* v_h__1_1113_, lean_object* v_h__2_1114_){
_start:
{
if (lean_obj_tag(v_x_1112_) == 0)
{
lean_object* v___x_1115_; lean_object* v___x_1116_; 
lean_dec(v_h__2_1114_);
v___x_1115_ = lean_box(0);
v___x_1116_ = lean_apply_1(v_h__1_1113_, v___x_1115_);
return v___x_1116_;
}
else
{
lean_object* v_val_1117_; lean_object* v___x_1118_; 
lean_dec(v_h__1_1113_);
v_val_1117_ = lean_ctor_get(v_x_1112_, 0);
lean_inc(v_val_1117_);
lean_dec_ref_known(v_x_1112_, 1);
v___x_1118_ = lean_apply_1(v_h__2_1114_, v_val_1117_);
return v___x_1118_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_minKey___redArg(lean_object* v_inst_1119_, lean_object* v_xs_1120_){
_start:
{
lean_object* v___x_1121_; lean_object* v_val_1122_; 
v___x_1121_ = l_Std_Internal_List_minKey_x3f___redArg(v_inst_1119_, v_xs_1120_);
v_val_1122_ = lean_ctor_get(v___x_1121_, 0);
lean_inc(v_val_1122_);
lean_dec(v___x_1121_);
return v_val_1122_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_minKey(lean_object* v_00_u03b1_1123_, lean_object* v_00_u03b2_1124_, lean_object* v_inst_1125_, lean_object* v_xs_1126_, lean_object* v_h_1127_){
_start:
{
lean_object* v___x_1128_; 
v___x_1128_ = l_Std_Internal_List_minKey___redArg(v_inst_1125_, v_xs_1126_);
return v___x_1128_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_minKey_x21___redArg(lean_object* v_inst_1129_, lean_object* v_inst_1130_, lean_object* v_xs_1131_){
_start:
{
lean_object* v___x_1132_; 
v___x_1132_ = l_Std_Internal_List_minKey_x3f___redArg(v_inst_1129_, v_xs_1131_);
if (lean_obj_tag(v___x_1132_) == 0)
{
lean_object* v___x_1133_; lean_object* v___x_1134_; 
v___x_1133_ = lean_obj_once(&l_Std_Internal_List_getValueCast_x21___redArg___closed__3, &l_Std_Internal_List_getValueCast_x21___redArg___closed__3_once, _init_l_Std_Internal_List_getValueCast_x21___redArg___closed__3);
v___x_1134_ = l_panic___redArg(v_inst_1130_, v___x_1133_);
return v___x_1134_;
}
else
{
lean_object* v_val_1135_; 
v_val_1135_ = lean_ctor_get(v___x_1132_, 0);
lean_inc(v_val_1135_);
lean_dec_ref_known(v___x_1132_, 1);
return v_val_1135_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_minKey_x21___redArg___boxed(lean_object* v_inst_1136_, lean_object* v_inst_1137_, lean_object* v_xs_1138_){
_start:
{
lean_object* v_res_1139_; 
v_res_1139_ = l_Std_Internal_List_minKey_x21___redArg(v_inst_1136_, v_inst_1137_, v_xs_1138_);
lean_dec(v_inst_1137_);
return v_res_1139_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_minKey_x21(lean_object* v_00_u03b1_1140_, lean_object* v_00_u03b2_1141_, lean_object* v_inst_1142_, lean_object* v_inst_1143_, lean_object* v_xs_1144_){
_start:
{
lean_object* v___x_1145_; 
v___x_1145_ = l_Std_Internal_List_minKey_x21___redArg(v_inst_1142_, v_inst_1143_, v_xs_1144_);
return v___x_1145_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_minKey_x21___boxed(lean_object* v_00_u03b1_1146_, lean_object* v_00_u03b2_1147_, lean_object* v_inst_1148_, lean_object* v_inst_1149_, lean_object* v_xs_1150_){
_start:
{
lean_object* v_res_1151_; 
v_res_1151_ = l_Std_Internal_List_minKey_x21(v_00_u03b1_1146_, v_00_u03b2_1147_, v_inst_1148_, v_inst_1149_, v_xs_1150_);
lean_dec(v_inst_1149_);
return v_res_1151_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_minKeyD___redArg(lean_object* v_inst_1152_, lean_object* v_xs_1153_, lean_object* v_fallback_1154_){
_start:
{
lean_object* v___x_1155_; 
v___x_1155_ = l_Std_Internal_List_minKey_x3f___redArg(v_inst_1152_, v_xs_1153_);
if (lean_obj_tag(v___x_1155_) == 0)
{
lean_inc(v_fallback_1154_);
return v_fallback_1154_;
}
else
{
lean_object* v_val_1156_; 
v_val_1156_ = lean_ctor_get(v___x_1155_, 0);
lean_inc(v_val_1156_);
lean_dec_ref_known(v___x_1155_, 1);
return v_val_1156_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_minKeyD___redArg___boxed(lean_object* v_inst_1157_, lean_object* v_xs_1158_, lean_object* v_fallback_1159_){
_start:
{
lean_object* v_res_1160_; 
v_res_1160_ = l_Std_Internal_List_minKeyD___redArg(v_inst_1157_, v_xs_1158_, v_fallback_1159_);
lean_dec(v_fallback_1159_);
return v_res_1160_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_minKeyD(lean_object* v_00_u03b1_1161_, lean_object* v_00_u03b2_1162_, lean_object* v_inst_1163_, lean_object* v_xs_1164_, lean_object* v_fallback_1165_){
_start:
{
lean_object* v___x_1166_; 
v___x_1166_ = l_Std_Internal_List_minKeyD___redArg(v_inst_1163_, v_xs_1164_, v_fallback_1165_);
return v___x_1166_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_minKeyD___boxed(lean_object* v_00_u03b1_1167_, lean_object* v_00_u03b2_1168_, lean_object* v_inst_1169_, lean_object* v_xs_1170_, lean_object* v_fallback_1171_){
_start:
{
lean_object* v_res_1172_; 
v_res_1172_ = l_Std_Internal_List_minKeyD(v_00_u03b1_1167_, v_00_u03b2_1168_, v_inst_1169_, v_xs_1170_, v_fallback_1171_);
lean_dec(v_fallback_1171_);
return v_res_1172_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_maxKey_x3f___redArg(lean_object* v_inst_1173_, lean_object* v_xs_1174_){
_start:
{
lean_object* v___f_1175_; lean_object* v___x_1176_; 
v___f_1175_ = lean_alloc_closure((void*)(l_Ord_opposite___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1175_, 0, v_inst_1173_);
v___x_1176_ = l_Std_Internal_List_minKey_x3f___redArg(v___f_1175_, v_xs_1174_);
return v___x_1176_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_maxKey_x3f(lean_object* v_00_u03b1_1177_, lean_object* v_00_u03b2_1178_, lean_object* v_inst_1179_, lean_object* v_xs_1180_){
_start:
{
lean_object* v___f_1181_; lean_object* v___x_1182_; 
v___f_1181_ = lean_alloc_closure((void*)(l_Ord_opposite___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1181_, 0, v_inst_1179_);
v___x_1182_ = l_Std_Internal_List_minKey_x3f___redArg(v___f_1181_, v_xs_1180_);
return v___x_1182_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_maxKey___redArg(lean_object* v_inst_1183_, lean_object* v_xs_1184_){
_start:
{
lean_object* v___f_1185_; lean_object* v___x_1186_; 
v___f_1185_ = lean_alloc_closure((void*)(l_Ord_opposite___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1185_, 0, v_inst_1183_);
v___x_1186_ = l_Std_Internal_List_minKey___redArg(v___f_1185_, v_xs_1184_);
return v___x_1186_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_maxKey(lean_object* v_00_u03b1_1187_, lean_object* v_00_u03b2_1188_, lean_object* v_inst_1189_, lean_object* v_xs_1190_, lean_object* v_h_1191_){
_start:
{
lean_object* v___f_1192_; lean_object* v___x_1193_; 
v___f_1192_ = lean_alloc_closure((void*)(l_Ord_opposite___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1192_, 0, v_inst_1189_);
v___x_1193_ = l_Std_Internal_List_minKey___redArg(v___f_1192_, v_xs_1190_);
return v___x_1193_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_maxKey_x21___redArg(lean_object* v_inst_1194_, lean_object* v_inst_1195_, lean_object* v_xs_1196_){
_start:
{
lean_object* v___f_1197_; lean_object* v___x_1198_; 
v___f_1197_ = lean_alloc_closure((void*)(l_Ord_opposite___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1197_, 0, v_inst_1194_);
v___x_1198_ = l_Std_Internal_List_minKey_x3f___redArg(v___f_1197_, v_xs_1196_);
if (lean_obj_tag(v___x_1198_) == 0)
{
lean_object* v___x_1199_; lean_object* v___x_1200_; 
v___x_1199_ = lean_obj_once(&l_Std_Internal_List_getValueCast_x21___redArg___closed__3, &l_Std_Internal_List_getValueCast_x21___redArg___closed__3_once, _init_l_Std_Internal_List_getValueCast_x21___redArg___closed__3);
v___x_1200_ = l_panic___redArg(v_inst_1195_, v___x_1199_);
return v___x_1200_;
}
else
{
lean_object* v_val_1201_; 
v_val_1201_ = lean_ctor_get(v___x_1198_, 0);
lean_inc(v_val_1201_);
lean_dec_ref_known(v___x_1198_, 1);
return v_val_1201_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_maxKey_x21___redArg___boxed(lean_object* v_inst_1202_, lean_object* v_inst_1203_, lean_object* v_xs_1204_){
_start:
{
lean_object* v_res_1205_; 
v_res_1205_ = l_Std_Internal_List_maxKey_x21___redArg(v_inst_1202_, v_inst_1203_, v_xs_1204_);
lean_dec(v_inst_1203_);
return v_res_1205_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_maxKey_x21(lean_object* v_00_u03b1_1206_, lean_object* v_00_u03b2_1207_, lean_object* v_inst_1208_, lean_object* v_inst_1209_, lean_object* v_xs_1210_){
_start:
{
lean_object* v___x_1211_; 
v___x_1211_ = l_Std_Internal_List_maxKey_x21___redArg(v_inst_1208_, v_inst_1209_, v_xs_1210_);
return v___x_1211_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_maxKey_x21___boxed(lean_object* v_00_u03b1_1212_, lean_object* v_00_u03b2_1213_, lean_object* v_inst_1214_, lean_object* v_inst_1215_, lean_object* v_xs_1216_){
_start:
{
lean_object* v_res_1217_; 
v_res_1217_ = l_Std_Internal_List_maxKey_x21(v_00_u03b1_1212_, v_00_u03b2_1213_, v_inst_1214_, v_inst_1215_, v_xs_1216_);
lean_dec(v_inst_1215_);
return v_res_1217_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_maxKeyD___redArg(lean_object* v_inst_1218_, lean_object* v_xs_1219_, lean_object* v_fallback_1220_){
_start:
{
lean_object* v___f_1221_; lean_object* v___x_1222_; 
v___f_1221_ = lean_alloc_closure((void*)(l_Ord_opposite___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1221_, 0, v_inst_1218_);
v___x_1222_ = l_Std_Internal_List_minKeyD___redArg(v___f_1221_, v_xs_1219_, v_fallback_1220_);
return v___x_1222_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_maxKeyD___redArg___boxed(lean_object* v_inst_1223_, lean_object* v_xs_1224_, lean_object* v_fallback_1225_){
_start:
{
lean_object* v_res_1226_; 
v_res_1226_ = l_Std_Internal_List_maxKeyD___redArg(v_inst_1223_, v_xs_1224_, v_fallback_1225_);
lean_dec(v_fallback_1225_);
return v_res_1226_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_maxKeyD(lean_object* v_00_u03b1_1227_, lean_object* v_00_u03b2_1228_, lean_object* v_inst_1229_, lean_object* v_xs_1230_, lean_object* v_fallback_1231_){
_start:
{
lean_object* v___f_1232_; lean_object* v___x_1233_; 
v___f_1232_ = lean_alloc_closure((void*)(l_Ord_opposite___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1232_, 0, v_inst_1229_);
v___x_1233_ = l_Std_Internal_List_minKeyD___redArg(v___f_1232_, v_xs_1230_, v_fallback_1231_);
return v___x_1233_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_maxKeyD___boxed(lean_object* v_00_u03b1_1234_, lean_object* v_00_u03b2_1235_, lean_object* v_inst_1236_, lean_object* v_xs_1237_, lean_object* v_fallback_1238_){
_start:
{
lean_object* v_res_1239_; 
v_res_1239_ = l_Std_Internal_List_maxKeyD(v_00_u03b1_1234_, v_00_u03b2_1235_, v_inst_1236_, v_xs_1237_, v_fallback_1238_);
lean_dec(v_fallback_1238_);
return v_res_1239_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_interSmallerFn___redArg(lean_object* v_inst_1240_, lean_object* v_l_1241_, lean_object* v_sofar_1242_, lean_object* v_k_1243_){
_start:
{
lean_object* v___x_1244_; 
lean_inc_ref(v_inst_1240_);
v___x_1244_ = l_Std_Internal_List_getEntry_x3f___redArg(v_inst_1240_, v_k_1243_, v_l_1241_);
if (lean_obj_tag(v___x_1244_) == 0)
{
lean_dec_ref(v_inst_1240_);
return v_sofar_1242_;
}
else
{
lean_object* v_val_1245_; lean_object* v_fst_1246_; lean_object* v_snd_1247_; lean_object* v___x_1248_; 
v_val_1245_ = lean_ctor_get(v___x_1244_, 0);
lean_inc(v_val_1245_);
lean_dec_ref_known(v___x_1244_, 1);
v_fst_1246_ = lean_ctor_get(v_val_1245_, 0);
lean_inc(v_fst_1246_);
v_snd_1247_ = lean_ctor_get(v_val_1245_, 1);
lean_inc(v_snd_1247_);
lean_dec(v_val_1245_);
v___x_1248_ = l_Std_Internal_List_insertEntry___redArg(v_inst_1240_, v_fst_1246_, v_snd_1247_, v_sofar_1242_);
return v___x_1248_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_interSmallerFn(lean_object* v_00_u03b1_1249_, lean_object* v_00_u03b2_1250_, lean_object* v_inst_1251_, lean_object* v_l_1252_, lean_object* v_sofar_1253_, lean_object* v_k_1254_){
_start:
{
lean_object* v___x_1255_; 
v___x_1255_ = l_Std_Internal_List_interSmallerFn___redArg(v_inst_1251_, v_l_1252_, v_sofar_1253_, v_k_1254_);
return v___x_1255_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_interSmallerFn_match__1_splitter___redArg(lean_object* v_x_1256_, lean_object* v_h__1_1257_, lean_object* v_h__2_1258_){
_start:
{
if (lean_obj_tag(v_x_1256_) == 0)
{
lean_object* v___x_1259_; lean_object* v___x_1260_; 
lean_dec(v_h__1_1257_);
v___x_1259_ = lean_box(0);
v___x_1260_ = lean_apply_1(v_h__2_1258_, v___x_1259_);
return v___x_1260_;
}
else
{
lean_object* v_val_1261_; lean_object* v___x_1262_; 
lean_dec(v_h__2_1258_);
v_val_1261_ = lean_ctor_get(v_x_1256_, 0);
lean_inc(v_val_1261_);
lean_dec_ref_known(v_x_1256_, 1);
v___x_1262_ = lean_apply_1(v_h__1_1257_, v_val_1261_);
return v___x_1262_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Internal_List_Associative_0__Std_Internal_List_interSmallerFn_match__1_splitter(lean_object* v_00_u03b1_1263_, lean_object* v_00_u03b2_1264_, lean_object* v_motive_1265_, lean_object* v_x_1266_, lean_object* v_h__1_1267_, lean_object* v_h__2_1268_){
_start:
{
if (lean_obj_tag(v_x_1266_) == 0)
{
lean_object* v___x_1269_; lean_object* v___x_1270_; 
lean_dec(v_h__1_1267_);
v___x_1269_ = lean_box(0);
v___x_1270_ = lean_apply_1(v_h__2_1268_, v___x_1269_);
return v___x_1270_;
}
else
{
lean_object* v_val_1271_; lean_object* v___x_1272_; 
lean_dec(v_h__2_1268_);
v_val_1271_ = lean_ctor_get(v_x_1266_, 0);
lean_inc(v_val_1271_);
lean_dec_ref_known(v_x_1266_, 1);
v___x_1272_ = lean_apply_1(v_h__1_1267_, v_val_1271_);
return v___x_1272_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_interSmaller___redArg___lam__0(lean_object* v_inst_1273_, lean_object* v_l_u2081_1274_, lean_object* v_sofar_1275_, lean_object* v_kv_1276_){
_start:
{
lean_object* v_fst_1277_; lean_object* v___x_1278_; 
v_fst_1277_ = lean_ctor_get(v_kv_1276_, 0);
lean_inc(v_fst_1277_);
lean_dec_ref(v_kv_1276_);
v___x_1278_ = l_Std_Internal_List_interSmallerFn___redArg(v_inst_1273_, v_l_u2081_1274_, v_sofar_1275_, v_fst_1277_);
return v___x_1278_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_interSmaller___redArg(lean_object* v_inst_1279_, lean_object* v_l_u2081_1280_, lean_object* v_l_u2082_1281_){
_start:
{
lean_object* v___f_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; 
v___f_1282_ = lean_alloc_closure((void*)(l_Std_Internal_List_interSmaller___redArg___lam__0), 4, 2);
lean_closure_set(v___f_1282_, 0, v_inst_1279_);
lean_closure_set(v___f_1282_, 1, v_l_u2081_1280_);
v___x_1283_ = lean_box(0);
v___x_1284_ = l_List_foldl___redArg(v___f_1282_, v___x_1283_, v_l_u2082_1281_);
return v___x_1284_;
}
}
LEAN_EXPORT lean_object* l_Std_Internal_List_interSmaller(lean_object* v_00_u03b1_1285_, lean_object* v_00_u03b2_1286_, lean_object* v_inst_1287_, lean_object* v_l_u2081_1288_, lean_object* v_l_u2082_1289_){
_start:
{
lean_object* v___x_1290_; 
v___x_1290_ = l_Std_Internal_List_interSmaller___redArg(v_inst_1287_, v_l_u2081_1288_, v_l_u2082_1289_);
return v___x_1290_;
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
