// Lean compiler output
// Module: Std.Time.Internal.Bounded
// Imports: public import Init.Data.Int.DivMod.Lemmas public import Init.Data.Order.Ord public import Init.Data.Int.Repr public import Init.Omega import Init.Ext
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
lean_object* lean_int_emod(lean_object*, lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_int_dec_le(lean_object*, lean_object*);
lean_object* lean_int_mod(lean_object*, lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
lean_object* l_Int_repr(lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
lean_object* lean_int_sub(lean_object*, lean_object*);
lean_object* lean_int_mul(lean_object*, lean_object*);
lean_object* l_instOrdInt___lam__0___boxed(lean_object*, lean_object*);
lean_object* l_compareOn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_abs(lean_object*);
lean_object* l_Int_toNat(lean_object*);
lean_object* lean_int_ediv(lean_object*, lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instLE___redArg();
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instLE___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instLE(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instLE___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instLT___redArg();
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instLT___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instLT(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instLT___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instOrd___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instOrd___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Std_Time_Internal_Bounded_instOrd___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_Internal_Bounded_instOrd___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_Internal_Bounded_instOrd___redArg___closed__0 = (const lean_object*)&l_Std_Time_Internal_Bounded_instOrd___redArg___closed__0_value;
static const lean_closure_object l_Std_Time_Internal_Bounded_instOrd___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instOrdInt___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_Internal_Bounded_instOrd___redArg___closed__1 = (const lean_object*)&l_Std_Time_Internal_Bounded_instOrd___redArg___closed__1_value;
static const lean_closure_object l_Std_Time_Internal_Bounded_instOrd___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_compareOn___boxed, .m_arity = 6, .m_num_fixed = 4, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_Time_Internal_Bounded_instOrd___redArg___closed__1_value),((lean_object*)&l_Std_Time_Internal_Bounded_instOrd___redArg___closed__0_value)} };
static const lean_object* l_Std_Time_Internal_Bounded_instOrd___redArg___closed__2 = (const lean_object*)&l_Std_Time_Internal_Bounded_instOrd___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instOrd___redArg();
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instOrd___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instOrd(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instOrd___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Std_Time_Internal_Bounded_instRepr___redArg___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_Internal_Bounded_instRepr___redArg___lam__0___closed__0;
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instRepr___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instRepr___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Time_Internal_Bounded_instRepr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Time_Internal_Bounded_instRepr___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Time_Internal_Bounded_instRepr___redArg___closed__0 = (const lean_object*)&l_Std_Time_Internal_Bounded_instRepr___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instRepr___redArg();
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instRepr___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instRepr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instRepr___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Time_Internal_Bounded_instDecidableEq___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instDecidableEq___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Time_Internal_Bounded_instDecidableEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instDecidableEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Time_Internal_Bounded_instDecidableLe___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instDecidableLe___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Time_Internal_Bounded_instDecidableLe(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instDecidableLe___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_cast___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_cast___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_cast(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_cast___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_mk___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_mk___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_mk(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_mk___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_ofInt_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_ofInt_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Std_Time_Internal_Bounded_LE_ofNatWrapping___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Time_Internal_Bounded_LE_ofNatWrapping___redArg___closed__0;
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofNatWrapping___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofNatWrapping___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofNatWrapping(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofNatWrapping___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_instOfNatHAddIntCast(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_instOfNatHAddIntCast___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_instInhabitedHAddIntCast(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_instInhabitedHAddIntCast___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_mk___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_mk___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_mk(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_mk___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_exact(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofInt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofInt___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofNat___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofNat(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofNat___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofNat_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofNat_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofNat_x27___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofNat_x27(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofNat_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_clip___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_clip___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_clip(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_clip___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_toNat___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_toNat___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_toNat(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_toNat___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_toNat_x27___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_toNat_x27___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_toNat_x27(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_toNat_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_toInt___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_toInt___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_toInt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_toInt___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_toFin___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_toFin___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_toFin(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_toFin___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofFin___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofFin(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofFin___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofFin_x27___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofFin_x27(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofFin_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_byEmod___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_byEmod___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_byEmod(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_byEmod___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_byMod___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_byMod___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_byMod(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_byMod___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_truncate___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_truncate___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_truncate(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_truncate___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_truncateTop___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_truncateTop___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_truncateTop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_truncateTop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_truncateBottom___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_truncateBottom___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_truncateBottom(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_truncateBottom___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_neg___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_neg___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_neg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_neg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_add___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_add___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_add(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_add___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_addProven___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_addProven___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_addProven(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_addProven___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_addTop___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_addTop___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_addTop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_addTop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_subBottom___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_subBottom___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_subBottom(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_subBottom___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_addBounds___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_addBounds___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_addBounds(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_addBounds___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_sub___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_sub___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_sub(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_sub___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_subBounds___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_subBounds___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_subBounds(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_subBounds___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_emod___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_emod___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_emod(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_emod___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_mod___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_mod___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_mod(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_mod___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_mul__pos___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_mul__pos___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_mul__pos(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_mul__pos___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_mul__neg___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_mul__neg___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_mul__neg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_mul__neg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ediv___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ediv___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ediv(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ediv___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_eq(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_eq___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_expand___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_expand___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_expand(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_expand___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_expandTop___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_expandTop___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_expandTop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_expandTop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_expandBottom___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_expandBottom___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_expandBottom(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_expandBottom___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_succ___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_succ___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_succ(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_succ___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_abs___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_abs___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_abs(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_abs___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_max___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_max___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_max(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_max___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instLE___redArg(){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_box(0);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instLE___redArg___boxed(lean_object* v___dummy_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Std_Time_Internal_Bounded_instLE___redArg();
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instLE(lean_object* v_rel_5_, lean_object* v_n_6_, lean_object* v_m_7_){
_start:
{
lean_object* v___x_8_; 
v___x_8_ = lean_box(0);
return v___x_8_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instLE___boxed(lean_object* v_rel_9_, lean_object* v_n_10_, lean_object* v_m_11_){
_start:
{
lean_object* v_res_12_; 
v_res_12_ = l_Std_Time_Internal_Bounded_instLE(v_rel_9_, v_n_10_, v_m_11_);
lean_dec(v_m_11_);
lean_dec(v_n_10_);
return v_res_12_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instLT___redArg(){
_start:
{
lean_object* v___x_14_; 
v___x_14_ = lean_box(0);
return v___x_14_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instLT___redArg___boxed(lean_object* v___dummy_15_){
_start:
{
lean_object* v_res_16_; 
v_res_16_ = l_Std_Time_Internal_Bounded_instLT___redArg();
return v_res_16_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instLT(lean_object* v_rel_17_, lean_object* v_n_18_, lean_object* v_m_19_){
_start:
{
lean_object* v___x_20_; 
v___x_20_ = lean_box(0);
return v___x_20_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instLT___boxed(lean_object* v_rel_21_, lean_object* v_n_22_, lean_object* v_m_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = l_Std_Time_Internal_Bounded_instLT(v_rel_21_, v_n_22_, v_m_23_);
lean_dec(v_m_23_);
lean_dec(v_n_22_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instOrd___redArg___lam__0(lean_object* v_x_25_){
_start:
{
lean_inc(v_x_25_);
return v_x_25_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instOrd___redArg___lam__0___boxed(lean_object* v_x_26_){
_start:
{
lean_object* v_res_27_; 
v_res_27_ = l_Std_Time_Internal_Bounded_instOrd___redArg___lam__0(v_x_26_);
lean_dec(v_x_26_);
return v_res_27_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instOrd___redArg(){
_start:
{
lean_object* v___x_34_; 
v___x_34_ = ((lean_object*)(l_Std_Time_Internal_Bounded_instOrd___redArg___closed__2));
return v___x_34_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instOrd___redArg___boxed(lean_object* v___dummy_35_){
_start:
{
lean_object* v_res_36_; 
v_res_36_ = l_Std_Time_Internal_Bounded_instOrd___redArg();
return v_res_36_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instOrd(lean_object* v_rel_37_, lean_object* v_n_38_, lean_object* v_m_39_){
_start:
{
lean_object* v___x_40_; 
v___x_40_ = ((lean_object*)(l_Std_Time_Internal_Bounded_instOrd___redArg___closed__2));
return v___x_40_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instOrd___boxed(lean_object* v_rel_41_, lean_object* v_n_42_, lean_object* v_m_43_){
_start:
{
lean_object* v_res_44_; 
v_res_44_ = l_Std_Time_Internal_Bounded_instOrd(v_rel_41_, v_n_42_, v_m_43_);
lean_dec(v_m_43_);
lean_dec(v_n_42_);
return v_res_44_;
}
}
static lean_object* _init_l_Std_Time_Internal_Bounded_instRepr___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_45_; lean_object* v___x_46_; 
v___x_45_ = lean_unsigned_to_nat(0u);
v___x_46_ = lean_nat_to_int(v___x_45_);
return v___x_46_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instRepr___redArg___lam__0(lean_object* v_n_47_, lean_object* v___y_48_){
_start:
{
lean_object* v___x_49_; uint8_t v___x_50_; 
v___x_49_ = lean_obj_once(&l_Std_Time_Internal_Bounded_instRepr___redArg___lam__0___closed__0, &l_Std_Time_Internal_Bounded_instRepr___redArg___lam__0___closed__0_once, _init_l_Std_Time_Internal_Bounded_instRepr___redArg___lam__0___closed__0);
v___x_50_ = lean_int_dec_lt(v_n_47_, v___x_49_);
if (v___x_50_ == 0)
{
lean_object* v___x_51_; lean_object* v___x_52_; 
v___x_51_ = l_Int_repr(v_n_47_);
v___x_52_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_52_, 0, v___x_51_);
return v___x_52_;
}
else
{
lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; 
v___x_53_ = l_Int_repr(v_n_47_);
v___x_54_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_54_, 0, v___x_53_);
v___x_55_ = l_Repr_addAppParen(v___x_54_, v___y_48_);
return v___x_55_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instRepr___redArg___lam__0___boxed(lean_object* v_n_56_, lean_object* v___y_57_){
_start:
{
lean_object* v_res_58_; 
v_res_58_ = l_Std_Time_Internal_Bounded_instRepr___redArg___lam__0(v_n_56_, v___y_57_);
lean_dec(v___y_57_);
lean_dec(v_n_56_);
return v_res_58_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instRepr___redArg(){
_start:
{
lean_object* v___f_61_; 
v___f_61_ = ((lean_object*)(l_Std_Time_Internal_Bounded_instRepr___redArg___closed__0));
return v___f_61_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instRepr___redArg___boxed(lean_object* v___dummy_62_){
_start:
{
lean_object* v_res_63_; 
v_res_63_ = l_Std_Time_Internal_Bounded_instRepr___redArg();
return v_res_63_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instRepr(lean_object* v_rel_64_, lean_object* v_m_65_, lean_object* v_n_66_){
_start:
{
lean_object* v___f_67_; 
v___f_67_ = ((lean_object*)(l_Std_Time_Internal_Bounded_instRepr___redArg___closed__0));
return v___f_67_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instRepr___boxed(lean_object* v_rel_68_, lean_object* v_m_69_, lean_object* v_n_70_){
_start:
{
lean_object* v_res_71_; 
v_res_71_ = l_Std_Time_Internal_Bounded_instRepr(v_rel_68_, v_m_69_, v_n_70_);
lean_dec(v_n_70_);
lean_dec(v_m_69_);
return v_res_71_;
}
}
LEAN_EXPORT uint8_t l_Std_Time_Internal_Bounded_instDecidableEq___redArg(lean_object* v_a_72_, lean_object* v_b_73_){
_start:
{
uint8_t v___x_74_; 
v___x_74_ = lean_int_dec_eq(v_a_72_, v_b_73_);
return v___x_74_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instDecidableEq___redArg___boxed(lean_object* v_a_75_, lean_object* v_b_76_){
_start:
{
uint8_t v_res_77_; lean_object* v_r_78_; 
v_res_77_ = l_Std_Time_Internal_Bounded_instDecidableEq___redArg(v_a_75_, v_b_76_);
lean_dec(v_b_76_);
lean_dec(v_a_75_);
v_r_78_ = lean_box(v_res_77_);
return v_r_78_;
}
}
LEAN_EXPORT uint8_t l_Std_Time_Internal_Bounded_instDecidableEq(lean_object* v_rel_79_, lean_object* v_n_80_, lean_object* v_m_81_, lean_object* v_a_82_, lean_object* v_b_83_){
_start:
{
uint8_t v___x_84_; 
v___x_84_ = lean_int_dec_eq(v_a_82_, v_b_83_);
return v___x_84_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instDecidableEq___boxed(lean_object* v_rel_85_, lean_object* v_n_86_, lean_object* v_m_87_, lean_object* v_a_88_, lean_object* v_b_89_){
_start:
{
uint8_t v_res_90_; lean_object* v_r_91_; 
v_res_90_ = l_Std_Time_Internal_Bounded_instDecidableEq(v_rel_85_, v_n_86_, v_m_87_, v_a_88_, v_b_89_);
lean_dec(v_b_89_);
lean_dec(v_a_88_);
lean_dec(v_m_87_);
lean_dec(v_n_86_);
v_r_91_ = lean_box(v_res_90_);
return v_r_91_;
}
}
LEAN_EXPORT uint8_t l_Std_Time_Internal_Bounded_instDecidableLe___redArg(lean_object* v_x_92_, lean_object* v_y_93_){
_start:
{
uint8_t v___x_94_; 
v___x_94_ = lean_int_dec_le(v_x_92_, v_y_93_);
return v___x_94_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instDecidableLe___redArg___boxed(lean_object* v_x_95_, lean_object* v_y_96_){
_start:
{
uint8_t v_res_97_; lean_object* v_r_98_; 
v_res_97_ = l_Std_Time_Internal_Bounded_instDecidableLe___redArg(v_x_95_, v_y_96_);
lean_dec(v_y_96_);
lean_dec(v_x_95_);
v_r_98_ = lean_box(v_res_97_);
return v_r_98_;
}
}
LEAN_EXPORT uint8_t l_Std_Time_Internal_Bounded_instDecidableLe(lean_object* v_rel_99_, lean_object* v_a_100_, lean_object* v_b_101_, lean_object* v_x_102_, lean_object* v_y_103_){
_start:
{
uint8_t v___x_104_; 
v___x_104_ = lean_int_dec_le(v_x_102_, v_y_103_);
return v___x_104_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_instDecidableLe___boxed(lean_object* v_rel_105_, lean_object* v_a_106_, lean_object* v_b_107_, lean_object* v_x_108_, lean_object* v_y_109_){
_start:
{
uint8_t v_res_110_; lean_object* v_r_111_; 
v_res_110_ = l_Std_Time_Internal_Bounded_instDecidableLe(v_rel_105_, v_a_106_, v_b_107_, v_x_108_, v_y_109_);
lean_dec(v_y_109_);
lean_dec(v_x_108_);
lean_dec(v_b_107_);
lean_dec(v_a_106_);
v_r_111_ = lean_box(v_res_110_);
return v_r_111_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_cast___redArg(lean_object* v_b_112_){
_start:
{
lean_inc(v_b_112_);
return v_b_112_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_cast___redArg___boxed(lean_object* v_b_113_){
_start:
{
lean_object* v_res_114_; 
v_res_114_ = l_Std_Time_Internal_Bounded_cast___redArg(v_b_113_);
lean_dec(v_b_113_);
return v_res_114_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_cast(lean_object* v_rel_115_, lean_object* v_lo_u2081_116_, lean_object* v_lo_u2082_117_, lean_object* v_hi_u2081_118_, lean_object* v_hi_u2082_119_, lean_object* v_h_u2081_120_, lean_object* v_h_u2082_121_, lean_object* v_b_122_){
_start:
{
lean_inc(v_b_122_);
return v_b_122_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_cast___boxed(lean_object* v_rel_123_, lean_object* v_lo_u2081_124_, lean_object* v_lo_u2082_125_, lean_object* v_hi_u2081_126_, lean_object* v_hi_u2082_127_, lean_object* v_h_u2081_128_, lean_object* v_h_u2082_129_, lean_object* v_b_130_){
_start:
{
lean_object* v_res_131_; 
v_res_131_ = l_Std_Time_Internal_Bounded_cast(v_rel_123_, v_lo_u2081_124_, v_lo_u2082_125_, v_hi_u2081_126_, v_hi_u2082_127_, v_h_u2081_128_, v_h_u2082_129_, v_b_130_);
lean_dec(v_b_130_);
lean_dec(v_hi_u2082_127_);
lean_dec(v_hi_u2081_126_);
lean_dec(v_lo_u2082_125_);
lean_dec(v_lo_u2081_124_);
return v_res_131_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_mk___redArg(lean_object* v_val_132_){
_start:
{
lean_inc(v_val_132_);
return v_val_132_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_mk___redArg___boxed(lean_object* v_val_133_){
_start:
{
lean_object* v_res_134_; 
v_res_134_ = l_Std_Time_Internal_Bounded_mk___redArg(v_val_133_);
lean_dec(v_val_133_);
return v_res_134_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_mk(lean_object* v_lo_135_, lean_object* v_hi_136_, lean_object* v_rel_137_, lean_object* v_val_138_, lean_object* v_proof_139_){
_start:
{
lean_inc(v_val_138_);
return v_val_138_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_mk___boxed(lean_object* v_lo_140_, lean_object* v_hi_141_, lean_object* v_rel_142_, lean_object* v_val_143_, lean_object* v_proof_144_){
_start:
{
lean_object* v_res_145_; 
v_res_145_ = l_Std_Time_Internal_Bounded_mk(v_lo_140_, v_hi_141_, v_rel_142_, v_val_143_, v_proof_144_);
lean_dec(v_val_143_);
lean_dec(v_hi_141_);
lean_dec(v_lo_140_);
return v_res_145_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_ofInt_x3f___redArg(lean_object* v_lo_146_, lean_object* v_hi_147_, lean_object* v_inst_148_, lean_object* v_val_149_){
_start:
{
lean_object* v___x_150_; uint8_t v___x_151_; 
lean_inc_ref(v_inst_148_);
lean_inc(v_val_149_);
v___x_150_ = lean_apply_2(v_inst_148_, v_lo_146_, v_val_149_);
v___x_151_ = lean_unbox(v___x_150_);
if (v___x_151_ == 0)
{
lean_object* v___x_152_; 
lean_dec(v_val_149_);
lean_dec_ref(v_inst_148_);
lean_dec(v_hi_147_);
v___x_152_ = lean_box(0);
return v___x_152_;
}
else
{
lean_object* v___x_153_; uint8_t v___x_154_; 
lean_inc(v_val_149_);
v___x_153_ = lean_apply_2(v_inst_148_, v_val_149_, v_hi_147_);
v___x_154_ = lean_unbox(v___x_153_);
if (v___x_154_ == 0)
{
lean_object* v___x_155_; 
lean_dec(v_val_149_);
v___x_155_ = lean_box(0);
return v___x_155_;
}
else
{
lean_object* v___x_156_; 
v___x_156_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_156_, 0, v_val_149_);
return v___x_156_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_ofInt_x3f(lean_object* v_rel_157_, lean_object* v_lo_158_, lean_object* v_hi_159_, lean_object* v_inst_160_, lean_object* v_val_161_){
_start:
{
lean_object* v___x_162_; uint8_t v___x_163_; 
lean_inc_ref(v_inst_160_);
lean_inc(v_val_161_);
v___x_162_ = lean_apply_2(v_inst_160_, v_lo_158_, v_val_161_);
v___x_163_ = lean_unbox(v___x_162_);
if (v___x_163_ == 0)
{
lean_object* v___x_164_; 
lean_dec(v_val_161_);
lean_dec_ref(v_inst_160_);
lean_dec(v_hi_159_);
v___x_164_ = lean_box(0);
return v___x_164_;
}
else
{
lean_object* v___x_165_; uint8_t v___x_166_; 
lean_inc(v_val_161_);
v___x_165_ = lean_apply_2(v_inst_160_, v_val_161_, v_hi_159_);
v___x_166_ = lean_unbox(v___x_165_);
if (v___x_166_ == 0)
{
lean_object* v___x_167_; 
lean_dec(v_val_161_);
v___x_167_ = lean_box(0);
return v___x_167_;
}
else
{
lean_object* v___x_168_; 
v___x_168_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_168_, 0, v_val_161_);
return v___x_168_;
}
}
}
}
static lean_object* _init_l_Std_Time_Internal_Bounded_LE_ofNatWrapping___redArg___closed__0(void){
_start:
{
lean_object* v___x_169_; lean_object* v___x_170_; 
v___x_169_ = lean_unsigned_to_nat(1u);
v___x_170_ = lean_nat_to_int(v___x_169_);
return v___x_170_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofNatWrapping___redArg(lean_object* v_lo_171_, lean_object* v_hi_172_, lean_object* v_val_173_){
_start:
{
lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v_range_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; 
v___x_174_ = lean_int_sub(v_hi_172_, v_lo_171_);
v___x_175_ = lean_obj_once(&l_Std_Time_Internal_Bounded_LE_ofNatWrapping___redArg___closed__0, &l_Std_Time_Internal_Bounded_LE_ofNatWrapping___redArg___closed__0_once, _init_l_Std_Time_Internal_Bounded_LE_ofNatWrapping___redArg___closed__0);
v_range_176_ = lean_int_add(v___x_174_, v___x_175_);
lean_dec(v___x_174_);
v___x_177_ = lean_int_sub(v_val_173_, v_lo_171_);
v___x_178_ = lean_int_emod(v___x_177_, v_range_176_);
lean_dec(v___x_177_);
v___x_179_ = lean_int_add(v___x_178_, v_range_176_);
lean_dec(v___x_178_);
v___x_180_ = lean_int_emod(v___x_179_, v_range_176_);
lean_dec(v_range_176_);
lean_dec(v___x_179_);
v___x_181_ = lean_int_add(v___x_180_, v_lo_171_);
lean_dec(v___x_180_);
return v___x_181_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofNatWrapping___redArg___boxed(lean_object* v_lo_182_, lean_object* v_hi_183_, lean_object* v_val_184_){
_start:
{
lean_object* v_res_185_; 
v_res_185_ = l_Std_Time_Internal_Bounded_LE_ofNatWrapping___redArg(v_lo_182_, v_hi_183_, v_val_184_);
lean_dec(v_val_184_);
lean_dec(v_hi_183_);
lean_dec(v_lo_182_);
return v_res_185_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofNatWrapping(lean_object* v_lo_186_, lean_object* v_hi_187_, lean_object* v_val_188_, lean_object* v_h_189_){
_start:
{
lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v_range_192_; lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; 
v___x_190_ = lean_int_sub(v_hi_187_, v_lo_186_);
v___x_191_ = lean_obj_once(&l_Std_Time_Internal_Bounded_LE_ofNatWrapping___redArg___closed__0, &l_Std_Time_Internal_Bounded_LE_ofNatWrapping___redArg___closed__0_once, _init_l_Std_Time_Internal_Bounded_LE_ofNatWrapping___redArg___closed__0);
v_range_192_ = lean_int_add(v___x_190_, v___x_191_);
lean_dec(v___x_190_);
v___x_193_ = lean_int_sub(v_val_188_, v_lo_186_);
v___x_194_ = lean_int_emod(v___x_193_, v_range_192_);
lean_dec(v___x_193_);
v___x_195_ = lean_int_add(v___x_194_, v_range_192_);
lean_dec(v___x_194_);
v___x_196_ = lean_int_emod(v___x_195_, v_range_192_);
lean_dec(v_range_192_);
lean_dec(v___x_195_);
v___x_197_ = lean_int_add(v___x_196_, v_lo_186_);
lean_dec(v___x_196_);
return v___x_197_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofNatWrapping___boxed(lean_object* v_lo_198_, lean_object* v_hi_199_, lean_object* v_val_200_, lean_object* v_h_201_){
_start:
{
lean_object* v_res_202_; 
v_res_202_ = l_Std_Time_Internal_Bounded_LE_ofNatWrapping(v_lo_198_, v_hi_199_, v_val_200_, v_h_201_);
lean_dec(v_val_200_);
lean_dec(v_hi_199_);
lean_dec(v_lo_198_);
return v_res_202_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_instOfNatHAddIntCast(lean_object* v_lo_203_, lean_object* v_n_204_, lean_object* v_k_205_){
_start:
{
lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v_range_211_; lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___x_216_; 
v___x_206_ = lean_nat_to_int(v_k_205_);
v___x_207_ = lean_int_add(v_lo_203_, v___x_206_);
lean_dec(v___x_206_);
v___x_208_ = lean_nat_to_int(v_n_204_);
v___x_209_ = lean_int_sub(v___x_207_, v_lo_203_);
lean_dec(v___x_207_);
v___x_210_ = lean_obj_once(&l_Std_Time_Internal_Bounded_LE_ofNatWrapping___redArg___closed__0, &l_Std_Time_Internal_Bounded_LE_ofNatWrapping___redArg___closed__0_once, _init_l_Std_Time_Internal_Bounded_LE_ofNatWrapping___redArg___closed__0);
v_range_211_ = lean_int_add(v___x_209_, v___x_210_);
lean_dec(v___x_209_);
v___x_212_ = lean_int_sub(v___x_208_, v_lo_203_);
lean_dec(v___x_208_);
v___x_213_ = lean_int_emod(v___x_212_, v_range_211_);
lean_dec(v___x_212_);
v___x_214_ = lean_int_add(v___x_213_, v_range_211_);
lean_dec(v___x_213_);
v___x_215_ = lean_int_emod(v___x_214_, v_range_211_);
lean_dec(v_range_211_);
lean_dec(v___x_214_);
v___x_216_ = lean_int_add(v___x_215_, v_lo_203_);
lean_dec(v___x_215_);
return v___x_216_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_instOfNatHAddIntCast___boxed(lean_object* v_lo_217_, lean_object* v_n_218_, lean_object* v_k_219_){
_start:
{
lean_object* v_res_220_; 
v_res_220_ = l_Std_Time_Internal_Bounded_LE_instOfNatHAddIntCast(v_lo_217_, v_n_218_, v_k_219_);
lean_dec(v_lo_217_);
return v_res_220_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_instInhabitedHAddIntCast(lean_object* v_lo_221_, lean_object* v_k_222_){
_start:
{
lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v_range_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; 
v___x_223_ = lean_nat_to_int(v_k_222_);
v___x_224_ = lean_int_add(v_lo_221_, v___x_223_);
lean_dec(v___x_223_);
v___x_225_ = lean_int_sub(v___x_224_, v_lo_221_);
lean_dec(v___x_224_);
v___x_226_ = lean_obj_once(&l_Std_Time_Internal_Bounded_LE_ofNatWrapping___redArg___closed__0, &l_Std_Time_Internal_Bounded_LE_ofNatWrapping___redArg___closed__0_once, _init_l_Std_Time_Internal_Bounded_LE_ofNatWrapping___redArg___closed__0);
v_range_227_ = lean_int_add(v___x_225_, v___x_226_);
lean_dec(v___x_225_);
v___x_228_ = lean_int_sub(v_lo_221_, v_lo_221_);
v___x_229_ = lean_int_emod(v___x_228_, v_range_227_);
lean_dec(v___x_228_);
v___x_230_ = lean_int_add(v___x_229_, v_range_227_);
lean_dec(v___x_229_);
v___x_231_ = lean_int_emod(v___x_230_, v_range_227_);
lean_dec(v_range_227_);
lean_dec(v___x_230_);
v___x_232_ = lean_int_add(v___x_231_, v_lo_221_);
lean_dec(v___x_231_);
return v___x_232_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_instInhabitedHAddIntCast___boxed(lean_object* v_lo_233_, lean_object* v_k_234_){
_start:
{
lean_object* v_res_235_; 
v_res_235_ = l_Std_Time_Internal_Bounded_LE_instInhabitedHAddIntCast(v_lo_233_, v_k_234_);
lean_dec(v_lo_233_);
return v_res_235_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_mk___redArg(lean_object* v_val_236_){
_start:
{
lean_inc(v_val_236_);
return v_val_236_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_mk___redArg___boxed(lean_object* v_val_237_){
_start:
{
lean_object* v_res_238_; 
v_res_238_ = l_Std_Time_Internal_Bounded_LE_mk___redArg(v_val_237_);
lean_dec(v_val_237_);
return v_res_238_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_mk(lean_object* v_lo_239_, lean_object* v_hi_240_, lean_object* v_val_241_, lean_object* v_proof_242_){
_start:
{
lean_inc(v_val_241_);
return v_val_241_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_mk___boxed(lean_object* v_lo_243_, lean_object* v_hi_244_, lean_object* v_val_245_, lean_object* v_proof_246_){
_start:
{
lean_object* v_res_247_; 
v_res_247_ = l_Std_Time_Internal_Bounded_LE_mk(v_lo_243_, v_hi_244_, v_val_245_, v_proof_246_);
lean_dec(v_val_245_);
lean_dec(v_hi_244_);
lean_dec(v_lo_243_);
return v_res_247_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_exact(lean_object* v_val_248_){
_start:
{
lean_object* v___x_249_; 
v___x_249_ = lean_nat_to_int(v_val_248_);
return v___x_249_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofInt(lean_object* v_lo_250_, lean_object* v_hi_251_, lean_object* v_val_252_){
_start:
{
uint8_t v___x_253_; 
v___x_253_ = lean_int_dec_le(v_lo_250_, v_val_252_);
if (v___x_253_ == 0)
{
lean_object* v___x_254_; 
lean_dec(v_val_252_);
v___x_254_ = lean_box(0);
return v___x_254_;
}
else
{
uint8_t v___x_255_; 
v___x_255_ = lean_int_dec_le(v_val_252_, v_hi_251_);
if (v___x_255_ == 0)
{
lean_object* v___x_256_; 
lean_dec(v_val_252_);
v___x_256_ = lean_box(0);
return v___x_256_;
}
else
{
lean_object* v___x_257_; 
v___x_257_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_257_, 0, v_val_252_);
return v___x_257_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofInt___boxed(lean_object* v_lo_258_, lean_object* v_hi_259_, lean_object* v_val_260_){
_start:
{
lean_object* v_res_261_; 
v_res_261_ = l_Std_Time_Internal_Bounded_LE_ofInt(v_lo_258_, v_hi_259_, v_val_260_);
lean_dec(v_hi_259_);
lean_dec(v_lo_258_);
return v_res_261_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofNat___redArg(lean_object* v_val_262_){
_start:
{
lean_object* v___x_263_; 
v___x_263_ = lean_nat_to_int(v_val_262_);
return v___x_263_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofNat(lean_object* v_hi_264_, lean_object* v_val_265_, lean_object* v_h_266_){
_start:
{
lean_object* v___x_267_; 
v___x_267_ = lean_nat_to_int(v_val_265_);
return v___x_267_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofNat___boxed(lean_object* v_hi_268_, lean_object* v_val_269_, lean_object* v_h_270_){
_start:
{
lean_object* v_res_271_; 
v_res_271_ = l_Std_Time_Internal_Bounded_LE_ofNat(v_hi_268_, v_val_269_, v_h_270_);
lean_dec(v_hi_268_);
return v_res_271_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofNat_x3f(lean_object* v_hi_272_, lean_object* v_val_273_){
_start:
{
uint8_t v___x_274_; 
v___x_274_ = lean_nat_dec_le(v_val_273_, v_hi_272_);
if (v___x_274_ == 0)
{
lean_object* v___x_275_; 
lean_dec(v_val_273_);
v___x_275_ = lean_box(0);
return v___x_275_;
}
else
{
lean_object* v___x_276_; lean_object* v___x_277_; 
v___x_276_ = lean_nat_to_int(v_val_273_);
v___x_277_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_277_, 0, v___x_276_);
return v___x_277_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofNat_x3f___boxed(lean_object* v_hi_278_, lean_object* v_val_279_){
_start:
{
lean_object* v_res_280_; 
v_res_280_ = l_Std_Time_Internal_Bounded_LE_ofNat_x3f(v_hi_278_, v_val_279_);
lean_dec(v_hi_278_);
return v_res_280_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofNat_x27___redArg(lean_object* v_val_281_){
_start:
{
lean_object* v___x_282_; 
v___x_282_ = lean_nat_to_int(v_val_281_);
return v___x_282_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofNat_x27(lean_object* v_lo_283_, lean_object* v_hi_284_, lean_object* v_val_285_, lean_object* v_h_286_){
_start:
{
lean_object* v___x_287_; 
v___x_287_ = lean_nat_to_int(v_val_285_);
return v___x_287_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofNat_x27___boxed(lean_object* v_lo_288_, lean_object* v_hi_289_, lean_object* v_val_290_, lean_object* v_h_291_){
_start:
{
lean_object* v_res_292_; 
v_res_292_ = l_Std_Time_Internal_Bounded_LE_ofNat_x27(v_lo_288_, v_hi_289_, v_val_290_, v_h_291_);
lean_dec(v_hi_289_);
lean_dec(v_lo_288_);
return v_res_292_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_clip___redArg(lean_object* v_lo_293_, lean_object* v_hi_294_, lean_object* v_val_295_){
_start:
{
uint8_t v___x_296_; 
v___x_296_ = lean_int_dec_le(v_lo_293_, v_val_295_);
if (v___x_296_ == 0)
{
lean_inc(v_lo_293_);
return v_lo_293_;
}
else
{
uint8_t v___x_297_; 
v___x_297_ = lean_int_dec_le(v_val_295_, v_hi_294_);
if (v___x_297_ == 0)
{
lean_inc(v_hi_294_);
return v_hi_294_;
}
else
{
lean_inc(v_val_295_);
return v_val_295_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_clip___redArg___boxed(lean_object* v_lo_298_, lean_object* v_hi_299_, lean_object* v_val_300_){
_start:
{
lean_object* v_res_301_; 
v_res_301_ = l_Std_Time_Internal_Bounded_LE_clip___redArg(v_lo_298_, v_hi_299_, v_val_300_);
lean_dec(v_val_300_);
lean_dec(v_hi_299_);
lean_dec(v_lo_298_);
return v_res_301_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_clip(lean_object* v_lo_302_, lean_object* v_hi_303_, lean_object* v_val_304_, lean_object* v_h_305_){
_start:
{
uint8_t v___x_306_; 
v___x_306_ = lean_int_dec_le(v_lo_302_, v_val_304_);
if (v___x_306_ == 0)
{
lean_inc(v_lo_302_);
return v_lo_302_;
}
else
{
uint8_t v___x_307_; 
v___x_307_ = lean_int_dec_le(v_val_304_, v_hi_303_);
if (v___x_307_ == 0)
{
lean_inc(v_hi_303_);
return v_hi_303_;
}
else
{
lean_inc(v_val_304_);
return v_val_304_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_clip___boxed(lean_object* v_lo_308_, lean_object* v_hi_309_, lean_object* v_val_310_, lean_object* v_h_311_){
_start:
{
lean_object* v_res_312_; 
v_res_312_ = l_Std_Time_Internal_Bounded_LE_clip(v_lo_308_, v_hi_309_, v_val_310_, v_h_311_);
lean_dec(v_val_310_);
lean_dec(v_hi_309_);
lean_dec(v_lo_308_);
return v_res_312_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_toNat___redArg(lean_object* v_n_313_){
_start:
{
lean_object* v___x_314_; 
v___x_314_ = l_Int_toNat(v_n_313_);
return v___x_314_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_toNat___redArg___boxed(lean_object* v_n_315_){
_start:
{
lean_object* v_res_316_; 
v_res_316_ = l_Std_Time_Internal_Bounded_LE_toNat___redArg(v_n_315_);
lean_dec(v_n_315_);
return v_res_316_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_toNat(lean_object* v_lo_317_, lean_object* v_hi_318_, lean_object* v_n_319_){
_start:
{
lean_object* v___x_320_; 
v___x_320_ = l_Int_toNat(v_n_319_);
return v___x_320_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_toNat___boxed(lean_object* v_lo_321_, lean_object* v_hi_322_, lean_object* v_n_323_){
_start:
{
lean_object* v_res_324_; 
v_res_324_ = l_Std_Time_Internal_Bounded_LE_toNat(v_lo_321_, v_hi_322_, v_n_323_);
lean_dec(v_n_323_);
lean_dec(v_hi_322_);
lean_dec(v_lo_321_);
return v_res_324_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_toNat_x27___redArg(lean_object* v_n_325_){
_start:
{
lean_object* v_intZero_326_; uint8_t v_isNeg_327_; lean_object* v_a_328_; 
v_intZero_326_ = lean_obj_once(&l_Std_Time_Internal_Bounded_instRepr___redArg___lam__0___closed__0, &l_Std_Time_Internal_Bounded_instRepr___redArg___lam__0___closed__0_once, _init_l_Std_Time_Internal_Bounded_instRepr___redArg___lam__0___closed__0);
v_isNeg_327_ = lean_int_dec_lt(v_n_325_, v_intZero_326_);
v_a_328_ = lean_nat_abs(v_n_325_);
return v_a_328_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_toNat_x27___redArg___boxed(lean_object* v_n_329_){
_start:
{
lean_object* v_res_330_; 
v_res_330_ = l_Std_Time_Internal_Bounded_LE_toNat_x27___redArg(v_n_329_);
lean_dec(v_n_329_);
return v_res_330_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_toNat_x27(lean_object* v_lo_331_, lean_object* v_hi_332_, lean_object* v_n_333_, lean_object* v_h_334_){
_start:
{
lean_object* v_intZero_335_; uint8_t v_isNeg_336_; lean_object* v_a_337_; 
v_intZero_335_ = lean_obj_once(&l_Std_Time_Internal_Bounded_instRepr___redArg___lam__0___closed__0, &l_Std_Time_Internal_Bounded_instRepr___redArg___lam__0___closed__0_once, _init_l_Std_Time_Internal_Bounded_instRepr___redArg___lam__0___closed__0);
v_isNeg_336_ = lean_int_dec_lt(v_n_333_, v_intZero_335_);
v_a_337_ = lean_nat_abs(v_n_333_);
return v_a_337_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_toNat_x27___boxed(lean_object* v_lo_338_, lean_object* v_hi_339_, lean_object* v_n_340_, lean_object* v_h_341_){
_start:
{
lean_object* v_res_342_; 
v_res_342_ = l_Std_Time_Internal_Bounded_LE_toNat_x27(v_lo_338_, v_hi_339_, v_n_340_, v_h_341_);
lean_dec(v_n_340_);
lean_dec(v_hi_339_);
lean_dec(v_lo_338_);
return v_res_342_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_toInt___redArg(lean_object* v_n_343_){
_start:
{
lean_inc(v_n_343_);
return v_n_343_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_toInt___redArg___boxed(lean_object* v_n_344_){
_start:
{
lean_object* v_res_345_; 
v_res_345_ = l_Std_Time_Internal_Bounded_LE_toInt___redArg(v_n_344_);
lean_dec(v_n_344_);
return v_res_345_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_toInt(lean_object* v_lo_346_, lean_object* v_hi_347_, lean_object* v_n_348_){
_start:
{
lean_inc(v_n_348_);
return v_n_348_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_toInt___boxed(lean_object* v_lo_349_, lean_object* v_hi_350_, lean_object* v_n_351_){
_start:
{
lean_object* v_res_352_; 
v_res_352_ = l_Std_Time_Internal_Bounded_LE_toInt(v_lo_349_, v_hi_350_, v_n_351_);
lean_dec(v_n_351_);
lean_dec(v_hi_350_);
lean_dec(v_lo_349_);
return v_res_352_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_toFin___redArg(lean_object* v_n_353_){
_start:
{
lean_object* v___x_354_; 
v___x_354_ = l_Int_toNat(v_n_353_);
return v___x_354_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_toFin___redArg___boxed(lean_object* v_n_355_){
_start:
{
lean_object* v_res_356_; 
v_res_356_ = l_Std_Time_Internal_Bounded_LE_toFin___redArg(v_n_355_);
lean_dec(v_n_355_);
return v_res_356_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_toFin(lean_object* v_lo_357_, lean_object* v_hi_358_, lean_object* v_n_359_, lean_object* v_h_u2080_360_){
_start:
{
lean_object* v___x_361_; 
v___x_361_ = l_Int_toNat(v_n_359_);
return v___x_361_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_toFin___boxed(lean_object* v_lo_362_, lean_object* v_hi_363_, lean_object* v_n_364_, lean_object* v_h_u2080_365_){
_start:
{
lean_object* v_res_366_; 
v_res_366_ = l_Std_Time_Internal_Bounded_LE_toFin(v_lo_362_, v_hi_363_, v_n_364_, v_h_u2080_365_);
lean_dec(v_n_364_);
lean_dec(v_hi_363_);
lean_dec(v_lo_362_);
return v_res_366_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofFin___redArg(lean_object* v_fin_367_){
_start:
{
lean_object* v___x_368_; 
v___x_368_ = lean_nat_to_int(v_fin_367_);
return v___x_368_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofFin(lean_object* v_hi_369_, lean_object* v_fin_370_){
_start:
{
lean_object* v___x_371_; 
v___x_371_ = lean_nat_to_int(v_fin_370_);
return v___x_371_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofFin___boxed(lean_object* v_hi_372_, lean_object* v_fin_373_){
_start:
{
lean_object* v_res_374_; 
v_res_374_ = l_Std_Time_Internal_Bounded_LE_ofFin(v_hi_372_, v_fin_373_);
lean_dec(v_hi_372_);
return v_res_374_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofFin_x27___redArg(lean_object* v_lo_375_, lean_object* v_fin_376_){
_start:
{
uint8_t v___x_377_; 
v___x_377_ = lean_nat_dec_le(v_lo_375_, v_fin_376_);
if (v___x_377_ == 0)
{
lean_object* v___x_378_; 
lean_dec(v_fin_376_);
v___x_378_ = lean_nat_to_int(v_lo_375_);
return v___x_378_;
}
else
{
lean_object* v___x_379_; 
lean_dec(v_lo_375_);
v___x_379_ = lean_nat_to_int(v_fin_376_);
return v___x_379_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofFin_x27(lean_object* v_hi_380_, lean_object* v_lo_381_, lean_object* v_fin_382_, lean_object* v_h_383_){
_start:
{
uint8_t v___x_384_; 
v___x_384_ = lean_nat_dec_le(v_lo_381_, v_fin_382_);
if (v___x_384_ == 0)
{
lean_object* v___x_385_; 
lean_dec(v_fin_382_);
v___x_385_ = lean_nat_to_int(v_lo_381_);
return v___x_385_;
}
else
{
lean_object* v___x_386_; 
lean_dec(v_lo_381_);
v___x_386_ = lean_nat_to_int(v_fin_382_);
return v___x_386_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ofFin_x27___boxed(lean_object* v_hi_387_, lean_object* v_lo_388_, lean_object* v_fin_389_, lean_object* v_h_390_){
_start:
{
lean_object* v_res_391_; 
v_res_391_ = l_Std_Time_Internal_Bounded_LE_ofFin_x27(v_hi_387_, v_lo_388_, v_fin_389_, v_h_390_);
lean_dec(v_hi_387_);
return v_res_391_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_byEmod___redArg(lean_object* v_b_392_, lean_object* v_i_393_){
_start:
{
lean_object* v___x_394_; 
v___x_394_ = lean_int_emod(v_b_392_, v_i_393_);
return v___x_394_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_byEmod___redArg___boxed(lean_object* v_b_395_, lean_object* v_i_396_){
_start:
{
lean_object* v_res_397_; 
v_res_397_ = l_Std_Time_Internal_Bounded_LE_byEmod___redArg(v_b_395_, v_i_396_);
lean_dec(v_i_396_);
lean_dec(v_b_395_);
return v_res_397_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_byEmod(lean_object* v_b_398_, lean_object* v_i_399_, lean_object* v_hi_400_){
_start:
{
lean_object* v___x_401_; 
v___x_401_ = lean_int_emod(v_b_398_, v_i_399_);
return v___x_401_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_byEmod___boxed(lean_object* v_b_402_, lean_object* v_i_403_, lean_object* v_hi_404_){
_start:
{
lean_object* v_res_405_; 
v_res_405_ = l_Std_Time_Internal_Bounded_LE_byEmod(v_b_402_, v_i_403_, v_hi_404_);
lean_dec(v_i_403_);
lean_dec(v_b_402_);
return v_res_405_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_byMod___redArg(lean_object* v_b_406_, lean_object* v_i_407_){
_start:
{
lean_object* v___x_408_; 
v___x_408_ = lean_int_mod(v_b_406_, v_i_407_);
return v___x_408_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_byMod___redArg___boxed(lean_object* v_b_409_, lean_object* v_i_410_){
_start:
{
lean_object* v_res_411_; 
v_res_411_ = l_Std_Time_Internal_Bounded_LE_byMod___redArg(v_b_409_, v_i_410_);
lean_dec(v_i_410_);
lean_dec(v_b_409_);
return v_res_411_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_byMod(lean_object* v_b_412_, lean_object* v_i_413_, lean_object* v_hi_414_){
_start:
{
lean_object* v___x_415_; 
v___x_415_ = lean_int_mod(v_b_412_, v_i_413_);
return v___x_415_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_byMod___boxed(lean_object* v_b_416_, lean_object* v_i_417_, lean_object* v_hi_418_){
_start:
{
lean_object* v_res_419_; 
v_res_419_ = l_Std_Time_Internal_Bounded_LE_byMod(v_b_416_, v_i_417_, v_hi_418_);
lean_dec(v_i_417_);
lean_dec(v_b_416_);
return v_res_419_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_truncate___redArg(lean_object* v_n_420_, lean_object* v_bounded_421_){
_start:
{
lean_object* v___x_422_; 
v___x_422_ = lean_int_sub(v_bounded_421_, v_n_420_);
return v___x_422_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_truncate___redArg___boxed(lean_object* v_n_423_, lean_object* v_bounded_424_){
_start:
{
lean_object* v_res_425_; 
v_res_425_ = l_Std_Time_Internal_Bounded_LE_truncate___redArg(v_n_423_, v_bounded_424_);
lean_dec(v_bounded_424_);
lean_dec(v_n_423_);
return v_res_425_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_truncate(lean_object* v_n_426_, lean_object* v_m_427_, lean_object* v_bounded_428_){
_start:
{
lean_object* v___x_429_; 
v___x_429_ = lean_int_sub(v_bounded_428_, v_n_426_);
return v___x_429_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_truncate___boxed(lean_object* v_n_430_, lean_object* v_m_431_, lean_object* v_bounded_432_){
_start:
{
lean_object* v_res_433_; 
v_res_433_ = l_Std_Time_Internal_Bounded_LE_truncate(v_n_430_, v_m_431_, v_bounded_432_);
lean_dec(v_bounded_432_);
lean_dec(v_m_431_);
lean_dec(v_n_430_);
return v_res_433_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_truncateTop___redArg(lean_object* v_bounded_434_){
_start:
{
lean_inc(v_bounded_434_);
return v_bounded_434_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_truncateTop___redArg___boxed(lean_object* v_bounded_435_){
_start:
{
lean_object* v_res_436_; 
v_res_436_ = l_Std_Time_Internal_Bounded_LE_truncateTop___redArg(v_bounded_435_);
lean_dec(v_bounded_435_);
return v_res_436_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_truncateTop(lean_object* v_n_437_, lean_object* v_m_438_, lean_object* v_j_439_, lean_object* v_bounded_440_, lean_object* v_h_441_){
_start:
{
lean_inc(v_bounded_440_);
return v_bounded_440_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_truncateTop___boxed(lean_object* v_n_442_, lean_object* v_m_443_, lean_object* v_j_444_, lean_object* v_bounded_445_, lean_object* v_h_446_){
_start:
{
lean_object* v_res_447_; 
v_res_447_ = l_Std_Time_Internal_Bounded_LE_truncateTop(v_n_442_, v_m_443_, v_j_444_, v_bounded_445_, v_h_446_);
lean_dec(v_bounded_445_);
lean_dec(v_j_444_);
lean_dec(v_m_443_);
lean_dec(v_n_442_);
return v_res_447_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_truncateBottom___redArg(lean_object* v_bounded_448_){
_start:
{
lean_inc(v_bounded_448_);
return v_bounded_448_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_truncateBottom___redArg___boxed(lean_object* v_bounded_449_){
_start:
{
lean_object* v_res_450_; 
v_res_450_ = l_Std_Time_Internal_Bounded_LE_truncateBottom___redArg(v_bounded_449_);
lean_dec(v_bounded_449_);
return v_res_450_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_truncateBottom(lean_object* v_n_451_, lean_object* v_m_452_, lean_object* v_j_453_, lean_object* v_bounded_454_, lean_object* v_h_455_){
_start:
{
lean_inc(v_bounded_454_);
return v_bounded_454_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_truncateBottom___boxed(lean_object* v_n_456_, lean_object* v_m_457_, lean_object* v_j_458_, lean_object* v_bounded_459_, lean_object* v_h_460_){
_start:
{
lean_object* v_res_461_; 
v_res_461_ = l_Std_Time_Internal_Bounded_LE_truncateBottom(v_n_456_, v_m_457_, v_j_458_, v_bounded_459_, v_h_460_);
lean_dec(v_bounded_459_);
lean_dec(v_j_458_);
lean_dec(v_m_457_);
lean_dec(v_n_456_);
return v_res_461_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_neg___redArg(lean_object* v_bounded_462_){
_start:
{
lean_object* v___x_463_; 
v___x_463_ = lean_int_neg(v_bounded_462_);
return v___x_463_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_neg___redArg___boxed(lean_object* v_bounded_464_){
_start:
{
lean_object* v_res_465_; 
v_res_465_ = l_Std_Time_Internal_Bounded_LE_neg___redArg(v_bounded_464_);
lean_dec(v_bounded_464_);
return v_res_465_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_neg(lean_object* v_n_466_, lean_object* v_m_467_, lean_object* v_bounded_468_){
_start:
{
lean_object* v___x_469_; 
v___x_469_ = lean_int_neg(v_bounded_468_);
return v___x_469_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_neg___boxed(lean_object* v_n_470_, lean_object* v_m_471_, lean_object* v_bounded_472_){
_start:
{
lean_object* v_res_473_; 
v_res_473_ = l_Std_Time_Internal_Bounded_LE_neg(v_n_470_, v_m_471_, v_bounded_472_);
lean_dec(v_bounded_472_);
lean_dec(v_m_471_);
lean_dec(v_n_470_);
return v_res_473_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_add___redArg(lean_object* v_bounded_474_, lean_object* v_num_475_){
_start:
{
lean_object* v___x_476_; 
v___x_476_ = lean_int_add(v_bounded_474_, v_num_475_);
return v___x_476_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_add___redArg___boxed(lean_object* v_bounded_477_, lean_object* v_num_478_){
_start:
{
lean_object* v_res_479_; 
v_res_479_ = l_Std_Time_Internal_Bounded_LE_add___redArg(v_bounded_477_, v_num_478_);
lean_dec(v_num_478_);
lean_dec(v_bounded_477_);
return v_res_479_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_add(lean_object* v_n_480_, lean_object* v_m_481_, lean_object* v_bounded_482_, lean_object* v_num_483_){
_start:
{
lean_object* v___x_484_; 
v___x_484_ = lean_int_add(v_bounded_482_, v_num_483_);
return v___x_484_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_add___boxed(lean_object* v_n_485_, lean_object* v_m_486_, lean_object* v_bounded_487_, lean_object* v_num_488_){
_start:
{
lean_object* v_res_489_; 
v_res_489_ = l_Std_Time_Internal_Bounded_LE_add(v_n_485_, v_m_486_, v_bounded_487_, v_num_488_);
lean_dec(v_num_488_);
lean_dec(v_bounded_487_);
lean_dec(v_m_486_);
lean_dec(v_n_485_);
return v_res_489_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_addProven___redArg(lean_object* v_num_490_, lean_object* v_bounded_491_){
_start:
{
lean_object* v___x_492_; 
v___x_492_ = lean_int_add(v_bounded_491_, v_num_490_);
return v___x_492_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_addProven___redArg___boxed(lean_object* v_num_493_, lean_object* v_bounded_494_){
_start:
{
lean_object* v_res_495_; 
v_res_495_ = l_Std_Time_Internal_Bounded_LE_addProven___redArg(v_num_493_, v_bounded_494_);
lean_dec(v_bounded_494_);
lean_dec(v_num_493_);
return v_res_495_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_addProven(lean_object* v_n_496_, lean_object* v_m_497_, lean_object* v_num_498_, lean_object* v_bounded_499_, lean_object* v_h_u2080_500_, lean_object* v_h_u2081_501_){
_start:
{
lean_object* v___x_502_; 
v___x_502_ = lean_int_add(v_bounded_499_, v_num_498_);
return v___x_502_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_addProven___boxed(lean_object* v_n_503_, lean_object* v_m_504_, lean_object* v_num_505_, lean_object* v_bounded_506_, lean_object* v_h_u2080_507_, lean_object* v_h_u2081_508_){
_start:
{
lean_object* v_res_509_; 
v_res_509_ = l_Std_Time_Internal_Bounded_LE_addProven(v_n_503_, v_m_504_, v_num_505_, v_bounded_506_, v_h_u2080_507_, v_h_u2081_508_);
lean_dec(v_bounded_506_);
lean_dec(v_num_505_);
lean_dec(v_m_504_);
lean_dec(v_n_503_);
return v_res_509_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_addTop___redArg(lean_object* v_bounded_510_, lean_object* v_num_511_){
_start:
{
lean_object* v___x_512_; 
v___x_512_ = lean_int_add(v_bounded_510_, v_num_511_);
return v___x_512_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_addTop___redArg___boxed(lean_object* v_bounded_513_, lean_object* v_num_514_){
_start:
{
lean_object* v_res_515_; 
v_res_515_ = l_Std_Time_Internal_Bounded_LE_addTop___redArg(v_bounded_513_, v_num_514_);
lean_dec(v_num_514_);
lean_dec(v_bounded_513_);
return v_res_515_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_addTop(lean_object* v_n_516_, lean_object* v_m_517_, lean_object* v_bounded_518_, lean_object* v_num_519_, lean_object* v_h_520_){
_start:
{
lean_object* v___x_521_; 
v___x_521_ = lean_int_add(v_bounded_518_, v_num_519_);
return v___x_521_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_addTop___boxed(lean_object* v_n_522_, lean_object* v_m_523_, lean_object* v_bounded_524_, lean_object* v_num_525_, lean_object* v_h_526_){
_start:
{
lean_object* v_res_527_; 
v_res_527_ = l_Std_Time_Internal_Bounded_LE_addTop(v_n_522_, v_m_523_, v_bounded_524_, v_num_525_, v_h_526_);
lean_dec(v_num_525_);
lean_dec(v_bounded_524_);
lean_dec(v_m_523_);
lean_dec(v_n_522_);
return v_res_527_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_subBottom___redArg(lean_object* v_bounded_528_, lean_object* v_num_529_){
_start:
{
lean_object* v___x_530_; 
v___x_530_ = lean_int_sub(v_bounded_528_, v_num_529_);
return v___x_530_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_subBottom___redArg___boxed(lean_object* v_bounded_531_, lean_object* v_num_532_){
_start:
{
lean_object* v_res_533_; 
v_res_533_ = l_Std_Time_Internal_Bounded_LE_subBottom___redArg(v_bounded_531_, v_num_532_);
lean_dec(v_num_532_);
lean_dec(v_bounded_531_);
return v_res_533_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_subBottom(lean_object* v_n_534_, lean_object* v_m_535_, lean_object* v_bounded_536_, lean_object* v_num_537_, lean_object* v_h_538_){
_start:
{
lean_object* v___x_539_; 
v___x_539_ = lean_int_sub(v_bounded_536_, v_num_537_);
return v___x_539_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_subBottom___boxed(lean_object* v_n_540_, lean_object* v_m_541_, lean_object* v_bounded_542_, lean_object* v_num_543_, lean_object* v_h_544_){
_start:
{
lean_object* v_res_545_; 
v_res_545_ = l_Std_Time_Internal_Bounded_LE_subBottom(v_n_540_, v_m_541_, v_bounded_542_, v_num_543_, v_h_544_);
lean_dec(v_num_543_);
lean_dec(v_bounded_542_);
lean_dec(v_m_541_);
lean_dec(v_n_540_);
return v_res_545_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_addBounds___redArg(lean_object* v_bounded_546_, lean_object* v_bounded_u2082_547_){
_start:
{
lean_object* v___x_548_; 
v___x_548_ = lean_int_add(v_bounded_546_, v_bounded_u2082_547_);
return v___x_548_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_addBounds___redArg___boxed(lean_object* v_bounded_549_, lean_object* v_bounded_u2082_550_){
_start:
{
lean_object* v_res_551_; 
v_res_551_ = l_Std_Time_Internal_Bounded_LE_addBounds___redArg(v_bounded_549_, v_bounded_u2082_550_);
lean_dec(v_bounded_u2082_550_);
lean_dec(v_bounded_549_);
return v_res_551_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_addBounds(lean_object* v_n_552_, lean_object* v_m_553_, lean_object* v_i_554_, lean_object* v_j_555_, lean_object* v_bounded_556_, lean_object* v_bounded_u2082_557_){
_start:
{
lean_object* v___x_558_; 
v___x_558_ = lean_int_add(v_bounded_556_, v_bounded_u2082_557_);
return v___x_558_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_addBounds___boxed(lean_object* v_n_559_, lean_object* v_m_560_, lean_object* v_i_561_, lean_object* v_j_562_, lean_object* v_bounded_563_, lean_object* v_bounded_u2082_564_){
_start:
{
lean_object* v_res_565_; 
v_res_565_ = l_Std_Time_Internal_Bounded_LE_addBounds(v_n_559_, v_m_560_, v_i_561_, v_j_562_, v_bounded_563_, v_bounded_u2082_564_);
lean_dec(v_bounded_u2082_564_);
lean_dec(v_bounded_563_);
lean_dec(v_j_562_);
lean_dec(v_i_561_);
lean_dec(v_m_560_);
lean_dec(v_n_559_);
return v_res_565_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_sub___redArg(lean_object* v_bounded_566_, lean_object* v_num_567_){
_start:
{
lean_object* v___x_568_; lean_object* v___x_569_; 
v___x_568_ = lean_int_neg(v_num_567_);
v___x_569_ = lean_int_add(v_bounded_566_, v___x_568_);
lean_dec(v___x_568_);
return v___x_569_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_sub___redArg___boxed(lean_object* v_bounded_570_, lean_object* v_num_571_){
_start:
{
lean_object* v_res_572_; 
v_res_572_ = l_Std_Time_Internal_Bounded_LE_sub___redArg(v_bounded_570_, v_num_571_);
lean_dec(v_num_571_);
lean_dec(v_bounded_570_);
return v_res_572_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_sub(lean_object* v_n_573_, lean_object* v_m_574_, lean_object* v_bounded_575_, lean_object* v_num_576_){
_start:
{
lean_object* v___x_577_; lean_object* v___x_578_; 
v___x_577_ = lean_int_neg(v_num_576_);
v___x_578_ = lean_int_add(v_bounded_575_, v___x_577_);
lean_dec(v___x_577_);
return v___x_578_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_sub___boxed(lean_object* v_n_579_, lean_object* v_m_580_, lean_object* v_bounded_581_, lean_object* v_num_582_){
_start:
{
lean_object* v_res_583_; 
v_res_583_ = l_Std_Time_Internal_Bounded_LE_sub(v_n_579_, v_m_580_, v_bounded_581_, v_num_582_);
lean_dec(v_num_582_);
lean_dec(v_bounded_581_);
lean_dec(v_m_580_);
lean_dec(v_n_579_);
return v_res_583_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_subBounds___redArg(lean_object* v_bounded_584_, lean_object* v_bounded_u2082_585_){
_start:
{
lean_object* v___x_586_; lean_object* v___x_587_; 
v___x_586_ = lean_int_neg(v_bounded_u2082_585_);
v___x_587_ = lean_int_add(v_bounded_584_, v___x_586_);
lean_dec(v___x_586_);
return v___x_587_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_subBounds___redArg___boxed(lean_object* v_bounded_588_, lean_object* v_bounded_u2082_589_){
_start:
{
lean_object* v_res_590_; 
v_res_590_ = l_Std_Time_Internal_Bounded_LE_subBounds___redArg(v_bounded_588_, v_bounded_u2082_589_);
lean_dec(v_bounded_u2082_589_);
lean_dec(v_bounded_588_);
return v_res_590_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_subBounds(lean_object* v_n_591_, lean_object* v_m_592_, lean_object* v_i_593_, lean_object* v_j_594_, lean_object* v_bounded_595_, lean_object* v_bounded_u2082_596_){
_start:
{
lean_object* v___x_597_; lean_object* v___x_598_; 
v___x_597_ = lean_int_neg(v_bounded_u2082_596_);
v___x_598_ = lean_int_add(v_bounded_595_, v___x_597_);
lean_dec(v___x_597_);
return v___x_598_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_subBounds___boxed(lean_object* v_n_599_, lean_object* v_m_600_, lean_object* v_i_601_, lean_object* v_j_602_, lean_object* v_bounded_603_, lean_object* v_bounded_u2082_604_){
_start:
{
lean_object* v_res_605_; 
v_res_605_ = l_Std_Time_Internal_Bounded_LE_subBounds(v_n_599_, v_m_600_, v_i_601_, v_j_602_, v_bounded_603_, v_bounded_u2082_604_);
lean_dec(v_bounded_u2082_604_);
lean_dec(v_bounded_603_);
lean_dec(v_j_602_);
lean_dec(v_i_601_);
lean_dec(v_m_600_);
lean_dec(v_n_599_);
return v_res_605_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_emod___redArg(lean_object* v_bounded_606_, lean_object* v_num_607_){
_start:
{
lean_object* v___x_608_; 
v___x_608_ = lean_int_emod(v_bounded_606_, v_num_607_);
return v___x_608_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_emod___redArg___boxed(lean_object* v_bounded_609_, lean_object* v_num_610_){
_start:
{
lean_object* v_res_611_; 
v_res_611_ = l_Std_Time_Internal_Bounded_LE_emod___redArg(v_bounded_609_, v_num_610_);
lean_dec(v_num_610_);
lean_dec(v_bounded_609_);
return v_res_611_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_emod(lean_object* v_n_612_, lean_object* v_num_613_, lean_object* v_bounded_614_, lean_object* v_num_615_, lean_object* v_hi_616_){
_start:
{
lean_object* v___x_617_; 
v___x_617_ = lean_int_emod(v_bounded_614_, v_num_615_);
return v___x_617_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_emod___boxed(lean_object* v_n_618_, lean_object* v_num_619_, lean_object* v_bounded_620_, lean_object* v_num_621_, lean_object* v_hi_622_){
_start:
{
lean_object* v_res_623_; 
v_res_623_ = l_Std_Time_Internal_Bounded_LE_emod(v_n_618_, v_num_619_, v_bounded_620_, v_num_621_, v_hi_622_);
lean_dec(v_num_621_);
lean_dec(v_bounded_620_);
lean_dec(v_num_619_);
lean_dec(v_n_618_);
return v_res_623_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_mod___redArg(lean_object* v_bounded_624_, lean_object* v_num_625_){
_start:
{
lean_object* v___x_626_; 
v___x_626_ = lean_int_mod(v_bounded_624_, v_num_625_);
return v___x_626_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_mod___redArg___boxed(lean_object* v_bounded_627_, lean_object* v_num_628_){
_start:
{
lean_object* v_res_629_; 
v_res_629_ = l_Std_Time_Internal_Bounded_LE_mod___redArg(v_bounded_627_, v_num_628_);
lean_dec(v_num_628_);
lean_dec(v_bounded_627_);
return v_res_629_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_mod(lean_object* v_n_630_, lean_object* v_num_631_, lean_object* v_bounded_632_, lean_object* v_num_633_, lean_object* v_hi_634_){
_start:
{
lean_object* v___x_635_; 
v___x_635_ = lean_int_mod(v_bounded_632_, v_num_633_);
return v___x_635_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_mod___boxed(lean_object* v_n_636_, lean_object* v_num_637_, lean_object* v_bounded_638_, lean_object* v_num_639_, lean_object* v_hi_640_){
_start:
{
lean_object* v_res_641_; 
v_res_641_ = l_Std_Time_Internal_Bounded_LE_mod(v_n_636_, v_num_637_, v_bounded_638_, v_num_639_, v_hi_640_);
lean_dec(v_num_639_);
lean_dec(v_bounded_638_);
lean_dec(v_num_637_);
lean_dec(v_n_636_);
return v_res_641_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_mul__pos___redArg(lean_object* v_bounded_642_, lean_object* v_num_643_){
_start:
{
lean_object* v___x_644_; 
v___x_644_ = lean_int_mul(v_bounded_642_, v_num_643_);
return v___x_644_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_mul__pos___redArg___boxed(lean_object* v_bounded_645_, lean_object* v_num_646_){
_start:
{
lean_object* v_res_647_; 
v_res_647_ = l_Std_Time_Internal_Bounded_LE_mul__pos___redArg(v_bounded_645_, v_num_646_);
lean_dec(v_num_646_);
lean_dec(v_bounded_645_);
return v_res_647_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_mul__pos(lean_object* v_n_648_, lean_object* v_m_649_, lean_object* v_bounded_650_, lean_object* v_num_651_, lean_object* v_h_652_){
_start:
{
lean_object* v___x_653_; 
v___x_653_ = lean_int_mul(v_bounded_650_, v_num_651_);
return v___x_653_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_mul__pos___boxed(lean_object* v_n_654_, lean_object* v_m_655_, lean_object* v_bounded_656_, lean_object* v_num_657_, lean_object* v_h_658_){
_start:
{
lean_object* v_res_659_; 
v_res_659_ = l_Std_Time_Internal_Bounded_LE_mul__pos(v_n_654_, v_m_655_, v_bounded_656_, v_num_657_, v_h_658_);
lean_dec(v_num_657_);
lean_dec(v_bounded_656_);
lean_dec(v_m_655_);
lean_dec(v_n_654_);
return v_res_659_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_mul__neg___redArg(lean_object* v_bounded_660_, lean_object* v_num_661_){
_start:
{
lean_object* v___x_662_; 
v___x_662_ = lean_int_mul(v_bounded_660_, v_num_661_);
return v___x_662_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_mul__neg___redArg___boxed(lean_object* v_bounded_663_, lean_object* v_num_664_){
_start:
{
lean_object* v_res_665_; 
v_res_665_ = l_Std_Time_Internal_Bounded_LE_mul__neg___redArg(v_bounded_663_, v_num_664_);
lean_dec(v_num_664_);
lean_dec(v_bounded_663_);
return v_res_665_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_mul__neg(lean_object* v_n_666_, lean_object* v_m_667_, lean_object* v_bounded_668_, lean_object* v_num_669_, lean_object* v_h_670_){
_start:
{
lean_object* v___x_671_; 
v___x_671_ = lean_int_mul(v_bounded_668_, v_num_669_);
return v___x_671_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_mul__neg___boxed(lean_object* v_n_672_, lean_object* v_m_673_, lean_object* v_bounded_674_, lean_object* v_num_675_, lean_object* v_h_676_){
_start:
{
lean_object* v_res_677_; 
v_res_677_ = l_Std_Time_Internal_Bounded_LE_mul__neg(v_n_672_, v_m_673_, v_bounded_674_, v_num_675_, v_h_676_);
lean_dec(v_num_675_);
lean_dec(v_bounded_674_);
lean_dec(v_m_673_);
lean_dec(v_n_672_);
return v_res_677_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ediv___redArg(lean_object* v_bounded_678_, lean_object* v_num_679_){
_start:
{
lean_object* v___x_680_; 
v___x_680_ = lean_int_ediv(v_bounded_678_, v_num_679_);
return v___x_680_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ediv___redArg___boxed(lean_object* v_bounded_681_, lean_object* v_num_682_){
_start:
{
lean_object* v_res_683_; 
v_res_683_ = l_Std_Time_Internal_Bounded_LE_ediv___redArg(v_bounded_681_, v_num_682_);
lean_dec(v_num_682_);
lean_dec(v_bounded_681_);
return v_res_683_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ediv(lean_object* v_n_684_, lean_object* v_m_685_, lean_object* v_bounded_686_, lean_object* v_num_687_, lean_object* v_h_688_){
_start:
{
lean_object* v___x_689_; 
v___x_689_ = lean_int_ediv(v_bounded_686_, v_num_687_);
return v___x_689_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_ediv___boxed(lean_object* v_n_690_, lean_object* v_m_691_, lean_object* v_bounded_692_, lean_object* v_num_693_, lean_object* v_h_694_){
_start:
{
lean_object* v_res_695_; 
v_res_695_ = l_Std_Time_Internal_Bounded_LE_ediv(v_n_690_, v_m_691_, v_bounded_692_, v_num_693_, v_h_694_);
lean_dec(v_num_693_);
lean_dec(v_bounded_692_);
lean_dec(v_m_691_);
lean_dec(v_n_690_);
return v_res_695_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_eq(lean_object* v_n_696_){
_start:
{
lean_inc(v_n_696_);
return v_n_696_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_eq___boxed(lean_object* v_n_697_){
_start:
{
lean_object* v_res_698_; 
v_res_698_ = l_Std_Time_Internal_Bounded_LE_eq(v_n_697_);
lean_dec(v_n_697_);
return v_res_698_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_expand___redArg(lean_object* v_bounded_699_){
_start:
{
lean_inc(v_bounded_699_);
return v_bounded_699_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_expand___redArg___boxed(lean_object* v_bounded_700_){
_start:
{
lean_object* v_res_701_; 
v_res_701_ = l_Std_Time_Internal_Bounded_LE_expand___redArg(v_bounded_700_);
lean_dec(v_bounded_700_);
return v_res_701_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_expand(lean_object* v_lo_702_, lean_object* v_hi_703_, lean_object* v_nhi_704_, lean_object* v_nlo_705_, lean_object* v_bounded_706_, lean_object* v_h_707_, lean_object* v_h_u2081_708_){
_start:
{
lean_inc(v_bounded_706_);
return v_bounded_706_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_expand___boxed(lean_object* v_lo_709_, lean_object* v_hi_710_, lean_object* v_nhi_711_, lean_object* v_nlo_712_, lean_object* v_bounded_713_, lean_object* v_h_714_, lean_object* v_h_u2081_715_){
_start:
{
lean_object* v_res_716_; 
v_res_716_ = l_Std_Time_Internal_Bounded_LE_expand(v_lo_709_, v_hi_710_, v_nhi_711_, v_nlo_712_, v_bounded_713_, v_h_714_, v_h_u2081_715_);
lean_dec(v_bounded_713_);
lean_dec(v_nlo_712_);
lean_dec(v_nhi_711_);
lean_dec(v_hi_710_);
lean_dec(v_lo_709_);
return v_res_716_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_expandTop___redArg(lean_object* v_bounded_717_){
_start:
{
lean_inc(v_bounded_717_);
return v_bounded_717_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_expandTop___redArg___boxed(lean_object* v_bounded_718_){
_start:
{
lean_object* v_res_719_; 
v_res_719_ = l_Std_Time_Internal_Bounded_LE_expandTop___redArg(v_bounded_718_);
lean_dec(v_bounded_718_);
return v_res_719_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_expandTop(lean_object* v_lo_720_, lean_object* v_hi_721_, lean_object* v_nhi_722_, lean_object* v_bounded_723_, lean_object* v_h_724_){
_start:
{
lean_inc(v_bounded_723_);
return v_bounded_723_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_expandTop___boxed(lean_object* v_lo_725_, lean_object* v_hi_726_, lean_object* v_nhi_727_, lean_object* v_bounded_728_, lean_object* v_h_729_){
_start:
{
lean_object* v_res_730_; 
v_res_730_ = l_Std_Time_Internal_Bounded_LE_expandTop(v_lo_725_, v_hi_726_, v_nhi_727_, v_bounded_728_, v_h_729_);
lean_dec(v_bounded_728_);
lean_dec(v_nhi_727_);
lean_dec(v_hi_726_);
lean_dec(v_lo_725_);
return v_res_730_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_expandBottom___redArg(lean_object* v_bounded_731_){
_start:
{
lean_inc(v_bounded_731_);
return v_bounded_731_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_expandBottom___redArg___boxed(lean_object* v_bounded_732_){
_start:
{
lean_object* v_res_733_; 
v_res_733_ = l_Std_Time_Internal_Bounded_LE_expandBottom___redArg(v_bounded_732_);
lean_dec(v_bounded_732_);
return v_res_733_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_expandBottom(lean_object* v_lo_734_, lean_object* v_hi_735_, lean_object* v_nlo_736_, lean_object* v_bounded_737_, lean_object* v_h_738_){
_start:
{
lean_inc(v_bounded_737_);
return v_bounded_737_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_expandBottom___boxed(lean_object* v_lo_739_, lean_object* v_hi_740_, lean_object* v_nlo_741_, lean_object* v_bounded_742_, lean_object* v_h_743_){
_start:
{
lean_object* v_res_744_; 
v_res_744_ = l_Std_Time_Internal_Bounded_LE_expandBottom(v_lo_739_, v_hi_740_, v_nlo_741_, v_bounded_742_, v_h_743_);
lean_dec(v_bounded_742_);
lean_dec(v_nlo_741_);
lean_dec(v_hi_740_);
lean_dec(v_lo_739_);
return v_res_744_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_succ___redArg(lean_object* v_bounded_745_){
_start:
{
lean_object* v___x_746_; lean_object* v___x_747_; 
v___x_746_ = lean_obj_once(&l_Std_Time_Internal_Bounded_LE_ofNatWrapping___redArg___closed__0, &l_Std_Time_Internal_Bounded_LE_ofNatWrapping___redArg___closed__0_once, _init_l_Std_Time_Internal_Bounded_LE_ofNatWrapping___redArg___closed__0);
v___x_747_ = lean_int_add(v_bounded_745_, v___x_746_);
return v___x_747_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_succ___redArg___boxed(lean_object* v_bounded_748_){
_start:
{
lean_object* v_res_749_; 
v_res_749_ = l_Std_Time_Internal_Bounded_LE_succ___redArg(v_bounded_748_);
lean_dec(v_bounded_748_);
return v_res_749_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_succ(lean_object* v_lo_750_, lean_object* v_hi_751_, lean_object* v_bounded_752_, lean_object* v_h_753_){
_start:
{
lean_object* v___x_754_; lean_object* v___x_755_; 
v___x_754_ = lean_obj_once(&l_Std_Time_Internal_Bounded_LE_ofNatWrapping___redArg___closed__0, &l_Std_Time_Internal_Bounded_LE_ofNatWrapping___redArg___closed__0_once, _init_l_Std_Time_Internal_Bounded_LE_ofNatWrapping___redArg___closed__0);
v___x_755_ = lean_int_add(v_bounded_752_, v___x_754_);
return v___x_755_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_succ___boxed(lean_object* v_lo_756_, lean_object* v_hi_757_, lean_object* v_bounded_758_, lean_object* v_h_759_){
_start:
{
lean_object* v_res_760_; 
v_res_760_ = l_Std_Time_Internal_Bounded_LE_succ(v_lo_756_, v_hi_757_, v_bounded_758_, v_h_759_);
lean_dec(v_bounded_758_);
lean_dec(v_hi_757_);
lean_dec(v_lo_756_);
return v_res_760_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_abs___redArg(lean_object* v_bo_761_){
_start:
{
lean_object* v___x_762_; uint8_t v___x_763_; 
v___x_762_ = lean_obj_once(&l_Std_Time_Internal_Bounded_instRepr___redArg___lam__0___closed__0, &l_Std_Time_Internal_Bounded_instRepr___redArg___lam__0___closed__0_once, _init_l_Std_Time_Internal_Bounded_instRepr___redArg___lam__0___closed__0);
v___x_763_ = lean_int_dec_le(v___x_762_, v_bo_761_);
if (v___x_763_ == 0)
{
lean_object* v_r_764_; 
v_r_764_ = lean_int_neg(v_bo_761_);
return v_r_764_;
}
else
{
lean_inc(v_bo_761_);
return v_bo_761_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_abs___redArg___boxed(lean_object* v_bo_765_){
_start:
{
lean_object* v_res_766_; 
v_res_766_ = l_Std_Time_Internal_Bounded_LE_abs___redArg(v_bo_765_);
lean_dec(v_bo_765_);
return v_res_766_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_abs(lean_object* v_i_767_, lean_object* v_bo_768_){
_start:
{
lean_object* v___x_769_; uint8_t v___x_770_; 
v___x_769_ = lean_obj_once(&l_Std_Time_Internal_Bounded_instRepr___redArg___lam__0___closed__0, &l_Std_Time_Internal_Bounded_instRepr___redArg___lam__0___closed__0_once, _init_l_Std_Time_Internal_Bounded_instRepr___redArg___lam__0___closed__0);
v___x_770_ = lean_int_dec_le(v___x_769_, v_bo_768_);
if (v___x_770_ == 0)
{
lean_object* v_r_771_; 
v_r_771_ = lean_int_neg(v_bo_768_);
return v_r_771_;
}
else
{
lean_inc(v_bo_768_);
return v_bo_768_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_abs___boxed(lean_object* v_i_772_, lean_object* v_bo_773_){
_start:
{
lean_object* v_res_774_; 
v_res_774_ = l_Std_Time_Internal_Bounded_LE_abs(v_i_772_, v_bo_773_);
lean_dec(v_bo_773_);
lean_dec(v_i_772_);
return v_res_774_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_max___redArg(lean_object* v_bounded_775_, lean_object* v_val_776_){
_start:
{
uint8_t v___x_777_; 
v___x_777_ = lean_int_dec_le(v_bounded_775_, v_val_776_);
if (v___x_777_ == 0)
{
lean_inc(v_bounded_775_);
return v_bounded_775_;
}
else
{
lean_inc(v_val_776_);
return v_val_776_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_max___redArg___boxed(lean_object* v_bounded_778_, lean_object* v_val_779_){
_start:
{
lean_object* v_res_780_; 
v_res_780_ = l_Std_Time_Internal_Bounded_LE_max___redArg(v_bounded_778_, v_val_779_);
lean_dec(v_val_779_);
lean_dec(v_bounded_778_);
return v_res_780_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_max(lean_object* v_n_781_, lean_object* v_m_782_, lean_object* v_bounded_783_, lean_object* v_val_784_){
_start:
{
lean_object* v___x_785_; 
v___x_785_ = l_Std_Time_Internal_Bounded_LE_max___redArg(v_bounded_783_, v_val_784_);
return v___x_785_;
}
}
LEAN_EXPORT lean_object* l_Std_Time_Internal_Bounded_LE_max___boxed(lean_object* v_n_786_, lean_object* v_m_787_, lean_object* v_bounded_788_, lean_object* v_val_789_){
_start:
{
lean_object* v_res_790_; 
v_res_790_ = l_Std_Time_Internal_Bounded_LE_max(v_n_786_, v_m_787_, v_bounded_788_, v_val_789_);
lean_dec(v_val_789_);
lean_dec(v_bounded_788_);
lean_dec(v_m_787_);
lean_dec(v_n_786_);
return v_res_790_;
}
}
lean_object* runtime_initialize_Init_Data_Int_DivMod_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Order_Ord(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_Repr(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
lean_object* runtime_initialize_Init_Ext(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Time_Internal_Bounded(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Int_DivMod_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Order_Ord(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_Repr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Ext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Time_Internal_Bounded(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Int_DivMod_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_Order_Ord(uint8_t builtin);
lean_object* initialize_Init_Data_Int_Repr(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
lean_object* initialize_Init_Ext(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Time_Internal_Bounded(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Int_DivMod_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Order_Ord(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_Repr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Ext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Time_Internal_Bounded(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Time_Internal_Bounded(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Time_Internal_Bounded(builtin);
}
#ifdef __cplusplus
}
#endif
