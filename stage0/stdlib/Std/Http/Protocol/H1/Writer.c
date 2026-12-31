// Lean compiler output
// Module: Std.Http.Protocol.H1.Writer
// Imports: public import Std.Http.Data public import Std.Http.Internal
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
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Std_Http_Body_instReprLength_repr(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t l_Std_Http_Body_instBEqLength_beq(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_ByteArray_isEmpty(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_byte_array_size(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l_Std_Http_Internal_ChunkedBuffer_pushChunk(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_BodyState_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_BodyState_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_BodyState_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_BodyState_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_BodyState_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_BodyState_fixed_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_BodyState_fixed_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_BodyState_chunked_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_BodyState_chunked_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_BodyState_closeDelimited_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_BodyState_closeDelimited_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Std_Http_Protocol_H1_Writer_instInhabitedBodyState_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_Http_Protocol_H1_Writer_instInhabitedBodyState_default___closed__0 = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instInhabitedBodyState_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Protocol_H1_Writer_instInhabitedBodyState_default = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instInhabitedBodyState_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Protocol_H1_Writer_instInhabitedBodyState = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instInhabitedBodyState_default___closed__0_value;
static const lean_string_object l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "Std.Http.Protocol.H1.Writer.BodyState.chunked"};
static const lean_object* l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__0 = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__0_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__0_value)}};
static const lean_object* l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__1 = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__1_value;
static const lean_string_object l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 53, .m_capacity = 53, .m_length = 52, .m_data = "Std.Http.Protocol.H1.Writer.BodyState.closeDelimited"};
static const lean_object* l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__2 = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__2_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__2_value)}};
static const lean_object* l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__3 = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__3_value;
static const lean_string_object l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "Std.Http.Protocol.H1.Writer.BodyState.fixed"};
static const lean_object* l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__4 = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__4_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__4_value)}};
static const lean_object* l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__5 = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__5_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__5_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__6 = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__6_value;
static lean_once_cell_t l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7;
static lean_once_cell_t l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8;
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Protocol_H1_Writer_instReprBodyState___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Protocol_H1_Writer_instReprBodyState___closed__0 = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprBodyState___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Protocol_H1_Writer_instReprBodyState = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprBodyState___closed__0_value;
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Writer_instBEqBodyState_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_instBEqBodyState_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Protocol_H1_Writer_instBEqBodyState___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Protocol_H1_Writer_instBEqBodyState_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Protocol_H1_Writer_instBEqBodyState___closed__0 = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instBEqBodyState___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Protocol_H1_Writer_instBEqBodyState = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instBEqBodyState___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_State_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_State_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_State_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_State_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_State_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_State_pending_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_State_pending_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_State_waitingHeaders_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_State_waitingHeaders_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_State_waitingForFlush_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_State_waitingForFlush_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_State_writingBody_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_State_writingBody_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_State_complete_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_State_complete_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_State_closed_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_State_closed_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_instInhabitedState_default;
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_instInhabitedState;
static const lean_string_object l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "Std.Http.Protocol.H1.Writer.State.waitingForFlush"};
static const lean_object* l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__0 = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__0_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__0_value)}};
static const lean_object* l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__1 = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__1_value;
static const lean_string_object l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 49, .m_capacity = 49, .m_length = 48, .m_data = "Std.Http.Protocol.H1.Writer.State.waitingHeaders"};
static const lean_object* l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__2 = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__2_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__2_value)}};
static const lean_object* l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__3 = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__3_value;
static const lean_string_object l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "Std.Http.Protocol.H1.Writer.State.pending"};
static const lean_object* l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__4 = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__4_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__4_value)}};
static const lean_object* l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__5 = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__5_value;
static const lean_string_object l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "Std.Http.Protocol.H1.Writer.State.complete"};
static const lean_object* l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__6 = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__6_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__6_value)}};
static const lean_object* l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__7 = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__7_value;
static const lean_string_object l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "Std.Http.Protocol.H1.Writer.State.closed"};
static const lean_object* l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__8 = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__8_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__8_value)}};
static const lean_object* l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__9 = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__9_value;
static const lean_string_object l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "Std.Http.Protocol.H1.Writer.State.writingBody"};
static const lean_object* l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__10 = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__10_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__10_value)}};
static const lean_object* l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__11 = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__11_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__11_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__12 = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__12_value;
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_instReprState_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_instReprState_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Protocol_H1_Writer_instReprState___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Protocol_H1_Writer_instReprState_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Protocol_H1_Writer_instReprState___closed__0 = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprState___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Protocol_H1_Writer_instReprState = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprState___closed__0_value;
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Writer_instBEqState_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_instBEqState_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Protocol_H1_Writer_instBEqState___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Protocol_H1_Writer_instBEqState_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Protocol_H1_Writer_instBEqState___closed__0 = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instBEqState___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Protocol_H1_Writer_instBEqState = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instBEqState___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_Framing_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_Framing_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_Framing_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_Framing_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_Framing_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_Framing_unset_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_Framing_unset_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_Framing_known_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_Framing_known_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_Framing_omitted_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_Framing_omitted_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_instInhabitedFraming_default;
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_instInhabitedFraming;
static const lean_string_object l_Option_repr___at___00Std_Http_Protocol_H1_Writer_instReprFraming_repr_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "none"};
static const lean_object* l_Option_repr___at___00Std_Http_Protocol_H1_Writer_instReprFraming_repr_spec__0___closed__0 = (const lean_object*)&l_Option_repr___at___00Std_Http_Protocol_H1_Writer_instReprFraming_repr_spec__0___closed__0_value;
static const lean_ctor_object l_Option_repr___at___00Std_Http_Protocol_H1_Writer_instReprFraming_repr_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Option_repr___at___00Std_Http_Protocol_H1_Writer_instReprFraming_repr_spec__0___closed__0_value)}};
static const lean_object* l_Option_repr___at___00Std_Http_Protocol_H1_Writer_instReprFraming_repr_spec__0___closed__1 = (const lean_object*)&l_Option_repr___at___00Std_Http_Protocol_H1_Writer_instReprFraming_repr_spec__0___closed__1_value;
static const lean_string_object l_Option_repr___at___00Std_Http_Protocol_H1_Writer_instReprFraming_repr_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "some "};
static const lean_object* l_Option_repr___at___00Std_Http_Protocol_H1_Writer_instReprFraming_repr_spec__0___closed__2 = (const lean_object*)&l_Option_repr___at___00Std_Http_Protocol_H1_Writer_instReprFraming_repr_spec__0___closed__2_value;
static const lean_ctor_object l_Option_repr___at___00Std_Http_Protocol_H1_Writer_instReprFraming_repr_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Option_repr___at___00Std_Http_Protocol_H1_Writer_instReprFraming_repr_spec__0___closed__2_value)}};
static const lean_object* l_Option_repr___at___00Std_Http_Protocol_H1_Writer_instReprFraming_repr_spec__0___closed__3 = (const lean_object*)&l_Option_repr___at___00Std_Http_Protocol_H1_Writer_instReprFraming_repr_spec__0___closed__3_value;
LEAN_EXPORT lean_object* l_Option_repr___at___00Std_Http_Protocol_H1_Writer_instReprFraming_repr_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Option_repr___at___00Std_Http_Protocol_H1_Writer_instReprFraming_repr_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Std_Http_Protocol_H1_Writer_instReprFraming_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "Std.Http.Protocol.H1.Writer.Framing.unset"};
static const lean_object* l_Std_Http_Protocol_H1_Writer_instReprFraming_repr___closed__0 = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprFraming_repr___closed__0_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_Writer_instReprFraming_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprFraming_repr___closed__0_value)}};
static const lean_object* l_Std_Http_Protocol_H1_Writer_instReprFraming_repr___closed__1 = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprFraming_repr___closed__1_value;
static const lean_string_object l_Std_Http_Protocol_H1_Writer_instReprFraming_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "Std.Http.Protocol.H1.Writer.Framing.known"};
static const lean_object* l_Std_Http_Protocol_H1_Writer_instReprFraming_repr___closed__2 = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprFraming_repr___closed__2_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_Writer_instReprFraming_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprFraming_repr___closed__2_value)}};
static const lean_object* l_Std_Http_Protocol_H1_Writer_instReprFraming_repr___closed__3 = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprFraming_repr___closed__3_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_Writer_instReprFraming_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprFraming_repr___closed__3_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Http_Protocol_H1_Writer_instReprFraming_repr___closed__4 = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprFraming_repr___closed__4_value;
static const lean_string_object l_Std_Http_Protocol_H1_Writer_instReprFraming_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "Std.Http.Protocol.H1.Writer.Framing.omitted"};
static const lean_object* l_Std_Http_Protocol_H1_Writer_instReprFraming_repr___closed__5 = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprFraming_repr___closed__5_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_Writer_instReprFraming_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprFraming_repr___closed__5_value)}};
static const lean_object* l_Std_Http_Protocol_H1_Writer_instReprFraming_repr___closed__6 = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprFraming_repr___closed__6_value;
static const lean_ctor_object l_Std_Http_Protocol_H1_Writer_instReprFraming_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprFraming_repr___closed__6_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Std_Http_Protocol_H1_Writer_instReprFraming_repr___closed__7 = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprFraming_repr___closed__7_value;
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_instReprFraming_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_instReprFraming_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Protocol_H1_Writer_instReprFraming___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Protocol_H1_Writer_instReprFraming_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Protocol_H1_Writer_instReprFraming___closed__0 = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprFraming___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Protocol_H1_Writer_instReprFraming = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instReprFraming___closed__0_value;
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_Http_Protocol_H1_Writer_instBEqFraming_beq_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_Http_Protocol_H1_Writer_instBEqFraming_beq_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Writer_instBEqFraming_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_instBEqFraming_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Std_Http_Protocol_H1_Writer_instBEqFraming___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Std_Http_Protocol_H1_Writer_instBEqFraming_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Std_Http_Protocol_H1_Writer_instBEqFraming___closed__0 = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instBEqFraming___closed__0_value;
LEAN_EXPORT const lean_object* l_Std_Http_Protocol_H1_Writer_instBEqFraming = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_instBEqFraming___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_knownSize(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Writer_omitBody(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_omitBody___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Writer_sentMessage(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_sentMessage___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Writer_noMoreUserData(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_noMoreUserData___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Writer_writeChunkedBody_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Writer_writeChunkedBody_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Std_Http_Protocol_H1_Writer_writeChunkedBody___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Std_Http_Protocol_H1_Writer_writeChunkedBody___closed__0 = (const lean_object*)&l_Std_Http_Protocol_H1_Writer_writeChunkedBody___closed__0_value;
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_writeChunkedBody(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Writer_writeRawBody_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Writer_writeRawBody_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_writeRawBody(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_BodyState_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_BodyState_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Std_Http_Protocol_H1_Writer_BodyState_ctorIdx___impl(v_x_3_);
lean_dec(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_BodyState_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
if (lean_obj_tag(v_t_5_) == 0)
{
lean_object* v_remaining_7_; lean_object* v___x_8_; 
v_remaining_7_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_remaining_7_);
lean_dec_ref_known(v_t_5_, 1);
v___x_8_ = lean_apply_1(v_k_6_, v_remaining_7_);
return v___x_8_;
}
else
{
lean_dec(v_t_5_);
return v_k_6_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_BodyState_ctorElim(lean_object* v_motive_9_, lean_object* v_ctorIdx_10_, lean_object* v_t_11_, lean_object* v_h_12_, lean_object* v_k_13_){
_start:
{
lean_object* v___x_14_; 
v___x_14_ = l_Std_Http_Protocol_H1_Writer_BodyState_ctorElim___redArg(v_t_11_, v_k_13_);
return v___x_14_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_BodyState_ctorElim___boxed(lean_object* v_motive_15_, lean_object* v_ctorIdx_16_, lean_object* v_t_17_, lean_object* v_h_18_, lean_object* v_k_19_){
_start:
{
lean_object* v_res_20_; 
v_res_20_ = l_Std_Http_Protocol_H1_Writer_BodyState_ctorElim(v_motive_15_, v_ctorIdx_16_, v_t_17_, v_h_18_, v_k_19_);
lean_dec(v_ctorIdx_16_);
return v_res_20_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_BodyState_fixed_elim___redArg(lean_object* v_t_21_, lean_object* v_fixed_22_){
_start:
{
lean_object* v___x_23_; 
v___x_23_ = l_Std_Http_Protocol_H1_Writer_BodyState_ctorElim___redArg(v_t_21_, v_fixed_22_);
return v___x_23_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_BodyState_fixed_elim(lean_object* v_motive_24_, lean_object* v_t_25_, lean_object* v_h_26_, lean_object* v_fixed_27_){
_start:
{
lean_object* v___x_28_; 
v___x_28_ = l_Std_Http_Protocol_H1_Writer_BodyState_ctorElim___redArg(v_t_25_, v_fixed_27_);
return v___x_28_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_BodyState_chunked_elim___redArg(lean_object* v_t_29_, lean_object* v_chunked_30_){
_start:
{
lean_object* v___x_31_; 
v___x_31_ = l_Std_Http_Protocol_H1_Writer_BodyState_ctorElim___redArg(v_t_29_, v_chunked_30_);
return v___x_31_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_BodyState_chunked_elim(lean_object* v_motive_32_, lean_object* v_t_33_, lean_object* v_h_34_, lean_object* v_chunked_35_){
_start:
{
lean_object* v___x_36_; 
v___x_36_ = l_Std_Http_Protocol_H1_Writer_BodyState_ctorElim___redArg(v_t_33_, v_chunked_35_);
return v___x_36_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_BodyState_closeDelimited_elim___redArg(lean_object* v_t_37_, lean_object* v_closeDelimited_38_){
_start:
{
lean_object* v___x_39_; 
v___x_39_ = l_Std_Http_Protocol_H1_Writer_BodyState_ctorElim___redArg(v_t_37_, v_closeDelimited_38_);
return v___x_39_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_BodyState_closeDelimited_elim(lean_object* v_motive_40_, lean_object* v_t_41_, lean_object* v_h_42_, lean_object* v_closeDelimited_43_){
_start:
{
lean_object* v___x_44_; 
v___x_44_ = l_Std_Http_Protocol_H1_Writer_BodyState_ctorElim___redArg(v_t_41_, v_closeDelimited_43_);
return v___x_44_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7(void){
_start:
{
lean_object* v___x_61_; lean_object* v___x_62_; 
v___x_61_ = lean_unsigned_to_nat(2u);
v___x_62_ = lean_nat_to_int(v___x_61_);
return v___x_62_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8(void){
_start:
{
lean_object* v___x_63_; lean_object* v___x_64_; 
v___x_63_ = lean_unsigned_to_nat(1u);
v___x_64_ = lean_nat_to_int(v___x_63_);
return v___x_64_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr(lean_object* v_x_65_, lean_object* v_prec_66_){
_start:
{
lean_object* v___y_68_; lean_object* v___y_75_; 
if (!lean_is_scalar(v_x_65_))
{
lean_object* v_remaining_81_; lean_object* v___x_83_; uint8_t v_isShared_84_; uint8_t v_isSharedCheck_101_; 
v_remaining_81_ = lean_ctor_get(v_x_65_, 0);
v_isSharedCheck_101_ = !lean_is_exclusive(v_x_65_);
if (v_isSharedCheck_101_ == 0)
{
v___x_83_ = v_x_65_;
v_isShared_84_ = v_isSharedCheck_101_;
goto v_resetjp_82_;
}
else
{
lean_inc(v_remaining_81_);
lean_dec(v_x_65_);
v___x_83_ = lean_box(0);
v_isShared_84_ = v_isSharedCheck_101_;
goto v_resetjp_82_;
}
v_resetjp_82_:
{
lean_object* v___y_86_; lean_object* v___x_97_; uint8_t v___x_98_; 
v___x_97_ = lean_unsigned_to_nat(1024u);
v___x_98_ = lean_nat_dec_le(v___x_97_, v_prec_66_);
if (v___x_98_ == 0)
{
lean_object* v___x_99_; 
v___x_99_ = lean_obj_once(&l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7, &l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7_once, _init_l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7);
v___y_86_ = v___x_99_;
goto v___jp_85_;
}
else
{
lean_object* v___x_100_; 
v___x_100_ = lean_obj_once(&l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8, &l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8_once, _init_l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8);
v___y_86_ = v___x_100_;
goto v___jp_85_;
}
v___jp_85_:
{
lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_90_; 
v___x_87_ = ((lean_object*)(l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__6));
v___x_88_ = l_Nat_reprFast(v_remaining_81_);
lean_dec(v_remaining_81_);
if (v_isShared_84_ == 0)
{
lean_ctor_set_tag(v___x_83_, 3);
lean_ctor_set(v___x_83_, 0, v___x_88_);
v___x_90_ = v___x_83_;
goto v_reusejp_89_;
}
else
{
lean_object* v_reuseFailAlloc_96_; 
v_reuseFailAlloc_96_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_96_, 0, v___x_88_);
v___x_90_ = v_reuseFailAlloc_96_;
goto v_reusejp_89_;
}
v_reusejp_89_:
{
lean_object* v___x_91_; lean_object* v___x_92_; uint8_t v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; 
v___x_91_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_91_, 0, v___x_87_);
lean_ctor_set(v___x_91_, 1, v___x_90_);
lean_inc(v___y_86_);
v___x_92_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_92_, 0, v___y_86_);
lean_ctor_set(v___x_92_, 1, v___x_91_);
v___x_93_ = 0;
v___x_94_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_94_, 0, v___x_92_);
lean_ctor_set_uint8(v___x_94_, sizeof(void*)*1, v___x_93_);
v___x_95_ = l_Repr_addAppParen(v___x_94_, v_prec_66_);
return v___x_95_;
}
}
}
}
else
switch(lean_unbox(v_x_65_))
{
case 1:
{
lean_object* v___x_102_; uint8_t v___x_103_; 
v___x_102_ = lean_unsigned_to_nat(1024u);
v___x_103_ = lean_nat_dec_le(v___x_102_, v_prec_66_);
if (v___x_103_ == 0)
{
lean_object* v___x_104_; 
v___x_104_ = lean_obj_once(&l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7, &l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7_once, _init_l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7);
v___y_68_ = v___x_104_;
goto v___jp_67_;
}
else
{
lean_object* v___x_105_; 
v___x_105_ = lean_obj_once(&l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8, &l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8_once, _init_l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8);
v___y_68_ = v___x_105_;
goto v___jp_67_;
}
}
case 2:
{
lean_object* v___x_106_; uint8_t v___x_107_; 
v___x_106_ = lean_unsigned_to_nat(1024u);
v___x_107_ = lean_nat_dec_le(v___x_106_, v_prec_66_);
if (v___x_107_ == 0)
{
lean_object* v___x_108_; 
v___x_108_ = lean_obj_once(&l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7, &l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7_once, _init_l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7);
v___y_75_ = v___x_108_;
goto v___jp_74_;
}
else
{
lean_object* v___x_109_; 
v___x_109_ = lean_obj_once(&l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8, &l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8_once, _init_l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8);
v___y_75_ = v___x_109_;
goto v___jp_74_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_67_:
{
lean_object* v___x_69_; lean_object* v___x_70_; uint8_t v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; 
v___x_69_ = ((lean_object*)(l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__1));
lean_inc(v___y_68_);
v___x_70_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_70_, 0, v___y_68_);
lean_ctor_set(v___x_70_, 1, v___x_69_);
v___x_71_ = 0;
v___x_72_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_72_, 0, v___x_70_);
lean_ctor_set_uint8(v___x_72_, sizeof(void*)*1, v___x_71_);
v___x_73_ = l_Repr_addAppParen(v___x_72_, v_prec_66_);
return v___x_73_;
}
v___jp_74_:
{
lean_object* v___x_76_; lean_object* v___x_77_; uint8_t v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; 
v___x_76_ = ((lean_object*)(l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__3));
lean_inc(v___y_75_);
v___x_77_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_77_, 0, v___y_75_);
lean_ctor_set(v___x_77_, 1, v___x_76_);
v___x_78_ = 0;
v___x_79_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_79_, 0, v___x_77_);
lean_ctor_set_uint8(v___x_79_, sizeof(void*)*1, v___x_78_);
v___x_80_ = l_Repr_addAppParen(v___x_79_, v_prec_66_);
return v___x_80_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___boxed(lean_object* v_x_110_, lean_object* v_prec_111_){
_start:
{
lean_object* v_res_112_; 
v_res_112_ = l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr(v_x_110_, v_prec_111_);
lean_dec(v_prec_111_);
return v_res_112_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Writer_instBEqBodyState_beq(lean_object* v_x_115_, lean_object* v_x_116_){
_start:
{
if (!lean_is_scalar(v_x_115_))
{
if (lean_obj_tag(v_x_116_) == 0)
{
lean_object* v_remaining_117_; lean_object* v_remaining_118_; uint8_t v___x_119_; 
v_remaining_117_ = lean_ctor_get(v_x_115_, 0);
v_remaining_118_ = lean_ctor_get(v_x_116_, 0);
v___x_119_ = lean_nat_dec_eq(v_remaining_117_, v_remaining_118_);
return v___x_119_;
}
else
{
uint8_t v___x_120_; 
v___x_120_ = 0;
return v___x_120_;
}
}
else
switch(lean_unbox(v_x_115_))
{
case 1:
{
if (lean_obj_tag(v_x_116_) == 1)
{
uint8_t v___x_121_; 
v___x_121_ = 1;
return v___x_121_;
}
else
{
uint8_t v___x_122_; 
v___x_122_ = 0;
return v___x_122_;
}
}
case 2:
{
if (lean_obj_tag(v_x_116_) == 2)
{
uint8_t v___x_123_; 
v___x_123_ = 1;
return v___x_123_;
}
else
{
uint8_t v___x_124_; 
v___x_124_ = 0;
return v___x_124_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_instBEqBodyState_beq___boxed(lean_object* v_x_125_, lean_object* v_x_126_){
_start:
{
uint8_t v_res_127_; lean_object* v_r_128_; 
v_res_127_ = l_Std_Http_Protocol_H1_Writer_instBEqBodyState_beq(v_x_125_, v_x_126_);
lean_dec(v_x_126_);
lean_dec(v_x_125_);
v_r_128_ = lean_box(v_res_127_);
return v_r_128_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_State_ctorIdx___impl(lean_object* v_x_131_){
_start:
{
lean_object* v___x_132_; 
v___x_132_ = lean_obj_tag_nat(v_x_131_);
return v___x_132_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_State_ctorIdx___impl___boxed(lean_object* v_x_133_){
_start:
{
lean_object* v_res_134_; 
v_res_134_ = l_Std_Http_Protocol_H1_Writer_State_ctorIdx___impl(v_x_133_);
lean_dec(v_x_133_);
return v_res_134_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_State_ctorElim___redArg(lean_object* v_t_135_, lean_object* v_k_136_){
_start:
{
if (lean_obj_tag(v_t_135_) == 3)
{
lean_object* v_body_137_; lean_object* v___x_138_; 
v_body_137_ = lean_ctor_get(v_t_135_, 0);
lean_inc(v_body_137_);
lean_dec_ref_known(v_t_135_, 1);
v___x_138_ = lean_apply_1(v_k_136_, v_body_137_);
return v___x_138_;
}
else
{
lean_dec(v_t_135_);
return v_k_136_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_State_ctorElim(lean_object* v_motive_139_, lean_object* v_ctorIdx_140_, lean_object* v_t_141_, lean_object* v_h_142_, lean_object* v_k_143_){
_start:
{
lean_object* v___x_144_; 
v___x_144_ = l_Std_Http_Protocol_H1_Writer_State_ctorElim___redArg(v_t_141_, v_k_143_);
return v___x_144_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_State_ctorElim___boxed(lean_object* v_motive_145_, lean_object* v_ctorIdx_146_, lean_object* v_t_147_, lean_object* v_h_148_, lean_object* v_k_149_){
_start:
{
lean_object* v_res_150_; 
v_res_150_ = l_Std_Http_Protocol_H1_Writer_State_ctorElim(v_motive_145_, v_ctorIdx_146_, v_t_147_, v_h_148_, v_k_149_);
lean_dec(v_ctorIdx_146_);
return v_res_150_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_State_pending_elim___redArg(lean_object* v_t_151_, lean_object* v_pending_152_){
_start:
{
lean_object* v___x_153_; 
v___x_153_ = l_Std_Http_Protocol_H1_Writer_State_ctorElim___redArg(v_t_151_, v_pending_152_);
return v___x_153_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_State_pending_elim(lean_object* v_motive_154_, lean_object* v_t_155_, lean_object* v_h_156_, lean_object* v_pending_157_){
_start:
{
lean_object* v___x_158_; 
v___x_158_ = l_Std_Http_Protocol_H1_Writer_State_ctorElim___redArg(v_t_155_, v_pending_157_);
return v___x_158_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_State_waitingHeaders_elim___redArg(lean_object* v_t_159_, lean_object* v_waitingHeaders_160_){
_start:
{
lean_object* v___x_161_; 
v___x_161_ = l_Std_Http_Protocol_H1_Writer_State_ctorElim___redArg(v_t_159_, v_waitingHeaders_160_);
return v___x_161_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_State_waitingHeaders_elim(lean_object* v_motive_162_, lean_object* v_t_163_, lean_object* v_h_164_, lean_object* v_waitingHeaders_165_){
_start:
{
lean_object* v___x_166_; 
v___x_166_ = l_Std_Http_Protocol_H1_Writer_State_ctorElim___redArg(v_t_163_, v_waitingHeaders_165_);
return v___x_166_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_State_waitingForFlush_elim___redArg(lean_object* v_t_167_, lean_object* v_waitingForFlush_168_){
_start:
{
lean_object* v___x_169_; 
v___x_169_ = l_Std_Http_Protocol_H1_Writer_State_ctorElim___redArg(v_t_167_, v_waitingForFlush_168_);
return v___x_169_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_State_waitingForFlush_elim(lean_object* v_motive_170_, lean_object* v_t_171_, lean_object* v_h_172_, lean_object* v_waitingForFlush_173_){
_start:
{
lean_object* v___x_174_; 
v___x_174_ = l_Std_Http_Protocol_H1_Writer_State_ctorElim___redArg(v_t_171_, v_waitingForFlush_173_);
return v___x_174_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_State_writingBody_elim___redArg(lean_object* v_t_175_, lean_object* v_writingBody_176_){
_start:
{
lean_object* v___x_177_; 
v___x_177_ = l_Std_Http_Protocol_H1_Writer_State_ctorElim___redArg(v_t_175_, v_writingBody_176_);
return v___x_177_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_State_writingBody_elim(lean_object* v_motive_178_, lean_object* v_t_179_, lean_object* v_h_180_, lean_object* v_writingBody_181_){
_start:
{
lean_object* v___x_182_; 
v___x_182_ = l_Std_Http_Protocol_H1_Writer_State_ctorElim___redArg(v_t_179_, v_writingBody_181_);
return v___x_182_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_State_complete_elim___redArg(lean_object* v_t_183_, lean_object* v_complete_184_){
_start:
{
lean_object* v___x_185_; 
v___x_185_ = l_Std_Http_Protocol_H1_Writer_State_ctorElim___redArg(v_t_183_, v_complete_184_);
return v___x_185_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_State_complete_elim(lean_object* v_motive_186_, lean_object* v_t_187_, lean_object* v_h_188_, lean_object* v_complete_189_){
_start:
{
lean_object* v___x_190_; 
v___x_190_ = l_Std_Http_Protocol_H1_Writer_State_ctorElim___redArg(v_t_187_, v_complete_189_);
return v___x_190_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_State_closed_elim___redArg(lean_object* v_t_191_, lean_object* v_closed_192_){
_start:
{
lean_object* v___x_193_; 
v___x_193_ = l_Std_Http_Protocol_H1_Writer_State_ctorElim___redArg(v_t_191_, v_closed_192_);
return v___x_193_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_State_closed_elim(lean_object* v_motive_194_, lean_object* v_t_195_, lean_object* v_h_196_, lean_object* v_closed_197_){
_start:
{
lean_object* v___x_198_; 
v___x_198_ = l_Std_Http_Protocol_H1_Writer_State_ctorElim___redArg(v_t_195_, v_closed_197_);
return v___x_198_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_Writer_instInhabitedState_default(void){
_start:
{
lean_object* v___x_199_; 
v___x_199_ = lean_box(0);
return v___x_199_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_Writer_instInhabitedState(void){
_start:
{
lean_object* v___x_200_; 
v___x_200_ = lean_box(0);
return v___x_200_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_instReprState_repr(lean_object* v_x_222_, lean_object* v_prec_223_){
_start:
{
lean_object* v___y_225_; lean_object* v___y_232_; lean_object* v___y_239_; lean_object* v___y_246_; lean_object* v___y_253_; 
if (!lean_is_scalar(v_x_222_))
{
lean_object* v_body_271_; lean_object* v___y_273_; lean_object* v___x_282_; uint8_t v___x_283_; 
v_body_271_ = lean_ctor_get(v_x_222_, 0);
lean_inc(v_body_271_);
lean_dec_ref_known(v_x_222_, 1);
v___x_282_ = lean_unsigned_to_nat(1024u);
v___x_283_ = lean_nat_dec_le(v___x_282_, v_prec_223_);
if (v___x_283_ == 0)
{
lean_object* v___x_284_; 
v___x_284_ = lean_obj_once(&l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7, &l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7_once, _init_l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7);
v___y_273_ = v___x_284_;
goto v___jp_272_;
}
else
{
lean_object* v___x_285_; 
v___x_285_ = lean_obj_once(&l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8, &l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8_once, _init_l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8);
v___y_273_ = v___x_285_;
goto v___jp_272_;
}
v___jp_272_:
{
lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; uint8_t v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; 
v___x_274_ = ((lean_object*)(l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__12));
v___x_275_ = lean_unsigned_to_nat(1024u);
v___x_276_ = l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr(v_body_271_, v___x_275_);
v___x_277_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_277_, 0, v___x_274_);
lean_ctor_set(v___x_277_, 1, v___x_276_);
lean_inc(v___y_273_);
v___x_278_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_278_, 0, v___y_273_);
lean_ctor_set(v___x_278_, 1, v___x_277_);
v___x_279_ = 0;
v___x_280_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_280_, 0, v___x_278_);
lean_ctor_set_uint8(v___x_280_, sizeof(void*)*1, v___x_279_);
v___x_281_ = l_Repr_addAppParen(v___x_280_, v_prec_223_);
return v___x_281_;
}
}
else
switch(lean_unbox(v_x_222_))
{
case 0:
{
lean_object* v___x_259_; uint8_t v___x_260_; 
v___x_259_ = lean_unsigned_to_nat(1024u);
v___x_260_ = lean_nat_dec_le(v___x_259_, v_prec_223_);
if (v___x_260_ == 0)
{
lean_object* v___x_261_; 
v___x_261_ = lean_obj_once(&l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7, &l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7_once, _init_l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7);
v___y_239_ = v___x_261_;
goto v___jp_238_;
}
else
{
lean_object* v___x_262_; 
v___x_262_ = lean_obj_once(&l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8, &l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8_once, _init_l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8);
v___y_239_ = v___x_262_;
goto v___jp_238_;
}
}
case 1:
{
lean_object* v___x_263_; uint8_t v___x_264_; 
v___x_263_ = lean_unsigned_to_nat(1024u);
v___x_264_ = lean_nat_dec_le(v___x_263_, v_prec_223_);
if (v___x_264_ == 0)
{
lean_object* v___x_265_; 
v___x_265_ = lean_obj_once(&l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7, &l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7_once, _init_l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7);
v___y_232_ = v___x_265_;
goto v___jp_231_;
}
else
{
lean_object* v___x_266_; 
v___x_266_ = lean_obj_once(&l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8, &l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8_once, _init_l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8);
v___y_232_ = v___x_266_;
goto v___jp_231_;
}
}
case 2:
{
lean_object* v___x_267_; uint8_t v___x_268_; 
v___x_267_ = lean_unsigned_to_nat(1024u);
v___x_268_ = lean_nat_dec_le(v___x_267_, v_prec_223_);
if (v___x_268_ == 0)
{
lean_object* v___x_269_; 
v___x_269_ = lean_obj_once(&l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7, &l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7_once, _init_l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7);
v___y_225_ = v___x_269_;
goto v___jp_224_;
}
else
{
lean_object* v___x_270_; 
v___x_270_ = lean_obj_once(&l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8, &l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8_once, _init_l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8);
v___y_225_ = v___x_270_;
goto v___jp_224_;
}
}
case 4:
{
lean_object* v___x_286_; uint8_t v___x_287_; 
v___x_286_ = lean_unsigned_to_nat(1024u);
v___x_287_ = lean_nat_dec_le(v___x_286_, v_prec_223_);
if (v___x_287_ == 0)
{
lean_object* v___x_288_; 
v___x_288_ = lean_obj_once(&l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7, &l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7_once, _init_l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7);
v___y_246_ = v___x_288_;
goto v___jp_245_;
}
else
{
lean_object* v___x_289_; 
v___x_289_ = lean_obj_once(&l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8, &l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8_once, _init_l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8);
v___y_246_ = v___x_289_;
goto v___jp_245_;
}
}
case 5:
{
lean_object* v___x_290_; uint8_t v___x_291_; 
v___x_290_ = lean_unsigned_to_nat(1024u);
v___x_291_ = lean_nat_dec_le(v___x_290_, v_prec_223_);
if (v___x_291_ == 0)
{
lean_object* v___x_292_; 
v___x_292_ = lean_obj_once(&l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7, &l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7_once, _init_l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7);
v___y_253_ = v___x_292_;
goto v___jp_252_;
}
else
{
lean_object* v___x_293_; 
v___x_293_ = lean_obj_once(&l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8, &l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8_once, _init_l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8);
v___y_253_ = v___x_293_;
goto v___jp_252_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_224_:
{
lean_object* v___x_226_; lean_object* v___x_227_; uint8_t v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; 
v___x_226_ = ((lean_object*)(l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__1));
lean_inc(v___y_225_);
v___x_227_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_227_, 0, v___y_225_);
lean_ctor_set(v___x_227_, 1, v___x_226_);
v___x_228_ = 0;
v___x_229_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_229_, 0, v___x_227_);
lean_ctor_set_uint8(v___x_229_, sizeof(void*)*1, v___x_228_);
v___x_230_ = l_Repr_addAppParen(v___x_229_, v_prec_223_);
return v___x_230_;
}
v___jp_231_:
{
lean_object* v___x_233_; lean_object* v___x_234_; uint8_t v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; 
v___x_233_ = ((lean_object*)(l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__3));
lean_inc(v___y_232_);
v___x_234_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_234_, 0, v___y_232_);
lean_ctor_set(v___x_234_, 1, v___x_233_);
v___x_235_ = 0;
v___x_236_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_236_, 0, v___x_234_);
lean_ctor_set_uint8(v___x_236_, sizeof(void*)*1, v___x_235_);
v___x_237_ = l_Repr_addAppParen(v___x_236_, v_prec_223_);
return v___x_237_;
}
v___jp_238_:
{
lean_object* v___x_240_; lean_object* v___x_241_; uint8_t v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; 
v___x_240_ = ((lean_object*)(l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__5));
lean_inc(v___y_239_);
v___x_241_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_241_, 0, v___y_239_);
lean_ctor_set(v___x_241_, 1, v___x_240_);
v___x_242_ = 0;
v___x_243_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_243_, 0, v___x_241_);
lean_ctor_set_uint8(v___x_243_, sizeof(void*)*1, v___x_242_);
v___x_244_ = l_Repr_addAppParen(v___x_243_, v_prec_223_);
return v___x_244_;
}
v___jp_245_:
{
lean_object* v___x_247_; lean_object* v___x_248_; uint8_t v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; 
v___x_247_ = ((lean_object*)(l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__7));
lean_inc(v___y_246_);
v___x_248_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_248_, 0, v___y_246_);
lean_ctor_set(v___x_248_, 1, v___x_247_);
v___x_249_ = 0;
v___x_250_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_250_, 0, v___x_248_);
lean_ctor_set_uint8(v___x_250_, sizeof(void*)*1, v___x_249_);
v___x_251_ = l_Repr_addAppParen(v___x_250_, v_prec_223_);
return v___x_251_;
}
v___jp_252_:
{
lean_object* v___x_254_; lean_object* v___x_255_; uint8_t v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; 
v___x_254_ = ((lean_object*)(l_Std_Http_Protocol_H1_Writer_instReprState_repr___closed__9));
lean_inc(v___y_253_);
v___x_255_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_255_, 0, v___y_253_);
lean_ctor_set(v___x_255_, 1, v___x_254_);
v___x_256_ = 0;
v___x_257_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_257_, 0, v___x_255_);
lean_ctor_set_uint8(v___x_257_, sizeof(void*)*1, v___x_256_);
v___x_258_ = l_Repr_addAppParen(v___x_257_, v_prec_223_);
return v___x_258_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_instReprState_repr___boxed(lean_object* v_x_294_, lean_object* v_prec_295_){
_start:
{
lean_object* v_res_296_; 
v_res_296_ = l_Std_Http_Protocol_H1_Writer_instReprState_repr(v_x_294_, v_prec_295_);
lean_dec(v_prec_295_);
return v_res_296_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Writer_instBEqState_beq(lean_object* v_x_299_, lean_object* v_x_300_){
_start:
{
if (!lean_is_scalar(v_x_299_))
{
if (lean_obj_tag(v_x_300_) == 3)
{
lean_object* v_body_307_; lean_object* v_body_308_; uint8_t v___x_309_; 
v_body_307_ = lean_ctor_get(v_x_299_, 0);
v_body_308_ = lean_ctor_get(v_x_300_, 0);
v___x_309_ = l_Std_Http_Protocol_H1_Writer_instBEqBodyState_beq(v_body_307_, v_body_308_);
return v___x_309_;
}
else
{
uint8_t v___x_310_; 
v___x_310_ = 0;
return v___x_310_;
}
}
else
switch(lean_unbox(v_x_299_))
{
case 0:
{
if (lean_obj_tag(v_x_300_) == 0)
{
uint8_t v___x_301_; 
v___x_301_ = 1;
return v___x_301_;
}
else
{
uint8_t v___x_302_; 
v___x_302_ = 0;
return v___x_302_;
}
}
case 1:
{
if (lean_obj_tag(v_x_300_) == 1)
{
uint8_t v___x_303_; 
v___x_303_ = 1;
return v___x_303_;
}
else
{
uint8_t v___x_304_; 
v___x_304_ = 0;
return v___x_304_;
}
}
case 2:
{
if (lean_obj_tag(v_x_300_) == 2)
{
uint8_t v___x_305_; 
v___x_305_ = 1;
return v___x_305_;
}
else
{
uint8_t v___x_306_; 
v___x_306_ = 0;
return v___x_306_;
}
}
case 4:
{
if (lean_obj_tag(v_x_300_) == 4)
{
uint8_t v___x_311_; 
v___x_311_ = 1;
return v___x_311_;
}
else
{
uint8_t v___x_312_; 
v___x_312_ = 0;
return v___x_312_;
}
}
case 5:
{
if (lean_obj_tag(v_x_300_) == 5)
{
uint8_t v___x_313_; 
v___x_313_ = 1;
return v___x_313_;
}
else
{
uint8_t v___x_314_; 
v___x_314_ = 0;
return v___x_314_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_instBEqState_beq___boxed(lean_object* v_x_315_, lean_object* v_x_316_){
_start:
{
uint8_t v_res_317_; lean_object* v_r_318_; 
v_res_317_ = l_Std_Http_Protocol_H1_Writer_instBEqState_beq(v_x_315_, v_x_316_);
lean_dec(v_x_316_);
lean_dec(v_x_315_);
v_r_318_ = lean_box(v_res_317_);
return v_r_318_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_Framing_ctorIdx___impl(lean_object* v_x_321_){
_start:
{
lean_object* v___x_322_; 
v___x_322_ = lean_obj_tag_nat(v_x_321_);
return v___x_322_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_Framing_ctorIdx___impl___boxed(lean_object* v_x_323_){
_start:
{
lean_object* v_res_324_; 
v_res_324_ = l_Std_Http_Protocol_H1_Writer_Framing_ctorIdx___impl(v_x_323_);
lean_dec(v_x_323_);
return v_res_324_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_Framing_ctorElim___redArg(lean_object* v_t_325_, lean_object* v_k_326_){
_start:
{
if (lean_obj_tag(v_t_325_) == 0)
{
return v_k_326_;
}
else
{
lean_object* v_length_327_; lean_object* v___x_328_; 
v_length_327_ = lean_ctor_get(v_t_325_, 0);
lean_inc(v_length_327_);
lean_dec(v_t_325_);
v___x_328_ = lean_apply_1(v_k_326_, v_length_327_);
return v___x_328_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_Framing_ctorElim(lean_object* v_motive_329_, lean_object* v_ctorIdx_330_, lean_object* v_t_331_, lean_object* v_h_332_, lean_object* v_k_333_){
_start:
{
lean_object* v___x_334_; 
v___x_334_ = l_Std_Http_Protocol_H1_Writer_Framing_ctorElim___redArg(v_t_331_, v_k_333_);
return v___x_334_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_Framing_ctorElim___boxed(lean_object* v_motive_335_, lean_object* v_ctorIdx_336_, lean_object* v_t_337_, lean_object* v_h_338_, lean_object* v_k_339_){
_start:
{
lean_object* v_res_340_; 
v_res_340_ = l_Std_Http_Protocol_H1_Writer_Framing_ctorElim(v_motive_335_, v_ctorIdx_336_, v_t_337_, v_h_338_, v_k_339_);
lean_dec(v_ctorIdx_336_);
return v_res_340_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_Framing_unset_elim___redArg(lean_object* v_t_341_, lean_object* v_unset_342_){
_start:
{
lean_object* v___x_343_; 
v___x_343_ = l_Std_Http_Protocol_H1_Writer_Framing_ctorElim___redArg(v_t_341_, v_unset_342_);
return v___x_343_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_Framing_unset_elim(lean_object* v_motive_344_, lean_object* v_t_345_, lean_object* v_h_346_, lean_object* v_unset_347_){
_start:
{
lean_object* v___x_348_; 
v___x_348_ = l_Std_Http_Protocol_H1_Writer_Framing_ctorElim___redArg(v_t_345_, v_unset_347_);
return v___x_348_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_Framing_known_elim___redArg(lean_object* v_t_349_, lean_object* v_known_350_){
_start:
{
lean_object* v___x_351_; 
v___x_351_ = l_Std_Http_Protocol_H1_Writer_Framing_ctorElim___redArg(v_t_349_, v_known_350_);
return v___x_351_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_Framing_known_elim(lean_object* v_motive_352_, lean_object* v_t_353_, lean_object* v_h_354_, lean_object* v_known_355_){
_start:
{
lean_object* v___x_356_; 
v___x_356_ = l_Std_Http_Protocol_H1_Writer_Framing_ctorElim___redArg(v_t_353_, v_known_355_);
return v___x_356_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_Framing_omitted_elim___redArg(lean_object* v_t_357_, lean_object* v_omitted_358_){
_start:
{
lean_object* v___x_359_; 
v___x_359_ = l_Std_Http_Protocol_H1_Writer_Framing_ctorElim___redArg(v_t_357_, v_omitted_358_);
return v___x_359_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_Framing_omitted_elim(lean_object* v_motive_360_, lean_object* v_t_361_, lean_object* v_h_362_, lean_object* v_omitted_363_){
_start:
{
lean_object* v___x_364_; 
v___x_364_ = l_Std_Http_Protocol_H1_Writer_Framing_ctorElim___redArg(v_t_361_, v_omitted_363_);
return v___x_364_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_Writer_instInhabitedFraming_default(void){
_start:
{
lean_object* v___x_365_; 
v___x_365_ = lean_box(0);
return v___x_365_;
}
}
static lean_object* _init_l_Std_Http_Protocol_H1_Writer_instInhabitedFraming(void){
_start:
{
lean_object* v___x_366_; 
v___x_366_ = lean_box(0);
return v___x_366_;
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Std_Http_Protocol_H1_Writer_instReprFraming_repr_spec__0(lean_object* v_x_373_, lean_object* v_x_374_){
_start:
{
if (!lean_is_scalar(v_x_373_))
{
lean_object* v_val_376_; lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; 
v_val_376_ = lean_ctor_get(v_x_373_, 0);
lean_inc(v_val_376_);
lean_dec_ref_known(v_x_373_, 1);
v___x_377_ = ((lean_object*)(l_Option_repr___at___00Std_Http_Protocol_H1_Writer_instReprFraming_repr_spec__0___closed__3));
v___x_378_ = lean_unsigned_to_nat(1024u);
v___x_379_ = l_Std_Http_Body_instReprLength_repr(v_val_376_, v___x_378_);
v___x_380_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_380_, 0, v___x_377_);
lean_ctor_set(v___x_380_, 1, v___x_379_);
v___x_381_ = l_Repr_addAppParen(v___x_380_, v_x_374_);
return v___x_381_;
}
else
{
lean_object* v___x_375_; 
v___x_375_ = ((lean_object*)(l_Option_repr___at___00Std_Http_Protocol_H1_Writer_instReprFraming_repr_spec__0___closed__1));
return v___x_375_;
}
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Std_Http_Protocol_H1_Writer_instReprFraming_repr_spec__0___boxed(lean_object* v_x_382_, lean_object* v_x_383_){
_start:
{
lean_object* v_res_384_; 
v_res_384_ = l_Option_repr___at___00Std_Http_Protocol_H1_Writer_instReprFraming_repr_spec__0(v_x_382_, v_x_383_);
lean_dec(v_x_383_);
return v_res_384_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_instReprFraming_repr(lean_object* v_x_400_, lean_object* v_prec_401_){
_start:
{
lean_object* v___y_403_; 
switch(lean_obj_tag(v_x_400_))
{
case 0:
{
lean_object* v___x_409_; uint8_t v___x_410_; 
v___x_409_ = lean_unsigned_to_nat(1024u);
v___x_410_ = lean_nat_dec_le(v___x_409_, v_prec_401_);
if (v___x_410_ == 0)
{
lean_object* v___x_411_; 
v___x_411_ = lean_obj_once(&l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7, &l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7_once, _init_l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7);
v___y_403_ = v___x_411_;
goto v___jp_402_;
}
else
{
lean_object* v___x_412_; 
v___x_412_ = lean_obj_once(&l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8, &l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8_once, _init_l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8);
v___y_403_ = v___x_412_;
goto v___jp_402_;
}
}
case 1:
{
lean_object* v_length_413_; lean_object* v___y_415_; lean_object* v___x_424_; uint8_t v___x_425_; 
v_length_413_ = lean_ctor_get(v_x_400_, 0);
lean_inc(v_length_413_);
lean_dec_ref_known(v_x_400_, 1);
v___x_424_ = lean_unsigned_to_nat(1024u);
v___x_425_ = lean_nat_dec_le(v___x_424_, v_prec_401_);
if (v___x_425_ == 0)
{
lean_object* v___x_426_; 
v___x_426_ = lean_obj_once(&l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7, &l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7_once, _init_l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7);
v___y_415_ = v___x_426_;
goto v___jp_414_;
}
else
{
lean_object* v___x_427_; 
v___x_427_ = lean_obj_once(&l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8, &l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8_once, _init_l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8);
v___y_415_ = v___x_427_;
goto v___jp_414_;
}
v___jp_414_:
{
lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; uint8_t v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; 
v___x_416_ = ((lean_object*)(l_Std_Http_Protocol_H1_Writer_instReprFraming_repr___closed__4));
v___x_417_ = lean_unsigned_to_nat(1024u);
v___x_418_ = l_Std_Http_Body_instReprLength_repr(v_length_413_, v___x_417_);
v___x_419_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_419_, 0, v___x_416_);
lean_ctor_set(v___x_419_, 1, v___x_418_);
lean_inc(v___y_415_);
v___x_420_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_420_, 0, v___y_415_);
lean_ctor_set(v___x_420_, 1, v___x_419_);
v___x_421_ = 0;
v___x_422_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_422_, 0, v___x_420_);
lean_ctor_set_uint8(v___x_422_, sizeof(void*)*1, v___x_421_);
v___x_423_ = l_Repr_addAppParen(v___x_422_, v_prec_401_);
return v___x_423_;
}
}
case 2:
{
lean_object* v_length_428_; lean_object* v___y_430_; lean_object* v___x_439_; uint8_t v___x_440_; 
v_length_428_ = lean_ctor_get(v_x_400_, 0);
lean_inc(v_length_428_);
lean_dec_ref_known(v_x_400_, 1);
v___x_439_ = lean_unsigned_to_nat(1024u);
v___x_440_ = lean_nat_dec_le(v___x_439_, v_prec_401_);
if (v___x_440_ == 0)
{
lean_object* v___x_441_; 
v___x_441_ = lean_obj_once(&l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7, &l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7_once, _init_l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__7);
v___y_430_ = v___x_441_;
goto v___jp_429_;
}
else
{
lean_object* v___x_442_; 
v___x_442_ = lean_obj_once(&l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8, &l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8_once, _init_l_Std_Http_Protocol_H1_Writer_instReprBodyState_repr___closed__8);
v___y_430_ = v___x_442_;
goto v___jp_429_;
}
v___jp_429_:
{
lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; uint8_t v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; 
v___x_431_ = ((lean_object*)(l_Std_Http_Protocol_H1_Writer_instReprFraming_repr___closed__7));
v___x_432_ = lean_unsigned_to_nat(1024u);
v___x_433_ = l_Option_repr___at___00Std_Http_Protocol_H1_Writer_instReprFraming_repr_spec__0(v_length_428_, v___x_432_);
v___x_434_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_434_, 0, v___x_431_);
lean_ctor_set(v___x_434_, 1, v___x_433_);
lean_inc(v___y_430_);
v___x_435_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_435_, 0, v___y_430_);
lean_ctor_set(v___x_435_, 1, v___x_434_);
v___x_436_ = 0;
v___x_437_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_437_, 0, v___x_435_);
lean_ctor_set_uint8(v___x_437_, sizeof(void*)*1, v___x_436_);
v___x_438_ = l_Repr_addAppParen(v___x_437_, v_prec_401_);
return v___x_438_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_402_:
{
lean_object* v___x_404_; lean_object* v___x_405_; uint8_t v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; 
v___x_404_ = ((lean_object*)(l_Std_Http_Protocol_H1_Writer_instReprFraming_repr___closed__1));
lean_inc(v___y_403_);
v___x_405_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_405_, 0, v___y_403_);
lean_ctor_set(v___x_405_, 1, v___x_404_);
v___x_406_ = 0;
v___x_407_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_407_, 0, v___x_405_);
lean_ctor_set_uint8(v___x_407_, sizeof(void*)*1, v___x_406_);
v___x_408_ = l_Repr_addAppParen(v___x_407_, v_prec_401_);
return v___x_408_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_instReprFraming_repr___boxed(lean_object* v_x_443_, lean_object* v_prec_444_){
_start:
{
lean_object* v_res_445_; 
v_res_445_ = l_Std_Http_Protocol_H1_Writer_instReprFraming_repr(v_x_443_, v_prec_444_);
lean_dec(v_prec_444_);
return v_res_445_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Std_Http_Protocol_H1_Writer_instBEqFraming_beq_spec__0(lean_object* v_x_448_, lean_object* v_x_449_){
_start:
{
if (!lean_is_scalar(v_x_448_))
{
if (!lean_is_scalar(v_x_449_))
{
lean_object* v_val_453_; lean_object* v_val_454_; uint8_t v___x_455_; 
v_val_453_ = lean_ctor_get(v_x_448_, 0);
v_val_454_ = lean_ctor_get(v_x_449_, 0);
v___x_455_ = l_Std_Http_Body_instBEqLength_beq(v_val_453_, v_val_454_);
return v___x_455_;
}
else
{
uint8_t v___x_452_; 
v___x_452_ = 0;
return v___x_452_;
}
}
else
{
if (!lean_is_scalar(v_x_449_))
{
uint8_t v___x_451_; 
v___x_451_ = 0;
return v___x_451_;
}
else
{
uint8_t v___x_450_; 
v___x_450_ = 1;
return v___x_450_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Std_Http_Protocol_H1_Writer_instBEqFraming_beq_spec__0___boxed(lean_object* v_x_456_, lean_object* v_x_457_){
_start:
{
uint8_t v_res_458_; lean_object* v_r_459_; 
v_res_458_ = l_instBEqOption_beq___at___00Std_Http_Protocol_H1_Writer_instBEqFraming_beq_spec__0(v_x_456_, v_x_457_);
lean_dec(v_x_457_);
lean_dec(v_x_456_);
v_r_459_ = lean_box(v_res_458_);
return v_r_459_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Writer_instBEqFraming_beq(lean_object* v_x_460_, lean_object* v_x_461_){
_start:
{
switch(lean_obj_tag(v_x_460_))
{
case 0:
{
if (lean_obj_tag(v_x_461_) == 0)
{
uint8_t v___x_462_; 
v___x_462_ = 1;
return v___x_462_;
}
else
{
uint8_t v___x_463_; 
v___x_463_ = 0;
return v___x_463_;
}
}
case 1:
{
if (lean_obj_tag(v_x_461_) == 1)
{
lean_object* v_length_464_; lean_object* v_length_465_; uint8_t v___x_466_; 
v_length_464_ = lean_ctor_get(v_x_460_, 0);
v_length_465_ = lean_ctor_get(v_x_461_, 0);
v___x_466_ = l_Std_Http_Body_instBEqLength_beq(v_length_464_, v_length_465_);
return v___x_466_;
}
else
{
uint8_t v___x_467_; 
v___x_467_ = 0;
return v___x_467_;
}
}
case 2:
{
if (lean_obj_tag(v_x_461_) == 2)
{
lean_object* v_length_468_; lean_object* v_length_469_; uint8_t v___x_470_; 
v_length_468_ = lean_ctor_get(v_x_460_, 0);
v_length_469_ = lean_ctor_get(v_x_461_, 0);
v___x_470_ = l_instBEqOption_beq___at___00Std_Http_Protocol_H1_Writer_instBEqFraming_beq_spec__0(v_length_468_, v_length_469_);
return v___x_470_;
}
else
{
uint8_t v___x_471_; 
v___x_471_ = 0;
return v___x_471_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_instBEqFraming_beq___boxed(lean_object* v_x_472_, lean_object* v_x_473_){
_start:
{
uint8_t v_res_474_; lean_object* v_r_475_; 
v_res_474_ = l_Std_Http_Protocol_H1_Writer_instBEqFraming_beq(v_x_472_, v_x_473_);
lean_dec(v_x_473_);
lean_dec(v_x_472_);
v_r_475_ = lean_box(v_res_474_);
return v_r_475_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_knownSize(lean_object* v_writer_478_){
_start:
{
lean_object* v_framing_479_; 
v_framing_479_ = lean_ctor_get(v_writer_478_, 1);
lean_inc(v_framing_479_);
lean_dec_ref(v_writer_478_);
switch(lean_obj_tag(v_framing_479_))
{
case 0:
{
lean_object* v___x_480_; 
v___x_480_ = lean_box(0);
return v___x_480_;
}
case 1:
{
lean_object* v_length_481_; lean_object* v___x_483_; uint8_t v_isShared_484_; uint8_t v_isSharedCheck_488_; 
v_length_481_ = lean_ctor_get(v_framing_479_, 0);
v_isSharedCheck_488_ = !lean_is_exclusive(v_framing_479_);
if (v_isSharedCheck_488_ == 0)
{
v___x_483_ = v_framing_479_;
v_isShared_484_ = v_isSharedCheck_488_;
goto v_resetjp_482_;
}
else
{
lean_inc(v_length_481_);
lean_dec(v_framing_479_);
v___x_483_ = lean_box(0);
v_isShared_484_ = v_isSharedCheck_488_;
goto v_resetjp_482_;
}
v_resetjp_482_:
{
lean_object* v___x_486_; 
if (v_isShared_484_ == 0)
{
v___x_486_ = v___x_483_;
goto v_reusejp_485_;
}
else
{
lean_object* v_reuseFailAlloc_487_; 
v_reuseFailAlloc_487_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_487_, 0, v_length_481_);
v___x_486_ = v_reuseFailAlloc_487_;
goto v_reusejp_485_;
}
v_reusejp_485_:
{
return v___x_486_;
}
}
}
case 2:
{
lean_object* v_length_489_; 
v_length_489_ = lean_ctor_get(v_framing_479_, 0);
lean_inc(v_length_489_);
lean_dec_ref_known(v_framing_479_, 1);
return v_length_489_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Writer_omitBody(lean_object* v_writer_490_){
_start:
{
lean_object* v_framing_491_; 
v_framing_491_ = lean_ctor_get(v_writer_490_, 1);
if (lean_obj_tag(v_framing_491_) == 2)
{
uint8_t v___x_492_; 
v___x_492_ = 1;
return v___x_492_;
}
else
{
uint8_t v___x_493_; 
v___x_493_ = 0;
return v___x_493_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_omitBody___boxed(lean_object* v_writer_494_){
_start:
{
uint8_t v_res_495_; lean_object* v_r_496_; 
v_res_495_ = l_Std_Http_Protocol_H1_Writer_omitBody(v_writer_494_);
lean_dec_ref(v_writer_494_);
v_r_496_ = lean_box(v_res_495_);
return v_r_496_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Writer_sentMessage(lean_object* v_writer_497_){
_start:
{
lean_object* v_state_498_; 
v_state_498_ = lean_ctor_get(v_writer_497_, 0);
switch(lean_obj_tag(v_state_498_))
{
case 0:
{
uint8_t v___x_499_; 
v___x_499_ = 0;
return v___x_499_;
}
case 1:
{
uint8_t v___x_500_; 
v___x_500_ = 0;
return v___x_500_;
}
default: 
{
uint8_t v___x_501_; 
v___x_501_ = 1;
return v___x_501_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_sentMessage___boxed(lean_object* v_writer_502_){
_start:
{
uint8_t v_res_503_; lean_object* v_r_504_; 
v_res_503_ = l_Std_Http_Protocol_H1_Writer_sentMessage(v_writer_502_);
lean_dec_ref(v_writer_502_);
v_r_504_ = lean_box(v_res_503_);
return v_r_504_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Writer_noMoreUserData(lean_object* v_writer_505_){
_start:
{
uint8_t v_userClosedBody_506_; 
v_userClosedBody_506_ = lean_ctor_get_uint8(v_writer_505_, sizeof(void*)*5);
if (v_userClosedBody_506_ == 0)
{
lean_object* v_state_507_; 
v_state_507_ = lean_ctor_get(v_writer_505_, 0);
switch(lean_obj_tag(v_state_507_))
{
case 5:
{
uint8_t v___x_508_; 
v___x_508_ = 1;
return v___x_508_;
}
case 4:
{
uint8_t v___x_509_; 
v___x_509_ = 1;
return v___x_509_;
}
default: 
{
return v_userClosedBody_506_;
}
}
}
else
{
return v_userClosedBody_506_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_noMoreUserData___boxed(lean_object* v_writer_510_){
_start:
{
uint8_t v_res_511_; lean_object* v_r_512_; 
v_res_511_ = l_Std_Http_Protocol_H1_Writer_noMoreUserData(v_writer_510_);
lean_dec_ref(v_writer_510_);
v_r_512_ = lean_box(v_res_511_);
return v_r_512_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Writer_writeChunkedBody_spec__0(lean_object* v_as_513_, size_t v_i_514_, size_t v_stop_515_, lean_object* v_b_516_){
_start:
{
lean_object* v___y_518_; uint8_t v___x_522_; 
v___x_522_ = lean_usize_dec_eq(v_i_514_, v_stop_515_);
if (v___x_522_ == 0)
{
lean_object* v___x_523_; lean_object* v_data_524_; uint8_t v___x_525_; 
v___x_523_ = lean_array_uget_borrowed(v_as_513_, v_i_514_);
v_data_524_ = lean_ctor_get(v___x_523_, 0);
v___x_525_ = l_ByteArray_isEmpty(v_data_524_);
if (v___x_525_ == 0)
{
lean_object* v___x_526_; 
lean_inc(v___x_523_);
v___x_526_ = l_Std_Http_Internal_ChunkedBuffer_pushChunk(v_b_516_, v___x_523_);
v___y_518_ = v___x_526_;
goto v___jp_517_;
}
else
{
v___y_518_ = v_b_516_;
goto v___jp_517_;
}
}
else
{
return v_b_516_;
}
v___jp_517_:
{
size_t v___x_519_; size_t v___x_520_; 
v___x_519_ = ((size_t)1ULL);
v___x_520_ = lean_usize_add(v_i_514_, v___x_519_);
v_i_514_ = v___x_520_;
v_b_516_ = v___y_518_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Writer_writeChunkedBody_spec__0___boxed(lean_object* v_as_527_, lean_object* v_i_528_, lean_object* v_stop_529_, lean_object* v_b_530_){
_start:
{
size_t v_i_boxed_531_; size_t v_stop_boxed_532_; lean_object* v_res_533_; 
v_i_boxed_531_ = lean_unbox_usize(v_i_528_);
lean_dec(v_i_528_);
v_stop_boxed_532_ = lean_unbox_usize(v_stop_529_);
lean_dec(v_stop_529_);
v_res_533_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Writer_writeChunkedBody_spec__0(v_as_527_, v_i_boxed_531_, v_stop_boxed_532_, v_b_530_);
lean_dec_ref(v_as_527_);
return v_res_533_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_writeChunkedBody(lean_object* v_writer_536_){
_start:
{
lean_object* v_state_537_; lean_object* v_framing_538_; lean_object* v_userData_539_; uint8_t v_userClosedBody_540_; lean_object* v_outputData_541_; lean_object* v___x_543_; uint8_t v_isShared_544_; uint8_t v_isSharedCheck_557_; 
v_state_537_ = lean_ctor_get(v_writer_536_, 0);
v_framing_538_ = lean_ctor_get(v_writer_536_, 1);
v_userData_539_ = lean_ctor_get(v_writer_536_, 2);
v_userClosedBody_540_ = lean_ctor_get_uint8(v_writer_536_, sizeof(void*)*5);
v_outputData_541_ = lean_ctor_get(v_writer_536_, 4);
v_isSharedCheck_557_ = !lean_is_exclusive(v_writer_536_);
if (v_isSharedCheck_557_ == 0)
{
lean_object* v_unused_558_; 
v_unused_558_ = lean_ctor_get(v_writer_536_, 3);
lean_dec(v_unused_558_);
v___x_543_ = v_writer_536_;
v_isShared_544_ = v_isSharedCheck_557_;
goto v_resetjp_542_;
}
else
{
lean_inc(v_outputData_541_);
lean_inc(v_userData_539_);
lean_inc(v_framing_538_);
lean_inc(v_state_537_);
lean_dec(v_writer_536_);
v___x_543_ = lean_box(0);
v_isShared_544_ = v_isSharedCheck_557_;
goto v_resetjp_542_;
}
v_resetjp_542_:
{
lean_object* v___x_545_; lean_object* v___y_547_; lean_object* v___x_552_; uint8_t v___x_553_; 
v___x_545_ = lean_unsigned_to_nat(0u);
v___x_552_ = lean_array_get_size(v_userData_539_);
v___x_553_ = lean_nat_dec_lt(v___x_545_, v___x_552_);
if (v___x_553_ == 0)
{
lean_dec_ref(v_userData_539_);
v___y_547_ = v_outputData_541_;
goto v___jp_546_;
}
else
{
size_t v___x_554_; size_t v___x_555_; lean_object* v___x_556_; 
v___x_554_ = ((size_t)0ULL);
v___x_555_ = lean_usize_of_nat(v___x_552_);
v___x_556_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Writer_writeChunkedBody_spec__0(v_userData_539_, v___x_554_, v___x_555_, v_outputData_541_);
lean_dec_ref(v_userData_539_);
v___y_547_ = v___x_556_;
goto v___jp_546_;
}
v___jp_546_:
{
lean_object* v___x_548_; lean_object* v___x_550_; 
v___x_548_ = ((lean_object*)(l_Std_Http_Protocol_H1_Writer_writeChunkedBody___closed__0));
if (v_isShared_544_ == 0)
{
lean_ctor_set(v___x_543_, 4, v___y_547_);
lean_ctor_set(v___x_543_, 3, v___x_545_);
lean_ctor_set(v___x_543_, 2, v___x_548_);
v___x_550_ = v___x_543_;
goto v_reusejp_549_;
}
else
{
lean_object* v_reuseFailAlloc_551_; 
v_reuseFailAlloc_551_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_551_, 0, v_state_537_);
lean_ctor_set(v_reuseFailAlloc_551_, 1, v_framing_538_);
lean_ctor_set(v_reuseFailAlloc_551_, 2, v___x_548_);
lean_ctor_set(v_reuseFailAlloc_551_, 3, v___x_545_);
lean_ctor_set(v_reuseFailAlloc_551_, 4, v___y_547_);
lean_ctor_set_uint8(v_reuseFailAlloc_551_, sizeof(void*)*5, v_userClosedBody_540_);
v___x_550_ = v_reuseFailAlloc_551_;
goto v_reusejp_549_;
}
v_reusejp_549_:
{
return v___x_550_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Writer_writeRawBody_spec__0(lean_object* v_as_559_, size_t v_i_560_, size_t v_stop_561_, lean_object* v_b_562_){
_start:
{
lean_object* v___y_564_; uint8_t v___x_568_; 
v___x_568_ = lean_usize_dec_eq(v_i_560_, v_stop_561_);
if (v___x_568_ == 0)
{
lean_object* v___x_569_; lean_object* v_data_570_; uint8_t v___x_571_; 
v___x_569_ = lean_array_uget_borrowed(v_as_559_, v_i_560_);
v_data_570_ = lean_ctor_get(v___x_569_, 0);
v___x_571_ = l_ByteArray_isEmpty(v_data_570_);
if (v___x_571_ == 0)
{
lean_object* v_data_572_; lean_object* v_size_573_; lean_object* v___x_575_; uint8_t v_isShared_576_; uint8_t v_isSharedCheck_583_; 
v_data_572_ = lean_ctor_get(v_b_562_, 0);
v_size_573_ = lean_ctor_get(v_b_562_, 1);
v_isSharedCheck_583_ = !lean_is_exclusive(v_b_562_);
if (v_isSharedCheck_583_ == 0)
{
v___x_575_ = v_b_562_;
v_isShared_576_ = v_isSharedCheck_583_;
goto v_resetjp_574_;
}
else
{
lean_inc(v_size_573_);
lean_inc(v_data_572_);
lean_dec(v_b_562_);
v___x_575_ = lean_box(0);
v_isShared_576_ = v_isSharedCheck_583_;
goto v_resetjp_574_;
}
v_resetjp_574_:
{
lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_581_; 
lean_inc_ref(v_data_570_);
v___x_577_ = lean_array_push(v_data_572_, v_data_570_);
v___x_578_ = lean_byte_array_size(v_data_570_);
v___x_579_ = lean_nat_add(v_size_573_, v___x_578_);
lean_dec(v_size_573_);
if (v_isShared_576_ == 0)
{
lean_ctor_set(v___x_575_, 1, v___x_579_);
lean_ctor_set(v___x_575_, 0, v___x_577_);
v___x_581_ = v___x_575_;
goto v_reusejp_580_;
}
else
{
lean_object* v_reuseFailAlloc_582_; 
v_reuseFailAlloc_582_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_582_, 0, v___x_577_);
lean_ctor_set(v_reuseFailAlloc_582_, 1, v___x_579_);
v___x_581_ = v_reuseFailAlloc_582_;
goto v_reusejp_580_;
}
v_reusejp_580_:
{
v___y_564_ = v___x_581_;
goto v___jp_563_;
}
}
}
else
{
v___y_564_ = v_b_562_;
goto v___jp_563_;
}
}
else
{
return v_b_562_;
}
v___jp_563_:
{
size_t v___x_565_; size_t v___x_566_; 
v___x_565_ = ((size_t)1ULL);
v___x_566_ = lean_usize_add(v_i_560_, v___x_565_);
v_i_560_ = v___x_566_;
v_b_562_ = v___y_564_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Writer_writeRawBody_spec__0___boxed(lean_object* v_as_584_, lean_object* v_i_585_, lean_object* v_stop_586_, lean_object* v_b_587_){
_start:
{
size_t v_i_boxed_588_; size_t v_stop_boxed_589_; lean_object* v_res_590_; 
v_i_boxed_588_ = lean_unbox_usize(v_i_585_);
lean_dec(v_i_585_);
v_stop_boxed_589_ = lean_unbox_usize(v_stop_586_);
lean_dec(v_stop_586_);
v_res_590_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Writer_writeRawBody_spec__0(v_as_584_, v_i_boxed_588_, v_stop_boxed_589_, v_b_587_);
lean_dec_ref(v_as_584_);
return v_res_590_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Writer_writeRawBody(lean_object* v_writer_591_){
_start:
{
lean_object* v_state_592_; lean_object* v_framing_593_; lean_object* v_userData_594_; uint8_t v_userClosedBody_595_; lean_object* v_outputData_596_; lean_object* v___x_598_; uint8_t v_isShared_599_; uint8_t v_isSharedCheck_613_; 
v_state_592_ = lean_ctor_get(v_writer_591_, 0);
v_framing_593_ = lean_ctor_get(v_writer_591_, 1);
v_userData_594_ = lean_ctor_get(v_writer_591_, 2);
v_userClosedBody_595_ = lean_ctor_get_uint8(v_writer_591_, sizeof(void*)*5);
v_outputData_596_ = lean_ctor_get(v_writer_591_, 4);
v_isSharedCheck_613_ = !lean_is_exclusive(v_writer_591_);
if (v_isSharedCheck_613_ == 0)
{
lean_object* v_unused_614_; 
v_unused_614_ = lean_ctor_get(v_writer_591_, 3);
lean_dec(v_unused_614_);
v___x_598_ = v_writer_591_;
v_isShared_599_ = v_isSharedCheck_613_;
goto v_resetjp_597_;
}
else
{
lean_inc(v_outputData_596_);
lean_inc(v_userData_594_);
lean_inc(v_framing_593_);
lean_inc(v_state_592_);
lean_dec(v_writer_591_);
v___x_598_ = lean_box(0);
v_isShared_599_ = v_isSharedCheck_613_;
goto v_resetjp_597_;
}
v_resetjp_597_:
{
lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; uint8_t v___x_603_; 
v___x_600_ = lean_unsigned_to_nat(0u);
v___x_601_ = ((lean_object*)(l_Std_Http_Protocol_H1_Writer_writeChunkedBody___closed__0));
v___x_602_ = lean_array_get_size(v_userData_594_);
v___x_603_ = lean_nat_dec_lt(v___x_600_, v___x_602_);
if (v___x_603_ == 0)
{
lean_object* v___x_605_; 
lean_dec_ref(v_userData_594_);
if (v_isShared_599_ == 0)
{
lean_ctor_set(v___x_598_, 3, v___x_600_);
lean_ctor_set(v___x_598_, 2, v___x_601_);
v___x_605_ = v___x_598_;
goto v_reusejp_604_;
}
else
{
lean_object* v_reuseFailAlloc_606_; 
v_reuseFailAlloc_606_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_606_, 0, v_state_592_);
lean_ctor_set(v_reuseFailAlloc_606_, 1, v_framing_593_);
lean_ctor_set(v_reuseFailAlloc_606_, 2, v___x_601_);
lean_ctor_set(v_reuseFailAlloc_606_, 3, v___x_600_);
lean_ctor_set(v_reuseFailAlloc_606_, 4, v_outputData_596_);
lean_ctor_set_uint8(v_reuseFailAlloc_606_, sizeof(void*)*5, v_userClosedBody_595_);
v___x_605_ = v_reuseFailAlloc_606_;
goto v_reusejp_604_;
}
v_reusejp_604_:
{
return v___x_605_;
}
}
else
{
size_t v___x_607_; size_t v___x_608_; lean_object* v___x_609_; lean_object* v___x_611_; 
v___x_607_ = ((size_t)0ULL);
v___x_608_ = lean_usize_of_nat(v___x_602_);
v___x_609_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Std_Http_Protocol_H1_Writer_writeRawBody_spec__0(v_userData_594_, v___x_607_, v___x_608_, v_outputData_596_);
lean_dec_ref(v_userData_594_);
if (v_isShared_599_ == 0)
{
lean_ctor_set(v___x_598_, 4, v___x_609_);
lean_ctor_set(v___x_598_, 3, v___x_600_);
lean_ctor_set(v___x_598_, 2, v___x_601_);
v___x_611_ = v___x_598_;
goto v_reusejp_610_;
}
else
{
lean_object* v_reuseFailAlloc_612_; 
v_reuseFailAlloc_612_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_612_, 0, v_state_592_);
lean_ctor_set(v_reuseFailAlloc_612_, 1, v_framing_593_);
lean_ctor_set(v_reuseFailAlloc_612_, 2, v___x_601_);
lean_ctor_set(v_reuseFailAlloc_612_, 3, v___x_600_);
lean_ctor_set(v_reuseFailAlloc_612_, 4, v___x_609_);
lean_ctor_set_uint8(v_reuseFailAlloc_612_, sizeof(void*)*5, v_userClosedBody_595_);
v___x_611_ = v_reuseFailAlloc_612_;
goto v_reusejp_610_;
}
v_reusejp_610_:
{
return v___x_611_;
}
}
}
}
}
lean_object* runtime_initialize_Std_Http_Data(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Internal(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Http_Protocol_H1_Writer(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Http_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Internal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Std_Http_Protocol_H1_Writer_instInhabitedState_default = _init_l_Std_Http_Protocol_H1_Writer_instInhabitedState_default();
lean_mark_persistent(l_Std_Http_Protocol_H1_Writer_instInhabitedState_default);
l_Std_Http_Protocol_H1_Writer_instInhabitedState = _init_l_Std_Http_Protocol_H1_Writer_instInhabitedState();
lean_mark_persistent(l_Std_Http_Protocol_H1_Writer_instInhabitedState);
l_Std_Http_Protocol_H1_Writer_instInhabitedFraming_default = _init_l_Std_Http_Protocol_H1_Writer_instInhabitedFraming_default();
lean_mark_persistent(l_Std_Http_Protocol_H1_Writer_instInhabitedFraming_default);
l_Std_Http_Protocol_H1_Writer_instInhabitedFraming = _init_l_Std_Http_Protocol_H1_Writer_instInhabitedFraming();
lean_mark_persistent(l_Std_Http_Protocol_H1_Writer_instInhabitedFraming);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Http_Protocol_H1_Writer(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Http_Data(uint8_t builtin);
lean_object* initialize_Std_Http_Internal(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Http_Protocol_H1_Writer(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Http_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Internal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Protocol_H1_Writer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Http_Protocol_H1_Writer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Http_Protocol_H1_Writer(builtin);
}
#ifdef __cplusplus
}
#endif
