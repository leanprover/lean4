// Lean compiler output
// Module: Std.Http.Server.Driver
// Imports: public import Std.Http.Protocol.H1 public import Std.Http.Server.Config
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
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_byte_array_size(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Std_Time_TimeZone_ZoneRules_fixedOffsetZone(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_Time_TimeZone_ZoneRules_timezoneAt(lean_object*, lean_object*);
lean_object* lean_int_mul(lean_object*, lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
lean_object* l_Std_Time_Duration_ofNanoseconds(lean_object*);
lean_object* l_Std_Time_PlainDateTime_ofWallTime(lean_object*);
lean_object* lean_mk_thunk(lean_object*);
lean_object* l_Std_Time_DateTime_toHTTPDateString(lean_object*);
lean_object* l_Std_Http_Header_Value_ofString_x21(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Std_Http_Protocol_H1_Machine_step(uint8_t, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Std_Http_Method_isSafe(uint8_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Std_Http_Protocol_H1_Message_Head_getSize(uint8_t, lean_object*, uint8_t);
lean_object* l_Int_toNat(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Std_Http_Protocol_H1_Machine_canContinue(uint8_t, lean_object*, lean_object*);
lean_object* l_Std_Http_Protocol_H1_Machine_closeWithError(lean_object*, lean_object*);
lean_object* l_Std_Http_Protocol_H1_Input_append(lean_object*, lean_object*);
lean_object* l_Std_Http_Protocol_H1_Machine_sendResponse(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Std_Http_Protocol_H1_0__Std_Http_Protocol_H1_Machine_pullNextChunk(uint8_t, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Rat_ofInt(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Timer_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Timer_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Timer_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Timer_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Timer_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Timer_keepAlive_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Timer_keepAlive_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Timer_header_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Timer_header_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Timer_request_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Timer_request_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_resume_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_resume_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_received_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_received_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_written_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_written_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_responded_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_responded_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_handlerFailed_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_handlerFailed_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_pulled_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_pulled_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_pullFailed_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_pullFailed_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_bodyInterest_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_bodyInterest_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_continueDecided_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_continueDecided_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_cancelled_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_cancelled_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_failed_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_failed_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_write_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_write_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_awaitWritten_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_awaitWritten_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_flush_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_flush_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_startHandler_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_startHandler_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_askContinue_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_askContinue_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_setBodySize_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_setBodySize_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_offerBody_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_offerBody_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_endBody_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_endBody_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_nextExchange_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_nextExchange_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_closeResponse_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_closeResponse_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_releaseHandler_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_releaseHandler_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_report_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_report_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_close_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_close_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Stage_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Stage_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Stage_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Stage_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Stage_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Stage_running_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Stage_running_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Stage_writing_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Stage_writing_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Stage_asking_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Stage_asking_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Stage_polling_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Stage_polling_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Stage_flushing_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Stage_flushing_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Stage_closed_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Stage_closed_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Server_Driver_State_waits(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_State_waits___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Server_Driver_State_asksContinue(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_State_asksContinue___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Server_Driver_State_isClosed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_State_isClosed___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Server_Driver_State_readsBodyState(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_State_readsBodyState___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_init(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_headerDeadline(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_headerDeadline___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Arm_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Arm_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Arm_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Arm_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Arm_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Arm_until_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Arm_until_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Arm_within_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Arm_within_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Arm_afterWrites_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Arm_afterWrites_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_sources(lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_sources___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Server_Driver_writesBody(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_writesBody___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Server_Driver_peerMayStillSend(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_peerMayStillSend___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_needsWrittenOutput(lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_needsWrittenOutput___boxed(lean_object*);
static const lean_string_object l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_finish___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 59, .m_capacity = 59, .m_length = 58, .m_data = "the connection closed before the request body was complete"};
static const lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_finish___closed__0 = (const lean_object*)&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_finish___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_finish___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 7}, .m_objs = {((lean_object*)&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_finish___closed__0_value)}};
static const lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_finish___closed__1 = (const lean_object*)&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_finish___closed__1_value;
static const lean_array_object l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_finish___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 246}, .m_size = 4, .m_capacity = 4, .m_data = {((lean_object*)&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_finish___closed__1_value),((lean_object*)(((size_t)(9) << 1) | 1)),((lean_object*)(((size_t)(10) << 1) | 1)),((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_finish___closed__2 = (const lean_object*)&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_finish___closed__2_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_finish(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_abortWith(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_endPass(lean_object*, lean_object*);
static const lean_string_object l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "the request body is incomplete: "};
static const lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__0 = (const lean_object*)&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__0_value;
static const lean_string_object l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Invalid status line"};
static const lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__1 = (const lean_object*)&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__1_value;
static const lean_string_object l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Invalid header"};
static const lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__2 = (const lean_object*)&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__2_value;
static const lean_string_object l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Timeout"};
static const lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__3 = (const lean_object*)&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__3_value;
static const lean_string_object l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Entity too large"};
static const lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__4 = (const lean_object*)&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__4_value;
static const lean_string_object l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "URI too long"};
static const lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__5 = (const lean_object*)&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__5_value;
static const lean_string_object l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Unsupported version"};
static const lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__6 = (const lean_object*)&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__6_value;
static const lean_string_object l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Unsupported transfer coding"};
static const lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__7 = (const lean_object*)&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__7_value;
static const lean_string_object l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unsupported method"};
static const lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__8 = (const lean_object*)&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__8_value;
static const lean_string_object l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Invalid chunk"};
static const lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__9 = (const lean_object*)&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__9_value;
static const lean_string_object l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Connection closed"};
static const lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__10 = (const lean_object*)&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__10_value;
static const lean_string_object l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Bad message"};
static const lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__11 = (const lean_object*)&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__11_value;
static const lean_string_object l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "Too many headers"};
static const lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__12 = (const lean_object*)&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__12_value;
static const lean_string_object l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "Headers too large"};
static const lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__13 = (const lean_object*)&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__13_value;
static const lean_string_object l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Other error: "};
static const lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__14 = (const lean_object*)&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__14_value;
static const lean_string_object l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 62, .m_capacity = 62, .m_length = 61, .m_data = "the request body was discarded after the response was written"};
static const lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__15 = (const lean_object*)&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__15_value;
static const lean_ctor_object l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 7}, .m_objs = {((lean_object*)&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__15_value)}};
static const lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__16 = (const lean_object*)&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__16_value;
static const lean_array_object l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 246}, .m_size = 3, .m_capacity = 3, .m_data = {((lean_object*)&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__16_value),((lean_object*)(((size_t)(9) << 1) | 1)),((lean_object*)(((size_t)(8) << 1) | 1))}};
static const lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__17 = (const lean_object*)&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__17_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass_spec__0(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0 = (const lean_object*)&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass(lean_object*);
static const lean_string_object l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_timeOut___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "request header timeout"};
static const lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_timeOut___closed__0 = (const lean_object*)&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_timeOut___closed__0_value;
static const lean_string_object l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_timeOut___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "request timeout"};
static const lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_timeOut___closed__1 = (const lean_object*)&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_timeOut___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_timeOut(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)(((size_t)(9) << 1) | 1))}};
static const lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond___closed__0 = (const lean_object*)&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond___closed__0_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_apply___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 2}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_apply___closed__0 = (const lean_object*)&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_apply___closed__0_value;
static const lean_ctor_object l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_apply___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_apply___closed__1 = (const lean_object*)&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_apply___closed__1_value;
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_apply(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_apply___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Int_cast___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate_spec__3(lean_object*);
static lean_once_cell_t l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___lam__0___closed__0;
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__0;
static const lean_string_object l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "UTC"};
static const lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__1 = (const lean_object*)&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__1_value;
static const lean_ctor_object l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__1_value)}};
static const lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__2 = (const lean_object*)&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__2_value;
static lean_once_cell_t l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__3;
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_step(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_step___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Timer_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Timer_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Std_Http_Server_Driver_Timer_ctorIdx___impl(v_x_3_);
lean_dec(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Timer_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
if (lean_obj_tag(v_t_5_) == 0)
{
return v_k_6_;
}
else
{
lean_object* v_deadline_7_; lean_object* v___x_8_; 
v_deadline_7_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_deadline_7_);
lean_dec(v_t_5_);
v___x_8_ = lean_apply_1(v_k_6_, v_deadline_7_);
return v___x_8_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Timer_ctorElim(lean_object* v_motive_9_, lean_object* v_ctorIdx_10_, lean_object* v_t_11_, lean_object* v_h_12_, lean_object* v_k_13_){
_start:
{
lean_object* v___x_14_; 
v___x_14_ = l_Std_Http_Server_Driver_Timer_ctorElim___redArg(v_t_11_, v_k_13_);
return v___x_14_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Timer_ctorElim___boxed(lean_object* v_motive_15_, lean_object* v_ctorIdx_16_, lean_object* v_t_17_, lean_object* v_h_18_, lean_object* v_k_19_){
_start:
{
lean_object* v_res_20_; 
v_res_20_ = l_Std_Http_Server_Driver_Timer_ctorElim(v_motive_15_, v_ctorIdx_16_, v_t_17_, v_h_18_, v_k_19_);
lean_dec(v_ctorIdx_16_);
return v_res_20_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Timer_keepAlive_elim___redArg(lean_object* v_t_21_, lean_object* v_keepAlive_22_){
_start:
{
lean_object* v___x_23_; 
v___x_23_ = l_Std_Http_Server_Driver_Timer_ctorElim___redArg(v_t_21_, v_keepAlive_22_);
return v___x_23_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Timer_keepAlive_elim(lean_object* v_motive_24_, lean_object* v_t_25_, lean_object* v_h_26_, lean_object* v_keepAlive_27_){
_start:
{
lean_object* v___x_28_; 
v___x_28_ = l_Std_Http_Server_Driver_Timer_ctorElim___redArg(v_t_25_, v_keepAlive_27_);
return v___x_28_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Timer_header_elim___redArg(lean_object* v_t_29_, lean_object* v_header_30_){
_start:
{
lean_object* v___x_31_; 
v___x_31_ = l_Std_Http_Server_Driver_Timer_ctorElim___redArg(v_t_29_, v_header_30_);
return v___x_31_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Timer_header_elim(lean_object* v_motive_32_, lean_object* v_t_33_, lean_object* v_h_34_, lean_object* v_header_35_){
_start:
{
lean_object* v___x_36_; 
v___x_36_ = l_Std_Http_Server_Driver_Timer_ctorElim___redArg(v_t_33_, v_header_35_);
return v___x_36_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Timer_request_elim___redArg(lean_object* v_t_37_, lean_object* v_request_38_){
_start:
{
lean_object* v___x_39_; 
v___x_39_ = l_Std_Http_Server_Driver_Timer_ctorElim___redArg(v_t_37_, v_request_38_);
return v___x_39_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Timer_request_elim(lean_object* v_motive_40_, lean_object* v_t_41_, lean_object* v_h_42_, lean_object* v_request_43_){
_start:
{
lean_object* v___x_44_; 
v___x_44_ = l_Std_Http_Server_Driver_Timer_ctorElim___redArg(v_t_41_, v_request_43_);
return v___x_44_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_ctorIdx___impl(lean_object* v_x_45_){
_start:
{
lean_object* v___x_46_; 
v___x_46_ = lean_obj_tag_nat(v_x_45_);
return v___x_46_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_ctorIdx___impl___boxed(lean_object* v_x_47_){
_start:
{
lean_object* v_res_48_; 
v_res_48_ = l_Std_Http_Server_Driver_Input_ctorIdx___impl(v_x_47_);
lean_dec(v_x_47_);
return v_res_48_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_ctorElim___redArg(lean_object* v_t_49_, lean_object* v_k_50_){
_start:
{
switch(lean_obj_tag(v_t_49_))
{
case 1:
{
lean_object* v_data_51_; lean_object* v___x_52_; 
v_data_51_ = lean_ctor_get(v_t_49_, 0);
lean_inc(v_data_51_);
lean_dec_ref_known(v_t_49_, 1);
v___x_52_ = lean_apply_1(v_k_50_, v_data_51_);
return v___x_52_;
}
case 2:
{
uint8_t v_ok_53_; lean_object* v___x_54_; lean_object* v___x_55_; 
v_ok_53_ = lean_ctor_get_uint8(v_t_49_, 0);
lean_dec_ref_known(v_t_49_, 0);
v___x_54_ = lean_box(v_ok_53_);
v___x_55_ = lean_apply_1(v_k_50_, v___x_54_);
return v___x_55_;
}
case 3:
{
lean_object* v_head_56_; lean_object* v_size_57_; lean_object* v_first_58_; lean_object* v___x_59_; 
v_head_56_ = lean_ctor_get(v_t_49_, 0);
lean_inc_ref(v_head_56_);
v_size_57_ = lean_ctor_get(v_t_49_, 1);
lean_inc(v_size_57_);
v_first_58_ = lean_ctor_get(v_t_49_, 2);
lean_inc_ref(v_first_58_);
lean_dec_ref_known(v_t_49_, 3);
v___x_59_ = lean_apply_3(v_k_50_, v_head_56_, v_size_57_, v_first_58_);
return v___x_59_;
}
case 4:
{
lean_object* v_err_60_; lean_object* v___x_61_; 
v_err_60_ = lean_ctor_get(v_t_49_, 0);
lean_inc(v_err_60_);
lean_dec_ref_known(v_t_49_, 1);
v___x_61_ = lean_apply_1(v_k_50_, v_err_60_);
return v___x_61_;
}
case 5:
{
lean_object* v_chunk_62_; lean_object* v___x_63_; 
v_chunk_62_ = lean_ctor_get(v_t_49_, 0);
lean_inc(v_chunk_62_);
lean_dec_ref_known(v_t_49_, 1);
v___x_63_ = lean_apply_1(v_k_50_, v_chunk_62_);
return v___x_63_;
}
case 6:
{
lean_object* v_err_64_; lean_object* v___x_65_; 
v_err_64_ = lean_ctor_get(v_t_49_, 0);
lean_inc(v_err_64_);
lean_dec_ref_known(v_t_49_, 1);
v___x_65_ = lean_apply_1(v_k_50_, v_err_64_);
return v___x_65_;
}
case 7:
{
uint8_t v_wanted_66_; lean_object* v___x_67_; lean_object* v___x_68_; 
v_wanted_66_ = lean_ctor_get_uint8(v_t_49_, 0);
lean_dec_ref_known(v_t_49_, 0);
v___x_67_ = lean_box(v_wanted_66_);
v___x_68_ = lean_apply_1(v_k_50_, v___x_67_);
return v___x_68_;
}
case 8:
{
uint8_t v_accept_69_; lean_object* v___x_70_; lean_object* v___x_71_; 
v_accept_69_ = lean_ctor_get_uint8(v_t_49_, 0);
lean_dec_ref_known(v_t_49_, 0);
v___x_70_ = lean_box(v_accept_69_);
v___x_71_ = lean_apply_1(v_k_50_, v___x_70_);
return v___x_71_;
}
case 9:
{
uint8_t v_byTimer_72_; uint8_t v_deadline_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; 
v_byTimer_72_ = lean_ctor_get_uint8(v_t_49_, 0);
v_deadline_73_ = lean_ctor_get_uint8(v_t_49_, 1);
lean_dec_ref_known(v_t_49_, 0);
v___x_74_ = lean_box(v_byTimer_72_);
v___x_75_ = lean_box(v_deadline_73_);
v___x_76_ = lean_apply_2(v_k_50_, v___x_74_, v___x_75_);
return v___x_76_;
}
default: 
{
lean_dec(v_t_49_);
return v_k_50_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_ctorElim(lean_object* v_motive_77_, lean_object* v_ctorIdx_78_, lean_object* v_t_79_, lean_object* v_h_80_, lean_object* v_k_81_){
_start:
{
lean_object* v___x_82_; 
v___x_82_ = l_Std_Http_Server_Driver_Input_ctorElim___redArg(v_t_79_, v_k_81_);
return v___x_82_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_ctorElim___boxed(lean_object* v_motive_83_, lean_object* v_ctorIdx_84_, lean_object* v_t_85_, lean_object* v_h_86_, lean_object* v_k_87_){
_start:
{
lean_object* v_res_88_; 
v_res_88_ = l_Std_Http_Server_Driver_Input_ctorElim(v_motive_83_, v_ctorIdx_84_, v_t_85_, v_h_86_, v_k_87_);
lean_dec(v_ctorIdx_84_);
return v_res_88_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_resume_elim___redArg(lean_object* v_t_89_, lean_object* v_resume_90_){
_start:
{
lean_object* v___x_91_; 
v___x_91_ = l_Std_Http_Server_Driver_Input_ctorElim___redArg(v_t_89_, v_resume_90_);
return v___x_91_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_resume_elim(lean_object* v_motive_92_, lean_object* v_t_93_, lean_object* v_h_94_, lean_object* v_resume_95_){
_start:
{
lean_object* v___x_96_; 
v___x_96_ = l_Std_Http_Server_Driver_Input_ctorElim___redArg(v_t_93_, v_resume_95_);
return v___x_96_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_received_elim___redArg(lean_object* v_t_97_, lean_object* v_received_98_){
_start:
{
lean_object* v___x_99_; 
v___x_99_ = l_Std_Http_Server_Driver_Input_ctorElim___redArg(v_t_97_, v_received_98_);
return v___x_99_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_received_elim(lean_object* v_motive_100_, lean_object* v_t_101_, lean_object* v_h_102_, lean_object* v_received_103_){
_start:
{
lean_object* v___x_104_; 
v___x_104_ = l_Std_Http_Server_Driver_Input_ctorElim___redArg(v_t_101_, v_received_103_);
return v___x_104_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_written_elim___redArg(lean_object* v_t_105_, lean_object* v_written_106_){
_start:
{
lean_object* v___x_107_; 
v___x_107_ = l_Std_Http_Server_Driver_Input_ctorElim___redArg(v_t_105_, v_written_106_);
return v___x_107_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_written_elim(lean_object* v_motive_108_, lean_object* v_t_109_, lean_object* v_h_110_, lean_object* v_written_111_){
_start:
{
lean_object* v___x_112_; 
v___x_112_ = l_Std_Http_Server_Driver_Input_ctorElim___redArg(v_t_109_, v_written_111_);
return v___x_112_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_responded_elim___redArg(lean_object* v_t_113_, lean_object* v_responded_114_){
_start:
{
lean_object* v___x_115_; 
v___x_115_ = l_Std_Http_Server_Driver_Input_ctorElim___redArg(v_t_113_, v_responded_114_);
return v___x_115_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_responded_elim(lean_object* v_motive_116_, lean_object* v_t_117_, lean_object* v_h_118_, lean_object* v_responded_119_){
_start:
{
lean_object* v___x_120_; 
v___x_120_ = l_Std_Http_Server_Driver_Input_ctorElim___redArg(v_t_117_, v_responded_119_);
return v___x_120_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_handlerFailed_elim___redArg(lean_object* v_t_121_, lean_object* v_handlerFailed_122_){
_start:
{
lean_object* v___x_123_; 
v___x_123_ = l_Std_Http_Server_Driver_Input_ctorElim___redArg(v_t_121_, v_handlerFailed_122_);
return v___x_123_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_handlerFailed_elim(lean_object* v_motive_124_, lean_object* v_t_125_, lean_object* v_h_126_, lean_object* v_handlerFailed_127_){
_start:
{
lean_object* v___x_128_; 
v___x_128_ = l_Std_Http_Server_Driver_Input_ctorElim___redArg(v_t_125_, v_handlerFailed_127_);
return v___x_128_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_pulled_elim___redArg(lean_object* v_t_129_, lean_object* v_pulled_130_){
_start:
{
lean_object* v___x_131_; 
v___x_131_ = l_Std_Http_Server_Driver_Input_ctorElim___redArg(v_t_129_, v_pulled_130_);
return v___x_131_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_pulled_elim(lean_object* v_motive_132_, lean_object* v_t_133_, lean_object* v_h_134_, lean_object* v_pulled_135_){
_start:
{
lean_object* v___x_136_; 
v___x_136_ = l_Std_Http_Server_Driver_Input_ctorElim___redArg(v_t_133_, v_pulled_135_);
return v___x_136_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_pullFailed_elim___redArg(lean_object* v_t_137_, lean_object* v_pullFailed_138_){
_start:
{
lean_object* v___x_139_; 
v___x_139_ = l_Std_Http_Server_Driver_Input_ctorElim___redArg(v_t_137_, v_pullFailed_138_);
return v___x_139_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_pullFailed_elim(lean_object* v_motive_140_, lean_object* v_t_141_, lean_object* v_h_142_, lean_object* v_pullFailed_143_){
_start:
{
lean_object* v___x_144_; 
v___x_144_ = l_Std_Http_Server_Driver_Input_ctorElim___redArg(v_t_141_, v_pullFailed_143_);
return v___x_144_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_bodyInterest_elim___redArg(lean_object* v_t_145_, lean_object* v_bodyInterest_146_){
_start:
{
lean_object* v___x_147_; 
v___x_147_ = l_Std_Http_Server_Driver_Input_ctorElim___redArg(v_t_145_, v_bodyInterest_146_);
return v___x_147_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_bodyInterest_elim(lean_object* v_motive_148_, lean_object* v_t_149_, lean_object* v_h_150_, lean_object* v_bodyInterest_151_){
_start:
{
lean_object* v___x_152_; 
v___x_152_ = l_Std_Http_Server_Driver_Input_ctorElim___redArg(v_t_149_, v_bodyInterest_151_);
return v___x_152_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_continueDecided_elim___redArg(lean_object* v_t_153_, lean_object* v_continueDecided_154_){
_start:
{
lean_object* v___x_155_; 
v___x_155_ = l_Std_Http_Server_Driver_Input_ctorElim___redArg(v_t_153_, v_continueDecided_154_);
return v___x_155_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_continueDecided_elim(lean_object* v_motive_156_, lean_object* v_t_157_, lean_object* v_h_158_, lean_object* v_continueDecided_159_){
_start:
{
lean_object* v___x_160_; 
v___x_160_ = l_Std_Http_Server_Driver_Input_ctorElim___redArg(v_t_157_, v_continueDecided_159_);
return v___x_160_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_cancelled_elim___redArg(lean_object* v_t_161_, lean_object* v_cancelled_162_){
_start:
{
lean_object* v___x_163_; 
v___x_163_ = l_Std_Http_Server_Driver_Input_ctorElim___redArg(v_t_161_, v_cancelled_162_);
return v___x_163_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_cancelled_elim(lean_object* v_motive_164_, lean_object* v_t_165_, lean_object* v_h_166_, lean_object* v_cancelled_167_){
_start:
{
lean_object* v___x_168_; 
v___x_168_ = l_Std_Http_Server_Driver_Input_ctorElim___redArg(v_t_165_, v_cancelled_167_);
return v___x_168_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_failed_elim___redArg(lean_object* v_t_169_, lean_object* v_failed_170_){
_start:
{
lean_object* v___x_171_; 
v___x_171_ = l_Std_Http_Server_Driver_Input_ctorElim___redArg(v_t_169_, v_failed_170_);
return v___x_171_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Input_failed_elim(lean_object* v_motive_172_, lean_object* v_t_173_, lean_object* v_h_174_, lean_object* v_failed_175_){
_start:
{
lean_object* v___x_176_; 
v___x_176_ = l_Std_Http_Server_Driver_Input_ctorElim___redArg(v_t_173_, v_failed_175_);
return v___x_176_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_ctorIdx___impl(lean_object* v_x_177_){
_start:
{
lean_object* v___x_178_; 
v___x_178_ = lean_obj_tag_nat(v_x_177_);
return v___x_178_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_ctorIdx___impl___boxed(lean_object* v_x_179_){
_start:
{
lean_object* v_res_180_; 
v_res_180_ = l_Std_Http_Server_Driver_Command_ctorIdx___impl(v_x_179_);
lean_dec(v_x_179_);
return v_res_180_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_ctorElim___redArg(lean_object* v_t_181_, lean_object* v_k_182_){
_start:
{
switch(lean_obj_tag(v_t_181_))
{
case 0:
{
lean_object* v_data_183_; lean_object* v___x_184_; 
v_data_183_ = lean_ctor_get(v_t_181_, 0);
lean_inc_ref(v_data_183_);
lean_dec_ref_known(v_t_181_, 1);
v___x_184_ = lean_apply_1(v_k_182_, v_data_183_);
return v___x_184_;
}
case 3:
{
lean_object* v_head_185_; lean_object* v___x_186_; 
v_head_185_ = lean_ctor_get(v_t_181_, 0);
lean_inc_ref(v_head_185_);
lean_dec_ref_known(v_t_181_, 1);
v___x_186_ = lean_apply_1(v_k_182_, v_head_185_);
return v___x_186_;
}
case 4:
{
lean_object* v_head_187_; lean_object* v___x_188_; 
v_head_187_ = lean_ctor_get(v_t_181_, 0);
lean_inc_ref(v_head_187_);
lean_dec_ref_known(v_t_181_, 1);
v___x_188_ = lean_apply_1(v_k_182_, v_head_187_);
return v___x_188_;
}
case 5:
{
lean_object* v_size_189_; lean_object* v___x_190_; 
v_size_189_ = lean_ctor_get(v_t_181_, 0);
lean_inc(v_size_189_);
lean_dec_ref_known(v_t_181_, 1);
v___x_190_ = lean_apply_1(v_k_182_, v_size_189_);
return v___x_190_;
}
case 6:
{
lean_object* v_chunk_191_; uint8_t v_incomplete_192_; uint8_t v_final_193_; lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; 
v_chunk_191_ = lean_ctor_get(v_t_181_, 0);
lean_inc_ref(v_chunk_191_);
v_incomplete_192_ = lean_ctor_get_uint8(v_t_181_, sizeof(void*)*1);
v_final_193_ = lean_ctor_get_uint8(v_t_181_, sizeof(void*)*1 + 1);
lean_dec_ref_known(v_t_181_, 1);
v___x_194_ = lean_box(v_incomplete_192_);
v___x_195_ = lean_box(v_final_193_);
v___x_196_ = lean_apply_3(v_k_182_, v_chunk_191_, v___x_194_, v___x_195_);
return v___x_196_;
}
case 7:
{
lean_object* v_reason_197_; lean_object* v___x_198_; 
v_reason_197_ = lean_ctor_get(v_t_181_, 0);
lean_inc_ref(v_reason_197_);
lean_dec_ref_known(v_t_181_, 1);
v___x_198_ = lean_apply_1(v_k_182_, v_reason_197_);
return v___x_198_;
}
case 11:
{
lean_object* v_err_199_; lean_object* v___x_200_; 
v_err_199_ = lean_ctor_get(v_t_181_, 0);
lean_inc(v_err_199_);
lean_dec_ref_known(v_t_181_, 1);
v___x_200_ = lean_apply_1(v_k_182_, v_err_199_);
return v___x_200_;
}
case 12:
{
uint8_t v_linger_201_; lean_object* v___x_202_; lean_object* v___x_203_; 
v_linger_201_ = lean_ctor_get_uint8(v_t_181_, 0);
lean_dec_ref_known(v_t_181_, 0);
v___x_202_ = lean_box(v_linger_201_);
v___x_203_ = lean_apply_1(v_k_182_, v___x_202_);
return v___x_203_;
}
default: 
{
lean_dec(v_t_181_);
return v_k_182_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_ctorElim(lean_object* v_motive_204_, lean_object* v_ctorIdx_205_, lean_object* v_t_206_, lean_object* v_h_207_, lean_object* v_k_208_){
_start:
{
lean_object* v___x_209_; 
v___x_209_ = l_Std_Http_Server_Driver_Command_ctorElim___redArg(v_t_206_, v_k_208_);
return v___x_209_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_ctorElim___boxed(lean_object* v_motive_210_, lean_object* v_ctorIdx_211_, lean_object* v_t_212_, lean_object* v_h_213_, lean_object* v_k_214_){
_start:
{
lean_object* v_res_215_; 
v_res_215_ = l_Std_Http_Server_Driver_Command_ctorElim(v_motive_210_, v_ctorIdx_211_, v_t_212_, v_h_213_, v_k_214_);
lean_dec(v_ctorIdx_211_);
return v_res_215_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_write_elim___redArg(lean_object* v_t_216_, lean_object* v_write_217_){
_start:
{
lean_object* v___x_218_; 
v___x_218_ = l_Std_Http_Server_Driver_Command_ctorElim___redArg(v_t_216_, v_write_217_);
return v___x_218_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_write_elim(lean_object* v_motive_219_, lean_object* v_t_220_, lean_object* v_h_221_, lean_object* v_write_222_){
_start:
{
lean_object* v___x_223_; 
v___x_223_ = l_Std_Http_Server_Driver_Command_ctorElim___redArg(v_t_220_, v_write_222_);
return v___x_223_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_awaitWritten_elim___redArg(lean_object* v_t_224_, lean_object* v_awaitWritten_225_){
_start:
{
lean_object* v___x_226_; 
v___x_226_ = l_Std_Http_Server_Driver_Command_ctorElim___redArg(v_t_224_, v_awaitWritten_225_);
return v___x_226_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_awaitWritten_elim(lean_object* v_motive_227_, lean_object* v_t_228_, lean_object* v_h_229_, lean_object* v_awaitWritten_230_){
_start:
{
lean_object* v___x_231_; 
v___x_231_ = l_Std_Http_Server_Driver_Command_ctorElim___redArg(v_t_228_, v_awaitWritten_230_);
return v___x_231_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_flush_elim___redArg(lean_object* v_t_232_, lean_object* v_flush_233_){
_start:
{
lean_object* v___x_234_; 
v___x_234_ = l_Std_Http_Server_Driver_Command_ctorElim___redArg(v_t_232_, v_flush_233_);
return v___x_234_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_flush_elim(lean_object* v_motive_235_, lean_object* v_t_236_, lean_object* v_h_237_, lean_object* v_flush_238_){
_start:
{
lean_object* v___x_239_; 
v___x_239_ = l_Std_Http_Server_Driver_Command_ctorElim___redArg(v_t_236_, v_flush_238_);
return v___x_239_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_startHandler_elim___redArg(lean_object* v_t_240_, lean_object* v_startHandler_241_){
_start:
{
lean_object* v___x_242_; 
v___x_242_ = l_Std_Http_Server_Driver_Command_ctorElim___redArg(v_t_240_, v_startHandler_241_);
return v___x_242_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_startHandler_elim(lean_object* v_motive_243_, lean_object* v_t_244_, lean_object* v_h_245_, lean_object* v_startHandler_246_){
_start:
{
lean_object* v___x_247_; 
v___x_247_ = l_Std_Http_Server_Driver_Command_ctorElim___redArg(v_t_244_, v_startHandler_246_);
return v___x_247_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_askContinue_elim___redArg(lean_object* v_t_248_, lean_object* v_askContinue_249_){
_start:
{
lean_object* v___x_250_; 
v___x_250_ = l_Std_Http_Server_Driver_Command_ctorElim___redArg(v_t_248_, v_askContinue_249_);
return v___x_250_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_askContinue_elim(lean_object* v_motive_251_, lean_object* v_t_252_, lean_object* v_h_253_, lean_object* v_askContinue_254_){
_start:
{
lean_object* v___x_255_; 
v___x_255_ = l_Std_Http_Server_Driver_Command_ctorElim___redArg(v_t_252_, v_askContinue_254_);
return v___x_255_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_setBodySize_elim___redArg(lean_object* v_t_256_, lean_object* v_setBodySize_257_){
_start:
{
lean_object* v___x_258_; 
v___x_258_ = l_Std_Http_Server_Driver_Command_ctorElim___redArg(v_t_256_, v_setBodySize_257_);
return v___x_258_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_setBodySize_elim(lean_object* v_motive_259_, lean_object* v_t_260_, lean_object* v_h_261_, lean_object* v_setBodySize_262_){
_start:
{
lean_object* v___x_263_; 
v___x_263_ = l_Std_Http_Server_Driver_Command_ctorElim___redArg(v_t_260_, v_setBodySize_262_);
return v___x_263_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_offerBody_elim___redArg(lean_object* v_t_264_, lean_object* v_offerBody_265_){
_start:
{
lean_object* v___x_266_; 
v___x_266_ = l_Std_Http_Server_Driver_Command_ctorElim___redArg(v_t_264_, v_offerBody_265_);
return v___x_266_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_offerBody_elim(lean_object* v_motive_267_, lean_object* v_t_268_, lean_object* v_h_269_, lean_object* v_offerBody_270_){
_start:
{
lean_object* v___x_271_; 
v___x_271_ = l_Std_Http_Server_Driver_Command_ctorElim___redArg(v_t_268_, v_offerBody_270_);
return v___x_271_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_endBody_elim___redArg(lean_object* v_t_272_, lean_object* v_endBody_273_){
_start:
{
lean_object* v___x_274_; 
v___x_274_ = l_Std_Http_Server_Driver_Command_ctorElim___redArg(v_t_272_, v_endBody_273_);
return v___x_274_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_endBody_elim(lean_object* v_motive_275_, lean_object* v_t_276_, lean_object* v_h_277_, lean_object* v_endBody_278_){
_start:
{
lean_object* v___x_279_; 
v___x_279_ = l_Std_Http_Server_Driver_Command_ctorElim___redArg(v_t_276_, v_endBody_278_);
return v___x_279_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_nextExchange_elim___redArg(lean_object* v_t_280_, lean_object* v_nextExchange_281_){
_start:
{
lean_object* v___x_282_; 
v___x_282_ = l_Std_Http_Server_Driver_Command_ctorElim___redArg(v_t_280_, v_nextExchange_281_);
return v___x_282_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_nextExchange_elim(lean_object* v_motive_283_, lean_object* v_t_284_, lean_object* v_h_285_, lean_object* v_nextExchange_286_){
_start:
{
lean_object* v___x_287_; 
v___x_287_ = l_Std_Http_Server_Driver_Command_ctorElim___redArg(v_t_284_, v_nextExchange_286_);
return v___x_287_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_closeResponse_elim___redArg(lean_object* v_t_288_, lean_object* v_closeResponse_289_){
_start:
{
lean_object* v___x_290_; 
v___x_290_ = l_Std_Http_Server_Driver_Command_ctorElim___redArg(v_t_288_, v_closeResponse_289_);
return v___x_290_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_closeResponse_elim(lean_object* v_motive_291_, lean_object* v_t_292_, lean_object* v_h_293_, lean_object* v_closeResponse_294_){
_start:
{
lean_object* v___x_295_; 
v___x_295_ = l_Std_Http_Server_Driver_Command_ctorElim___redArg(v_t_292_, v_closeResponse_294_);
return v___x_295_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_releaseHandler_elim___redArg(lean_object* v_t_296_, lean_object* v_releaseHandler_297_){
_start:
{
lean_object* v___x_298_; 
v___x_298_ = l_Std_Http_Server_Driver_Command_ctorElim___redArg(v_t_296_, v_releaseHandler_297_);
return v___x_298_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_releaseHandler_elim(lean_object* v_motive_299_, lean_object* v_t_300_, lean_object* v_h_301_, lean_object* v_releaseHandler_302_){
_start:
{
lean_object* v___x_303_; 
v___x_303_ = l_Std_Http_Server_Driver_Command_ctorElim___redArg(v_t_300_, v_releaseHandler_302_);
return v___x_303_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_report_elim___redArg(lean_object* v_t_304_, lean_object* v_report_305_){
_start:
{
lean_object* v___x_306_; 
v___x_306_ = l_Std_Http_Server_Driver_Command_ctorElim___redArg(v_t_304_, v_report_305_);
return v___x_306_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_report_elim(lean_object* v_motive_307_, lean_object* v_t_308_, lean_object* v_h_309_, lean_object* v_report_310_){
_start:
{
lean_object* v___x_311_; 
v___x_311_ = l_Std_Http_Server_Driver_Command_ctorElim___redArg(v_t_308_, v_report_310_);
return v___x_311_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_close_elim___redArg(lean_object* v_t_312_, lean_object* v_close_313_){
_start:
{
lean_object* v___x_314_; 
v___x_314_ = l_Std_Http_Server_Driver_Command_ctorElim___redArg(v_t_312_, v_close_313_);
return v___x_314_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Command_close_elim(lean_object* v_motive_315_, lean_object* v_t_316_, lean_object* v_h_317_, lean_object* v_close_318_){
_start:
{
lean_object* v___x_319_; 
v___x_319_ = l_Std_Http_Server_Driver_Command_ctorElim___redArg(v_t_316_, v_close_318_);
return v___x_319_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Stage_ctorIdx___impl(lean_object* v_x_320_){
_start:
{
lean_object* v___x_321_; 
v___x_321_ = lean_obj_tag_nat(v_x_320_);
return v___x_321_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Stage_ctorIdx___impl___boxed(lean_object* v_x_322_){
_start:
{
lean_object* v_res_323_; 
v_res_323_ = l_Std_Http_Server_Driver_Stage_ctorIdx___impl(v_x_322_);
lean_dec(v_x_322_);
return v_res_323_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Stage_ctorElim___redArg(lean_object* v_t_324_, lean_object* v_k_325_){
_start:
{
switch(lean_obj_tag(v_t_324_))
{
case 1:
{
lean_object* v_events_326_; lean_object* v___x_327_; 
v_events_326_ = lean_ctor_get(v_t_324_, 0);
lean_inc(v_events_326_);
lean_dec_ref_known(v_t_324_, 1);
v___x_327_ = lean_apply_1(v_k_325_, v_events_326_);
return v___x_327_;
}
case 2:
{
lean_object* v_events_328_; lean_object* v___x_329_; 
v_events_328_ = lean_ctor_get(v_t_324_, 0);
lean_inc(v_events_328_);
lean_dec_ref_known(v_t_324_, 1);
v___x_329_ = lean_apply_1(v_k_325_, v_events_328_);
return v___x_329_;
}
default: 
{
lean_dec(v_t_324_);
return v_k_325_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Stage_ctorElim(lean_object* v_motive_330_, lean_object* v_ctorIdx_331_, lean_object* v_t_332_, lean_object* v_h_333_, lean_object* v_k_334_){
_start:
{
lean_object* v___x_335_; 
v___x_335_ = l_Std_Http_Server_Driver_Stage_ctorElim___redArg(v_t_332_, v_k_334_);
return v___x_335_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Stage_ctorElim___boxed(lean_object* v_motive_336_, lean_object* v_ctorIdx_337_, lean_object* v_t_338_, lean_object* v_h_339_, lean_object* v_k_340_){
_start:
{
lean_object* v_res_341_; 
v_res_341_ = l_Std_Http_Server_Driver_Stage_ctorElim(v_motive_336_, v_ctorIdx_337_, v_t_338_, v_h_339_, v_k_340_);
lean_dec(v_ctorIdx_337_);
return v_res_341_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Stage_running_elim___redArg(lean_object* v_t_342_, lean_object* v_running_343_){
_start:
{
lean_object* v___x_344_; 
v___x_344_ = l_Std_Http_Server_Driver_Stage_ctorElim___redArg(v_t_342_, v_running_343_);
return v___x_344_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Stage_running_elim(lean_object* v_motive_345_, lean_object* v_t_346_, lean_object* v_h_347_, lean_object* v_running_348_){
_start:
{
lean_object* v___x_349_; 
v___x_349_ = l_Std_Http_Server_Driver_Stage_ctorElim___redArg(v_t_346_, v_running_348_);
return v___x_349_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Stage_writing_elim___redArg(lean_object* v_t_350_, lean_object* v_writing_351_){
_start:
{
lean_object* v___x_352_; 
v___x_352_ = l_Std_Http_Server_Driver_Stage_ctorElim___redArg(v_t_350_, v_writing_351_);
return v___x_352_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Stage_writing_elim(lean_object* v_motive_353_, lean_object* v_t_354_, lean_object* v_h_355_, lean_object* v_writing_356_){
_start:
{
lean_object* v___x_357_; 
v___x_357_ = l_Std_Http_Server_Driver_Stage_ctorElim___redArg(v_t_354_, v_writing_356_);
return v___x_357_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Stage_asking_elim___redArg(lean_object* v_t_358_, lean_object* v_asking_359_){
_start:
{
lean_object* v___x_360_; 
v___x_360_ = l_Std_Http_Server_Driver_Stage_ctorElim___redArg(v_t_358_, v_asking_359_);
return v___x_360_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Stage_asking_elim(lean_object* v_motive_361_, lean_object* v_t_362_, lean_object* v_h_363_, lean_object* v_asking_364_){
_start:
{
lean_object* v___x_365_; 
v___x_365_ = l_Std_Http_Server_Driver_Stage_ctorElim___redArg(v_t_362_, v_asking_364_);
return v___x_365_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Stage_polling_elim___redArg(lean_object* v_t_366_, lean_object* v_polling_367_){
_start:
{
lean_object* v___x_368_; 
v___x_368_ = l_Std_Http_Server_Driver_Stage_ctorElim___redArg(v_t_366_, v_polling_367_);
return v___x_368_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Stage_polling_elim(lean_object* v_motive_369_, lean_object* v_t_370_, lean_object* v_h_371_, lean_object* v_polling_372_){
_start:
{
lean_object* v___x_373_; 
v___x_373_ = l_Std_Http_Server_Driver_Stage_ctorElim___redArg(v_t_370_, v_polling_372_);
return v___x_373_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Stage_flushing_elim___redArg(lean_object* v_t_374_, lean_object* v_flushing_375_){
_start:
{
lean_object* v___x_376_; 
v___x_376_ = l_Std_Http_Server_Driver_Stage_ctorElim___redArg(v_t_374_, v_flushing_375_);
return v___x_376_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Stage_flushing_elim(lean_object* v_motive_377_, lean_object* v_t_378_, lean_object* v_h_379_, lean_object* v_flushing_380_){
_start:
{
lean_object* v___x_381_; 
v___x_381_ = l_Std_Http_Server_Driver_Stage_ctorElim___redArg(v_t_378_, v_flushing_380_);
return v___x_381_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Stage_closed_elim___redArg(lean_object* v_t_382_, lean_object* v_closed_383_){
_start:
{
lean_object* v___x_384_; 
v___x_384_ = l_Std_Http_Server_Driver_Stage_ctorElim___redArg(v_t_382_, v_closed_383_);
return v___x_384_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Stage_closed_elim(lean_object* v_motive_385_, lean_object* v_t_386_, lean_object* v_h_387_, lean_object* v_closed_388_){
_start:
{
lean_object* v___x_389_; 
v___x_389_ = l_Std_Http_Server_Driver_Stage_ctorElim___redArg(v_t_386_, v_closed_388_);
return v___x_389_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Server_Driver_State_waits(lean_object* v_s_390_){
_start:
{
lean_object* v_stage_391_; 
v_stage_391_ = lean_ctor_get(v_s_390_, 1);
switch(lean_obj_tag(v_stage_391_))
{
case 3:
{
uint8_t v___x_392_; 
v___x_392_ = 1;
return v___x_392_;
}
case 2:
{
uint8_t v___x_393_; 
v___x_393_ = 1;
return v___x_393_;
}
default: 
{
uint8_t v___x_394_; 
v___x_394_ = 0;
return v___x_394_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_State_waits___boxed(lean_object* v_s_395_){
_start:
{
uint8_t v_res_396_; lean_object* v_r_397_; 
v_res_396_ = l_Std_Http_Server_Driver_State_waits(v_s_395_);
lean_dec_ref(v_s_395_);
v_r_397_ = lean_box(v_res_396_);
return v_r_397_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Server_Driver_State_asksContinue(lean_object* v_s_398_){
_start:
{
lean_object* v_stage_399_; 
v_stage_399_ = lean_ctor_get(v_s_398_, 1);
if (lean_obj_tag(v_stage_399_) == 2)
{
uint8_t v___x_400_; 
v___x_400_ = 1;
return v___x_400_;
}
else
{
uint8_t v___x_401_; 
v___x_401_ = 0;
return v___x_401_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_State_asksContinue___boxed(lean_object* v_s_402_){
_start:
{
uint8_t v_res_403_; lean_object* v_r_404_; 
v_res_403_ = l_Std_Http_Server_Driver_State_asksContinue(v_s_402_);
lean_dec_ref(v_s_402_);
v_r_404_ = lean_box(v_res_403_);
return v_r_404_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Server_Driver_State_isClosed(lean_object* v_s_405_){
_start:
{
lean_object* v_stage_406_; 
v_stage_406_ = lean_ctor_get(v_s_405_, 1);
if (lean_obj_tag(v_stage_406_) == 5)
{
uint8_t v___x_407_; 
v___x_407_ = 1;
return v___x_407_;
}
else
{
uint8_t v___x_408_; 
v___x_408_ = 0;
return v___x_408_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_State_isClosed___boxed(lean_object* v_s_409_){
_start:
{
uint8_t v_res_410_; lean_object* v_r_411_; 
v_res_410_ = l_Std_Http_Server_Driver_State_isClosed(v_s_409_);
lean_dec_ref(v_s_409_);
v_r_411_ = lean_box(v_res_410_);
return v_r_411_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Server_Driver_State_readsBodyState(lean_object* v_s_412_){
_start:
{
lean_object* v_machine_413_; lean_object* v_reader_414_; lean_object* v_writer_415_; uint8_t v___y_417_; lean_object* v_state_420_; 
v_machine_413_ = lean_ctor_get(v_s_412_, 0);
v_reader_414_ = lean_ctor_get(v_machine_413_, 0);
v_writer_415_ = lean_ctor_get(v_machine_413_, 1);
v_state_420_ = lean_ctor_get(v_writer_415_, 0);
switch(lean_obj_tag(v_state_420_))
{
case 4:
{
uint8_t v___x_421_; 
v___x_421_ = 0;
return v___x_421_;
}
case 5:
{
uint8_t v___x_422_; 
v___x_422_ = 0;
return v___x_422_;
}
default: 
{
switch(lean_obj_tag(v_state_420_))
{
case 0:
{
uint8_t v___x_423_; 
v___x_423_ = 0;
v___y_417_ = v___x_423_;
goto v___jp_416_;
}
case 1:
{
uint8_t v___x_424_; 
v___x_424_ = 0;
v___y_417_ = v___x_424_;
goto v___jp_416_;
}
default: 
{
lean_object* v_state_425_; 
v_state_425_ = lean_ctor_get(v_reader_414_, 0);
if (lean_obj_tag(v_state_425_) == 3)
{
lean_object* v_body_426_; 
v_body_426_ = lean_ctor_get(v_state_425_, 0);
if (lean_obj_tag(v_body_426_) == 0)
{
lean_object* v_remaining_427_; lean_object* v___x_428_; uint8_t v___x_429_; 
v_remaining_427_ = lean_ctor_get(v_body_426_, 0);
v___x_428_ = lean_unsigned_to_nat(0u);
v___x_429_ = lean_nat_dec_eq(v_remaining_427_, v___x_428_);
if (v___x_429_ == 0)
{
v___y_417_ = v___x_429_;
goto v___jp_416_;
}
else
{
uint8_t v___x_430_; 
v___x_430_ = 0;
return v___x_430_;
}
}
else
{
uint8_t v___x_431_; 
v___x_431_ = 0;
v___y_417_ = v___x_431_;
goto v___jp_416_;
}
}
else
{
uint8_t v___x_432_; 
v___x_432_ = 0;
v___y_417_ = v___x_432_;
goto v___jp_416_;
}
}
}
}
}
v___jp_416_:
{
lean_object* v_state_418_; 
v_state_418_ = lean_ctor_get(v_reader_414_, 0);
if (lean_obj_tag(v_state_418_) == 3)
{
uint8_t v___x_419_; 
v___x_419_ = 1;
return v___x_419_;
}
else
{
return v___y_417_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_State_readsBodyState___boxed(lean_object* v_s_433_){
_start:
{
uint8_t v_res_434_; lean_object* v_r_435_; 
v_res_434_ = l_Std_Http_Server_Driver_State_readsBodyState(v_s_433_);
lean_dec_ref(v_s_433_);
v_r_435_ = lean_box(v_res_434_);
return v_r_435_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_init(lean_object* v_machine_436_){
_start:
{
lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; uint8_t v___x_440_; uint8_t v___x_441_; lean_object* v___x_442_; 
v___x_437_ = lean_box(0);
v___x_438_ = lean_box(0);
v___x_439_ = lean_box(0);
v___x_440_ = 0;
v___x_441_ = 1;
v___x_442_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_442_, 0, v_machine_436_);
lean_ctor_set(v___x_442_, 1, v___x_437_);
lean_ctor_set(v___x_442_, 2, v___x_438_);
lean_ctor_set(v___x_442_, 3, v___x_439_);
lean_ctor_set(v___x_442_, 4, v___x_439_);
lean_ctor_set(v___x_442_, 5, v___x_439_);
lean_ctor_set_uint8(v___x_442_, sizeof(void*)*6, v___x_440_);
lean_ctor_set_uint8(v___x_442_, sizeof(void*)*6 + 1, v___x_440_);
lean_ctor_set_uint8(v___x_442_, sizeof(void*)*6 + 2, v___x_441_);
return v___x_442_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_headerDeadline(lean_object* v_cfg_443_, lean_object* v_now_444_){
_start:
{
lean_object* v_headerTimeout_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; 
v_headerTimeout_445_ = lean_ctor_get(v_cfg_443_, 6);
v___x_446_ = l_Int_toNat(v_headerTimeout_445_);
v___x_447_ = lean_nat_add(v_now_444_, v___x_446_);
lean_dec(v___x_446_);
v___x_448_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_448_, 0, v___x_447_);
return v___x_448_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_headerDeadline___boxed(lean_object* v_cfg_449_, lean_object* v_now_450_){
_start:
{
lean_object* v_res_451_; 
v_res_451_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_headerDeadline(v_cfg_449_, v_now_450_);
lean_dec(v_now_450_);
lean_dec_ref(v_cfg_449_);
return v_res_451_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Arm_ctorIdx___impl(lean_object* v_x_452_){
_start:
{
lean_object* v___x_453_; 
v___x_453_ = lean_obj_tag_nat(v_x_452_);
return v___x_453_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Arm_ctorIdx___impl___boxed(lean_object* v_x_454_){
_start:
{
lean_object* v_res_455_; 
v_res_455_ = l_Std_Http_Server_Driver_Arm_ctorIdx___impl(v_x_454_);
lean_dec_ref(v_x_454_);
return v_res_455_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Arm_ctorElim___redArg(lean_object* v_t_456_, lean_object* v_k_457_){
_start:
{
lean_object* v_deadline_458_; lean_object* v___x_459_; 
v_deadline_458_ = lean_ctor_get(v_t_456_, 0);
lean_inc(v_deadline_458_);
lean_dec_ref(v_t_456_);
v___x_459_ = lean_apply_1(v_k_457_, v_deadline_458_);
return v___x_459_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Arm_ctorElim(lean_object* v_motive_460_, lean_object* v_ctorIdx_461_, lean_object* v_t_462_, lean_object* v_h_463_, lean_object* v_k_464_){
_start:
{
lean_object* v___x_465_; 
v___x_465_ = l_Std_Http_Server_Driver_Arm_ctorElim___redArg(v_t_462_, v_k_464_);
return v___x_465_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Arm_ctorElim___boxed(lean_object* v_motive_466_, lean_object* v_ctorIdx_467_, lean_object* v_t_468_, lean_object* v_h_469_, lean_object* v_k_470_){
_start:
{
lean_object* v_res_471_; 
v_res_471_ = l_Std_Http_Server_Driver_Arm_ctorElim(v_motive_466_, v_ctorIdx_467_, v_t_468_, v_h_469_, v_k_470_);
lean_dec(v_ctorIdx_467_);
return v_res_471_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Arm_until_elim___redArg(lean_object* v_t_472_, lean_object* v_until_473_){
_start:
{
lean_object* v___x_474_; 
v___x_474_ = l_Std_Http_Server_Driver_Arm_ctorElim___redArg(v_t_472_, v_until_473_);
return v___x_474_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Arm_until_elim(lean_object* v_motive_475_, lean_object* v_t_476_, lean_object* v_h_477_, lean_object* v_until_478_){
_start:
{
lean_object* v___x_479_; 
v___x_479_ = l_Std_Http_Server_Driver_Arm_ctorElim___redArg(v_t_476_, v_until_478_);
return v___x_479_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Arm_within_elim___redArg(lean_object* v_t_480_, lean_object* v_within_481_){
_start:
{
lean_object* v___x_482_; 
v___x_482_ = l_Std_Http_Server_Driver_Arm_ctorElim___redArg(v_t_480_, v_within_481_);
return v___x_482_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Arm_within_elim(lean_object* v_motive_483_, lean_object* v_t_484_, lean_object* v_h_485_, lean_object* v_within_486_){
_start:
{
lean_object* v___x_487_; 
v___x_487_ = l_Std_Http_Server_Driver_Arm_ctorElim___redArg(v_t_484_, v_within_486_);
return v___x_487_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Arm_afterWrites_elim___redArg(lean_object* v_t_488_, lean_object* v_afterWrites_489_){
_start:
{
lean_object* v___x_490_; 
v___x_490_ = l_Std_Http_Server_Driver_Arm_ctorElim___redArg(v_t_488_, v_afterWrites_489_);
return v___x_490_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_Arm_afterWrites_elim(lean_object* v_motive_491_, lean_object* v_t_492_, lean_object* v_h_493_, lean_object* v_afterWrites_494_){
_start:
{
lean_object* v___x_495_; 
v___x_495_ = l_Std_Http_Server_Driver_Arm_ctorElim___redArg(v_t_492_, v_afterWrites_494_);
return v___x_495_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_sources(lean_object* v_cfg_496_, lean_object* v_s_497_, uint8_t v_bodyOpen_498_, uint8_t v_bodyInterested_499_){
_start:
{
lean_object* v_machine_500_; lean_object* v_timer_501_; lean_object* v_inputWanted_502_; uint8_t v_handlerRunning_503_; uint8_t v_responseBody_504_; uint8_t v___y_506_; lean_object* v___y_507_; lean_object* v___y_508_; uint8_t v___y_509_; uint8_t v___y_514_; lean_object* v___y_515_; lean_object* v___y_516_; uint8_t v___y_517_; lean_object* v_state_518_; uint8_t v___y_519_; uint8_t v___y_522_; lean_object* v___y_523_; lean_object* v___y_524_; uint8_t v___y_525_; lean_object* v___y_526_; uint8_t v___y_527_; uint8_t v___y_530_; lean_object* v___y_531_; lean_object* v___y_532_; uint8_t v___y_533_; lean_object* v___y_534_; lean_object* v___y_535_; uint8_t v___y_553_; uint8_t v___y_554_; lean_object* v___y_555_; lean_object* v___y_556_; uint8_t v___y_557_; lean_object* v___y_558_; lean_object* v___y_559_; uint8_t v___y_562_; uint8_t v___y_563_; lean_object* v___y_564_; lean_object* v___y_565_; uint8_t v___y_566_; lean_object* v___y_567_; uint8_t v___y_570_; uint8_t v___y_571_; lean_object* v___y_572_; lean_object* v___y_573_; uint8_t v___y_574_; lean_object* v___y_575_; lean_object* v___y_576_; uint8_t v___y_579_; uint8_t v___y_580_; lean_object* v___y_581_; lean_object* v___y_582_; lean_object* v___y_583_; uint8_t v___y_584_; lean_object* v___y_585_; lean_object* v___y_586_; uint8_t v___y_589_; uint8_t v___y_590_; lean_object* v___y_591_; lean_object* v___y_592_; lean_object* v___y_593_; uint8_t v___y_594_; lean_object* v___y_595_; uint8_t v___y_596_; lean_object* v___y_597_; uint8_t v___y_603_; lean_object* v___y_604_; uint8_t v___y_605_; lean_object* v___y_606_; lean_object* v___y_607_; lean_object* v___y_608_; uint8_t v___y_609_; lean_object* v___y_610_; uint8_t v___y_611_; uint8_t v___y_612_; lean_object* v___y_635_; uint8_t v___y_636_; uint8_t v___y_637_; lean_object* v___y_638_; uint8_t v___y_639_; uint8_t v___y_640_; lean_object* v___y_641_; lean_object* v___y_642_; uint8_t v___y_643_; lean_object* v___y_644_; uint8_t v___y_645_; lean_object* v_reader_647_; lean_object* v_writer_648_; uint8_t v_pullBodyStalled_649_; uint8_t v___y_651_; uint8_t v___y_652_; uint8_t v___y_653_; uint8_t v___y_654_; uint8_t v___y_666_; uint8_t v___y_667_; uint8_t v___y_668_; lean_object* v_state_669_; uint8_t v___y_671_; uint8_t v___y_672_; uint8_t v___y_673_; uint8_t v___y_676_; uint8_t v___y_677_; uint8_t v___y_679_; uint8_t v___y_680_; uint8_t v___y_681_; uint8_t v___y_684_; uint8_t v___y_695_; 
v_machine_500_ = lean_ctor_get(v_s_497_, 0);
lean_inc_ref(v_machine_500_);
v_timer_501_ = lean_ctor_get(v_s_497_, 2);
lean_inc(v_timer_501_);
v_inputWanted_502_ = lean_ctor_get(v_s_497_, 3);
lean_inc(v_inputWanted_502_);
v_handlerRunning_503_ = lean_ctor_get_uint8(v_s_497_, sizeof(void*)*6);
v_responseBody_504_ = lean_ctor_get_uint8(v_s_497_, sizeof(void*)*6 + 1);
lean_dec_ref(v_s_497_);
v_reader_647_ = lean_ctor_get(v_machine_500_, 0);
lean_inc_ref(v_reader_647_);
v_writer_648_ = lean_ctor_get(v_machine_500_, 1);
lean_inc_ref(v_writer_648_);
v_pullBodyStalled_649_ = lean_ctor_get_uint8(v_machine_500_, sizeof(void*)*8 + 1);
lean_dec_ref(v_machine_500_);
v_state_669_ = lean_ctor_get(v_writer_648_, 0);
switch(lean_obj_tag(v_state_669_))
{
case 4:
{
uint8_t v___x_697_; 
v___x_697_ = 0;
v___y_671_ = v___x_697_;
v___y_672_ = v___x_697_;
v___y_673_ = v___x_697_;
goto v___jp_670_;
}
case 5:
{
uint8_t v___x_698_; 
v___x_698_ = 0;
v___y_671_ = v___x_698_;
v___y_672_ = v___x_698_;
v___y_673_ = v___x_698_;
goto v___jp_670_;
}
default: 
{
switch(lean_obj_tag(v_state_669_))
{
case 0:
{
uint8_t v___x_699_; 
v___x_699_ = 0;
v___y_695_ = v___x_699_;
goto v___jp_694_;
}
case 1:
{
uint8_t v___x_700_; 
v___x_700_ = 0;
v___y_695_ = v___x_700_;
goto v___jp_694_;
}
default: 
{
lean_object* v_state_701_; 
v_state_701_ = lean_ctor_get(v_reader_647_, 0);
if (lean_obj_tag(v_state_701_) == 3)
{
lean_object* v_body_702_; 
v_body_702_ = lean_ctor_get(v_state_701_, 0);
if (lean_obj_tag(v_body_702_) == 0)
{
lean_object* v_remaining_703_; lean_object* v___x_704_; uint8_t v___x_705_; 
v_remaining_703_ = lean_ctor_get(v_body_702_, 0);
v___x_704_ = lean_unsigned_to_nat(0u);
v___x_705_ = lean_nat_dec_eq(v_remaining_703_, v___x_704_);
if (v___x_705_ == 0)
{
v___y_695_ = v___x_705_;
goto v___jp_694_;
}
else
{
uint8_t v___x_706_; 
v___x_706_ = 0;
v___y_671_ = v___x_706_;
v___y_672_ = v___x_706_;
v___y_673_ = v___x_706_;
goto v___jp_670_;
}
}
else
{
uint8_t v___x_707_; 
v___x_707_ = 0;
v___y_695_ = v___x_707_;
goto v___jp_694_;
}
}
else
{
uint8_t v___x_708_; 
v___x_708_ = 0;
v___y_695_ = v___x_708_;
goto v___jp_694_;
}
}
}
}
}
v___jp_505_:
{
if (v___y_506_ == 0)
{
lean_object* v___x_510_; 
v___x_510_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_510_, 0, v___y_508_);
lean_ctor_set(v___x_510_, 1, v___y_507_);
lean_ctor_set_uint8(v___x_510_, sizeof(void*)*2, v_handlerRunning_503_);
lean_ctor_set_uint8(v___x_510_, sizeof(void*)*2 + 1, v_responseBody_504_);
lean_ctor_set_uint8(v___x_510_, sizeof(void*)*2 + 2, v___y_509_);
return v___x_510_;
}
else
{
uint8_t v___x_511_; lean_object* v___x_512_; 
v___x_511_ = 0;
v___x_512_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_512_, 0, v___y_508_);
lean_ctor_set(v___x_512_, 1, v___y_507_);
lean_ctor_set_uint8(v___x_512_, sizeof(void*)*2, v_handlerRunning_503_);
lean_ctor_set_uint8(v___x_512_, sizeof(void*)*2 + 1, v_responseBody_504_);
lean_ctor_set_uint8(v___x_512_, sizeof(void*)*2 + 2, v___x_511_);
return v___x_512_;
}
}
v___jp_513_:
{
if (lean_obj_tag(v_state_518_) == 3)
{
lean_dec_ref_known(v_state_518_, 1);
v___y_506_ = v___y_514_;
v___y_507_ = v___y_515_;
v___y_508_ = v___y_516_;
v___y_509_ = v___y_517_;
goto v___jp_505_;
}
else
{
lean_object* v___x_520_; 
lean_dec(v_state_518_);
v___x_520_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_520_, 0, v___y_516_);
lean_ctor_set(v___x_520_, 1, v___y_515_);
lean_ctor_set_uint8(v___x_520_, sizeof(void*)*2, v_handlerRunning_503_);
lean_ctor_set_uint8(v___x_520_, sizeof(void*)*2 + 1, v_responseBody_504_);
lean_ctor_set_uint8(v___x_520_, sizeof(void*)*2 + 2, v___y_519_);
return v___x_520_;
}
}
v___jp_521_:
{
lean_object* v_state_528_; 
v_state_528_ = lean_ctor_get(v___y_526_, 0);
lean_inc(v_state_528_);
lean_dec_ref(v___y_526_);
v___y_514_ = v___y_522_;
v___y_515_ = v___y_523_;
v___y_516_ = v___y_524_;
v___y_517_ = v___y_525_;
v_state_518_ = v_state_528_;
v___y_519_ = v___y_527_;
goto v___jp_513_;
}
v___jp_529_:
{
if (v___y_533_ == 0)
{
lean_object* v___x_536_; 
lean_dec_ref(v___y_534_);
lean_dec_ref(v___y_531_);
v___x_536_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_536_, 0, v___y_532_);
lean_ctor_set(v___x_536_, 1, v___y_535_);
lean_ctor_set_uint8(v___x_536_, sizeof(void*)*2, v_handlerRunning_503_);
lean_ctor_set_uint8(v___x_536_, sizeof(void*)*2 + 1, v_responseBody_504_);
lean_ctor_set_uint8(v___x_536_, sizeof(void*)*2 + 2, v___y_533_);
return v___x_536_;
}
else
{
lean_object* v_state_537_; 
v_state_537_ = lean_ctor_get(v___y_531_, 0);
lean_inc(v_state_537_);
lean_dec_ref(v___y_531_);
switch(lean_obj_tag(v_state_537_))
{
case 4:
{
uint8_t v___x_538_; lean_object* v___x_539_; 
lean_dec_ref(v___y_534_);
v___x_538_ = 0;
v___x_539_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_539_, 0, v___y_532_);
lean_ctor_set(v___x_539_, 1, v___y_535_);
lean_ctor_set_uint8(v___x_539_, sizeof(void*)*2, v_handlerRunning_503_);
lean_ctor_set_uint8(v___x_539_, sizeof(void*)*2 + 1, v_responseBody_504_);
lean_ctor_set_uint8(v___x_539_, sizeof(void*)*2 + 2, v___x_538_);
return v___x_539_;
}
case 5:
{
uint8_t v___x_540_; lean_object* v___x_541_; 
lean_dec_ref(v___y_534_);
v___x_540_ = 0;
v___x_541_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_541_, 0, v___y_532_);
lean_ctor_set(v___x_541_, 1, v___y_535_);
lean_ctor_set_uint8(v___x_541_, sizeof(void*)*2, v_handlerRunning_503_);
lean_ctor_set_uint8(v___x_541_, sizeof(void*)*2 + 1, v_responseBody_504_);
lean_ctor_set_uint8(v___x_541_, sizeof(void*)*2 + 2, v___x_540_);
return v___x_541_;
}
default: 
{
switch(lean_obj_tag(v_state_537_))
{
case 0:
{
uint8_t v___x_542_; 
v___x_542_ = 0;
v___y_522_ = v___y_530_;
v___y_523_ = v___y_535_;
v___y_524_ = v___y_532_;
v___y_525_ = v___y_533_;
v___y_526_ = v___y_534_;
v___y_527_ = v___x_542_;
goto v___jp_521_;
}
case 1:
{
uint8_t v___x_543_; 
v___x_543_ = 0;
v___y_522_ = v___y_530_;
v___y_523_ = v___y_535_;
v___y_524_ = v___y_532_;
v___y_525_ = v___y_533_;
v___y_526_ = v___y_534_;
v___y_527_ = v___x_543_;
goto v___jp_521_;
}
default: 
{
lean_object* v_state_544_; 
lean_dec(v_state_537_);
v_state_544_ = lean_ctor_get(v___y_534_, 0);
lean_inc(v_state_544_);
lean_dec_ref(v___y_534_);
if (lean_obj_tag(v_state_544_) == 3)
{
lean_object* v_body_545_; 
v_body_545_ = lean_ctor_get(v_state_544_, 0);
lean_inc(v_body_545_);
lean_dec_ref_known(v_state_544_, 1);
if (lean_obj_tag(v_body_545_) == 0)
{
lean_object* v_remaining_546_; lean_object* v___x_547_; uint8_t v___x_548_; 
v_remaining_546_ = lean_ctor_get(v_body_545_, 0);
lean_inc(v_remaining_546_);
lean_dec_ref_known(v_body_545_, 1);
v___x_547_ = lean_unsigned_to_nat(0u);
v___x_548_ = lean_nat_dec_eq(v_remaining_546_, v___x_547_);
lean_dec(v_remaining_546_);
if (v___x_548_ == 0)
{
v___y_506_ = v___y_530_;
v___y_507_ = v___y_535_;
v___y_508_ = v___y_532_;
v___y_509_ = v___y_533_;
goto v___jp_505_;
}
else
{
uint8_t v___x_549_; lean_object* v___x_550_; 
v___x_549_ = 0;
v___x_550_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_550_, 0, v___y_532_);
lean_ctor_set(v___x_550_, 1, v___y_535_);
lean_ctor_set_uint8(v___x_550_, sizeof(void*)*2, v_handlerRunning_503_);
lean_ctor_set_uint8(v___x_550_, sizeof(void*)*2 + 1, v_responseBody_504_);
lean_ctor_set_uint8(v___x_550_, sizeof(void*)*2 + 2, v___x_549_);
return v___x_550_;
}
}
else
{
lean_dec(v_body_545_);
v___y_506_ = v___y_530_;
v___y_507_ = v___y_535_;
v___y_508_ = v___y_532_;
v___y_509_ = v___y_533_;
goto v___jp_505_;
}
}
else
{
uint8_t v___x_551_; 
v___x_551_ = 0;
v___y_514_ = v___y_530_;
v___y_515_ = v___y_535_;
v___y_516_ = v___y_532_;
v___y_517_ = v___y_533_;
v_state_518_ = v_state_544_;
v___y_519_ = v___x_551_;
goto v___jp_513_;
}
}
}
}
}
}
}
v___jp_552_:
{
if (v___y_554_ == 0)
{
lean_object* v___x_560_; 
lean_dec(v___y_556_);
v___x_560_ = lean_box(0);
v___y_530_ = v___y_553_;
v___y_531_ = v___y_555_;
v___y_532_ = v___y_559_;
v___y_533_ = v___y_557_;
v___y_534_ = v___y_558_;
v___y_535_ = v___x_560_;
goto v___jp_529_;
}
else
{
v___y_530_ = v___y_553_;
v___y_531_ = v___y_555_;
v___y_532_ = v___y_559_;
v___y_533_ = v___y_557_;
v___y_534_ = v___y_558_;
v___y_535_ = v___y_556_;
goto v___jp_529_;
}
}
v___jp_561_:
{
lean_object* v___x_568_; 
v___x_568_ = lean_box(0);
v___y_553_ = v___y_562_;
v___y_554_ = v___y_563_;
v___y_555_ = v___y_564_;
v___y_556_ = v___y_565_;
v___y_557_ = v___y_566_;
v___y_558_ = v___y_567_;
v___y_559_ = v___x_568_;
goto v___jp_552_;
}
v___jp_569_:
{
lean_object* v___x_577_; 
v___x_577_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_577_, 0, v___y_576_);
v___y_553_ = v___y_570_;
v___y_554_ = v___y_571_;
v___y_555_ = v___y_572_;
v___y_556_ = v___y_573_;
v___y_557_ = v___y_574_;
v___y_558_ = v___y_575_;
v___y_559_ = v___x_577_;
goto v___jp_552_;
}
v___jp_578_:
{
uint8_t v___x_587_; 
v___x_587_ = lean_nat_dec_le(v___y_586_, v___y_582_);
if (v___x_587_ == 0)
{
lean_dec(v___y_586_);
v___y_570_ = v___y_579_;
v___y_571_ = v___y_580_;
v___y_572_ = v___y_581_;
v___y_573_ = v___y_583_;
v___y_574_ = v___y_584_;
v___y_575_ = v___y_585_;
v___y_576_ = v___y_582_;
goto v___jp_569_;
}
else
{
lean_dec(v___y_582_);
v___y_570_ = v___y_579_;
v___y_571_ = v___y_580_;
v___y_572_ = v___y_581_;
v___y_573_ = v___y_583_;
v___y_574_ = v___y_584_;
v___y_575_ = v___y_585_;
v___y_576_ = v___y_586_;
goto v___jp_569_;
}
}
v___jp_588_:
{
if (v___y_590_ == 0)
{
lean_dec(v___y_593_);
lean_dec(v___y_592_);
lean_dec(v_inputWanted_502_);
v___y_562_ = v___y_589_;
v___y_563_ = v___y_590_;
v___y_564_ = v___y_591_;
v___y_565_ = v___y_597_;
v___y_566_ = v___y_594_;
v___y_567_ = v___y_595_;
goto v___jp_561_;
}
else
{
uint8_t v_peerClosed_598_; 
v_peerClosed_598_ = lean_ctor_get_uint8(v___y_595_, sizeof(void*)*7);
if (v_peerClosed_598_ == 0)
{
uint8_t v_inputStopped_599_; 
v_inputStopped_599_ = lean_ctor_get_uint8(v___y_595_, sizeof(void*)*7 + 1);
if (v_inputStopped_599_ == 0)
{
if (v___y_596_ == 0)
{
if (!lean_is_scalar(v_inputWanted_502_))
{
lean_object* v_val_600_; 
v_val_600_ = lean_ctor_get(v_inputWanted_502_, 0);
lean_inc(v_val_600_);
lean_dec_ref_known(v_inputWanted_502_, 1);
if (!lean_is_scalar(v_val_600_))
{
lean_object* v_val_601_; 
lean_dec(v___y_592_);
v_val_601_ = lean_ctor_get(v_val_600_, 0);
lean_inc(v_val_601_);
lean_dec_ref_known(v_val_600_, 1);
v___y_579_ = v___y_589_;
v___y_580_ = v___y_590_;
v___y_581_ = v___y_591_;
v___y_582_ = v___y_593_;
v___y_583_ = v___y_597_;
v___y_584_ = v___y_594_;
v___y_585_ = v___y_595_;
v___y_586_ = v_val_601_;
goto v___jp_578_;
}
else
{
v___y_579_ = v___y_589_;
v___y_580_ = v___y_590_;
v___y_581_ = v___y_591_;
v___y_582_ = v___y_593_;
v___y_583_ = v___y_597_;
v___y_584_ = v___y_594_;
v___y_585_ = v___y_595_;
v___y_586_ = v___y_592_;
goto v___jp_578_;
}
}
else
{
v___y_579_ = v___y_589_;
v___y_580_ = v___y_590_;
v___y_581_ = v___y_591_;
v___y_582_ = v___y_593_;
v___y_583_ = v___y_597_;
v___y_584_ = v___y_594_;
v___y_585_ = v___y_595_;
v___y_586_ = v___y_592_;
goto v___jp_578_;
}
}
else
{
lean_dec(v___y_593_);
lean_dec(v___y_592_);
lean_dec(v_inputWanted_502_);
v___y_562_ = v___y_589_;
v___y_563_ = v___y_590_;
v___y_564_ = v___y_591_;
v___y_565_ = v___y_597_;
v___y_566_ = v___y_594_;
v___y_567_ = v___y_595_;
goto v___jp_561_;
}
}
else
{
lean_dec(v___y_593_);
lean_dec(v___y_592_);
lean_dec(v_inputWanted_502_);
v___y_562_ = v___y_589_;
v___y_563_ = v___y_590_;
v___y_564_ = v___y_591_;
v___y_565_ = v___y_597_;
v___y_566_ = v___y_594_;
v___y_567_ = v___y_595_;
goto v___jp_561_;
}
}
else
{
lean_dec(v___y_593_);
lean_dec(v___y_592_);
lean_dec(v_inputWanted_502_);
v___y_562_ = v___y_589_;
v___y_563_ = v___y_590_;
v___y_564_ = v___y_591_;
v___y_565_ = v___y_597_;
v___y_566_ = v___y_594_;
v___y_567_ = v___y_595_;
goto v___jp_561_;
}
}
}
v___jp_602_:
{
switch(lean_obj_tag(v_timer_501_))
{
case 0:
{
lean_object* v___x_613_; lean_object* v___x_614_; 
v___x_613_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_613_, 0, v___y_604_);
v___x_614_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_614_, 0, v___x_613_);
v___y_589_ = v___y_603_;
v___y_590_ = v___y_605_;
v___y_591_ = v___y_606_;
v___y_592_ = v___y_607_;
v___y_593_ = v___y_608_;
v___y_594_ = v___y_609_;
v___y_595_ = v___y_610_;
v___y_596_ = v___y_611_;
v___y_597_ = v___x_614_;
goto v___jp_588_;
}
case 1:
{
lean_object* v_deadline_615_; lean_object* v___x_617_; uint8_t v_isShared_618_; uint8_t v_isSharedCheck_623_; 
lean_dec(v___y_604_);
v_deadline_615_ = lean_ctor_get(v_timer_501_, 0);
v_isSharedCheck_623_ = !lean_is_exclusive(v_timer_501_);
if (v_isSharedCheck_623_ == 0)
{
v___x_617_ = v_timer_501_;
v_isShared_618_ = v_isSharedCheck_623_;
goto v_resetjp_616_;
}
else
{
lean_inc(v_deadline_615_);
lean_dec(v_timer_501_);
v___x_617_ = lean_box(0);
v_isShared_618_ = v_isSharedCheck_623_;
goto v_resetjp_616_;
}
v_resetjp_616_:
{
lean_object* v___x_620_; 
if (v_isShared_618_ == 0)
{
lean_ctor_set_tag(v___x_617_, 0);
v___x_620_ = v___x_617_;
goto v_reusejp_619_;
}
else
{
lean_object* v_reuseFailAlloc_622_; 
v_reuseFailAlloc_622_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_622_, 0, v_deadline_615_);
v___x_620_ = v_reuseFailAlloc_622_;
goto v_reusejp_619_;
}
v_reusejp_619_:
{
lean_object* v___x_621_; 
v___x_621_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_621_, 0, v___x_620_);
v___y_589_ = v___y_603_;
v___y_590_ = v___y_605_;
v___y_591_ = v___y_606_;
v___y_592_ = v___y_607_;
v___y_593_ = v___y_608_;
v___y_594_ = v___y_609_;
v___y_595_ = v___y_610_;
v___y_596_ = v___y_611_;
v___y_597_ = v___x_621_;
goto v___jp_588_;
}
}
}
case 2:
{
lean_dec(v___y_604_);
if (v___y_612_ == 0)
{
lean_object* v___x_624_; 
lean_dec_ref_known(v_timer_501_, 1);
v___x_624_ = lean_box(0);
v___y_589_ = v___y_603_;
v___y_590_ = v___y_605_;
v___y_591_ = v___y_606_;
v___y_592_ = v___y_607_;
v___y_593_ = v___y_608_;
v___y_594_ = v___y_609_;
v___y_595_ = v___y_610_;
v___y_596_ = v___y_611_;
v___y_597_ = v___x_624_;
goto v___jp_588_;
}
else
{
lean_object* v_timeout_625_; lean_object* v___x_627_; uint8_t v_isShared_628_; uint8_t v_isSharedCheck_633_; 
v_timeout_625_ = lean_ctor_get(v_timer_501_, 0);
v_isSharedCheck_633_ = !lean_is_exclusive(v_timer_501_);
if (v_isSharedCheck_633_ == 0)
{
v___x_627_ = v_timer_501_;
v_isShared_628_ = v_isSharedCheck_633_;
goto v_resetjp_626_;
}
else
{
lean_inc(v_timeout_625_);
lean_dec(v_timer_501_);
v___x_627_ = lean_box(0);
v_isShared_628_ = v_isSharedCheck_633_;
goto v_resetjp_626_;
}
v_resetjp_626_:
{
lean_object* v___x_630_; 
if (v_isShared_628_ == 0)
{
lean_ctor_set_tag(v___x_627_, 1);
v___x_630_ = v___x_627_;
goto v_reusejp_629_;
}
else
{
lean_object* v_reuseFailAlloc_632_; 
v_reuseFailAlloc_632_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_632_, 0, v_timeout_625_);
v___x_630_ = v_reuseFailAlloc_632_;
goto v_reusejp_629_;
}
v_reusejp_629_:
{
lean_object* v___x_631_; 
v___x_631_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_631_, 0, v___x_630_);
v___y_589_ = v___y_603_;
v___y_590_ = v___y_605_;
v___y_591_ = v___y_606_;
v___y_592_ = v___y_607_;
v___y_593_ = v___y_608_;
v___y_594_ = v___y_609_;
v___y_595_ = v___y_610_;
v___y_596_ = v___y_611_;
v___y_597_ = v___x_631_;
goto v___jp_588_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
v___jp_634_:
{
if (!lean_is_scalar(v_inputWanted_502_))
{
uint8_t v___x_646_; 
v___x_646_ = 1;
v___y_603_ = v___y_636_;
v___y_604_ = v___y_635_;
v___y_605_ = v___y_637_;
v___y_606_ = v___y_638_;
v___y_607_ = v___y_641_;
v___y_608_ = v___y_642_;
v___y_609_ = v___y_643_;
v___y_610_ = v___y_644_;
v___y_611_ = v___y_645_;
v___y_612_ = v___x_646_;
goto v___jp_602_;
}
else
{
if (v___y_640_ == 0)
{
v___y_603_ = v___y_636_;
v___y_604_ = v___y_635_;
v___y_605_ = v___y_637_;
v___y_606_ = v___y_638_;
v___y_607_ = v___y_641_;
v___y_608_ = v___y_642_;
v___y_609_ = v___y_643_;
v___y_610_ = v___y_644_;
v___y_611_ = v___y_645_;
v___y_612_ = v___y_639_;
goto v___jp_602_;
}
else
{
v___y_603_ = v___y_636_;
v___y_604_ = v___y_635_;
v___y_605_ = v___y_637_;
v___y_606_ = v___y_638_;
v___y_607_ = v___y_641_;
v___y_608_ = v___y_642_;
v___y_609_ = v___y_643_;
v___y_610_ = v___y_644_;
v___y_611_ = v___y_645_;
v___y_612_ = v___y_640_;
goto v___jp_602_;
}
}
}
v___jp_650_:
{
lean_object* v_input_655_; lean_object* v_keepAliveTimeout_656_; lean_object* v_maximumRecvSize_657_; lean_object* v_defaultPayloadBytes_658_; lean_object* v_array_659_; lean_object* v_idx_660_; lean_object* v___x_661_; lean_object* v___x_662_; uint8_t v___x_663_; 
v_input_655_ = lean_ctor_get(v_reader_647_, 1);
v_keepAliveTimeout_656_ = lean_ctor_get(v_cfg_496_, 5);
lean_inc(v_keepAliveTimeout_656_);
v_maximumRecvSize_657_ = lean_ctor_get(v_cfg_496_, 8);
lean_inc(v_maximumRecvSize_657_);
v_defaultPayloadBytes_658_ = lean_ctor_get(v_cfg_496_, 9);
lean_inc(v_defaultPayloadBytes_658_);
lean_dec_ref(v_cfg_496_);
v_array_659_ = lean_ctor_get(v_input_655_, 0);
v_idx_660_ = lean_ctor_get(v_input_655_, 1);
v___x_661_ = lean_byte_array_size(v_array_659_);
v___x_662_ = lean_nat_sub(v___x_661_, v_idx_660_);
v___x_663_ = lean_nat_dec_le(v_maximumRecvSize_657_, v___x_662_);
lean_dec(v___x_662_);
if (v___x_663_ == 0)
{
v___y_635_ = v_keepAliveTimeout_656_;
v___y_636_ = v_pullBodyStalled_649_;
v___y_637_ = v___y_654_;
v___y_638_ = v_writer_648_;
v___y_639_ = v___y_652_;
v___y_640_ = v___y_651_;
v___y_641_ = v_defaultPayloadBytes_658_;
v___y_642_ = v_maximumRecvSize_657_;
v___y_643_ = v___y_653_;
v___y_644_ = v_reader_647_;
v___y_645_ = v___x_663_;
goto v___jp_634_;
}
else
{
if (!lean_is_scalar(v_inputWanted_502_))
{
uint8_t v___x_664_; 
v___x_664_ = 0;
v___y_635_ = v_keepAliveTimeout_656_;
v___y_636_ = v_pullBodyStalled_649_;
v___y_637_ = v___y_654_;
v___y_638_ = v_writer_648_;
v___y_639_ = v___y_652_;
v___y_640_ = v___y_651_;
v___y_641_ = v_defaultPayloadBytes_658_;
v___y_642_ = v_maximumRecvSize_657_;
v___y_643_ = v___y_653_;
v___y_644_ = v_reader_647_;
v___y_645_ = v___x_664_;
goto v___jp_634_;
}
else
{
v___y_635_ = v_keepAliveTimeout_656_;
v___y_636_ = v_pullBodyStalled_649_;
v___y_637_ = v___y_654_;
v___y_638_ = v_writer_648_;
v___y_639_ = v___y_652_;
v___y_640_ = v___y_651_;
v___y_641_ = v_defaultPayloadBytes_658_;
v___y_642_ = v_maximumRecvSize_657_;
v___y_643_ = v___y_653_;
v___y_644_ = v_reader_647_;
v___y_645_ = v___x_663_;
goto v___jp_634_;
}
}
}
v___jp_665_:
{
if (v___y_667_ == 0)
{
v___y_651_ = v___y_666_;
v___y_652_ = v___y_667_;
v___y_653_ = v___y_668_;
v___y_654_ = v___y_666_;
goto v___jp_650_;
}
else
{
v___y_651_ = v___y_666_;
v___y_652_ = v___y_667_;
v___y_653_ = v___y_668_;
v___y_654_ = v___y_667_;
goto v___jp_650_;
}
}
v___jp_670_:
{
if (v_handlerRunning_503_ == 0)
{
uint8_t v___x_674_; 
v___x_674_ = 1;
v___y_651_ = v___y_673_;
v___y_652_ = v___y_671_;
v___y_653_ = v___y_672_;
v___y_654_ = v___x_674_;
goto v___jp_650_;
}
else
{
if (v_responseBody_504_ == 0)
{
switch(lean_obj_tag(v_state_669_))
{
case 0:
{
v___y_666_ = v___y_673_;
v___y_667_ = v___y_671_;
v___y_668_ = v___y_672_;
goto v___jp_665_;
}
case 1:
{
v___y_666_ = v___y_673_;
v___y_667_ = v___y_671_;
v___y_668_ = v___y_672_;
goto v___jp_665_;
}
default: 
{
v___y_651_ = v___y_673_;
v___y_652_ = v___y_671_;
v___y_653_ = v___y_672_;
v___y_654_ = v_handlerRunning_503_;
goto v___jp_650_;
}
}
}
else
{
v___y_651_ = v___y_673_;
v___y_652_ = v___y_671_;
v___y_653_ = v___y_672_;
v___y_654_ = v_responseBody_504_;
goto v___jp_650_;
}
}
}
v___jp_675_:
{
if (v_pullBodyStalled_649_ == 0)
{
v___y_671_ = v___y_676_;
v___y_672_ = v___y_677_;
v___y_673_ = v_pullBodyStalled_649_;
goto v___jp_670_;
}
else
{
v___y_671_ = v___y_676_;
v___y_672_ = v___y_677_;
v___y_673_ = v___y_677_;
goto v___jp_670_;
}
}
v___jp_678_:
{
lean_object* v_state_682_; 
v_state_682_ = lean_ctor_get(v_reader_647_, 0);
if (lean_obj_tag(v_state_682_) == 3)
{
v___y_676_ = v___y_679_;
v___y_677_ = v___y_680_;
goto v___jp_675_;
}
else
{
if (v___y_681_ == 0)
{
v___y_671_ = v___y_679_;
v___y_672_ = v___y_680_;
v___y_673_ = v___y_680_;
goto v___jp_670_;
}
else
{
v___y_676_ = v___y_679_;
v___y_677_ = v___y_680_;
goto v___jp_675_;
}
}
}
v___jp_683_:
{
if (v___y_684_ == 0)
{
v___y_671_ = v___y_684_;
v___y_672_ = v___y_684_;
v___y_673_ = v___y_684_;
goto v___jp_670_;
}
else
{
switch(lean_obj_tag(v_state_669_))
{
case 4:
{
v___y_671_ = v_bodyInterested_499_;
v___y_672_ = v___y_684_;
v___y_673_ = v___y_684_;
goto v___jp_670_;
}
case 5:
{
v___y_671_ = v_bodyInterested_499_;
v___y_672_ = v___y_684_;
v___y_673_ = v___y_684_;
goto v___jp_670_;
}
default: 
{
switch(lean_obj_tag(v_state_669_))
{
case 0:
{
uint8_t v___x_685_; 
v___x_685_ = 0;
v___y_679_ = v_bodyInterested_499_;
v___y_680_ = v___y_684_;
v___y_681_ = v___x_685_;
goto v___jp_678_;
}
case 1:
{
uint8_t v___x_686_; 
v___x_686_ = 0;
v___y_679_ = v_bodyInterested_499_;
v___y_680_ = v___y_684_;
v___y_681_ = v___x_686_;
goto v___jp_678_;
}
default: 
{
lean_object* v_state_687_; 
v_state_687_ = lean_ctor_get(v_reader_647_, 0);
if (lean_obj_tag(v_state_687_) == 3)
{
lean_object* v_body_688_; 
v_body_688_ = lean_ctor_get(v_state_687_, 0);
if (lean_obj_tag(v_body_688_) == 0)
{
lean_object* v_remaining_689_; lean_object* v___x_690_; uint8_t v___x_691_; 
v_remaining_689_ = lean_ctor_get(v_body_688_, 0);
v___x_690_ = lean_unsigned_to_nat(0u);
v___x_691_ = lean_nat_dec_eq(v_remaining_689_, v___x_690_);
if (v___x_691_ == 0)
{
v___y_679_ = v_bodyInterested_499_;
v___y_680_ = v___y_684_;
v___y_681_ = v___x_691_;
goto v___jp_678_;
}
else
{
v___y_671_ = v_bodyInterested_499_;
v___y_672_ = v___y_684_;
v___y_673_ = v___y_684_;
goto v___jp_670_;
}
}
else
{
uint8_t v___x_692_; 
v___x_692_ = 0;
v___y_679_ = v_bodyInterested_499_;
v___y_680_ = v___y_684_;
v___y_681_ = v___x_692_;
goto v___jp_678_;
}
}
else
{
uint8_t v___x_693_; 
v___x_693_ = 0;
v___y_679_ = v_bodyInterested_499_;
v___y_680_ = v___y_684_;
v___y_681_ = v___x_693_;
goto v___jp_678_;
}
}
}
}
}
}
}
v___jp_694_:
{
lean_object* v_state_696_; 
v_state_696_ = lean_ctor_get(v_reader_647_, 0);
if (lean_obj_tag(v_state_696_) == 3)
{
v___y_684_ = v_bodyOpen_498_;
goto v___jp_683_;
}
else
{
if (v___y_695_ == 0)
{
v___y_671_ = v___y_695_;
v___y_672_ = v___y_695_;
v___y_673_ = v___y_695_;
goto v___jp_670_;
}
else
{
v___y_684_ = v_bodyOpen_498_;
goto v___jp_683_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_sources___boxed(lean_object* v_cfg_709_, lean_object* v_s_710_, lean_object* v_bodyOpen_711_, lean_object* v_bodyInterested_712_){
_start:
{
uint8_t v_bodyOpen_boxed_713_; uint8_t v_bodyInterested_boxed_714_; lean_object* v_res_715_; 
v_bodyOpen_boxed_713_ = lean_unbox(v_bodyOpen_711_);
v_bodyInterested_boxed_714_ = lean_unbox(v_bodyInterested_712_);
v_res_715_ = l_Std_Http_Server_Driver_sources(v_cfg_709_, v_s_710_, v_bodyOpen_boxed_713_, v_bodyInterested_boxed_714_);
return v_res_715_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Server_Driver_writesBody(lean_object* v_s_716_, lean_object* v_head_717_, lean_object* v_size_718_){
_start:
{
lean_object* v_machine_719_; lean_object* v_writer_720_; lean_object* v_state_721_; 
v_machine_719_ = lean_ctor_get(v_s_716_, 0);
lean_inc_ref(v_machine_719_);
lean_dec_ref(v_s_716_);
v_writer_720_ = lean_ctor_get(v_machine_719_, 1);
v_state_721_ = lean_ctor_get(v_writer_720_, 0);
if (lean_obj_tag(v_state_721_) == 1)
{
lean_object* v___x_722_; lean_object* v_writer_723_; lean_object* v_framing_724_; 
v___x_722_ = l_Std_Http_Protocol_H1_Machine_sendResponse(v_machine_719_, v_head_717_, v_size_718_);
v_writer_723_ = lean_ctor_get(v___x_722_, 1);
lean_inc_ref(v_writer_723_);
lean_dec_ref(v___x_722_);
v_framing_724_ = lean_ctor_get(v_writer_723_, 1);
lean_inc(v_framing_724_);
lean_dec_ref(v_writer_723_);
if (lean_obj_tag(v_framing_724_) == 2)
{
uint8_t v___x_725_; 
lean_dec_ref_known(v_framing_724_, 1);
v___x_725_ = 0;
return v___x_725_;
}
else
{
uint8_t v___x_726_; 
lean_dec(v_framing_724_);
v___x_726_ = 1;
return v___x_726_;
}
}
else
{
uint8_t v___x_727_; 
lean_dec_ref(v_machine_719_);
lean_dec(v_size_718_);
lean_dec_ref(v_head_717_);
v___x_727_ = 0;
return v___x_727_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_writesBody___boxed(lean_object* v_s_728_, lean_object* v_head_729_, lean_object* v_size_730_){
_start:
{
uint8_t v_res_731_; lean_object* v_r_732_; 
v_res_731_ = l_Std_Http_Server_Driver_writesBody(v_s_728_, v_head_729_, v_size_730_);
v_r_732_ = lean_box(v_res_731_);
return v_r_732_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Server_Driver_peerMayStillSend(lean_object* v_s_733_){
_start:
{
lean_object* v_machine_734_; lean_object* v_timer_735_; uint8_t v_requestEnded_736_; lean_object* v_reader_737_; lean_object* v_error_738_; uint8_t v___y_740_; 
v_machine_734_ = lean_ctor_get(v_s_733_, 0);
v_timer_735_ = lean_ctor_get(v_s_733_, 2);
v_requestEnded_736_ = lean_ctor_get_uint8(v_s_733_, sizeof(void*)*6 + 2);
v_reader_737_ = lean_ctor_get(v_machine_734_, 0);
v_error_738_ = lean_ctor_get(v_machine_734_, 6);
if (!lean_is_scalar(v_error_738_))
{
uint8_t v___x_754_; 
v___x_754_ = 1;
v___y_740_ = v___x_754_;
goto v___jp_739_;
}
else
{
lean_object* v_input_745_; lean_object* v_state_746_; lean_object* v_array_747_; lean_object* v_idx_748_; lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___x_751_; uint8_t v___x_752_; 
v_input_745_ = lean_ctor_get(v_reader_737_, 1);
v_state_746_ = lean_ctor_get(v_reader_737_, 0);
v_array_747_ = lean_ctor_get(v_input_745_, 0);
v_idx_748_ = lean_ctor_get(v_input_745_, 1);
v___x_749_ = lean_unsigned_to_nat(0u);
v___x_750_ = lean_byte_array_size(v_array_747_);
v___x_751_ = lean_nat_sub(v___x_750_, v_idx_748_);
v___x_752_ = lean_nat_dec_lt(v___x_749_, v___x_751_);
lean_dec(v___x_751_);
if (v___x_752_ == 0)
{
if (lean_obj_tag(v_state_746_) == 3)
{
uint8_t v___x_753_; 
v___x_753_ = 1;
v___y_740_ = v___x_753_;
goto v___jp_739_;
}
else
{
v___y_740_ = v___x_752_;
goto v___jp_739_;
}
}
else
{
v___y_740_ = v___x_752_;
goto v___jp_739_;
}
}
v___jp_739_:
{
uint8_t v_peerClosed_741_; 
v_peerClosed_741_ = lean_ctor_get_uint8(v_reader_737_, sizeof(void*)*7);
if (v_peerClosed_741_ == 0)
{
if (v_requestEnded_736_ == 0)
{
uint8_t v___x_742_; 
v___x_742_ = 1;
return v___x_742_;
}
else
{
uint8_t v_inputStopped_743_; 
v_inputStopped_743_ = lean_ctor_get_uint8(v_reader_737_, sizeof(void*)*7 + 1);
if (v_inputStopped_743_ == 0)
{
if (v___y_740_ == 0)
{
if (lean_obj_tag(v_timer_735_) == 2)
{
return v_requestEnded_736_;
}
else
{
return v_peerClosed_741_;
}
}
else
{
return v___y_740_;
}
}
else
{
if (lean_obj_tag(v_timer_735_) == 2)
{
return v_requestEnded_736_;
}
else
{
return v_peerClosed_741_;
}
}
}
}
else
{
uint8_t v___x_744_; 
v___x_744_ = 0;
return v___x_744_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_peerMayStillSend___boxed(lean_object* v_s_755_){
_start:
{
uint8_t v_res_756_; lean_object* v_r_757_; 
v_res_756_ = l_Std_Http_Server_Driver_peerMayStillSend(v_s_755_);
lean_dec_ref(v_s_755_);
v_r_757_ = lean_box(v_res_756_);
return v_r_757_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_needsWrittenOutput(lean_object* v_x_758_){
_start:
{
switch(lean_obj_tag(v_x_758_))
{
case 0:
{
lean_object* v_head_759_; uint8_t v_method_760_; uint8_t v___x_761_; 
v_head_759_ = lean_ctor_get(v_x_758_, 0);
v_method_760_ = lean_ctor_get_uint8(v_head_759_, sizeof(void*)*2);
v___x_761_ = l_Std_Http_Method_isSafe(v_method_760_);
if (v___x_761_ == 0)
{
uint8_t v___x_762_; 
v___x_762_ = 1;
return v___x_762_;
}
else
{
uint8_t v___x_763_; 
v___x_763_ = 0;
return v___x_763_;
}
}
case 7:
{
uint8_t v___x_764_; 
v___x_764_ = 1;
return v___x_764_;
}
default: 
{
uint8_t v___x_765_; 
v___x_765_ = 0;
return v___x_765_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_needsWrittenOutput___boxed(lean_object* v_x_766_){
_start:
{
uint8_t v_res_767_; lean_object* v_r_768_; 
v_res_767_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_needsWrittenOutput(v_x_766_);
lean_dec(v_x_766_);
v_r_768_ = lean_box(v_res_767_);
return v_r_768_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_finish(lean_object* v_s_782_, lean_object* v_cmds_783_){
_start:
{
lean_object* v_machine_784_; lean_object* v_timer_785_; lean_object* v_inputWanted_786_; uint8_t v_handlerRunning_787_; uint8_t v_responseBody_788_; lean_object* v_pendingHead_789_; uint8_t v_requestEnded_790_; lean_object* v_dateSecond_791_; lean_object* v___x_793_; uint8_t v_isShared_794_; uint8_t v_isSharedCheck_802_; 
v_machine_784_ = lean_ctor_get(v_s_782_, 0);
v_timer_785_ = lean_ctor_get(v_s_782_, 2);
v_inputWanted_786_ = lean_ctor_get(v_s_782_, 3);
v_handlerRunning_787_ = lean_ctor_get_uint8(v_s_782_, sizeof(void*)*6);
v_responseBody_788_ = lean_ctor_get_uint8(v_s_782_, sizeof(void*)*6 + 1);
v_pendingHead_789_ = lean_ctor_get(v_s_782_, 4);
v_requestEnded_790_ = lean_ctor_get_uint8(v_s_782_, sizeof(void*)*6 + 2);
v_dateSecond_791_ = lean_ctor_get(v_s_782_, 5);
v_isSharedCheck_802_ = !lean_is_exclusive(v_s_782_);
if (v_isSharedCheck_802_ == 0)
{
lean_object* v_unused_803_; 
v_unused_803_ = lean_ctor_get(v_s_782_, 1);
lean_dec(v_unused_803_);
v___x_793_ = v_s_782_;
v_isShared_794_ = v_isSharedCheck_802_;
goto v_resetjp_792_;
}
else
{
lean_inc(v_dateSecond_791_);
lean_inc(v_pendingHead_789_);
lean_inc(v_inputWanted_786_);
lean_inc(v_timer_785_);
lean_inc(v_machine_784_);
lean_dec(v_s_782_);
v___x_793_ = lean_box(0);
v_isShared_794_ = v_isSharedCheck_802_;
goto v_resetjp_792_;
}
v_resetjp_792_:
{
lean_object* v___x_795_; lean_object* v___x_797_; 
v___x_795_ = lean_box(4);
if (v_isShared_794_ == 0)
{
lean_ctor_set(v___x_793_, 1, v___x_795_);
v___x_797_ = v___x_793_;
goto v_reusejp_796_;
}
else
{
lean_object* v_reuseFailAlloc_801_; 
v_reuseFailAlloc_801_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_801_, 0, v_machine_784_);
lean_ctor_set(v_reuseFailAlloc_801_, 1, v___x_795_);
lean_ctor_set(v_reuseFailAlloc_801_, 2, v_timer_785_);
lean_ctor_set(v_reuseFailAlloc_801_, 3, v_inputWanted_786_);
lean_ctor_set(v_reuseFailAlloc_801_, 4, v_pendingHead_789_);
lean_ctor_set(v_reuseFailAlloc_801_, 5, v_dateSecond_791_);
lean_ctor_set_uint8(v_reuseFailAlloc_801_, sizeof(void*)*6, v_handlerRunning_787_);
lean_ctor_set_uint8(v_reuseFailAlloc_801_, sizeof(void*)*6 + 1, v_responseBody_788_);
lean_ctor_set_uint8(v_reuseFailAlloc_801_, sizeof(void*)*6 + 2, v_requestEnded_790_);
v___x_797_ = v_reuseFailAlloc_801_;
goto v_reusejp_796_;
}
v_reusejp_796_:
{
lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; 
v___x_798_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_finish___closed__2));
v___x_799_ = l_Array_append___redArg(v_cmds_783_, v___x_798_);
v___x_800_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_800_, 0, v___x_797_);
lean_ctor_set(v___x_800_, 1, v___x_799_);
return v___x_800_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_abortWith(lean_object* v_s_804_, lean_object* v_status_805_, lean_object* v_cmds_806_){
_start:
{
lean_object* v_machine_807_; lean_object* v_stage_808_; lean_object* v_timer_809_; lean_object* v_inputWanted_810_; uint8_t v_responseBody_811_; lean_object* v_pendingHead_812_; uint8_t v_requestEnded_813_; lean_object* v_dateSecond_814_; lean_object* v___x_816_; uint8_t v_isShared_817_; uint8_t v_isSharedCheck_827_; 
v_machine_807_ = lean_ctor_get(v_s_804_, 0);
v_stage_808_ = lean_ctor_get(v_s_804_, 1);
v_timer_809_ = lean_ctor_get(v_s_804_, 2);
v_inputWanted_810_ = lean_ctor_get(v_s_804_, 3);
v_responseBody_811_ = lean_ctor_get_uint8(v_s_804_, sizeof(void*)*6 + 1);
v_pendingHead_812_ = lean_ctor_get(v_s_804_, 4);
v_requestEnded_813_ = lean_ctor_get_uint8(v_s_804_, sizeof(void*)*6 + 2);
v_dateSecond_814_ = lean_ctor_get(v_s_804_, 5);
v_isSharedCheck_827_ = !lean_is_exclusive(v_s_804_);
if (v_isSharedCheck_827_ == 0)
{
v___x_816_ = v_s_804_;
v_isShared_817_ = v_isSharedCheck_827_;
goto v_resetjp_815_;
}
else
{
lean_inc(v_dateSecond_814_);
lean_inc(v_pendingHead_812_);
lean_inc(v_inputWanted_810_);
lean_inc(v_timer_809_);
lean_inc(v_stage_808_);
lean_inc(v_machine_807_);
lean_dec(v_s_804_);
v___x_816_ = lean_box(0);
v_isShared_817_ = v_isSharedCheck_827_;
goto v_resetjp_815_;
}
v_resetjp_815_:
{
lean_object* v___x_818_; uint8_t v___x_819_; lean_object* v___x_821_; 
v___x_818_ = l_Std_Http_Protocol_H1_Machine_closeWithError(v_machine_807_, v_status_805_);
v___x_819_ = 0;
if (v_isShared_817_ == 0)
{
lean_ctor_set(v___x_816_, 0, v___x_818_);
v___x_821_ = v___x_816_;
goto v_reusejp_820_;
}
else
{
lean_object* v_reuseFailAlloc_826_; 
v_reuseFailAlloc_826_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_826_, 0, v___x_818_);
lean_ctor_set(v_reuseFailAlloc_826_, 1, v_stage_808_);
lean_ctor_set(v_reuseFailAlloc_826_, 2, v_timer_809_);
lean_ctor_set(v_reuseFailAlloc_826_, 3, v_inputWanted_810_);
lean_ctor_set(v_reuseFailAlloc_826_, 4, v_pendingHead_812_);
lean_ctor_set(v_reuseFailAlloc_826_, 5, v_dateSecond_814_);
lean_ctor_set_uint8(v_reuseFailAlloc_826_, sizeof(void*)*6 + 2, v_requestEnded_813_);
v___x_821_ = v_reuseFailAlloc_826_;
goto v_reusejp_820_;
}
v_reusejp_820_:
{
lean_ctor_set_uint8(v___x_821_, sizeof(void*)*6, v___x_819_);
lean_ctor_set_uint8(v___x_821_, sizeof(void*)*6 + 1, v___x_819_);
if (v_responseBody_811_ == 0)
{
lean_object* v___x_822_; 
v___x_822_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_822_, 0, v___x_821_);
lean_ctor_set(v___x_822_, 1, v_cmds_806_);
return v___x_822_;
}
else
{
lean_object* v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; 
v___x_823_ = lean_box(9);
v___x_824_ = lean_array_push(v_cmds_806_, v___x_823_);
v___x_825_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_825_, 0, v___x_821_);
lean_ctor_set(v___x_825_, 1, v___x_824_);
return v___x_825_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_endPass(lean_object* v_s_828_, lean_object* v_cmds_829_){
_start:
{
uint8_t v___y_831_; lean_object* v___y_832_; lean_object* v___y_833_; uint8_t v___y_834_; lean_object* v___y_835_; lean_object* v___y_836_; uint8_t v___y_837_; lean_object* v___y_838_; lean_object* v___y_839_; lean_object* v___y_840_; uint8_t v___y_844_; lean_object* v___y_845_; lean_object* v___y_846_; uint8_t v___y_847_; lean_object* v___y_848_; lean_object* v___y_849_; uint8_t v___y_850_; lean_object* v___y_851_; lean_object* v___y_852_; uint8_t v___y_855_; lean_object* v___y_856_; lean_object* v___y_857_; uint8_t v___y_858_; lean_object* v___y_859_; lean_object* v___y_860_; uint8_t v___y_861_; lean_object* v___y_862_; lean_object* v___y_863_; uint8_t v___y_866_; lean_object* v___y_867_; lean_object* v___y_868_; uint8_t v___y_869_; lean_object* v___y_870_; lean_object* v___y_871_; uint8_t v___y_872_; lean_object* v___y_873_; lean_object* v_state_874_; lean_object* v___y_875_; uint8_t v___y_876_; uint8_t v___y_878_; lean_object* v___y_879_; lean_object* v___y_880_; uint8_t v___y_881_; lean_object* v___y_882_; lean_object* v___y_883_; uint8_t v___y_884_; lean_object* v___y_885_; lean_object* v_reader_886_; lean_object* v___y_887_; uint8_t v___y_888_; lean_object* v_machine_891_; lean_object* v_timer_892_; lean_object* v_inputWanted_893_; uint8_t v_handlerRunning_894_; uint8_t v_responseBody_895_; lean_object* v_pendingHead_896_; uint8_t v_requestEnded_897_; lean_object* v_dateSecond_898_; lean_object* v_snd_899_; lean_object* v_pendingHead_910_; 
v_pendingHead_910_ = lean_ctor_get(v_s_828_, 4);
lean_inc(v_pendingHead_910_);
if (!lean_is_scalar(v_pendingHead_910_))
{
lean_object* v_machine_918_; lean_object* v_timer_919_; lean_object* v_inputWanted_920_; uint8_t v_responseBody_921_; uint8_t v_requestEnded_922_; lean_object* v_dateSecond_923_; lean_object* v_val_924_; lean_object* v___x_926_; uint8_t v_isShared_927_; uint8_t v_isSharedCheck_934_; 
v_machine_918_ = lean_ctor_get(v_s_828_, 0);
lean_inc_ref(v_machine_918_);
v_timer_919_ = lean_ctor_get(v_s_828_, 2);
lean_inc(v_timer_919_);
v_inputWanted_920_ = lean_ctor_get(v_s_828_, 3);
lean_inc(v_inputWanted_920_);
v_responseBody_921_ = lean_ctor_get_uint8(v_s_828_, sizeof(void*)*6 + 1);
v_requestEnded_922_ = lean_ctor_get_uint8(v_s_828_, sizeof(void*)*6 + 2);
v_dateSecond_923_ = lean_ctor_get(v_s_828_, 5);
lean_inc(v_dateSecond_923_);
lean_dec_ref(v_s_828_);
v_val_924_ = lean_ctor_get(v_pendingHead_910_, 0);
v_isSharedCheck_934_ = !lean_is_exclusive(v_pendingHead_910_);
if (v_isSharedCheck_934_ == 0)
{
v___x_926_ = v_pendingHead_910_;
v_isShared_927_ = v_isSharedCheck_934_;
goto v_resetjp_925_;
}
else
{
lean_inc(v_val_924_);
lean_dec(v_pendingHead_910_);
v___x_926_ = lean_box(0);
v_isShared_927_ = v_isSharedCheck_934_;
goto v_resetjp_925_;
}
v_resetjp_925_:
{
uint8_t v___x_928_; lean_object* v___x_929_; lean_object* v___x_931_; 
v___x_928_ = 1;
v___x_929_ = lean_box(0);
if (v_isShared_927_ == 0)
{
lean_ctor_set_tag(v___x_926_, 3);
v___x_931_ = v___x_926_;
goto v_reusejp_930_;
}
else
{
lean_object* v_reuseFailAlloc_933_; 
v_reuseFailAlloc_933_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_933_, 0, v_val_924_);
v___x_931_ = v_reuseFailAlloc_933_;
goto v_reusejp_930_;
}
v_reusejp_930_:
{
lean_object* v___x_932_; 
v___x_932_ = lean_array_push(v_cmds_829_, v___x_931_);
v_machine_891_ = v_machine_918_;
v_timer_892_ = v_timer_919_;
v_inputWanted_893_ = v_inputWanted_920_;
v_handlerRunning_894_ = v___x_928_;
v_responseBody_895_ = v_responseBody_921_;
v_pendingHead_896_ = v___x_929_;
v_requestEnded_897_ = v_requestEnded_922_;
v_dateSecond_898_ = v_dateSecond_923_;
v_snd_899_ = v___x_932_;
goto v___jp_890_;
}
}
}
else
{
lean_object* v_machine_911_; lean_object* v_timer_912_; lean_object* v_inputWanted_913_; uint8_t v_handlerRunning_914_; uint8_t v_responseBody_915_; uint8_t v_requestEnded_916_; lean_object* v_dateSecond_917_; 
v_machine_911_ = lean_ctor_get(v_s_828_, 0);
lean_inc_ref(v_machine_911_);
v_timer_912_ = lean_ctor_get(v_s_828_, 2);
lean_inc(v_timer_912_);
v_inputWanted_913_ = lean_ctor_get(v_s_828_, 3);
lean_inc(v_inputWanted_913_);
v_handlerRunning_914_ = lean_ctor_get_uint8(v_s_828_, sizeof(void*)*6);
v_responseBody_915_ = lean_ctor_get_uint8(v_s_828_, sizeof(void*)*6 + 1);
v_requestEnded_916_ = lean_ctor_get_uint8(v_s_828_, sizeof(void*)*6 + 2);
v_dateSecond_917_ = lean_ctor_get(v_s_828_, 5);
lean_inc(v_dateSecond_917_);
lean_dec_ref(v_s_828_);
v_machine_891_ = v_machine_911_;
v_timer_892_ = v_timer_912_;
v_inputWanted_893_ = v_inputWanted_913_;
v_handlerRunning_894_ = v_handlerRunning_914_;
v_responseBody_895_ = v_responseBody_915_;
v_pendingHead_896_ = v_pendingHead_910_;
v_requestEnded_897_ = v_requestEnded_916_;
v_dateSecond_898_ = v_dateSecond_917_;
v_snd_899_ = v_cmds_829_;
goto v___jp_890_;
}
v___jp_830_:
{
lean_object* v___x_841_; lean_object* v___x_842_; 
lean_inc(v___y_840_);
v___x_841_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_841_, 0, v___y_838_);
lean_ctor_set(v___x_841_, 1, v___y_840_);
lean_ctor_set(v___x_841_, 2, v___y_833_);
lean_ctor_set(v___x_841_, 3, v___y_836_);
lean_ctor_set(v___x_841_, 4, v___y_832_);
lean_ctor_set(v___x_841_, 5, v___y_839_);
lean_ctor_set_uint8(v___x_841_, sizeof(void*)*6, v___y_831_);
lean_ctor_set_uint8(v___x_841_, sizeof(void*)*6 + 1, v___y_837_);
lean_ctor_set_uint8(v___x_841_, sizeof(void*)*6 + 2, v___y_834_);
v___x_842_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_842_, 0, v___x_841_);
lean_ctor_set(v___x_842_, 1, v___y_835_);
return v___x_842_;
}
v___jp_843_:
{
lean_object* v___x_853_; 
v___x_853_ = lean_box(0);
v___y_831_ = v___y_844_;
v___y_832_ = v___y_846_;
v___y_833_ = v___y_845_;
v___y_834_ = v___y_847_;
v___y_835_ = v___y_848_;
v___y_836_ = v___y_849_;
v___y_837_ = v___y_850_;
v___y_838_ = v___y_851_;
v___y_839_ = v___y_852_;
v___y_840_ = v___x_853_;
goto v___jp_830_;
}
v___jp_854_:
{
lean_object* v___x_864_; 
v___x_864_ = lean_box(3);
v___y_831_ = v___y_855_;
v___y_832_ = v___y_857_;
v___y_833_ = v___y_856_;
v___y_834_ = v___y_858_;
v___y_835_ = v___y_859_;
v___y_836_ = v___y_860_;
v___y_837_ = v___y_861_;
v___y_838_ = v___y_862_;
v___y_839_ = v___y_863_;
v___y_840_ = v___x_864_;
goto v___jp_830_;
}
v___jp_865_:
{
if (lean_obj_tag(v_state_874_) == 3)
{
lean_dec_ref_known(v_state_874_, 1);
v___y_855_ = v___y_866_;
v___y_856_ = v___y_868_;
v___y_857_ = v___y_867_;
v___y_858_ = v___y_869_;
v___y_859_ = v___y_870_;
v___y_860_ = v___y_871_;
v___y_861_ = v___y_872_;
v___y_862_ = v___y_873_;
v___y_863_ = v___y_875_;
goto v___jp_854_;
}
else
{
lean_dec(v_state_874_);
if (v___y_876_ == 0)
{
v___y_844_ = v___y_866_;
v___y_845_ = v___y_868_;
v___y_846_ = v___y_867_;
v___y_847_ = v___y_869_;
v___y_848_ = v___y_870_;
v___y_849_ = v___y_871_;
v___y_850_ = v___y_872_;
v___y_851_ = v___y_873_;
v___y_852_ = v___y_875_;
goto v___jp_843_;
}
else
{
v___y_855_ = v___y_866_;
v___y_856_ = v___y_868_;
v___y_857_ = v___y_867_;
v___y_858_ = v___y_869_;
v___y_859_ = v___y_870_;
v___y_860_ = v___y_871_;
v___y_861_ = v___y_872_;
v___y_862_ = v___y_873_;
v___y_863_ = v___y_875_;
goto v___jp_854_;
}
}
}
v___jp_877_:
{
lean_object* v_state_889_; 
v_state_889_ = lean_ctor_get(v_reader_886_, 0);
lean_inc(v_state_889_);
lean_dec_ref(v_reader_886_);
v___y_866_ = v___y_878_;
v___y_867_ = v___y_879_;
v___y_868_ = v___y_880_;
v___y_869_ = v___y_881_;
v___y_870_ = v___y_882_;
v___y_871_ = v___y_883_;
v___y_872_ = v___y_884_;
v___y_873_ = v___y_885_;
v_state_874_ = v_state_889_;
v___y_875_ = v___y_887_;
v___y_876_ = v___y_888_;
goto v___jp_865_;
}
v___jp_890_:
{
if (!lean_is_scalar(v_inputWanted_893_))
{
v___y_855_ = v_handlerRunning_894_;
v___y_856_ = v_timer_892_;
v___y_857_ = v_pendingHead_896_;
v___y_858_ = v_requestEnded_897_;
v___y_859_ = v_snd_899_;
v___y_860_ = v_inputWanted_893_;
v___y_861_ = v_responseBody_895_;
v___y_862_ = v_machine_891_;
v___y_863_ = v_dateSecond_898_;
goto v___jp_854_;
}
else
{
if (v_handlerRunning_894_ == 0)
{
if (v_responseBody_895_ == 0)
{
lean_object* v_writer_900_; lean_object* v_state_901_; 
v_writer_900_ = lean_ctor_get(v_machine_891_, 1);
v_state_901_ = lean_ctor_get(v_writer_900_, 0);
switch(lean_obj_tag(v_state_901_))
{
case 4:
{
v___y_844_ = v_handlerRunning_894_;
v___y_845_ = v_timer_892_;
v___y_846_ = v_pendingHead_896_;
v___y_847_ = v_requestEnded_897_;
v___y_848_ = v_snd_899_;
v___y_849_ = v_inputWanted_893_;
v___y_850_ = v_responseBody_895_;
v___y_851_ = v_machine_891_;
v___y_852_ = v_dateSecond_898_;
goto v___jp_843_;
}
case 5:
{
v___y_844_ = v_handlerRunning_894_;
v___y_845_ = v_timer_892_;
v___y_846_ = v_pendingHead_896_;
v___y_847_ = v_requestEnded_897_;
v___y_848_ = v_snd_899_;
v___y_849_ = v_inputWanted_893_;
v___y_850_ = v_responseBody_895_;
v___y_851_ = v_machine_891_;
v___y_852_ = v_dateSecond_898_;
goto v___jp_843_;
}
default: 
{
switch(lean_obj_tag(v_state_901_))
{
case 0:
{
lean_object* v_reader_902_; 
v_reader_902_ = lean_ctor_get(v_machine_891_, 0);
lean_inc_ref(v_reader_902_);
v___y_878_ = v_handlerRunning_894_;
v___y_879_ = v_pendingHead_896_;
v___y_880_ = v_timer_892_;
v___y_881_ = v_requestEnded_897_;
v___y_882_ = v_snd_899_;
v___y_883_ = v_inputWanted_893_;
v___y_884_ = v_responseBody_895_;
v___y_885_ = v_machine_891_;
v_reader_886_ = v_reader_902_;
v___y_887_ = v_dateSecond_898_;
v___y_888_ = v_responseBody_895_;
goto v___jp_877_;
}
case 1:
{
lean_object* v_reader_903_; 
v_reader_903_ = lean_ctor_get(v_machine_891_, 0);
lean_inc_ref(v_reader_903_);
v___y_878_ = v_handlerRunning_894_;
v___y_879_ = v_pendingHead_896_;
v___y_880_ = v_timer_892_;
v___y_881_ = v_requestEnded_897_;
v___y_882_ = v_snd_899_;
v___y_883_ = v_inputWanted_893_;
v___y_884_ = v_responseBody_895_;
v___y_885_ = v_machine_891_;
v_reader_886_ = v_reader_903_;
v___y_887_ = v_dateSecond_898_;
v___y_888_ = v_responseBody_895_;
goto v___jp_877_;
}
default: 
{
lean_object* v_reader_904_; lean_object* v_state_905_; 
v_reader_904_ = lean_ctor_get(v_machine_891_, 0);
v_state_905_ = lean_ctor_get(v_reader_904_, 0);
if (lean_obj_tag(v_state_905_) == 3)
{
lean_object* v_body_906_; 
v_body_906_ = lean_ctor_get(v_state_905_, 0);
if (lean_obj_tag(v_body_906_) == 0)
{
lean_object* v_remaining_907_; lean_object* v___x_908_; uint8_t v___x_909_; 
v_remaining_907_ = lean_ctor_get(v_body_906_, 0);
v___x_908_ = lean_unsigned_to_nat(0u);
v___x_909_ = lean_nat_dec_eq(v_remaining_907_, v___x_908_);
if (v___x_909_ == 0)
{
v___y_855_ = v_handlerRunning_894_;
v___y_856_ = v_timer_892_;
v___y_857_ = v_pendingHead_896_;
v___y_858_ = v_requestEnded_897_;
v___y_859_ = v_snd_899_;
v___y_860_ = v_inputWanted_893_;
v___y_861_ = v_responseBody_895_;
v___y_862_ = v_machine_891_;
v___y_863_ = v_dateSecond_898_;
goto v___jp_854_;
}
else
{
v___y_844_ = v_handlerRunning_894_;
v___y_845_ = v_timer_892_;
v___y_846_ = v_pendingHead_896_;
v___y_847_ = v_requestEnded_897_;
v___y_848_ = v_snd_899_;
v___y_849_ = v_inputWanted_893_;
v___y_850_ = v_responseBody_895_;
v___y_851_ = v_machine_891_;
v___y_852_ = v_dateSecond_898_;
goto v___jp_843_;
}
}
else
{
v___y_855_ = v_handlerRunning_894_;
v___y_856_ = v_timer_892_;
v___y_857_ = v_pendingHead_896_;
v___y_858_ = v_requestEnded_897_;
v___y_859_ = v_snd_899_;
v___y_860_ = v_inputWanted_893_;
v___y_861_ = v_responseBody_895_;
v___y_862_ = v_machine_891_;
v___y_863_ = v_dateSecond_898_;
goto v___jp_854_;
}
}
else
{
lean_inc(v_state_905_);
v___y_866_ = v_handlerRunning_894_;
v___y_867_ = v_pendingHead_896_;
v___y_868_ = v_timer_892_;
v___y_869_ = v_requestEnded_897_;
v___y_870_ = v_snd_899_;
v___y_871_ = v_inputWanted_893_;
v___y_872_ = v_responseBody_895_;
v___y_873_ = v_machine_891_;
v_state_874_ = v_state_905_;
v___y_875_ = v_dateSecond_898_;
v___y_876_ = v_responseBody_895_;
goto v___jp_865_;
}
}
}
}
}
}
else
{
v___y_855_ = v_handlerRunning_894_;
v___y_856_ = v_timer_892_;
v___y_857_ = v_pendingHead_896_;
v___y_858_ = v_requestEnded_897_;
v___y_859_ = v_snd_899_;
v___y_860_ = v_inputWanted_893_;
v___y_861_ = v_responseBody_895_;
v___y_862_ = v_machine_891_;
v___y_863_ = v_dateSecond_898_;
goto v___jp_854_;
}
}
else
{
v___y_855_ = v_handlerRunning_894_;
v___y_856_ = v_timer_892_;
v___y_857_ = v_pendingHead_896_;
v___y_858_ = v_requestEnded_897_;
v___y_859_ = v_snd_899_;
v___y_860_ = v_inputWanted_893_;
v___y_861_ = v_responseBody_895_;
v___y_862_ = v_machine_891_;
v___y_863_ = v_dateSecond_898_;
goto v___jp_854_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents(lean_object* v_cfg_961_, lean_object* v_now_962_, lean_object* v_s_963_, lean_object* v_cmds_964_, lean_object* v_x_965_){
_start:
{
lean_object* v___y_967_; 
if (!lean_is_scalar(v_x_965_))
{
lean_object* v_head_997_; 
v_head_997_ = lean_ctor_get(v_x_965_, 0);
lean_inc(v_head_997_);
switch(lean_obj_tag(v_head_997_))
{
case 0:
{
lean_object* v_tail_998_; lean_object* v_head_999_; lean_object* v___x_1001_; uint8_t v_isShared_1002_; uint8_t v_isSharedCheck_1038_; 
v_tail_998_ = lean_ctor_get(v_x_965_, 1);
lean_inc(v_tail_998_);
lean_dec_ref_known(v_x_965_, 2);
v_head_999_ = lean_ctor_get(v_head_997_, 0);
v_isSharedCheck_1038_ = !lean_is_exclusive(v_head_997_);
if (v_isSharedCheck_1038_ == 0)
{
v___x_1001_ = v_head_997_;
v_isShared_1002_ = v_isSharedCheck_1038_;
goto v_resetjp_1000_;
}
else
{
lean_inc(v_head_999_);
lean_dec(v_head_997_);
v___x_1001_ = lean_box(0);
v_isShared_1002_ = v_isSharedCheck_1038_;
goto v_resetjp_1000_;
}
v_resetjp_1000_:
{
lean_object* v_machine_1003_; lean_object* v_stage_1004_; lean_object* v_inputWanted_1005_; uint8_t v_handlerRunning_1006_; uint8_t v_responseBody_1007_; lean_object* v_dateSecond_1008_; lean_object* v___x_1010_; uint8_t v_isShared_1011_; uint8_t v_isSharedCheck_1035_; 
v_machine_1003_ = lean_ctor_get(v_s_963_, 0);
v_stage_1004_ = lean_ctor_get(v_s_963_, 1);
v_inputWanted_1005_ = lean_ctor_get(v_s_963_, 3);
v_handlerRunning_1006_ = lean_ctor_get_uint8(v_s_963_, sizeof(void*)*6);
v_responseBody_1007_ = lean_ctor_get_uint8(v_s_963_, sizeof(void*)*6 + 1);
v_dateSecond_1008_ = lean_ctor_get(v_s_963_, 5);
v_isSharedCheck_1035_ = !lean_is_exclusive(v_s_963_);
if (v_isSharedCheck_1035_ == 0)
{
lean_object* v_unused_1036_; lean_object* v_unused_1037_; 
v_unused_1036_ = lean_ctor_get(v_s_963_, 4);
lean_dec(v_unused_1036_);
v_unused_1037_ = lean_ctor_get(v_s_963_, 2);
lean_dec(v_unused_1037_);
v___x_1010_ = v_s_963_;
v_isShared_1011_ = v_isSharedCheck_1035_;
goto v_resetjp_1009_;
}
else
{
lean_inc(v_dateSecond_1008_);
lean_inc(v_inputWanted_1005_);
lean_inc(v_stage_1004_);
lean_inc(v_machine_1003_);
lean_dec(v_s_963_);
v___x_1010_ = lean_box(0);
v_isShared_1011_ = v_isSharedCheck_1035_;
goto v_resetjp_1009_;
}
v_resetjp_1009_:
{
lean_object* v_lingeringTimeout_1012_; lean_object* v___x_1014_; 
v_lingeringTimeout_1012_ = lean_ctor_get(v_cfg_961_, 4);
lean_inc(v_lingeringTimeout_1012_);
if (v_isShared_1002_ == 0)
{
lean_ctor_set_tag(v___x_1001_, 2);
lean_ctor_set(v___x_1001_, 0, v_lingeringTimeout_1012_);
v___x_1014_ = v___x_1001_;
goto v_reusejp_1013_;
}
else
{
lean_object* v_reuseFailAlloc_1034_; 
v_reuseFailAlloc_1034_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1034_, 0, v_lingeringTimeout_1012_);
v___x_1014_ = v_reuseFailAlloc_1034_;
goto v_reusejp_1013_;
}
v_reusejp_1013_:
{
lean_object* v___x_1015_; uint8_t v___x_1016_; lean_object* v_s_1018_; 
lean_inc(v_head_999_);
v___x_1015_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1015_, 0, v_head_999_);
v___x_1016_ = 0;
if (v_isShared_1011_ == 0)
{
lean_ctor_set(v___x_1010_, 4, v___x_1015_);
lean_ctor_set(v___x_1010_, 2, v___x_1014_);
v_s_1018_ = v___x_1010_;
goto v_reusejp_1017_;
}
else
{
lean_object* v_reuseFailAlloc_1033_; 
v_reuseFailAlloc_1033_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1033_, 0, v_machine_1003_);
lean_ctor_set(v_reuseFailAlloc_1033_, 1, v_stage_1004_);
lean_ctor_set(v_reuseFailAlloc_1033_, 2, v___x_1014_);
lean_ctor_set(v_reuseFailAlloc_1033_, 3, v_inputWanted_1005_);
lean_ctor_set(v_reuseFailAlloc_1033_, 4, v___x_1015_);
lean_ctor_set(v_reuseFailAlloc_1033_, 5, v_dateSecond_1008_);
lean_ctor_set_uint8(v_reuseFailAlloc_1033_, sizeof(void*)*6, v_handlerRunning_1006_);
lean_ctor_set_uint8(v_reuseFailAlloc_1033_, sizeof(void*)*6 + 1, v_responseBody_1007_);
v_s_1018_ = v_reuseFailAlloc_1033_;
goto v_reusejp_1017_;
}
v_reusejp_1017_:
{
uint8_t v___x_1019_; uint8_t v___x_1020_; lean_object* v___x_1021_; 
lean_ctor_set_uint8(v_s_1018_, sizeof(void*)*6 + 2, v___x_1016_);
v___x_1019_ = 0;
v___x_1020_ = 1;
v___x_1021_ = l_Std_Http_Protocol_H1_Message_Head_getSize(v___x_1019_, v_head_999_, v___x_1020_);
lean_dec(v_head_999_);
if (!lean_is_scalar(v___x_1021_))
{
lean_object* v_val_1023_; lean_object* v___x_1025_; uint8_t v_isShared_1026_; uint8_t v_isSharedCheck_1032_; 
v_val_1023_ = lean_ctor_get(v___x_1021_, 0);
v_isSharedCheck_1032_ = !lean_is_exclusive(v___x_1021_);
if (v_isSharedCheck_1032_ == 0)
{
v___x_1025_ = v___x_1021_;
v_isShared_1026_ = v_isSharedCheck_1032_;
goto v_resetjp_1024_;
}
else
{
lean_inc(v_val_1023_);
lean_dec(v___x_1021_);
v___x_1025_ = lean_box(0);
v_isShared_1026_ = v_isSharedCheck_1032_;
goto v_resetjp_1024_;
}
v_resetjp_1024_:
{
lean_object* v___x_1028_; 
if (v_isShared_1026_ == 0)
{
lean_ctor_set_tag(v___x_1025_, 5);
v___x_1028_ = v___x_1025_;
goto v_reusejp_1027_;
}
else
{
lean_object* v_reuseFailAlloc_1031_; 
v_reuseFailAlloc_1031_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1031_, 0, v_val_1023_);
v___x_1028_ = v_reuseFailAlloc_1031_;
goto v_reusejp_1027_;
}
v_reusejp_1027_:
{
lean_object* v___x_1029_; 
v___x_1029_ = lean_array_push(v_cmds_964_, v___x_1028_);
v_s_963_ = v_s_1018_;
v_cmds_964_ = v___x_1029_;
v_x_965_ = v_tail_998_;
goto _start;
}
}
}
else
{
v_s_963_ = v_s_1018_;
v_x_965_ = v_tail_998_;
goto _start;
}
}
}
}
}
}
case 1:
{
lean_object* v_tail_1039_; lean_object* v_size_1040_; lean_object* v___x_1042_; uint8_t v_isShared_1043_; uint8_t v_isSharedCheck_1064_; 
v_tail_1039_ = lean_ctor_get(v_x_965_, 1);
lean_inc(v_tail_1039_);
lean_dec_ref_known(v_x_965_, 2);
v_size_1040_ = lean_ctor_get(v_head_997_, 0);
v_isSharedCheck_1064_ = !lean_is_exclusive(v_head_997_);
if (v_isSharedCheck_1064_ == 0)
{
v___x_1042_ = v_head_997_;
v_isShared_1043_ = v_isSharedCheck_1064_;
goto v_resetjp_1041_;
}
else
{
lean_inc(v_size_1040_);
lean_dec(v_head_997_);
v___x_1042_ = lean_box(0);
v_isShared_1043_ = v_isSharedCheck_1064_;
goto v_resetjp_1041_;
}
v_resetjp_1041_:
{
lean_object* v_machine_1044_; lean_object* v_stage_1045_; lean_object* v_timer_1046_; uint8_t v_handlerRunning_1047_; uint8_t v_responseBody_1048_; lean_object* v_pendingHead_1049_; uint8_t v_requestEnded_1050_; lean_object* v_dateSecond_1051_; lean_object* v___x_1053_; uint8_t v_isShared_1054_; uint8_t v_isSharedCheck_1062_; 
v_machine_1044_ = lean_ctor_get(v_s_963_, 0);
v_stage_1045_ = lean_ctor_get(v_s_963_, 1);
v_timer_1046_ = lean_ctor_get(v_s_963_, 2);
v_handlerRunning_1047_ = lean_ctor_get_uint8(v_s_963_, sizeof(void*)*6);
v_responseBody_1048_ = lean_ctor_get_uint8(v_s_963_, sizeof(void*)*6 + 1);
v_pendingHead_1049_ = lean_ctor_get(v_s_963_, 4);
v_requestEnded_1050_ = lean_ctor_get_uint8(v_s_963_, sizeof(void*)*6 + 2);
v_dateSecond_1051_ = lean_ctor_get(v_s_963_, 5);
v_isSharedCheck_1062_ = !lean_is_exclusive(v_s_963_);
if (v_isSharedCheck_1062_ == 0)
{
lean_object* v_unused_1063_; 
v_unused_1063_ = lean_ctor_get(v_s_963_, 3);
lean_dec(v_unused_1063_);
v___x_1053_ = v_s_963_;
v_isShared_1054_ = v_isSharedCheck_1062_;
goto v_resetjp_1052_;
}
else
{
lean_inc(v_dateSecond_1051_);
lean_inc(v_pendingHead_1049_);
lean_inc(v_timer_1046_);
lean_inc(v_stage_1045_);
lean_inc(v_machine_1044_);
lean_dec(v_s_963_);
v___x_1053_ = lean_box(0);
v_isShared_1054_ = v_isSharedCheck_1062_;
goto v_resetjp_1052_;
}
v_resetjp_1052_:
{
lean_object* v___x_1056_; 
if (v_isShared_1043_ == 0)
{
v___x_1056_ = v___x_1042_;
goto v_reusejp_1055_;
}
else
{
lean_object* v_reuseFailAlloc_1061_; 
v_reuseFailAlloc_1061_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1061_, 0, v_size_1040_);
v___x_1056_ = v_reuseFailAlloc_1061_;
goto v_reusejp_1055_;
}
v_reusejp_1055_:
{
lean_object* v___x_1058_; 
if (v_isShared_1054_ == 0)
{
lean_ctor_set(v___x_1053_, 3, v___x_1056_);
v___x_1058_ = v___x_1053_;
goto v_reusejp_1057_;
}
else
{
lean_object* v_reuseFailAlloc_1060_; 
v_reuseFailAlloc_1060_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1060_, 0, v_machine_1044_);
lean_ctor_set(v_reuseFailAlloc_1060_, 1, v_stage_1045_);
lean_ctor_set(v_reuseFailAlloc_1060_, 2, v_timer_1046_);
lean_ctor_set(v_reuseFailAlloc_1060_, 3, v___x_1056_);
lean_ctor_set(v_reuseFailAlloc_1060_, 4, v_pendingHead_1049_);
lean_ctor_set(v_reuseFailAlloc_1060_, 5, v_dateSecond_1051_);
lean_ctor_set_uint8(v_reuseFailAlloc_1060_, sizeof(void*)*6, v_handlerRunning_1047_);
lean_ctor_set_uint8(v_reuseFailAlloc_1060_, sizeof(void*)*6 + 1, v_responseBody_1048_);
lean_ctor_set_uint8(v_reuseFailAlloc_1060_, sizeof(void*)*6 + 2, v_requestEnded_1050_);
v___x_1058_ = v_reuseFailAlloc_1060_;
goto v_reusejp_1057_;
}
v_reusejp_1057_:
{
v_s_963_ = v___x_1058_;
v_x_965_ = v_tail_1039_;
goto _start;
}
}
}
}
}
case 2:
{
lean_object* v_err_1065_; 
lean_dec_ref_known(v_x_965_, 2);
v_err_1065_ = lean_ctor_get(v_head_997_, 0);
lean_inc(v_err_1065_);
lean_dec_ref_known(v_head_997_, 1);
if (!lean_is_scalar(v_err_1065_))
{
lean_object* v_message_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; 
v_message_1079_ = lean_ctor_get(v_err_1065_, 0);
lean_inc_ref(v_message_1079_);
lean_dec_ref_known(v_err_1065_, 1);
v___x_1080_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__14));
v___x_1081_ = lean_string_append(v___x_1080_, v_message_1079_);
lean_dec_ref(v_message_1079_);
v___y_967_ = v___x_1081_;
goto v___jp_966_;
}
else
switch(lean_unbox(v_err_1065_))
{
case 0:
{
lean_object* v___x_1066_; 
v___x_1066_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__1));
v___y_967_ = v___x_1066_;
goto v___jp_966_;
}
case 1:
{
lean_object* v___x_1067_; 
v___x_1067_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__2));
v___y_967_ = v___x_1067_;
goto v___jp_966_;
}
case 2:
{
lean_object* v___x_1068_; 
v___x_1068_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__3));
v___y_967_ = v___x_1068_;
goto v___jp_966_;
}
case 3:
{
lean_object* v___x_1069_; 
v___x_1069_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__4));
v___y_967_ = v___x_1069_;
goto v___jp_966_;
}
case 4:
{
lean_object* v___x_1070_; 
v___x_1070_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__5));
v___y_967_ = v___x_1070_;
goto v___jp_966_;
}
case 5:
{
lean_object* v___x_1071_; 
v___x_1071_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__6));
v___y_967_ = v___x_1071_;
goto v___jp_966_;
}
case 6:
{
lean_object* v___x_1072_; 
v___x_1072_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__7));
v___y_967_ = v___x_1072_;
goto v___jp_966_;
}
case 7:
{
lean_object* v___x_1073_; 
v___x_1073_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__8));
v___y_967_ = v___x_1073_;
goto v___jp_966_;
}
case 8:
{
lean_object* v___x_1074_; 
v___x_1074_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__9));
v___y_967_ = v___x_1074_;
goto v___jp_966_;
}
case 9:
{
lean_object* v___x_1075_; 
v___x_1075_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__10));
v___y_967_ = v___x_1075_;
goto v___jp_966_;
}
case 10:
{
lean_object* v___x_1076_; 
v___x_1076_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__11));
v___y_967_ = v___x_1076_;
goto v___jp_966_;
}
case 11:
{
lean_object* v___x_1077_; 
v___x_1077_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__12));
v___y_967_ = v___x_1077_;
goto v___jp_966_;
}
case 12:
{
lean_object* v___x_1078_; 
v___x_1078_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__13));
v___y_967_ = v___x_1078_;
goto v___jp_966_;
}
default: LEAN_UNREACHABLE();
}
}
case 4:
{
lean_object* v_tail_1082_; lean_object* v_machine_1083_; lean_object* v_stage_1084_; lean_object* v_timer_1085_; lean_object* v_inputWanted_1086_; uint8_t v_handlerRunning_1087_; uint8_t v_responseBody_1088_; lean_object* v_pendingHead_1089_; lean_object* v_dateSecond_1090_; lean_object* v___x_1092_; uint8_t v_isShared_1093_; uint8_t v_isSharedCheck_1101_; 
v_tail_1082_ = lean_ctor_get(v_x_965_, 1);
lean_inc(v_tail_1082_);
lean_dec_ref_known(v_x_965_, 2);
v_machine_1083_ = lean_ctor_get(v_s_963_, 0);
v_stage_1084_ = lean_ctor_get(v_s_963_, 1);
v_timer_1085_ = lean_ctor_get(v_s_963_, 2);
v_inputWanted_1086_ = lean_ctor_get(v_s_963_, 3);
v_handlerRunning_1087_ = lean_ctor_get_uint8(v_s_963_, sizeof(void*)*6);
v_responseBody_1088_ = lean_ctor_get_uint8(v_s_963_, sizeof(void*)*6 + 1);
v_pendingHead_1089_ = lean_ctor_get(v_s_963_, 4);
v_dateSecond_1090_ = lean_ctor_get(v_s_963_, 5);
v_isSharedCheck_1101_ = !lean_is_exclusive(v_s_963_);
if (v_isSharedCheck_1101_ == 0)
{
v___x_1092_ = v_s_963_;
v_isShared_1093_ = v_isSharedCheck_1101_;
goto v_resetjp_1091_;
}
else
{
lean_inc(v_dateSecond_1090_);
lean_inc(v_pendingHead_1089_);
lean_inc(v_inputWanted_1086_);
lean_inc(v_timer_1085_);
lean_inc(v_stage_1084_);
lean_inc(v_machine_1083_);
lean_dec(v_s_963_);
v___x_1092_ = lean_box(0);
v_isShared_1093_ = v_isSharedCheck_1101_;
goto v_resetjp_1091_;
}
v_resetjp_1091_:
{
lean_object* v___x_1094_; lean_object* v_cmds_1095_; uint8_t v___x_1096_; lean_object* v___x_1098_; 
v___x_1094_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__16));
v_cmds_1095_ = lean_array_push(v_cmds_964_, v___x_1094_);
v___x_1096_ = 1;
if (v_isShared_1093_ == 0)
{
v___x_1098_ = v___x_1092_;
goto v_reusejp_1097_;
}
else
{
lean_object* v_reuseFailAlloc_1100_; 
v_reuseFailAlloc_1100_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1100_, 0, v_machine_1083_);
lean_ctor_set(v_reuseFailAlloc_1100_, 1, v_stage_1084_);
lean_ctor_set(v_reuseFailAlloc_1100_, 2, v_timer_1085_);
lean_ctor_set(v_reuseFailAlloc_1100_, 3, v_inputWanted_1086_);
lean_ctor_set(v_reuseFailAlloc_1100_, 4, v_pendingHead_1089_);
lean_ctor_set(v_reuseFailAlloc_1100_, 5, v_dateSecond_1090_);
lean_ctor_set_uint8(v_reuseFailAlloc_1100_, sizeof(void*)*6, v_handlerRunning_1087_);
lean_ctor_set_uint8(v_reuseFailAlloc_1100_, sizeof(void*)*6 + 1, v_responseBody_1088_);
v___x_1098_ = v_reuseFailAlloc_1100_;
goto v_reusejp_1097_;
}
v_reusejp_1097_:
{
lean_ctor_set_uint8(v___x_1098_, sizeof(void*)*6 + 2, v___x_1096_);
v_s_963_ = v___x_1098_;
v_cmds_964_ = v_cmds_1095_;
v_x_965_ = v_tail_1082_;
goto _start;
}
}
}
case 6:
{
lean_object* v_tail_1102_; lean_object* v_machine_1103_; lean_object* v_stage_1104_; lean_object* v_inputWanted_1105_; lean_object* v_pendingHead_1106_; uint8_t v_requestEnded_1107_; lean_object* v_dateSecond_1108_; lean_object* v___x_1110_; uint8_t v_isShared_1111_; uint8_t v_isSharedCheck_1131_; 
v_tail_1102_ = lean_ctor_get(v_x_965_, 1);
lean_inc(v_tail_1102_);
lean_dec_ref_known(v_x_965_, 2);
v_machine_1103_ = lean_ctor_get(v_s_963_, 0);
v_stage_1104_ = lean_ctor_get(v_s_963_, 1);
v_inputWanted_1105_ = lean_ctor_get(v_s_963_, 3);
v_pendingHead_1106_ = lean_ctor_get(v_s_963_, 4);
v_requestEnded_1107_ = lean_ctor_get_uint8(v_s_963_, sizeof(void*)*6 + 2);
v_dateSecond_1108_ = lean_ctor_get(v_s_963_, 5);
v_isSharedCheck_1131_ = !lean_is_exclusive(v_s_963_);
if (v_isSharedCheck_1131_ == 0)
{
lean_object* v_unused_1132_; 
v_unused_1132_ = lean_ctor_get(v_s_963_, 2);
lean_dec(v_unused_1132_);
v___x_1110_ = v_s_963_;
v_isShared_1111_ = v_isSharedCheck_1131_;
goto v_resetjp_1109_;
}
else
{
lean_inc(v_dateSecond_1108_);
lean_inc(v_pendingHead_1106_);
lean_inc(v_inputWanted_1105_);
lean_inc(v_stage_1104_);
lean_inc(v_machine_1103_);
lean_dec(v_s_963_);
v___x_1110_ = lean_box(0);
v_isShared_1111_ = v_isSharedCheck_1131_;
goto v_resetjp_1109_;
}
v_resetjp_1109_:
{
lean_object* v___y_1113_; lean_object* v_reader_1121_; lean_object* v_input_1122_; lean_object* v_array_1123_; lean_object* v_idx_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; uint8_t v___x_1128_; 
v_reader_1121_ = lean_ctor_get(v_machine_1103_, 0);
v_input_1122_ = lean_ctor_get(v_reader_1121_, 1);
v_array_1123_ = lean_ctor_get(v_input_1122_, 0);
v_idx_1124_ = lean_ctor_get(v_input_1122_, 1);
v___x_1125_ = lean_unsigned_to_nat(0u);
v___x_1126_ = lean_byte_array_size(v_array_1123_);
v___x_1127_ = lean_nat_sub(v___x_1126_, v_idx_1124_);
v___x_1128_ = lean_nat_dec_lt(v___x_1125_, v___x_1127_);
lean_dec(v___x_1127_);
if (v___x_1128_ == 0)
{
lean_object* v___x_1129_; 
v___x_1129_ = lean_box(0);
v___y_1113_ = v___x_1129_;
goto v___jp_1112_;
}
else
{
lean_object* v___x_1130_; 
v___x_1130_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_headerDeadline(v_cfg_961_, v_now_962_);
v___y_1113_ = v___x_1130_;
goto v___jp_1112_;
}
v___jp_1112_:
{
lean_object* v___x_1114_; lean_object* v_cmds_1115_; uint8_t v___x_1116_; lean_object* v___x_1118_; 
v___x_1114_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__17));
v_cmds_1115_ = l_Array_append___redArg(v_cmds_964_, v___x_1114_);
v___x_1116_ = 0;
if (v_isShared_1111_ == 0)
{
lean_ctor_set(v___x_1110_, 2, v___y_1113_);
v___x_1118_ = v___x_1110_;
goto v_reusejp_1117_;
}
else
{
lean_object* v_reuseFailAlloc_1120_; 
v_reuseFailAlloc_1120_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1120_, 0, v_machine_1103_);
lean_ctor_set(v_reuseFailAlloc_1120_, 1, v_stage_1104_);
lean_ctor_set(v_reuseFailAlloc_1120_, 2, v___y_1113_);
lean_ctor_set(v_reuseFailAlloc_1120_, 3, v_inputWanted_1105_);
lean_ctor_set(v_reuseFailAlloc_1120_, 4, v_pendingHead_1106_);
lean_ctor_set(v_reuseFailAlloc_1120_, 5, v_dateSecond_1108_);
lean_ctor_set_uint8(v_reuseFailAlloc_1120_, sizeof(void*)*6 + 2, v_requestEnded_1107_);
v___x_1118_ = v_reuseFailAlloc_1120_;
goto v_reusejp_1117_;
}
v_reusejp_1117_:
{
lean_ctor_set_uint8(v___x_1118_, sizeof(void*)*6, v___x_1116_);
lean_ctor_set_uint8(v___x_1118_, sizeof(void*)*6 + 1, v___x_1116_);
v_s_963_ = v___x_1118_;
v_cmds_964_ = v_cmds_1115_;
v_x_965_ = v_tail_1102_;
goto _start;
}
}
}
}
case 7:
{
lean_object* v_pendingHead_1133_; 
v_pendingHead_1133_ = lean_ctor_get(v_s_963_, 4);
lean_inc(v_pendingHead_1133_);
if (!lean_is_scalar(v_pendingHead_1133_))
{
lean_object* v_tail_1136_; lean_object* v___x_1138_; uint8_t v_isShared_1139_; uint8_t v_isSharedCheck_1170_; 
v_tail_1136_ = lean_ctor_get(v_x_965_, 1);
v_isSharedCheck_1170_ = !lean_is_exclusive(v_x_965_);
if (v_isSharedCheck_1170_ == 0)
{
lean_object* v_unused_1171_; 
v_unused_1171_ = lean_ctor_get(v_x_965_, 0);
lean_dec(v_unused_1171_);
v___x_1138_ = v_x_965_;
v_isShared_1139_ = v_isSharedCheck_1170_;
goto v_resetjp_1137_;
}
else
{
lean_inc(v_tail_1136_);
lean_dec(v_x_965_);
v___x_1138_ = lean_box(0);
v_isShared_1139_ = v_isSharedCheck_1170_;
goto v_resetjp_1137_;
}
v_resetjp_1137_:
{
lean_object* v_machine_1140_; lean_object* v_timer_1141_; lean_object* v_inputWanted_1142_; uint8_t v_handlerRunning_1143_; uint8_t v_responseBody_1144_; uint8_t v_requestEnded_1145_; lean_object* v_dateSecond_1146_; lean_object* v___x_1148_; uint8_t v_isShared_1149_; uint8_t v_isSharedCheck_1167_; 
v_machine_1140_ = lean_ctor_get(v_s_963_, 0);
v_timer_1141_ = lean_ctor_get(v_s_963_, 2);
v_inputWanted_1142_ = lean_ctor_get(v_s_963_, 3);
v_handlerRunning_1143_ = lean_ctor_get_uint8(v_s_963_, sizeof(void*)*6);
v_responseBody_1144_ = lean_ctor_get_uint8(v_s_963_, sizeof(void*)*6 + 1);
v_requestEnded_1145_ = lean_ctor_get_uint8(v_s_963_, sizeof(void*)*6 + 2);
v_dateSecond_1146_ = lean_ctor_get(v_s_963_, 5);
v_isSharedCheck_1167_ = !lean_is_exclusive(v_s_963_);
if (v_isSharedCheck_1167_ == 0)
{
lean_object* v_unused_1168_; lean_object* v_unused_1169_; 
v_unused_1168_ = lean_ctor_get(v_s_963_, 4);
lean_dec(v_unused_1168_);
v_unused_1169_ = lean_ctor_get(v_s_963_, 1);
lean_dec(v_unused_1169_);
v___x_1148_ = v_s_963_;
v_isShared_1149_ = v_isSharedCheck_1167_;
goto v_resetjp_1147_;
}
else
{
lean_inc(v_dateSecond_1146_);
lean_inc(v_inputWanted_1142_);
lean_inc(v_timer_1141_);
lean_inc(v_machine_1140_);
lean_dec(v_s_963_);
v___x_1148_ = lean_box(0);
v_isShared_1149_ = v_isSharedCheck_1167_;
goto v_resetjp_1147_;
}
v_resetjp_1147_:
{
lean_object* v_val_1150_; lean_object* v___x_1151_; lean_object* v___x_1153_; 
v_val_1150_ = lean_ctor_get(v_pendingHead_1133_, 0);
lean_inc(v_val_1150_);
v___x_1151_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1151_, 0, v_tail_1136_);
lean_inc_ref(v_pendingHead_1133_);
if (v_isShared_1149_ == 0)
{
lean_ctor_set(v___x_1148_, 1, v___x_1151_);
v___x_1153_ = v___x_1148_;
goto v_reusejp_1152_;
}
else
{
lean_object* v_reuseFailAlloc_1166_; 
v_reuseFailAlloc_1166_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1166_, 0, v_machine_1140_);
lean_ctor_set(v_reuseFailAlloc_1166_, 1, v___x_1151_);
lean_ctor_set(v_reuseFailAlloc_1166_, 2, v_timer_1141_);
lean_ctor_set(v_reuseFailAlloc_1166_, 3, v_inputWanted_1142_);
lean_ctor_set(v_reuseFailAlloc_1166_, 4, v_pendingHead_1133_);
lean_ctor_set(v_reuseFailAlloc_1166_, 5, v_dateSecond_1146_);
v___x_1153_ = v_reuseFailAlloc_1166_;
goto v_reusejp_1152_;
}
v_reusejp_1152_:
{
lean_object* v___x_1155_; uint8_t v_isShared_1156_; uint8_t v_isSharedCheck_1164_; 
v_isSharedCheck_1164_ = !lean_is_exclusive(v_pendingHead_1133_);
if (v_isSharedCheck_1164_ == 0)
{
lean_object* v_unused_1165_; 
v_unused_1165_ = lean_ctor_get(v_pendingHead_1133_, 0);
lean_dec(v_unused_1165_);
v___x_1155_ = v_pendingHead_1133_;
v_isShared_1156_ = v_isSharedCheck_1164_;
goto v_resetjp_1154_;
}
else
{
lean_dec(v_pendingHead_1133_);
v___x_1155_ = lean_box(0);
v_isShared_1156_ = v_isSharedCheck_1164_;
goto v_resetjp_1154_;
}
v_resetjp_1154_:
{
lean_object* v___x_1158_; 
lean_ctor_set_uint8(v___x_1153_, sizeof(void*)*6, v_handlerRunning_1143_);
lean_ctor_set_uint8(v___x_1153_, sizeof(void*)*6 + 1, v_responseBody_1144_);
lean_ctor_set_uint8(v___x_1153_, sizeof(void*)*6 + 2, v_requestEnded_1145_);
if (v_isShared_1156_ == 0)
{
lean_ctor_set_tag(v___x_1155_, 4);
v___x_1158_ = v___x_1155_;
goto v_reusejp_1157_;
}
else
{
lean_object* v_reuseFailAlloc_1163_; 
v_reuseFailAlloc_1163_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1163_, 0, v_val_1150_);
v___x_1158_ = v_reuseFailAlloc_1163_;
goto v_reusejp_1157_;
}
v_reusejp_1157_:
{
lean_object* v___x_1159_; lean_object* v___x_1161_; 
v___x_1159_ = lean_array_push(v_cmds_964_, v___x_1158_);
if (v_isShared_1139_ == 0)
{
lean_ctor_set_tag(v___x_1138_, 0);
lean_ctor_set(v___x_1138_, 1, v___x_1159_);
lean_ctor_set(v___x_1138_, 0, v___x_1153_);
v___x_1161_ = v___x_1138_;
goto v_reusejp_1160_;
}
else
{
lean_object* v_reuseFailAlloc_1162_; 
v_reuseFailAlloc_1162_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1162_, 0, v___x_1153_);
lean_ctor_set(v_reuseFailAlloc_1162_, 1, v___x_1159_);
v___x_1161_ = v_reuseFailAlloc_1162_;
goto v_reusejp_1160_;
}
v_reusejp_1160_:
{
return v___x_1161_;
}
}
}
}
}
}
}
else
{
lean_object* v_tail_1134_; 
v_tail_1134_ = lean_ctor_get(v_x_965_, 1);
lean_inc(v_tail_1134_);
lean_dec_ref_known(v_x_965_, 2);
v_x_965_ = v_tail_1134_;
goto _start;
}
}
default: 
{
lean_object* v_tail_1172_; 
lean_dec(v_head_997_);
v_tail_1172_ = lean_ctor_get(v_x_965_, 1);
lean_inc(v_tail_1172_);
lean_dec_ref_known(v_x_965_, 2);
v_x_965_ = v_tail_1172_;
goto _start;
}
}
}
else
{
lean_object* v___x_996_; 
v___x_996_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_endPass(v_s_963_, v_cmds_964_);
return v___x_996_;
}
v___jp_966_:
{
lean_object* v_machine_968_; lean_object* v_stage_969_; lean_object* v_timer_970_; uint8_t v_handlerRunning_971_; uint8_t v_responseBody_972_; uint8_t v_requestEnded_973_; lean_object* v_dateSecond_974_; lean_object* v___x_976_; uint8_t v_isShared_977_; uint8_t v_isSharedCheck_993_; 
v_machine_968_ = lean_ctor_get(v_s_963_, 0);
v_stage_969_ = lean_ctor_get(v_s_963_, 1);
v_timer_970_ = lean_ctor_get(v_s_963_, 2);
v_handlerRunning_971_ = lean_ctor_get_uint8(v_s_963_, sizeof(void*)*6);
v_responseBody_972_ = lean_ctor_get_uint8(v_s_963_, sizeof(void*)*6 + 1);
v_requestEnded_973_ = lean_ctor_get_uint8(v_s_963_, sizeof(void*)*6 + 2);
v_dateSecond_974_ = lean_ctor_get(v_s_963_, 5);
v_isSharedCheck_993_ = !lean_is_exclusive(v_s_963_);
if (v_isSharedCheck_993_ == 0)
{
lean_object* v_unused_994_; lean_object* v_unused_995_; 
v_unused_994_ = lean_ctor_get(v_s_963_, 4);
lean_dec(v_unused_994_);
v_unused_995_ = lean_ctor_get(v_s_963_, 3);
lean_dec(v_unused_995_);
v___x_976_ = v_s_963_;
v_isShared_977_ = v_isSharedCheck_993_;
goto v_resetjp_975_;
}
else
{
lean_inc(v_dateSecond_974_);
lean_inc(v_timer_970_);
lean_inc(v_stage_969_);
lean_inc(v_machine_968_);
lean_dec(v_s_963_);
v___x_976_ = lean_box(0);
v_isShared_977_ = v_isSharedCheck_993_;
goto v_resetjp_975_;
}
v_resetjp_975_:
{
lean_object* v___x_978_; lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v_cmds_987_; lean_object* v___x_988_; lean_object* v___x_990_; 
lean_inc_ref(v___y_967_);
v___x_978_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_978_, 0, v___y_967_);
v___x_979_ = lean_alloc_ctor(11, 1, 0);
lean_ctor_set(v___x_979_, 0, v___x_978_);
v___x_980_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__0));
v___x_981_ = lean_string_append(v___x_980_, v___y_967_);
lean_dec_ref(v___y_967_);
v___x_982_ = lean_alloc_ctor(7, 1, 0);
lean_ctor_set(v___x_982_, 0, v___x_981_);
v___x_983_ = lean_unsigned_to_nat(2u);
v___x_984_ = lean_mk_empty_array_with_capacity(v___x_983_);
v___x_985_ = lean_array_push(v___x_984_, v___x_979_);
v___x_986_ = lean_array_push(v___x_985_, v___x_982_);
v_cmds_987_ = l_Array_append___redArg(v_cmds_964_, v___x_986_);
lean_dec_ref(v___x_986_);
v___x_988_ = lean_box(0);
if (v_isShared_977_ == 0)
{
lean_ctor_set(v___x_976_, 4, v___x_988_);
lean_ctor_set(v___x_976_, 3, v___x_988_);
v___x_990_ = v___x_976_;
goto v_reusejp_989_;
}
else
{
lean_object* v_reuseFailAlloc_992_; 
v_reuseFailAlloc_992_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_992_, 0, v_machine_968_);
lean_ctor_set(v_reuseFailAlloc_992_, 1, v_stage_969_);
lean_ctor_set(v_reuseFailAlloc_992_, 2, v_timer_970_);
lean_ctor_set(v_reuseFailAlloc_992_, 3, v___x_988_);
lean_ctor_set(v_reuseFailAlloc_992_, 4, v___x_988_);
lean_ctor_set(v_reuseFailAlloc_992_, 5, v_dateSecond_974_);
lean_ctor_set_uint8(v_reuseFailAlloc_992_, sizeof(void*)*6, v_handlerRunning_971_);
lean_ctor_set_uint8(v_reuseFailAlloc_992_, sizeof(void*)*6 + 1, v_responseBody_972_);
lean_ctor_set_uint8(v_reuseFailAlloc_992_, sizeof(void*)*6 + 2, v_requestEnded_973_);
v___x_990_ = v_reuseFailAlloc_992_;
goto v_reusejp_989_;
}
v_reusejp_989_:
{
lean_object* v___x_991_; 
v___x_991_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_endPass(v___x_990_, v_cmds_987_);
return v___x_991_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___boxed(lean_object* v_cfg_1174_, lean_object* v_now_1175_, lean_object* v_s_1176_, lean_object* v_cmds_1177_, lean_object* v_x_1178_){
_start:
{
lean_object* v_res_1179_; 
v_res_1179_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents(v_cfg_1174_, v_now_1175_, v_s_1176_, v_cmds_1177_, v_x_1178_);
lean_dec(v_now_1175_);
lean_dec_ref(v_cfg_1174_);
return v_res_1179_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass_spec__0(lean_object* v_as_1180_, size_t v_i_1181_, size_t v_stop_1182_){
_start:
{
uint8_t v___x_1183_; 
v___x_1183_ = lean_usize_dec_eq(v_i_1181_, v_stop_1182_);
if (v___x_1183_ == 0)
{
lean_object* v___x_1184_; uint8_t v___x_1185_; 
v___x_1184_ = lean_array_uget_borrowed(v_as_1180_, v_i_1181_);
v___x_1185_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_needsWrittenOutput(v___x_1184_);
if (v___x_1185_ == 0)
{
size_t v___x_1186_; size_t v___x_1187_; 
v___x_1186_ = ((size_t)1ULL);
v___x_1187_ = lean_usize_add(v_i_1181_, v___x_1186_);
v_i_1181_ = v___x_1187_;
goto _start;
}
else
{
return v___x_1185_;
}
}
else
{
uint8_t v___x_1189_; 
v___x_1189_ = 0;
return v___x_1189_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass_spec__0___boxed(lean_object* v_as_1190_, lean_object* v_i_1191_, lean_object* v_stop_1192_){
_start:
{
size_t v_i_boxed_1193_; size_t v_stop_boxed_1194_; uint8_t v_res_1195_; lean_object* v_r_1196_; 
v_i_boxed_1193_ = lean_unbox_usize(v_i_1191_);
lean_dec(v_i_1191_);
v_stop_boxed_1194_ = lean_unbox_usize(v_stop_1192_);
lean_dec(v_stop_1192_);
v_res_1195_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass_spec__0(v_as_1190_, v_i_boxed_1193_, v_stop_boxed_1194_);
lean_dec_ref(v_as_1190_);
v_r_1196_ = lean_box(v_res_1195_);
return v_r_1196_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass(lean_object* v_s_1199_){
_start:
{
lean_object* v_machine_1200_; lean_object* v_timer_1201_; lean_object* v_inputWanted_1202_; uint8_t v_handlerRunning_1203_; uint8_t v_responseBody_1204_; lean_object* v_pendingHead_1205_; uint8_t v_requestEnded_1206_; lean_object* v_dateSecond_1207_; lean_object* v___y_1209_; lean_object* v___y_1210_; lean_object* v___y_1211_; lean_object* v_reader_1216_; lean_object* v_writer_1217_; lean_object* v_state_1218_; uint8_t v___x_1219_; 
v_machine_1200_ = lean_ctor_get(v_s_1199_, 0);
v_timer_1201_ = lean_ctor_get(v_s_1199_, 2);
v_inputWanted_1202_ = lean_ctor_get(v_s_1199_, 3);
v_handlerRunning_1203_ = lean_ctor_get_uint8(v_s_1199_, sizeof(void*)*6);
v_responseBody_1204_ = lean_ctor_get_uint8(v_s_1199_, sizeof(void*)*6 + 1);
v_pendingHead_1205_ = lean_ctor_get(v_s_1199_, 4);
v_requestEnded_1206_ = lean_ctor_get_uint8(v_s_1199_, sizeof(void*)*6 + 2);
v_dateSecond_1207_ = lean_ctor_get(v_s_1199_, 5);
v_reader_1216_ = lean_ctor_get(v_machine_1200_, 0);
v_writer_1217_ = lean_ctor_get(v_machine_1200_, 1);
v_state_1218_ = lean_ctor_get(v_reader_1216_, 0);
v___x_1219_ = 0;
if (lean_obj_tag(v_state_1218_) == 6)
{
lean_object* v_state_1238_; 
v_state_1238_ = lean_ctor_get(v_writer_1217_, 0);
if (lean_obj_tag(v_state_1238_) == 5)
{
lean_object* v_outputData_1239_; lean_object* v_size_1240_; lean_object* v___x_1241_; uint8_t v___x_1242_; 
v_outputData_1239_ = lean_ctor_get(v_writer_1217_, 4);
v_size_1240_ = lean_ctor_get(v_outputData_1239_, 1);
v___x_1241_ = lean_unsigned_to_nat(0u);
v___x_1242_ = lean_nat_dec_eq(v_size_1240_, v___x_1241_);
if (v___x_1242_ == 0)
{
lean_inc(v_dateSecond_1207_);
lean_inc(v_pendingHead_1205_);
lean_inc(v_inputWanted_1202_);
lean_inc(v_timer_1201_);
lean_inc_ref(v_machine_1200_);
lean_dec_ref(v_s_1199_);
goto v___jp_1220_;
}
else
{
lean_object* v___x_1243_; lean_object* v___x_1244_; 
v___x_1243_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1244_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_finish(v_s_1199_, v___x_1243_);
return v___x_1244_;
}
}
else
{
lean_inc(v_dateSecond_1207_);
lean_inc(v_pendingHead_1205_);
lean_inc(v_inputWanted_1202_);
lean_inc(v_timer_1201_);
lean_inc_ref(v_machine_1200_);
lean_dec_ref(v_s_1199_);
goto v___jp_1220_;
}
}
else
{
lean_inc(v_dateSecond_1207_);
lean_inc(v_pendingHead_1205_);
lean_inc(v_inputWanted_1202_);
lean_inc(v_timer_1201_);
lean_inc_ref(v_machine_1200_);
lean_dec_ref(v_s_1199_);
goto v___jp_1220_;
}
v___jp_1208_:
{
lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; 
v___x_1212_ = lean_array_to_list(v___y_1209_);
v___x_1213_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1213_, 0, v___x_1212_);
v___x_1214_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_1214_, 0, v___y_1210_);
lean_ctor_set(v___x_1214_, 1, v___x_1213_);
lean_ctor_set(v___x_1214_, 2, v_timer_1201_);
lean_ctor_set(v___x_1214_, 3, v_inputWanted_1202_);
lean_ctor_set(v___x_1214_, 4, v_pendingHead_1205_);
lean_ctor_set(v___x_1214_, 5, v_dateSecond_1207_);
lean_ctor_set_uint8(v___x_1214_, sizeof(void*)*6, v_handlerRunning_1203_);
lean_ctor_set_uint8(v___x_1214_, sizeof(void*)*6 + 1, v_responseBody_1204_);
lean_ctor_set_uint8(v___x_1214_, sizeof(void*)*6 + 2, v_requestEnded_1206_);
v___x_1215_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1215_, 0, v___x_1214_);
lean_ctor_set(v___x_1215_, 1, v___y_1211_);
return v___x_1215_;
}
v___jp_1220_:
{
lean_object* v___x_1221_; lean_object* v_snd_1222_; lean_object* v_fst_1223_; lean_object* v_events_1224_; lean_object* v_output_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v_cmds_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; uint8_t v___x_1232_; 
v___x_1221_ = l_Std_Http_Protocol_H1_Machine_step(v___x_1219_, v_machine_1200_);
v_snd_1222_ = lean_ctor_get(v___x_1221_, 1);
lean_inc(v_snd_1222_);
v_fst_1223_ = lean_ctor_get(v___x_1221_, 0);
lean_inc(v_fst_1223_);
lean_dec_ref(v___x_1221_);
v_events_1224_ = lean_ctor_get(v_snd_1222_, 0);
lean_inc_ref(v_events_1224_);
v_output_1225_ = lean_ctor_get(v_snd_1222_, 1);
lean_inc_ref(v_output_1225_);
lean_dec(v_snd_1222_);
v___x_1226_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1226_, 0, v_output_1225_);
v___x_1227_ = lean_unsigned_to_nat(1u);
v___x_1228_ = lean_mk_empty_array_with_capacity(v___x_1227_);
v_cmds_1229_ = lean_array_push(v___x_1228_, v___x_1226_);
v___x_1230_ = lean_unsigned_to_nat(0u);
v___x_1231_ = lean_array_get_size(v_events_1224_);
v___x_1232_ = lean_nat_dec_lt(v___x_1230_, v___x_1231_);
if (v___x_1232_ == 0)
{
v___y_1209_ = v_events_1224_;
v___y_1210_ = v_fst_1223_;
v___y_1211_ = v_cmds_1229_;
goto v___jp_1208_;
}
else
{
if (v___x_1232_ == 0)
{
v___y_1209_ = v_events_1224_;
v___y_1210_ = v_fst_1223_;
v___y_1211_ = v_cmds_1229_;
goto v___jp_1208_;
}
else
{
size_t v___x_1233_; size_t v___x_1234_; uint8_t v___x_1235_; 
v___x_1233_ = ((size_t)0ULL);
v___x_1234_ = lean_usize_of_nat(v___x_1231_);
v___x_1235_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass_spec__0(v_events_1224_, v___x_1233_, v___x_1234_);
if (v___x_1235_ == 0)
{
v___y_1209_ = v_events_1224_;
v___y_1210_ = v_fst_1223_;
v___y_1211_ = v_cmds_1229_;
goto v___jp_1208_;
}
else
{
lean_object* v___x_1236_; lean_object* v___x_1237_; 
v___x_1236_ = lean_box(1);
v___x_1237_ = lean_array_push(v_cmds_1229_, v___x_1236_);
v___y_1209_ = v_events_1224_;
v___y_1210_ = v_fst_1223_;
v___y_1211_ = v___x_1237_;
goto v___jp_1208_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_timeOut(lean_object* v_s_1247_){
_start:
{
lean_object* v___y_1249_; lean_object* v_timer_1257_; 
v_timer_1257_ = lean_ctor_get(v_s_1247_, 2);
if (lean_obj_tag(v_timer_1257_) == 1)
{
lean_object* v___x_1258_; 
v___x_1258_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_timeOut___closed__0));
v___y_1249_ = v___x_1258_;
goto v___jp_1248_;
}
else
{
lean_object* v___x_1259_; 
v___x_1259_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_timeOut___closed__1));
v___y_1249_ = v___x_1259_;
goto v___jp_1248_;
}
v___jp_1248_:
{
lean_object* v___x_1250_; lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; 
v___x_1250_ = lean_box(31);
lean_inc_ref(v___y_1249_);
v___x_1251_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_1251_, 0, v___y_1249_);
v___x_1252_ = lean_alloc_ctor(11, 1, 0);
lean_ctor_set(v___x_1252_, 0, v___x_1251_);
v___x_1253_ = lean_unsigned_to_nat(1u);
v___x_1254_ = lean_mk_empty_array_with_capacity(v___x_1253_);
v___x_1255_ = lean_array_push(v___x_1254_, v___x_1252_);
v___x_1256_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_abortWith(v_s_1247_, v___x_1250_, v___x_1255_);
return v___x_1256_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond_spec__0(lean_object* v_as_1260_, size_t v_i_1261_, size_t v_stop_1262_, lean_object* v_b_1263_){
_start:
{
uint8_t v___x_1264_; 
v___x_1264_ = lean_usize_dec_eq(v_i_1261_, v_stop_1262_);
if (v___x_1264_ == 0)
{
lean_object* v___x_1265_; lean_object* v_data_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; size_t v___x_1269_; size_t v___x_1270_; 
v___x_1265_ = lean_array_uget_borrowed(v_as_1260_, v_i_1261_);
v_data_1266_ = lean_ctor_get(v___x_1265_, 0);
v___x_1267_ = lean_byte_array_size(v_data_1266_);
v___x_1268_ = lean_nat_add(v_b_1263_, v___x_1267_);
lean_dec(v_b_1263_);
v___x_1269_ = ((size_t)1ULL);
v___x_1270_ = lean_usize_add(v_i_1261_, v___x_1269_);
v_i_1261_ = v___x_1270_;
v_b_1263_ = v___x_1268_;
goto _start;
}
else
{
return v_b_1263_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond_spec__0___boxed(lean_object* v_as_1272_, lean_object* v_i_1273_, lean_object* v_stop_1274_, lean_object* v_b_1275_){
_start:
{
size_t v_i_boxed_1276_; size_t v_stop_boxed_1277_; lean_object* v_res_1278_; 
v_i_boxed_1276_ = lean_unbox_usize(v_i_1273_);
lean_dec(v_i_1273_);
v_stop_boxed_1277_ = lean_unbox_usize(v_stop_1274_);
lean_dec(v_stop_1274_);
v_res_1278_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond_spec__0(v_as_1272_, v_i_boxed_1276_, v_stop_boxed_1277_, v_b_1275_);
lean_dec_ref(v_as_1272_);
return v_res_1278_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond(lean_object* v_s_1283_, lean_object* v_head_1284_, lean_object* v_size_1285_, lean_object* v_first_1286_){
_start:
{
lean_object* v_machine_1287_; lean_object* v_stage_1288_; lean_object* v_timer_1289_; lean_object* v_inputWanted_1290_; uint8_t v_responseBody_1291_; lean_object* v_pendingHead_1292_; uint8_t v_requestEnded_1293_; lean_object* v_dateSecond_1294_; uint8_t v_writes_1295_; lean_object* v_machine_1296_; uint8_t v___x_1297_; lean_object* v___y_1299_; 
v_machine_1287_ = lean_ctor_get(v_s_1283_, 0);
lean_inc_ref(v_machine_1287_);
v_stage_1288_ = lean_ctor_get(v_s_1283_, 1);
lean_inc(v_stage_1288_);
v_timer_1289_ = lean_ctor_get(v_s_1283_, 2);
lean_inc(v_timer_1289_);
v_inputWanted_1290_ = lean_ctor_get(v_s_1283_, 3);
lean_inc(v_inputWanted_1290_);
v_responseBody_1291_ = lean_ctor_get_uint8(v_s_1283_, sizeof(void*)*6 + 1);
v_pendingHead_1292_ = lean_ctor_get(v_s_1283_, 4);
lean_inc(v_pendingHead_1292_);
v_requestEnded_1293_ = lean_ctor_get_uint8(v_s_1283_, sizeof(void*)*6 + 2);
v_dateSecond_1294_ = lean_ctor_get(v_s_1283_, 5);
lean_inc(v_dateSecond_1294_);
lean_inc(v_size_1285_);
lean_inc_ref(v_head_1284_);
v_writes_1295_ = l_Std_Http_Server_Driver_writesBody(v_s_1283_, v_head_1284_, v_size_1285_);
v_machine_1296_ = l_Std_Http_Protocol_H1_Machine_sendResponse(v_machine_1287_, v_head_1284_, v_size_1285_);
v___x_1297_ = 0;
if (v_writes_1295_ == 0)
{
lean_object* v_s_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; 
lean_dec_ref(v_first_1286_);
v_s_1303_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_s_1303_, 0, v_machine_1296_);
lean_ctor_set(v_s_1303_, 1, v_stage_1288_);
lean_ctor_set(v_s_1303_, 2, v_timer_1289_);
lean_ctor_set(v_s_1303_, 3, v_inputWanted_1290_);
lean_ctor_set(v_s_1303_, 4, v_pendingHead_1292_);
lean_ctor_set(v_s_1303_, 5, v_dateSecond_1294_);
lean_ctor_set_uint8(v_s_1303_, sizeof(void*)*6, v___x_1297_);
lean_ctor_set_uint8(v_s_1303_, sizeof(void*)*6 + 1, v_responseBody_1291_);
lean_ctor_set_uint8(v_s_1303_, sizeof(void*)*6 + 2, v_requestEnded_1293_);
v___x_1304_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond___closed__0));
v___x_1305_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1305_, 0, v_s_1303_);
lean_ctor_set(v___x_1305_, 1, v___x_1304_);
return v___x_1305_;
}
else
{
if (lean_ptr_tag(v_first_1286_) == 0)
{
lean_object* v_a_1306_; lean_object* v___x_1308_; uint8_t v_isShared_1309_; uint8_t v_isSharedCheck_1319_; 
v_a_1306_ = lean_ctor_get(v_first_1286_, 0);
v_isSharedCheck_1319_ = !lean_is_exclusive(v_first_1286_);
if (v_isSharedCheck_1319_ == 0)
{
v___x_1308_ = v_first_1286_;
v_isShared_1309_ = v_isSharedCheck_1319_;
goto v_resetjp_1307_;
}
else
{
lean_inc(v_a_1306_);
lean_dec(v_first_1286_);
v___x_1308_ = lean_box(0);
v_isShared_1309_ = v_isSharedCheck_1319_;
goto v_resetjp_1307_;
}
v_resetjp_1307_:
{
lean_object* v___x_1310_; lean_object* v___x_1311_; lean_object* v___x_1313_; 
v___x_1310_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_1310_, 0, v_machine_1296_);
lean_ctor_set(v___x_1310_, 1, v_stage_1288_);
lean_ctor_set(v___x_1310_, 2, v_timer_1289_);
lean_ctor_set(v___x_1310_, 3, v_inputWanted_1290_);
lean_ctor_set(v___x_1310_, 4, v_pendingHead_1292_);
lean_ctor_set(v___x_1310_, 5, v_dateSecond_1294_);
lean_ctor_set_uint8(v___x_1310_, sizeof(void*)*6, v___x_1297_);
lean_ctor_set_uint8(v___x_1310_, sizeof(void*)*6 + 1, v_writes_1295_);
lean_ctor_set_uint8(v___x_1310_, sizeof(void*)*6 + 2, v_requestEnded_1293_);
v___x_1311_ = lean_box(52);
if (v_isShared_1309_ == 0)
{
lean_ctor_set_tag(v___x_1308_, 11);
v___x_1313_ = v___x_1308_;
goto v_reusejp_1312_;
}
else
{
lean_object* v_reuseFailAlloc_1318_; 
v_reuseFailAlloc_1318_ = lean_alloc_ctor(11, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1318_, 0, v_a_1306_);
v___x_1313_ = v_reuseFailAlloc_1318_;
goto v_reusejp_1312_;
}
v_reusejp_1312_:
{
lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; lean_object* v___x_1317_; 
v___x_1314_ = lean_unsigned_to_nat(1u);
v___x_1315_ = lean_mk_empty_array_with_capacity(v___x_1314_);
v___x_1316_ = lean_array_push(v___x_1315_, v___x_1313_);
v___x_1317_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_abortWith(v___x_1310_, v___x_1311_, v___x_1316_);
return v___x_1317_;
}
}
}
else
{
lean_object* v_a_1320_; 
v_a_1320_ = lean_ctor_get(v_first_1286_, 0);
lean_inc(v_a_1320_);
lean_dec_ref_known(v_first_1286_, 1);
if (!lean_is_scalar(v_a_1320_))
{
lean_object* v_val_1324_; 
v_val_1324_ = lean_ctor_get(v_a_1320_, 0);
lean_inc(v_val_1324_);
lean_dec_ref_known(v_a_1320_, 1);
if (!lean_is_scalar(v_val_1324_))
{
lean_object* v_val_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; uint8_t v___x_1363_; 
v_val_1357_ = lean_ctor_get(v_val_1324_, 0);
lean_inc(v_val_1357_);
lean_dec_ref_known(v_val_1324_, 1);
v___x_1358_ = lean_unsigned_to_nat(1u);
v___x_1359_ = lean_mk_empty_array_with_capacity(v___x_1358_);
v___x_1360_ = lean_array_push(v___x_1359_, v_val_1357_);
v___x_1361_ = lean_array_get_size(v___x_1360_);
v___x_1362_ = lean_unsigned_to_nat(0u);
v___x_1363_ = lean_nat_dec_eq(v___x_1361_, v___x_1362_);
if (v___x_1363_ == 0)
{
lean_object* v_writer_1364_; lean_object* v_reader_1365_; lean_object* v_config_1366_; lean_object* v_request_1367_; lean_object* v_response_1368_; lean_object* v_events_1369_; lean_object* v_error_1370_; lean_object* v_date_1371_; uint8_t v_keepAlive_1372_; uint8_t v_pullBodyStalled_1373_; lean_object* v___x_1375_; uint8_t v_isShared_1376_; uint8_t v_isSharedCheck_1400_; 
v_writer_1364_ = lean_ctor_get(v_machine_1296_, 1);
v_reader_1365_ = lean_ctor_get(v_machine_1296_, 0);
v_config_1366_ = lean_ctor_get(v_machine_1296_, 2);
v_request_1367_ = lean_ctor_get(v_machine_1296_, 3);
v_response_1368_ = lean_ctor_get(v_machine_1296_, 4);
v_events_1369_ = lean_ctor_get(v_machine_1296_, 5);
v_error_1370_ = lean_ctor_get(v_machine_1296_, 6);
v_date_1371_ = lean_ctor_get(v_machine_1296_, 7);
v_keepAlive_1372_ = lean_ctor_get_uint8(v_machine_1296_, sizeof(void*)*8);
v_pullBodyStalled_1373_ = lean_ctor_get_uint8(v_machine_1296_, sizeof(void*)*8 + 1);
v_isSharedCheck_1400_ = !lean_is_exclusive(v_machine_1296_);
if (v_isSharedCheck_1400_ == 0)
{
v___x_1375_ = v_machine_1296_;
v_isShared_1376_ = v_isSharedCheck_1400_;
goto v_resetjp_1374_;
}
else
{
lean_inc(v_date_1371_);
lean_inc(v_error_1370_);
lean_inc(v_events_1369_);
lean_inc(v_response_1368_);
lean_inc(v_request_1367_);
lean_inc(v_config_1366_);
lean_inc(v_writer_1364_);
lean_inc(v_reader_1365_);
lean_dec(v_machine_1296_);
v___x_1375_ = lean_box(0);
v_isShared_1376_ = v_isSharedCheck_1400_;
goto v_resetjp_1374_;
}
v_resetjp_1374_:
{
lean_object* v_state_1377_; lean_object* v_framing_1378_; lean_object* v_userData_1379_; lean_object* v_userDataBytes_1380_; uint8_t v_userClosedBody_1381_; lean_object* v_outputData_1382_; lean_object* v___x_1384_; uint8_t v_isShared_1385_; uint8_t v_isSharedCheck_1399_; 
v_state_1377_ = lean_ctor_get(v_writer_1364_, 0);
v_framing_1378_ = lean_ctor_get(v_writer_1364_, 1);
v_userData_1379_ = lean_ctor_get(v_writer_1364_, 2);
v_userDataBytes_1380_ = lean_ctor_get(v_writer_1364_, 3);
v_userClosedBody_1381_ = lean_ctor_get_uint8(v_writer_1364_, sizeof(void*)*5);
v_outputData_1382_ = lean_ctor_get(v_writer_1364_, 4);
v_isSharedCheck_1399_ = !lean_is_exclusive(v_writer_1364_);
if (v_isSharedCheck_1399_ == 0)
{
v___x_1384_ = v_writer_1364_;
v_isShared_1385_ = v_isSharedCheck_1399_;
goto v_resetjp_1383_;
}
else
{
lean_inc(v_outputData_1382_);
lean_inc(v_userDataBytes_1380_);
lean_inc(v_userData_1379_);
lean_inc(v_framing_1378_);
lean_inc(v_state_1377_);
lean_dec(v_writer_1364_);
v___x_1384_ = lean_box(0);
v_isShared_1385_ = v_isSharedCheck_1399_;
goto v_resetjp_1383_;
}
v_resetjp_1383_:
{
lean_object* v___x_1386_; lean_object* v___y_1388_; uint8_t v___x_1395_; 
v___x_1386_ = l_Array_append___redArg(v_userData_1379_, v___x_1360_);
v___x_1395_ = lean_nat_dec_lt(v___x_1362_, v___x_1361_);
if (v___x_1395_ == 0)
{
lean_dec_ref(v___x_1360_);
v___y_1388_ = v_userDataBytes_1380_;
goto v___jp_1387_;
}
else
{
size_t v___x_1396_; size_t v___x_1397_; lean_object* v___x_1398_; 
v___x_1396_ = ((size_t)0ULL);
v___x_1397_ = lean_usize_of_nat(v___x_1361_);
v___x_1398_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond_spec__0(v___x_1360_, v___x_1396_, v___x_1397_, v_userDataBytes_1380_);
lean_dec_ref(v___x_1360_);
v___y_1388_ = v___x_1398_;
goto v___jp_1387_;
}
v___jp_1387_:
{
lean_object* v___x_1390_; 
if (v_isShared_1385_ == 0)
{
lean_ctor_set(v___x_1384_, 3, v___y_1388_);
lean_ctor_set(v___x_1384_, 2, v___x_1386_);
v___x_1390_ = v___x_1384_;
goto v_reusejp_1389_;
}
else
{
lean_object* v_reuseFailAlloc_1394_; 
v_reuseFailAlloc_1394_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1394_, 0, v_state_1377_);
lean_ctor_set(v_reuseFailAlloc_1394_, 1, v_framing_1378_);
lean_ctor_set(v_reuseFailAlloc_1394_, 2, v___x_1386_);
lean_ctor_set(v_reuseFailAlloc_1394_, 3, v___y_1388_);
lean_ctor_set(v_reuseFailAlloc_1394_, 4, v_outputData_1382_);
lean_ctor_set_uint8(v_reuseFailAlloc_1394_, sizeof(void*)*5, v_userClosedBody_1381_);
v___x_1390_ = v_reuseFailAlloc_1394_;
goto v_reusejp_1389_;
}
v_reusejp_1389_:
{
lean_object* v___x_1392_; 
if (v_isShared_1376_ == 0)
{
lean_ctor_set(v___x_1375_, 1, v___x_1390_);
v___x_1392_ = v___x_1375_;
goto v_reusejp_1391_;
}
else
{
lean_object* v_reuseFailAlloc_1393_; 
v_reuseFailAlloc_1393_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v_reuseFailAlloc_1393_, 0, v_reader_1365_);
lean_ctor_set(v_reuseFailAlloc_1393_, 1, v___x_1390_);
lean_ctor_set(v_reuseFailAlloc_1393_, 2, v_config_1366_);
lean_ctor_set(v_reuseFailAlloc_1393_, 3, v_request_1367_);
lean_ctor_set(v_reuseFailAlloc_1393_, 4, v_response_1368_);
lean_ctor_set(v_reuseFailAlloc_1393_, 5, v_events_1369_);
lean_ctor_set(v_reuseFailAlloc_1393_, 6, v_error_1370_);
lean_ctor_set(v_reuseFailAlloc_1393_, 7, v_date_1371_);
lean_ctor_set_uint8(v_reuseFailAlloc_1393_, sizeof(void*)*8, v_keepAlive_1372_);
lean_ctor_set_uint8(v_reuseFailAlloc_1393_, sizeof(void*)*8 + 1, v_pullBodyStalled_1373_);
v___x_1392_ = v_reuseFailAlloc_1393_;
goto v_reusejp_1391_;
}
v_reusejp_1391_:
{
v___y_1299_ = v___x_1392_;
goto v___jp_1298_;
}
}
}
}
}
}
else
{
lean_dec_ref(v___x_1360_);
v___y_1299_ = v_machine_1296_;
goto v___jp_1298_;
}
}
else
{
lean_object* v_writer_1325_; lean_object* v_reader_1326_; lean_object* v_config_1327_; lean_object* v_request_1328_; lean_object* v_response_1329_; lean_object* v_events_1330_; lean_object* v_error_1331_; lean_object* v_date_1332_; uint8_t v_keepAlive_1333_; uint8_t v_pullBodyStalled_1334_; lean_object* v___x_1336_; uint8_t v_isShared_1337_; uint8_t v_isSharedCheck_1356_; 
v_writer_1325_ = lean_ctor_get(v_machine_1296_, 1);
v_reader_1326_ = lean_ctor_get(v_machine_1296_, 0);
v_config_1327_ = lean_ctor_get(v_machine_1296_, 2);
v_request_1328_ = lean_ctor_get(v_machine_1296_, 3);
v_response_1329_ = lean_ctor_get(v_machine_1296_, 4);
v_events_1330_ = lean_ctor_get(v_machine_1296_, 5);
v_error_1331_ = lean_ctor_get(v_machine_1296_, 6);
v_date_1332_ = lean_ctor_get(v_machine_1296_, 7);
v_keepAlive_1333_ = lean_ctor_get_uint8(v_machine_1296_, sizeof(void*)*8);
v_pullBodyStalled_1334_ = lean_ctor_get_uint8(v_machine_1296_, sizeof(void*)*8 + 1);
v_isSharedCheck_1356_ = !lean_is_exclusive(v_machine_1296_);
if (v_isSharedCheck_1356_ == 0)
{
v___x_1336_ = v_machine_1296_;
v_isShared_1337_ = v_isSharedCheck_1356_;
goto v_resetjp_1335_;
}
else
{
lean_inc(v_date_1332_);
lean_inc(v_error_1331_);
lean_inc(v_events_1330_);
lean_inc(v_response_1329_);
lean_inc(v_request_1328_);
lean_inc(v_config_1327_);
lean_inc(v_writer_1325_);
lean_inc(v_reader_1326_);
lean_dec(v_machine_1296_);
v___x_1336_ = lean_box(0);
v_isShared_1337_ = v_isSharedCheck_1356_;
goto v_resetjp_1335_;
}
v_resetjp_1335_:
{
lean_object* v_state_1338_; lean_object* v_framing_1339_; lean_object* v_userData_1340_; lean_object* v_userDataBytes_1341_; lean_object* v_outputData_1342_; lean_object* v___x_1344_; uint8_t v_isShared_1345_; uint8_t v_isSharedCheck_1355_; 
v_state_1338_ = lean_ctor_get(v_writer_1325_, 0);
v_framing_1339_ = lean_ctor_get(v_writer_1325_, 1);
v_userData_1340_ = lean_ctor_get(v_writer_1325_, 2);
v_userDataBytes_1341_ = lean_ctor_get(v_writer_1325_, 3);
v_outputData_1342_ = lean_ctor_get(v_writer_1325_, 4);
v_isSharedCheck_1355_ = !lean_is_exclusive(v_writer_1325_);
if (v_isSharedCheck_1355_ == 0)
{
v___x_1344_ = v_writer_1325_;
v_isShared_1345_ = v_isSharedCheck_1355_;
goto v_resetjp_1343_;
}
else
{
lean_inc(v_outputData_1342_);
lean_inc(v_userDataBytes_1341_);
lean_inc(v_userData_1340_);
lean_inc(v_framing_1339_);
lean_inc(v_state_1338_);
lean_dec(v_writer_1325_);
v___x_1344_ = lean_box(0);
v_isShared_1345_ = v_isSharedCheck_1355_;
goto v_resetjp_1343_;
}
v_resetjp_1343_:
{
lean_object* v___x_1347_; 
if (v_isShared_1345_ == 0)
{
v___x_1347_ = v___x_1344_;
goto v_reusejp_1346_;
}
else
{
lean_object* v_reuseFailAlloc_1354_; 
v_reuseFailAlloc_1354_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1354_, 0, v_state_1338_);
lean_ctor_set(v_reuseFailAlloc_1354_, 1, v_framing_1339_);
lean_ctor_set(v_reuseFailAlloc_1354_, 2, v_userData_1340_);
lean_ctor_set(v_reuseFailAlloc_1354_, 3, v_userDataBytes_1341_);
lean_ctor_set(v_reuseFailAlloc_1354_, 4, v_outputData_1342_);
v___x_1347_ = v_reuseFailAlloc_1354_;
goto v_reusejp_1346_;
}
v_reusejp_1346_:
{
lean_object* v___x_1349_; 
lean_ctor_set_uint8(v___x_1347_, sizeof(void*)*5, v_writes_1295_);
if (v_isShared_1337_ == 0)
{
lean_ctor_set(v___x_1336_, 1, v___x_1347_);
v___x_1349_ = v___x_1336_;
goto v_reusejp_1348_;
}
else
{
lean_object* v_reuseFailAlloc_1353_; 
v_reuseFailAlloc_1353_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v_reuseFailAlloc_1353_, 0, v_reader_1326_);
lean_ctor_set(v_reuseFailAlloc_1353_, 1, v___x_1347_);
lean_ctor_set(v_reuseFailAlloc_1353_, 2, v_config_1327_);
lean_ctor_set(v_reuseFailAlloc_1353_, 3, v_request_1328_);
lean_ctor_set(v_reuseFailAlloc_1353_, 4, v_response_1329_);
lean_ctor_set(v_reuseFailAlloc_1353_, 5, v_events_1330_);
lean_ctor_set(v_reuseFailAlloc_1353_, 6, v_error_1331_);
lean_ctor_set(v_reuseFailAlloc_1353_, 7, v_date_1332_);
lean_ctor_set_uint8(v_reuseFailAlloc_1353_, sizeof(void*)*8, v_keepAlive_1333_);
lean_ctor_set_uint8(v_reuseFailAlloc_1353_, sizeof(void*)*8 + 1, v_pullBodyStalled_1334_);
v___x_1349_ = v_reuseFailAlloc_1353_;
goto v_reusejp_1348_;
}
v_reusejp_1348_:
{
lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; 
v___x_1350_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_1350_, 0, v___x_1349_);
lean_ctor_set(v___x_1350_, 1, v_stage_1288_);
lean_ctor_set(v___x_1350_, 2, v_timer_1289_);
lean_ctor_set(v___x_1350_, 3, v_inputWanted_1290_);
lean_ctor_set(v___x_1350_, 4, v_pendingHead_1292_);
lean_ctor_set(v___x_1350_, 5, v_dateSecond_1294_);
lean_ctor_set_uint8(v___x_1350_, sizeof(void*)*6, v___x_1297_);
lean_ctor_set_uint8(v___x_1350_, sizeof(void*)*6 + 1, v_responseBody_1291_);
lean_ctor_set_uint8(v___x_1350_, sizeof(void*)*6 + 2, v_requestEnded_1293_);
v___x_1351_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond___closed__0));
v___x_1352_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1352_, 0, v___x_1350_);
lean_ctor_set(v___x_1352_, 1, v___x_1351_);
return v___x_1352_;
}
}
}
}
}
}
else
{
lean_object* v___x_1321_; lean_object* v___x_1322_; lean_object* v___x_1323_; 
v___x_1321_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_1321_, 0, v_machine_1296_);
lean_ctor_set(v___x_1321_, 1, v_stage_1288_);
lean_ctor_set(v___x_1321_, 2, v_timer_1289_);
lean_ctor_set(v___x_1321_, 3, v_inputWanted_1290_);
lean_ctor_set(v___x_1321_, 4, v_pendingHead_1292_);
lean_ctor_set(v___x_1321_, 5, v_dateSecond_1294_);
lean_ctor_set_uint8(v___x_1321_, sizeof(void*)*6, v___x_1297_);
lean_ctor_set_uint8(v___x_1321_, sizeof(void*)*6 + 1, v_writes_1295_);
lean_ctor_set_uint8(v___x_1321_, sizeof(void*)*6 + 2, v_requestEnded_1293_);
v___x_1322_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1323_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1323_, 0, v___x_1321_);
lean_ctor_set(v___x_1323_, 1, v___x_1322_);
return v___x_1323_;
}
}
}
v___jp_1298_:
{
lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; 
v___x_1300_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_1300_, 0, v___y_1299_);
lean_ctor_set(v___x_1300_, 1, v_stage_1288_);
lean_ctor_set(v___x_1300_, 2, v_timer_1289_);
lean_ctor_set(v___x_1300_, 3, v_inputWanted_1290_);
lean_ctor_set(v___x_1300_, 4, v_pendingHead_1292_);
lean_ctor_set(v___x_1300_, 5, v_dateSecond_1294_);
lean_ctor_set_uint8(v___x_1300_, sizeof(void*)*6, v___x_1297_);
lean_ctor_set_uint8(v___x_1300_, sizeof(void*)*6 + 1, v_writes_1295_);
lean_ctor_set_uint8(v___x_1300_, sizeof(void*)*6 + 2, v_requestEnded_1293_);
v___x_1301_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1302_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1302_, 0, v___x_1300_);
lean_ctor_set(v___x_1302_, 1, v___x_1301_);
return v___x_1302_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_apply(lean_object* v_cfg_1405_, lean_object* v_s_1406_, lean_object* v_now_1407_, lean_object* v_x_1408_){
_start:
{
lean_object* v_err_1410_; 
switch(lean_obj_tag(v_x_1408_))
{
case 0:
{
goto v___jp_1417_;
}
case 1:
{
lean_object* v_data_1423_; 
v_data_1423_ = lean_ctor_get(v_x_1408_, 0);
lean_inc(v_data_1423_);
lean_dec_ref_known(v_x_1408_, 1);
if (!lean_is_scalar(v_data_1423_))
{
lean_object* v_val_1477_; lean_object* v_machine_1478_; lean_object* v_stage_1479_; lean_object* v_timer_1480_; lean_object* v_inputWanted_1481_; uint8_t v_handlerRunning_1482_; uint8_t v_responseBody_1483_; lean_object* v_pendingHead_1484_; uint8_t v_requestEnded_1485_; lean_object* v_dateSecond_1486_; lean_object* v___x_1488_; uint8_t v_isShared_1489_; uint8_t v_isSharedCheck_1580_; 
v_val_1477_ = lean_ctor_get(v_data_1423_, 0);
lean_inc(v_val_1477_);
lean_dec_ref_known(v_data_1423_, 1);
v_machine_1478_ = lean_ctor_get(v_s_1406_, 0);
v_stage_1479_ = lean_ctor_get(v_s_1406_, 1);
v_timer_1480_ = lean_ctor_get(v_s_1406_, 2);
v_inputWanted_1481_ = lean_ctor_get(v_s_1406_, 3);
v_handlerRunning_1482_ = lean_ctor_get_uint8(v_s_1406_, sizeof(void*)*6);
v_responseBody_1483_ = lean_ctor_get_uint8(v_s_1406_, sizeof(void*)*6 + 1);
v_pendingHead_1484_ = lean_ctor_get(v_s_1406_, 4);
v_requestEnded_1485_ = lean_ctor_get_uint8(v_s_1406_, sizeof(void*)*6 + 2);
v_dateSecond_1486_ = lean_ctor_get(v_s_1406_, 5);
v_isSharedCheck_1580_ = !lean_is_exclusive(v_s_1406_);
if (v_isSharedCheck_1580_ == 0)
{
v___x_1488_ = v_s_1406_;
v_isShared_1489_ = v_isSharedCheck_1580_;
goto v_resetjp_1487_;
}
else
{
lean_inc(v_dateSecond_1486_);
lean_inc(v_pendingHead_1484_);
lean_inc(v_inputWanted_1481_);
lean_inc(v_timer_1480_);
lean_inc(v_stage_1479_);
lean_inc(v_machine_1478_);
lean_dec(v_s_1406_);
v___x_1488_ = lean_box(0);
v_isShared_1489_ = v_isSharedCheck_1580_;
goto v_resetjp_1487_;
}
v_resetjp_1487_:
{
lean_object* v___y_1491_; lean_object* v___y_1492_; lean_object* v___y_1499_; lean_object* v___y_1500_; lean_object* v___y_1501_; uint8_t v___y_1502_; lean_object* v___y_1503_; lean_object* v___y_1504_; lean_object* v___y_1505_; lean_object* v___y_1506_; uint8_t v___y_1507_; lean_object* v___y_1508_; lean_object* v___y_1509_; lean_object* v___y_1510_; lean_object* v___y_1511_; lean_object* v_maxHeaderBytes_1512_; lean_object* v_maxStartLineLength_1513_; lean_object* v_maxChunkLineLength_1514_; lean_object* v___y_1515_; lean_object* v___y_1516_; uint8_t v___y_1517_; lean_object* v___y_1518_; lean_object* v___y_1519_; lean_object* v___y_1535_; 
if (lean_obj_tag(v_timer_1480_) == 0)
{
lean_object* v___x_1579_; 
v___x_1579_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_headerDeadline(v_cfg_1405_, v_now_1407_);
v___y_1535_ = v___x_1579_;
goto v___jp_1534_;
}
else
{
v___y_1535_ = v_timer_1480_;
goto v___jp_1534_;
}
v___jp_1490_:
{
lean_object* v___x_1494_; 
if (v_isShared_1489_ == 0)
{
lean_ctor_set(v___x_1488_, 2, v___y_1491_);
lean_ctor_set(v___x_1488_, 0, v___y_1492_);
v___x_1494_ = v___x_1488_;
goto v_reusejp_1493_;
}
else
{
lean_object* v_reuseFailAlloc_1497_; 
v_reuseFailAlloc_1497_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1497_, 0, v___y_1492_);
lean_ctor_set(v_reuseFailAlloc_1497_, 1, v_stage_1479_);
lean_ctor_set(v_reuseFailAlloc_1497_, 2, v___y_1491_);
lean_ctor_set(v_reuseFailAlloc_1497_, 3, v_inputWanted_1481_);
lean_ctor_set(v_reuseFailAlloc_1497_, 4, v_pendingHead_1484_);
lean_ctor_set(v_reuseFailAlloc_1497_, 5, v_dateSecond_1486_);
lean_ctor_set_uint8(v_reuseFailAlloc_1497_, sizeof(void*)*6, v_handlerRunning_1482_);
lean_ctor_set_uint8(v_reuseFailAlloc_1497_, sizeof(void*)*6 + 1, v_responseBody_1483_);
lean_ctor_set_uint8(v_reuseFailAlloc_1497_, sizeof(void*)*6 + 2, v_requestEnded_1485_);
v___x_1494_ = v_reuseFailAlloc_1497_;
goto v_reusejp_1493_;
}
v_reusejp_1493_:
{
lean_object* v___x_1495_; lean_object* v___x_1496_; 
v___x_1495_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1496_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1496_, 0, v___x_1494_);
lean_ctor_set(v___x_1496_, 1, v___x_1495_);
return v___x_1496_;
}
}
v___jp_1498_:
{
lean_object* v_array_1520_; lean_object* v_idx_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; lean_object* v___x_1525_; lean_object* v___x_1526_; uint8_t v___x_1527_; 
v_array_1520_ = lean_ctor_get(v___y_1500_, 0);
v_idx_1521_ = lean_ctor_get(v___y_1500_, 1);
v___x_1522_ = lean_nat_add(v___y_1519_, v_maxHeaderBytes_1512_);
lean_dec(v_maxHeaderBytes_1512_);
lean_dec(v___y_1519_);
v___x_1523_ = lean_nat_add(v___x_1522_, v_maxStartLineLength_1513_);
lean_dec(v_maxStartLineLength_1513_);
lean_dec(v___x_1522_);
v___x_1524_ = lean_nat_add(v___x_1523_, v_maxChunkLineLength_1514_);
lean_dec(v_maxChunkLineLength_1514_);
lean_dec(v___x_1523_);
v___x_1525_ = lean_byte_array_size(v_array_1520_);
v___x_1526_ = lean_nat_sub(v___x_1525_, v_idx_1521_);
v___x_1527_ = lean_nat_dec_lt(v___x_1524_, v___x_1526_);
lean_dec(v___x_1526_);
lean_dec(v___x_1524_);
if (v___x_1527_ == 0)
{
lean_dec_ref(v___y_1518_);
lean_dec(v___y_1516_);
lean_dec_ref(v___y_1515_);
lean_dec_ref(v___y_1511_);
lean_dec_ref(v___y_1510_);
lean_dec(v___y_1509_);
lean_dec(v___y_1506_);
lean_dec_ref(v___y_1505_);
lean_dec_ref(v___y_1503_);
lean_dec(v___y_1501_);
lean_dec_ref(v___y_1500_);
lean_dec_ref(v___y_1499_);
v___y_1491_ = v___y_1508_;
v___y_1492_ = v___y_1504_;
goto v___jp_1490_;
}
else
{
lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1533_; 
lean_dec_ref(v___y_1504_);
v___x_1528_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_apply___closed__0));
v___x_1529_ = lean_array_push(v___y_1510_, v___x_1528_);
v___x_1530_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_apply___closed__1));
v___x_1531_ = lean_box(6);
v___x_1532_ = lean_alloc_ctor(0, 7, 2);
lean_ctor_set(v___x_1532_, 0, v___x_1531_);
lean_ctor_set(v___x_1532_, 1, v___y_1500_);
lean_ctor_set(v___x_1532_, 2, v___y_1506_);
lean_ctor_set(v___x_1532_, 3, v___y_1501_);
lean_ctor_set(v___x_1532_, 4, v___y_1509_);
lean_ctor_set(v___x_1532_, 5, v___y_1518_);
lean_ctor_set(v___x_1532_, 6, v___y_1499_);
lean_ctor_set_uint8(v___x_1532_, sizeof(void*)*7, v___y_1517_);
lean_ctor_set_uint8(v___x_1532_, sizeof(void*)*7 + 1, v___y_1507_);
v___x_1533_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_1533_, 0, v___x_1532_);
lean_ctor_set(v___x_1533_, 1, v___y_1515_);
lean_ctor_set(v___x_1533_, 2, v___y_1511_);
lean_ctor_set(v___x_1533_, 3, v___y_1503_);
lean_ctor_set(v___x_1533_, 4, v___y_1505_);
lean_ctor_set(v___x_1533_, 5, v___x_1529_);
lean_ctor_set(v___x_1533_, 6, v___x_1530_);
lean_ctor_set(v___x_1533_, 7, v___y_1516_);
lean_ctor_set_uint8(v___x_1533_, sizeof(void*)*8, v___y_1502_);
lean_ctor_set_uint8(v___x_1533_, sizeof(void*)*8 + 1, v___y_1502_);
v___y_1491_ = v___y_1508_;
v___y_1492_ = v___x_1533_;
goto v___jp_1490_;
}
}
v___jp_1534_:
{
lean_object* v_reader_1536_; lean_object* v_state_1537_; 
v_reader_1536_ = lean_ctor_get(v_machine_1478_, 0);
lean_inc_ref(v_reader_1536_);
v_state_1537_ = lean_ctor_get(v_reader_1536_, 0);
lean_inc(v_state_1537_);
if (lean_obj_tag(v_state_1537_) == 6)
{
lean_dec_ref(v_reader_1536_);
lean_dec(v_val_1477_);
v___y_1491_ = v___y_1535_;
v___y_1492_ = v_machine_1478_;
goto v___jp_1490_;
}
else
{
lean_object* v_error_1538_; 
v_error_1538_ = lean_ctor_get(v_machine_1478_, 6);
if (!lean_is_scalar(v_error_1538_))
{
lean_dec(v_state_1537_);
lean_dec_ref(v_reader_1536_);
lean_dec(v_val_1477_);
v___y_1491_ = v___y_1535_;
v___y_1492_ = v_machine_1478_;
goto v___jp_1490_;
}
else
{
lean_object* v_config_1539_; lean_object* v_writer_1540_; lean_object* v_request_1541_; lean_object* v_response_1542_; lean_object* v_events_1543_; lean_object* v_date_1544_; uint8_t v_keepAlive_1545_; lean_object* v___x_1547_; uint8_t v_isShared_1548_; uint8_t v_isSharedCheck_1576_; 
lean_inc(v_error_1538_);
v_config_1539_ = lean_ctor_get(v_machine_1478_, 2);
v_writer_1540_ = lean_ctor_get(v_machine_1478_, 1);
v_request_1541_ = lean_ctor_get(v_machine_1478_, 3);
v_response_1542_ = lean_ctor_get(v_machine_1478_, 4);
v_events_1543_ = lean_ctor_get(v_machine_1478_, 5);
v_date_1544_ = lean_ctor_get(v_machine_1478_, 7);
v_keepAlive_1545_ = lean_ctor_get_uint8(v_machine_1478_, sizeof(void*)*8);
v_isSharedCheck_1576_ = !lean_is_exclusive(v_machine_1478_);
if (v_isSharedCheck_1576_ == 0)
{
lean_object* v_unused_1577_; lean_object* v_unused_1578_; 
v_unused_1577_ = lean_ctor_get(v_machine_1478_, 6);
lean_dec(v_unused_1577_);
v_unused_1578_ = lean_ctor_get(v_machine_1478_, 0);
lean_dec(v_unused_1578_);
v___x_1547_ = v_machine_1478_;
v_isShared_1548_ = v_isSharedCheck_1576_;
goto v_resetjp_1546_;
}
else
{
lean_inc(v_date_1544_);
lean_inc(v_events_1543_);
lean_inc(v_response_1542_);
lean_inc(v_request_1541_);
lean_inc(v_config_1539_);
lean_inc(v_writer_1540_);
lean_dec(v_machine_1478_);
v___x_1547_ = lean_box(0);
v_isShared_1548_ = v_isSharedCheck_1576_;
goto v_resetjp_1546_;
}
v_resetjp_1546_:
{
lean_object* v_input_1549_; lean_object* v_messageCount_1550_; lean_object* v_bodyBytesRead_1551_; lean_object* v_headerBytesRead_1552_; uint8_t v_peerClosed_1553_; lean_object* v_trailers_1554_; uint8_t v_inputStopped_1555_; lean_object* v_lineScan_1556_; lean_object* v___x_1558_; uint8_t v_isShared_1559_; uint8_t v_isSharedCheck_1574_; 
v_input_1549_ = lean_ctor_get(v_reader_1536_, 1);
v_messageCount_1550_ = lean_ctor_get(v_reader_1536_, 2);
v_bodyBytesRead_1551_ = lean_ctor_get(v_reader_1536_, 3);
v_headerBytesRead_1552_ = lean_ctor_get(v_reader_1536_, 4);
v_peerClosed_1553_ = lean_ctor_get_uint8(v_reader_1536_, sizeof(void*)*7);
v_trailers_1554_ = lean_ctor_get(v_reader_1536_, 5);
v_inputStopped_1555_ = lean_ctor_get_uint8(v_reader_1536_, sizeof(void*)*7 + 1);
v_lineScan_1556_ = lean_ctor_get(v_reader_1536_, 6);
v_isSharedCheck_1574_ = !lean_is_exclusive(v_reader_1536_);
if (v_isSharedCheck_1574_ == 0)
{
lean_object* v_unused_1575_; 
v_unused_1575_ = lean_ctor_get(v_reader_1536_, 0);
lean_dec(v_unused_1575_);
v___x_1558_ = v_reader_1536_;
v_isShared_1559_ = v_isSharedCheck_1574_;
goto v_resetjp_1557_;
}
else
{
lean_inc(v_lineScan_1556_);
lean_inc(v_trailers_1554_);
lean_inc(v_headerBytesRead_1552_);
lean_inc(v_bodyBytesRead_1551_);
lean_inc(v_messageCount_1550_);
lean_inc(v_input_1549_);
lean_dec(v_reader_1536_);
v___x_1558_ = lean_box(0);
v_isShared_1559_ = v_isSharedCheck_1574_;
goto v_resetjp_1557_;
}
v_resetjp_1557_:
{
lean_object* v_maxHeaderBytes_1560_; lean_object* v_maxStartLineLength_1561_; lean_object* v_maxChunkLineLength_1562_; lean_object* v_maxBodySize_1563_; lean_object* v_maxBufferedBodyBytes_1564_; uint8_t v___x_1565_; lean_object* v___x_1566_; lean_object* v___x_1568_; 
v_maxHeaderBytes_1560_ = lean_ctor_get(v_config_1539_, 2);
lean_inc(v_maxHeaderBytes_1560_);
v_maxStartLineLength_1561_ = lean_ctor_get(v_config_1539_, 5);
lean_inc(v_maxStartLineLength_1561_);
v_maxChunkLineLength_1562_ = lean_ctor_get(v_config_1539_, 15);
lean_inc(v_maxChunkLineLength_1562_);
v_maxBodySize_1563_ = lean_ctor_get(v_config_1539_, 17);
v_maxBufferedBodyBytes_1564_ = lean_ctor_get(v_config_1539_, 18);
v___x_1565_ = 0;
v___x_1566_ = l_Std_Http_Protocol_H1_Input_append(v_input_1549_, v_val_1477_);
lean_inc_ref(v_lineScan_1556_);
lean_inc_ref(v_trailers_1554_);
lean_inc(v_headerBytesRead_1552_);
lean_inc(v_bodyBytesRead_1551_);
lean_inc(v_messageCount_1550_);
lean_inc_ref(v___x_1566_);
if (v_isShared_1559_ == 0)
{
lean_ctor_set(v___x_1558_, 1, v___x_1566_);
v___x_1568_ = v___x_1558_;
goto v_reusejp_1567_;
}
else
{
lean_object* v_reuseFailAlloc_1573_; 
v_reuseFailAlloc_1573_ = lean_alloc_ctor(0, 7, 2);
lean_ctor_set(v_reuseFailAlloc_1573_, 0, v_state_1537_);
lean_ctor_set(v_reuseFailAlloc_1573_, 1, v___x_1566_);
lean_ctor_set(v_reuseFailAlloc_1573_, 2, v_messageCount_1550_);
lean_ctor_set(v_reuseFailAlloc_1573_, 3, v_bodyBytesRead_1551_);
lean_ctor_set(v_reuseFailAlloc_1573_, 4, v_headerBytesRead_1552_);
lean_ctor_set(v_reuseFailAlloc_1573_, 5, v_trailers_1554_);
lean_ctor_set(v_reuseFailAlloc_1573_, 6, v_lineScan_1556_);
lean_ctor_set_uint8(v_reuseFailAlloc_1573_, sizeof(void*)*7, v_peerClosed_1553_);
lean_ctor_set_uint8(v_reuseFailAlloc_1573_, sizeof(void*)*7 + 1, v_inputStopped_1555_);
v___x_1568_ = v_reuseFailAlloc_1573_;
goto v_reusejp_1567_;
}
v_reusejp_1567_:
{
lean_object* v_machine_1570_; 
lean_inc(v_date_1544_);
lean_inc_ref(v_events_1543_);
lean_inc_ref(v_response_1542_);
lean_inc_ref(v_request_1541_);
lean_inc_ref(v_config_1539_);
lean_inc_ref(v_writer_1540_);
if (v_isShared_1548_ == 0)
{
lean_ctor_set(v___x_1547_, 0, v___x_1568_);
v_machine_1570_ = v___x_1547_;
goto v_reusejp_1569_;
}
else
{
lean_object* v_reuseFailAlloc_1572_; 
v_reuseFailAlloc_1572_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v_reuseFailAlloc_1572_, 0, v___x_1568_);
lean_ctor_set(v_reuseFailAlloc_1572_, 1, v_writer_1540_);
lean_ctor_set(v_reuseFailAlloc_1572_, 2, v_config_1539_);
lean_ctor_set(v_reuseFailAlloc_1572_, 3, v_request_1541_);
lean_ctor_set(v_reuseFailAlloc_1572_, 4, v_response_1542_);
lean_ctor_set(v_reuseFailAlloc_1572_, 5, v_events_1543_);
lean_ctor_set(v_reuseFailAlloc_1572_, 6, v_error_1538_);
lean_ctor_set(v_reuseFailAlloc_1572_, 7, v_date_1544_);
lean_ctor_set_uint8(v_reuseFailAlloc_1572_, sizeof(void*)*8, v_keepAlive_1545_);
v_machine_1570_ = v_reuseFailAlloc_1572_;
goto v_reusejp_1569_;
}
v_reusejp_1569_:
{
lean_ctor_set_uint8(v_machine_1570_, sizeof(void*)*8 + 1, v___x_1565_);
if (!lean_is_scalar(v_maxBufferedBodyBytes_1564_))
{
lean_object* v_val_1571_; 
v_val_1571_ = lean_ctor_get(v_maxBufferedBodyBytes_1564_, 0);
lean_inc(v_val_1571_);
v___y_1499_ = v_lineScan_1556_;
v___y_1500_ = v___x_1566_;
v___y_1501_ = v_bodyBytesRead_1551_;
v___y_1502_ = v___x_1565_;
v___y_1503_ = v_request_1541_;
v___y_1504_ = v_machine_1570_;
v___y_1505_ = v_response_1542_;
v___y_1506_ = v_messageCount_1550_;
v___y_1507_ = v_inputStopped_1555_;
v___y_1508_ = v___y_1535_;
v___y_1509_ = v_headerBytesRead_1552_;
v___y_1510_ = v_events_1543_;
v___y_1511_ = v_config_1539_;
v_maxHeaderBytes_1512_ = v_maxHeaderBytes_1560_;
v_maxStartLineLength_1513_ = v_maxStartLineLength_1561_;
v_maxChunkLineLength_1514_ = v_maxChunkLineLength_1562_;
v___y_1515_ = v_writer_1540_;
v___y_1516_ = v_date_1544_;
v___y_1517_ = v_peerClosed_1553_;
v___y_1518_ = v_trailers_1554_;
v___y_1519_ = v_val_1571_;
goto v___jp_1498_;
}
else
{
lean_inc(v_maxBodySize_1563_);
v___y_1499_ = v_lineScan_1556_;
v___y_1500_ = v___x_1566_;
v___y_1501_ = v_bodyBytesRead_1551_;
v___y_1502_ = v___x_1565_;
v___y_1503_ = v_request_1541_;
v___y_1504_ = v_machine_1570_;
v___y_1505_ = v_response_1542_;
v___y_1506_ = v_messageCount_1550_;
v___y_1507_ = v_inputStopped_1555_;
v___y_1508_ = v___y_1535_;
v___y_1509_ = v_headerBytesRead_1552_;
v___y_1510_ = v_events_1543_;
v___y_1511_ = v_config_1539_;
v_maxHeaderBytes_1512_ = v_maxHeaderBytes_1560_;
v_maxStartLineLength_1513_ = v_maxStartLineLength_1561_;
v_maxChunkLineLength_1514_ = v_maxChunkLineLength_1562_;
v___y_1515_ = v_writer_1540_;
v___y_1516_ = v_date_1544_;
v___y_1517_ = v_peerClosed_1553_;
v___y_1518_ = v_trailers_1554_;
v___y_1519_ = v_maxBodySize_1563_;
goto v___jp_1498_;
}
}
}
}
}
}
}
}
}
}
else
{
lean_object* v_machine_1424_; lean_object* v_reader_1425_; lean_object* v_stage_1426_; lean_object* v_timer_1427_; lean_object* v_inputWanted_1428_; uint8_t v_handlerRunning_1429_; uint8_t v_responseBody_1430_; lean_object* v_pendingHead_1431_; uint8_t v_requestEnded_1432_; lean_object* v_dateSecond_1433_; lean_object* v___x_1435_; uint8_t v_isShared_1436_; uint8_t v_isSharedCheck_1475_; 
v_machine_1424_ = lean_ctor_get(v_s_1406_, 0);
lean_inc_ref(v_machine_1424_);
v_reader_1425_ = lean_ctor_get(v_machine_1424_, 0);
lean_inc_ref(v_reader_1425_);
v_stage_1426_ = lean_ctor_get(v_s_1406_, 1);
v_timer_1427_ = lean_ctor_get(v_s_1406_, 2);
v_inputWanted_1428_ = lean_ctor_get(v_s_1406_, 3);
v_handlerRunning_1429_ = lean_ctor_get_uint8(v_s_1406_, sizeof(void*)*6);
v_responseBody_1430_ = lean_ctor_get_uint8(v_s_1406_, sizeof(void*)*6 + 1);
v_pendingHead_1431_ = lean_ctor_get(v_s_1406_, 4);
v_requestEnded_1432_ = lean_ctor_get_uint8(v_s_1406_, sizeof(void*)*6 + 2);
v_dateSecond_1433_ = lean_ctor_get(v_s_1406_, 5);
v_isSharedCheck_1475_ = !lean_is_exclusive(v_s_1406_);
if (v_isSharedCheck_1475_ == 0)
{
lean_object* v_unused_1476_; 
v_unused_1476_ = lean_ctor_get(v_s_1406_, 0);
lean_dec(v_unused_1476_);
v___x_1435_ = v_s_1406_;
v_isShared_1436_ = v_isSharedCheck_1475_;
goto v_resetjp_1434_;
}
else
{
lean_inc(v_dateSecond_1433_);
lean_inc(v_pendingHead_1431_);
lean_inc(v_inputWanted_1428_);
lean_inc(v_timer_1427_);
lean_inc(v_stage_1426_);
lean_dec(v_s_1406_);
v___x_1435_ = lean_box(0);
v_isShared_1436_ = v_isSharedCheck_1475_;
goto v_resetjp_1434_;
}
v_resetjp_1434_:
{
lean_object* v_writer_1437_; lean_object* v_config_1438_; lean_object* v_request_1439_; lean_object* v_response_1440_; lean_object* v_events_1441_; lean_object* v_error_1442_; lean_object* v_date_1443_; uint8_t v_keepAlive_1444_; lean_object* v___x_1446_; uint8_t v_isShared_1447_; uint8_t v_isSharedCheck_1473_; 
v_writer_1437_ = lean_ctor_get(v_machine_1424_, 1);
v_config_1438_ = lean_ctor_get(v_machine_1424_, 2);
v_request_1439_ = lean_ctor_get(v_machine_1424_, 3);
v_response_1440_ = lean_ctor_get(v_machine_1424_, 4);
v_events_1441_ = lean_ctor_get(v_machine_1424_, 5);
v_error_1442_ = lean_ctor_get(v_machine_1424_, 6);
v_date_1443_ = lean_ctor_get(v_machine_1424_, 7);
v_keepAlive_1444_ = lean_ctor_get_uint8(v_machine_1424_, sizeof(void*)*8);
v_isSharedCheck_1473_ = !lean_is_exclusive(v_machine_1424_);
if (v_isSharedCheck_1473_ == 0)
{
lean_object* v_unused_1474_; 
v_unused_1474_ = lean_ctor_get(v_machine_1424_, 0);
lean_dec(v_unused_1474_);
v___x_1446_ = v_machine_1424_;
v_isShared_1447_ = v_isSharedCheck_1473_;
goto v_resetjp_1445_;
}
else
{
lean_inc(v_date_1443_);
lean_inc(v_error_1442_);
lean_inc(v_events_1441_);
lean_inc(v_response_1440_);
lean_inc(v_request_1439_);
lean_inc(v_config_1438_);
lean_inc(v_writer_1437_);
lean_dec(v_machine_1424_);
v___x_1446_ = lean_box(0);
v_isShared_1447_ = v_isSharedCheck_1473_;
goto v_resetjp_1445_;
}
v_resetjp_1445_:
{
lean_object* v_state_1448_; lean_object* v_input_1449_; lean_object* v_messageCount_1450_; lean_object* v_bodyBytesRead_1451_; lean_object* v_headerBytesRead_1452_; lean_object* v_trailers_1453_; uint8_t v_inputStopped_1454_; lean_object* v_lineScan_1455_; lean_object* v___x_1457_; uint8_t v_isShared_1458_; uint8_t v_isSharedCheck_1472_; 
v_state_1448_ = lean_ctor_get(v_reader_1425_, 0);
v_input_1449_ = lean_ctor_get(v_reader_1425_, 1);
v_messageCount_1450_ = lean_ctor_get(v_reader_1425_, 2);
v_bodyBytesRead_1451_ = lean_ctor_get(v_reader_1425_, 3);
v_headerBytesRead_1452_ = lean_ctor_get(v_reader_1425_, 4);
v_trailers_1453_ = lean_ctor_get(v_reader_1425_, 5);
v_inputStopped_1454_ = lean_ctor_get_uint8(v_reader_1425_, sizeof(void*)*7 + 1);
v_lineScan_1455_ = lean_ctor_get(v_reader_1425_, 6);
v_isSharedCheck_1472_ = !lean_is_exclusive(v_reader_1425_);
if (v_isSharedCheck_1472_ == 0)
{
v___x_1457_ = v_reader_1425_;
v_isShared_1458_ = v_isSharedCheck_1472_;
goto v_resetjp_1456_;
}
else
{
lean_inc(v_lineScan_1455_);
lean_inc(v_trailers_1453_);
lean_inc(v_headerBytesRead_1452_);
lean_inc(v_bodyBytesRead_1451_);
lean_inc(v_messageCount_1450_);
lean_inc(v_input_1449_);
lean_inc(v_state_1448_);
lean_dec(v_reader_1425_);
v___x_1457_ = lean_box(0);
v_isShared_1458_ = v_isSharedCheck_1472_;
goto v_resetjp_1456_;
}
v_resetjp_1456_:
{
uint8_t v___x_1459_; lean_object* v___x_1461_; 
v___x_1459_ = 1;
if (v_isShared_1458_ == 0)
{
v___x_1461_ = v___x_1457_;
goto v_reusejp_1460_;
}
else
{
lean_object* v_reuseFailAlloc_1471_; 
v_reuseFailAlloc_1471_ = lean_alloc_ctor(0, 7, 2);
lean_ctor_set(v_reuseFailAlloc_1471_, 0, v_state_1448_);
lean_ctor_set(v_reuseFailAlloc_1471_, 1, v_input_1449_);
lean_ctor_set(v_reuseFailAlloc_1471_, 2, v_messageCount_1450_);
lean_ctor_set(v_reuseFailAlloc_1471_, 3, v_bodyBytesRead_1451_);
lean_ctor_set(v_reuseFailAlloc_1471_, 4, v_headerBytesRead_1452_);
lean_ctor_set(v_reuseFailAlloc_1471_, 5, v_trailers_1453_);
lean_ctor_set(v_reuseFailAlloc_1471_, 6, v_lineScan_1455_);
lean_ctor_set_uint8(v_reuseFailAlloc_1471_, sizeof(void*)*7 + 1, v_inputStopped_1454_);
v___x_1461_ = v_reuseFailAlloc_1471_;
goto v_reusejp_1460_;
}
v_reusejp_1460_:
{
uint8_t v___x_1462_; lean_object* v___x_1464_; 
lean_ctor_set_uint8(v___x_1461_, sizeof(void*)*7, v___x_1459_);
v___x_1462_ = 0;
if (v_isShared_1447_ == 0)
{
lean_ctor_set(v___x_1446_, 0, v___x_1461_);
v___x_1464_ = v___x_1446_;
goto v_reusejp_1463_;
}
else
{
lean_object* v_reuseFailAlloc_1470_; 
v_reuseFailAlloc_1470_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v_reuseFailAlloc_1470_, 0, v___x_1461_);
lean_ctor_set(v_reuseFailAlloc_1470_, 1, v_writer_1437_);
lean_ctor_set(v_reuseFailAlloc_1470_, 2, v_config_1438_);
lean_ctor_set(v_reuseFailAlloc_1470_, 3, v_request_1439_);
lean_ctor_set(v_reuseFailAlloc_1470_, 4, v_response_1440_);
lean_ctor_set(v_reuseFailAlloc_1470_, 5, v_events_1441_);
lean_ctor_set(v_reuseFailAlloc_1470_, 6, v_error_1442_);
lean_ctor_set(v_reuseFailAlloc_1470_, 7, v_date_1443_);
lean_ctor_set_uint8(v_reuseFailAlloc_1470_, sizeof(void*)*8, v_keepAlive_1444_);
v___x_1464_ = v_reuseFailAlloc_1470_;
goto v_reusejp_1463_;
}
v_reusejp_1463_:
{
lean_object* v___x_1466_; 
lean_ctor_set_uint8(v___x_1464_, sizeof(void*)*8 + 1, v___x_1462_);
if (v_isShared_1436_ == 0)
{
lean_ctor_set(v___x_1435_, 0, v___x_1464_);
v___x_1466_ = v___x_1435_;
goto v_reusejp_1465_;
}
else
{
lean_object* v_reuseFailAlloc_1469_; 
v_reuseFailAlloc_1469_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1469_, 0, v___x_1464_);
lean_ctor_set(v_reuseFailAlloc_1469_, 1, v_stage_1426_);
lean_ctor_set(v_reuseFailAlloc_1469_, 2, v_timer_1427_);
lean_ctor_set(v_reuseFailAlloc_1469_, 3, v_inputWanted_1428_);
lean_ctor_set(v_reuseFailAlloc_1469_, 4, v_pendingHead_1431_);
lean_ctor_set(v_reuseFailAlloc_1469_, 5, v_dateSecond_1433_);
lean_ctor_set_uint8(v_reuseFailAlloc_1469_, sizeof(void*)*6, v_handlerRunning_1429_);
lean_ctor_set_uint8(v_reuseFailAlloc_1469_, sizeof(void*)*6 + 1, v_responseBody_1430_);
lean_ctor_set_uint8(v_reuseFailAlloc_1469_, sizeof(void*)*6 + 2, v_requestEnded_1432_);
v___x_1466_ = v_reuseFailAlloc_1469_;
goto v_reusejp_1465_;
}
v_reusejp_1465_:
{
lean_object* v___x_1467_; lean_object* v___x_1468_; 
v___x_1467_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1468_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1468_, 0, v___x_1466_);
lean_ctor_set(v___x_1468_, 1, v___x_1467_);
return v___x_1468_;
}
}
}
}
}
}
}
}
case 3:
{
lean_object* v_head_1581_; lean_object* v_size_1582_; lean_object* v_first_1583_; lean_object* v___x_1584_; 
v_head_1581_ = lean_ctor_get(v_x_1408_, 0);
lean_inc_ref(v_head_1581_);
v_size_1582_ = lean_ctor_get(v_x_1408_, 1);
lean_inc(v_size_1582_);
v_first_1583_ = lean_ctor_get(v_x_1408_, 2);
lean_inc_ref(v_first_1583_);
lean_dec_ref_known(v_x_1408_, 3);
v___x_1584_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond(v_s_1406_, v_head_1581_, v_size_1582_, v_first_1583_);
return v___x_1584_;
}
case 4:
{
lean_object* v_err_1585_; 
v_err_1585_ = lean_ctor_get(v_x_1408_, 0);
lean_inc(v_err_1585_);
lean_dec_ref_known(v_x_1408_, 1);
v_err_1410_ = v_err_1585_;
goto v___jp_1409_;
}
case 5:
{
lean_object* v_chunk_1586_; 
v_chunk_1586_ = lean_ctor_get(v_x_1408_, 0);
lean_inc(v_chunk_1586_);
lean_dec_ref_known(v_x_1408_, 1);
if (!lean_is_scalar(v_chunk_1586_))
{
lean_object* v_val_1637_; lean_object* v_machine_1638_; lean_object* v_stage_1639_; lean_object* v_timer_1640_; lean_object* v_inputWanted_1641_; uint8_t v_handlerRunning_1642_; uint8_t v_responseBody_1643_; lean_object* v_pendingHead_1644_; uint8_t v_requestEnded_1645_; lean_object* v_dateSecond_1646_; lean_object* v___x_1648_; uint8_t v_isShared_1649_; uint8_t v_isSharedCheck_1700_; 
v_val_1637_ = lean_ctor_get(v_chunk_1586_, 0);
lean_inc(v_val_1637_);
lean_dec_ref_known(v_chunk_1586_, 1);
v_machine_1638_ = lean_ctor_get(v_s_1406_, 0);
v_stage_1639_ = lean_ctor_get(v_s_1406_, 1);
v_timer_1640_ = lean_ctor_get(v_s_1406_, 2);
v_inputWanted_1641_ = lean_ctor_get(v_s_1406_, 3);
v_handlerRunning_1642_ = lean_ctor_get_uint8(v_s_1406_, sizeof(void*)*6);
v_responseBody_1643_ = lean_ctor_get_uint8(v_s_1406_, sizeof(void*)*6 + 1);
v_pendingHead_1644_ = lean_ctor_get(v_s_1406_, 4);
v_requestEnded_1645_ = lean_ctor_get_uint8(v_s_1406_, sizeof(void*)*6 + 2);
v_dateSecond_1646_ = lean_ctor_get(v_s_1406_, 5);
v_isSharedCheck_1700_ = !lean_is_exclusive(v_s_1406_);
if (v_isSharedCheck_1700_ == 0)
{
v___x_1648_ = v_s_1406_;
v_isShared_1649_ = v_isSharedCheck_1700_;
goto v_resetjp_1647_;
}
else
{
lean_inc(v_dateSecond_1646_);
lean_inc(v_pendingHead_1644_);
lean_inc(v_inputWanted_1641_);
lean_inc(v_timer_1640_);
lean_inc(v_stage_1639_);
lean_inc(v_machine_1638_);
lean_dec(v_s_1406_);
v___x_1648_ = lean_box(0);
v_isShared_1649_ = v_isSharedCheck_1700_;
goto v_resetjp_1647_;
}
v_resetjp_1647_:
{
lean_object* v___y_1651_; lean_object* v___x_1657_; lean_object* v___x_1658_; lean_object* v___x_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; uint8_t v___x_1662_; 
v___x_1657_ = lean_unsigned_to_nat(1u);
v___x_1658_ = lean_mk_empty_array_with_capacity(v___x_1657_);
v___x_1659_ = lean_array_push(v___x_1658_, v_val_1637_);
v___x_1660_ = lean_array_get_size(v___x_1659_);
v___x_1661_ = lean_unsigned_to_nat(0u);
v___x_1662_ = lean_nat_dec_eq(v___x_1660_, v___x_1661_);
if (v___x_1662_ == 0)
{
lean_object* v_writer_1663_; lean_object* v_reader_1664_; lean_object* v_config_1665_; lean_object* v_request_1666_; lean_object* v_response_1667_; lean_object* v_events_1668_; lean_object* v_error_1669_; lean_object* v_date_1670_; uint8_t v_keepAlive_1671_; uint8_t v_pullBodyStalled_1672_; lean_object* v___x_1674_; uint8_t v_isShared_1675_; uint8_t v_isSharedCheck_1699_; 
v_writer_1663_ = lean_ctor_get(v_machine_1638_, 1);
v_reader_1664_ = lean_ctor_get(v_machine_1638_, 0);
v_config_1665_ = lean_ctor_get(v_machine_1638_, 2);
v_request_1666_ = lean_ctor_get(v_machine_1638_, 3);
v_response_1667_ = lean_ctor_get(v_machine_1638_, 4);
v_events_1668_ = lean_ctor_get(v_machine_1638_, 5);
v_error_1669_ = lean_ctor_get(v_machine_1638_, 6);
v_date_1670_ = lean_ctor_get(v_machine_1638_, 7);
v_keepAlive_1671_ = lean_ctor_get_uint8(v_machine_1638_, sizeof(void*)*8);
v_pullBodyStalled_1672_ = lean_ctor_get_uint8(v_machine_1638_, sizeof(void*)*8 + 1);
v_isSharedCheck_1699_ = !lean_is_exclusive(v_machine_1638_);
if (v_isSharedCheck_1699_ == 0)
{
v___x_1674_ = v_machine_1638_;
v_isShared_1675_ = v_isSharedCheck_1699_;
goto v_resetjp_1673_;
}
else
{
lean_inc(v_date_1670_);
lean_inc(v_error_1669_);
lean_inc(v_events_1668_);
lean_inc(v_response_1667_);
lean_inc(v_request_1666_);
lean_inc(v_config_1665_);
lean_inc(v_writer_1663_);
lean_inc(v_reader_1664_);
lean_dec(v_machine_1638_);
v___x_1674_ = lean_box(0);
v_isShared_1675_ = v_isSharedCheck_1699_;
goto v_resetjp_1673_;
}
v_resetjp_1673_:
{
lean_object* v_state_1676_; lean_object* v_framing_1677_; lean_object* v_userData_1678_; lean_object* v_userDataBytes_1679_; uint8_t v_userClosedBody_1680_; lean_object* v_outputData_1681_; lean_object* v___x_1683_; uint8_t v_isShared_1684_; uint8_t v_isSharedCheck_1698_; 
v_state_1676_ = lean_ctor_get(v_writer_1663_, 0);
v_framing_1677_ = lean_ctor_get(v_writer_1663_, 1);
v_userData_1678_ = lean_ctor_get(v_writer_1663_, 2);
v_userDataBytes_1679_ = lean_ctor_get(v_writer_1663_, 3);
v_userClosedBody_1680_ = lean_ctor_get_uint8(v_writer_1663_, sizeof(void*)*5);
v_outputData_1681_ = lean_ctor_get(v_writer_1663_, 4);
v_isSharedCheck_1698_ = !lean_is_exclusive(v_writer_1663_);
if (v_isSharedCheck_1698_ == 0)
{
v___x_1683_ = v_writer_1663_;
v_isShared_1684_ = v_isSharedCheck_1698_;
goto v_resetjp_1682_;
}
else
{
lean_inc(v_outputData_1681_);
lean_inc(v_userDataBytes_1679_);
lean_inc(v_userData_1678_);
lean_inc(v_framing_1677_);
lean_inc(v_state_1676_);
lean_dec(v_writer_1663_);
v___x_1683_ = lean_box(0);
v_isShared_1684_ = v_isSharedCheck_1698_;
goto v_resetjp_1682_;
}
v_resetjp_1682_:
{
lean_object* v___x_1685_; lean_object* v___y_1687_; uint8_t v___x_1694_; 
v___x_1685_ = l_Array_append___redArg(v_userData_1678_, v___x_1659_);
v___x_1694_ = lean_nat_dec_lt(v___x_1661_, v___x_1660_);
if (v___x_1694_ == 0)
{
lean_dec_ref(v___x_1659_);
v___y_1687_ = v_userDataBytes_1679_;
goto v___jp_1686_;
}
else
{
size_t v___x_1695_; size_t v___x_1696_; lean_object* v___x_1697_; 
v___x_1695_ = ((size_t)0ULL);
v___x_1696_ = lean_usize_of_nat(v___x_1660_);
v___x_1697_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond_spec__0(v___x_1659_, v___x_1695_, v___x_1696_, v_userDataBytes_1679_);
lean_dec_ref(v___x_1659_);
v___y_1687_ = v___x_1697_;
goto v___jp_1686_;
}
v___jp_1686_:
{
lean_object* v___x_1689_; 
if (v_isShared_1684_ == 0)
{
lean_ctor_set(v___x_1683_, 3, v___y_1687_);
lean_ctor_set(v___x_1683_, 2, v___x_1685_);
v___x_1689_ = v___x_1683_;
goto v_reusejp_1688_;
}
else
{
lean_object* v_reuseFailAlloc_1693_; 
v_reuseFailAlloc_1693_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1693_, 0, v_state_1676_);
lean_ctor_set(v_reuseFailAlloc_1693_, 1, v_framing_1677_);
lean_ctor_set(v_reuseFailAlloc_1693_, 2, v___x_1685_);
lean_ctor_set(v_reuseFailAlloc_1693_, 3, v___y_1687_);
lean_ctor_set(v_reuseFailAlloc_1693_, 4, v_outputData_1681_);
lean_ctor_set_uint8(v_reuseFailAlloc_1693_, sizeof(void*)*5, v_userClosedBody_1680_);
v___x_1689_ = v_reuseFailAlloc_1693_;
goto v_reusejp_1688_;
}
v_reusejp_1688_:
{
lean_object* v___x_1691_; 
if (v_isShared_1675_ == 0)
{
lean_ctor_set(v___x_1674_, 1, v___x_1689_);
v___x_1691_ = v___x_1674_;
goto v_reusejp_1690_;
}
else
{
lean_object* v_reuseFailAlloc_1692_; 
v_reuseFailAlloc_1692_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v_reuseFailAlloc_1692_, 0, v_reader_1664_);
lean_ctor_set(v_reuseFailAlloc_1692_, 1, v___x_1689_);
lean_ctor_set(v_reuseFailAlloc_1692_, 2, v_config_1665_);
lean_ctor_set(v_reuseFailAlloc_1692_, 3, v_request_1666_);
lean_ctor_set(v_reuseFailAlloc_1692_, 4, v_response_1667_);
lean_ctor_set(v_reuseFailAlloc_1692_, 5, v_events_1668_);
lean_ctor_set(v_reuseFailAlloc_1692_, 6, v_error_1669_);
lean_ctor_set(v_reuseFailAlloc_1692_, 7, v_date_1670_);
lean_ctor_set_uint8(v_reuseFailAlloc_1692_, sizeof(void*)*8, v_keepAlive_1671_);
lean_ctor_set_uint8(v_reuseFailAlloc_1692_, sizeof(void*)*8 + 1, v_pullBodyStalled_1672_);
v___x_1691_ = v_reuseFailAlloc_1692_;
goto v_reusejp_1690_;
}
v_reusejp_1690_:
{
v___y_1651_ = v___x_1691_;
goto v___jp_1650_;
}
}
}
}
}
}
else
{
lean_dec_ref(v___x_1659_);
v___y_1651_ = v_machine_1638_;
goto v___jp_1650_;
}
v___jp_1650_:
{
lean_object* v___x_1653_; 
if (v_isShared_1649_ == 0)
{
lean_ctor_set(v___x_1648_, 0, v___y_1651_);
v___x_1653_ = v___x_1648_;
goto v_reusejp_1652_;
}
else
{
lean_object* v_reuseFailAlloc_1656_; 
v_reuseFailAlloc_1656_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1656_, 0, v___y_1651_);
lean_ctor_set(v_reuseFailAlloc_1656_, 1, v_stage_1639_);
lean_ctor_set(v_reuseFailAlloc_1656_, 2, v_timer_1640_);
lean_ctor_set(v_reuseFailAlloc_1656_, 3, v_inputWanted_1641_);
lean_ctor_set(v_reuseFailAlloc_1656_, 4, v_pendingHead_1644_);
lean_ctor_set(v_reuseFailAlloc_1656_, 5, v_dateSecond_1646_);
lean_ctor_set_uint8(v_reuseFailAlloc_1656_, sizeof(void*)*6, v_handlerRunning_1642_);
lean_ctor_set_uint8(v_reuseFailAlloc_1656_, sizeof(void*)*6 + 1, v_responseBody_1643_);
lean_ctor_set_uint8(v_reuseFailAlloc_1656_, sizeof(void*)*6 + 2, v_requestEnded_1645_);
v___x_1653_ = v_reuseFailAlloc_1656_;
goto v_reusejp_1652_;
}
v_reusejp_1652_:
{
lean_object* v___x_1654_; lean_object* v___x_1655_; 
v___x_1654_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1655_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1655_, 0, v___x_1653_);
lean_ctor_set(v___x_1655_, 1, v___x_1654_);
return v___x_1655_;
}
}
}
}
else
{
lean_object* v_machine_1587_; lean_object* v_writer_1588_; lean_object* v_stage_1589_; lean_object* v_timer_1590_; lean_object* v_inputWanted_1591_; uint8_t v_handlerRunning_1592_; lean_object* v_pendingHead_1593_; uint8_t v_requestEnded_1594_; lean_object* v_dateSecond_1595_; lean_object* v___x_1597_; uint8_t v_isShared_1598_; uint8_t v_isSharedCheck_1635_; 
v_machine_1587_ = lean_ctor_get(v_s_1406_, 0);
lean_inc_ref(v_machine_1587_);
v_writer_1588_ = lean_ctor_get(v_machine_1587_, 1);
lean_inc_ref(v_writer_1588_);
v_stage_1589_ = lean_ctor_get(v_s_1406_, 1);
v_timer_1590_ = lean_ctor_get(v_s_1406_, 2);
v_inputWanted_1591_ = lean_ctor_get(v_s_1406_, 3);
v_handlerRunning_1592_ = lean_ctor_get_uint8(v_s_1406_, sizeof(void*)*6);
v_pendingHead_1593_ = lean_ctor_get(v_s_1406_, 4);
v_requestEnded_1594_ = lean_ctor_get_uint8(v_s_1406_, sizeof(void*)*6 + 2);
v_dateSecond_1595_ = lean_ctor_get(v_s_1406_, 5);
v_isSharedCheck_1635_ = !lean_is_exclusive(v_s_1406_);
if (v_isSharedCheck_1635_ == 0)
{
lean_object* v_unused_1636_; 
v_unused_1636_ = lean_ctor_get(v_s_1406_, 0);
lean_dec(v_unused_1636_);
v___x_1597_ = v_s_1406_;
v_isShared_1598_ = v_isSharedCheck_1635_;
goto v_resetjp_1596_;
}
else
{
lean_inc(v_dateSecond_1595_);
lean_inc(v_pendingHead_1593_);
lean_inc(v_inputWanted_1591_);
lean_inc(v_timer_1590_);
lean_inc(v_stage_1589_);
lean_dec(v_s_1406_);
v___x_1597_ = lean_box(0);
v_isShared_1598_ = v_isSharedCheck_1635_;
goto v_resetjp_1596_;
}
v_resetjp_1596_:
{
lean_object* v_reader_1599_; lean_object* v_config_1600_; lean_object* v_request_1601_; lean_object* v_response_1602_; lean_object* v_events_1603_; lean_object* v_error_1604_; lean_object* v_date_1605_; uint8_t v_keepAlive_1606_; uint8_t v_pullBodyStalled_1607_; lean_object* v___x_1609_; uint8_t v_isShared_1610_; uint8_t v_isSharedCheck_1633_; 
v_reader_1599_ = lean_ctor_get(v_machine_1587_, 0);
v_config_1600_ = lean_ctor_get(v_machine_1587_, 2);
v_request_1601_ = lean_ctor_get(v_machine_1587_, 3);
v_response_1602_ = lean_ctor_get(v_machine_1587_, 4);
v_events_1603_ = lean_ctor_get(v_machine_1587_, 5);
v_error_1604_ = lean_ctor_get(v_machine_1587_, 6);
v_date_1605_ = lean_ctor_get(v_machine_1587_, 7);
v_keepAlive_1606_ = lean_ctor_get_uint8(v_machine_1587_, sizeof(void*)*8);
v_pullBodyStalled_1607_ = lean_ctor_get_uint8(v_machine_1587_, sizeof(void*)*8 + 1);
v_isSharedCheck_1633_ = !lean_is_exclusive(v_machine_1587_);
if (v_isSharedCheck_1633_ == 0)
{
lean_object* v_unused_1634_; 
v_unused_1634_ = lean_ctor_get(v_machine_1587_, 1);
lean_dec(v_unused_1634_);
v___x_1609_ = v_machine_1587_;
v_isShared_1610_ = v_isSharedCheck_1633_;
goto v_resetjp_1608_;
}
else
{
lean_inc(v_date_1605_);
lean_inc(v_error_1604_);
lean_inc(v_events_1603_);
lean_inc(v_response_1602_);
lean_inc(v_request_1601_);
lean_inc(v_config_1600_);
lean_inc(v_reader_1599_);
lean_dec(v_machine_1587_);
v___x_1609_ = lean_box(0);
v_isShared_1610_ = v_isSharedCheck_1633_;
goto v_resetjp_1608_;
}
v_resetjp_1608_:
{
lean_object* v_state_1611_; lean_object* v_framing_1612_; lean_object* v_userData_1613_; lean_object* v_userDataBytes_1614_; lean_object* v_outputData_1615_; lean_object* v___x_1617_; uint8_t v_isShared_1618_; uint8_t v_isSharedCheck_1632_; 
v_state_1611_ = lean_ctor_get(v_writer_1588_, 0);
v_framing_1612_ = lean_ctor_get(v_writer_1588_, 1);
v_userData_1613_ = lean_ctor_get(v_writer_1588_, 2);
v_userDataBytes_1614_ = lean_ctor_get(v_writer_1588_, 3);
v_outputData_1615_ = lean_ctor_get(v_writer_1588_, 4);
v_isSharedCheck_1632_ = !lean_is_exclusive(v_writer_1588_);
if (v_isSharedCheck_1632_ == 0)
{
v___x_1617_ = v_writer_1588_;
v_isShared_1618_ = v_isSharedCheck_1632_;
goto v_resetjp_1616_;
}
else
{
lean_inc(v_outputData_1615_);
lean_inc(v_userDataBytes_1614_);
lean_inc(v_userData_1613_);
lean_inc(v_framing_1612_);
lean_inc(v_state_1611_);
lean_dec(v_writer_1588_);
v___x_1617_ = lean_box(0);
v_isShared_1618_ = v_isSharedCheck_1632_;
goto v_resetjp_1616_;
}
v_resetjp_1616_:
{
uint8_t v___x_1619_; lean_object* v___x_1621_; 
v___x_1619_ = 1;
if (v_isShared_1618_ == 0)
{
v___x_1621_ = v___x_1617_;
goto v_reusejp_1620_;
}
else
{
lean_object* v_reuseFailAlloc_1631_; 
v_reuseFailAlloc_1631_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1631_, 0, v_state_1611_);
lean_ctor_set(v_reuseFailAlloc_1631_, 1, v_framing_1612_);
lean_ctor_set(v_reuseFailAlloc_1631_, 2, v_userData_1613_);
lean_ctor_set(v_reuseFailAlloc_1631_, 3, v_userDataBytes_1614_);
lean_ctor_set(v_reuseFailAlloc_1631_, 4, v_outputData_1615_);
v___x_1621_ = v_reuseFailAlloc_1631_;
goto v_reusejp_1620_;
}
v_reusejp_1620_:
{
lean_object* v___x_1623_; 
lean_ctor_set_uint8(v___x_1621_, sizeof(void*)*5, v___x_1619_);
if (v_isShared_1610_ == 0)
{
lean_ctor_set(v___x_1609_, 1, v___x_1621_);
v___x_1623_ = v___x_1609_;
goto v_reusejp_1622_;
}
else
{
lean_object* v_reuseFailAlloc_1630_; 
v_reuseFailAlloc_1630_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v_reuseFailAlloc_1630_, 0, v_reader_1599_);
lean_ctor_set(v_reuseFailAlloc_1630_, 1, v___x_1621_);
lean_ctor_set(v_reuseFailAlloc_1630_, 2, v_config_1600_);
lean_ctor_set(v_reuseFailAlloc_1630_, 3, v_request_1601_);
lean_ctor_set(v_reuseFailAlloc_1630_, 4, v_response_1602_);
lean_ctor_set(v_reuseFailAlloc_1630_, 5, v_events_1603_);
lean_ctor_set(v_reuseFailAlloc_1630_, 6, v_error_1604_);
lean_ctor_set(v_reuseFailAlloc_1630_, 7, v_date_1605_);
lean_ctor_set_uint8(v_reuseFailAlloc_1630_, sizeof(void*)*8, v_keepAlive_1606_);
lean_ctor_set_uint8(v_reuseFailAlloc_1630_, sizeof(void*)*8 + 1, v_pullBodyStalled_1607_);
v___x_1623_ = v_reuseFailAlloc_1630_;
goto v_reusejp_1622_;
}
v_reusejp_1622_:
{
uint8_t v___x_1624_; lean_object* v___x_1626_; 
v___x_1624_ = 0;
if (v_isShared_1598_ == 0)
{
lean_ctor_set(v___x_1597_, 0, v___x_1623_);
v___x_1626_ = v___x_1597_;
goto v_reusejp_1625_;
}
else
{
lean_object* v_reuseFailAlloc_1629_; 
v_reuseFailAlloc_1629_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1629_, 0, v___x_1623_);
lean_ctor_set(v_reuseFailAlloc_1629_, 1, v_stage_1589_);
lean_ctor_set(v_reuseFailAlloc_1629_, 2, v_timer_1590_);
lean_ctor_set(v_reuseFailAlloc_1629_, 3, v_inputWanted_1591_);
lean_ctor_set(v_reuseFailAlloc_1629_, 4, v_pendingHead_1593_);
lean_ctor_set(v_reuseFailAlloc_1629_, 5, v_dateSecond_1595_);
lean_ctor_set_uint8(v_reuseFailAlloc_1629_, sizeof(void*)*6, v_handlerRunning_1592_);
lean_ctor_set_uint8(v_reuseFailAlloc_1629_, sizeof(void*)*6 + 2, v_requestEnded_1594_);
v___x_1626_ = v_reuseFailAlloc_1629_;
goto v_reusejp_1625_;
}
v_reusejp_1625_:
{
lean_object* v___x_1627_; lean_object* v___x_1628_; 
lean_ctor_set_uint8(v___x_1626_, sizeof(void*)*6 + 1, v___x_1624_);
v___x_1627_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond___closed__0));
v___x_1628_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1628_, 0, v___x_1626_);
lean_ctor_set(v___x_1628_, 1, v___x_1627_);
return v___x_1628_;
}
}
}
}
}
}
}
}
case 6:
{
lean_object* v_err_1701_; 
v_err_1701_ = lean_ctor_get(v_x_1408_, 0);
lean_inc(v_err_1701_);
lean_dec_ref_known(v_x_1408_, 1);
v_err_1410_ = v_err_1701_;
goto v___jp_1409_;
}
case 7:
{
uint8_t v_wanted_1702_; 
v_wanted_1702_ = lean_ctor_get_uint8(v_x_1408_, 0);
lean_dec_ref_known(v_x_1408_, 0);
if (v_wanted_1702_ == 0)
{
goto v___jp_1417_;
}
else
{
lean_object* v_machine_1703_; lean_object* v_stage_1704_; lean_object* v_timer_1705_; lean_object* v_inputWanted_1706_; uint8_t v_handlerRunning_1707_; uint8_t v_responseBody_1708_; lean_object* v_pendingHead_1709_; uint8_t v_requestEnded_1710_; lean_object* v_dateSecond_1711_; lean_object* v___x_1713_; uint8_t v_isShared_1714_; uint8_t v_isSharedCheck_1786_; 
v_machine_1703_ = lean_ctor_get(v_s_1406_, 0);
v_stage_1704_ = lean_ctor_get(v_s_1406_, 1);
v_timer_1705_ = lean_ctor_get(v_s_1406_, 2);
v_inputWanted_1706_ = lean_ctor_get(v_s_1406_, 3);
v_handlerRunning_1707_ = lean_ctor_get_uint8(v_s_1406_, sizeof(void*)*6);
v_responseBody_1708_ = lean_ctor_get_uint8(v_s_1406_, sizeof(void*)*6 + 1);
v_pendingHead_1709_ = lean_ctor_get(v_s_1406_, 4);
v_requestEnded_1710_ = lean_ctor_get_uint8(v_s_1406_, sizeof(void*)*6 + 2);
v_dateSecond_1711_ = lean_ctor_get(v_s_1406_, 5);
v_isSharedCheck_1786_ = !lean_is_exclusive(v_s_1406_);
if (v_isSharedCheck_1786_ == 0)
{
v___x_1713_ = v_s_1406_;
v_isShared_1714_ = v_isSharedCheck_1786_;
goto v_resetjp_1712_;
}
else
{
lean_inc(v_dateSecond_1711_);
lean_inc(v_pendingHead_1709_);
lean_inc(v_inputWanted_1706_);
lean_inc(v_timer_1705_);
lean_inc(v_stage_1704_);
lean_inc(v_machine_1703_);
lean_dec(v_s_1406_);
v___x_1713_ = lean_box(0);
v_isShared_1714_ = v_isSharedCheck_1786_;
goto v_resetjp_1712_;
}
v_resetjp_1712_:
{
uint8_t v___x_1715_; lean_object* v___x_1716_; lean_object* v_fst_1717_; lean_object* v_snd_1718_; lean_object* v___x_1720_; uint8_t v_isShared_1721_; uint8_t v_isSharedCheck_1785_; 
v___x_1715_ = 0;
v___x_1716_ = l___private_Std_Http_Protocol_H1_0__Std_Http_Protocol_H1_Machine_pullNextChunk(v___x_1715_, v_machine_1703_);
v_fst_1717_ = lean_ctor_get(v___x_1716_, 0);
v_snd_1718_ = lean_ctor_get(v___x_1716_, 1);
v_isSharedCheck_1785_ = !lean_is_exclusive(v___x_1716_);
if (v_isSharedCheck_1785_ == 0)
{
v___x_1720_ = v___x_1716_;
v_isShared_1721_ = v_isSharedCheck_1785_;
goto v_resetjp_1719_;
}
else
{
lean_inc(v_snd_1718_);
lean_inc(v_fst_1717_);
lean_dec(v___x_1716_);
v___x_1720_ = lean_box(0);
v_isShared_1721_ = v_isSharedCheck_1785_;
goto v_resetjp_1719_;
}
v_resetjp_1719_:
{
lean_object* v_reader_1722_; lean_object* v_writer_1723_; lean_object* v_config_1724_; lean_object* v_request_1725_; lean_object* v_response_1726_; lean_object* v_events_1727_; lean_object* v_error_1728_; lean_object* v_date_1729_; uint8_t v_keepAlive_1730_; lean_object* v___x_1732_; uint8_t v_isShared_1733_; uint8_t v_isSharedCheck_1784_; 
v_reader_1722_ = lean_ctor_get(v_fst_1717_, 0);
v_writer_1723_ = lean_ctor_get(v_fst_1717_, 1);
v_config_1724_ = lean_ctor_get(v_fst_1717_, 2);
v_request_1725_ = lean_ctor_get(v_fst_1717_, 3);
v_response_1726_ = lean_ctor_get(v_fst_1717_, 4);
v_events_1727_ = lean_ctor_get(v_fst_1717_, 5);
v_error_1728_ = lean_ctor_get(v_fst_1717_, 6);
v_date_1729_ = lean_ctor_get(v_fst_1717_, 7);
v_keepAlive_1730_ = lean_ctor_get_uint8(v_fst_1717_, sizeof(void*)*8);
v_isSharedCheck_1784_ = !lean_is_exclusive(v_fst_1717_);
if (v_isSharedCheck_1784_ == 0)
{
v___x_1732_ = v_fst_1717_;
v_isShared_1733_ = v_isSharedCheck_1784_;
goto v_resetjp_1731_;
}
else
{
lean_inc(v_date_1729_);
lean_inc(v_error_1728_);
lean_inc(v_events_1727_);
lean_inc(v_response_1726_);
lean_inc(v_request_1725_);
lean_inc(v_config_1724_);
lean_inc(v_writer_1723_);
lean_inc(v_reader_1722_);
lean_dec(v_fst_1717_);
v___x_1732_ = lean_box(0);
v_isShared_1733_ = v_isSharedCheck_1784_;
goto v_resetjp_1731_;
}
v_resetjp_1731_:
{
uint8_t v___y_1735_; uint8_t v___y_1767_; uint8_t v___y_1768_; 
if (!lean_is_scalar(v_snd_1718_))
{
uint8_t v___x_1783_; 
v___x_1783_ = 0;
v___y_1735_ = v___x_1783_;
goto v___jp_1734_;
}
else
{
lean_object* v_state_1770_; 
v_state_1770_ = lean_ctor_get(v_writer_1723_, 0);
switch(lean_obj_tag(v_state_1770_))
{
case 4:
{
uint8_t v___x_1771_; 
v___x_1771_ = 0;
v___y_1735_ = v___x_1771_;
goto v___jp_1734_;
}
case 5:
{
uint8_t v___x_1772_; 
v___x_1772_ = 0;
v___y_1735_ = v___x_1772_;
goto v___jp_1734_;
}
default: 
{
switch(lean_obj_tag(v_state_1770_))
{
case 0:
{
uint8_t v___x_1773_; 
v___x_1773_ = 0;
v___y_1767_ = v_wanted_1702_;
v___y_1768_ = v___x_1773_;
goto v___jp_1766_;
}
case 1:
{
uint8_t v___x_1774_; 
v___x_1774_ = 0;
v___y_1767_ = v_wanted_1702_;
v___y_1768_ = v___x_1774_;
goto v___jp_1766_;
}
default: 
{
lean_object* v_state_1775_; 
v_state_1775_ = lean_ctor_get(v_reader_1722_, 0);
if (lean_obj_tag(v_state_1775_) == 3)
{
lean_object* v_body_1776_; 
v_body_1776_ = lean_ctor_get(v_state_1775_, 0);
if (lean_obj_tag(v_body_1776_) == 0)
{
lean_object* v_remaining_1777_; lean_object* v___x_1778_; uint8_t v___x_1779_; 
v_remaining_1777_ = lean_ctor_get(v_body_1776_, 0);
v___x_1778_ = lean_unsigned_to_nat(0u);
v___x_1779_ = lean_nat_dec_eq(v_remaining_1777_, v___x_1778_);
if (v___x_1779_ == 0)
{
v___y_1767_ = v_wanted_1702_;
v___y_1768_ = v___x_1779_;
goto v___jp_1766_;
}
else
{
uint8_t v___x_1780_; 
v___x_1780_ = 0;
v___y_1735_ = v___x_1780_;
goto v___jp_1734_;
}
}
else
{
uint8_t v___x_1781_; 
v___x_1781_ = 0;
v___y_1767_ = v_wanted_1702_;
v___y_1768_ = v___x_1781_;
goto v___jp_1766_;
}
}
else
{
uint8_t v___x_1782_; 
v___x_1782_ = 0;
v___y_1767_ = v_wanted_1702_;
v___y_1768_ = v___x_1782_;
goto v___jp_1766_;
}
}
}
}
}
}
v___jp_1734_:
{
lean_object* v___x_1737_; 
if (v_isShared_1733_ == 0)
{
v___x_1737_ = v___x_1732_;
goto v_reusejp_1736_;
}
else
{
lean_object* v_reuseFailAlloc_1765_; 
v_reuseFailAlloc_1765_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v_reuseFailAlloc_1765_, 0, v_reader_1722_);
lean_ctor_set(v_reuseFailAlloc_1765_, 1, v_writer_1723_);
lean_ctor_set(v_reuseFailAlloc_1765_, 2, v_config_1724_);
lean_ctor_set(v_reuseFailAlloc_1765_, 3, v_request_1725_);
lean_ctor_set(v_reuseFailAlloc_1765_, 4, v_response_1726_);
lean_ctor_set(v_reuseFailAlloc_1765_, 5, v_events_1727_);
lean_ctor_set(v_reuseFailAlloc_1765_, 6, v_error_1728_);
lean_ctor_set(v_reuseFailAlloc_1765_, 7, v_date_1729_);
lean_ctor_set_uint8(v_reuseFailAlloc_1765_, sizeof(void*)*8, v_keepAlive_1730_);
v___x_1737_ = v_reuseFailAlloc_1765_;
goto v_reusejp_1736_;
}
v_reusejp_1736_:
{
lean_ctor_set_uint8(v___x_1737_, sizeof(void*)*8 + 1, v___y_1735_);
if (!lean_is_scalar(v_snd_1718_))
{
lean_object* v_val_1745_; uint8_t v_final_1746_; uint8_t v_incomplete_1747_; lean_object* v_chunk_1748_; lean_object* v___x_1750_; uint8_t v_isShared_1751_; uint8_t v_isSharedCheck_1764_; 
v_val_1745_ = lean_ctor_get(v_snd_1718_, 0);
lean_inc(v_val_1745_);
lean_dec_ref_known(v_snd_1718_, 1);
v_final_1746_ = lean_ctor_get_uint8(v_val_1745_, sizeof(void*)*1);
v_incomplete_1747_ = lean_ctor_get_uint8(v_val_1745_, sizeof(void*)*1 + 1);
v_chunk_1748_ = lean_ctor_get(v_val_1745_, 0);
v_isSharedCheck_1764_ = !lean_is_exclusive(v_val_1745_);
if (v_isSharedCheck_1764_ == 0)
{
v___x_1750_ = v_val_1745_;
v_isShared_1751_ = v_isSharedCheck_1764_;
goto v_resetjp_1749_;
}
else
{
lean_inc(v_chunk_1748_);
lean_dec(v_val_1745_);
v___x_1750_ = lean_box(0);
v_isShared_1751_ = v_isSharedCheck_1764_;
goto v_resetjp_1749_;
}
v_resetjp_1749_:
{
lean_object* v___x_1753_; 
if (v_isShared_1714_ == 0)
{
lean_ctor_set(v___x_1713_, 0, v___x_1737_);
v___x_1753_ = v___x_1713_;
goto v_reusejp_1752_;
}
else
{
lean_object* v_reuseFailAlloc_1763_; 
v_reuseFailAlloc_1763_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1763_, 0, v___x_1737_);
lean_ctor_set(v_reuseFailAlloc_1763_, 1, v_stage_1704_);
lean_ctor_set(v_reuseFailAlloc_1763_, 2, v_timer_1705_);
lean_ctor_set(v_reuseFailAlloc_1763_, 3, v_inputWanted_1706_);
lean_ctor_set(v_reuseFailAlloc_1763_, 4, v_pendingHead_1709_);
lean_ctor_set(v_reuseFailAlloc_1763_, 5, v_dateSecond_1711_);
lean_ctor_set_uint8(v_reuseFailAlloc_1763_, sizeof(void*)*6, v_handlerRunning_1707_);
lean_ctor_set_uint8(v_reuseFailAlloc_1763_, sizeof(void*)*6 + 1, v_responseBody_1708_);
lean_ctor_set_uint8(v_reuseFailAlloc_1763_, sizeof(void*)*6 + 2, v_requestEnded_1710_);
v___x_1753_ = v_reuseFailAlloc_1763_;
goto v_reusejp_1752_;
}
v_reusejp_1752_:
{
lean_object* v___x_1755_; 
if (v_isShared_1751_ == 0)
{
lean_ctor_set_tag(v___x_1750_, 6);
v___x_1755_ = v___x_1750_;
goto v_reusejp_1754_;
}
else
{
lean_object* v_reuseFailAlloc_1762_; 
v_reuseFailAlloc_1762_ = lean_alloc_ctor(6, 1, 2);
lean_ctor_set(v_reuseFailAlloc_1762_, 0, v_chunk_1748_);
v___x_1755_ = v_reuseFailAlloc_1762_;
goto v_reusejp_1754_;
}
v_reusejp_1754_:
{
lean_object* v___x_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; lean_object* v___x_1760_; 
lean_ctor_set_uint8(v___x_1755_, sizeof(void*)*1, v_incomplete_1747_);
lean_ctor_set_uint8(v___x_1755_, sizeof(void*)*1 + 1, v_final_1746_);
v___x_1756_ = lean_unsigned_to_nat(1u);
v___x_1757_ = lean_mk_empty_array_with_capacity(v___x_1756_);
v___x_1758_ = lean_array_push(v___x_1757_, v___x_1755_);
if (v_isShared_1721_ == 0)
{
lean_ctor_set(v___x_1720_, 1, v___x_1758_);
lean_ctor_set(v___x_1720_, 0, v___x_1753_);
v___x_1760_ = v___x_1720_;
goto v_reusejp_1759_;
}
else
{
lean_object* v_reuseFailAlloc_1761_; 
v_reuseFailAlloc_1761_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1761_, 0, v___x_1753_);
lean_ctor_set(v_reuseFailAlloc_1761_, 1, v___x_1758_);
v___x_1760_ = v_reuseFailAlloc_1761_;
goto v_reusejp_1759_;
}
v_reusejp_1759_:
{
return v___x_1760_;
}
}
}
}
}
else
{
lean_object* v___x_1739_; 
if (v_isShared_1714_ == 0)
{
lean_ctor_set(v___x_1713_, 0, v___x_1737_);
v___x_1739_ = v___x_1713_;
goto v_reusejp_1738_;
}
else
{
lean_object* v_reuseFailAlloc_1744_; 
v_reuseFailAlloc_1744_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1744_, 0, v___x_1737_);
lean_ctor_set(v_reuseFailAlloc_1744_, 1, v_stage_1704_);
lean_ctor_set(v_reuseFailAlloc_1744_, 2, v_timer_1705_);
lean_ctor_set(v_reuseFailAlloc_1744_, 3, v_inputWanted_1706_);
lean_ctor_set(v_reuseFailAlloc_1744_, 4, v_pendingHead_1709_);
lean_ctor_set(v_reuseFailAlloc_1744_, 5, v_dateSecond_1711_);
lean_ctor_set_uint8(v_reuseFailAlloc_1744_, sizeof(void*)*6, v_handlerRunning_1707_);
lean_ctor_set_uint8(v_reuseFailAlloc_1744_, sizeof(void*)*6 + 1, v_responseBody_1708_);
lean_ctor_set_uint8(v_reuseFailAlloc_1744_, sizeof(void*)*6 + 2, v_requestEnded_1710_);
v___x_1739_ = v_reuseFailAlloc_1744_;
goto v_reusejp_1738_;
}
v_reusejp_1738_:
{
lean_object* v___x_1740_; lean_object* v___x_1742_; 
v___x_1740_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
if (v_isShared_1721_ == 0)
{
lean_ctor_set(v___x_1720_, 1, v___x_1740_);
lean_ctor_set(v___x_1720_, 0, v___x_1739_);
v___x_1742_ = v___x_1720_;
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
}
v___jp_1766_:
{
lean_object* v_state_1769_; 
v_state_1769_ = lean_ctor_get(v_reader_1722_, 0);
if (lean_obj_tag(v_state_1769_) == 3)
{
v___y_1735_ = v___y_1767_;
goto v___jp_1734_;
}
else
{
v___y_1735_ = v___y_1768_;
goto v___jp_1734_;
}
}
}
}
}
}
}
case 9:
{
uint8_t v_byTimer_1787_; 
v_byTimer_1787_ = lean_ctor_get_uint8(v_x_1408_, 0);
if (v_byTimer_1787_ == 0)
{
uint8_t v_deadline_1788_; 
v_deadline_1788_ = lean_ctor_get_uint8(v_x_1408_, 1);
lean_dec_ref_known(v_x_1408_, 0);
if (v_deadline_1788_ == 0)
{
lean_object* v___x_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; 
v___x_1789_ = lean_box(55);
v___x_1790_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1791_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_abortWith(v_s_1406_, v___x_1789_, v___x_1790_);
return v___x_1791_;
}
else
{
lean_object* v___x_1792_; 
v___x_1792_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_timeOut(v_s_1406_);
return v___x_1792_;
}
}
else
{
lean_object* v_timer_1793_; 
lean_dec_ref_known(v_x_1408_, 0);
v_timer_1793_ = lean_ctor_get(v_s_1406_, 2);
if (lean_obj_tag(v_timer_1793_) == 0)
{
lean_object* v___x_1794_; lean_object* v___x_1795_; 
v___x_1794_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1795_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_finish(v_s_1406_, v___x_1794_);
return v___x_1795_;
}
else
{
lean_object* v___x_1796_; 
v___x_1796_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_timeOut(v_s_1406_);
return v___x_1796_;
}
}
}
case 10:
{
lean_object* v___x_1797_; lean_object* v___x_1798_; 
v___x_1797_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1798_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_finish(v_s_1406_, v___x_1797_);
return v___x_1798_;
}
default: 
{
lean_dec(v_x_1408_);
goto v___jp_1420_;
}
}
v___jp_1409_:
{
lean_object* v___x_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; 
v___x_1411_ = lean_box(52);
v___x_1412_ = lean_alloc_ctor(11, 1, 0);
lean_ctor_set(v___x_1412_, 0, v_err_1410_);
v___x_1413_ = lean_unsigned_to_nat(1u);
v___x_1414_ = lean_mk_empty_array_with_capacity(v___x_1413_);
v___x_1415_ = lean_array_push(v___x_1414_, v___x_1412_);
v___x_1416_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_abortWith(v_s_1406_, v___x_1411_, v___x_1415_);
return v___x_1416_;
}
v___jp_1417_:
{
lean_object* v___x_1418_; lean_object* v___x_1419_; 
v___x_1418_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1419_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1419_, 0, v_s_1406_);
lean_ctor_set(v___x_1419_, 1, v___x_1418_);
return v___x_1419_;
}
v___jp_1420_:
{
lean_object* v___x_1421_; lean_object* v___x_1422_; 
v___x_1421_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1422_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1422_, 0, v_s_1406_);
lean_ctor_set(v___x_1422_, 1, v___x_1421_);
return v___x_1422_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_apply___boxed(lean_object* v_cfg_1799_, lean_object* v_s_1800_, lean_object* v_now_1801_, lean_object* v_x_1802_){
_start:
{
lean_object* v_res_1803_; 
v_res_1803_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_apply(v_cfg_1799_, v_s_1800_, v_now_1801_, v_x_1802_);
lean_dec(v_now_1801_);
lean_dec_ref(v_cfg_1799_);
return v_res_1803_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate_spec__0(lean_object* v_x_1804_, lean_object* v_x_1805_){
_start:
{
if (!lean_is_scalar(v_x_1804_))
{
if (!lean_is_scalar(v_x_1805_))
{
lean_object* v_val_1809_; lean_object* v_val_1810_; uint8_t v___x_1811_; 
v_val_1809_ = lean_ctor_get(v_x_1804_, 0);
v_val_1810_ = lean_ctor_get(v_x_1805_, 0);
v___x_1811_ = lean_int_dec_eq(v_val_1809_, v_val_1810_);
return v___x_1811_;
}
else
{
uint8_t v___x_1808_; 
v___x_1808_ = 0;
return v___x_1808_;
}
}
else
{
if (!lean_is_scalar(v_x_1805_))
{
uint8_t v___x_1807_; 
v___x_1807_ = 0;
return v___x_1807_;
}
else
{
uint8_t v___x_1806_; 
v___x_1806_ = 1;
return v___x_1806_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate_spec__0___boxed(lean_object* v_x_1812_, lean_object* v_x_1813_){
_start:
{
uint8_t v_res_1814_; lean_object* v_r_1815_; 
v_res_1814_ = l_instBEqOption_beq___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate_spec__0(v_x_1812_, v_x_1813_);
lean_dec(v_x_1813_);
lean_dec(v_x_1812_);
v_r_1815_ = lean_box(v_res_1814_);
return v_r_1815_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate_spec__2(lean_object* v_a_1816_){
_start:
{
lean_object* v___x_1817_; 
v___x_1817_ = lean_nat_to_int(v_a_1816_);
return v___x_1817_;
}
}
LEAN_EXPORT lean_object* l_Int_cast___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate_spec__3(lean_object* v_a_1818_){
_start:
{
lean_object* v___x_1819_; 
v___x_1819_ = l_Rat_ofInt(v_a_1818_);
return v___x_1819_;
}
}
static lean_object* _init_l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___lam__0___closed__0(void){
_start:
{
lean_object* v___x_1820_; lean_object* v___x_1821_; 
v___x_1820_ = lean_unsigned_to_nat(1000000000u);
v___x_1821_ = lean_nat_to_int(v___x_1820_);
return v___x_1821_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___lam__0(lean_object* v_tz_1822_, lean_object* v___x_1823_, lean_object* v_second_1824_, lean_object* v_nano_1825_, lean_object* v_x_1826_){
_start:
{
lean_object* v_offset_1827_; lean_object* v___x_1828_; lean_object* v___x_1829_; lean_object* v___x_1830_; lean_object* v_nanos_1831_; lean_object* v___x_1832_; lean_object* v_nanos_1833_; lean_object* v___x_1834_; lean_object* v___x_1835_; lean_object* v___x_1836_; 
v_offset_1827_ = lean_ctor_get(v_tz_1822_, 0);
v___x_1828_ = lean_nat_to_int(v___x_1823_);
v___x_1829_ = lean_obj_once(&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___lam__0___closed__0, &l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___lam__0___closed__0_once, _init_l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___lam__0___closed__0);
v___x_1830_ = lean_int_mul(v_second_1824_, v___x_1829_);
v_nanos_1831_ = lean_int_add(v___x_1830_, v_nano_1825_);
lean_dec(v___x_1830_);
v___x_1832_ = lean_int_mul(v_offset_1827_, v___x_1829_);
v_nanos_1833_ = lean_int_add(v___x_1832_, v___x_1828_);
lean_dec(v___x_1828_);
lean_dec(v___x_1832_);
v___x_1834_ = lean_int_add(v_nanos_1831_, v_nanos_1833_);
lean_dec(v_nanos_1833_);
lean_dec(v_nanos_1831_);
v___x_1835_ = l_Std_Time_Duration_ofNanoseconds(v___x_1834_);
lean_dec(v___x_1834_);
v___x_1836_ = l_Std_Time_PlainDateTime_ofWallTime(v___x_1835_);
return v___x_1836_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___lam__0___boxed(lean_object* v_tz_1837_, lean_object* v___x_1838_, lean_object* v_second_1839_, lean_object* v_nano_1840_, lean_object* v_x_1841_){
_start:
{
lean_object* v_res_1842_; 
v_res_1842_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___lam__0(v_tz_1837_, v___x_1838_, v_second_1839_, v_nano_1840_, v_x_1841_);
lean_dec(v_nano_1840_);
lean_dec(v_second_1839_);
lean_dec_ref(v_tz_1837_);
return v_res_1842_;
}
}
static lean_object* _init_l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__0(void){
_start:
{
lean_object* v___x_1843_; lean_object* v___x_1844_; 
v___x_1843_ = lean_unsigned_to_nat(0u);
v___x_1844_ = lean_nat_to_int(v___x_1843_);
return v___x_1844_;
}
}
static lean_object* _init_l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__3(void){
_start:
{
lean_object* v___x_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; 
v___x_1848_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__2));
v___x_1849_ = lean_obj_once(&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__0, &l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__0_once, _init_l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__0);
v___x_1850_ = l_Std_Time_TimeZone_ZoneRules_fixedOffsetZone(v___x_1849_, v___x_1848_, v___x_1848_);
return v___x_1850_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate(lean_object* v_cfg_1851_, lean_object* v_s_1852_, lean_object* v_wall_1853_){
_start:
{
if (!lean_is_scalar(v_wall_1853_))
{
uint8_t v_generateDate_1854_; 
v_generateDate_1854_ = lean_ctor_get_uint8(v_cfg_1851_, sizeof(void*)*28 + 1);
if (v_generateDate_1854_ == 0)
{
lean_dec_ref_known(v_wall_1853_, 1);
return v_s_1852_;
}
else
{
lean_object* v_val_1855_; lean_object* v___x_1857_; uint8_t v_isShared_1858_; uint8_t v_isSharedCheck_1913_; 
v_val_1855_ = lean_ctor_get(v_wall_1853_, 0);
v_isSharedCheck_1913_ = !lean_is_exclusive(v_wall_1853_);
if (v_isSharedCheck_1913_ == 0)
{
v___x_1857_ = v_wall_1853_;
v_isShared_1858_ = v_isSharedCheck_1913_;
goto v_resetjp_1856_;
}
else
{
lean_inc(v_val_1855_);
lean_dec(v_wall_1853_);
v___x_1857_ = lean_box(0);
v_isShared_1858_ = v_isSharedCheck_1913_;
goto v_resetjp_1856_;
}
v_resetjp_1856_:
{
lean_object* v_second_1859_; lean_object* v_nano_1860_; lean_object* v_machine_1861_; lean_object* v_stage_1862_; lean_object* v_timer_1863_; lean_object* v_inputWanted_1864_; uint8_t v_handlerRunning_1865_; uint8_t v_responseBody_1866_; lean_object* v_pendingHead_1867_; uint8_t v_requestEnded_1868_; lean_object* v_dateSecond_1869_; lean_object* v___x_1871_; 
v_second_1859_ = lean_ctor_get(v_val_1855_, 0);
v_nano_1860_ = lean_ctor_get(v_val_1855_, 1);
v_machine_1861_ = lean_ctor_get(v_s_1852_, 0);
lean_inc_ref(v_machine_1861_);
v_stage_1862_ = lean_ctor_get(v_s_1852_, 1);
v_timer_1863_ = lean_ctor_get(v_s_1852_, 2);
v_inputWanted_1864_ = lean_ctor_get(v_s_1852_, 3);
v_handlerRunning_1865_ = lean_ctor_get_uint8(v_s_1852_, sizeof(void*)*6);
v_responseBody_1866_ = lean_ctor_get_uint8(v_s_1852_, sizeof(void*)*6 + 1);
v_pendingHead_1867_ = lean_ctor_get(v_s_1852_, 4);
v_requestEnded_1868_ = lean_ctor_get_uint8(v_s_1852_, sizeof(void*)*6 + 2);
v_dateSecond_1869_ = lean_ctor_get(v_s_1852_, 5);
lean_inc(v_second_1859_);
if (v_isShared_1858_ == 0)
{
lean_ctor_set(v___x_1857_, 0, v_second_1859_);
v___x_1871_ = v___x_1857_;
goto v_reusejp_1870_;
}
else
{
lean_object* v_reuseFailAlloc_1912_; 
v_reuseFailAlloc_1912_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1912_, 0, v_second_1859_);
v___x_1871_ = v_reuseFailAlloc_1912_;
goto v_reusejp_1870_;
}
v_reusejp_1870_:
{
uint8_t v___x_1872_; 
v___x_1872_ = l_instBEqOption_beq___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate_spec__0(v_dateSecond_1869_, v___x_1871_);
if (v___x_1872_ == 0)
{
lean_object* v___x_1874_; uint8_t v_isShared_1875_; uint8_t v_isSharedCheck_1905_; 
lean_inc(v_pendingHead_1867_);
lean_inc(v_inputWanted_1864_);
lean_inc(v_timer_1863_);
lean_inc(v_stage_1862_);
v_isSharedCheck_1905_ = !lean_is_exclusive(v_s_1852_);
if (v_isSharedCheck_1905_ == 0)
{
lean_object* v_unused_1906_; lean_object* v_unused_1907_; lean_object* v_unused_1908_; lean_object* v_unused_1909_; lean_object* v_unused_1910_; lean_object* v_unused_1911_; 
v_unused_1906_ = lean_ctor_get(v_s_1852_, 5);
lean_dec(v_unused_1906_);
v_unused_1907_ = lean_ctor_get(v_s_1852_, 4);
lean_dec(v_unused_1907_);
v_unused_1908_ = lean_ctor_get(v_s_1852_, 3);
lean_dec(v_unused_1908_);
v_unused_1909_ = lean_ctor_get(v_s_1852_, 2);
lean_dec(v_unused_1909_);
v_unused_1910_ = lean_ctor_get(v_s_1852_, 1);
lean_dec(v_unused_1910_);
v_unused_1911_ = lean_ctor_get(v_s_1852_, 0);
lean_dec(v_unused_1911_);
v___x_1874_ = v_s_1852_;
v_isShared_1875_ = v_isSharedCheck_1905_;
goto v_resetjp_1873_;
}
else
{
lean_dec(v_s_1852_);
v___x_1874_ = lean_box(0);
v_isShared_1875_ = v_isSharedCheck_1905_;
goto v_resetjp_1873_;
}
v_resetjp_1873_:
{
lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v_reader_1878_; lean_object* v_writer_1879_; lean_object* v_config_1880_; lean_object* v_request_1881_; lean_object* v_response_1882_; lean_object* v_events_1883_; lean_object* v_error_1884_; uint8_t v_keepAlive_1885_; uint8_t v_pullBodyStalled_1886_; lean_object* v___x_1888_; uint8_t v_isShared_1889_; uint8_t v_isSharedCheck_1903_; 
v___x_1876_ = lean_unsigned_to_nat(0u);
v___x_1877_ = lean_obj_once(&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__3, &l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__3_once, _init_l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__3);
v_reader_1878_ = lean_ctor_get(v_machine_1861_, 0);
v_writer_1879_ = lean_ctor_get(v_machine_1861_, 1);
v_config_1880_ = lean_ctor_get(v_machine_1861_, 2);
v_request_1881_ = lean_ctor_get(v_machine_1861_, 3);
v_response_1882_ = lean_ctor_get(v_machine_1861_, 4);
v_events_1883_ = lean_ctor_get(v_machine_1861_, 5);
v_error_1884_ = lean_ctor_get(v_machine_1861_, 6);
v_keepAlive_1885_ = lean_ctor_get_uint8(v_machine_1861_, sizeof(void*)*8);
v_pullBodyStalled_1886_ = lean_ctor_get_uint8(v_machine_1861_, sizeof(void*)*8 + 1);
v_isSharedCheck_1903_ = !lean_is_exclusive(v_machine_1861_);
if (v_isSharedCheck_1903_ == 0)
{
lean_object* v_unused_1904_; 
v_unused_1904_ = lean_ctor_get(v_machine_1861_, 7);
lean_dec(v_unused_1904_);
v___x_1888_ = v_machine_1861_;
v_isShared_1889_ = v_isSharedCheck_1903_;
goto v_resetjp_1887_;
}
else
{
lean_inc(v_error_1884_);
lean_inc(v_events_1883_);
lean_inc(v_response_1882_);
lean_inc(v_request_1881_);
lean_inc(v_config_1880_);
lean_inc(v_writer_1879_);
lean_inc(v_reader_1878_);
lean_dec(v_machine_1861_);
v___x_1888_ = lean_box(0);
v_isShared_1889_ = v_isSharedCheck_1903_;
goto v_resetjp_1887_;
}
v_resetjp_1887_:
{
lean_object* v_tz_1890_; lean_object* v___f_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; lean_object* v___x_1894_; lean_object* v_date_1895_; lean_object* v___x_1896_; lean_object* v___x_1898_; 
v_tz_1890_ = l_Std_Time_TimeZone_ZoneRules_timezoneAt(v___x_1877_, v_val_1855_);
lean_inc(v_nano_1860_);
lean_inc(v_second_1859_);
lean_inc_ref(v_tz_1890_);
v___f_1891_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1891_, 0, v_tz_1890_);
lean_closure_set(v___f_1891_, 1, v___x_1876_);
lean_closure_set(v___f_1891_, 2, v_second_1859_);
lean_closure_set(v___f_1891_, 3, v_nano_1860_);
v___x_1892_ = lean_mk_thunk(v___f_1891_);
v___x_1893_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1893_, 0, v___x_1892_);
lean_ctor_set(v___x_1893_, 1, v_val_1855_);
lean_ctor_set(v___x_1893_, 2, v___x_1877_);
lean_ctor_set(v___x_1893_, 3, v_tz_1890_);
v___x_1894_ = l_Std_Time_DateTime_toHTTPDateString(v___x_1893_);
v_date_1895_ = l_Std_Http_Header_Value_ofString_x21(v___x_1894_);
v___x_1896_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1896_, 0, v_date_1895_);
if (v_isShared_1889_ == 0)
{
lean_ctor_set(v___x_1888_, 7, v___x_1896_);
v___x_1898_ = v___x_1888_;
goto v_reusejp_1897_;
}
else
{
lean_object* v_reuseFailAlloc_1902_; 
v_reuseFailAlloc_1902_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v_reuseFailAlloc_1902_, 0, v_reader_1878_);
lean_ctor_set(v_reuseFailAlloc_1902_, 1, v_writer_1879_);
lean_ctor_set(v_reuseFailAlloc_1902_, 2, v_config_1880_);
lean_ctor_set(v_reuseFailAlloc_1902_, 3, v_request_1881_);
lean_ctor_set(v_reuseFailAlloc_1902_, 4, v_response_1882_);
lean_ctor_set(v_reuseFailAlloc_1902_, 5, v_events_1883_);
lean_ctor_set(v_reuseFailAlloc_1902_, 6, v_error_1884_);
lean_ctor_set(v_reuseFailAlloc_1902_, 7, v___x_1896_);
lean_ctor_set_uint8(v_reuseFailAlloc_1902_, sizeof(void*)*8, v_keepAlive_1885_);
lean_ctor_set_uint8(v_reuseFailAlloc_1902_, sizeof(void*)*8 + 1, v_pullBodyStalled_1886_);
v___x_1898_ = v_reuseFailAlloc_1902_;
goto v_reusejp_1897_;
}
v_reusejp_1897_:
{
lean_object* v___x_1900_; 
if (v_isShared_1875_ == 0)
{
lean_ctor_set(v___x_1874_, 5, v___x_1871_);
lean_ctor_set(v___x_1874_, 0, v___x_1898_);
v___x_1900_ = v___x_1874_;
goto v_reusejp_1899_;
}
else
{
lean_object* v_reuseFailAlloc_1901_; 
v_reuseFailAlloc_1901_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1901_, 0, v___x_1898_);
lean_ctor_set(v_reuseFailAlloc_1901_, 1, v_stage_1862_);
lean_ctor_set(v_reuseFailAlloc_1901_, 2, v_timer_1863_);
lean_ctor_set(v_reuseFailAlloc_1901_, 3, v_inputWanted_1864_);
lean_ctor_set(v_reuseFailAlloc_1901_, 4, v_pendingHead_1867_);
lean_ctor_set(v_reuseFailAlloc_1901_, 5, v___x_1871_);
lean_ctor_set_uint8(v_reuseFailAlloc_1901_, sizeof(void*)*6, v_handlerRunning_1865_);
lean_ctor_set_uint8(v_reuseFailAlloc_1901_, sizeof(void*)*6 + 1, v_responseBody_1866_);
lean_ctor_set_uint8(v_reuseFailAlloc_1901_, sizeof(void*)*6 + 2, v_requestEnded_1868_);
v___x_1900_ = v_reuseFailAlloc_1901_;
goto v_reusejp_1899_;
}
v_reusejp_1899_:
{
return v___x_1900_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_1871_);
lean_dec_ref(v_machine_1861_);
lean_dec(v_val_1855_);
return v_s_1852_;
}
}
}
}
}
else
{
return v_s_1852_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___boxed(lean_object* v_cfg_1914_, lean_object* v_s_1915_, lean_object* v_wall_1916_){
_start:
{
lean_object* v_res_1917_; 
v_res_1917_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate(v_cfg_1914_, v_s_1915_, v_wall_1916_);
lean_dec_ref(v_cfg_1914_);
return v_res_1917_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate_spec__1(lean_object* v_a_1918_){
_start:
{
lean_object* v___x_1919_; lean_object* v___x_1920_; 
v___x_1919_ = lean_nat_to_int(v_a_1918_);
v___x_1920_ = l_Rat_ofInt(v___x_1919_);
return v___x_1920_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_step(lean_object* v_cfg_1921_, lean_object* v_s_1922_, lean_object* v_now_1923_, lean_object* v_input_1924_, lean_object* v_wall_1925_){
_start:
{
lean_object* v_s_1926_; lean_object* v_stage_1933_; 
v_s_1926_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate(v_cfg_1921_, v_s_1922_, v_wall_1925_);
v_stage_1933_ = lean_ctor_get(v_s_1926_, 1);
switch(lean_obj_tag(v_stage_1933_))
{
case 0:
{
lean_object* v___x_1934_; 
lean_dec(v_input_1924_);
v___x_1934_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass(v_s_1926_);
return v___x_1934_;
}
case 1:
{
if (lean_obj_tag(v_input_1924_) == 2)
{
uint8_t v_ok_1935_; 
v_ok_1935_ = lean_ctor_get_uint8(v_input_1924_, 0);
lean_dec_ref_known(v_input_1924_, 0);
if (v_ok_1935_ == 0)
{
lean_object* v___x_1936_; lean_object* v___x_1937_; 
v___x_1936_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1937_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_finish(v_s_1926_, v___x_1936_);
return v___x_1937_;
}
else
{
lean_object* v_events_1938_; lean_object* v___x_1939_; lean_object* v___x_1940_; 
v_events_1938_ = lean_ctor_get(v_stage_1933_, 0);
lean_inc(v_events_1938_);
v___x_1939_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1940_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents(v_cfg_1921_, v_now_1923_, v_s_1926_, v___x_1939_, v_events_1938_);
return v___x_1940_;
}
}
else
{
lean_dec(v_input_1924_);
goto v___jp_1930_;
}
}
case 2:
{
lean_object* v_machine_1941_; lean_object* v_timer_1942_; lean_object* v_inputWanted_1943_; uint8_t v_handlerRunning_1944_; uint8_t v_responseBody_1945_; lean_object* v_pendingHead_1946_; uint8_t v_requestEnded_1947_; lean_object* v_dateSecond_1948_; lean_object* v_events_1949_; lean_object* v___y_1951_; 
v_machine_1941_ = lean_ctor_get(v_s_1926_, 0);
v_timer_1942_ = lean_ctor_get(v_s_1926_, 2);
v_inputWanted_1943_ = lean_ctor_get(v_s_1926_, 3);
v_handlerRunning_1944_ = lean_ctor_get_uint8(v_s_1926_, sizeof(void*)*6);
v_responseBody_1945_ = lean_ctor_get_uint8(v_s_1926_, sizeof(void*)*6 + 1);
v_pendingHead_1946_ = lean_ctor_get(v_s_1926_, 4);
v_requestEnded_1947_ = lean_ctor_get_uint8(v_s_1926_, sizeof(void*)*6 + 2);
v_dateSecond_1948_ = lean_ctor_get(v_s_1926_, 5);
v_events_1949_ = lean_ctor_get(v_stage_1933_, 0);
if (lean_obj_tag(v_input_1924_) == 8)
{
lean_object* v___x_1955_; uint8_t v_isShared_1956_; uint8_t v_isSharedCheck_1971_; 
lean_inc(v_events_1949_);
lean_inc(v_dateSecond_1948_);
lean_inc(v_pendingHead_1946_);
lean_inc(v_inputWanted_1943_);
lean_inc(v_timer_1942_);
lean_inc_ref(v_machine_1941_);
lean_inc_ref(v_stage_1933_);
v_isSharedCheck_1971_ = !lean_is_exclusive(v_s_1926_);
if (v_isSharedCheck_1971_ == 0)
{
lean_object* v_unused_1972_; lean_object* v_unused_1973_; lean_object* v_unused_1974_; lean_object* v_unused_1975_; lean_object* v_unused_1976_; lean_object* v_unused_1977_; 
v_unused_1972_ = lean_ctor_get(v_s_1926_, 5);
lean_dec(v_unused_1972_);
v_unused_1973_ = lean_ctor_get(v_s_1926_, 4);
lean_dec(v_unused_1973_);
v_unused_1974_ = lean_ctor_get(v_s_1926_, 3);
lean_dec(v_unused_1974_);
v_unused_1975_ = lean_ctor_get(v_s_1926_, 2);
lean_dec(v_unused_1975_);
v_unused_1976_ = lean_ctor_get(v_s_1926_, 1);
lean_dec(v_unused_1976_);
v_unused_1977_ = lean_ctor_get(v_s_1926_, 0);
lean_dec(v_unused_1977_);
v___x_1955_ = v_s_1926_;
v_isShared_1956_ = v_isSharedCheck_1971_;
goto v_resetjp_1954_;
}
else
{
lean_dec(v_s_1926_);
v___x_1955_ = lean_box(0);
v_isShared_1956_ = v_isSharedCheck_1971_;
goto v_resetjp_1954_;
}
v_resetjp_1954_:
{
uint8_t v_accept_1957_; lean_object* v___y_1959_; 
v_accept_1957_ = lean_ctor_get_uint8(v_input_1924_, 0);
lean_dec_ref_known(v_input_1924_, 0);
if (v_accept_1957_ == 0)
{
lean_object* v___x_1969_; 
v___x_1969_ = lean_box(40);
v___y_1959_ = v___x_1969_;
goto v___jp_1958_;
}
else
{
lean_object* v___x_1970_; 
v___x_1970_ = lean_box(0);
v___y_1959_ = v___x_1970_;
goto v___jp_1958_;
}
v___jp_1958_:
{
uint8_t v___x_1960_; lean_object* v___x_1961_; 
v___x_1960_ = 0;
lean_inc(v___y_1959_);
v___x_1961_ = l_Std_Http_Protocol_H1_Machine_canContinue(v___x_1960_, v_machine_1941_, v___y_1959_);
if (v_accept_1957_ == 0)
{
lean_object* v___x_1962_; lean_object* v___x_1964_; 
lean_dec(v_pendingHead_1946_);
v___x_1962_ = lean_box(0);
if (v_isShared_1956_ == 0)
{
lean_ctor_set(v___x_1955_, 4, v___x_1962_);
lean_ctor_set(v___x_1955_, 0, v___x_1961_);
v___x_1964_ = v___x_1955_;
goto v_reusejp_1963_;
}
else
{
lean_object* v_reuseFailAlloc_1965_; 
v_reuseFailAlloc_1965_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1965_, 0, v___x_1961_);
lean_ctor_set(v_reuseFailAlloc_1965_, 1, v_stage_1933_);
lean_ctor_set(v_reuseFailAlloc_1965_, 2, v_timer_1942_);
lean_ctor_set(v_reuseFailAlloc_1965_, 3, v_inputWanted_1943_);
lean_ctor_set(v_reuseFailAlloc_1965_, 4, v___x_1962_);
lean_ctor_set(v_reuseFailAlloc_1965_, 5, v_dateSecond_1948_);
lean_ctor_set_uint8(v_reuseFailAlloc_1965_, sizeof(void*)*6, v_handlerRunning_1944_);
lean_ctor_set_uint8(v_reuseFailAlloc_1965_, sizeof(void*)*6 + 1, v_responseBody_1945_);
lean_ctor_set_uint8(v_reuseFailAlloc_1965_, sizeof(void*)*6 + 2, v_requestEnded_1947_);
v___x_1964_ = v_reuseFailAlloc_1965_;
goto v_reusejp_1963_;
}
v_reusejp_1963_:
{
v___y_1951_ = v___x_1964_;
goto v___jp_1950_;
}
}
else
{
lean_object* v_s_1967_; 
if (v_isShared_1956_ == 0)
{
lean_ctor_set(v___x_1955_, 0, v___x_1961_);
v_s_1967_ = v___x_1955_;
goto v_reusejp_1966_;
}
else
{
lean_object* v_reuseFailAlloc_1968_; 
v_reuseFailAlloc_1968_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1968_, 0, v___x_1961_);
lean_ctor_set(v_reuseFailAlloc_1968_, 1, v_stage_1933_);
lean_ctor_set(v_reuseFailAlloc_1968_, 2, v_timer_1942_);
lean_ctor_set(v_reuseFailAlloc_1968_, 3, v_inputWanted_1943_);
lean_ctor_set(v_reuseFailAlloc_1968_, 4, v_pendingHead_1946_);
lean_ctor_set(v_reuseFailAlloc_1968_, 5, v_dateSecond_1948_);
lean_ctor_set_uint8(v_reuseFailAlloc_1968_, sizeof(void*)*6, v_handlerRunning_1944_);
lean_ctor_set_uint8(v_reuseFailAlloc_1968_, sizeof(void*)*6 + 1, v_responseBody_1945_);
lean_ctor_set_uint8(v_reuseFailAlloc_1968_, sizeof(void*)*6 + 2, v_requestEnded_1947_);
v_s_1967_ = v_reuseFailAlloc_1968_;
goto v_reusejp_1966_;
}
v_reusejp_1966_:
{
v___y_1951_ = v_s_1967_;
goto v___jp_1950_;
}
}
}
}
}
else
{
lean_dec(v_input_1924_);
goto v___jp_1930_;
}
v___jp_1950_:
{
lean_object* v___x_1952_; lean_object* v___x_1953_; 
v___x_1952_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1953_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents(v_cfg_1921_, v_now_1923_, v___y_1951_, v___x_1952_, v_events_1949_);
return v___x_1953_;
}
}
case 3:
{
lean_object* v_machine_1978_; lean_object* v_timer_1979_; uint8_t v_handlerRunning_1980_; uint8_t v_responseBody_1981_; lean_object* v_pendingHead_1982_; uint8_t v_requestEnded_1983_; lean_object* v_dateSecond_1984_; lean_object* v___x_1986_; uint8_t v_isShared_1987_; uint8_t v_isSharedCheck_2007_; 
lean_inc(v_stage_1933_);
v_machine_1978_ = lean_ctor_get(v_s_1926_, 0);
v_timer_1979_ = lean_ctor_get(v_s_1926_, 2);
v_handlerRunning_1980_ = lean_ctor_get_uint8(v_s_1926_, sizeof(void*)*6);
v_responseBody_1981_ = lean_ctor_get_uint8(v_s_1926_, sizeof(void*)*6 + 1);
v_pendingHead_1982_ = lean_ctor_get(v_s_1926_, 4);
v_requestEnded_1983_ = lean_ctor_get_uint8(v_s_1926_, sizeof(void*)*6 + 2);
v_dateSecond_1984_ = lean_ctor_get(v_s_1926_, 5);
v_isSharedCheck_2007_ = !lean_is_exclusive(v_s_1926_);
if (v_isSharedCheck_2007_ == 0)
{
lean_object* v_unused_2008_; lean_object* v_unused_2009_; 
v_unused_2008_ = lean_ctor_get(v_s_1926_, 3);
lean_dec(v_unused_2008_);
v_unused_2009_ = lean_ctor_get(v_s_1926_, 1);
lean_dec(v_unused_2009_);
v___x_1986_ = v_s_1926_;
v_isShared_1987_ = v_isSharedCheck_2007_;
goto v_resetjp_1985_;
}
else
{
lean_inc(v_dateSecond_1984_);
lean_inc(v_pendingHead_1982_);
lean_inc(v_timer_1979_);
lean_inc(v_machine_1978_);
lean_dec(v_s_1926_);
v___x_1986_ = lean_box(0);
v_isShared_1987_ = v_isSharedCheck_2007_;
goto v_resetjp_1985_;
}
v_resetjp_1985_:
{
lean_object* v___x_1988_; lean_object* v___x_1990_; 
v___x_1988_ = lean_box(0);
if (v_isShared_1987_ == 0)
{
lean_ctor_set(v___x_1986_, 3, v___x_1988_);
v___x_1990_ = v___x_1986_;
goto v_reusejp_1989_;
}
else
{
lean_object* v_reuseFailAlloc_2006_; 
v_reuseFailAlloc_2006_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_2006_, 0, v_machine_1978_);
lean_ctor_set(v_reuseFailAlloc_2006_, 1, v_stage_1933_);
lean_ctor_set(v_reuseFailAlloc_2006_, 2, v_timer_1979_);
lean_ctor_set(v_reuseFailAlloc_2006_, 3, v___x_1988_);
lean_ctor_set(v_reuseFailAlloc_2006_, 4, v_pendingHead_1982_);
lean_ctor_set(v_reuseFailAlloc_2006_, 5, v_dateSecond_1984_);
lean_ctor_set_uint8(v_reuseFailAlloc_2006_, sizeof(void*)*6, v_handlerRunning_1980_);
lean_ctor_set_uint8(v_reuseFailAlloc_2006_, sizeof(void*)*6 + 1, v_responseBody_1981_);
lean_ctor_set_uint8(v_reuseFailAlloc_2006_, sizeof(void*)*6 + 2, v_requestEnded_1983_);
v___x_1990_ = v_reuseFailAlloc_2006_;
goto v_reusejp_1989_;
}
v_reusejp_1989_:
{
lean_object* v___x_1991_; lean_object* v_fst_1992_; lean_object* v_stage_1993_; 
v___x_1991_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_apply(v_cfg_1921_, v___x_1990_, v_now_1923_, v_input_1924_);
v_fst_1992_ = lean_ctor_get(v___x_1991_, 0);
v_stage_1993_ = lean_ctor_get(v_fst_1992_, 1);
if (lean_obj_tag(v_stage_1993_) == 4)
{
return v___x_1991_;
}
else
{
lean_object* v_snd_1994_; lean_object* v___x_1995_; lean_object* v_fst_1996_; lean_object* v_snd_1997_; lean_object* v___x_1999_; uint8_t v_isShared_2000_; uint8_t v_isSharedCheck_2005_; 
lean_inc(v_fst_1992_);
v_snd_1994_ = lean_ctor_get(v___x_1991_, 1);
lean_inc(v_snd_1994_);
lean_dec_ref(v___x_1991_);
v___x_1995_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass(v_fst_1992_);
v_fst_1996_ = lean_ctor_get(v___x_1995_, 0);
v_snd_1997_ = lean_ctor_get(v___x_1995_, 1);
v_isSharedCheck_2005_ = !lean_is_exclusive(v___x_1995_);
if (v_isSharedCheck_2005_ == 0)
{
v___x_1999_ = v___x_1995_;
v_isShared_2000_ = v_isSharedCheck_2005_;
goto v_resetjp_1998_;
}
else
{
lean_inc(v_snd_1997_);
lean_inc(v_fst_1996_);
lean_dec(v___x_1995_);
v___x_1999_ = lean_box(0);
v_isShared_2000_ = v_isSharedCheck_2005_;
goto v_resetjp_1998_;
}
v_resetjp_1998_:
{
lean_object* v___x_2001_; lean_object* v___x_2003_; 
v___x_2001_ = l_Array_append___redArg(v_snd_1994_, v_snd_1997_);
lean_dec(v_snd_1997_);
if (v_isShared_2000_ == 0)
{
lean_ctor_set(v___x_1999_, 1, v___x_2001_);
v___x_2003_ = v___x_1999_;
goto v_reusejp_2002_;
}
else
{
lean_object* v_reuseFailAlloc_2004_; 
v_reuseFailAlloc_2004_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2004_, 0, v_fst_1996_);
lean_ctor_set(v_reuseFailAlloc_2004_, 1, v___x_2001_);
v___x_2003_ = v_reuseFailAlloc_2004_;
goto v_reusejp_2002_;
}
v_reusejp_2002_:
{
return v___x_2003_;
}
}
}
}
}
}
case 4:
{
if (lean_obj_tag(v_input_1924_) == 2)
{
lean_object* v_machine_2010_; lean_object* v_timer_2011_; lean_object* v_inputWanted_2012_; uint8_t v_handlerRunning_2013_; uint8_t v_responseBody_2014_; lean_object* v_pendingHead_2015_; uint8_t v_requestEnded_2016_; lean_object* v_dateSecond_2017_; uint8_t v_ok_2018_; lean_object* v___x_2020_; uint8_t v_isShared_2021_; uint8_t v_isSharedCheck_2034_; 
v_machine_2010_ = lean_ctor_get(v_s_1926_, 0);
v_timer_2011_ = lean_ctor_get(v_s_1926_, 2);
v_inputWanted_2012_ = lean_ctor_get(v_s_1926_, 3);
v_handlerRunning_2013_ = lean_ctor_get_uint8(v_s_1926_, sizeof(void*)*6);
v_responseBody_2014_ = lean_ctor_get_uint8(v_s_1926_, sizeof(void*)*6 + 1);
v_pendingHead_2015_ = lean_ctor_get(v_s_1926_, 4);
v_requestEnded_2016_ = lean_ctor_get_uint8(v_s_1926_, sizeof(void*)*6 + 2);
v_dateSecond_2017_ = lean_ctor_get(v_s_1926_, 5);
v_ok_2018_ = lean_ctor_get_uint8(v_input_1924_, 0);
v_isSharedCheck_2034_ = !lean_is_exclusive(v_input_1924_);
if (v_isSharedCheck_2034_ == 0)
{
v___x_2020_ = v_input_1924_;
v_isShared_2021_ = v_isSharedCheck_2034_;
goto v_resetjp_2019_;
}
else
{
lean_dec(v_input_1924_);
v___x_2020_ = lean_box(0);
v_isShared_2021_ = v_isSharedCheck_2034_;
goto v_resetjp_2019_;
}
v_resetjp_2019_:
{
lean_object* v___x_2022_; lean_object* v___x_2023_; uint8_t v___y_2025_; 
v___x_2022_ = lean_box(5);
lean_inc(v_dateSecond_2017_);
lean_inc(v_pendingHead_2015_);
lean_inc(v_inputWanted_2012_);
lean_inc(v_timer_2011_);
lean_inc_ref(v_machine_2010_);
v___x_2023_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_2023_, 0, v_machine_2010_);
lean_ctor_set(v___x_2023_, 1, v___x_2022_);
lean_ctor_set(v___x_2023_, 2, v_timer_2011_);
lean_ctor_set(v___x_2023_, 3, v_inputWanted_2012_);
lean_ctor_set(v___x_2023_, 4, v_pendingHead_2015_);
lean_ctor_set(v___x_2023_, 5, v_dateSecond_2017_);
lean_ctor_set_uint8(v___x_2023_, sizeof(void*)*6, v_handlerRunning_2013_);
lean_ctor_set_uint8(v___x_2023_, sizeof(void*)*6 + 1, v_responseBody_2014_);
lean_ctor_set_uint8(v___x_2023_, sizeof(void*)*6 + 2, v_requestEnded_2016_);
if (v_ok_2018_ == 0)
{
lean_dec_ref(v_s_1926_);
v___y_2025_ = v_ok_2018_;
goto v___jp_2024_;
}
else
{
uint8_t v___x_2033_; 
v___x_2033_ = l_Std_Http_Server_Driver_peerMayStillSend(v_s_1926_);
lean_dec_ref(v_s_1926_);
v___y_2025_ = v___x_2033_;
goto v___jp_2024_;
}
v___jp_2024_:
{
lean_object* v___x_2027_; 
if (v_isShared_2021_ == 0)
{
lean_ctor_set_tag(v___x_2020_, 12);
v___x_2027_ = v___x_2020_;
goto v_reusejp_2026_;
}
else
{
lean_object* v_reuseFailAlloc_2032_; 
v_reuseFailAlloc_2032_ = lean_alloc_ctor(12, 0, 1);
v___x_2027_ = v_reuseFailAlloc_2032_;
goto v_reusejp_2026_;
}
v_reusejp_2026_:
{
lean_object* v___x_2028_; lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; 
lean_ctor_set_uint8(v___x_2027_, 0, v___y_2025_);
v___x_2028_ = lean_unsigned_to_nat(1u);
v___x_2029_ = lean_mk_empty_array_with_capacity(v___x_2028_);
v___x_2030_ = lean_array_push(v___x_2029_, v___x_2027_);
v___x_2031_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2031_, 0, v___x_2023_);
lean_ctor_set(v___x_2031_, 1, v___x_2030_);
return v___x_2031_;
}
}
}
}
else
{
lean_dec(v_input_1924_);
goto v___jp_1927_;
}
}
case 5:
{
lean_dec(v_input_1924_);
goto v___jp_1927_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1927_:
{
lean_object* v___x_1928_; lean_object* v___x_1929_; 
v___x_1928_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1929_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1929_, 0, v_s_1926_);
lean_ctor_set(v___x_1929_, 1, v___x_1928_);
return v___x_1929_;
}
v___jp_1930_:
{
lean_object* v___x_1931_; lean_object* v___x_1932_; 
v___x_1931_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1932_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1932_, 0, v_s_1926_);
lean_ctor_set(v___x_1932_, 1, v___x_1931_);
return v___x_1932_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_step___boxed(lean_object* v_cfg_2035_, lean_object* v_s_2036_, lean_object* v_now_2037_, lean_object* v_input_2038_, lean_object* v_wall_2039_){
_start:
{
lean_object* v_res_2040_; 
v_res_2040_ = l_Std_Http_Server_Driver_step(v_cfg_2035_, v_s_2036_, v_now_2037_, v_input_2038_, v_wall_2039_);
lean_dec(v_now_2037_);
lean_dec_ref(v_cfg_2035_);
return v_res_2040_;
}
}
lean_object* runtime_initialize_Std_Http_Protocol_H1(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Server_Config(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Http_Server_Driver(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Http_Protocol_H1(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Server_Config(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Http_Server_Driver(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Http_Protocol_H1(uint8_t builtin);
lean_object* initialize_Std_Http_Server_Config(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Http_Server_Driver(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Http_Protocol_H1(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Server_Config(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Server_Driver(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Http_Server_Driver(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Http_Server_Driver(builtin);
}
#ifdef __cplusplus
}
#endif
