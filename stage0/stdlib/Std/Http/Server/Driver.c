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
lean_object* v_machine_500_; lean_object* v_timer_501_; lean_object* v_inputWanted_502_; uint8_t v_handlerRunning_503_; uint8_t v_responseBody_504_; lean_object* v___y_506_; uint8_t v___y_507_; lean_object* v___y_508_; uint8_t v___y_509_; lean_object* v___y_514_; lean_object* v_state_515_; uint8_t v___y_516_; lean_object* v___y_517_; uint8_t v___y_518_; uint8_t v___y_519_; lean_object* v___y_522_; lean_object* v___y_523_; uint8_t v___y_524_; lean_object* v___y_525_; uint8_t v___y_526_; uint8_t v___y_527_; lean_object* v___y_530_; lean_object* v___y_531_; uint8_t v___y_532_; lean_object* v___y_533_; uint8_t v___y_534_; lean_object* v___y_535_; uint8_t v___y_553_; lean_object* v___y_554_; lean_object* v___y_555_; uint8_t v___y_556_; lean_object* v___y_557_; uint8_t v___y_558_; lean_object* v___y_559_; uint8_t v___y_562_; lean_object* v___y_563_; lean_object* v___y_564_; uint8_t v___y_565_; lean_object* v___y_566_; uint8_t v___y_567_; uint8_t v___y_570_; lean_object* v___y_571_; lean_object* v___y_572_; uint8_t v___y_573_; lean_object* v___y_574_; uint8_t v___y_575_; lean_object* v___y_576_; uint8_t v___y_579_; lean_object* v___y_580_; lean_object* v___y_581_; uint8_t v___y_582_; lean_object* v___y_583_; uint8_t v___y_584_; lean_object* v___y_585_; lean_object* v___y_586_; uint8_t v___y_589_; lean_object* v___y_590_; uint8_t v___y_591_; lean_object* v___y_592_; lean_object* v___y_593_; uint8_t v___y_594_; lean_object* v___y_595_; uint8_t v___y_596_; lean_object* v___y_597_; uint8_t v___y_603_; lean_object* v___y_604_; uint8_t v___y_605_; lean_object* v___y_606_; uint8_t v___y_607_; lean_object* v___y_608_; lean_object* v___y_609_; lean_object* v___y_610_; uint8_t v___y_611_; uint8_t v___y_612_; uint8_t v___y_635_; lean_object* v___y_636_; uint8_t v___y_637_; uint8_t v___y_638_; uint8_t v___y_639_; lean_object* v___y_640_; uint8_t v___y_641_; lean_object* v___y_642_; lean_object* v___y_643_; lean_object* v___y_644_; uint8_t v___y_645_; lean_object* v_reader_647_; lean_object* v_writer_648_; uint8_t v_pullBodyStalled_649_; uint8_t v___y_651_; uint8_t v___y_652_; uint8_t v___y_653_; uint8_t v___y_654_; uint8_t v___y_667_; uint8_t v___y_668_; uint8_t v___y_669_; lean_object* v_state_670_; uint8_t v___y_672_; uint8_t v___y_673_; uint8_t v___y_674_; uint8_t v___y_677_; uint8_t v___y_678_; uint8_t v___y_680_; uint8_t v___y_681_; uint8_t v___y_682_; uint8_t v___y_685_; uint8_t v___y_696_; 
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
v_state_670_ = lean_ctor_get(v_writer_648_, 0);
switch(lean_obj_tag(v_state_670_))
{
case 4:
{
uint8_t v___x_698_; 
v___x_698_ = 0;
v___y_672_ = v___x_698_;
v___y_673_ = v___x_698_;
v___y_674_ = v___x_698_;
goto v___jp_671_;
}
case 5:
{
uint8_t v___x_699_; 
v___x_699_ = 0;
v___y_672_ = v___x_699_;
v___y_673_ = v___x_699_;
v___y_674_ = v___x_699_;
goto v___jp_671_;
}
default: 
{
switch(lean_obj_tag(v_state_670_))
{
case 0:
{
uint8_t v___x_700_; 
v___x_700_ = 0;
v___y_696_ = v___x_700_;
goto v___jp_695_;
}
case 1:
{
uint8_t v___x_701_; 
v___x_701_ = 0;
v___y_696_ = v___x_701_;
goto v___jp_695_;
}
default: 
{
lean_object* v_state_702_; 
v_state_702_ = lean_ctor_get(v_reader_647_, 0);
if (lean_obj_tag(v_state_702_) == 3)
{
lean_object* v_body_703_; 
v_body_703_ = lean_ctor_get(v_state_702_, 0);
if (lean_obj_tag(v_body_703_) == 0)
{
lean_object* v_remaining_704_; lean_object* v___x_705_; uint8_t v___x_706_; 
v_remaining_704_ = lean_ctor_get(v_body_703_, 0);
v___x_705_ = lean_unsigned_to_nat(0u);
v___x_706_ = lean_nat_dec_eq(v_remaining_704_, v___x_705_);
if (v___x_706_ == 0)
{
v___y_696_ = v___x_706_;
goto v___jp_695_;
}
else
{
uint8_t v___x_707_; 
v___x_707_ = 0;
v___y_672_ = v___x_707_;
v___y_673_ = v___x_707_;
v___y_674_ = v___x_707_;
goto v___jp_671_;
}
}
else
{
uint8_t v___x_708_; 
v___x_708_ = 0;
v___y_696_ = v___x_708_;
goto v___jp_695_;
}
}
else
{
uint8_t v___x_709_; 
v___x_709_ = 0;
v___y_696_ = v___x_709_;
goto v___jp_695_;
}
}
}
}
}
v___jp_505_:
{
if (v___y_507_ == 0)
{
lean_object* v___x_510_; 
v___x_510_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_510_, 0, v___y_506_);
lean_ctor_set(v___x_510_, 1, v___y_508_);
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
lean_ctor_set(v___x_512_, 0, v___y_506_);
lean_ctor_set(v___x_512_, 1, v___y_508_);
lean_ctor_set_uint8(v___x_512_, sizeof(void*)*2, v_handlerRunning_503_);
lean_ctor_set_uint8(v___x_512_, sizeof(void*)*2 + 1, v_responseBody_504_);
lean_ctor_set_uint8(v___x_512_, sizeof(void*)*2 + 2, v___x_511_);
return v___x_512_;
}
}
v___jp_513_:
{
if (lean_obj_tag(v_state_515_) == 3)
{
lean_dec_ref_known(v_state_515_, 1);
v___y_506_ = v___y_514_;
v___y_507_ = v___y_516_;
v___y_508_ = v___y_517_;
v___y_509_ = v___y_518_;
goto v___jp_505_;
}
else
{
lean_object* v___x_520_; 
lean_dec(v_state_515_);
v___x_520_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_520_, 0, v___y_514_);
lean_ctor_set(v___x_520_, 1, v___y_517_);
lean_ctor_set_uint8(v___x_520_, sizeof(void*)*2, v_handlerRunning_503_);
lean_ctor_set_uint8(v___x_520_, sizeof(void*)*2 + 1, v_responseBody_504_);
lean_ctor_set_uint8(v___x_520_, sizeof(void*)*2 + 2, v___y_519_);
return v___x_520_;
}
}
v___jp_521_:
{
lean_object* v_state_528_; 
v_state_528_ = lean_ctor_get(v___y_523_, 0);
lean_inc(v_state_528_);
lean_dec_ref(v___y_523_);
v___y_514_ = v___y_522_;
v_state_515_ = v_state_528_;
v___y_516_ = v___y_524_;
v___y_517_ = v___y_525_;
v___y_518_ = v___y_526_;
v___y_519_ = v___y_527_;
goto v___jp_513_;
}
v___jp_529_:
{
if (v___y_534_ == 0)
{
lean_object* v___x_536_; 
lean_dec_ref(v___y_533_);
lean_dec_ref(v___y_531_);
v___x_536_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_536_, 0, v___y_530_);
lean_ctor_set(v___x_536_, 1, v___y_535_);
lean_ctor_set_uint8(v___x_536_, sizeof(void*)*2, v_handlerRunning_503_);
lean_ctor_set_uint8(v___x_536_, sizeof(void*)*2 + 1, v_responseBody_504_);
lean_ctor_set_uint8(v___x_536_, sizeof(void*)*2 + 2, v___y_534_);
return v___x_536_;
}
else
{
lean_object* v_state_537_; 
v_state_537_ = lean_ctor_get(v___y_533_, 0);
lean_inc(v_state_537_);
lean_dec_ref(v___y_533_);
switch(lean_obj_tag(v_state_537_))
{
case 4:
{
uint8_t v___x_538_; lean_object* v___x_539_; 
lean_dec_ref(v___y_531_);
v___x_538_ = 0;
v___x_539_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_539_, 0, v___y_530_);
lean_ctor_set(v___x_539_, 1, v___y_535_);
lean_ctor_set_uint8(v___x_539_, sizeof(void*)*2, v_handlerRunning_503_);
lean_ctor_set_uint8(v___x_539_, sizeof(void*)*2 + 1, v_responseBody_504_);
lean_ctor_set_uint8(v___x_539_, sizeof(void*)*2 + 2, v___x_538_);
return v___x_539_;
}
case 5:
{
uint8_t v___x_540_; lean_object* v___x_541_; 
lean_dec_ref(v___y_531_);
v___x_540_ = 0;
v___x_541_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_541_, 0, v___y_530_);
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
v___y_523_ = v___y_531_;
v___y_524_ = v___y_532_;
v___y_525_ = v___y_535_;
v___y_526_ = v___y_534_;
v___y_527_ = v___x_542_;
goto v___jp_521_;
}
case 1:
{
uint8_t v___x_543_; 
v___x_543_ = 0;
v___y_522_ = v___y_530_;
v___y_523_ = v___y_531_;
v___y_524_ = v___y_532_;
v___y_525_ = v___y_535_;
v___y_526_ = v___y_534_;
v___y_527_ = v___x_543_;
goto v___jp_521_;
}
default: 
{
lean_object* v_state_544_; 
lean_dec(v_state_537_);
v_state_544_ = lean_ctor_get(v___y_531_, 0);
lean_inc(v_state_544_);
lean_dec_ref(v___y_531_);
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
v___y_507_ = v___y_532_;
v___y_508_ = v___y_535_;
v___y_509_ = v___y_534_;
goto v___jp_505_;
}
else
{
uint8_t v___x_549_; lean_object* v___x_550_; 
v___x_549_ = 0;
v___x_550_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_550_, 0, v___y_530_);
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
v___y_507_ = v___y_532_;
v___y_508_ = v___y_535_;
v___y_509_ = v___y_534_;
goto v___jp_505_;
}
}
else
{
uint8_t v___x_551_; 
v___x_551_ = 0;
v___y_514_ = v___y_530_;
v_state_515_ = v_state_544_;
v___y_516_ = v___y_532_;
v___y_517_ = v___y_535_;
v___y_518_ = v___y_534_;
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
if (v___y_553_ == 0)
{
lean_object* v___x_560_; 
lean_dec(v___y_554_);
v___x_560_ = lean_box(0);
v___y_530_ = v___y_559_;
v___y_531_ = v___y_555_;
v___y_532_ = v___y_556_;
v___y_533_ = v___y_557_;
v___y_534_ = v___y_558_;
v___y_535_ = v___x_560_;
goto v___jp_529_;
}
else
{
v___y_530_ = v___y_559_;
v___y_531_ = v___y_555_;
v___y_532_ = v___y_556_;
v___y_533_ = v___y_557_;
v___y_534_ = v___y_558_;
v___y_535_ = v___y_554_;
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
v___x_587_ = lean_nat_dec_le(v___y_586_, v___y_585_);
if (v___x_587_ == 0)
{
lean_dec(v___y_586_);
v___y_570_ = v___y_579_;
v___y_571_ = v___y_580_;
v___y_572_ = v___y_581_;
v___y_573_ = v___y_582_;
v___y_574_ = v___y_583_;
v___y_575_ = v___y_584_;
v___y_576_ = v___y_585_;
goto v___jp_569_;
}
else
{
lean_dec(v___y_585_);
v___y_570_ = v___y_579_;
v___y_571_ = v___y_580_;
v___y_572_ = v___y_581_;
v___y_573_ = v___y_582_;
v___y_574_ = v___y_583_;
v___y_575_ = v___y_584_;
v___y_576_ = v___y_586_;
goto v___jp_569_;
}
}
v___jp_588_:
{
if (v___y_589_ == 0)
{
lean_dec(v___y_595_);
lean_dec(v___y_593_);
lean_dec(v_inputWanted_502_);
v___y_562_ = v___y_589_;
v___y_563_ = v___y_597_;
v___y_564_ = v___y_590_;
v___y_565_ = v___y_591_;
v___y_566_ = v___y_592_;
v___y_567_ = v___y_594_;
goto v___jp_561_;
}
else
{
uint8_t v_peerClosed_598_; 
v_peerClosed_598_ = lean_ctor_get_uint8(v___y_590_, sizeof(void*)*7);
if (v_peerClosed_598_ == 0)
{
uint8_t v_inputStopped_599_; 
v_inputStopped_599_ = lean_ctor_get_uint8(v___y_590_, sizeof(void*)*7 + 1);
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
lean_dec(v___y_593_);
v_val_601_ = lean_ctor_get(v_val_600_, 0);
lean_inc(v_val_601_);
lean_dec_ref_known(v_val_600_, 1);
v___y_579_ = v___y_589_;
v___y_580_ = v___y_597_;
v___y_581_ = v___y_590_;
v___y_582_ = v___y_591_;
v___y_583_ = v___y_592_;
v___y_584_ = v___y_594_;
v___y_585_ = v___y_595_;
v___y_586_ = v_val_601_;
goto v___jp_578_;
}
else
{
v___y_579_ = v___y_589_;
v___y_580_ = v___y_597_;
v___y_581_ = v___y_590_;
v___y_582_ = v___y_591_;
v___y_583_ = v___y_592_;
v___y_584_ = v___y_594_;
v___y_585_ = v___y_595_;
v___y_586_ = v___y_593_;
goto v___jp_578_;
}
}
else
{
v___y_579_ = v___y_589_;
v___y_580_ = v___y_597_;
v___y_581_ = v___y_590_;
v___y_582_ = v___y_591_;
v___y_583_ = v___y_592_;
v___y_584_ = v___y_594_;
v___y_585_ = v___y_595_;
v___y_586_ = v___y_593_;
goto v___jp_578_;
}
}
else
{
lean_dec(v___y_595_);
lean_dec(v___y_593_);
lean_dec(v_inputWanted_502_);
v___y_562_ = v___y_589_;
v___y_563_ = v___y_597_;
v___y_564_ = v___y_590_;
v___y_565_ = v___y_591_;
v___y_566_ = v___y_592_;
v___y_567_ = v___y_594_;
goto v___jp_561_;
}
}
else
{
lean_dec(v___y_595_);
lean_dec(v___y_593_);
lean_dec(v_inputWanted_502_);
v___y_562_ = v___y_589_;
v___y_563_ = v___y_597_;
v___y_564_ = v___y_590_;
v___y_565_ = v___y_591_;
v___y_566_ = v___y_592_;
v___y_567_ = v___y_594_;
goto v___jp_561_;
}
}
else
{
lean_dec(v___y_595_);
lean_dec(v___y_593_);
lean_dec(v_inputWanted_502_);
v___y_562_ = v___y_589_;
v___y_563_ = v___y_597_;
v___y_564_ = v___y_590_;
v___y_565_ = v___y_591_;
v___y_566_ = v___y_592_;
v___y_567_ = v___y_594_;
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
lean_ctor_set(v___x_613_, 0, v___y_610_);
v___x_614_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_614_, 0, v___x_613_);
v___y_589_ = v___y_603_;
v___y_590_ = v___y_604_;
v___y_591_ = v___y_605_;
v___y_592_ = v___y_606_;
v___y_593_ = v___y_608_;
v___y_594_ = v___y_607_;
v___y_595_ = v___y_609_;
v___y_596_ = v___y_611_;
v___y_597_ = v___x_614_;
goto v___jp_588_;
}
case 1:
{
lean_object* v_deadline_615_; lean_object* v___x_617_; uint8_t v_isShared_618_; uint8_t v_isSharedCheck_623_; 
lean_dec(v___y_610_);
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
v___y_590_ = v___y_604_;
v___y_591_ = v___y_605_;
v___y_592_ = v___y_606_;
v___y_593_ = v___y_608_;
v___y_594_ = v___y_607_;
v___y_595_ = v___y_609_;
v___y_596_ = v___y_611_;
v___y_597_ = v___x_621_;
goto v___jp_588_;
}
}
}
case 2:
{
lean_dec(v___y_610_);
if (v___y_612_ == 0)
{
lean_object* v___x_624_; 
lean_dec_ref_known(v_timer_501_, 1);
v___x_624_ = lean_box(0);
v___y_589_ = v___y_603_;
v___y_590_ = v___y_604_;
v___y_591_ = v___y_605_;
v___y_592_ = v___y_606_;
v___y_593_ = v___y_608_;
v___y_594_ = v___y_607_;
v___y_595_ = v___y_609_;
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
v___y_590_ = v___y_604_;
v___y_591_ = v___y_605_;
v___y_592_ = v___y_606_;
v___y_593_ = v___y_608_;
v___y_594_ = v___y_607_;
v___y_595_ = v___y_609_;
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
v___y_603_ = v___y_635_;
v___y_604_ = v___y_636_;
v___y_605_ = v___y_637_;
v___y_606_ = v___y_640_;
v___y_607_ = v___y_641_;
v___y_608_ = v___y_642_;
v___y_609_ = v___y_644_;
v___y_610_ = v___y_643_;
v___y_611_ = v___y_645_;
v___y_612_ = v___x_646_;
goto v___jp_602_;
}
else
{
if (v___y_639_ == 0)
{
v___y_603_ = v___y_635_;
v___y_604_ = v___y_636_;
v___y_605_ = v___y_637_;
v___y_606_ = v___y_640_;
v___y_607_ = v___y_641_;
v___y_608_ = v___y_642_;
v___y_609_ = v___y_644_;
v___y_610_ = v___y_643_;
v___y_611_ = v___y_645_;
v___y_612_ = v___y_638_;
goto v___jp_602_;
}
else
{
v___y_603_ = v___y_635_;
v___y_604_ = v___y_636_;
v___y_605_ = v___y_637_;
v___y_606_ = v___y_640_;
v___y_607_ = v___y_641_;
v___y_608_ = v___y_642_;
v___y_609_ = v___y_644_;
v___y_610_ = v___y_643_;
v___y_611_ = v___y_645_;
v___y_612_ = v___y_639_;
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
v___y_635_ = v___y_654_;
v___y_636_ = v_reader_647_;
v___y_637_ = v_pullBodyStalled_649_;
v___y_638_ = v___y_652_;
v___y_639_ = v___y_651_;
v___y_640_ = v_writer_648_;
v___y_641_ = v___y_653_;
v___y_642_ = v_defaultPayloadBytes_658_;
v___y_643_ = v_keepAliveTimeout_656_;
v___y_644_ = v_maximumRecvSize_657_;
v___y_645_ = v___x_663_;
goto v___jp_634_;
}
else
{
if (!lean_is_scalar(v_inputWanted_502_))
{
uint8_t v___x_665_; 
v___x_665_ = 0;
v___y_635_ = v___y_654_;
v___y_636_ = v_reader_647_;
v___y_637_ = v_pullBodyStalled_649_;
v___y_638_ = v___y_652_;
v___y_639_ = v___y_651_;
v___y_640_ = v_writer_648_;
v___y_641_ = v___y_653_;
v___y_642_ = v_defaultPayloadBytes_658_;
v___y_643_ = v_keepAliveTimeout_656_;
v___y_644_ = v_maximumRecvSize_657_;
v___y_645_ = v___x_665_;
goto v___jp_634_;
}
else
{
if (v___y_651_ == 0)
{
v___y_635_ = v___y_654_;
v___y_636_ = v_reader_647_;
v___y_637_ = v_pullBodyStalled_649_;
v___y_638_ = v___y_652_;
v___y_639_ = v___y_651_;
v___y_640_ = v_writer_648_;
v___y_641_ = v___y_653_;
v___y_642_ = v_defaultPayloadBytes_658_;
v___y_643_ = v_keepAliveTimeout_656_;
v___y_644_ = v_maximumRecvSize_657_;
v___y_645_ = v___x_663_;
goto v___jp_634_;
}
else
{
uint8_t v___x_664_; 
v___x_664_ = 0;
v___y_635_ = v___y_654_;
v___y_636_ = v_reader_647_;
v___y_637_ = v_pullBodyStalled_649_;
v___y_638_ = v___y_652_;
v___y_639_ = v___y_651_;
v___y_640_ = v_writer_648_;
v___y_641_ = v___y_653_;
v___y_642_ = v_defaultPayloadBytes_658_;
v___y_643_ = v_keepAliveTimeout_656_;
v___y_644_ = v_maximumRecvSize_657_;
v___y_645_ = v___x_664_;
goto v___jp_634_;
}
}
}
}
v___jp_666_:
{
if (v___y_668_ == 0)
{
v___y_651_ = v___y_667_;
v___y_652_ = v___y_668_;
v___y_653_ = v___y_669_;
v___y_654_ = v___y_667_;
goto v___jp_650_;
}
else
{
v___y_651_ = v___y_667_;
v___y_652_ = v___y_668_;
v___y_653_ = v___y_669_;
v___y_654_ = v___y_668_;
goto v___jp_650_;
}
}
v___jp_671_:
{
if (v_handlerRunning_503_ == 0)
{
uint8_t v___x_675_; 
v___x_675_ = 1;
v___y_651_ = v___y_674_;
v___y_652_ = v___y_672_;
v___y_653_ = v___y_673_;
v___y_654_ = v___x_675_;
goto v___jp_650_;
}
else
{
if (v_responseBody_504_ == 0)
{
switch(lean_obj_tag(v_state_670_))
{
case 0:
{
v___y_667_ = v___y_674_;
v___y_668_ = v___y_672_;
v___y_669_ = v___y_673_;
goto v___jp_666_;
}
case 1:
{
v___y_667_ = v___y_674_;
v___y_668_ = v___y_672_;
v___y_669_ = v___y_673_;
goto v___jp_666_;
}
default: 
{
v___y_651_ = v___y_674_;
v___y_652_ = v___y_672_;
v___y_653_ = v___y_673_;
v___y_654_ = v_handlerRunning_503_;
goto v___jp_650_;
}
}
}
else
{
v___y_651_ = v___y_674_;
v___y_652_ = v___y_672_;
v___y_653_ = v___y_673_;
v___y_654_ = v_responseBody_504_;
goto v___jp_650_;
}
}
}
v___jp_676_:
{
if (v_pullBodyStalled_649_ == 0)
{
v___y_672_ = v___y_677_;
v___y_673_ = v___y_678_;
v___y_674_ = v_pullBodyStalled_649_;
goto v___jp_671_;
}
else
{
v___y_672_ = v___y_677_;
v___y_673_ = v___y_678_;
v___y_674_ = v___y_678_;
goto v___jp_671_;
}
}
v___jp_679_:
{
lean_object* v_state_683_; 
v_state_683_ = lean_ctor_get(v_reader_647_, 0);
if (lean_obj_tag(v_state_683_) == 3)
{
v___y_677_ = v___y_680_;
v___y_678_ = v___y_681_;
goto v___jp_676_;
}
else
{
if (v___y_682_ == 0)
{
v___y_672_ = v___y_680_;
v___y_673_ = v___y_681_;
v___y_674_ = v___y_681_;
goto v___jp_671_;
}
else
{
v___y_677_ = v___y_680_;
v___y_678_ = v___y_681_;
goto v___jp_676_;
}
}
}
v___jp_684_:
{
if (v___y_685_ == 0)
{
v___y_672_ = v___y_685_;
v___y_673_ = v___y_685_;
v___y_674_ = v___y_685_;
goto v___jp_671_;
}
else
{
switch(lean_obj_tag(v_state_670_))
{
case 4:
{
v___y_672_ = v_bodyInterested_499_;
v___y_673_ = v___y_685_;
v___y_674_ = v___y_685_;
goto v___jp_671_;
}
case 5:
{
v___y_672_ = v_bodyInterested_499_;
v___y_673_ = v___y_685_;
v___y_674_ = v___y_685_;
goto v___jp_671_;
}
default: 
{
switch(lean_obj_tag(v_state_670_))
{
case 0:
{
uint8_t v___x_686_; 
v___x_686_ = 0;
v___y_680_ = v_bodyInterested_499_;
v___y_681_ = v___y_685_;
v___y_682_ = v___x_686_;
goto v___jp_679_;
}
case 1:
{
uint8_t v___x_687_; 
v___x_687_ = 0;
v___y_680_ = v_bodyInterested_499_;
v___y_681_ = v___y_685_;
v___y_682_ = v___x_687_;
goto v___jp_679_;
}
default: 
{
lean_object* v_state_688_; 
v_state_688_ = lean_ctor_get(v_reader_647_, 0);
if (lean_obj_tag(v_state_688_) == 3)
{
lean_object* v_body_689_; 
v_body_689_ = lean_ctor_get(v_state_688_, 0);
if (lean_obj_tag(v_body_689_) == 0)
{
lean_object* v_remaining_690_; lean_object* v___x_691_; uint8_t v___x_692_; 
v_remaining_690_ = lean_ctor_get(v_body_689_, 0);
v___x_691_ = lean_unsigned_to_nat(0u);
v___x_692_ = lean_nat_dec_eq(v_remaining_690_, v___x_691_);
if (v___x_692_ == 0)
{
v___y_680_ = v_bodyInterested_499_;
v___y_681_ = v___y_685_;
v___y_682_ = v___x_692_;
goto v___jp_679_;
}
else
{
v___y_672_ = v_bodyInterested_499_;
v___y_673_ = v___y_685_;
v___y_674_ = v___y_685_;
goto v___jp_671_;
}
}
else
{
uint8_t v___x_693_; 
v___x_693_ = 0;
v___y_680_ = v_bodyInterested_499_;
v___y_681_ = v___y_685_;
v___y_682_ = v___x_693_;
goto v___jp_679_;
}
}
else
{
uint8_t v___x_694_; 
v___x_694_ = 0;
v___y_680_ = v_bodyInterested_499_;
v___y_681_ = v___y_685_;
v___y_682_ = v___x_694_;
goto v___jp_679_;
}
}
}
}
}
}
}
v___jp_695_:
{
lean_object* v_state_697_; 
v_state_697_ = lean_ctor_get(v_reader_647_, 0);
if (lean_obj_tag(v_state_697_) == 3)
{
v___y_685_ = v_bodyOpen_498_;
goto v___jp_684_;
}
else
{
if (v___y_696_ == 0)
{
v___y_672_ = v___y_696_;
v___y_673_ = v___y_696_;
v___y_674_ = v___y_696_;
goto v___jp_671_;
}
else
{
v___y_685_ = v_bodyOpen_498_;
goto v___jp_684_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_sources___boxed(lean_object* v_cfg_710_, lean_object* v_s_711_, lean_object* v_bodyOpen_712_, lean_object* v_bodyInterested_713_){
_start:
{
uint8_t v_bodyOpen_boxed_714_; uint8_t v_bodyInterested_boxed_715_; lean_object* v_res_716_; 
v_bodyOpen_boxed_714_ = lean_unbox(v_bodyOpen_712_);
v_bodyInterested_boxed_715_ = lean_unbox(v_bodyInterested_713_);
v_res_716_ = l_Std_Http_Server_Driver_sources(v_cfg_710_, v_s_711_, v_bodyOpen_boxed_714_, v_bodyInterested_boxed_715_);
return v_res_716_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Server_Driver_writesBody(lean_object* v_s_717_, lean_object* v_head_718_, lean_object* v_size_719_){
_start:
{
lean_object* v_machine_720_; lean_object* v_writer_721_; lean_object* v_state_722_; 
v_machine_720_ = lean_ctor_get(v_s_717_, 0);
lean_inc_ref(v_machine_720_);
lean_dec_ref(v_s_717_);
v_writer_721_ = lean_ctor_get(v_machine_720_, 1);
v_state_722_ = lean_ctor_get(v_writer_721_, 0);
if (lean_obj_tag(v_state_722_) == 1)
{
lean_object* v___x_723_; lean_object* v_writer_724_; lean_object* v_framing_725_; 
v___x_723_ = l_Std_Http_Protocol_H1_Machine_sendResponse(v_machine_720_, v_head_718_, v_size_719_);
v_writer_724_ = lean_ctor_get(v___x_723_, 1);
lean_inc_ref(v_writer_724_);
lean_dec_ref(v___x_723_);
v_framing_725_ = lean_ctor_get(v_writer_724_, 1);
lean_inc(v_framing_725_);
lean_dec_ref(v_writer_724_);
if (lean_obj_tag(v_framing_725_) == 2)
{
uint8_t v___x_726_; 
lean_dec_ref_known(v_framing_725_, 1);
v___x_726_ = 0;
return v___x_726_;
}
else
{
uint8_t v___x_727_; 
lean_dec(v_framing_725_);
v___x_727_ = 1;
return v___x_727_;
}
}
else
{
uint8_t v___x_728_; 
lean_dec_ref(v_machine_720_);
lean_dec(v_size_719_);
lean_dec_ref(v_head_718_);
v___x_728_ = 0;
return v___x_728_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_writesBody___boxed(lean_object* v_s_729_, lean_object* v_head_730_, lean_object* v_size_731_){
_start:
{
uint8_t v_res_732_; lean_object* v_r_733_; 
v_res_732_ = l_Std_Http_Server_Driver_writesBody(v_s_729_, v_head_730_, v_size_731_);
v_r_733_ = lean_box(v_res_732_);
return v_r_733_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Server_Driver_peerMayStillSend(lean_object* v_s_734_){
_start:
{
lean_object* v_machine_735_; lean_object* v_timer_736_; uint8_t v_requestEnded_737_; lean_object* v_reader_738_; lean_object* v_error_739_; uint8_t v___y_741_; 
v_machine_735_ = lean_ctor_get(v_s_734_, 0);
v_timer_736_ = lean_ctor_get(v_s_734_, 2);
v_requestEnded_737_ = lean_ctor_get_uint8(v_s_734_, sizeof(void*)*6 + 2);
v_reader_738_ = lean_ctor_get(v_machine_735_, 0);
v_error_739_ = lean_ctor_get(v_machine_735_, 6);
if (!lean_is_scalar(v_error_739_))
{
uint8_t v___x_755_; 
v___x_755_ = 1;
v___y_741_ = v___x_755_;
goto v___jp_740_;
}
else
{
lean_object* v_input_746_; lean_object* v_state_747_; lean_object* v_array_748_; lean_object* v_idx_749_; lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v___x_752_; uint8_t v___x_753_; 
v_input_746_ = lean_ctor_get(v_reader_738_, 1);
v_state_747_ = lean_ctor_get(v_reader_738_, 0);
v_array_748_ = lean_ctor_get(v_input_746_, 0);
v_idx_749_ = lean_ctor_get(v_input_746_, 1);
v___x_750_ = lean_unsigned_to_nat(0u);
v___x_751_ = lean_byte_array_size(v_array_748_);
v___x_752_ = lean_nat_sub(v___x_751_, v_idx_749_);
v___x_753_ = lean_nat_dec_lt(v___x_750_, v___x_752_);
lean_dec(v___x_752_);
if (v___x_753_ == 0)
{
if (lean_obj_tag(v_state_747_) == 3)
{
uint8_t v___x_754_; 
v___x_754_ = 1;
v___y_741_ = v___x_754_;
goto v___jp_740_;
}
else
{
v___y_741_ = v___x_753_;
goto v___jp_740_;
}
}
else
{
v___y_741_ = v___x_753_;
goto v___jp_740_;
}
}
v___jp_740_:
{
uint8_t v_peerClosed_742_; 
v_peerClosed_742_ = lean_ctor_get_uint8(v_reader_738_, sizeof(void*)*7);
if (v_peerClosed_742_ == 0)
{
if (v_requestEnded_737_ == 0)
{
uint8_t v___x_743_; 
v___x_743_ = 1;
return v___x_743_;
}
else
{
uint8_t v_inputStopped_744_; 
v_inputStopped_744_ = lean_ctor_get_uint8(v_reader_738_, sizeof(void*)*7 + 1);
if (v_inputStopped_744_ == 0)
{
if (v___y_741_ == 0)
{
if (lean_obj_tag(v_timer_736_) == 2)
{
return v_requestEnded_737_;
}
else
{
return v_peerClosed_742_;
}
}
else
{
return v___y_741_;
}
}
else
{
if (lean_obj_tag(v_timer_736_) == 2)
{
return v_requestEnded_737_;
}
else
{
return v_peerClosed_742_;
}
}
}
}
else
{
uint8_t v___x_745_; 
v___x_745_ = 0;
return v___x_745_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_peerMayStillSend___boxed(lean_object* v_s_756_){
_start:
{
uint8_t v_res_757_; lean_object* v_r_758_; 
v_res_757_ = l_Std_Http_Server_Driver_peerMayStillSend(v_s_756_);
lean_dec_ref(v_s_756_);
v_r_758_ = lean_box(v_res_757_);
return v_r_758_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_needsWrittenOutput(lean_object* v_x_759_){
_start:
{
switch(lean_obj_tag(v_x_759_))
{
case 0:
{
lean_object* v_head_760_; uint8_t v_method_761_; uint8_t v___x_762_; 
v_head_760_ = lean_ctor_get(v_x_759_, 0);
v_method_761_ = lean_ctor_get_uint8(v_head_760_, sizeof(void*)*2);
v___x_762_ = l_Std_Http_Method_isSafe(v_method_761_);
if (v___x_762_ == 0)
{
uint8_t v___x_763_; 
v___x_763_ = 1;
return v___x_763_;
}
else
{
uint8_t v___x_764_; 
v___x_764_ = 0;
return v___x_764_;
}
}
case 7:
{
uint8_t v___x_765_; 
v___x_765_ = 1;
return v___x_765_;
}
default: 
{
uint8_t v___x_766_; 
v___x_766_ = 0;
return v___x_766_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_needsWrittenOutput___boxed(lean_object* v_x_767_){
_start:
{
uint8_t v_res_768_; lean_object* v_r_769_; 
v_res_768_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_needsWrittenOutput(v_x_767_);
lean_dec(v_x_767_);
v_r_769_ = lean_box(v_res_768_);
return v_r_769_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_finish(lean_object* v_s_783_, lean_object* v_cmds_784_){
_start:
{
lean_object* v_machine_785_; lean_object* v_timer_786_; lean_object* v_inputWanted_787_; uint8_t v_handlerRunning_788_; uint8_t v_responseBody_789_; lean_object* v_pendingHead_790_; uint8_t v_requestEnded_791_; lean_object* v_dateSecond_792_; lean_object* v___x_794_; uint8_t v_isShared_795_; uint8_t v_isSharedCheck_803_; 
v_machine_785_ = lean_ctor_get(v_s_783_, 0);
v_timer_786_ = lean_ctor_get(v_s_783_, 2);
v_inputWanted_787_ = lean_ctor_get(v_s_783_, 3);
v_handlerRunning_788_ = lean_ctor_get_uint8(v_s_783_, sizeof(void*)*6);
v_responseBody_789_ = lean_ctor_get_uint8(v_s_783_, sizeof(void*)*6 + 1);
v_pendingHead_790_ = lean_ctor_get(v_s_783_, 4);
v_requestEnded_791_ = lean_ctor_get_uint8(v_s_783_, sizeof(void*)*6 + 2);
v_dateSecond_792_ = lean_ctor_get(v_s_783_, 5);
v_isSharedCheck_803_ = !lean_is_exclusive(v_s_783_);
if (v_isSharedCheck_803_ == 0)
{
lean_object* v_unused_804_; 
v_unused_804_ = lean_ctor_get(v_s_783_, 1);
lean_dec(v_unused_804_);
v___x_794_ = v_s_783_;
v_isShared_795_ = v_isSharedCheck_803_;
goto v_resetjp_793_;
}
else
{
lean_inc(v_dateSecond_792_);
lean_inc(v_pendingHead_790_);
lean_inc(v_inputWanted_787_);
lean_inc(v_timer_786_);
lean_inc(v_machine_785_);
lean_dec(v_s_783_);
v___x_794_ = lean_box(0);
v_isShared_795_ = v_isSharedCheck_803_;
goto v_resetjp_793_;
}
v_resetjp_793_:
{
lean_object* v___x_796_; lean_object* v___x_798_; 
v___x_796_ = lean_box(4);
if (v_isShared_795_ == 0)
{
lean_ctor_set(v___x_794_, 1, v___x_796_);
v___x_798_ = v___x_794_;
goto v_reusejp_797_;
}
else
{
lean_object* v_reuseFailAlloc_802_; 
v_reuseFailAlloc_802_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_802_, 0, v_machine_785_);
lean_ctor_set(v_reuseFailAlloc_802_, 1, v___x_796_);
lean_ctor_set(v_reuseFailAlloc_802_, 2, v_timer_786_);
lean_ctor_set(v_reuseFailAlloc_802_, 3, v_inputWanted_787_);
lean_ctor_set(v_reuseFailAlloc_802_, 4, v_pendingHead_790_);
lean_ctor_set(v_reuseFailAlloc_802_, 5, v_dateSecond_792_);
lean_ctor_set_uint8(v_reuseFailAlloc_802_, sizeof(void*)*6, v_handlerRunning_788_);
lean_ctor_set_uint8(v_reuseFailAlloc_802_, sizeof(void*)*6 + 1, v_responseBody_789_);
lean_ctor_set_uint8(v_reuseFailAlloc_802_, sizeof(void*)*6 + 2, v_requestEnded_791_);
v___x_798_ = v_reuseFailAlloc_802_;
goto v_reusejp_797_;
}
v_reusejp_797_:
{
lean_object* v___x_799_; lean_object* v___x_800_; lean_object* v___x_801_; 
v___x_799_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_finish___closed__2));
v___x_800_ = l_Array_append___redArg(v_cmds_784_, v___x_799_);
v___x_801_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_801_, 0, v___x_798_);
lean_ctor_set(v___x_801_, 1, v___x_800_);
return v___x_801_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_abortWith(lean_object* v_s_805_, lean_object* v_status_806_, lean_object* v_cmds_807_){
_start:
{
lean_object* v_machine_808_; lean_object* v_stage_809_; lean_object* v_timer_810_; lean_object* v_inputWanted_811_; uint8_t v_responseBody_812_; lean_object* v_pendingHead_813_; uint8_t v_requestEnded_814_; lean_object* v_dateSecond_815_; lean_object* v___x_817_; uint8_t v_isShared_818_; uint8_t v_isSharedCheck_828_; 
v_machine_808_ = lean_ctor_get(v_s_805_, 0);
v_stage_809_ = lean_ctor_get(v_s_805_, 1);
v_timer_810_ = lean_ctor_get(v_s_805_, 2);
v_inputWanted_811_ = lean_ctor_get(v_s_805_, 3);
v_responseBody_812_ = lean_ctor_get_uint8(v_s_805_, sizeof(void*)*6 + 1);
v_pendingHead_813_ = lean_ctor_get(v_s_805_, 4);
v_requestEnded_814_ = lean_ctor_get_uint8(v_s_805_, sizeof(void*)*6 + 2);
v_dateSecond_815_ = lean_ctor_get(v_s_805_, 5);
v_isSharedCheck_828_ = !lean_is_exclusive(v_s_805_);
if (v_isSharedCheck_828_ == 0)
{
v___x_817_ = v_s_805_;
v_isShared_818_ = v_isSharedCheck_828_;
goto v_resetjp_816_;
}
else
{
lean_inc(v_dateSecond_815_);
lean_inc(v_pendingHead_813_);
lean_inc(v_inputWanted_811_);
lean_inc(v_timer_810_);
lean_inc(v_stage_809_);
lean_inc(v_machine_808_);
lean_dec(v_s_805_);
v___x_817_ = lean_box(0);
v_isShared_818_ = v_isSharedCheck_828_;
goto v_resetjp_816_;
}
v_resetjp_816_:
{
lean_object* v___x_819_; uint8_t v___x_820_; lean_object* v___x_822_; 
v___x_819_ = l_Std_Http_Protocol_H1_Machine_closeWithError(v_machine_808_, v_status_806_);
v___x_820_ = 0;
if (v_isShared_818_ == 0)
{
lean_ctor_set(v___x_817_, 0, v___x_819_);
v___x_822_ = v___x_817_;
goto v_reusejp_821_;
}
else
{
lean_object* v_reuseFailAlloc_827_; 
v_reuseFailAlloc_827_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_827_, 0, v___x_819_);
lean_ctor_set(v_reuseFailAlloc_827_, 1, v_stage_809_);
lean_ctor_set(v_reuseFailAlloc_827_, 2, v_timer_810_);
lean_ctor_set(v_reuseFailAlloc_827_, 3, v_inputWanted_811_);
lean_ctor_set(v_reuseFailAlloc_827_, 4, v_pendingHead_813_);
lean_ctor_set(v_reuseFailAlloc_827_, 5, v_dateSecond_815_);
lean_ctor_set_uint8(v_reuseFailAlloc_827_, sizeof(void*)*6 + 2, v_requestEnded_814_);
v___x_822_ = v_reuseFailAlloc_827_;
goto v_reusejp_821_;
}
v_reusejp_821_:
{
lean_ctor_set_uint8(v___x_822_, sizeof(void*)*6, v___x_820_);
lean_ctor_set_uint8(v___x_822_, sizeof(void*)*6 + 1, v___x_820_);
if (v_responseBody_812_ == 0)
{
lean_object* v___x_823_; 
v___x_823_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_823_, 0, v___x_822_);
lean_ctor_set(v___x_823_, 1, v_cmds_807_);
return v___x_823_;
}
else
{
lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; 
v___x_824_ = lean_box(9);
v___x_825_ = lean_array_push(v_cmds_807_, v___x_824_);
v___x_826_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_826_, 0, v___x_822_);
lean_ctor_set(v___x_826_, 1, v___x_825_);
return v___x_826_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_endPass(lean_object* v_s_829_, lean_object* v_cmds_830_){
_start:
{
uint8_t v___y_832_; lean_object* v___y_833_; lean_object* v___y_834_; uint8_t v___y_835_; lean_object* v___y_836_; lean_object* v___y_837_; lean_object* v___y_838_; uint8_t v___y_839_; lean_object* v___y_840_; lean_object* v___y_841_; uint8_t v___y_845_; lean_object* v___y_846_; lean_object* v___y_847_; uint8_t v___y_848_; lean_object* v___y_849_; lean_object* v___y_850_; lean_object* v___y_851_; lean_object* v___y_852_; uint8_t v___y_853_; uint8_t v___y_856_; lean_object* v___y_857_; lean_object* v___y_858_; uint8_t v___y_859_; lean_object* v___y_860_; lean_object* v___y_861_; lean_object* v___y_862_; lean_object* v___y_863_; uint8_t v___y_864_; uint8_t v___y_867_; lean_object* v___y_868_; lean_object* v___y_869_; lean_object* v_state_870_; uint8_t v___y_871_; lean_object* v___y_872_; lean_object* v___y_873_; lean_object* v___y_874_; uint8_t v___y_875_; lean_object* v___y_876_; uint8_t v___y_877_; uint8_t v___y_879_; lean_object* v___y_880_; lean_object* v___y_881_; lean_object* v_reader_882_; uint8_t v___y_883_; lean_object* v___y_884_; lean_object* v___y_885_; lean_object* v___y_886_; uint8_t v___y_887_; lean_object* v___y_888_; uint8_t v___y_889_; uint8_t v___y_892_; lean_object* v___y_893_; lean_object* v___y_894_; uint8_t v___y_895_; lean_object* v___y_896_; lean_object* v___y_897_; lean_object* v___y_898_; lean_object* v___y_899_; uint8_t v___y_900_; lean_object* v_machine_912_; lean_object* v_timer_913_; lean_object* v_inputWanted_914_; uint8_t v_handlerRunning_915_; uint8_t v_responseBody_916_; lean_object* v_pendingHead_917_; uint8_t v_requestEnded_918_; lean_object* v_dateSecond_919_; lean_object* v_snd_920_; lean_object* v_pendingHead_929_; 
v_pendingHead_929_ = lean_ctor_get(v_s_829_, 4);
lean_inc(v_pendingHead_929_);
if (!lean_is_scalar(v_pendingHead_929_))
{
lean_object* v_machine_937_; lean_object* v_timer_938_; lean_object* v_inputWanted_939_; uint8_t v_responseBody_940_; uint8_t v_requestEnded_941_; lean_object* v_dateSecond_942_; lean_object* v_val_943_; lean_object* v___x_945_; uint8_t v_isShared_946_; uint8_t v_isSharedCheck_953_; 
v_machine_937_ = lean_ctor_get(v_s_829_, 0);
lean_inc_ref(v_machine_937_);
v_timer_938_ = lean_ctor_get(v_s_829_, 2);
lean_inc(v_timer_938_);
v_inputWanted_939_ = lean_ctor_get(v_s_829_, 3);
lean_inc(v_inputWanted_939_);
v_responseBody_940_ = lean_ctor_get_uint8(v_s_829_, sizeof(void*)*6 + 1);
v_requestEnded_941_ = lean_ctor_get_uint8(v_s_829_, sizeof(void*)*6 + 2);
v_dateSecond_942_ = lean_ctor_get(v_s_829_, 5);
lean_inc(v_dateSecond_942_);
lean_dec_ref(v_s_829_);
v_val_943_ = lean_ctor_get(v_pendingHead_929_, 0);
v_isSharedCheck_953_ = !lean_is_exclusive(v_pendingHead_929_);
if (v_isSharedCheck_953_ == 0)
{
v___x_945_ = v_pendingHead_929_;
v_isShared_946_ = v_isSharedCheck_953_;
goto v_resetjp_944_;
}
else
{
lean_inc(v_val_943_);
lean_dec(v_pendingHead_929_);
v___x_945_ = lean_box(0);
v_isShared_946_ = v_isSharedCheck_953_;
goto v_resetjp_944_;
}
v_resetjp_944_:
{
uint8_t v___x_947_; lean_object* v___x_948_; lean_object* v___x_950_; 
v___x_947_ = 1;
v___x_948_ = lean_box(0);
if (v_isShared_946_ == 0)
{
lean_ctor_set_tag(v___x_945_, 3);
v___x_950_ = v___x_945_;
goto v_reusejp_949_;
}
else
{
lean_object* v_reuseFailAlloc_952_; 
v_reuseFailAlloc_952_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_952_, 0, v_val_943_);
v___x_950_ = v_reuseFailAlloc_952_;
goto v_reusejp_949_;
}
v_reusejp_949_:
{
lean_object* v___x_951_; 
v___x_951_ = lean_array_push(v_cmds_830_, v___x_950_);
v_machine_912_ = v_machine_937_;
v_timer_913_ = v_timer_938_;
v_inputWanted_914_ = v_inputWanted_939_;
v_handlerRunning_915_ = v___x_947_;
v_responseBody_916_ = v_responseBody_940_;
v_pendingHead_917_ = v___x_948_;
v_requestEnded_918_ = v_requestEnded_941_;
v_dateSecond_919_ = v_dateSecond_942_;
v_snd_920_ = v___x_951_;
goto v___jp_911_;
}
}
}
else
{
lean_object* v_machine_930_; lean_object* v_timer_931_; lean_object* v_inputWanted_932_; uint8_t v_handlerRunning_933_; uint8_t v_responseBody_934_; uint8_t v_requestEnded_935_; lean_object* v_dateSecond_936_; 
v_machine_930_ = lean_ctor_get(v_s_829_, 0);
lean_inc_ref(v_machine_930_);
v_timer_931_ = lean_ctor_get(v_s_829_, 2);
lean_inc(v_timer_931_);
v_inputWanted_932_ = lean_ctor_get(v_s_829_, 3);
lean_inc(v_inputWanted_932_);
v_handlerRunning_933_ = lean_ctor_get_uint8(v_s_829_, sizeof(void*)*6);
v_responseBody_934_ = lean_ctor_get_uint8(v_s_829_, sizeof(void*)*6 + 1);
v_requestEnded_935_ = lean_ctor_get_uint8(v_s_829_, sizeof(void*)*6 + 2);
v_dateSecond_936_ = lean_ctor_get(v_s_829_, 5);
lean_inc(v_dateSecond_936_);
lean_dec_ref(v_s_829_);
v_machine_912_ = v_machine_930_;
v_timer_913_ = v_timer_931_;
v_inputWanted_914_ = v_inputWanted_932_;
v_handlerRunning_915_ = v_handlerRunning_933_;
v_responseBody_916_ = v_responseBody_934_;
v_pendingHead_917_ = v_pendingHead_929_;
v_requestEnded_918_ = v_requestEnded_935_;
v_dateSecond_919_ = v_dateSecond_936_;
v_snd_920_ = v_cmds_830_;
goto v___jp_911_;
}
v___jp_831_:
{
lean_object* v___x_842_; lean_object* v___x_843_; 
lean_inc(v___y_841_);
v___x_842_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_842_, 0, v___y_834_);
lean_ctor_set(v___x_842_, 1, v___y_841_);
lean_ctor_set(v___x_842_, 2, v___y_840_);
lean_ctor_set(v___x_842_, 3, v___y_838_);
lean_ctor_set(v___x_842_, 4, v___y_837_);
lean_ctor_set(v___x_842_, 5, v___y_836_);
lean_ctor_set_uint8(v___x_842_, sizeof(void*)*6, v___y_832_);
lean_ctor_set_uint8(v___x_842_, sizeof(void*)*6 + 1, v___y_835_);
lean_ctor_set_uint8(v___x_842_, sizeof(void*)*6 + 2, v___y_839_);
v___x_843_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_843_, 0, v___x_842_);
lean_ctor_set(v___x_843_, 1, v___y_833_);
return v___x_843_;
}
v___jp_844_:
{
lean_object* v___x_854_; 
v___x_854_ = lean_box(0);
v___y_832_ = v___y_845_;
v___y_833_ = v___y_846_;
v___y_834_ = v___y_847_;
v___y_835_ = v___y_848_;
v___y_836_ = v___y_850_;
v___y_837_ = v___y_849_;
v___y_838_ = v___y_851_;
v___y_839_ = v___y_853_;
v___y_840_ = v___y_852_;
v___y_841_ = v___x_854_;
goto v___jp_831_;
}
v___jp_855_:
{
lean_object* v___x_865_; 
v___x_865_ = lean_box(3);
v___y_832_ = v___y_856_;
v___y_833_ = v___y_857_;
v___y_834_ = v___y_858_;
v___y_835_ = v___y_859_;
v___y_836_ = v___y_861_;
v___y_837_ = v___y_860_;
v___y_838_ = v___y_862_;
v___y_839_ = v___y_864_;
v___y_840_ = v___y_863_;
v___y_841_ = v___x_865_;
goto v___jp_831_;
}
v___jp_866_:
{
if (lean_obj_tag(v_state_870_) == 3)
{
lean_dec_ref_known(v_state_870_, 1);
v___y_856_ = v___y_867_;
v___y_857_ = v___y_868_;
v___y_858_ = v___y_869_;
v___y_859_ = v___y_871_;
v___y_860_ = v___y_873_;
v___y_861_ = v___y_872_;
v___y_862_ = v___y_874_;
v___y_863_ = v___y_876_;
v___y_864_ = v___y_875_;
goto v___jp_855_;
}
else
{
lean_dec(v_state_870_);
if (v___y_877_ == 0)
{
v___y_845_ = v___y_867_;
v___y_846_ = v___y_868_;
v___y_847_ = v___y_869_;
v___y_848_ = v___y_871_;
v___y_849_ = v___y_873_;
v___y_850_ = v___y_872_;
v___y_851_ = v___y_874_;
v___y_852_ = v___y_876_;
v___y_853_ = v___y_875_;
goto v___jp_844_;
}
else
{
v___y_856_ = v___y_867_;
v___y_857_ = v___y_868_;
v___y_858_ = v___y_869_;
v___y_859_ = v___y_871_;
v___y_860_ = v___y_873_;
v___y_861_ = v___y_872_;
v___y_862_ = v___y_874_;
v___y_863_ = v___y_876_;
v___y_864_ = v___y_875_;
goto v___jp_855_;
}
}
}
v___jp_878_:
{
lean_object* v_state_890_; 
v_state_890_ = lean_ctor_get(v_reader_882_, 0);
lean_inc(v_state_890_);
lean_dec_ref(v_reader_882_);
v___y_867_ = v___y_879_;
v___y_868_ = v___y_880_;
v___y_869_ = v___y_881_;
v_state_870_ = v_state_890_;
v___y_871_ = v___y_883_;
v___y_872_ = v___y_884_;
v___y_873_ = v___y_885_;
v___y_874_ = v___y_886_;
v___y_875_ = v___y_887_;
v___y_876_ = v___y_888_;
v___y_877_ = v___y_889_;
goto v___jp_866_;
}
v___jp_891_:
{
if (!lean_is_scalar(v___y_898_))
{
v___y_856_ = v___y_892_;
v___y_857_ = v___y_893_;
v___y_858_ = v___y_894_;
v___y_859_ = v___y_895_;
v___y_860_ = v___y_896_;
v___y_861_ = v___y_897_;
v___y_862_ = v___y_898_;
v___y_863_ = v___y_899_;
v___y_864_ = v___y_900_;
goto v___jp_855_;
}
else
{
if (v___y_892_ == 0)
{
if (v___y_895_ == 0)
{
lean_object* v_writer_901_; lean_object* v_state_902_; 
v_writer_901_ = lean_ctor_get(v___y_894_, 1);
v_state_902_ = lean_ctor_get(v_writer_901_, 0);
switch(lean_obj_tag(v_state_902_))
{
case 4:
{
v___y_845_ = v___y_892_;
v___y_846_ = v___y_893_;
v___y_847_ = v___y_894_;
v___y_848_ = v___y_895_;
v___y_849_ = v___y_896_;
v___y_850_ = v___y_897_;
v___y_851_ = v___y_898_;
v___y_852_ = v___y_899_;
v___y_853_ = v___y_900_;
goto v___jp_844_;
}
case 5:
{
v___y_845_ = v___y_892_;
v___y_846_ = v___y_893_;
v___y_847_ = v___y_894_;
v___y_848_ = v___y_895_;
v___y_849_ = v___y_896_;
v___y_850_ = v___y_897_;
v___y_851_ = v___y_898_;
v___y_852_ = v___y_899_;
v___y_853_ = v___y_900_;
goto v___jp_844_;
}
default: 
{
switch(lean_obj_tag(v_state_902_))
{
case 0:
{
lean_object* v_reader_903_; 
v_reader_903_ = lean_ctor_get(v___y_894_, 0);
lean_inc_ref(v_reader_903_);
v___y_879_ = v___y_892_;
v___y_880_ = v___y_893_;
v___y_881_ = v___y_894_;
v_reader_882_ = v_reader_903_;
v___y_883_ = v___y_895_;
v___y_884_ = v___y_897_;
v___y_885_ = v___y_896_;
v___y_886_ = v___y_898_;
v___y_887_ = v___y_900_;
v___y_888_ = v___y_899_;
v___y_889_ = v___y_895_;
goto v___jp_878_;
}
case 1:
{
lean_object* v_reader_904_; 
v_reader_904_ = lean_ctor_get(v___y_894_, 0);
lean_inc_ref(v_reader_904_);
v___y_879_ = v___y_892_;
v___y_880_ = v___y_893_;
v___y_881_ = v___y_894_;
v_reader_882_ = v_reader_904_;
v___y_883_ = v___y_895_;
v___y_884_ = v___y_897_;
v___y_885_ = v___y_896_;
v___y_886_ = v___y_898_;
v___y_887_ = v___y_900_;
v___y_888_ = v___y_899_;
v___y_889_ = v___y_895_;
goto v___jp_878_;
}
default: 
{
lean_object* v_reader_905_; lean_object* v_state_906_; 
v_reader_905_ = lean_ctor_get(v___y_894_, 0);
v_state_906_ = lean_ctor_get(v_reader_905_, 0);
if (lean_obj_tag(v_state_906_) == 3)
{
lean_object* v_body_907_; 
v_body_907_ = lean_ctor_get(v_state_906_, 0);
if (lean_obj_tag(v_body_907_) == 0)
{
lean_object* v_remaining_908_; lean_object* v___x_909_; uint8_t v___x_910_; 
v_remaining_908_ = lean_ctor_get(v_body_907_, 0);
v___x_909_ = lean_unsigned_to_nat(0u);
v___x_910_ = lean_nat_dec_eq(v_remaining_908_, v___x_909_);
if (v___x_910_ == 0)
{
v___y_856_ = v___y_892_;
v___y_857_ = v___y_893_;
v___y_858_ = v___y_894_;
v___y_859_ = v___y_895_;
v___y_860_ = v___y_896_;
v___y_861_ = v___y_897_;
v___y_862_ = v___y_898_;
v___y_863_ = v___y_899_;
v___y_864_ = v___y_900_;
goto v___jp_855_;
}
else
{
v___y_845_ = v___y_892_;
v___y_846_ = v___y_893_;
v___y_847_ = v___y_894_;
v___y_848_ = v___y_895_;
v___y_849_ = v___y_896_;
v___y_850_ = v___y_897_;
v___y_851_ = v___y_898_;
v___y_852_ = v___y_899_;
v___y_853_ = v___y_900_;
goto v___jp_844_;
}
}
else
{
v___y_856_ = v___y_892_;
v___y_857_ = v___y_893_;
v___y_858_ = v___y_894_;
v___y_859_ = v___y_895_;
v___y_860_ = v___y_896_;
v___y_861_ = v___y_897_;
v___y_862_ = v___y_898_;
v___y_863_ = v___y_899_;
v___y_864_ = v___y_900_;
goto v___jp_855_;
}
}
else
{
lean_inc(v_state_906_);
v___y_867_ = v___y_892_;
v___y_868_ = v___y_893_;
v___y_869_ = v___y_894_;
v_state_870_ = v_state_906_;
v___y_871_ = v___y_895_;
v___y_872_ = v___y_897_;
v___y_873_ = v___y_896_;
v___y_874_ = v___y_898_;
v___y_875_ = v___y_900_;
v___y_876_ = v___y_899_;
v___y_877_ = v___y_895_;
goto v___jp_866_;
}
}
}
}
}
}
else
{
v___y_856_ = v___y_892_;
v___y_857_ = v___y_893_;
v___y_858_ = v___y_894_;
v___y_859_ = v___y_895_;
v___y_860_ = v___y_896_;
v___y_861_ = v___y_897_;
v___y_862_ = v___y_898_;
v___y_863_ = v___y_899_;
v___y_864_ = v___y_900_;
goto v___jp_855_;
}
}
else
{
v___y_856_ = v___y_892_;
v___y_857_ = v___y_893_;
v___y_858_ = v___y_894_;
v___y_859_ = v___y_895_;
v___y_860_ = v___y_896_;
v___y_861_ = v___y_897_;
v___y_862_ = v___y_898_;
v___y_863_ = v___y_899_;
v___y_864_ = v___y_900_;
goto v___jp_855_;
}
}
}
v___jp_911_:
{
lean_object* v_reader_921_; lean_object* v_state_922_; 
v_reader_921_ = lean_ctor_get(v_machine_912_, 0);
v_state_922_ = lean_ctor_get(v_reader_921_, 0);
if (lean_obj_tag(v_state_922_) == 6)
{
lean_object* v_writer_923_; lean_object* v_state_924_; 
v_writer_923_ = lean_ctor_get(v_machine_912_, 1);
v_state_924_ = lean_ctor_get(v_writer_923_, 0);
if (lean_obj_tag(v_state_924_) == 5)
{
lean_object* v_outputData_925_; lean_object* v_size_926_; lean_object* v___x_927_; uint8_t v___x_928_; 
v_outputData_925_ = lean_ctor_get(v_writer_923_, 4);
v_size_926_ = lean_ctor_get(v_outputData_925_, 1);
v___x_927_ = lean_unsigned_to_nat(0u);
v___x_928_ = lean_nat_dec_eq(v_size_926_, v___x_927_);
if (v___x_928_ == 0)
{
v___y_892_ = v_handlerRunning_915_;
v___y_893_ = v_snd_920_;
v___y_894_ = v_machine_912_;
v___y_895_ = v_responseBody_916_;
v___y_896_ = v_pendingHead_917_;
v___y_897_ = v_dateSecond_919_;
v___y_898_ = v_inputWanted_914_;
v___y_899_ = v_timer_913_;
v___y_900_ = v_requestEnded_918_;
goto v___jp_891_;
}
else
{
v___y_845_ = v_handlerRunning_915_;
v___y_846_ = v_snd_920_;
v___y_847_ = v_machine_912_;
v___y_848_ = v_responseBody_916_;
v___y_849_ = v_pendingHead_917_;
v___y_850_ = v_dateSecond_919_;
v___y_851_ = v_inputWanted_914_;
v___y_852_ = v_timer_913_;
v___y_853_ = v_requestEnded_918_;
goto v___jp_844_;
}
}
else
{
v___y_892_ = v_handlerRunning_915_;
v___y_893_ = v_snd_920_;
v___y_894_ = v_machine_912_;
v___y_895_ = v_responseBody_916_;
v___y_896_ = v_pendingHead_917_;
v___y_897_ = v_dateSecond_919_;
v___y_898_ = v_inputWanted_914_;
v___y_899_ = v_timer_913_;
v___y_900_ = v_requestEnded_918_;
goto v___jp_891_;
}
}
else
{
v___y_892_ = v_handlerRunning_915_;
v___y_893_ = v_snd_920_;
v___y_894_ = v_machine_912_;
v___y_895_ = v_responseBody_916_;
v___y_896_ = v_pendingHead_917_;
v___y_897_ = v_dateSecond_919_;
v___y_898_ = v_inputWanted_914_;
v___y_899_ = v_timer_913_;
v___y_900_ = v_requestEnded_918_;
goto v___jp_891_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents(lean_object* v_cfg_980_, lean_object* v_now_981_, lean_object* v_s_982_, lean_object* v_cmds_983_, lean_object* v_x_984_){
_start:
{
lean_object* v___y_986_; 
if (!lean_is_scalar(v_x_984_))
{
lean_object* v_head_1016_; 
v_head_1016_ = lean_ctor_get(v_x_984_, 0);
lean_inc(v_head_1016_);
switch(lean_obj_tag(v_head_1016_))
{
case 0:
{
lean_object* v_tail_1017_; lean_object* v_head_1018_; lean_object* v___x_1020_; uint8_t v_isShared_1021_; uint8_t v_isSharedCheck_1057_; 
v_tail_1017_ = lean_ctor_get(v_x_984_, 1);
lean_inc(v_tail_1017_);
lean_dec_ref_known(v_x_984_, 2);
v_head_1018_ = lean_ctor_get(v_head_1016_, 0);
v_isSharedCheck_1057_ = !lean_is_exclusive(v_head_1016_);
if (v_isSharedCheck_1057_ == 0)
{
v___x_1020_ = v_head_1016_;
v_isShared_1021_ = v_isSharedCheck_1057_;
goto v_resetjp_1019_;
}
else
{
lean_inc(v_head_1018_);
lean_dec(v_head_1016_);
v___x_1020_ = lean_box(0);
v_isShared_1021_ = v_isSharedCheck_1057_;
goto v_resetjp_1019_;
}
v_resetjp_1019_:
{
lean_object* v_machine_1022_; lean_object* v_stage_1023_; lean_object* v_inputWanted_1024_; uint8_t v_handlerRunning_1025_; uint8_t v_responseBody_1026_; lean_object* v_dateSecond_1027_; lean_object* v___x_1029_; uint8_t v_isShared_1030_; uint8_t v_isSharedCheck_1054_; 
v_machine_1022_ = lean_ctor_get(v_s_982_, 0);
v_stage_1023_ = lean_ctor_get(v_s_982_, 1);
v_inputWanted_1024_ = lean_ctor_get(v_s_982_, 3);
v_handlerRunning_1025_ = lean_ctor_get_uint8(v_s_982_, sizeof(void*)*6);
v_responseBody_1026_ = lean_ctor_get_uint8(v_s_982_, sizeof(void*)*6 + 1);
v_dateSecond_1027_ = lean_ctor_get(v_s_982_, 5);
v_isSharedCheck_1054_ = !lean_is_exclusive(v_s_982_);
if (v_isSharedCheck_1054_ == 0)
{
lean_object* v_unused_1055_; lean_object* v_unused_1056_; 
v_unused_1055_ = lean_ctor_get(v_s_982_, 4);
lean_dec(v_unused_1055_);
v_unused_1056_ = lean_ctor_get(v_s_982_, 2);
lean_dec(v_unused_1056_);
v___x_1029_ = v_s_982_;
v_isShared_1030_ = v_isSharedCheck_1054_;
goto v_resetjp_1028_;
}
else
{
lean_inc(v_dateSecond_1027_);
lean_inc(v_inputWanted_1024_);
lean_inc(v_stage_1023_);
lean_inc(v_machine_1022_);
lean_dec(v_s_982_);
v___x_1029_ = lean_box(0);
v_isShared_1030_ = v_isSharedCheck_1054_;
goto v_resetjp_1028_;
}
v_resetjp_1028_:
{
lean_object* v_lingeringTimeout_1031_; lean_object* v___x_1033_; 
v_lingeringTimeout_1031_ = lean_ctor_get(v_cfg_980_, 4);
lean_inc(v_lingeringTimeout_1031_);
if (v_isShared_1021_ == 0)
{
lean_ctor_set_tag(v___x_1020_, 2);
lean_ctor_set(v___x_1020_, 0, v_lingeringTimeout_1031_);
v___x_1033_ = v___x_1020_;
goto v_reusejp_1032_;
}
else
{
lean_object* v_reuseFailAlloc_1053_; 
v_reuseFailAlloc_1053_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1053_, 0, v_lingeringTimeout_1031_);
v___x_1033_ = v_reuseFailAlloc_1053_;
goto v_reusejp_1032_;
}
v_reusejp_1032_:
{
lean_object* v___x_1034_; uint8_t v___x_1035_; lean_object* v_s_1037_; 
lean_inc(v_head_1018_);
v___x_1034_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1034_, 0, v_head_1018_);
v___x_1035_ = 0;
if (v_isShared_1030_ == 0)
{
lean_ctor_set(v___x_1029_, 4, v___x_1034_);
lean_ctor_set(v___x_1029_, 2, v___x_1033_);
v_s_1037_ = v___x_1029_;
goto v_reusejp_1036_;
}
else
{
lean_object* v_reuseFailAlloc_1052_; 
v_reuseFailAlloc_1052_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1052_, 0, v_machine_1022_);
lean_ctor_set(v_reuseFailAlloc_1052_, 1, v_stage_1023_);
lean_ctor_set(v_reuseFailAlloc_1052_, 2, v___x_1033_);
lean_ctor_set(v_reuseFailAlloc_1052_, 3, v_inputWanted_1024_);
lean_ctor_set(v_reuseFailAlloc_1052_, 4, v___x_1034_);
lean_ctor_set(v_reuseFailAlloc_1052_, 5, v_dateSecond_1027_);
lean_ctor_set_uint8(v_reuseFailAlloc_1052_, sizeof(void*)*6, v_handlerRunning_1025_);
lean_ctor_set_uint8(v_reuseFailAlloc_1052_, sizeof(void*)*6 + 1, v_responseBody_1026_);
v_s_1037_ = v_reuseFailAlloc_1052_;
goto v_reusejp_1036_;
}
v_reusejp_1036_:
{
uint8_t v___x_1038_; uint8_t v___x_1039_; lean_object* v___x_1040_; 
lean_ctor_set_uint8(v_s_1037_, sizeof(void*)*6 + 2, v___x_1035_);
v___x_1038_ = 0;
v___x_1039_ = 1;
v___x_1040_ = l_Std_Http_Protocol_H1_Message_Head_getSize(v___x_1038_, v_head_1018_, v___x_1039_);
lean_dec(v_head_1018_);
if (!lean_is_scalar(v___x_1040_))
{
lean_object* v_val_1042_; lean_object* v___x_1044_; uint8_t v_isShared_1045_; uint8_t v_isSharedCheck_1051_; 
v_val_1042_ = lean_ctor_get(v___x_1040_, 0);
v_isSharedCheck_1051_ = !lean_is_exclusive(v___x_1040_);
if (v_isSharedCheck_1051_ == 0)
{
v___x_1044_ = v___x_1040_;
v_isShared_1045_ = v_isSharedCheck_1051_;
goto v_resetjp_1043_;
}
else
{
lean_inc(v_val_1042_);
lean_dec(v___x_1040_);
v___x_1044_ = lean_box(0);
v_isShared_1045_ = v_isSharedCheck_1051_;
goto v_resetjp_1043_;
}
v_resetjp_1043_:
{
lean_object* v___x_1047_; 
if (v_isShared_1045_ == 0)
{
lean_ctor_set_tag(v___x_1044_, 5);
v___x_1047_ = v___x_1044_;
goto v_reusejp_1046_;
}
else
{
lean_object* v_reuseFailAlloc_1050_; 
v_reuseFailAlloc_1050_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1050_, 0, v_val_1042_);
v___x_1047_ = v_reuseFailAlloc_1050_;
goto v_reusejp_1046_;
}
v_reusejp_1046_:
{
lean_object* v___x_1048_; 
v___x_1048_ = lean_array_push(v_cmds_983_, v___x_1047_);
v_s_982_ = v_s_1037_;
v_cmds_983_ = v___x_1048_;
v_x_984_ = v_tail_1017_;
goto _start;
}
}
}
else
{
v_s_982_ = v_s_1037_;
v_x_984_ = v_tail_1017_;
goto _start;
}
}
}
}
}
}
case 1:
{
lean_object* v_tail_1058_; lean_object* v_size_1059_; lean_object* v___x_1061_; uint8_t v_isShared_1062_; uint8_t v_isSharedCheck_1083_; 
v_tail_1058_ = lean_ctor_get(v_x_984_, 1);
lean_inc(v_tail_1058_);
lean_dec_ref_known(v_x_984_, 2);
v_size_1059_ = lean_ctor_get(v_head_1016_, 0);
v_isSharedCheck_1083_ = !lean_is_exclusive(v_head_1016_);
if (v_isSharedCheck_1083_ == 0)
{
v___x_1061_ = v_head_1016_;
v_isShared_1062_ = v_isSharedCheck_1083_;
goto v_resetjp_1060_;
}
else
{
lean_inc(v_size_1059_);
lean_dec(v_head_1016_);
v___x_1061_ = lean_box(0);
v_isShared_1062_ = v_isSharedCheck_1083_;
goto v_resetjp_1060_;
}
v_resetjp_1060_:
{
lean_object* v_machine_1063_; lean_object* v_stage_1064_; lean_object* v_timer_1065_; uint8_t v_handlerRunning_1066_; uint8_t v_responseBody_1067_; lean_object* v_pendingHead_1068_; uint8_t v_requestEnded_1069_; lean_object* v_dateSecond_1070_; lean_object* v___x_1072_; uint8_t v_isShared_1073_; uint8_t v_isSharedCheck_1081_; 
v_machine_1063_ = lean_ctor_get(v_s_982_, 0);
v_stage_1064_ = lean_ctor_get(v_s_982_, 1);
v_timer_1065_ = lean_ctor_get(v_s_982_, 2);
v_handlerRunning_1066_ = lean_ctor_get_uint8(v_s_982_, sizeof(void*)*6);
v_responseBody_1067_ = lean_ctor_get_uint8(v_s_982_, sizeof(void*)*6 + 1);
v_pendingHead_1068_ = lean_ctor_get(v_s_982_, 4);
v_requestEnded_1069_ = lean_ctor_get_uint8(v_s_982_, sizeof(void*)*6 + 2);
v_dateSecond_1070_ = lean_ctor_get(v_s_982_, 5);
v_isSharedCheck_1081_ = !lean_is_exclusive(v_s_982_);
if (v_isSharedCheck_1081_ == 0)
{
lean_object* v_unused_1082_; 
v_unused_1082_ = lean_ctor_get(v_s_982_, 3);
lean_dec(v_unused_1082_);
v___x_1072_ = v_s_982_;
v_isShared_1073_ = v_isSharedCheck_1081_;
goto v_resetjp_1071_;
}
else
{
lean_inc(v_dateSecond_1070_);
lean_inc(v_pendingHead_1068_);
lean_inc(v_timer_1065_);
lean_inc(v_stage_1064_);
lean_inc(v_machine_1063_);
lean_dec(v_s_982_);
v___x_1072_ = lean_box(0);
v_isShared_1073_ = v_isSharedCheck_1081_;
goto v_resetjp_1071_;
}
v_resetjp_1071_:
{
lean_object* v___x_1075_; 
if (v_isShared_1062_ == 0)
{
v___x_1075_ = v___x_1061_;
goto v_reusejp_1074_;
}
else
{
lean_object* v_reuseFailAlloc_1080_; 
v_reuseFailAlloc_1080_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1080_, 0, v_size_1059_);
v___x_1075_ = v_reuseFailAlloc_1080_;
goto v_reusejp_1074_;
}
v_reusejp_1074_:
{
lean_object* v___x_1077_; 
if (v_isShared_1073_ == 0)
{
lean_ctor_set(v___x_1072_, 3, v___x_1075_);
v___x_1077_ = v___x_1072_;
goto v_reusejp_1076_;
}
else
{
lean_object* v_reuseFailAlloc_1079_; 
v_reuseFailAlloc_1079_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1079_, 0, v_machine_1063_);
lean_ctor_set(v_reuseFailAlloc_1079_, 1, v_stage_1064_);
lean_ctor_set(v_reuseFailAlloc_1079_, 2, v_timer_1065_);
lean_ctor_set(v_reuseFailAlloc_1079_, 3, v___x_1075_);
lean_ctor_set(v_reuseFailAlloc_1079_, 4, v_pendingHead_1068_);
lean_ctor_set(v_reuseFailAlloc_1079_, 5, v_dateSecond_1070_);
lean_ctor_set_uint8(v_reuseFailAlloc_1079_, sizeof(void*)*6, v_handlerRunning_1066_);
lean_ctor_set_uint8(v_reuseFailAlloc_1079_, sizeof(void*)*6 + 1, v_responseBody_1067_);
lean_ctor_set_uint8(v_reuseFailAlloc_1079_, sizeof(void*)*6 + 2, v_requestEnded_1069_);
v___x_1077_ = v_reuseFailAlloc_1079_;
goto v_reusejp_1076_;
}
v_reusejp_1076_:
{
v_s_982_ = v___x_1077_;
v_x_984_ = v_tail_1058_;
goto _start;
}
}
}
}
}
case 2:
{
lean_object* v_err_1084_; 
lean_dec_ref_known(v_x_984_, 2);
v_err_1084_ = lean_ctor_get(v_head_1016_, 0);
lean_inc(v_err_1084_);
lean_dec_ref_known(v_head_1016_, 1);
if (!lean_is_scalar(v_err_1084_))
{
lean_object* v_message_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; 
v_message_1098_ = lean_ctor_get(v_err_1084_, 0);
lean_inc_ref(v_message_1098_);
lean_dec_ref_known(v_err_1084_, 1);
v___x_1099_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__14));
v___x_1100_ = lean_string_append(v___x_1099_, v_message_1098_);
lean_dec_ref(v_message_1098_);
v___y_986_ = v___x_1100_;
goto v___jp_985_;
}
else
switch(lean_unbox(v_err_1084_))
{
case 0:
{
lean_object* v___x_1085_; 
v___x_1085_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__1));
v___y_986_ = v___x_1085_;
goto v___jp_985_;
}
case 1:
{
lean_object* v___x_1086_; 
v___x_1086_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__2));
v___y_986_ = v___x_1086_;
goto v___jp_985_;
}
case 2:
{
lean_object* v___x_1087_; 
v___x_1087_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__3));
v___y_986_ = v___x_1087_;
goto v___jp_985_;
}
case 3:
{
lean_object* v___x_1088_; 
v___x_1088_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__4));
v___y_986_ = v___x_1088_;
goto v___jp_985_;
}
case 4:
{
lean_object* v___x_1089_; 
v___x_1089_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__5));
v___y_986_ = v___x_1089_;
goto v___jp_985_;
}
case 5:
{
lean_object* v___x_1090_; 
v___x_1090_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__6));
v___y_986_ = v___x_1090_;
goto v___jp_985_;
}
case 6:
{
lean_object* v___x_1091_; 
v___x_1091_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__7));
v___y_986_ = v___x_1091_;
goto v___jp_985_;
}
case 7:
{
lean_object* v___x_1092_; 
v___x_1092_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__8));
v___y_986_ = v___x_1092_;
goto v___jp_985_;
}
case 8:
{
lean_object* v___x_1093_; 
v___x_1093_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__9));
v___y_986_ = v___x_1093_;
goto v___jp_985_;
}
case 9:
{
lean_object* v___x_1094_; 
v___x_1094_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__10));
v___y_986_ = v___x_1094_;
goto v___jp_985_;
}
case 10:
{
lean_object* v___x_1095_; 
v___x_1095_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__11));
v___y_986_ = v___x_1095_;
goto v___jp_985_;
}
case 11:
{
lean_object* v___x_1096_; 
v___x_1096_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__12));
v___y_986_ = v___x_1096_;
goto v___jp_985_;
}
case 12:
{
lean_object* v___x_1097_; 
v___x_1097_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__13));
v___y_986_ = v___x_1097_;
goto v___jp_985_;
}
default: LEAN_UNREACHABLE();
}
}
case 4:
{
lean_object* v_tail_1101_; lean_object* v_machine_1102_; lean_object* v_stage_1103_; lean_object* v_timer_1104_; lean_object* v_inputWanted_1105_; uint8_t v_handlerRunning_1106_; uint8_t v_responseBody_1107_; lean_object* v_pendingHead_1108_; lean_object* v_dateSecond_1109_; lean_object* v___x_1111_; uint8_t v_isShared_1112_; uint8_t v_isSharedCheck_1120_; 
v_tail_1101_ = lean_ctor_get(v_x_984_, 1);
lean_inc(v_tail_1101_);
lean_dec_ref_known(v_x_984_, 2);
v_machine_1102_ = lean_ctor_get(v_s_982_, 0);
v_stage_1103_ = lean_ctor_get(v_s_982_, 1);
v_timer_1104_ = lean_ctor_get(v_s_982_, 2);
v_inputWanted_1105_ = lean_ctor_get(v_s_982_, 3);
v_handlerRunning_1106_ = lean_ctor_get_uint8(v_s_982_, sizeof(void*)*6);
v_responseBody_1107_ = lean_ctor_get_uint8(v_s_982_, sizeof(void*)*6 + 1);
v_pendingHead_1108_ = lean_ctor_get(v_s_982_, 4);
v_dateSecond_1109_ = lean_ctor_get(v_s_982_, 5);
v_isSharedCheck_1120_ = !lean_is_exclusive(v_s_982_);
if (v_isSharedCheck_1120_ == 0)
{
v___x_1111_ = v_s_982_;
v_isShared_1112_ = v_isSharedCheck_1120_;
goto v_resetjp_1110_;
}
else
{
lean_inc(v_dateSecond_1109_);
lean_inc(v_pendingHead_1108_);
lean_inc(v_inputWanted_1105_);
lean_inc(v_timer_1104_);
lean_inc(v_stage_1103_);
lean_inc(v_machine_1102_);
lean_dec(v_s_982_);
v___x_1111_ = lean_box(0);
v_isShared_1112_ = v_isSharedCheck_1120_;
goto v_resetjp_1110_;
}
v_resetjp_1110_:
{
lean_object* v___x_1113_; lean_object* v_cmds_1114_; uint8_t v___x_1115_; lean_object* v___x_1117_; 
v___x_1113_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__16));
v_cmds_1114_ = lean_array_push(v_cmds_983_, v___x_1113_);
v___x_1115_ = 1;
if (v_isShared_1112_ == 0)
{
v___x_1117_ = v___x_1111_;
goto v_reusejp_1116_;
}
else
{
lean_object* v_reuseFailAlloc_1119_; 
v_reuseFailAlloc_1119_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1119_, 0, v_machine_1102_);
lean_ctor_set(v_reuseFailAlloc_1119_, 1, v_stage_1103_);
lean_ctor_set(v_reuseFailAlloc_1119_, 2, v_timer_1104_);
lean_ctor_set(v_reuseFailAlloc_1119_, 3, v_inputWanted_1105_);
lean_ctor_set(v_reuseFailAlloc_1119_, 4, v_pendingHead_1108_);
lean_ctor_set(v_reuseFailAlloc_1119_, 5, v_dateSecond_1109_);
lean_ctor_set_uint8(v_reuseFailAlloc_1119_, sizeof(void*)*6, v_handlerRunning_1106_);
lean_ctor_set_uint8(v_reuseFailAlloc_1119_, sizeof(void*)*6 + 1, v_responseBody_1107_);
v___x_1117_ = v_reuseFailAlloc_1119_;
goto v_reusejp_1116_;
}
v_reusejp_1116_:
{
lean_ctor_set_uint8(v___x_1117_, sizeof(void*)*6 + 2, v___x_1115_);
v_s_982_ = v___x_1117_;
v_cmds_983_ = v_cmds_1114_;
v_x_984_ = v_tail_1101_;
goto _start;
}
}
}
case 6:
{
lean_object* v_tail_1121_; lean_object* v_machine_1122_; lean_object* v_stage_1123_; lean_object* v_inputWanted_1124_; lean_object* v_pendingHead_1125_; uint8_t v_requestEnded_1126_; lean_object* v_dateSecond_1127_; lean_object* v___x_1129_; uint8_t v_isShared_1130_; uint8_t v_isSharedCheck_1150_; 
v_tail_1121_ = lean_ctor_get(v_x_984_, 1);
lean_inc(v_tail_1121_);
lean_dec_ref_known(v_x_984_, 2);
v_machine_1122_ = lean_ctor_get(v_s_982_, 0);
v_stage_1123_ = lean_ctor_get(v_s_982_, 1);
v_inputWanted_1124_ = lean_ctor_get(v_s_982_, 3);
v_pendingHead_1125_ = lean_ctor_get(v_s_982_, 4);
v_requestEnded_1126_ = lean_ctor_get_uint8(v_s_982_, sizeof(void*)*6 + 2);
v_dateSecond_1127_ = lean_ctor_get(v_s_982_, 5);
v_isSharedCheck_1150_ = !lean_is_exclusive(v_s_982_);
if (v_isSharedCheck_1150_ == 0)
{
lean_object* v_unused_1151_; 
v_unused_1151_ = lean_ctor_get(v_s_982_, 2);
lean_dec(v_unused_1151_);
v___x_1129_ = v_s_982_;
v_isShared_1130_ = v_isSharedCheck_1150_;
goto v_resetjp_1128_;
}
else
{
lean_inc(v_dateSecond_1127_);
lean_inc(v_pendingHead_1125_);
lean_inc(v_inputWanted_1124_);
lean_inc(v_stage_1123_);
lean_inc(v_machine_1122_);
lean_dec(v_s_982_);
v___x_1129_ = lean_box(0);
v_isShared_1130_ = v_isSharedCheck_1150_;
goto v_resetjp_1128_;
}
v_resetjp_1128_:
{
lean_object* v___y_1132_; lean_object* v_reader_1140_; lean_object* v_input_1141_; lean_object* v_array_1142_; lean_object* v_idx_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; uint8_t v___x_1147_; 
v_reader_1140_ = lean_ctor_get(v_machine_1122_, 0);
v_input_1141_ = lean_ctor_get(v_reader_1140_, 1);
v_array_1142_ = lean_ctor_get(v_input_1141_, 0);
v_idx_1143_ = lean_ctor_get(v_input_1141_, 1);
v___x_1144_ = lean_unsigned_to_nat(0u);
v___x_1145_ = lean_byte_array_size(v_array_1142_);
v___x_1146_ = lean_nat_sub(v___x_1145_, v_idx_1143_);
v___x_1147_ = lean_nat_dec_lt(v___x_1144_, v___x_1146_);
lean_dec(v___x_1146_);
if (v___x_1147_ == 0)
{
lean_object* v___x_1148_; 
v___x_1148_ = lean_box(0);
v___y_1132_ = v___x_1148_;
goto v___jp_1131_;
}
else
{
lean_object* v___x_1149_; 
v___x_1149_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_headerDeadline(v_cfg_980_, v_now_981_);
v___y_1132_ = v___x_1149_;
goto v___jp_1131_;
}
v___jp_1131_:
{
lean_object* v___x_1133_; lean_object* v_cmds_1134_; uint8_t v___x_1135_; lean_object* v___x_1137_; 
v___x_1133_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__17));
v_cmds_1134_ = l_Array_append___redArg(v_cmds_983_, v___x_1133_);
v___x_1135_ = 0;
if (v_isShared_1130_ == 0)
{
lean_ctor_set(v___x_1129_, 2, v___y_1132_);
v___x_1137_ = v___x_1129_;
goto v_reusejp_1136_;
}
else
{
lean_object* v_reuseFailAlloc_1139_; 
v_reuseFailAlloc_1139_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1139_, 0, v_machine_1122_);
lean_ctor_set(v_reuseFailAlloc_1139_, 1, v_stage_1123_);
lean_ctor_set(v_reuseFailAlloc_1139_, 2, v___y_1132_);
lean_ctor_set(v_reuseFailAlloc_1139_, 3, v_inputWanted_1124_);
lean_ctor_set(v_reuseFailAlloc_1139_, 4, v_pendingHead_1125_);
lean_ctor_set(v_reuseFailAlloc_1139_, 5, v_dateSecond_1127_);
lean_ctor_set_uint8(v_reuseFailAlloc_1139_, sizeof(void*)*6 + 2, v_requestEnded_1126_);
v___x_1137_ = v_reuseFailAlloc_1139_;
goto v_reusejp_1136_;
}
v_reusejp_1136_:
{
lean_ctor_set_uint8(v___x_1137_, sizeof(void*)*6, v___x_1135_);
lean_ctor_set_uint8(v___x_1137_, sizeof(void*)*6 + 1, v___x_1135_);
v_s_982_ = v___x_1137_;
v_cmds_983_ = v_cmds_1134_;
v_x_984_ = v_tail_1121_;
goto _start;
}
}
}
}
case 7:
{
lean_object* v_pendingHead_1152_; 
v_pendingHead_1152_ = lean_ctor_get(v_s_982_, 4);
if (!lean_is_scalar(v_pendingHead_1152_))
{
lean_object* v_tail_1155_; lean_object* v___x_1157_; uint8_t v_isShared_1158_; uint8_t v_isSharedCheck_1182_; 
lean_inc_ref(v_pendingHead_1152_);
v_tail_1155_ = lean_ctor_get(v_x_984_, 1);
v_isSharedCheck_1182_ = !lean_is_exclusive(v_x_984_);
if (v_isSharedCheck_1182_ == 0)
{
lean_object* v_unused_1183_; 
v_unused_1183_ = lean_ctor_get(v_x_984_, 0);
lean_dec(v_unused_1183_);
v___x_1157_ = v_x_984_;
v_isShared_1158_ = v_isSharedCheck_1182_;
goto v_resetjp_1156_;
}
else
{
lean_inc(v_tail_1155_);
lean_dec(v_x_984_);
v___x_1157_ = lean_box(0);
v_isShared_1158_ = v_isSharedCheck_1182_;
goto v_resetjp_1156_;
}
v_resetjp_1156_:
{
lean_object* v_machine_1159_; lean_object* v_timer_1160_; lean_object* v_inputWanted_1161_; uint8_t v_handlerRunning_1162_; uint8_t v_responseBody_1163_; uint8_t v_requestEnded_1164_; lean_object* v_dateSecond_1165_; lean_object* v___x_1167_; uint8_t v_isShared_1168_; uint8_t v_isSharedCheck_1179_; 
v_machine_1159_ = lean_ctor_get(v_s_982_, 0);
v_timer_1160_ = lean_ctor_get(v_s_982_, 2);
v_inputWanted_1161_ = lean_ctor_get(v_s_982_, 3);
v_handlerRunning_1162_ = lean_ctor_get_uint8(v_s_982_, sizeof(void*)*6);
v_responseBody_1163_ = lean_ctor_get_uint8(v_s_982_, sizeof(void*)*6 + 1);
v_requestEnded_1164_ = lean_ctor_get_uint8(v_s_982_, sizeof(void*)*6 + 2);
v_dateSecond_1165_ = lean_ctor_get(v_s_982_, 5);
v_isSharedCheck_1179_ = !lean_is_exclusive(v_s_982_);
if (v_isSharedCheck_1179_ == 0)
{
lean_object* v_unused_1180_; lean_object* v_unused_1181_; 
v_unused_1180_ = lean_ctor_get(v_s_982_, 4);
lean_dec(v_unused_1180_);
v_unused_1181_ = lean_ctor_get(v_s_982_, 1);
lean_dec(v_unused_1181_);
v___x_1167_ = v_s_982_;
v_isShared_1168_ = v_isSharedCheck_1179_;
goto v_resetjp_1166_;
}
else
{
lean_inc(v_dateSecond_1165_);
lean_inc(v_inputWanted_1161_);
lean_inc(v_timer_1160_);
lean_inc(v_machine_1159_);
lean_dec(v_s_982_);
v___x_1167_ = lean_box(0);
v_isShared_1168_ = v_isSharedCheck_1179_;
goto v_resetjp_1166_;
}
v_resetjp_1166_:
{
lean_object* v_val_1169_; lean_object* v___x_1170_; lean_object* v___x_1172_; 
v_val_1169_ = lean_ctor_get(v_pendingHead_1152_, 0);
lean_inc(v_val_1169_);
v___x_1170_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1170_, 0, v_tail_1155_);
if (v_isShared_1168_ == 0)
{
lean_ctor_set(v___x_1167_, 1, v___x_1170_);
v___x_1172_ = v___x_1167_;
goto v_reusejp_1171_;
}
else
{
lean_object* v_reuseFailAlloc_1178_; 
v_reuseFailAlloc_1178_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1178_, 0, v_machine_1159_);
lean_ctor_set(v_reuseFailAlloc_1178_, 1, v___x_1170_);
lean_ctor_set(v_reuseFailAlloc_1178_, 2, v_timer_1160_);
lean_ctor_set(v_reuseFailAlloc_1178_, 3, v_inputWanted_1161_);
lean_ctor_set(v_reuseFailAlloc_1178_, 4, v_pendingHead_1152_);
lean_ctor_set(v_reuseFailAlloc_1178_, 5, v_dateSecond_1165_);
lean_ctor_set_uint8(v_reuseFailAlloc_1178_, sizeof(void*)*6, v_handlerRunning_1162_);
lean_ctor_set_uint8(v_reuseFailAlloc_1178_, sizeof(void*)*6 + 1, v_responseBody_1163_);
lean_ctor_set_uint8(v_reuseFailAlloc_1178_, sizeof(void*)*6 + 2, v_requestEnded_1164_);
v___x_1172_ = v_reuseFailAlloc_1178_;
goto v_reusejp_1171_;
}
v_reusejp_1171_:
{
lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1176_; 
v___x_1173_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1173_, 0, v_val_1169_);
v___x_1174_ = lean_array_push(v_cmds_983_, v___x_1173_);
if (v_isShared_1158_ == 0)
{
lean_ctor_set_tag(v___x_1157_, 0);
lean_ctor_set(v___x_1157_, 1, v___x_1174_);
lean_ctor_set(v___x_1157_, 0, v___x_1172_);
v___x_1176_ = v___x_1157_;
goto v_reusejp_1175_;
}
else
{
lean_object* v_reuseFailAlloc_1177_; 
v_reuseFailAlloc_1177_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1177_, 0, v___x_1172_);
lean_ctor_set(v_reuseFailAlloc_1177_, 1, v___x_1174_);
v___x_1176_ = v_reuseFailAlloc_1177_;
goto v_reusejp_1175_;
}
v_reusejp_1175_:
{
return v___x_1176_;
}
}
}
}
}
else
{
lean_object* v_tail_1153_; 
v_tail_1153_ = lean_ctor_get(v_x_984_, 1);
lean_inc(v_tail_1153_);
lean_dec_ref_known(v_x_984_, 2);
v_x_984_ = v_tail_1153_;
goto _start;
}
}
default: 
{
lean_object* v_tail_1184_; 
lean_dec(v_head_1016_);
v_tail_1184_ = lean_ctor_get(v_x_984_, 1);
lean_inc(v_tail_1184_);
lean_dec_ref_known(v_x_984_, 2);
v_x_984_ = v_tail_1184_;
goto _start;
}
}
}
else
{
lean_object* v___x_1015_; 
v___x_1015_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_endPass(v_s_982_, v_cmds_983_);
return v___x_1015_;
}
v___jp_985_:
{
lean_object* v_machine_987_; lean_object* v_stage_988_; lean_object* v_timer_989_; uint8_t v_handlerRunning_990_; uint8_t v_responseBody_991_; uint8_t v_requestEnded_992_; lean_object* v_dateSecond_993_; lean_object* v___x_995_; uint8_t v_isShared_996_; uint8_t v_isSharedCheck_1012_; 
v_machine_987_ = lean_ctor_get(v_s_982_, 0);
v_stage_988_ = lean_ctor_get(v_s_982_, 1);
v_timer_989_ = lean_ctor_get(v_s_982_, 2);
v_handlerRunning_990_ = lean_ctor_get_uint8(v_s_982_, sizeof(void*)*6);
v_responseBody_991_ = lean_ctor_get_uint8(v_s_982_, sizeof(void*)*6 + 1);
v_requestEnded_992_ = lean_ctor_get_uint8(v_s_982_, sizeof(void*)*6 + 2);
v_dateSecond_993_ = lean_ctor_get(v_s_982_, 5);
v_isSharedCheck_1012_ = !lean_is_exclusive(v_s_982_);
if (v_isSharedCheck_1012_ == 0)
{
lean_object* v_unused_1013_; lean_object* v_unused_1014_; 
v_unused_1013_ = lean_ctor_get(v_s_982_, 4);
lean_dec(v_unused_1013_);
v_unused_1014_ = lean_ctor_get(v_s_982_, 3);
lean_dec(v_unused_1014_);
v___x_995_ = v_s_982_;
v_isShared_996_ = v_isSharedCheck_1012_;
goto v_resetjp_994_;
}
else
{
lean_inc(v_dateSecond_993_);
lean_inc(v_timer_989_);
lean_inc(v_stage_988_);
lean_inc(v_machine_987_);
lean_dec(v_s_982_);
v___x_995_ = lean_box(0);
v_isShared_996_ = v_isSharedCheck_1012_;
goto v_resetjp_994_;
}
v_resetjp_994_:
{
lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v_cmds_1006_; lean_object* v___x_1007_; lean_object* v___x_1009_; 
lean_inc_ref(v___y_986_);
v___x_997_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_997_, 0, v___y_986_);
v___x_998_ = lean_alloc_ctor(11, 1, 0);
lean_ctor_set(v___x_998_, 0, v___x_997_);
v___x_999_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__0));
v___x_1000_ = lean_string_append(v___x_999_, v___y_986_);
lean_dec_ref(v___y_986_);
v___x_1001_ = lean_alloc_ctor(7, 1, 0);
lean_ctor_set(v___x_1001_, 0, v___x_1000_);
v___x_1002_ = lean_unsigned_to_nat(2u);
v___x_1003_ = lean_mk_empty_array_with_capacity(v___x_1002_);
v___x_1004_ = lean_array_push(v___x_1003_, v___x_998_);
v___x_1005_ = lean_array_push(v___x_1004_, v___x_1001_);
v_cmds_1006_ = l_Array_append___redArg(v_cmds_983_, v___x_1005_);
lean_dec_ref(v___x_1005_);
v___x_1007_ = lean_box(0);
if (v_isShared_996_ == 0)
{
lean_ctor_set(v___x_995_, 4, v___x_1007_);
lean_ctor_set(v___x_995_, 3, v___x_1007_);
v___x_1009_ = v___x_995_;
goto v_reusejp_1008_;
}
else
{
lean_object* v_reuseFailAlloc_1011_; 
v_reuseFailAlloc_1011_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1011_, 0, v_machine_987_);
lean_ctor_set(v_reuseFailAlloc_1011_, 1, v_stage_988_);
lean_ctor_set(v_reuseFailAlloc_1011_, 2, v_timer_989_);
lean_ctor_set(v_reuseFailAlloc_1011_, 3, v___x_1007_);
lean_ctor_set(v_reuseFailAlloc_1011_, 4, v___x_1007_);
lean_ctor_set(v_reuseFailAlloc_1011_, 5, v_dateSecond_993_);
lean_ctor_set_uint8(v_reuseFailAlloc_1011_, sizeof(void*)*6, v_handlerRunning_990_);
lean_ctor_set_uint8(v_reuseFailAlloc_1011_, sizeof(void*)*6 + 1, v_responseBody_991_);
lean_ctor_set_uint8(v_reuseFailAlloc_1011_, sizeof(void*)*6 + 2, v_requestEnded_992_);
v___x_1009_ = v_reuseFailAlloc_1011_;
goto v_reusejp_1008_;
}
v_reusejp_1008_:
{
lean_object* v___x_1010_; 
v___x_1010_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_endPass(v___x_1009_, v_cmds_1006_);
return v___x_1010_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___boxed(lean_object* v_cfg_1186_, lean_object* v_now_1187_, lean_object* v_s_1188_, lean_object* v_cmds_1189_, lean_object* v_x_1190_){
_start:
{
lean_object* v_res_1191_; 
v_res_1191_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents(v_cfg_1186_, v_now_1187_, v_s_1188_, v_cmds_1189_, v_x_1190_);
lean_dec(v_now_1187_);
lean_dec_ref(v_cfg_1186_);
return v_res_1191_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass_spec__0(lean_object* v_as_1192_, size_t v_i_1193_, size_t v_stop_1194_){
_start:
{
uint8_t v___x_1195_; 
v___x_1195_ = lean_usize_dec_eq(v_i_1193_, v_stop_1194_);
if (v___x_1195_ == 0)
{
lean_object* v___x_1196_; uint8_t v___x_1197_; 
v___x_1196_ = lean_array_uget_borrowed(v_as_1192_, v_i_1193_);
v___x_1197_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_needsWrittenOutput(v___x_1196_);
if (v___x_1197_ == 0)
{
size_t v___x_1198_; size_t v___x_1199_; 
v___x_1198_ = ((size_t)1ULL);
v___x_1199_ = lean_usize_add(v_i_1193_, v___x_1198_);
v_i_1193_ = v___x_1199_;
goto _start;
}
else
{
return v___x_1197_;
}
}
else
{
uint8_t v___x_1201_; 
v___x_1201_ = 0;
return v___x_1201_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass_spec__0___boxed(lean_object* v_as_1202_, lean_object* v_i_1203_, lean_object* v_stop_1204_){
_start:
{
size_t v_i_boxed_1205_; size_t v_stop_boxed_1206_; uint8_t v_res_1207_; lean_object* v_r_1208_; 
v_i_boxed_1205_ = lean_unbox_usize(v_i_1203_);
lean_dec(v_i_1203_);
v_stop_boxed_1206_ = lean_unbox_usize(v_stop_1204_);
lean_dec(v_stop_1204_);
v_res_1207_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass_spec__0(v_as_1202_, v_i_boxed_1205_, v_stop_boxed_1206_);
lean_dec_ref(v_as_1202_);
v_r_1208_ = lean_box(v_res_1207_);
return v_r_1208_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass(lean_object* v_s_1211_){
_start:
{
lean_object* v_machine_1212_; lean_object* v_timer_1213_; lean_object* v_inputWanted_1214_; uint8_t v_handlerRunning_1215_; uint8_t v_responseBody_1216_; lean_object* v_pendingHead_1217_; uint8_t v_requestEnded_1218_; lean_object* v_dateSecond_1219_; lean_object* v___y_1221_; lean_object* v___y_1222_; lean_object* v___y_1223_; lean_object* v_reader_1228_; lean_object* v_writer_1229_; lean_object* v_state_1230_; uint8_t v___x_1231_; 
v_machine_1212_ = lean_ctor_get(v_s_1211_, 0);
v_timer_1213_ = lean_ctor_get(v_s_1211_, 2);
v_inputWanted_1214_ = lean_ctor_get(v_s_1211_, 3);
v_handlerRunning_1215_ = lean_ctor_get_uint8(v_s_1211_, sizeof(void*)*6);
v_responseBody_1216_ = lean_ctor_get_uint8(v_s_1211_, sizeof(void*)*6 + 1);
v_pendingHead_1217_ = lean_ctor_get(v_s_1211_, 4);
v_requestEnded_1218_ = lean_ctor_get_uint8(v_s_1211_, sizeof(void*)*6 + 2);
v_dateSecond_1219_ = lean_ctor_get(v_s_1211_, 5);
v_reader_1228_ = lean_ctor_get(v_machine_1212_, 0);
v_writer_1229_ = lean_ctor_get(v_machine_1212_, 1);
v_state_1230_ = lean_ctor_get(v_reader_1228_, 0);
v___x_1231_ = 0;
if (lean_obj_tag(v_state_1230_) == 6)
{
lean_object* v_state_1250_; 
v_state_1250_ = lean_ctor_get(v_writer_1229_, 0);
if (lean_obj_tag(v_state_1250_) == 5)
{
lean_object* v_outputData_1251_; lean_object* v_size_1252_; lean_object* v___x_1253_; uint8_t v___x_1254_; 
v_outputData_1251_ = lean_ctor_get(v_writer_1229_, 4);
v_size_1252_ = lean_ctor_get(v_outputData_1251_, 1);
v___x_1253_ = lean_unsigned_to_nat(0u);
v___x_1254_ = lean_nat_dec_eq(v_size_1252_, v___x_1253_);
if (v___x_1254_ == 0)
{
lean_inc(v_dateSecond_1219_);
lean_inc(v_pendingHead_1217_);
lean_inc(v_inputWanted_1214_);
lean_inc(v_timer_1213_);
lean_inc_ref(v_machine_1212_);
lean_dec_ref(v_s_1211_);
goto v___jp_1232_;
}
else
{
lean_object* v___x_1255_; lean_object* v___x_1256_; 
v___x_1255_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1256_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_finish(v_s_1211_, v___x_1255_);
return v___x_1256_;
}
}
else
{
lean_inc(v_dateSecond_1219_);
lean_inc(v_pendingHead_1217_);
lean_inc(v_inputWanted_1214_);
lean_inc(v_timer_1213_);
lean_inc_ref(v_machine_1212_);
lean_dec_ref(v_s_1211_);
goto v___jp_1232_;
}
}
else
{
lean_inc(v_dateSecond_1219_);
lean_inc(v_pendingHead_1217_);
lean_inc(v_inputWanted_1214_);
lean_inc(v_timer_1213_);
lean_inc_ref(v_machine_1212_);
lean_dec_ref(v_s_1211_);
goto v___jp_1232_;
}
v___jp_1220_:
{
lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; 
v___x_1224_ = lean_array_to_list(v___y_1221_);
v___x_1225_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1225_, 0, v___x_1224_);
v___x_1226_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_1226_, 0, v___y_1222_);
lean_ctor_set(v___x_1226_, 1, v___x_1225_);
lean_ctor_set(v___x_1226_, 2, v_timer_1213_);
lean_ctor_set(v___x_1226_, 3, v_inputWanted_1214_);
lean_ctor_set(v___x_1226_, 4, v_pendingHead_1217_);
lean_ctor_set(v___x_1226_, 5, v_dateSecond_1219_);
lean_ctor_set_uint8(v___x_1226_, sizeof(void*)*6, v_handlerRunning_1215_);
lean_ctor_set_uint8(v___x_1226_, sizeof(void*)*6 + 1, v_responseBody_1216_);
lean_ctor_set_uint8(v___x_1226_, sizeof(void*)*6 + 2, v_requestEnded_1218_);
v___x_1227_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1227_, 0, v___x_1226_);
lean_ctor_set(v___x_1227_, 1, v___y_1223_);
return v___x_1227_;
}
v___jp_1232_:
{
lean_object* v___x_1233_; lean_object* v_snd_1234_; lean_object* v_fst_1235_; lean_object* v_events_1236_; lean_object* v_output_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v_cmds_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; uint8_t v___x_1244_; 
v___x_1233_ = l_Std_Http_Protocol_H1_Machine_step(v___x_1231_, v_machine_1212_);
v_snd_1234_ = lean_ctor_get(v___x_1233_, 1);
lean_inc(v_snd_1234_);
v_fst_1235_ = lean_ctor_get(v___x_1233_, 0);
lean_inc(v_fst_1235_);
lean_dec_ref(v___x_1233_);
v_events_1236_ = lean_ctor_get(v_snd_1234_, 0);
lean_inc_ref(v_events_1236_);
v_output_1237_ = lean_ctor_get(v_snd_1234_, 1);
lean_inc_ref(v_output_1237_);
lean_dec(v_snd_1234_);
v___x_1238_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1238_, 0, v_output_1237_);
v___x_1239_ = lean_unsigned_to_nat(1u);
v___x_1240_ = lean_mk_empty_array_with_capacity(v___x_1239_);
v_cmds_1241_ = lean_array_push(v___x_1240_, v___x_1238_);
v___x_1242_ = lean_unsigned_to_nat(0u);
v___x_1243_ = lean_array_get_size(v_events_1236_);
v___x_1244_ = lean_nat_dec_lt(v___x_1242_, v___x_1243_);
if (v___x_1244_ == 0)
{
v___y_1221_ = v_events_1236_;
v___y_1222_ = v_fst_1235_;
v___y_1223_ = v_cmds_1241_;
goto v___jp_1220_;
}
else
{
if (v___x_1244_ == 0)
{
v___y_1221_ = v_events_1236_;
v___y_1222_ = v_fst_1235_;
v___y_1223_ = v_cmds_1241_;
goto v___jp_1220_;
}
else
{
size_t v___x_1245_; size_t v___x_1246_; uint8_t v___x_1247_; 
v___x_1245_ = ((size_t)0ULL);
v___x_1246_ = lean_usize_of_nat(v___x_1243_);
v___x_1247_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass_spec__0(v_events_1236_, v___x_1245_, v___x_1246_);
if (v___x_1247_ == 0)
{
v___y_1221_ = v_events_1236_;
v___y_1222_ = v_fst_1235_;
v___y_1223_ = v_cmds_1241_;
goto v___jp_1220_;
}
else
{
lean_object* v___x_1248_; lean_object* v___x_1249_; 
v___x_1248_ = lean_box(1);
v___x_1249_ = lean_array_push(v_cmds_1241_, v___x_1248_);
v___y_1221_ = v_events_1236_;
v___y_1222_ = v_fst_1235_;
v___y_1223_ = v___x_1249_;
goto v___jp_1220_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_timeOut(lean_object* v_s_1259_){
_start:
{
lean_object* v___y_1261_; lean_object* v_timer_1269_; 
v_timer_1269_ = lean_ctor_get(v_s_1259_, 2);
if (lean_obj_tag(v_timer_1269_) == 1)
{
lean_object* v___x_1270_; 
v___x_1270_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_timeOut___closed__0));
v___y_1261_ = v___x_1270_;
goto v___jp_1260_;
}
else
{
lean_object* v___x_1271_; 
v___x_1271_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_timeOut___closed__1));
v___y_1261_ = v___x_1271_;
goto v___jp_1260_;
}
v___jp_1260_:
{
lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; 
v___x_1262_ = lean_box(31);
lean_inc_ref(v___y_1261_);
v___x_1263_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_1263_, 0, v___y_1261_);
v___x_1264_ = lean_alloc_ctor(11, 1, 0);
lean_ctor_set(v___x_1264_, 0, v___x_1263_);
v___x_1265_ = lean_unsigned_to_nat(1u);
v___x_1266_ = lean_mk_empty_array_with_capacity(v___x_1265_);
v___x_1267_ = lean_array_push(v___x_1266_, v___x_1264_);
v___x_1268_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_abortWith(v_s_1259_, v___x_1262_, v___x_1267_);
return v___x_1268_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond_spec__0(lean_object* v_as_1272_, size_t v_i_1273_, size_t v_stop_1274_, lean_object* v_b_1275_){
_start:
{
uint8_t v___x_1276_; 
v___x_1276_ = lean_usize_dec_eq(v_i_1273_, v_stop_1274_);
if (v___x_1276_ == 0)
{
lean_object* v___x_1277_; lean_object* v_data_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; size_t v___x_1281_; size_t v___x_1282_; 
v___x_1277_ = lean_array_uget_borrowed(v_as_1272_, v_i_1273_);
v_data_1278_ = lean_ctor_get(v___x_1277_, 0);
v___x_1279_ = lean_byte_array_size(v_data_1278_);
v___x_1280_ = lean_nat_add(v_b_1275_, v___x_1279_);
lean_dec(v_b_1275_);
v___x_1281_ = ((size_t)1ULL);
v___x_1282_ = lean_usize_add(v_i_1273_, v___x_1281_);
v_i_1273_ = v___x_1282_;
v_b_1275_ = v___x_1280_;
goto _start;
}
else
{
return v_b_1275_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond_spec__0___boxed(lean_object* v_as_1284_, lean_object* v_i_1285_, lean_object* v_stop_1286_, lean_object* v_b_1287_){
_start:
{
size_t v_i_boxed_1288_; size_t v_stop_boxed_1289_; lean_object* v_res_1290_; 
v_i_boxed_1288_ = lean_unbox_usize(v_i_1285_);
lean_dec(v_i_1285_);
v_stop_boxed_1289_ = lean_unbox_usize(v_stop_1286_);
lean_dec(v_stop_1286_);
v_res_1290_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond_spec__0(v_as_1284_, v_i_boxed_1288_, v_stop_boxed_1289_, v_b_1287_);
lean_dec_ref(v_as_1284_);
return v_res_1290_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond(lean_object* v_s_1295_, lean_object* v_head_1296_, lean_object* v_size_1297_, lean_object* v_first_1298_){
_start:
{
lean_object* v_machine_1299_; lean_object* v_stage_1300_; lean_object* v_timer_1301_; lean_object* v_inputWanted_1302_; uint8_t v_responseBody_1303_; lean_object* v_pendingHead_1304_; uint8_t v_requestEnded_1305_; lean_object* v_dateSecond_1306_; uint8_t v_writes_1307_; lean_object* v_machine_1308_; uint8_t v___x_1309_; lean_object* v___y_1311_; 
v_machine_1299_ = lean_ctor_get(v_s_1295_, 0);
lean_inc_ref(v_machine_1299_);
v_stage_1300_ = lean_ctor_get(v_s_1295_, 1);
lean_inc(v_stage_1300_);
v_timer_1301_ = lean_ctor_get(v_s_1295_, 2);
lean_inc(v_timer_1301_);
v_inputWanted_1302_ = lean_ctor_get(v_s_1295_, 3);
lean_inc(v_inputWanted_1302_);
v_responseBody_1303_ = lean_ctor_get_uint8(v_s_1295_, sizeof(void*)*6 + 1);
v_pendingHead_1304_ = lean_ctor_get(v_s_1295_, 4);
lean_inc(v_pendingHead_1304_);
v_requestEnded_1305_ = lean_ctor_get_uint8(v_s_1295_, sizeof(void*)*6 + 2);
v_dateSecond_1306_ = lean_ctor_get(v_s_1295_, 5);
lean_inc(v_dateSecond_1306_);
lean_inc(v_size_1297_);
lean_inc_ref(v_head_1296_);
v_writes_1307_ = l_Std_Http_Server_Driver_writesBody(v_s_1295_, v_head_1296_, v_size_1297_);
v_machine_1308_ = l_Std_Http_Protocol_H1_Machine_sendResponse(v_machine_1299_, v_head_1296_, v_size_1297_);
v___x_1309_ = 0;
if (v_writes_1307_ == 0)
{
lean_object* v_s_1315_; lean_object* v___x_1316_; lean_object* v___x_1317_; 
lean_dec_ref(v_first_1298_);
v_s_1315_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_s_1315_, 0, v_machine_1308_);
lean_ctor_set(v_s_1315_, 1, v_stage_1300_);
lean_ctor_set(v_s_1315_, 2, v_timer_1301_);
lean_ctor_set(v_s_1315_, 3, v_inputWanted_1302_);
lean_ctor_set(v_s_1315_, 4, v_pendingHead_1304_);
lean_ctor_set(v_s_1315_, 5, v_dateSecond_1306_);
lean_ctor_set_uint8(v_s_1315_, sizeof(void*)*6, v___x_1309_);
lean_ctor_set_uint8(v_s_1315_, sizeof(void*)*6 + 1, v_responseBody_1303_);
lean_ctor_set_uint8(v_s_1315_, sizeof(void*)*6 + 2, v_requestEnded_1305_);
v___x_1316_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond___closed__0));
v___x_1317_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1317_, 0, v_s_1315_);
lean_ctor_set(v___x_1317_, 1, v___x_1316_);
return v___x_1317_;
}
else
{
if (lean_ptr_tag(v_first_1298_) == 0)
{
lean_object* v_a_1318_; lean_object* v___x_1320_; uint8_t v_isShared_1321_; uint8_t v_isSharedCheck_1331_; 
v_a_1318_ = lean_ctor_get(v_first_1298_, 0);
v_isSharedCheck_1331_ = !lean_is_exclusive(v_first_1298_);
if (v_isSharedCheck_1331_ == 0)
{
v___x_1320_ = v_first_1298_;
v_isShared_1321_ = v_isSharedCheck_1331_;
goto v_resetjp_1319_;
}
else
{
lean_inc(v_a_1318_);
lean_dec(v_first_1298_);
v___x_1320_ = lean_box(0);
v_isShared_1321_ = v_isSharedCheck_1331_;
goto v_resetjp_1319_;
}
v_resetjp_1319_:
{
lean_object* v___x_1322_; lean_object* v___x_1323_; lean_object* v___x_1325_; 
v___x_1322_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_1322_, 0, v_machine_1308_);
lean_ctor_set(v___x_1322_, 1, v_stage_1300_);
lean_ctor_set(v___x_1322_, 2, v_timer_1301_);
lean_ctor_set(v___x_1322_, 3, v_inputWanted_1302_);
lean_ctor_set(v___x_1322_, 4, v_pendingHead_1304_);
lean_ctor_set(v___x_1322_, 5, v_dateSecond_1306_);
lean_ctor_set_uint8(v___x_1322_, sizeof(void*)*6, v___x_1309_);
lean_ctor_set_uint8(v___x_1322_, sizeof(void*)*6 + 1, v_writes_1307_);
lean_ctor_set_uint8(v___x_1322_, sizeof(void*)*6 + 2, v_requestEnded_1305_);
v___x_1323_ = lean_box(52);
if (v_isShared_1321_ == 0)
{
lean_ctor_set_tag(v___x_1320_, 11);
v___x_1325_ = v___x_1320_;
goto v_reusejp_1324_;
}
else
{
lean_object* v_reuseFailAlloc_1330_; 
v_reuseFailAlloc_1330_ = lean_alloc_ctor(11, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1330_, 0, v_a_1318_);
v___x_1325_ = v_reuseFailAlloc_1330_;
goto v_reusejp_1324_;
}
v_reusejp_1324_:
{
lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; 
v___x_1326_ = lean_unsigned_to_nat(1u);
v___x_1327_ = lean_mk_empty_array_with_capacity(v___x_1326_);
v___x_1328_ = lean_array_push(v___x_1327_, v___x_1325_);
v___x_1329_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_abortWith(v___x_1322_, v___x_1323_, v___x_1328_);
return v___x_1329_;
}
}
}
else
{
lean_object* v_a_1332_; 
v_a_1332_ = lean_ctor_get(v_first_1298_, 0);
lean_inc(v_a_1332_);
lean_dec_ref_known(v_first_1298_, 1);
if (!lean_is_scalar(v_a_1332_))
{
lean_object* v_val_1336_; 
v_val_1336_ = lean_ctor_get(v_a_1332_, 0);
lean_inc(v_val_1336_);
lean_dec_ref_known(v_a_1332_, 1);
if (!lean_is_scalar(v_val_1336_))
{
lean_object* v_val_1369_; lean_object* v___x_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; lean_object* v___x_1374_; uint8_t v___x_1375_; 
v_val_1369_ = lean_ctor_get(v_val_1336_, 0);
lean_inc(v_val_1369_);
lean_dec_ref_known(v_val_1336_, 1);
v___x_1370_ = lean_unsigned_to_nat(1u);
v___x_1371_ = lean_mk_empty_array_with_capacity(v___x_1370_);
v___x_1372_ = lean_array_push(v___x_1371_, v_val_1369_);
v___x_1373_ = lean_array_get_size(v___x_1372_);
v___x_1374_ = lean_unsigned_to_nat(0u);
v___x_1375_ = lean_nat_dec_eq(v___x_1373_, v___x_1374_);
if (v___x_1375_ == 0)
{
lean_object* v_writer_1376_; lean_object* v_reader_1377_; lean_object* v_config_1378_; lean_object* v_request_1379_; lean_object* v_response_1380_; lean_object* v_events_1381_; lean_object* v_error_1382_; lean_object* v_date_1383_; uint8_t v_keepAlive_1384_; uint8_t v_pullBodyStalled_1385_; lean_object* v___x_1387_; uint8_t v_isShared_1388_; uint8_t v_isSharedCheck_1412_; 
v_writer_1376_ = lean_ctor_get(v_machine_1308_, 1);
v_reader_1377_ = lean_ctor_get(v_machine_1308_, 0);
v_config_1378_ = lean_ctor_get(v_machine_1308_, 2);
v_request_1379_ = lean_ctor_get(v_machine_1308_, 3);
v_response_1380_ = lean_ctor_get(v_machine_1308_, 4);
v_events_1381_ = lean_ctor_get(v_machine_1308_, 5);
v_error_1382_ = lean_ctor_get(v_machine_1308_, 6);
v_date_1383_ = lean_ctor_get(v_machine_1308_, 7);
v_keepAlive_1384_ = lean_ctor_get_uint8(v_machine_1308_, sizeof(void*)*8);
v_pullBodyStalled_1385_ = lean_ctor_get_uint8(v_machine_1308_, sizeof(void*)*8 + 1);
v_isSharedCheck_1412_ = !lean_is_exclusive(v_machine_1308_);
if (v_isSharedCheck_1412_ == 0)
{
v___x_1387_ = v_machine_1308_;
v_isShared_1388_ = v_isSharedCheck_1412_;
goto v_resetjp_1386_;
}
else
{
lean_inc(v_date_1383_);
lean_inc(v_error_1382_);
lean_inc(v_events_1381_);
lean_inc(v_response_1380_);
lean_inc(v_request_1379_);
lean_inc(v_config_1378_);
lean_inc(v_writer_1376_);
lean_inc(v_reader_1377_);
lean_dec(v_machine_1308_);
v___x_1387_ = lean_box(0);
v_isShared_1388_ = v_isSharedCheck_1412_;
goto v_resetjp_1386_;
}
v_resetjp_1386_:
{
lean_object* v_state_1389_; lean_object* v_framing_1390_; lean_object* v_userData_1391_; lean_object* v_userDataBytes_1392_; uint8_t v_userClosedBody_1393_; lean_object* v_outputData_1394_; lean_object* v___x_1396_; uint8_t v_isShared_1397_; uint8_t v_isSharedCheck_1411_; 
v_state_1389_ = lean_ctor_get(v_writer_1376_, 0);
v_framing_1390_ = lean_ctor_get(v_writer_1376_, 1);
v_userData_1391_ = lean_ctor_get(v_writer_1376_, 2);
v_userDataBytes_1392_ = lean_ctor_get(v_writer_1376_, 3);
v_userClosedBody_1393_ = lean_ctor_get_uint8(v_writer_1376_, sizeof(void*)*5);
v_outputData_1394_ = lean_ctor_get(v_writer_1376_, 4);
v_isSharedCheck_1411_ = !lean_is_exclusive(v_writer_1376_);
if (v_isSharedCheck_1411_ == 0)
{
v___x_1396_ = v_writer_1376_;
v_isShared_1397_ = v_isSharedCheck_1411_;
goto v_resetjp_1395_;
}
else
{
lean_inc(v_outputData_1394_);
lean_inc(v_userDataBytes_1392_);
lean_inc(v_userData_1391_);
lean_inc(v_framing_1390_);
lean_inc(v_state_1389_);
lean_dec(v_writer_1376_);
v___x_1396_ = lean_box(0);
v_isShared_1397_ = v_isSharedCheck_1411_;
goto v_resetjp_1395_;
}
v_resetjp_1395_:
{
lean_object* v___x_1398_; lean_object* v___y_1400_; uint8_t v___x_1407_; 
v___x_1398_ = l_Array_append___redArg(v_userData_1391_, v___x_1372_);
v___x_1407_ = lean_nat_dec_lt(v___x_1374_, v___x_1373_);
if (v___x_1407_ == 0)
{
lean_dec_ref(v___x_1372_);
v___y_1400_ = v_userDataBytes_1392_;
goto v___jp_1399_;
}
else
{
size_t v___x_1408_; size_t v___x_1409_; lean_object* v___x_1410_; 
v___x_1408_ = ((size_t)0ULL);
v___x_1409_ = lean_usize_of_nat(v___x_1373_);
v___x_1410_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond_spec__0(v___x_1372_, v___x_1408_, v___x_1409_, v_userDataBytes_1392_);
lean_dec_ref(v___x_1372_);
v___y_1400_ = v___x_1410_;
goto v___jp_1399_;
}
v___jp_1399_:
{
lean_object* v___x_1402_; 
if (v_isShared_1397_ == 0)
{
lean_ctor_set(v___x_1396_, 3, v___y_1400_);
lean_ctor_set(v___x_1396_, 2, v___x_1398_);
v___x_1402_ = v___x_1396_;
goto v_reusejp_1401_;
}
else
{
lean_object* v_reuseFailAlloc_1406_; 
v_reuseFailAlloc_1406_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1406_, 0, v_state_1389_);
lean_ctor_set(v_reuseFailAlloc_1406_, 1, v_framing_1390_);
lean_ctor_set(v_reuseFailAlloc_1406_, 2, v___x_1398_);
lean_ctor_set(v_reuseFailAlloc_1406_, 3, v___y_1400_);
lean_ctor_set(v_reuseFailAlloc_1406_, 4, v_outputData_1394_);
lean_ctor_set_uint8(v_reuseFailAlloc_1406_, sizeof(void*)*5, v_userClosedBody_1393_);
v___x_1402_ = v_reuseFailAlloc_1406_;
goto v_reusejp_1401_;
}
v_reusejp_1401_:
{
lean_object* v___x_1404_; 
if (v_isShared_1388_ == 0)
{
lean_ctor_set(v___x_1387_, 1, v___x_1402_);
v___x_1404_ = v___x_1387_;
goto v_reusejp_1403_;
}
else
{
lean_object* v_reuseFailAlloc_1405_; 
v_reuseFailAlloc_1405_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v_reuseFailAlloc_1405_, 0, v_reader_1377_);
lean_ctor_set(v_reuseFailAlloc_1405_, 1, v___x_1402_);
lean_ctor_set(v_reuseFailAlloc_1405_, 2, v_config_1378_);
lean_ctor_set(v_reuseFailAlloc_1405_, 3, v_request_1379_);
lean_ctor_set(v_reuseFailAlloc_1405_, 4, v_response_1380_);
lean_ctor_set(v_reuseFailAlloc_1405_, 5, v_events_1381_);
lean_ctor_set(v_reuseFailAlloc_1405_, 6, v_error_1382_);
lean_ctor_set(v_reuseFailAlloc_1405_, 7, v_date_1383_);
lean_ctor_set_uint8(v_reuseFailAlloc_1405_, sizeof(void*)*8, v_keepAlive_1384_);
lean_ctor_set_uint8(v_reuseFailAlloc_1405_, sizeof(void*)*8 + 1, v_pullBodyStalled_1385_);
v___x_1404_ = v_reuseFailAlloc_1405_;
goto v_reusejp_1403_;
}
v_reusejp_1403_:
{
v___y_1311_ = v___x_1404_;
goto v___jp_1310_;
}
}
}
}
}
}
else
{
lean_dec_ref(v___x_1372_);
v___y_1311_ = v_machine_1308_;
goto v___jp_1310_;
}
}
else
{
lean_object* v_writer_1337_; lean_object* v_reader_1338_; lean_object* v_config_1339_; lean_object* v_request_1340_; lean_object* v_response_1341_; lean_object* v_events_1342_; lean_object* v_error_1343_; lean_object* v_date_1344_; uint8_t v_keepAlive_1345_; uint8_t v_pullBodyStalled_1346_; lean_object* v___x_1348_; uint8_t v_isShared_1349_; uint8_t v_isSharedCheck_1368_; 
v_writer_1337_ = lean_ctor_get(v_machine_1308_, 1);
v_reader_1338_ = lean_ctor_get(v_machine_1308_, 0);
v_config_1339_ = lean_ctor_get(v_machine_1308_, 2);
v_request_1340_ = lean_ctor_get(v_machine_1308_, 3);
v_response_1341_ = lean_ctor_get(v_machine_1308_, 4);
v_events_1342_ = lean_ctor_get(v_machine_1308_, 5);
v_error_1343_ = lean_ctor_get(v_machine_1308_, 6);
v_date_1344_ = lean_ctor_get(v_machine_1308_, 7);
v_keepAlive_1345_ = lean_ctor_get_uint8(v_machine_1308_, sizeof(void*)*8);
v_pullBodyStalled_1346_ = lean_ctor_get_uint8(v_machine_1308_, sizeof(void*)*8 + 1);
v_isSharedCheck_1368_ = !lean_is_exclusive(v_machine_1308_);
if (v_isSharedCheck_1368_ == 0)
{
v___x_1348_ = v_machine_1308_;
v_isShared_1349_ = v_isSharedCheck_1368_;
goto v_resetjp_1347_;
}
else
{
lean_inc(v_date_1344_);
lean_inc(v_error_1343_);
lean_inc(v_events_1342_);
lean_inc(v_response_1341_);
lean_inc(v_request_1340_);
lean_inc(v_config_1339_);
lean_inc(v_writer_1337_);
lean_inc(v_reader_1338_);
lean_dec(v_machine_1308_);
v___x_1348_ = lean_box(0);
v_isShared_1349_ = v_isSharedCheck_1368_;
goto v_resetjp_1347_;
}
v_resetjp_1347_:
{
lean_object* v_state_1350_; lean_object* v_framing_1351_; lean_object* v_userData_1352_; lean_object* v_userDataBytes_1353_; lean_object* v_outputData_1354_; lean_object* v___x_1356_; uint8_t v_isShared_1357_; uint8_t v_isSharedCheck_1367_; 
v_state_1350_ = lean_ctor_get(v_writer_1337_, 0);
v_framing_1351_ = lean_ctor_get(v_writer_1337_, 1);
v_userData_1352_ = lean_ctor_get(v_writer_1337_, 2);
v_userDataBytes_1353_ = lean_ctor_get(v_writer_1337_, 3);
v_outputData_1354_ = lean_ctor_get(v_writer_1337_, 4);
v_isSharedCheck_1367_ = !lean_is_exclusive(v_writer_1337_);
if (v_isSharedCheck_1367_ == 0)
{
v___x_1356_ = v_writer_1337_;
v_isShared_1357_ = v_isSharedCheck_1367_;
goto v_resetjp_1355_;
}
else
{
lean_inc(v_outputData_1354_);
lean_inc(v_userDataBytes_1353_);
lean_inc(v_userData_1352_);
lean_inc(v_framing_1351_);
lean_inc(v_state_1350_);
lean_dec(v_writer_1337_);
v___x_1356_ = lean_box(0);
v_isShared_1357_ = v_isSharedCheck_1367_;
goto v_resetjp_1355_;
}
v_resetjp_1355_:
{
lean_object* v___x_1359_; 
if (v_isShared_1357_ == 0)
{
v___x_1359_ = v___x_1356_;
goto v_reusejp_1358_;
}
else
{
lean_object* v_reuseFailAlloc_1366_; 
v_reuseFailAlloc_1366_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1366_, 0, v_state_1350_);
lean_ctor_set(v_reuseFailAlloc_1366_, 1, v_framing_1351_);
lean_ctor_set(v_reuseFailAlloc_1366_, 2, v_userData_1352_);
lean_ctor_set(v_reuseFailAlloc_1366_, 3, v_userDataBytes_1353_);
lean_ctor_set(v_reuseFailAlloc_1366_, 4, v_outputData_1354_);
v___x_1359_ = v_reuseFailAlloc_1366_;
goto v_reusejp_1358_;
}
v_reusejp_1358_:
{
lean_object* v___x_1361_; 
lean_ctor_set_uint8(v___x_1359_, sizeof(void*)*5, v_writes_1307_);
if (v_isShared_1349_ == 0)
{
lean_ctor_set(v___x_1348_, 1, v___x_1359_);
v___x_1361_ = v___x_1348_;
goto v_reusejp_1360_;
}
else
{
lean_object* v_reuseFailAlloc_1365_; 
v_reuseFailAlloc_1365_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v_reuseFailAlloc_1365_, 0, v_reader_1338_);
lean_ctor_set(v_reuseFailAlloc_1365_, 1, v___x_1359_);
lean_ctor_set(v_reuseFailAlloc_1365_, 2, v_config_1339_);
lean_ctor_set(v_reuseFailAlloc_1365_, 3, v_request_1340_);
lean_ctor_set(v_reuseFailAlloc_1365_, 4, v_response_1341_);
lean_ctor_set(v_reuseFailAlloc_1365_, 5, v_events_1342_);
lean_ctor_set(v_reuseFailAlloc_1365_, 6, v_error_1343_);
lean_ctor_set(v_reuseFailAlloc_1365_, 7, v_date_1344_);
lean_ctor_set_uint8(v_reuseFailAlloc_1365_, sizeof(void*)*8, v_keepAlive_1345_);
lean_ctor_set_uint8(v_reuseFailAlloc_1365_, sizeof(void*)*8 + 1, v_pullBodyStalled_1346_);
v___x_1361_ = v_reuseFailAlloc_1365_;
goto v_reusejp_1360_;
}
v_reusejp_1360_:
{
lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; 
v___x_1362_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_1362_, 0, v___x_1361_);
lean_ctor_set(v___x_1362_, 1, v_stage_1300_);
lean_ctor_set(v___x_1362_, 2, v_timer_1301_);
lean_ctor_set(v___x_1362_, 3, v_inputWanted_1302_);
lean_ctor_set(v___x_1362_, 4, v_pendingHead_1304_);
lean_ctor_set(v___x_1362_, 5, v_dateSecond_1306_);
lean_ctor_set_uint8(v___x_1362_, sizeof(void*)*6, v___x_1309_);
lean_ctor_set_uint8(v___x_1362_, sizeof(void*)*6 + 1, v_responseBody_1303_);
lean_ctor_set_uint8(v___x_1362_, sizeof(void*)*6 + 2, v_requestEnded_1305_);
v___x_1363_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond___closed__0));
v___x_1364_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1364_, 0, v___x_1362_);
lean_ctor_set(v___x_1364_, 1, v___x_1363_);
return v___x_1364_;
}
}
}
}
}
}
else
{
lean_object* v___x_1333_; lean_object* v___x_1334_; lean_object* v___x_1335_; 
v___x_1333_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_1333_, 0, v_machine_1308_);
lean_ctor_set(v___x_1333_, 1, v_stage_1300_);
lean_ctor_set(v___x_1333_, 2, v_timer_1301_);
lean_ctor_set(v___x_1333_, 3, v_inputWanted_1302_);
lean_ctor_set(v___x_1333_, 4, v_pendingHead_1304_);
lean_ctor_set(v___x_1333_, 5, v_dateSecond_1306_);
lean_ctor_set_uint8(v___x_1333_, sizeof(void*)*6, v___x_1309_);
lean_ctor_set_uint8(v___x_1333_, sizeof(void*)*6 + 1, v_writes_1307_);
lean_ctor_set_uint8(v___x_1333_, sizeof(void*)*6 + 2, v_requestEnded_1305_);
v___x_1334_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1335_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1335_, 0, v___x_1333_);
lean_ctor_set(v___x_1335_, 1, v___x_1334_);
return v___x_1335_;
}
}
}
v___jp_1310_:
{
lean_object* v___x_1312_; lean_object* v___x_1313_; lean_object* v___x_1314_; 
v___x_1312_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_1312_, 0, v___y_1311_);
lean_ctor_set(v___x_1312_, 1, v_stage_1300_);
lean_ctor_set(v___x_1312_, 2, v_timer_1301_);
lean_ctor_set(v___x_1312_, 3, v_inputWanted_1302_);
lean_ctor_set(v___x_1312_, 4, v_pendingHead_1304_);
lean_ctor_set(v___x_1312_, 5, v_dateSecond_1306_);
lean_ctor_set_uint8(v___x_1312_, sizeof(void*)*6, v___x_1309_);
lean_ctor_set_uint8(v___x_1312_, sizeof(void*)*6 + 1, v_writes_1307_);
lean_ctor_set_uint8(v___x_1312_, sizeof(void*)*6 + 2, v_requestEnded_1305_);
v___x_1313_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1314_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1314_, 0, v___x_1312_);
lean_ctor_set(v___x_1314_, 1, v___x_1313_);
return v___x_1314_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_apply(lean_object* v_cfg_1417_, lean_object* v_s_1418_, lean_object* v_now_1419_, lean_object* v_x_1420_){
_start:
{
lean_object* v_err_1422_; 
switch(lean_obj_tag(v_x_1420_))
{
case 0:
{
goto v___jp_1429_;
}
case 1:
{
lean_object* v_data_1435_; 
v_data_1435_ = lean_ctor_get(v_x_1420_, 0);
lean_inc(v_data_1435_);
lean_dec_ref_known(v_x_1420_, 1);
if (!lean_is_scalar(v_data_1435_))
{
lean_object* v_val_1489_; lean_object* v_machine_1490_; lean_object* v_stage_1491_; lean_object* v_timer_1492_; lean_object* v_inputWanted_1493_; uint8_t v_handlerRunning_1494_; uint8_t v_responseBody_1495_; lean_object* v_pendingHead_1496_; uint8_t v_requestEnded_1497_; lean_object* v_dateSecond_1498_; lean_object* v___x_1500_; uint8_t v_isShared_1501_; uint8_t v_isSharedCheck_1592_; 
v_val_1489_ = lean_ctor_get(v_data_1435_, 0);
lean_inc(v_val_1489_);
lean_dec_ref_known(v_data_1435_, 1);
v_machine_1490_ = lean_ctor_get(v_s_1418_, 0);
v_stage_1491_ = lean_ctor_get(v_s_1418_, 1);
v_timer_1492_ = lean_ctor_get(v_s_1418_, 2);
v_inputWanted_1493_ = lean_ctor_get(v_s_1418_, 3);
v_handlerRunning_1494_ = lean_ctor_get_uint8(v_s_1418_, sizeof(void*)*6);
v_responseBody_1495_ = lean_ctor_get_uint8(v_s_1418_, sizeof(void*)*6 + 1);
v_pendingHead_1496_ = lean_ctor_get(v_s_1418_, 4);
v_requestEnded_1497_ = lean_ctor_get_uint8(v_s_1418_, sizeof(void*)*6 + 2);
v_dateSecond_1498_ = lean_ctor_get(v_s_1418_, 5);
v_isSharedCheck_1592_ = !lean_is_exclusive(v_s_1418_);
if (v_isSharedCheck_1592_ == 0)
{
v___x_1500_ = v_s_1418_;
v_isShared_1501_ = v_isSharedCheck_1592_;
goto v_resetjp_1499_;
}
else
{
lean_inc(v_dateSecond_1498_);
lean_inc(v_pendingHead_1496_);
lean_inc(v_inputWanted_1493_);
lean_inc(v_timer_1492_);
lean_inc(v_stage_1491_);
lean_inc(v_machine_1490_);
lean_dec(v_s_1418_);
v___x_1500_ = lean_box(0);
v_isShared_1501_ = v_isSharedCheck_1592_;
goto v_resetjp_1499_;
}
v_resetjp_1499_:
{
lean_object* v___y_1503_; lean_object* v___y_1504_; uint8_t v___y_1511_; lean_object* v___y_1512_; lean_object* v___y_1513_; lean_object* v_maxHeaderBytes_1514_; lean_object* v_maxStartLineLength_1515_; lean_object* v_maxChunkLineLength_1516_; lean_object* v___y_1517_; lean_object* v___y_1518_; lean_object* v___y_1519_; lean_object* v___y_1520_; lean_object* v___y_1521_; uint8_t v___y_1522_; lean_object* v___y_1523_; lean_object* v___y_1524_; lean_object* v___y_1525_; lean_object* v___y_1526_; lean_object* v___y_1527_; uint8_t v___y_1528_; lean_object* v___y_1529_; lean_object* v___y_1530_; lean_object* v___y_1531_; lean_object* v___y_1547_; 
if (lean_obj_tag(v_timer_1492_) == 0)
{
lean_object* v___x_1591_; 
v___x_1591_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_headerDeadline(v_cfg_1417_, v_now_1419_);
v___y_1547_ = v___x_1591_;
goto v___jp_1546_;
}
else
{
v___y_1547_ = v_timer_1492_;
goto v___jp_1546_;
}
v___jp_1502_:
{
lean_object* v___x_1506_; 
if (v_isShared_1501_ == 0)
{
lean_ctor_set(v___x_1500_, 2, v___y_1503_);
lean_ctor_set(v___x_1500_, 0, v___y_1504_);
v___x_1506_ = v___x_1500_;
goto v_reusejp_1505_;
}
else
{
lean_object* v_reuseFailAlloc_1509_; 
v_reuseFailAlloc_1509_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1509_, 0, v___y_1504_);
lean_ctor_set(v_reuseFailAlloc_1509_, 1, v_stage_1491_);
lean_ctor_set(v_reuseFailAlloc_1509_, 2, v___y_1503_);
lean_ctor_set(v_reuseFailAlloc_1509_, 3, v_inputWanted_1493_);
lean_ctor_set(v_reuseFailAlloc_1509_, 4, v_pendingHead_1496_);
lean_ctor_set(v_reuseFailAlloc_1509_, 5, v_dateSecond_1498_);
lean_ctor_set_uint8(v_reuseFailAlloc_1509_, sizeof(void*)*6, v_handlerRunning_1494_);
lean_ctor_set_uint8(v_reuseFailAlloc_1509_, sizeof(void*)*6 + 1, v_responseBody_1495_);
lean_ctor_set_uint8(v_reuseFailAlloc_1509_, sizeof(void*)*6 + 2, v_requestEnded_1497_);
v___x_1506_ = v_reuseFailAlloc_1509_;
goto v_reusejp_1505_;
}
v_reusejp_1505_:
{
lean_object* v___x_1507_; lean_object* v___x_1508_; 
v___x_1507_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1508_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1508_, 0, v___x_1506_);
lean_ctor_set(v___x_1508_, 1, v___x_1507_);
return v___x_1508_;
}
}
v___jp_1510_:
{
lean_object* v_array_1532_; lean_object* v_idx_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; uint8_t v___x_1539_; 
v_array_1532_ = lean_ctor_get(v___y_1517_, 0);
v_idx_1533_ = lean_ctor_get(v___y_1517_, 1);
v___x_1534_ = lean_nat_add(v___y_1531_, v_maxHeaderBytes_1514_);
lean_dec(v_maxHeaderBytes_1514_);
lean_dec(v___y_1531_);
v___x_1535_ = lean_nat_add(v___x_1534_, v_maxStartLineLength_1515_);
lean_dec(v_maxStartLineLength_1515_);
lean_dec(v___x_1534_);
v___x_1536_ = lean_nat_add(v___x_1535_, v_maxChunkLineLength_1516_);
lean_dec(v_maxChunkLineLength_1516_);
lean_dec(v___x_1535_);
v___x_1537_ = lean_byte_array_size(v_array_1532_);
v___x_1538_ = lean_nat_sub(v___x_1537_, v_idx_1533_);
v___x_1539_ = lean_nat_dec_lt(v___x_1536_, v___x_1538_);
lean_dec(v___x_1538_);
lean_dec(v___x_1536_);
if (v___x_1539_ == 0)
{
lean_dec_ref(v___y_1530_);
lean_dec_ref(v___y_1529_);
lean_dec(v___y_1527_);
lean_dec_ref(v___y_1526_);
lean_dec_ref(v___y_1525_);
lean_dec(v___y_1524_);
lean_dec_ref(v___y_1523_);
lean_dec(v___y_1520_);
lean_dec_ref(v___y_1519_);
lean_dec_ref(v___y_1517_);
lean_dec_ref(v___y_1513_);
lean_dec(v___y_1512_);
v___y_1503_ = v___y_1518_;
v___y_1504_ = v___y_1521_;
goto v___jp_1502_;
}
else
{
lean_object* v___x_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; lean_object* v___x_1544_; lean_object* v___x_1545_; 
lean_dec_ref(v___y_1521_);
v___x_1540_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_apply___closed__0));
v___x_1541_ = lean_array_push(v___y_1519_, v___x_1540_);
v___x_1542_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_apply___closed__1));
v___x_1543_ = lean_box(6);
v___x_1544_ = lean_alloc_ctor(0, 7, 2);
lean_ctor_set(v___x_1544_, 0, v___x_1543_);
lean_ctor_set(v___x_1544_, 1, v___y_1517_);
lean_ctor_set(v___x_1544_, 2, v___y_1512_);
lean_ctor_set(v___x_1544_, 3, v___y_1527_);
lean_ctor_set(v___x_1544_, 4, v___y_1520_);
lean_ctor_set(v___x_1544_, 5, v___y_1525_);
lean_ctor_set(v___x_1544_, 6, v___y_1526_);
lean_ctor_set_uint8(v___x_1544_, sizeof(void*)*7, v___y_1522_);
lean_ctor_set_uint8(v___x_1544_, sizeof(void*)*7 + 1, v___y_1528_);
v___x_1545_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_1545_, 0, v___x_1544_);
lean_ctor_set(v___x_1545_, 1, v___y_1523_);
lean_ctor_set(v___x_1545_, 2, v___y_1513_);
lean_ctor_set(v___x_1545_, 3, v___y_1529_);
lean_ctor_set(v___x_1545_, 4, v___y_1530_);
lean_ctor_set(v___x_1545_, 5, v___x_1541_);
lean_ctor_set(v___x_1545_, 6, v___x_1542_);
lean_ctor_set(v___x_1545_, 7, v___y_1524_);
lean_ctor_set_uint8(v___x_1545_, sizeof(void*)*8, v___y_1511_);
lean_ctor_set_uint8(v___x_1545_, sizeof(void*)*8 + 1, v___y_1511_);
v___y_1503_ = v___y_1518_;
v___y_1504_ = v___x_1545_;
goto v___jp_1502_;
}
}
v___jp_1546_:
{
lean_object* v_reader_1548_; lean_object* v_state_1549_; 
v_reader_1548_ = lean_ctor_get(v_machine_1490_, 0);
lean_inc_ref(v_reader_1548_);
v_state_1549_ = lean_ctor_get(v_reader_1548_, 0);
lean_inc(v_state_1549_);
if (lean_obj_tag(v_state_1549_) == 6)
{
lean_dec_ref(v_reader_1548_);
lean_dec(v_val_1489_);
v___y_1503_ = v___y_1547_;
v___y_1504_ = v_machine_1490_;
goto v___jp_1502_;
}
else
{
lean_object* v_error_1550_; 
v_error_1550_ = lean_ctor_get(v_machine_1490_, 6);
if (!lean_is_scalar(v_error_1550_))
{
lean_dec(v_state_1549_);
lean_dec_ref(v_reader_1548_);
lean_dec(v_val_1489_);
v___y_1503_ = v___y_1547_;
v___y_1504_ = v_machine_1490_;
goto v___jp_1502_;
}
else
{
lean_object* v_config_1551_; lean_object* v_writer_1552_; lean_object* v_request_1553_; lean_object* v_response_1554_; lean_object* v_events_1555_; lean_object* v_date_1556_; uint8_t v_keepAlive_1557_; lean_object* v___x_1559_; uint8_t v_isShared_1560_; uint8_t v_isSharedCheck_1588_; 
lean_inc(v_error_1550_);
v_config_1551_ = lean_ctor_get(v_machine_1490_, 2);
v_writer_1552_ = lean_ctor_get(v_machine_1490_, 1);
v_request_1553_ = lean_ctor_get(v_machine_1490_, 3);
v_response_1554_ = lean_ctor_get(v_machine_1490_, 4);
v_events_1555_ = lean_ctor_get(v_machine_1490_, 5);
v_date_1556_ = lean_ctor_get(v_machine_1490_, 7);
v_keepAlive_1557_ = lean_ctor_get_uint8(v_machine_1490_, sizeof(void*)*8);
v_isSharedCheck_1588_ = !lean_is_exclusive(v_machine_1490_);
if (v_isSharedCheck_1588_ == 0)
{
lean_object* v_unused_1589_; lean_object* v_unused_1590_; 
v_unused_1589_ = lean_ctor_get(v_machine_1490_, 6);
lean_dec(v_unused_1589_);
v_unused_1590_ = lean_ctor_get(v_machine_1490_, 0);
lean_dec(v_unused_1590_);
v___x_1559_ = v_machine_1490_;
v_isShared_1560_ = v_isSharedCheck_1588_;
goto v_resetjp_1558_;
}
else
{
lean_inc(v_date_1556_);
lean_inc(v_events_1555_);
lean_inc(v_response_1554_);
lean_inc(v_request_1553_);
lean_inc(v_config_1551_);
lean_inc(v_writer_1552_);
lean_dec(v_machine_1490_);
v___x_1559_ = lean_box(0);
v_isShared_1560_ = v_isSharedCheck_1588_;
goto v_resetjp_1558_;
}
v_resetjp_1558_:
{
lean_object* v_input_1561_; lean_object* v_messageCount_1562_; lean_object* v_bodyBytesRead_1563_; lean_object* v_headerBytesRead_1564_; uint8_t v_peerClosed_1565_; lean_object* v_trailers_1566_; uint8_t v_inputStopped_1567_; lean_object* v_lineScan_1568_; lean_object* v___x_1570_; uint8_t v_isShared_1571_; uint8_t v_isSharedCheck_1586_; 
v_input_1561_ = lean_ctor_get(v_reader_1548_, 1);
v_messageCount_1562_ = lean_ctor_get(v_reader_1548_, 2);
v_bodyBytesRead_1563_ = lean_ctor_get(v_reader_1548_, 3);
v_headerBytesRead_1564_ = lean_ctor_get(v_reader_1548_, 4);
v_peerClosed_1565_ = lean_ctor_get_uint8(v_reader_1548_, sizeof(void*)*7);
v_trailers_1566_ = lean_ctor_get(v_reader_1548_, 5);
v_inputStopped_1567_ = lean_ctor_get_uint8(v_reader_1548_, sizeof(void*)*7 + 1);
v_lineScan_1568_ = lean_ctor_get(v_reader_1548_, 6);
v_isSharedCheck_1586_ = !lean_is_exclusive(v_reader_1548_);
if (v_isSharedCheck_1586_ == 0)
{
lean_object* v_unused_1587_; 
v_unused_1587_ = lean_ctor_get(v_reader_1548_, 0);
lean_dec(v_unused_1587_);
v___x_1570_ = v_reader_1548_;
v_isShared_1571_ = v_isSharedCheck_1586_;
goto v_resetjp_1569_;
}
else
{
lean_inc(v_lineScan_1568_);
lean_inc(v_trailers_1566_);
lean_inc(v_headerBytesRead_1564_);
lean_inc(v_bodyBytesRead_1563_);
lean_inc(v_messageCount_1562_);
lean_inc(v_input_1561_);
lean_dec(v_reader_1548_);
v___x_1570_ = lean_box(0);
v_isShared_1571_ = v_isSharedCheck_1586_;
goto v_resetjp_1569_;
}
v_resetjp_1569_:
{
lean_object* v_maxHeaderBytes_1572_; lean_object* v_maxStartLineLength_1573_; lean_object* v_maxChunkLineLength_1574_; lean_object* v_maxBodySize_1575_; lean_object* v_maxBufferedBodyBytes_1576_; uint8_t v___x_1577_; lean_object* v___x_1578_; lean_object* v___x_1580_; 
v_maxHeaderBytes_1572_ = lean_ctor_get(v_config_1551_, 2);
lean_inc(v_maxHeaderBytes_1572_);
v_maxStartLineLength_1573_ = lean_ctor_get(v_config_1551_, 5);
lean_inc(v_maxStartLineLength_1573_);
v_maxChunkLineLength_1574_ = lean_ctor_get(v_config_1551_, 15);
lean_inc(v_maxChunkLineLength_1574_);
v_maxBodySize_1575_ = lean_ctor_get(v_config_1551_, 17);
v_maxBufferedBodyBytes_1576_ = lean_ctor_get(v_config_1551_, 18);
v___x_1577_ = 0;
v___x_1578_ = l_Std_Http_Protocol_H1_Input_append(v_input_1561_, v_val_1489_);
lean_inc_ref(v_lineScan_1568_);
lean_inc_ref(v_trailers_1566_);
lean_inc(v_headerBytesRead_1564_);
lean_inc(v_bodyBytesRead_1563_);
lean_inc(v_messageCount_1562_);
lean_inc_ref(v___x_1578_);
if (v_isShared_1571_ == 0)
{
lean_ctor_set(v___x_1570_, 1, v___x_1578_);
v___x_1580_ = v___x_1570_;
goto v_reusejp_1579_;
}
else
{
lean_object* v_reuseFailAlloc_1585_; 
v_reuseFailAlloc_1585_ = lean_alloc_ctor(0, 7, 2);
lean_ctor_set(v_reuseFailAlloc_1585_, 0, v_state_1549_);
lean_ctor_set(v_reuseFailAlloc_1585_, 1, v___x_1578_);
lean_ctor_set(v_reuseFailAlloc_1585_, 2, v_messageCount_1562_);
lean_ctor_set(v_reuseFailAlloc_1585_, 3, v_bodyBytesRead_1563_);
lean_ctor_set(v_reuseFailAlloc_1585_, 4, v_headerBytesRead_1564_);
lean_ctor_set(v_reuseFailAlloc_1585_, 5, v_trailers_1566_);
lean_ctor_set(v_reuseFailAlloc_1585_, 6, v_lineScan_1568_);
lean_ctor_set_uint8(v_reuseFailAlloc_1585_, sizeof(void*)*7, v_peerClosed_1565_);
lean_ctor_set_uint8(v_reuseFailAlloc_1585_, sizeof(void*)*7 + 1, v_inputStopped_1567_);
v___x_1580_ = v_reuseFailAlloc_1585_;
goto v_reusejp_1579_;
}
v_reusejp_1579_:
{
lean_object* v_machine_1582_; 
lean_inc(v_date_1556_);
lean_inc_ref(v_events_1555_);
lean_inc_ref(v_response_1554_);
lean_inc_ref(v_request_1553_);
lean_inc_ref(v_config_1551_);
lean_inc_ref(v_writer_1552_);
if (v_isShared_1560_ == 0)
{
lean_ctor_set(v___x_1559_, 0, v___x_1580_);
v_machine_1582_ = v___x_1559_;
goto v_reusejp_1581_;
}
else
{
lean_object* v_reuseFailAlloc_1584_; 
v_reuseFailAlloc_1584_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v_reuseFailAlloc_1584_, 0, v___x_1580_);
lean_ctor_set(v_reuseFailAlloc_1584_, 1, v_writer_1552_);
lean_ctor_set(v_reuseFailAlloc_1584_, 2, v_config_1551_);
lean_ctor_set(v_reuseFailAlloc_1584_, 3, v_request_1553_);
lean_ctor_set(v_reuseFailAlloc_1584_, 4, v_response_1554_);
lean_ctor_set(v_reuseFailAlloc_1584_, 5, v_events_1555_);
lean_ctor_set(v_reuseFailAlloc_1584_, 6, v_error_1550_);
lean_ctor_set(v_reuseFailAlloc_1584_, 7, v_date_1556_);
lean_ctor_set_uint8(v_reuseFailAlloc_1584_, sizeof(void*)*8, v_keepAlive_1557_);
v_machine_1582_ = v_reuseFailAlloc_1584_;
goto v_reusejp_1581_;
}
v_reusejp_1581_:
{
lean_ctor_set_uint8(v_machine_1582_, sizeof(void*)*8 + 1, v___x_1577_);
if (!lean_is_scalar(v_maxBufferedBodyBytes_1576_))
{
lean_object* v_val_1583_; 
v_val_1583_ = lean_ctor_get(v_maxBufferedBodyBytes_1576_, 0);
lean_inc(v_val_1583_);
v___y_1511_ = v___x_1577_;
v___y_1512_ = v_messageCount_1562_;
v___y_1513_ = v_config_1551_;
v_maxHeaderBytes_1514_ = v_maxHeaderBytes_1572_;
v_maxStartLineLength_1515_ = v_maxStartLineLength_1573_;
v_maxChunkLineLength_1516_ = v_maxChunkLineLength_1574_;
v___y_1517_ = v___x_1578_;
v___y_1518_ = v___y_1547_;
v___y_1519_ = v_events_1555_;
v___y_1520_ = v_headerBytesRead_1564_;
v___y_1521_ = v_machine_1582_;
v___y_1522_ = v_peerClosed_1565_;
v___y_1523_ = v_writer_1552_;
v___y_1524_ = v_date_1556_;
v___y_1525_ = v_trailers_1566_;
v___y_1526_ = v_lineScan_1568_;
v___y_1527_ = v_bodyBytesRead_1563_;
v___y_1528_ = v_inputStopped_1567_;
v___y_1529_ = v_request_1553_;
v___y_1530_ = v_response_1554_;
v___y_1531_ = v_val_1583_;
goto v___jp_1510_;
}
else
{
lean_inc(v_maxBodySize_1575_);
v___y_1511_ = v___x_1577_;
v___y_1512_ = v_messageCount_1562_;
v___y_1513_ = v_config_1551_;
v_maxHeaderBytes_1514_ = v_maxHeaderBytes_1572_;
v_maxStartLineLength_1515_ = v_maxStartLineLength_1573_;
v_maxChunkLineLength_1516_ = v_maxChunkLineLength_1574_;
v___y_1517_ = v___x_1578_;
v___y_1518_ = v___y_1547_;
v___y_1519_ = v_events_1555_;
v___y_1520_ = v_headerBytesRead_1564_;
v___y_1521_ = v_machine_1582_;
v___y_1522_ = v_peerClosed_1565_;
v___y_1523_ = v_writer_1552_;
v___y_1524_ = v_date_1556_;
v___y_1525_ = v_trailers_1566_;
v___y_1526_ = v_lineScan_1568_;
v___y_1527_ = v_bodyBytesRead_1563_;
v___y_1528_ = v_inputStopped_1567_;
v___y_1529_ = v_request_1553_;
v___y_1530_ = v_response_1554_;
v___y_1531_ = v_maxBodySize_1575_;
goto v___jp_1510_;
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
lean_object* v_machine_1436_; lean_object* v_reader_1437_; lean_object* v_stage_1438_; lean_object* v_timer_1439_; lean_object* v_inputWanted_1440_; uint8_t v_handlerRunning_1441_; uint8_t v_responseBody_1442_; lean_object* v_pendingHead_1443_; uint8_t v_requestEnded_1444_; lean_object* v_dateSecond_1445_; lean_object* v___x_1447_; uint8_t v_isShared_1448_; uint8_t v_isSharedCheck_1487_; 
v_machine_1436_ = lean_ctor_get(v_s_1418_, 0);
lean_inc_ref(v_machine_1436_);
v_reader_1437_ = lean_ctor_get(v_machine_1436_, 0);
lean_inc_ref(v_reader_1437_);
v_stage_1438_ = lean_ctor_get(v_s_1418_, 1);
v_timer_1439_ = lean_ctor_get(v_s_1418_, 2);
v_inputWanted_1440_ = lean_ctor_get(v_s_1418_, 3);
v_handlerRunning_1441_ = lean_ctor_get_uint8(v_s_1418_, sizeof(void*)*6);
v_responseBody_1442_ = lean_ctor_get_uint8(v_s_1418_, sizeof(void*)*6 + 1);
v_pendingHead_1443_ = lean_ctor_get(v_s_1418_, 4);
v_requestEnded_1444_ = lean_ctor_get_uint8(v_s_1418_, sizeof(void*)*6 + 2);
v_dateSecond_1445_ = lean_ctor_get(v_s_1418_, 5);
v_isSharedCheck_1487_ = !lean_is_exclusive(v_s_1418_);
if (v_isSharedCheck_1487_ == 0)
{
lean_object* v_unused_1488_; 
v_unused_1488_ = lean_ctor_get(v_s_1418_, 0);
lean_dec(v_unused_1488_);
v___x_1447_ = v_s_1418_;
v_isShared_1448_ = v_isSharedCheck_1487_;
goto v_resetjp_1446_;
}
else
{
lean_inc(v_dateSecond_1445_);
lean_inc(v_pendingHead_1443_);
lean_inc(v_inputWanted_1440_);
lean_inc(v_timer_1439_);
lean_inc(v_stage_1438_);
lean_dec(v_s_1418_);
v___x_1447_ = lean_box(0);
v_isShared_1448_ = v_isSharedCheck_1487_;
goto v_resetjp_1446_;
}
v_resetjp_1446_:
{
lean_object* v_writer_1449_; lean_object* v_config_1450_; lean_object* v_request_1451_; lean_object* v_response_1452_; lean_object* v_events_1453_; lean_object* v_error_1454_; lean_object* v_date_1455_; uint8_t v_keepAlive_1456_; lean_object* v___x_1458_; uint8_t v_isShared_1459_; uint8_t v_isSharedCheck_1485_; 
v_writer_1449_ = lean_ctor_get(v_machine_1436_, 1);
v_config_1450_ = lean_ctor_get(v_machine_1436_, 2);
v_request_1451_ = lean_ctor_get(v_machine_1436_, 3);
v_response_1452_ = lean_ctor_get(v_machine_1436_, 4);
v_events_1453_ = lean_ctor_get(v_machine_1436_, 5);
v_error_1454_ = lean_ctor_get(v_machine_1436_, 6);
v_date_1455_ = lean_ctor_get(v_machine_1436_, 7);
v_keepAlive_1456_ = lean_ctor_get_uint8(v_machine_1436_, sizeof(void*)*8);
v_isSharedCheck_1485_ = !lean_is_exclusive(v_machine_1436_);
if (v_isSharedCheck_1485_ == 0)
{
lean_object* v_unused_1486_; 
v_unused_1486_ = lean_ctor_get(v_machine_1436_, 0);
lean_dec(v_unused_1486_);
v___x_1458_ = v_machine_1436_;
v_isShared_1459_ = v_isSharedCheck_1485_;
goto v_resetjp_1457_;
}
else
{
lean_inc(v_date_1455_);
lean_inc(v_error_1454_);
lean_inc(v_events_1453_);
lean_inc(v_response_1452_);
lean_inc(v_request_1451_);
lean_inc(v_config_1450_);
lean_inc(v_writer_1449_);
lean_dec(v_machine_1436_);
v___x_1458_ = lean_box(0);
v_isShared_1459_ = v_isSharedCheck_1485_;
goto v_resetjp_1457_;
}
v_resetjp_1457_:
{
lean_object* v_state_1460_; lean_object* v_input_1461_; lean_object* v_messageCount_1462_; lean_object* v_bodyBytesRead_1463_; lean_object* v_headerBytesRead_1464_; lean_object* v_trailers_1465_; uint8_t v_inputStopped_1466_; lean_object* v_lineScan_1467_; lean_object* v___x_1469_; uint8_t v_isShared_1470_; uint8_t v_isSharedCheck_1484_; 
v_state_1460_ = lean_ctor_get(v_reader_1437_, 0);
v_input_1461_ = lean_ctor_get(v_reader_1437_, 1);
v_messageCount_1462_ = lean_ctor_get(v_reader_1437_, 2);
v_bodyBytesRead_1463_ = lean_ctor_get(v_reader_1437_, 3);
v_headerBytesRead_1464_ = lean_ctor_get(v_reader_1437_, 4);
v_trailers_1465_ = lean_ctor_get(v_reader_1437_, 5);
v_inputStopped_1466_ = lean_ctor_get_uint8(v_reader_1437_, sizeof(void*)*7 + 1);
v_lineScan_1467_ = lean_ctor_get(v_reader_1437_, 6);
v_isSharedCheck_1484_ = !lean_is_exclusive(v_reader_1437_);
if (v_isSharedCheck_1484_ == 0)
{
v___x_1469_ = v_reader_1437_;
v_isShared_1470_ = v_isSharedCheck_1484_;
goto v_resetjp_1468_;
}
else
{
lean_inc(v_lineScan_1467_);
lean_inc(v_trailers_1465_);
lean_inc(v_headerBytesRead_1464_);
lean_inc(v_bodyBytesRead_1463_);
lean_inc(v_messageCount_1462_);
lean_inc(v_input_1461_);
lean_inc(v_state_1460_);
lean_dec(v_reader_1437_);
v___x_1469_ = lean_box(0);
v_isShared_1470_ = v_isSharedCheck_1484_;
goto v_resetjp_1468_;
}
v_resetjp_1468_:
{
uint8_t v___x_1471_; lean_object* v___x_1473_; 
v___x_1471_ = 1;
if (v_isShared_1470_ == 0)
{
v___x_1473_ = v___x_1469_;
goto v_reusejp_1472_;
}
else
{
lean_object* v_reuseFailAlloc_1483_; 
v_reuseFailAlloc_1483_ = lean_alloc_ctor(0, 7, 2);
lean_ctor_set(v_reuseFailAlloc_1483_, 0, v_state_1460_);
lean_ctor_set(v_reuseFailAlloc_1483_, 1, v_input_1461_);
lean_ctor_set(v_reuseFailAlloc_1483_, 2, v_messageCount_1462_);
lean_ctor_set(v_reuseFailAlloc_1483_, 3, v_bodyBytesRead_1463_);
lean_ctor_set(v_reuseFailAlloc_1483_, 4, v_headerBytesRead_1464_);
lean_ctor_set(v_reuseFailAlloc_1483_, 5, v_trailers_1465_);
lean_ctor_set(v_reuseFailAlloc_1483_, 6, v_lineScan_1467_);
lean_ctor_set_uint8(v_reuseFailAlloc_1483_, sizeof(void*)*7 + 1, v_inputStopped_1466_);
v___x_1473_ = v_reuseFailAlloc_1483_;
goto v_reusejp_1472_;
}
v_reusejp_1472_:
{
uint8_t v___x_1474_; lean_object* v___x_1476_; 
lean_ctor_set_uint8(v___x_1473_, sizeof(void*)*7, v___x_1471_);
v___x_1474_ = 0;
if (v_isShared_1459_ == 0)
{
lean_ctor_set(v___x_1458_, 0, v___x_1473_);
v___x_1476_ = v___x_1458_;
goto v_reusejp_1475_;
}
else
{
lean_object* v_reuseFailAlloc_1482_; 
v_reuseFailAlloc_1482_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v_reuseFailAlloc_1482_, 0, v___x_1473_);
lean_ctor_set(v_reuseFailAlloc_1482_, 1, v_writer_1449_);
lean_ctor_set(v_reuseFailAlloc_1482_, 2, v_config_1450_);
lean_ctor_set(v_reuseFailAlloc_1482_, 3, v_request_1451_);
lean_ctor_set(v_reuseFailAlloc_1482_, 4, v_response_1452_);
lean_ctor_set(v_reuseFailAlloc_1482_, 5, v_events_1453_);
lean_ctor_set(v_reuseFailAlloc_1482_, 6, v_error_1454_);
lean_ctor_set(v_reuseFailAlloc_1482_, 7, v_date_1455_);
lean_ctor_set_uint8(v_reuseFailAlloc_1482_, sizeof(void*)*8, v_keepAlive_1456_);
v___x_1476_ = v_reuseFailAlloc_1482_;
goto v_reusejp_1475_;
}
v_reusejp_1475_:
{
lean_object* v___x_1478_; 
lean_ctor_set_uint8(v___x_1476_, sizeof(void*)*8 + 1, v___x_1474_);
if (v_isShared_1448_ == 0)
{
lean_ctor_set(v___x_1447_, 0, v___x_1476_);
v___x_1478_ = v___x_1447_;
goto v_reusejp_1477_;
}
else
{
lean_object* v_reuseFailAlloc_1481_; 
v_reuseFailAlloc_1481_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1481_, 0, v___x_1476_);
lean_ctor_set(v_reuseFailAlloc_1481_, 1, v_stage_1438_);
lean_ctor_set(v_reuseFailAlloc_1481_, 2, v_timer_1439_);
lean_ctor_set(v_reuseFailAlloc_1481_, 3, v_inputWanted_1440_);
lean_ctor_set(v_reuseFailAlloc_1481_, 4, v_pendingHead_1443_);
lean_ctor_set(v_reuseFailAlloc_1481_, 5, v_dateSecond_1445_);
lean_ctor_set_uint8(v_reuseFailAlloc_1481_, sizeof(void*)*6, v_handlerRunning_1441_);
lean_ctor_set_uint8(v_reuseFailAlloc_1481_, sizeof(void*)*6 + 1, v_responseBody_1442_);
lean_ctor_set_uint8(v_reuseFailAlloc_1481_, sizeof(void*)*6 + 2, v_requestEnded_1444_);
v___x_1478_ = v_reuseFailAlloc_1481_;
goto v_reusejp_1477_;
}
v_reusejp_1477_:
{
lean_object* v___x_1479_; lean_object* v___x_1480_; 
v___x_1479_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1480_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1480_, 0, v___x_1478_);
lean_ctor_set(v___x_1480_, 1, v___x_1479_);
return v___x_1480_;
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
lean_object* v_head_1593_; lean_object* v_size_1594_; lean_object* v_first_1595_; lean_object* v___x_1596_; 
v_head_1593_ = lean_ctor_get(v_x_1420_, 0);
lean_inc_ref(v_head_1593_);
v_size_1594_ = lean_ctor_get(v_x_1420_, 1);
lean_inc(v_size_1594_);
v_first_1595_ = lean_ctor_get(v_x_1420_, 2);
lean_inc_ref(v_first_1595_);
lean_dec_ref_known(v_x_1420_, 3);
v___x_1596_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond(v_s_1418_, v_head_1593_, v_size_1594_, v_first_1595_);
return v___x_1596_;
}
case 4:
{
lean_object* v_err_1597_; 
v_err_1597_ = lean_ctor_get(v_x_1420_, 0);
lean_inc(v_err_1597_);
lean_dec_ref_known(v_x_1420_, 1);
v_err_1422_ = v_err_1597_;
goto v___jp_1421_;
}
case 5:
{
lean_object* v_chunk_1598_; 
v_chunk_1598_ = lean_ctor_get(v_x_1420_, 0);
lean_inc(v_chunk_1598_);
lean_dec_ref_known(v_x_1420_, 1);
if (!lean_is_scalar(v_chunk_1598_))
{
lean_object* v_val_1649_; lean_object* v_machine_1650_; lean_object* v_stage_1651_; lean_object* v_timer_1652_; lean_object* v_inputWanted_1653_; uint8_t v_handlerRunning_1654_; uint8_t v_responseBody_1655_; lean_object* v_pendingHead_1656_; uint8_t v_requestEnded_1657_; lean_object* v_dateSecond_1658_; lean_object* v___x_1660_; uint8_t v_isShared_1661_; uint8_t v_isSharedCheck_1712_; 
v_val_1649_ = lean_ctor_get(v_chunk_1598_, 0);
lean_inc(v_val_1649_);
lean_dec_ref_known(v_chunk_1598_, 1);
v_machine_1650_ = lean_ctor_get(v_s_1418_, 0);
v_stage_1651_ = lean_ctor_get(v_s_1418_, 1);
v_timer_1652_ = lean_ctor_get(v_s_1418_, 2);
v_inputWanted_1653_ = lean_ctor_get(v_s_1418_, 3);
v_handlerRunning_1654_ = lean_ctor_get_uint8(v_s_1418_, sizeof(void*)*6);
v_responseBody_1655_ = lean_ctor_get_uint8(v_s_1418_, sizeof(void*)*6 + 1);
v_pendingHead_1656_ = lean_ctor_get(v_s_1418_, 4);
v_requestEnded_1657_ = lean_ctor_get_uint8(v_s_1418_, sizeof(void*)*6 + 2);
v_dateSecond_1658_ = lean_ctor_get(v_s_1418_, 5);
v_isSharedCheck_1712_ = !lean_is_exclusive(v_s_1418_);
if (v_isSharedCheck_1712_ == 0)
{
v___x_1660_ = v_s_1418_;
v_isShared_1661_ = v_isSharedCheck_1712_;
goto v_resetjp_1659_;
}
else
{
lean_inc(v_dateSecond_1658_);
lean_inc(v_pendingHead_1656_);
lean_inc(v_inputWanted_1653_);
lean_inc(v_timer_1652_);
lean_inc(v_stage_1651_);
lean_inc(v_machine_1650_);
lean_dec(v_s_1418_);
v___x_1660_ = lean_box(0);
v_isShared_1661_ = v_isSharedCheck_1712_;
goto v_resetjp_1659_;
}
v_resetjp_1659_:
{
lean_object* v___y_1663_; lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; lean_object* v___x_1673_; uint8_t v___x_1674_; 
v___x_1669_ = lean_unsigned_to_nat(1u);
v___x_1670_ = lean_mk_empty_array_with_capacity(v___x_1669_);
v___x_1671_ = lean_array_push(v___x_1670_, v_val_1649_);
v___x_1672_ = lean_array_get_size(v___x_1671_);
v___x_1673_ = lean_unsigned_to_nat(0u);
v___x_1674_ = lean_nat_dec_eq(v___x_1672_, v___x_1673_);
if (v___x_1674_ == 0)
{
lean_object* v_writer_1675_; lean_object* v_reader_1676_; lean_object* v_config_1677_; lean_object* v_request_1678_; lean_object* v_response_1679_; lean_object* v_events_1680_; lean_object* v_error_1681_; lean_object* v_date_1682_; uint8_t v_keepAlive_1683_; uint8_t v_pullBodyStalled_1684_; lean_object* v___x_1686_; uint8_t v_isShared_1687_; uint8_t v_isSharedCheck_1711_; 
v_writer_1675_ = lean_ctor_get(v_machine_1650_, 1);
v_reader_1676_ = lean_ctor_get(v_machine_1650_, 0);
v_config_1677_ = lean_ctor_get(v_machine_1650_, 2);
v_request_1678_ = lean_ctor_get(v_machine_1650_, 3);
v_response_1679_ = lean_ctor_get(v_machine_1650_, 4);
v_events_1680_ = lean_ctor_get(v_machine_1650_, 5);
v_error_1681_ = lean_ctor_get(v_machine_1650_, 6);
v_date_1682_ = lean_ctor_get(v_machine_1650_, 7);
v_keepAlive_1683_ = lean_ctor_get_uint8(v_machine_1650_, sizeof(void*)*8);
v_pullBodyStalled_1684_ = lean_ctor_get_uint8(v_machine_1650_, sizeof(void*)*8 + 1);
v_isSharedCheck_1711_ = !lean_is_exclusive(v_machine_1650_);
if (v_isSharedCheck_1711_ == 0)
{
v___x_1686_ = v_machine_1650_;
v_isShared_1687_ = v_isSharedCheck_1711_;
goto v_resetjp_1685_;
}
else
{
lean_inc(v_date_1682_);
lean_inc(v_error_1681_);
lean_inc(v_events_1680_);
lean_inc(v_response_1679_);
lean_inc(v_request_1678_);
lean_inc(v_config_1677_);
lean_inc(v_writer_1675_);
lean_inc(v_reader_1676_);
lean_dec(v_machine_1650_);
v___x_1686_ = lean_box(0);
v_isShared_1687_ = v_isSharedCheck_1711_;
goto v_resetjp_1685_;
}
v_resetjp_1685_:
{
lean_object* v_state_1688_; lean_object* v_framing_1689_; lean_object* v_userData_1690_; lean_object* v_userDataBytes_1691_; uint8_t v_userClosedBody_1692_; lean_object* v_outputData_1693_; lean_object* v___x_1695_; uint8_t v_isShared_1696_; uint8_t v_isSharedCheck_1710_; 
v_state_1688_ = lean_ctor_get(v_writer_1675_, 0);
v_framing_1689_ = lean_ctor_get(v_writer_1675_, 1);
v_userData_1690_ = lean_ctor_get(v_writer_1675_, 2);
v_userDataBytes_1691_ = lean_ctor_get(v_writer_1675_, 3);
v_userClosedBody_1692_ = lean_ctor_get_uint8(v_writer_1675_, sizeof(void*)*5);
v_outputData_1693_ = lean_ctor_get(v_writer_1675_, 4);
v_isSharedCheck_1710_ = !lean_is_exclusive(v_writer_1675_);
if (v_isSharedCheck_1710_ == 0)
{
v___x_1695_ = v_writer_1675_;
v_isShared_1696_ = v_isSharedCheck_1710_;
goto v_resetjp_1694_;
}
else
{
lean_inc(v_outputData_1693_);
lean_inc(v_userDataBytes_1691_);
lean_inc(v_userData_1690_);
lean_inc(v_framing_1689_);
lean_inc(v_state_1688_);
lean_dec(v_writer_1675_);
v___x_1695_ = lean_box(0);
v_isShared_1696_ = v_isSharedCheck_1710_;
goto v_resetjp_1694_;
}
v_resetjp_1694_:
{
lean_object* v___x_1697_; lean_object* v___y_1699_; uint8_t v___x_1706_; 
v___x_1697_ = l_Array_append___redArg(v_userData_1690_, v___x_1671_);
v___x_1706_ = lean_nat_dec_lt(v___x_1673_, v___x_1672_);
if (v___x_1706_ == 0)
{
lean_dec_ref(v___x_1671_);
v___y_1699_ = v_userDataBytes_1691_;
goto v___jp_1698_;
}
else
{
size_t v___x_1707_; size_t v___x_1708_; lean_object* v___x_1709_; 
v___x_1707_ = ((size_t)0ULL);
v___x_1708_ = lean_usize_of_nat(v___x_1672_);
v___x_1709_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond_spec__0(v___x_1671_, v___x_1707_, v___x_1708_, v_userDataBytes_1691_);
lean_dec_ref(v___x_1671_);
v___y_1699_ = v___x_1709_;
goto v___jp_1698_;
}
v___jp_1698_:
{
lean_object* v___x_1701_; 
if (v_isShared_1696_ == 0)
{
lean_ctor_set(v___x_1695_, 3, v___y_1699_);
lean_ctor_set(v___x_1695_, 2, v___x_1697_);
v___x_1701_ = v___x_1695_;
goto v_reusejp_1700_;
}
else
{
lean_object* v_reuseFailAlloc_1705_; 
v_reuseFailAlloc_1705_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1705_, 0, v_state_1688_);
lean_ctor_set(v_reuseFailAlloc_1705_, 1, v_framing_1689_);
lean_ctor_set(v_reuseFailAlloc_1705_, 2, v___x_1697_);
lean_ctor_set(v_reuseFailAlloc_1705_, 3, v___y_1699_);
lean_ctor_set(v_reuseFailAlloc_1705_, 4, v_outputData_1693_);
lean_ctor_set_uint8(v_reuseFailAlloc_1705_, sizeof(void*)*5, v_userClosedBody_1692_);
v___x_1701_ = v_reuseFailAlloc_1705_;
goto v_reusejp_1700_;
}
v_reusejp_1700_:
{
lean_object* v___x_1703_; 
if (v_isShared_1687_ == 0)
{
lean_ctor_set(v___x_1686_, 1, v___x_1701_);
v___x_1703_ = v___x_1686_;
goto v_reusejp_1702_;
}
else
{
lean_object* v_reuseFailAlloc_1704_; 
v_reuseFailAlloc_1704_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v_reuseFailAlloc_1704_, 0, v_reader_1676_);
lean_ctor_set(v_reuseFailAlloc_1704_, 1, v___x_1701_);
lean_ctor_set(v_reuseFailAlloc_1704_, 2, v_config_1677_);
lean_ctor_set(v_reuseFailAlloc_1704_, 3, v_request_1678_);
lean_ctor_set(v_reuseFailAlloc_1704_, 4, v_response_1679_);
lean_ctor_set(v_reuseFailAlloc_1704_, 5, v_events_1680_);
lean_ctor_set(v_reuseFailAlloc_1704_, 6, v_error_1681_);
lean_ctor_set(v_reuseFailAlloc_1704_, 7, v_date_1682_);
lean_ctor_set_uint8(v_reuseFailAlloc_1704_, sizeof(void*)*8, v_keepAlive_1683_);
lean_ctor_set_uint8(v_reuseFailAlloc_1704_, sizeof(void*)*8 + 1, v_pullBodyStalled_1684_);
v___x_1703_ = v_reuseFailAlloc_1704_;
goto v_reusejp_1702_;
}
v_reusejp_1702_:
{
v___y_1663_ = v___x_1703_;
goto v___jp_1662_;
}
}
}
}
}
}
else
{
lean_dec_ref(v___x_1671_);
v___y_1663_ = v_machine_1650_;
goto v___jp_1662_;
}
v___jp_1662_:
{
lean_object* v___x_1665_; 
if (v_isShared_1661_ == 0)
{
lean_ctor_set(v___x_1660_, 0, v___y_1663_);
v___x_1665_ = v___x_1660_;
goto v_reusejp_1664_;
}
else
{
lean_object* v_reuseFailAlloc_1668_; 
v_reuseFailAlloc_1668_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1668_, 0, v___y_1663_);
lean_ctor_set(v_reuseFailAlloc_1668_, 1, v_stage_1651_);
lean_ctor_set(v_reuseFailAlloc_1668_, 2, v_timer_1652_);
lean_ctor_set(v_reuseFailAlloc_1668_, 3, v_inputWanted_1653_);
lean_ctor_set(v_reuseFailAlloc_1668_, 4, v_pendingHead_1656_);
lean_ctor_set(v_reuseFailAlloc_1668_, 5, v_dateSecond_1658_);
lean_ctor_set_uint8(v_reuseFailAlloc_1668_, sizeof(void*)*6, v_handlerRunning_1654_);
lean_ctor_set_uint8(v_reuseFailAlloc_1668_, sizeof(void*)*6 + 1, v_responseBody_1655_);
lean_ctor_set_uint8(v_reuseFailAlloc_1668_, sizeof(void*)*6 + 2, v_requestEnded_1657_);
v___x_1665_ = v_reuseFailAlloc_1668_;
goto v_reusejp_1664_;
}
v_reusejp_1664_:
{
lean_object* v___x_1666_; lean_object* v___x_1667_; 
v___x_1666_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1667_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1667_, 0, v___x_1665_);
lean_ctor_set(v___x_1667_, 1, v___x_1666_);
return v___x_1667_;
}
}
}
}
else
{
lean_object* v_machine_1599_; lean_object* v_writer_1600_; lean_object* v_stage_1601_; lean_object* v_timer_1602_; lean_object* v_inputWanted_1603_; uint8_t v_handlerRunning_1604_; lean_object* v_pendingHead_1605_; uint8_t v_requestEnded_1606_; lean_object* v_dateSecond_1607_; lean_object* v___x_1609_; uint8_t v_isShared_1610_; uint8_t v_isSharedCheck_1647_; 
v_machine_1599_ = lean_ctor_get(v_s_1418_, 0);
lean_inc_ref(v_machine_1599_);
v_writer_1600_ = lean_ctor_get(v_machine_1599_, 1);
lean_inc_ref(v_writer_1600_);
v_stage_1601_ = lean_ctor_get(v_s_1418_, 1);
v_timer_1602_ = lean_ctor_get(v_s_1418_, 2);
v_inputWanted_1603_ = lean_ctor_get(v_s_1418_, 3);
v_handlerRunning_1604_ = lean_ctor_get_uint8(v_s_1418_, sizeof(void*)*6);
v_pendingHead_1605_ = lean_ctor_get(v_s_1418_, 4);
v_requestEnded_1606_ = lean_ctor_get_uint8(v_s_1418_, sizeof(void*)*6 + 2);
v_dateSecond_1607_ = lean_ctor_get(v_s_1418_, 5);
v_isSharedCheck_1647_ = !lean_is_exclusive(v_s_1418_);
if (v_isSharedCheck_1647_ == 0)
{
lean_object* v_unused_1648_; 
v_unused_1648_ = lean_ctor_get(v_s_1418_, 0);
lean_dec(v_unused_1648_);
v___x_1609_ = v_s_1418_;
v_isShared_1610_ = v_isSharedCheck_1647_;
goto v_resetjp_1608_;
}
else
{
lean_inc(v_dateSecond_1607_);
lean_inc(v_pendingHead_1605_);
lean_inc(v_inputWanted_1603_);
lean_inc(v_timer_1602_);
lean_inc(v_stage_1601_);
lean_dec(v_s_1418_);
v___x_1609_ = lean_box(0);
v_isShared_1610_ = v_isSharedCheck_1647_;
goto v_resetjp_1608_;
}
v_resetjp_1608_:
{
lean_object* v_reader_1611_; lean_object* v_config_1612_; lean_object* v_request_1613_; lean_object* v_response_1614_; lean_object* v_events_1615_; lean_object* v_error_1616_; lean_object* v_date_1617_; uint8_t v_keepAlive_1618_; uint8_t v_pullBodyStalled_1619_; lean_object* v___x_1621_; uint8_t v_isShared_1622_; uint8_t v_isSharedCheck_1645_; 
v_reader_1611_ = lean_ctor_get(v_machine_1599_, 0);
v_config_1612_ = lean_ctor_get(v_machine_1599_, 2);
v_request_1613_ = lean_ctor_get(v_machine_1599_, 3);
v_response_1614_ = lean_ctor_get(v_machine_1599_, 4);
v_events_1615_ = lean_ctor_get(v_machine_1599_, 5);
v_error_1616_ = lean_ctor_get(v_machine_1599_, 6);
v_date_1617_ = lean_ctor_get(v_machine_1599_, 7);
v_keepAlive_1618_ = lean_ctor_get_uint8(v_machine_1599_, sizeof(void*)*8);
v_pullBodyStalled_1619_ = lean_ctor_get_uint8(v_machine_1599_, sizeof(void*)*8 + 1);
v_isSharedCheck_1645_ = !lean_is_exclusive(v_machine_1599_);
if (v_isSharedCheck_1645_ == 0)
{
lean_object* v_unused_1646_; 
v_unused_1646_ = lean_ctor_get(v_machine_1599_, 1);
lean_dec(v_unused_1646_);
v___x_1621_ = v_machine_1599_;
v_isShared_1622_ = v_isSharedCheck_1645_;
goto v_resetjp_1620_;
}
else
{
lean_inc(v_date_1617_);
lean_inc(v_error_1616_);
lean_inc(v_events_1615_);
lean_inc(v_response_1614_);
lean_inc(v_request_1613_);
lean_inc(v_config_1612_);
lean_inc(v_reader_1611_);
lean_dec(v_machine_1599_);
v___x_1621_ = lean_box(0);
v_isShared_1622_ = v_isSharedCheck_1645_;
goto v_resetjp_1620_;
}
v_resetjp_1620_:
{
lean_object* v_state_1623_; lean_object* v_framing_1624_; lean_object* v_userData_1625_; lean_object* v_userDataBytes_1626_; lean_object* v_outputData_1627_; lean_object* v___x_1629_; uint8_t v_isShared_1630_; uint8_t v_isSharedCheck_1644_; 
v_state_1623_ = lean_ctor_get(v_writer_1600_, 0);
v_framing_1624_ = lean_ctor_get(v_writer_1600_, 1);
v_userData_1625_ = lean_ctor_get(v_writer_1600_, 2);
v_userDataBytes_1626_ = lean_ctor_get(v_writer_1600_, 3);
v_outputData_1627_ = lean_ctor_get(v_writer_1600_, 4);
v_isSharedCheck_1644_ = !lean_is_exclusive(v_writer_1600_);
if (v_isSharedCheck_1644_ == 0)
{
v___x_1629_ = v_writer_1600_;
v_isShared_1630_ = v_isSharedCheck_1644_;
goto v_resetjp_1628_;
}
else
{
lean_inc(v_outputData_1627_);
lean_inc(v_userDataBytes_1626_);
lean_inc(v_userData_1625_);
lean_inc(v_framing_1624_);
lean_inc(v_state_1623_);
lean_dec(v_writer_1600_);
v___x_1629_ = lean_box(0);
v_isShared_1630_ = v_isSharedCheck_1644_;
goto v_resetjp_1628_;
}
v_resetjp_1628_:
{
uint8_t v___x_1631_; lean_object* v___x_1633_; 
v___x_1631_ = 1;
if (v_isShared_1630_ == 0)
{
v___x_1633_ = v___x_1629_;
goto v_reusejp_1632_;
}
else
{
lean_object* v_reuseFailAlloc_1643_; 
v_reuseFailAlloc_1643_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1643_, 0, v_state_1623_);
lean_ctor_set(v_reuseFailAlloc_1643_, 1, v_framing_1624_);
lean_ctor_set(v_reuseFailAlloc_1643_, 2, v_userData_1625_);
lean_ctor_set(v_reuseFailAlloc_1643_, 3, v_userDataBytes_1626_);
lean_ctor_set(v_reuseFailAlloc_1643_, 4, v_outputData_1627_);
v___x_1633_ = v_reuseFailAlloc_1643_;
goto v_reusejp_1632_;
}
v_reusejp_1632_:
{
lean_object* v___x_1635_; 
lean_ctor_set_uint8(v___x_1633_, sizeof(void*)*5, v___x_1631_);
if (v_isShared_1622_ == 0)
{
lean_ctor_set(v___x_1621_, 1, v___x_1633_);
v___x_1635_ = v___x_1621_;
goto v_reusejp_1634_;
}
else
{
lean_object* v_reuseFailAlloc_1642_; 
v_reuseFailAlloc_1642_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v_reuseFailAlloc_1642_, 0, v_reader_1611_);
lean_ctor_set(v_reuseFailAlloc_1642_, 1, v___x_1633_);
lean_ctor_set(v_reuseFailAlloc_1642_, 2, v_config_1612_);
lean_ctor_set(v_reuseFailAlloc_1642_, 3, v_request_1613_);
lean_ctor_set(v_reuseFailAlloc_1642_, 4, v_response_1614_);
lean_ctor_set(v_reuseFailAlloc_1642_, 5, v_events_1615_);
lean_ctor_set(v_reuseFailAlloc_1642_, 6, v_error_1616_);
lean_ctor_set(v_reuseFailAlloc_1642_, 7, v_date_1617_);
lean_ctor_set_uint8(v_reuseFailAlloc_1642_, sizeof(void*)*8, v_keepAlive_1618_);
lean_ctor_set_uint8(v_reuseFailAlloc_1642_, sizeof(void*)*8 + 1, v_pullBodyStalled_1619_);
v___x_1635_ = v_reuseFailAlloc_1642_;
goto v_reusejp_1634_;
}
v_reusejp_1634_:
{
uint8_t v___x_1636_; lean_object* v___x_1638_; 
v___x_1636_ = 0;
if (v_isShared_1610_ == 0)
{
lean_ctor_set(v___x_1609_, 0, v___x_1635_);
v___x_1638_ = v___x_1609_;
goto v_reusejp_1637_;
}
else
{
lean_object* v_reuseFailAlloc_1641_; 
v_reuseFailAlloc_1641_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1641_, 0, v___x_1635_);
lean_ctor_set(v_reuseFailAlloc_1641_, 1, v_stage_1601_);
lean_ctor_set(v_reuseFailAlloc_1641_, 2, v_timer_1602_);
lean_ctor_set(v_reuseFailAlloc_1641_, 3, v_inputWanted_1603_);
lean_ctor_set(v_reuseFailAlloc_1641_, 4, v_pendingHead_1605_);
lean_ctor_set(v_reuseFailAlloc_1641_, 5, v_dateSecond_1607_);
lean_ctor_set_uint8(v_reuseFailAlloc_1641_, sizeof(void*)*6, v_handlerRunning_1604_);
lean_ctor_set_uint8(v_reuseFailAlloc_1641_, sizeof(void*)*6 + 2, v_requestEnded_1606_);
v___x_1638_ = v_reuseFailAlloc_1641_;
goto v_reusejp_1637_;
}
v_reusejp_1637_:
{
lean_object* v___x_1639_; lean_object* v___x_1640_; 
lean_ctor_set_uint8(v___x_1638_, sizeof(void*)*6 + 1, v___x_1636_);
v___x_1639_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond___closed__0));
v___x_1640_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1640_, 0, v___x_1638_);
lean_ctor_set(v___x_1640_, 1, v___x_1639_);
return v___x_1640_;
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
lean_object* v_err_1713_; 
v_err_1713_ = lean_ctor_get(v_x_1420_, 0);
lean_inc(v_err_1713_);
lean_dec_ref_known(v_x_1420_, 1);
v_err_1422_ = v_err_1713_;
goto v___jp_1421_;
}
case 7:
{
uint8_t v_wanted_1714_; 
v_wanted_1714_ = lean_ctor_get_uint8(v_x_1420_, 0);
lean_dec_ref_known(v_x_1420_, 0);
if (v_wanted_1714_ == 0)
{
goto v___jp_1429_;
}
else
{
lean_object* v_machine_1715_; lean_object* v_stage_1716_; lean_object* v_timer_1717_; lean_object* v_inputWanted_1718_; uint8_t v_handlerRunning_1719_; uint8_t v_responseBody_1720_; lean_object* v_pendingHead_1721_; uint8_t v_requestEnded_1722_; lean_object* v_dateSecond_1723_; lean_object* v___x_1725_; uint8_t v_isShared_1726_; uint8_t v_isSharedCheck_1798_; 
v_machine_1715_ = lean_ctor_get(v_s_1418_, 0);
v_stage_1716_ = lean_ctor_get(v_s_1418_, 1);
v_timer_1717_ = lean_ctor_get(v_s_1418_, 2);
v_inputWanted_1718_ = lean_ctor_get(v_s_1418_, 3);
v_handlerRunning_1719_ = lean_ctor_get_uint8(v_s_1418_, sizeof(void*)*6);
v_responseBody_1720_ = lean_ctor_get_uint8(v_s_1418_, sizeof(void*)*6 + 1);
v_pendingHead_1721_ = lean_ctor_get(v_s_1418_, 4);
v_requestEnded_1722_ = lean_ctor_get_uint8(v_s_1418_, sizeof(void*)*6 + 2);
v_dateSecond_1723_ = lean_ctor_get(v_s_1418_, 5);
v_isSharedCheck_1798_ = !lean_is_exclusive(v_s_1418_);
if (v_isSharedCheck_1798_ == 0)
{
v___x_1725_ = v_s_1418_;
v_isShared_1726_ = v_isSharedCheck_1798_;
goto v_resetjp_1724_;
}
else
{
lean_inc(v_dateSecond_1723_);
lean_inc(v_pendingHead_1721_);
lean_inc(v_inputWanted_1718_);
lean_inc(v_timer_1717_);
lean_inc(v_stage_1716_);
lean_inc(v_machine_1715_);
lean_dec(v_s_1418_);
v___x_1725_ = lean_box(0);
v_isShared_1726_ = v_isSharedCheck_1798_;
goto v_resetjp_1724_;
}
v_resetjp_1724_:
{
uint8_t v___x_1727_; lean_object* v___x_1728_; lean_object* v_fst_1729_; lean_object* v_snd_1730_; lean_object* v___x_1732_; uint8_t v_isShared_1733_; uint8_t v_isSharedCheck_1797_; 
v___x_1727_ = 0;
v___x_1728_ = l___private_Std_Http_Protocol_H1_0__Std_Http_Protocol_H1_Machine_pullNextChunk(v___x_1727_, v_machine_1715_);
v_fst_1729_ = lean_ctor_get(v___x_1728_, 0);
v_snd_1730_ = lean_ctor_get(v___x_1728_, 1);
v_isSharedCheck_1797_ = !lean_is_exclusive(v___x_1728_);
if (v_isSharedCheck_1797_ == 0)
{
v___x_1732_ = v___x_1728_;
v_isShared_1733_ = v_isSharedCheck_1797_;
goto v_resetjp_1731_;
}
else
{
lean_inc(v_snd_1730_);
lean_inc(v_fst_1729_);
lean_dec(v___x_1728_);
v___x_1732_ = lean_box(0);
v_isShared_1733_ = v_isSharedCheck_1797_;
goto v_resetjp_1731_;
}
v_resetjp_1731_:
{
lean_object* v_reader_1734_; lean_object* v_writer_1735_; lean_object* v_config_1736_; lean_object* v_request_1737_; lean_object* v_response_1738_; lean_object* v_events_1739_; lean_object* v_error_1740_; lean_object* v_date_1741_; uint8_t v_keepAlive_1742_; lean_object* v___x_1744_; uint8_t v_isShared_1745_; uint8_t v_isSharedCheck_1796_; 
v_reader_1734_ = lean_ctor_get(v_fst_1729_, 0);
v_writer_1735_ = lean_ctor_get(v_fst_1729_, 1);
v_config_1736_ = lean_ctor_get(v_fst_1729_, 2);
v_request_1737_ = lean_ctor_get(v_fst_1729_, 3);
v_response_1738_ = lean_ctor_get(v_fst_1729_, 4);
v_events_1739_ = lean_ctor_get(v_fst_1729_, 5);
v_error_1740_ = lean_ctor_get(v_fst_1729_, 6);
v_date_1741_ = lean_ctor_get(v_fst_1729_, 7);
v_keepAlive_1742_ = lean_ctor_get_uint8(v_fst_1729_, sizeof(void*)*8);
v_isSharedCheck_1796_ = !lean_is_exclusive(v_fst_1729_);
if (v_isSharedCheck_1796_ == 0)
{
v___x_1744_ = v_fst_1729_;
v_isShared_1745_ = v_isSharedCheck_1796_;
goto v_resetjp_1743_;
}
else
{
lean_inc(v_date_1741_);
lean_inc(v_error_1740_);
lean_inc(v_events_1739_);
lean_inc(v_response_1738_);
lean_inc(v_request_1737_);
lean_inc(v_config_1736_);
lean_inc(v_writer_1735_);
lean_inc(v_reader_1734_);
lean_dec(v_fst_1729_);
v___x_1744_ = lean_box(0);
v_isShared_1745_ = v_isSharedCheck_1796_;
goto v_resetjp_1743_;
}
v_resetjp_1743_:
{
uint8_t v___y_1747_; uint8_t v___y_1779_; uint8_t v___y_1780_; 
if (!lean_is_scalar(v_snd_1730_))
{
uint8_t v___x_1795_; 
v___x_1795_ = 0;
v___y_1747_ = v___x_1795_;
goto v___jp_1746_;
}
else
{
lean_object* v_state_1782_; 
v_state_1782_ = lean_ctor_get(v_writer_1735_, 0);
switch(lean_obj_tag(v_state_1782_))
{
case 4:
{
uint8_t v___x_1783_; 
v___x_1783_ = 0;
v___y_1747_ = v___x_1783_;
goto v___jp_1746_;
}
case 5:
{
uint8_t v___x_1784_; 
v___x_1784_ = 0;
v___y_1747_ = v___x_1784_;
goto v___jp_1746_;
}
default: 
{
switch(lean_obj_tag(v_state_1782_))
{
case 0:
{
uint8_t v___x_1785_; 
v___x_1785_ = 0;
v___y_1779_ = v_wanted_1714_;
v___y_1780_ = v___x_1785_;
goto v___jp_1778_;
}
case 1:
{
uint8_t v___x_1786_; 
v___x_1786_ = 0;
v___y_1779_ = v_wanted_1714_;
v___y_1780_ = v___x_1786_;
goto v___jp_1778_;
}
default: 
{
lean_object* v_state_1787_; 
v_state_1787_ = lean_ctor_get(v_reader_1734_, 0);
if (lean_obj_tag(v_state_1787_) == 3)
{
lean_object* v_body_1788_; 
v_body_1788_ = lean_ctor_get(v_state_1787_, 0);
if (lean_obj_tag(v_body_1788_) == 0)
{
lean_object* v_remaining_1789_; lean_object* v___x_1790_; uint8_t v___x_1791_; 
v_remaining_1789_ = lean_ctor_get(v_body_1788_, 0);
v___x_1790_ = lean_unsigned_to_nat(0u);
v___x_1791_ = lean_nat_dec_eq(v_remaining_1789_, v___x_1790_);
if (v___x_1791_ == 0)
{
v___y_1779_ = v_wanted_1714_;
v___y_1780_ = v___x_1791_;
goto v___jp_1778_;
}
else
{
uint8_t v___x_1792_; 
v___x_1792_ = 0;
v___y_1747_ = v___x_1792_;
goto v___jp_1746_;
}
}
else
{
uint8_t v___x_1793_; 
v___x_1793_ = 0;
v___y_1779_ = v_wanted_1714_;
v___y_1780_ = v___x_1793_;
goto v___jp_1778_;
}
}
else
{
uint8_t v___x_1794_; 
v___x_1794_ = 0;
v___y_1779_ = v_wanted_1714_;
v___y_1780_ = v___x_1794_;
goto v___jp_1778_;
}
}
}
}
}
}
v___jp_1746_:
{
lean_object* v___x_1749_; 
if (v_isShared_1745_ == 0)
{
v___x_1749_ = v___x_1744_;
goto v_reusejp_1748_;
}
else
{
lean_object* v_reuseFailAlloc_1777_; 
v_reuseFailAlloc_1777_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v_reuseFailAlloc_1777_, 0, v_reader_1734_);
lean_ctor_set(v_reuseFailAlloc_1777_, 1, v_writer_1735_);
lean_ctor_set(v_reuseFailAlloc_1777_, 2, v_config_1736_);
lean_ctor_set(v_reuseFailAlloc_1777_, 3, v_request_1737_);
lean_ctor_set(v_reuseFailAlloc_1777_, 4, v_response_1738_);
lean_ctor_set(v_reuseFailAlloc_1777_, 5, v_events_1739_);
lean_ctor_set(v_reuseFailAlloc_1777_, 6, v_error_1740_);
lean_ctor_set(v_reuseFailAlloc_1777_, 7, v_date_1741_);
lean_ctor_set_uint8(v_reuseFailAlloc_1777_, sizeof(void*)*8, v_keepAlive_1742_);
v___x_1749_ = v_reuseFailAlloc_1777_;
goto v_reusejp_1748_;
}
v_reusejp_1748_:
{
lean_ctor_set_uint8(v___x_1749_, sizeof(void*)*8 + 1, v___y_1747_);
if (!lean_is_scalar(v_snd_1730_))
{
lean_object* v_val_1757_; uint8_t v_final_1758_; uint8_t v_incomplete_1759_; lean_object* v_chunk_1760_; lean_object* v___x_1762_; uint8_t v_isShared_1763_; uint8_t v_isSharedCheck_1776_; 
v_val_1757_ = lean_ctor_get(v_snd_1730_, 0);
lean_inc(v_val_1757_);
lean_dec_ref_known(v_snd_1730_, 1);
v_final_1758_ = lean_ctor_get_uint8(v_val_1757_, sizeof(void*)*1);
v_incomplete_1759_ = lean_ctor_get_uint8(v_val_1757_, sizeof(void*)*1 + 1);
v_chunk_1760_ = lean_ctor_get(v_val_1757_, 0);
v_isSharedCheck_1776_ = !lean_is_exclusive(v_val_1757_);
if (v_isSharedCheck_1776_ == 0)
{
v___x_1762_ = v_val_1757_;
v_isShared_1763_ = v_isSharedCheck_1776_;
goto v_resetjp_1761_;
}
else
{
lean_inc(v_chunk_1760_);
lean_dec(v_val_1757_);
v___x_1762_ = lean_box(0);
v_isShared_1763_ = v_isSharedCheck_1776_;
goto v_resetjp_1761_;
}
v_resetjp_1761_:
{
lean_object* v___x_1765_; 
if (v_isShared_1726_ == 0)
{
lean_ctor_set(v___x_1725_, 0, v___x_1749_);
v___x_1765_ = v___x_1725_;
goto v_reusejp_1764_;
}
else
{
lean_object* v_reuseFailAlloc_1775_; 
v_reuseFailAlloc_1775_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1775_, 0, v___x_1749_);
lean_ctor_set(v_reuseFailAlloc_1775_, 1, v_stage_1716_);
lean_ctor_set(v_reuseFailAlloc_1775_, 2, v_timer_1717_);
lean_ctor_set(v_reuseFailAlloc_1775_, 3, v_inputWanted_1718_);
lean_ctor_set(v_reuseFailAlloc_1775_, 4, v_pendingHead_1721_);
lean_ctor_set(v_reuseFailAlloc_1775_, 5, v_dateSecond_1723_);
lean_ctor_set_uint8(v_reuseFailAlloc_1775_, sizeof(void*)*6, v_handlerRunning_1719_);
lean_ctor_set_uint8(v_reuseFailAlloc_1775_, sizeof(void*)*6 + 1, v_responseBody_1720_);
lean_ctor_set_uint8(v_reuseFailAlloc_1775_, sizeof(void*)*6 + 2, v_requestEnded_1722_);
v___x_1765_ = v_reuseFailAlloc_1775_;
goto v_reusejp_1764_;
}
v_reusejp_1764_:
{
lean_object* v___x_1767_; 
if (v_isShared_1763_ == 0)
{
lean_ctor_set_tag(v___x_1762_, 6);
v___x_1767_ = v___x_1762_;
goto v_reusejp_1766_;
}
else
{
lean_object* v_reuseFailAlloc_1774_; 
v_reuseFailAlloc_1774_ = lean_alloc_ctor(6, 1, 2);
lean_ctor_set(v_reuseFailAlloc_1774_, 0, v_chunk_1760_);
v___x_1767_ = v_reuseFailAlloc_1774_;
goto v_reusejp_1766_;
}
v_reusejp_1766_:
{
lean_object* v___x_1768_; lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1772_; 
lean_ctor_set_uint8(v___x_1767_, sizeof(void*)*1, v_incomplete_1759_);
lean_ctor_set_uint8(v___x_1767_, sizeof(void*)*1 + 1, v_final_1758_);
v___x_1768_ = lean_unsigned_to_nat(1u);
v___x_1769_ = lean_mk_empty_array_with_capacity(v___x_1768_);
v___x_1770_ = lean_array_push(v___x_1769_, v___x_1767_);
if (v_isShared_1733_ == 0)
{
lean_ctor_set(v___x_1732_, 1, v___x_1770_);
lean_ctor_set(v___x_1732_, 0, v___x_1765_);
v___x_1772_ = v___x_1732_;
goto v_reusejp_1771_;
}
else
{
lean_object* v_reuseFailAlloc_1773_; 
v_reuseFailAlloc_1773_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1773_, 0, v___x_1765_);
lean_ctor_set(v_reuseFailAlloc_1773_, 1, v___x_1770_);
v___x_1772_ = v_reuseFailAlloc_1773_;
goto v_reusejp_1771_;
}
v_reusejp_1771_:
{
return v___x_1772_;
}
}
}
}
}
else
{
lean_object* v___x_1751_; 
if (v_isShared_1726_ == 0)
{
lean_ctor_set(v___x_1725_, 0, v___x_1749_);
v___x_1751_ = v___x_1725_;
goto v_reusejp_1750_;
}
else
{
lean_object* v_reuseFailAlloc_1756_; 
v_reuseFailAlloc_1756_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1756_, 0, v___x_1749_);
lean_ctor_set(v_reuseFailAlloc_1756_, 1, v_stage_1716_);
lean_ctor_set(v_reuseFailAlloc_1756_, 2, v_timer_1717_);
lean_ctor_set(v_reuseFailAlloc_1756_, 3, v_inputWanted_1718_);
lean_ctor_set(v_reuseFailAlloc_1756_, 4, v_pendingHead_1721_);
lean_ctor_set(v_reuseFailAlloc_1756_, 5, v_dateSecond_1723_);
lean_ctor_set_uint8(v_reuseFailAlloc_1756_, sizeof(void*)*6, v_handlerRunning_1719_);
lean_ctor_set_uint8(v_reuseFailAlloc_1756_, sizeof(void*)*6 + 1, v_responseBody_1720_);
lean_ctor_set_uint8(v_reuseFailAlloc_1756_, sizeof(void*)*6 + 2, v_requestEnded_1722_);
v___x_1751_ = v_reuseFailAlloc_1756_;
goto v_reusejp_1750_;
}
v_reusejp_1750_:
{
lean_object* v___x_1752_; lean_object* v___x_1754_; 
v___x_1752_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
if (v_isShared_1733_ == 0)
{
lean_ctor_set(v___x_1732_, 1, v___x_1752_);
lean_ctor_set(v___x_1732_, 0, v___x_1751_);
v___x_1754_ = v___x_1732_;
goto v_reusejp_1753_;
}
else
{
lean_object* v_reuseFailAlloc_1755_; 
v_reuseFailAlloc_1755_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1755_, 0, v___x_1751_);
lean_ctor_set(v_reuseFailAlloc_1755_, 1, v___x_1752_);
v___x_1754_ = v_reuseFailAlloc_1755_;
goto v_reusejp_1753_;
}
v_reusejp_1753_:
{
return v___x_1754_;
}
}
}
}
}
v___jp_1778_:
{
lean_object* v_state_1781_; 
v_state_1781_ = lean_ctor_get(v_reader_1734_, 0);
if (lean_obj_tag(v_state_1781_) == 3)
{
v___y_1747_ = v___y_1779_;
goto v___jp_1746_;
}
else
{
v___y_1747_ = v___y_1780_;
goto v___jp_1746_;
}
}
}
}
}
}
}
case 9:
{
uint8_t v_byTimer_1799_; 
v_byTimer_1799_ = lean_ctor_get_uint8(v_x_1420_, 0);
if (v_byTimer_1799_ == 0)
{
uint8_t v_deadline_1800_; 
v_deadline_1800_ = lean_ctor_get_uint8(v_x_1420_, 1);
lean_dec_ref_known(v_x_1420_, 0);
if (v_deadline_1800_ == 0)
{
lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; 
v___x_1801_ = lean_box(55);
v___x_1802_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1803_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_abortWith(v_s_1418_, v___x_1801_, v___x_1802_);
return v___x_1803_;
}
else
{
lean_object* v___x_1804_; 
v___x_1804_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_timeOut(v_s_1418_);
return v___x_1804_;
}
}
else
{
lean_object* v_timer_1805_; 
lean_dec_ref_known(v_x_1420_, 0);
v_timer_1805_ = lean_ctor_get(v_s_1418_, 2);
if (lean_obj_tag(v_timer_1805_) == 0)
{
lean_object* v___x_1806_; lean_object* v___x_1807_; 
v___x_1806_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1807_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_finish(v_s_1418_, v___x_1806_);
return v___x_1807_;
}
else
{
lean_object* v___x_1808_; 
v___x_1808_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_timeOut(v_s_1418_);
return v___x_1808_;
}
}
}
case 10:
{
lean_object* v___x_1809_; lean_object* v___x_1810_; 
v___x_1809_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1810_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_finish(v_s_1418_, v___x_1809_);
return v___x_1810_;
}
default: 
{
lean_dec(v_x_1420_);
goto v___jp_1432_;
}
}
v___jp_1421_:
{
lean_object* v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; 
v___x_1423_ = lean_box(52);
v___x_1424_ = lean_alloc_ctor(11, 1, 0);
lean_ctor_set(v___x_1424_, 0, v_err_1422_);
v___x_1425_ = lean_unsigned_to_nat(1u);
v___x_1426_ = lean_mk_empty_array_with_capacity(v___x_1425_);
v___x_1427_ = lean_array_push(v___x_1426_, v___x_1424_);
v___x_1428_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_abortWith(v_s_1418_, v___x_1423_, v___x_1427_);
return v___x_1428_;
}
v___jp_1429_:
{
lean_object* v___x_1430_; lean_object* v___x_1431_; 
v___x_1430_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1431_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1431_, 0, v_s_1418_);
lean_ctor_set(v___x_1431_, 1, v___x_1430_);
return v___x_1431_;
}
v___jp_1432_:
{
lean_object* v___x_1433_; lean_object* v___x_1434_; 
v___x_1433_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1434_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1434_, 0, v_s_1418_);
lean_ctor_set(v___x_1434_, 1, v___x_1433_);
return v___x_1434_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_apply___boxed(lean_object* v_cfg_1811_, lean_object* v_s_1812_, lean_object* v_now_1813_, lean_object* v_x_1814_){
_start:
{
lean_object* v_res_1815_; 
v_res_1815_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_apply(v_cfg_1811_, v_s_1812_, v_now_1813_, v_x_1814_);
lean_dec(v_now_1813_);
lean_dec_ref(v_cfg_1811_);
return v_res_1815_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate_spec__0(lean_object* v_x_1816_, lean_object* v_x_1817_){
_start:
{
if (!lean_is_scalar(v_x_1816_))
{
if (!lean_is_scalar(v_x_1817_))
{
lean_object* v_val_1821_; lean_object* v_val_1822_; uint8_t v___x_1823_; 
v_val_1821_ = lean_ctor_get(v_x_1816_, 0);
v_val_1822_ = lean_ctor_get(v_x_1817_, 0);
v___x_1823_ = lean_int_dec_eq(v_val_1821_, v_val_1822_);
return v___x_1823_;
}
else
{
uint8_t v___x_1820_; 
v___x_1820_ = 0;
return v___x_1820_;
}
}
else
{
if (!lean_is_scalar(v_x_1817_))
{
uint8_t v___x_1819_; 
v___x_1819_ = 0;
return v___x_1819_;
}
else
{
uint8_t v___x_1818_; 
v___x_1818_ = 1;
return v___x_1818_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate_spec__0___boxed(lean_object* v_x_1824_, lean_object* v_x_1825_){
_start:
{
uint8_t v_res_1826_; lean_object* v_r_1827_; 
v_res_1826_ = l_instBEqOption_beq___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate_spec__0(v_x_1824_, v_x_1825_);
lean_dec(v_x_1825_);
lean_dec(v_x_1824_);
v_r_1827_ = lean_box(v_res_1826_);
return v_r_1827_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate_spec__2(lean_object* v_a_1828_){
_start:
{
lean_object* v___x_1829_; 
v___x_1829_ = lean_nat_to_int(v_a_1828_);
return v___x_1829_;
}
}
LEAN_EXPORT lean_object* l_Int_cast___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate_spec__3(lean_object* v_a_1830_){
_start:
{
lean_object* v___x_1831_; 
v___x_1831_ = l_Rat_ofInt(v_a_1830_);
return v___x_1831_;
}
}
static lean_object* _init_l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___lam__0___closed__0(void){
_start:
{
lean_object* v___x_1832_; lean_object* v___x_1833_; 
v___x_1832_ = lean_unsigned_to_nat(1000000000u);
v___x_1833_ = lean_nat_to_int(v___x_1832_);
return v___x_1833_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___lam__0(lean_object* v_tz_1834_, lean_object* v___x_1835_, lean_object* v_second_1836_, lean_object* v_nano_1837_, lean_object* v_x_1838_){
_start:
{
lean_object* v_offset_1839_; lean_object* v___x_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; lean_object* v_nanos_1843_; lean_object* v___x_1844_; lean_object* v_nanos_1845_; lean_object* v___x_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; 
v_offset_1839_ = lean_ctor_get(v_tz_1834_, 0);
v___x_1840_ = lean_nat_to_int(v___x_1835_);
v___x_1841_ = lean_obj_once(&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___lam__0___closed__0, &l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___lam__0___closed__0_once, _init_l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___lam__0___closed__0);
v___x_1842_ = lean_int_mul(v_second_1836_, v___x_1841_);
v_nanos_1843_ = lean_int_add(v___x_1842_, v_nano_1837_);
lean_dec(v___x_1842_);
v___x_1844_ = lean_int_mul(v_offset_1839_, v___x_1841_);
v_nanos_1845_ = lean_int_add(v___x_1844_, v___x_1840_);
lean_dec(v___x_1840_);
lean_dec(v___x_1844_);
v___x_1846_ = lean_int_add(v_nanos_1843_, v_nanos_1845_);
lean_dec(v_nanos_1845_);
lean_dec(v_nanos_1843_);
v___x_1847_ = l_Std_Time_Duration_ofNanoseconds(v___x_1846_);
lean_dec(v___x_1846_);
v___x_1848_ = l_Std_Time_PlainDateTime_ofWallTime(v___x_1847_);
return v___x_1848_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___lam__0___boxed(lean_object* v_tz_1849_, lean_object* v___x_1850_, lean_object* v_second_1851_, lean_object* v_nano_1852_, lean_object* v_x_1853_){
_start:
{
lean_object* v_res_1854_; 
v_res_1854_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___lam__0(v_tz_1849_, v___x_1850_, v_second_1851_, v_nano_1852_, v_x_1853_);
lean_dec(v_nano_1852_);
lean_dec(v_second_1851_);
lean_dec_ref(v_tz_1849_);
return v_res_1854_;
}
}
static lean_object* _init_l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__0(void){
_start:
{
lean_object* v___x_1855_; lean_object* v___x_1856_; 
v___x_1855_ = lean_unsigned_to_nat(0u);
v___x_1856_ = lean_nat_to_int(v___x_1855_);
return v___x_1856_;
}
}
static lean_object* _init_l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__3(void){
_start:
{
lean_object* v___x_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; 
v___x_1860_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__2));
v___x_1861_ = lean_obj_once(&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__0, &l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__0_once, _init_l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__0);
v___x_1862_ = l_Std_Time_TimeZone_ZoneRules_fixedOffsetZone(v___x_1861_, v___x_1860_, v___x_1860_);
return v___x_1862_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate(lean_object* v_cfg_1863_, lean_object* v_s_1864_, lean_object* v_wall_1865_){
_start:
{
if (!lean_is_scalar(v_wall_1865_))
{
uint8_t v_generateDate_1866_; 
v_generateDate_1866_ = lean_ctor_get_uint8(v_cfg_1863_, sizeof(void*)*28 + 1);
if (v_generateDate_1866_ == 0)
{
lean_dec_ref_known(v_wall_1865_, 1);
return v_s_1864_;
}
else
{
lean_object* v_val_1867_; lean_object* v___x_1869_; uint8_t v_isShared_1870_; uint8_t v_isSharedCheck_1925_; 
v_val_1867_ = lean_ctor_get(v_wall_1865_, 0);
v_isSharedCheck_1925_ = !lean_is_exclusive(v_wall_1865_);
if (v_isSharedCheck_1925_ == 0)
{
v___x_1869_ = v_wall_1865_;
v_isShared_1870_ = v_isSharedCheck_1925_;
goto v_resetjp_1868_;
}
else
{
lean_inc(v_val_1867_);
lean_dec(v_wall_1865_);
v___x_1869_ = lean_box(0);
v_isShared_1870_ = v_isSharedCheck_1925_;
goto v_resetjp_1868_;
}
v_resetjp_1868_:
{
lean_object* v_second_1871_; lean_object* v_nano_1872_; lean_object* v_machine_1873_; lean_object* v_stage_1874_; lean_object* v_timer_1875_; lean_object* v_inputWanted_1876_; uint8_t v_handlerRunning_1877_; uint8_t v_responseBody_1878_; lean_object* v_pendingHead_1879_; uint8_t v_requestEnded_1880_; lean_object* v_dateSecond_1881_; lean_object* v___x_1883_; 
v_second_1871_ = lean_ctor_get(v_val_1867_, 0);
v_nano_1872_ = lean_ctor_get(v_val_1867_, 1);
v_machine_1873_ = lean_ctor_get(v_s_1864_, 0);
lean_inc_ref(v_machine_1873_);
v_stage_1874_ = lean_ctor_get(v_s_1864_, 1);
v_timer_1875_ = lean_ctor_get(v_s_1864_, 2);
v_inputWanted_1876_ = lean_ctor_get(v_s_1864_, 3);
v_handlerRunning_1877_ = lean_ctor_get_uint8(v_s_1864_, sizeof(void*)*6);
v_responseBody_1878_ = lean_ctor_get_uint8(v_s_1864_, sizeof(void*)*6 + 1);
v_pendingHead_1879_ = lean_ctor_get(v_s_1864_, 4);
v_requestEnded_1880_ = lean_ctor_get_uint8(v_s_1864_, sizeof(void*)*6 + 2);
v_dateSecond_1881_ = lean_ctor_get(v_s_1864_, 5);
lean_inc(v_second_1871_);
if (v_isShared_1870_ == 0)
{
lean_ctor_set(v___x_1869_, 0, v_second_1871_);
v___x_1883_ = v___x_1869_;
goto v_reusejp_1882_;
}
else
{
lean_object* v_reuseFailAlloc_1924_; 
v_reuseFailAlloc_1924_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1924_, 0, v_second_1871_);
v___x_1883_ = v_reuseFailAlloc_1924_;
goto v_reusejp_1882_;
}
v_reusejp_1882_:
{
uint8_t v___x_1884_; 
v___x_1884_ = l_instBEqOption_beq___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate_spec__0(v_dateSecond_1881_, v___x_1883_);
if (v___x_1884_ == 0)
{
lean_object* v___x_1886_; uint8_t v_isShared_1887_; uint8_t v_isSharedCheck_1917_; 
lean_inc(v_pendingHead_1879_);
lean_inc(v_inputWanted_1876_);
lean_inc(v_timer_1875_);
lean_inc(v_stage_1874_);
v_isSharedCheck_1917_ = !lean_is_exclusive(v_s_1864_);
if (v_isSharedCheck_1917_ == 0)
{
lean_object* v_unused_1918_; lean_object* v_unused_1919_; lean_object* v_unused_1920_; lean_object* v_unused_1921_; lean_object* v_unused_1922_; lean_object* v_unused_1923_; 
v_unused_1918_ = lean_ctor_get(v_s_1864_, 5);
lean_dec(v_unused_1918_);
v_unused_1919_ = lean_ctor_get(v_s_1864_, 4);
lean_dec(v_unused_1919_);
v_unused_1920_ = lean_ctor_get(v_s_1864_, 3);
lean_dec(v_unused_1920_);
v_unused_1921_ = lean_ctor_get(v_s_1864_, 2);
lean_dec(v_unused_1921_);
v_unused_1922_ = lean_ctor_get(v_s_1864_, 1);
lean_dec(v_unused_1922_);
v_unused_1923_ = lean_ctor_get(v_s_1864_, 0);
lean_dec(v_unused_1923_);
v___x_1886_ = v_s_1864_;
v_isShared_1887_ = v_isSharedCheck_1917_;
goto v_resetjp_1885_;
}
else
{
lean_dec(v_s_1864_);
v___x_1886_ = lean_box(0);
v_isShared_1887_ = v_isSharedCheck_1917_;
goto v_resetjp_1885_;
}
v_resetjp_1885_:
{
lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v_reader_1890_; lean_object* v_writer_1891_; lean_object* v_config_1892_; lean_object* v_request_1893_; lean_object* v_response_1894_; lean_object* v_events_1895_; lean_object* v_error_1896_; uint8_t v_keepAlive_1897_; uint8_t v_pullBodyStalled_1898_; lean_object* v___x_1900_; uint8_t v_isShared_1901_; uint8_t v_isSharedCheck_1915_; 
v___x_1888_ = lean_unsigned_to_nat(0u);
v___x_1889_ = lean_obj_once(&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__3, &l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__3_once, _init_l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__3);
v_reader_1890_ = lean_ctor_get(v_machine_1873_, 0);
v_writer_1891_ = lean_ctor_get(v_machine_1873_, 1);
v_config_1892_ = lean_ctor_get(v_machine_1873_, 2);
v_request_1893_ = lean_ctor_get(v_machine_1873_, 3);
v_response_1894_ = lean_ctor_get(v_machine_1873_, 4);
v_events_1895_ = lean_ctor_get(v_machine_1873_, 5);
v_error_1896_ = lean_ctor_get(v_machine_1873_, 6);
v_keepAlive_1897_ = lean_ctor_get_uint8(v_machine_1873_, sizeof(void*)*8);
v_pullBodyStalled_1898_ = lean_ctor_get_uint8(v_machine_1873_, sizeof(void*)*8 + 1);
v_isSharedCheck_1915_ = !lean_is_exclusive(v_machine_1873_);
if (v_isSharedCheck_1915_ == 0)
{
lean_object* v_unused_1916_; 
v_unused_1916_ = lean_ctor_get(v_machine_1873_, 7);
lean_dec(v_unused_1916_);
v___x_1900_ = v_machine_1873_;
v_isShared_1901_ = v_isSharedCheck_1915_;
goto v_resetjp_1899_;
}
else
{
lean_inc(v_error_1896_);
lean_inc(v_events_1895_);
lean_inc(v_response_1894_);
lean_inc(v_request_1893_);
lean_inc(v_config_1892_);
lean_inc(v_writer_1891_);
lean_inc(v_reader_1890_);
lean_dec(v_machine_1873_);
v___x_1900_ = lean_box(0);
v_isShared_1901_ = v_isSharedCheck_1915_;
goto v_resetjp_1899_;
}
v_resetjp_1899_:
{
lean_object* v_tz_1902_; lean_object* v___f_1903_; lean_object* v___x_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v_date_1907_; lean_object* v___x_1908_; lean_object* v___x_1910_; 
v_tz_1902_ = l_Std_Time_TimeZone_ZoneRules_timezoneAt(v___x_1889_, v_val_1867_);
lean_inc(v_nano_1872_);
lean_inc(v_second_1871_);
lean_inc_ref(v_tz_1902_);
v___f_1903_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1903_, 0, v_tz_1902_);
lean_closure_set(v___f_1903_, 1, v___x_1888_);
lean_closure_set(v___f_1903_, 2, v_second_1871_);
lean_closure_set(v___f_1903_, 3, v_nano_1872_);
v___x_1904_ = lean_mk_thunk(v___f_1903_);
v___x_1905_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1905_, 0, v___x_1904_);
lean_ctor_set(v___x_1905_, 1, v_val_1867_);
lean_ctor_set(v___x_1905_, 2, v___x_1889_);
lean_ctor_set(v___x_1905_, 3, v_tz_1902_);
v___x_1906_ = l_Std_Time_DateTime_toHTTPDateString(v___x_1905_);
v_date_1907_ = l_Std_Http_Header_Value_ofString_x21(v___x_1906_);
v___x_1908_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1908_, 0, v_date_1907_);
if (v_isShared_1901_ == 0)
{
lean_ctor_set(v___x_1900_, 7, v___x_1908_);
v___x_1910_ = v___x_1900_;
goto v_reusejp_1909_;
}
else
{
lean_object* v_reuseFailAlloc_1914_; 
v_reuseFailAlloc_1914_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v_reuseFailAlloc_1914_, 0, v_reader_1890_);
lean_ctor_set(v_reuseFailAlloc_1914_, 1, v_writer_1891_);
lean_ctor_set(v_reuseFailAlloc_1914_, 2, v_config_1892_);
lean_ctor_set(v_reuseFailAlloc_1914_, 3, v_request_1893_);
lean_ctor_set(v_reuseFailAlloc_1914_, 4, v_response_1894_);
lean_ctor_set(v_reuseFailAlloc_1914_, 5, v_events_1895_);
lean_ctor_set(v_reuseFailAlloc_1914_, 6, v_error_1896_);
lean_ctor_set(v_reuseFailAlloc_1914_, 7, v___x_1908_);
lean_ctor_set_uint8(v_reuseFailAlloc_1914_, sizeof(void*)*8, v_keepAlive_1897_);
lean_ctor_set_uint8(v_reuseFailAlloc_1914_, sizeof(void*)*8 + 1, v_pullBodyStalled_1898_);
v___x_1910_ = v_reuseFailAlloc_1914_;
goto v_reusejp_1909_;
}
v_reusejp_1909_:
{
lean_object* v___x_1912_; 
if (v_isShared_1887_ == 0)
{
lean_ctor_set(v___x_1886_, 5, v___x_1883_);
lean_ctor_set(v___x_1886_, 0, v___x_1910_);
v___x_1912_ = v___x_1886_;
goto v_reusejp_1911_;
}
else
{
lean_object* v_reuseFailAlloc_1913_; 
v_reuseFailAlloc_1913_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1913_, 0, v___x_1910_);
lean_ctor_set(v_reuseFailAlloc_1913_, 1, v_stage_1874_);
lean_ctor_set(v_reuseFailAlloc_1913_, 2, v_timer_1875_);
lean_ctor_set(v_reuseFailAlloc_1913_, 3, v_inputWanted_1876_);
lean_ctor_set(v_reuseFailAlloc_1913_, 4, v_pendingHead_1879_);
lean_ctor_set(v_reuseFailAlloc_1913_, 5, v___x_1883_);
lean_ctor_set_uint8(v_reuseFailAlloc_1913_, sizeof(void*)*6, v_handlerRunning_1877_);
lean_ctor_set_uint8(v_reuseFailAlloc_1913_, sizeof(void*)*6 + 1, v_responseBody_1878_);
lean_ctor_set_uint8(v_reuseFailAlloc_1913_, sizeof(void*)*6 + 2, v_requestEnded_1880_);
v___x_1912_ = v_reuseFailAlloc_1913_;
goto v_reusejp_1911_;
}
v_reusejp_1911_:
{
return v___x_1912_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_1883_);
lean_dec_ref(v_machine_1873_);
lean_dec(v_val_1867_);
return v_s_1864_;
}
}
}
}
}
else
{
return v_s_1864_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___boxed(lean_object* v_cfg_1926_, lean_object* v_s_1927_, lean_object* v_wall_1928_){
_start:
{
lean_object* v_res_1929_; 
v_res_1929_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate(v_cfg_1926_, v_s_1927_, v_wall_1928_);
lean_dec_ref(v_cfg_1926_);
return v_res_1929_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate_spec__1(lean_object* v_a_1930_){
_start:
{
lean_object* v___x_1931_; lean_object* v___x_1932_; 
v___x_1931_ = lean_nat_to_int(v_a_1930_);
v___x_1932_ = l_Rat_ofInt(v___x_1931_);
return v___x_1932_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_step(lean_object* v_cfg_1933_, lean_object* v_s_1934_, lean_object* v_now_1935_, lean_object* v_input_1936_, lean_object* v_wall_1937_){
_start:
{
lean_object* v_s_1938_; lean_object* v_stage_1945_; 
v_s_1938_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate(v_cfg_1933_, v_s_1934_, v_wall_1937_);
v_stage_1945_ = lean_ctor_get(v_s_1938_, 1);
switch(lean_obj_tag(v_stage_1945_))
{
case 0:
{
lean_object* v___x_1946_; 
lean_dec(v_input_1936_);
v___x_1946_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass(v_s_1938_);
return v___x_1946_;
}
case 1:
{
if (lean_obj_tag(v_input_1936_) == 2)
{
uint8_t v_ok_1947_; 
v_ok_1947_ = lean_ctor_get_uint8(v_input_1936_, 0);
lean_dec_ref_known(v_input_1936_, 0);
if (v_ok_1947_ == 0)
{
lean_object* v___x_1948_; lean_object* v___x_1949_; 
v___x_1948_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1949_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_finish(v_s_1938_, v___x_1948_);
return v___x_1949_;
}
else
{
lean_object* v_events_1950_; lean_object* v___x_1951_; lean_object* v___x_1952_; 
v_events_1950_ = lean_ctor_get(v_stage_1945_, 0);
lean_inc(v_events_1950_);
v___x_1951_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1952_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents(v_cfg_1933_, v_now_1935_, v_s_1938_, v___x_1951_, v_events_1950_);
return v___x_1952_;
}
}
else
{
lean_dec(v_input_1936_);
goto v___jp_1942_;
}
}
case 2:
{
lean_object* v_machine_1953_; lean_object* v_timer_1954_; lean_object* v_inputWanted_1955_; uint8_t v_handlerRunning_1956_; uint8_t v_responseBody_1957_; lean_object* v_pendingHead_1958_; uint8_t v_requestEnded_1959_; lean_object* v_dateSecond_1960_; lean_object* v_events_1961_; lean_object* v___y_1963_; 
v_machine_1953_ = lean_ctor_get(v_s_1938_, 0);
v_timer_1954_ = lean_ctor_get(v_s_1938_, 2);
v_inputWanted_1955_ = lean_ctor_get(v_s_1938_, 3);
v_handlerRunning_1956_ = lean_ctor_get_uint8(v_s_1938_, sizeof(void*)*6);
v_responseBody_1957_ = lean_ctor_get_uint8(v_s_1938_, sizeof(void*)*6 + 1);
v_pendingHead_1958_ = lean_ctor_get(v_s_1938_, 4);
v_requestEnded_1959_ = lean_ctor_get_uint8(v_s_1938_, sizeof(void*)*6 + 2);
v_dateSecond_1960_ = lean_ctor_get(v_s_1938_, 5);
v_events_1961_ = lean_ctor_get(v_stage_1945_, 0);
if (lean_obj_tag(v_input_1936_) == 8)
{
lean_object* v___x_1967_; uint8_t v_isShared_1968_; uint8_t v_isSharedCheck_1983_; 
lean_inc(v_events_1961_);
lean_inc(v_dateSecond_1960_);
lean_inc(v_pendingHead_1958_);
lean_inc(v_inputWanted_1955_);
lean_inc(v_timer_1954_);
lean_inc_ref(v_stage_1945_);
lean_inc_ref(v_machine_1953_);
v_isSharedCheck_1983_ = !lean_is_exclusive(v_s_1938_);
if (v_isSharedCheck_1983_ == 0)
{
lean_object* v_unused_1984_; lean_object* v_unused_1985_; lean_object* v_unused_1986_; lean_object* v_unused_1987_; lean_object* v_unused_1988_; lean_object* v_unused_1989_; 
v_unused_1984_ = lean_ctor_get(v_s_1938_, 5);
lean_dec(v_unused_1984_);
v_unused_1985_ = lean_ctor_get(v_s_1938_, 4);
lean_dec(v_unused_1985_);
v_unused_1986_ = lean_ctor_get(v_s_1938_, 3);
lean_dec(v_unused_1986_);
v_unused_1987_ = lean_ctor_get(v_s_1938_, 2);
lean_dec(v_unused_1987_);
v_unused_1988_ = lean_ctor_get(v_s_1938_, 1);
lean_dec(v_unused_1988_);
v_unused_1989_ = lean_ctor_get(v_s_1938_, 0);
lean_dec(v_unused_1989_);
v___x_1967_ = v_s_1938_;
v_isShared_1968_ = v_isSharedCheck_1983_;
goto v_resetjp_1966_;
}
else
{
lean_dec(v_s_1938_);
v___x_1967_ = lean_box(0);
v_isShared_1968_ = v_isSharedCheck_1983_;
goto v_resetjp_1966_;
}
v_resetjp_1966_:
{
uint8_t v_accept_1969_; lean_object* v___y_1971_; 
v_accept_1969_ = lean_ctor_get_uint8(v_input_1936_, 0);
lean_dec_ref_known(v_input_1936_, 0);
if (v_accept_1969_ == 0)
{
lean_object* v___x_1981_; 
v___x_1981_ = lean_box(40);
v___y_1971_ = v___x_1981_;
goto v___jp_1970_;
}
else
{
lean_object* v___x_1982_; 
v___x_1982_ = lean_box(0);
v___y_1971_ = v___x_1982_;
goto v___jp_1970_;
}
v___jp_1970_:
{
uint8_t v___x_1972_; lean_object* v___x_1973_; 
v___x_1972_ = 0;
lean_inc(v___y_1971_);
v___x_1973_ = l_Std_Http_Protocol_H1_Machine_canContinue(v___x_1972_, v_machine_1953_, v___y_1971_);
if (v_accept_1969_ == 0)
{
lean_object* v___x_1974_; lean_object* v___x_1976_; 
lean_dec(v_pendingHead_1958_);
v___x_1974_ = lean_box(0);
if (v_isShared_1968_ == 0)
{
lean_ctor_set(v___x_1967_, 4, v___x_1974_);
lean_ctor_set(v___x_1967_, 0, v___x_1973_);
v___x_1976_ = v___x_1967_;
goto v_reusejp_1975_;
}
else
{
lean_object* v_reuseFailAlloc_1977_; 
v_reuseFailAlloc_1977_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1977_, 0, v___x_1973_);
lean_ctor_set(v_reuseFailAlloc_1977_, 1, v_stage_1945_);
lean_ctor_set(v_reuseFailAlloc_1977_, 2, v_timer_1954_);
lean_ctor_set(v_reuseFailAlloc_1977_, 3, v_inputWanted_1955_);
lean_ctor_set(v_reuseFailAlloc_1977_, 4, v___x_1974_);
lean_ctor_set(v_reuseFailAlloc_1977_, 5, v_dateSecond_1960_);
lean_ctor_set_uint8(v_reuseFailAlloc_1977_, sizeof(void*)*6, v_handlerRunning_1956_);
lean_ctor_set_uint8(v_reuseFailAlloc_1977_, sizeof(void*)*6 + 1, v_responseBody_1957_);
lean_ctor_set_uint8(v_reuseFailAlloc_1977_, sizeof(void*)*6 + 2, v_requestEnded_1959_);
v___x_1976_ = v_reuseFailAlloc_1977_;
goto v_reusejp_1975_;
}
v_reusejp_1975_:
{
v___y_1963_ = v___x_1976_;
goto v___jp_1962_;
}
}
else
{
lean_object* v_s_1979_; 
if (v_isShared_1968_ == 0)
{
lean_ctor_set(v___x_1967_, 0, v___x_1973_);
v_s_1979_ = v___x_1967_;
goto v_reusejp_1978_;
}
else
{
lean_object* v_reuseFailAlloc_1980_; 
v_reuseFailAlloc_1980_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1980_, 0, v___x_1973_);
lean_ctor_set(v_reuseFailAlloc_1980_, 1, v_stage_1945_);
lean_ctor_set(v_reuseFailAlloc_1980_, 2, v_timer_1954_);
lean_ctor_set(v_reuseFailAlloc_1980_, 3, v_inputWanted_1955_);
lean_ctor_set(v_reuseFailAlloc_1980_, 4, v_pendingHead_1958_);
lean_ctor_set(v_reuseFailAlloc_1980_, 5, v_dateSecond_1960_);
lean_ctor_set_uint8(v_reuseFailAlloc_1980_, sizeof(void*)*6, v_handlerRunning_1956_);
lean_ctor_set_uint8(v_reuseFailAlloc_1980_, sizeof(void*)*6 + 1, v_responseBody_1957_);
lean_ctor_set_uint8(v_reuseFailAlloc_1980_, sizeof(void*)*6 + 2, v_requestEnded_1959_);
v_s_1979_ = v_reuseFailAlloc_1980_;
goto v_reusejp_1978_;
}
v_reusejp_1978_:
{
v___y_1963_ = v_s_1979_;
goto v___jp_1962_;
}
}
}
}
}
else
{
lean_dec(v_input_1936_);
goto v___jp_1942_;
}
v___jp_1962_:
{
lean_object* v___x_1964_; lean_object* v___x_1965_; 
v___x_1964_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1965_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents(v_cfg_1933_, v_now_1935_, v___y_1963_, v___x_1964_, v_events_1961_);
return v___x_1965_;
}
}
case 3:
{
lean_object* v_machine_1990_; lean_object* v_timer_1991_; uint8_t v_handlerRunning_1992_; uint8_t v_responseBody_1993_; lean_object* v_pendingHead_1994_; uint8_t v_requestEnded_1995_; lean_object* v_dateSecond_1996_; lean_object* v___x_1998_; uint8_t v_isShared_1999_; uint8_t v_isSharedCheck_2019_; 
lean_inc(v_stage_1945_);
v_machine_1990_ = lean_ctor_get(v_s_1938_, 0);
v_timer_1991_ = lean_ctor_get(v_s_1938_, 2);
v_handlerRunning_1992_ = lean_ctor_get_uint8(v_s_1938_, sizeof(void*)*6);
v_responseBody_1993_ = lean_ctor_get_uint8(v_s_1938_, sizeof(void*)*6 + 1);
v_pendingHead_1994_ = lean_ctor_get(v_s_1938_, 4);
v_requestEnded_1995_ = lean_ctor_get_uint8(v_s_1938_, sizeof(void*)*6 + 2);
v_dateSecond_1996_ = lean_ctor_get(v_s_1938_, 5);
v_isSharedCheck_2019_ = !lean_is_exclusive(v_s_1938_);
if (v_isSharedCheck_2019_ == 0)
{
lean_object* v_unused_2020_; lean_object* v_unused_2021_; 
v_unused_2020_ = lean_ctor_get(v_s_1938_, 3);
lean_dec(v_unused_2020_);
v_unused_2021_ = lean_ctor_get(v_s_1938_, 1);
lean_dec(v_unused_2021_);
v___x_1998_ = v_s_1938_;
v_isShared_1999_ = v_isSharedCheck_2019_;
goto v_resetjp_1997_;
}
else
{
lean_inc(v_dateSecond_1996_);
lean_inc(v_pendingHead_1994_);
lean_inc(v_timer_1991_);
lean_inc(v_machine_1990_);
lean_dec(v_s_1938_);
v___x_1998_ = lean_box(0);
v_isShared_1999_ = v_isSharedCheck_2019_;
goto v_resetjp_1997_;
}
v_resetjp_1997_:
{
lean_object* v___x_2000_; lean_object* v___x_2002_; 
v___x_2000_ = lean_box(0);
if (v_isShared_1999_ == 0)
{
lean_ctor_set(v___x_1998_, 3, v___x_2000_);
v___x_2002_ = v___x_1998_;
goto v_reusejp_2001_;
}
else
{
lean_object* v_reuseFailAlloc_2018_; 
v_reuseFailAlloc_2018_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_2018_, 0, v_machine_1990_);
lean_ctor_set(v_reuseFailAlloc_2018_, 1, v_stage_1945_);
lean_ctor_set(v_reuseFailAlloc_2018_, 2, v_timer_1991_);
lean_ctor_set(v_reuseFailAlloc_2018_, 3, v___x_2000_);
lean_ctor_set(v_reuseFailAlloc_2018_, 4, v_pendingHead_1994_);
lean_ctor_set(v_reuseFailAlloc_2018_, 5, v_dateSecond_1996_);
lean_ctor_set_uint8(v_reuseFailAlloc_2018_, sizeof(void*)*6, v_handlerRunning_1992_);
lean_ctor_set_uint8(v_reuseFailAlloc_2018_, sizeof(void*)*6 + 1, v_responseBody_1993_);
lean_ctor_set_uint8(v_reuseFailAlloc_2018_, sizeof(void*)*6 + 2, v_requestEnded_1995_);
v___x_2002_ = v_reuseFailAlloc_2018_;
goto v_reusejp_2001_;
}
v_reusejp_2001_:
{
lean_object* v___x_2003_; lean_object* v_fst_2004_; lean_object* v_stage_2005_; 
v___x_2003_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_apply(v_cfg_1933_, v___x_2002_, v_now_1935_, v_input_1936_);
v_fst_2004_ = lean_ctor_get(v___x_2003_, 0);
v_stage_2005_ = lean_ctor_get(v_fst_2004_, 1);
if (lean_obj_tag(v_stage_2005_) == 4)
{
return v___x_2003_;
}
else
{
lean_object* v_snd_2006_; lean_object* v___x_2007_; lean_object* v_fst_2008_; lean_object* v_snd_2009_; lean_object* v___x_2011_; uint8_t v_isShared_2012_; uint8_t v_isSharedCheck_2017_; 
lean_inc(v_fst_2004_);
v_snd_2006_ = lean_ctor_get(v___x_2003_, 1);
lean_inc(v_snd_2006_);
lean_dec_ref(v___x_2003_);
v___x_2007_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass(v_fst_2004_);
v_fst_2008_ = lean_ctor_get(v___x_2007_, 0);
v_snd_2009_ = lean_ctor_get(v___x_2007_, 1);
v_isSharedCheck_2017_ = !lean_is_exclusive(v___x_2007_);
if (v_isSharedCheck_2017_ == 0)
{
v___x_2011_ = v___x_2007_;
v_isShared_2012_ = v_isSharedCheck_2017_;
goto v_resetjp_2010_;
}
else
{
lean_inc(v_snd_2009_);
lean_inc(v_fst_2008_);
lean_dec(v___x_2007_);
v___x_2011_ = lean_box(0);
v_isShared_2012_ = v_isSharedCheck_2017_;
goto v_resetjp_2010_;
}
v_resetjp_2010_:
{
lean_object* v___x_2013_; lean_object* v___x_2015_; 
v___x_2013_ = l_Array_append___redArg(v_snd_2006_, v_snd_2009_);
lean_dec(v_snd_2009_);
if (v_isShared_2012_ == 0)
{
lean_ctor_set(v___x_2011_, 1, v___x_2013_);
v___x_2015_ = v___x_2011_;
goto v_reusejp_2014_;
}
else
{
lean_object* v_reuseFailAlloc_2016_; 
v_reuseFailAlloc_2016_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2016_, 0, v_fst_2008_);
lean_ctor_set(v_reuseFailAlloc_2016_, 1, v___x_2013_);
v___x_2015_ = v_reuseFailAlloc_2016_;
goto v_reusejp_2014_;
}
v_reusejp_2014_:
{
return v___x_2015_;
}
}
}
}
}
}
case 4:
{
if (lean_obj_tag(v_input_1936_) == 2)
{
lean_object* v_machine_2022_; lean_object* v_timer_2023_; lean_object* v_inputWanted_2024_; uint8_t v_handlerRunning_2025_; uint8_t v_responseBody_2026_; lean_object* v_pendingHead_2027_; uint8_t v_requestEnded_2028_; lean_object* v_dateSecond_2029_; uint8_t v_ok_2030_; lean_object* v___x_2032_; uint8_t v_isShared_2033_; uint8_t v_isSharedCheck_2046_; 
v_machine_2022_ = lean_ctor_get(v_s_1938_, 0);
v_timer_2023_ = lean_ctor_get(v_s_1938_, 2);
v_inputWanted_2024_ = lean_ctor_get(v_s_1938_, 3);
v_handlerRunning_2025_ = lean_ctor_get_uint8(v_s_1938_, sizeof(void*)*6);
v_responseBody_2026_ = lean_ctor_get_uint8(v_s_1938_, sizeof(void*)*6 + 1);
v_pendingHead_2027_ = lean_ctor_get(v_s_1938_, 4);
v_requestEnded_2028_ = lean_ctor_get_uint8(v_s_1938_, sizeof(void*)*6 + 2);
v_dateSecond_2029_ = lean_ctor_get(v_s_1938_, 5);
v_ok_2030_ = lean_ctor_get_uint8(v_input_1936_, 0);
v_isSharedCheck_2046_ = !lean_is_exclusive(v_input_1936_);
if (v_isSharedCheck_2046_ == 0)
{
v___x_2032_ = v_input_1936_;
v_isShared_2033_ = v_isSharedCheck_2046_;
goto v_resetjp_2031_;
}
else
{
lean_dec(v_input_1936_);
v___x_2032_ = lean_box(0);
v_isShared_2033_ = v_isSharedCheck_2046_;
goto v_resetjp_2031_;
}
v_resetjp_2031_:
{
lean_object* v___x_2034_; lean_object* v___x_2035_; uint8_t v___y_2037_; 
v___x_2034_ = lean_box(5);
lean_inc(v_dateSecond_2029_);
lean_inc(v_pendingHead_2027_);
lean_inc(v_inputWanted_2024_);
lean_inc(v_timer_2023_);
lean_inc_ref(v_machine_2022_);
v___x_2035_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_2035_, 0, v_machine_2022_);
lean_ctor_set(v___x_2035_, 1, v___x_2034_);
lean_ctor_set(v___x_2035_, 2, v_timer_2023_);
lean_ctor_set(v___x_2035_, 3, v_inputWanted_2024_);
lean_ctor_set(v___x_2035_, 4, v_pendingHead_2027_);
lean_ctor_set(v___x_2035_, 5, v_dateSecond_2029_);
lean_ctor_set_uint8(v___x_2035_, sizeof(void*)*6, v_handlerRunning_2025_);
lean_ctor_set_uint8(v___x_2035_, sizeof(void*)*6 + 1, v_responseBody_2026_);
lean_ctor_set_uint8(v___x_2035_, sizeof(void*)*6 + 2, v_requestEnded_2028_);
if (v_ok_2030_ == 0)
{
lean_dec_ref(v_s_1938_);
v___y_2037_ = v_ok_2030_;
goto v___jp_2036_;
}
else
{
uint8_t v___x_2045_; 
v___x_2045_ = l_Std_Http_Server_Driver_peerMayStillSend(v_s_1938_);
lean_dec_ref(v_s_1938_);
v___y_2037_ = v___x_2045_;
goto v___jp_2036_;
}
v___jp_2036_:
{
lean_object* v___x_2039_; 
if (v_isShared_2033_ == 0)
{
lean_ctor_set_tag(v___x_2032_, 12);
v___x_2039_ = v___x_2032_;
goto v_reusejp_2038_;
}
else
{
lean_object* v_reuseFailAlloc_2044_; 
v_reuseFailAlloc_2044_ = lean_alloc_ctor(12, 0, 1);
v___x_2039_ = v_reuseFailAlloc_2044_;
goto v_reusejp_2038_;
}
v_reusejp_2038_:
{
lean_object* v___x_2040_; lean_object* v___x_2041_; lean_object* v___x_2042_; lean_object* v___x_2043_; 
lean_ctor_set_uint8(v___x_2039_, 0, v___y_2037_);
v___x_2040_ = lean_unsigned_to_nat(1u);
v___x_2041_ = lean_mk_empty_array_with_capacity(v___x_2040_);
v___x_2042_ = lean_array_push(v___x_2041_, v___x_2039_);
v___x_2043_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2043_, 0, v___x_2035_);
lean_ctor_set(v___x_2043_, 1, v___x_2042_);
return v___x_2043_;
}
}
}
}
else
{
lean_dec(v_input_1936_);
goto v___jp_1939_;
}
}
case 5:
{
lean_dec(v_input_1936_);
goto v___jp_1939_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1939_:
{
lean_object* v___x_1940_; lean_object* v___x_1941_; 
v___x_1940_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1941_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1941_, 0, v_s_1938_);
lean_ctor_set(v___x_1941_, 1, v___x_1940_);
return v___x_1941_;
}
v___jp_1942_:
{
lean_object* v___x_1943_; lean_object* v___x_1944_; 
v___x_1943_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1944_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1944_, 0, v_s_1938_);
lean_ctor_set(v___x_1944_, 1, v___x_1943_);
return v___x_1944_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_step___boxed(lean_object* v_cfg_2047_, lean_object* v_s_2048_, lean_object* v_now_2049_, lean_object* v_input_2050_, lean_object* v_wall_2051_){
_start:
{
lean_object* v_res_2052_; 
v_res_2052_ = l_Std_Http_Server_Driver_step(v_cfg_2047_, v_s_2048_, v_now_2049_, v_input_2050_, v_wall_2051_);
lean_dec(v_now_2049_);
lean_dec_ref(v_cfg_2047_);
return v_res_2052_;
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
