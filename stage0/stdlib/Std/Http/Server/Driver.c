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
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_step_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_step_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_endPass_match__3_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_endPass_match__3_splitter(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_step_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_step_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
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
case 2:
{
uint8_t v___x_392_; 
v___x_392_ = 1;
return v___x_392_;
}
case 3:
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
lean_object* v_machine_413_; lean_object* v_reader_414_; lean_object* v_writer_415_; uint8_t v___y_417_; lean_object* v_state_429_; 
v_machine_413_ = lean_ctor_get(v_s_412_, 0);
v_reader_414_ = lean_ctor_get(v_machine_413_, 0);
v_writer_415_ = lean_ctor_get(v_machine_413_, 1);
v_state_429_ = lean_ctor_get(v_writer_415_, 0);
switch(lean_obj_tag(v_state_429_))
{
case 4:
{
uint8_t v___x_430_; 
v___x_430_ = 0;
return v___x_430_;
}
case 5:
{
uint8_t v___x_431_; 
v___x_431_ = 0;
return v___x_431_;
}
default: 
{
switch(lean_obj_tag(v_state_429_))
{
case 2:
{
goto v___jp_420_;
}
case 3:
{
goto v___jp_420_;
}
case 4:
{
goto v___jp_420_;
}
case 5:
{
goto v___jp_420_;
}
default: 
{
uint8_t v___x_432_; 
v___x_432_ = 0;
v___y_417_ = v___x_432_;
goto v___jp_416_;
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
v___jp_420_:
{
lean_object* v_state_421_; 
v_state_421_ = lean_ctor_get(v_reader_414_, 0);
if (lean_obj_tag(v_state_421_) == 3)
{
lean_object* v_body_422_; 
v_body_422_ = lean_ctor_get(v_state_421_, 0);
if (lean_obj_tag(v_body_422_) == 0)
{
lean_object* v_remaining_423_; lean_object* v___x_424_; uint8_t v___x_425_; 
v_remaining_423_ = lean_ctor_get(v_body_422_, 0);
v___x_424_ = lean_unsigned_to_nat(0u);
v___x_425_ = lean_nat_dec_eq(v_remaining_423_, v___x_424_);
if (v___x_425_ == 0)
{
v___y_417_ = v___x_425_;
goto v___jp_416_;
}
else
{
uint8_t v___x_426_; 
v___x_426_ = 0;
return v___x_426_;
}
}
else
{
uint8_t v___x_427_; 
v___x_427_ = 0;
v___y_417_ = v___x_427_;
goto v___jp_416_;
}
}
else
{
uint8_t v___x_428_; 
v___x_428_ = 0;
v___y_417_ = v___x_428_;
goto v___jp_416_;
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
lean_object* v_machine_500_; lean_object* v_timer_501_; lean_object* v_inputWanted_502_; uint8_t v_handlerRunning_503_; uint8_t v_responseBody_504_; lean_object* v___y_506_; uint8_t v___y_507_; lean_object* v___y_508_; uint8_t v___y_509_; lean_object* v___y_514_; lean_object* v_state_515_; uint8_t v___y_516_; lean_object* v___y_517_; uint8_t v___y_518_; uint8_t v___y_519_; lean_object* v___y_522_; lean_object* v___y_523_; uint8_t v___y_524_; lean_object* v___y_525_; uint8_t v___y_526_; lean_object* v___y_536_; lean_object* v___y_537_; uint8_t v___y_538_; lean_object* v___y_539_; uint8_t v___y_540_; lean_object* v___y_541_; uint8_t v___y_551_; lean_object* v___y_552_; lean_object* v___y_553_; lean_object* v___y_554_; uint8_t v___y_555_; uint8_t v___y_556_; lean_object* v___y_557_; uint8_t v___y_560_; lean_object* v___y_561_; lean_object* v___y_562_; lean_object* v___y_563_; uint8_t v___y_564_; uint8_t v___y_565_; uint8_t v___y_568_; lean_object* v___y_569_; lean_object* v___y_570_; lean_object* v___y_571_; uint8_t v___y_572_; uint8_t v___y_573_; lean_object* v___y_574_; lean_object* v___y_577_; uint8_t v___y_578_; lean_object* v___y_579_; lean_object* v___y_580_; lean_object* v___y_581_; uint8_t v___y_582_; uint8_t v___y_583_; lean_object* v___y_584_; lean_object* v___y_587_; uint8_t v___y_588_; lean_object* v___y_589_; lean_object* v___y_590_; lean_object* v___y_591_; uint8_t v___y_592_; uint8_t v___y_593_; uint8_t v___y_594_; lean_object* v___y_595_; lean_object* v___y_601_; uint8_t v___y_602_; lean_object* v___y_603_; lean_object* v___y_604_; lean_object* v___y_605_; lean_object* v___y_606_; uint8_t v___y_607_; uint8_t v___y_608_; uint8_t v___y_609_; uint8_t v___y_610_; lean_object* v___y_633_; uint8_t v___y_634_; lean_object* v___y_635_; lean_object* v___y_636_; lean_object* v___y_637_; lean_object* v___y_638_; uint8_t v___y_639_; uint8_t v___y_640_; uint8_t v___y_641_; uint8_t v___y_642_; uint8_t v___y_643_; lean_object* v_reader_645_; lean_object* v_writer_646_; uint8_t v_pullBodyStalled_647_; uint8_t v___y_649_; uint8_t v___y_650_; uint8_t v___y_651_; uint8_t v___y_652_; lean_object* v_state_663_; uint8_t v___y_665_; uint8_t v___y_666_; uint8_t v___y_667_; uint8_t v___y_670_; uint8_t v___y_671_; uint8_t v___y_673_; uint8_t v___y_674_; uint8_t v___y_675_; uint8_t v___y_678_; uint8_t v___y_679_; uint8_t v___y_688_; uint8_t v___y_691_; 
v_machine_500_ = lean_ctor_get(v_s_497_, 0);
lean_inc_ref(v_machine_500_);
v_timer_501_ = lean_ctor_get(v_s_497_, 2);
lean_inc(v_timer_501_);
v_inputWanted_502_ = lean_ctor_get(v_s_497_, 3);
lean_inc(v_inputWanted_502_);
v_handlerRunning_503_ = lean_ctor_get_uint8(v_s_497_, sizeof(void*)*6);
v_responseBody_504_ = lean_ctor_get_uint8(v_s_497_, sizeof(void*)*6 + 1);
lean_dec_ref(v_s_497_);
v_reader_645_ = lean_ctor_get(v_machine_500_, 0);
lean_inc_ref(v_reader_645_);
v_writer_646_ = lean_ctor_get(v_machine_500_, 1);
lean_inc_ref(v_writer_646_);
v_pullBodyStalled_647_ = lean_ctor_get_uint8(v_machine_500_, sizeof(void*)*8 + 1);
lean_dec_ref(v_machine_500_);
v_state_663_ = lean_ctor_get(v_writer_646_, 0);
switch(lean_obj_tag(v_state_663_))
{
case 4:
{
uint8_t v___x_702_; 
v___x_702_ = 0;
v___y_665_ = v___x_702_;
v___y_666_ = v___x_702_;
v___y_667_ = v___x_702_;
goto v___jp_664_;
}
case 5:
{
uint8_t v___x_703_; 
v___x_703_ = 0;
v___y_665_ = v___x_703_;
v___y_666_ = v___x_703_;
v___y_667_ = v___x_703_;
goto v___jp_664_;
}
default: 
{
switch(lean_obj_tag(v_state_663_))
{
case 2:
{
goto v___jp_693_;
}
case 3:
{
goto v___jp_693_;
}
case 4:
{
goto v___jp_693_;
}
case 5:
{
goto v___jp_693_;
}
default: 
{
uint8_t v___x_704_; 
v___x_704_ = 0;
v___y_691_ = v___x_704_;
goto v___jp_690_;
}
}
}
}
v___jp_505_:
{
if (v___y_509_ == 0)
{
lean_object* v___x_510_; 
v___x_510_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_510_, 0, v___y_508_);
lean_ctor_set(v___x_510_, 1, v___y_506_);
lean_ctor_set_uint8(v___x_510_, sizeof(void*)*2, v_handlerRunning_503_);
lean_ctor_set_uint8(v___x_510_, sizeof(void*)*2 + 1, v_responseBody_504_);
lean_ctor_set_uint8(v___x_510_, sizeof(void*)*2 + 2, v___y_507_);
return v___x_510_;
}
else
{
uint8_t v___x_511_; lean_object* v___x_512_; 
v___x_511_ = 0;
v___x_512_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_512_, 0, v___y_508_);
lean_ctor_set(v___x_512_, 1, v___y_506_);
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
lean_ctor_set(v___x_520_, 0, v___y_517_);
lean_ctor_set(v___x_520_, 1, v___y_514_);
lean_ctor_set_uint8(v___x_520_, sizeof(void*)*2, v_handlerRunning_503_);
lean_ctor_set_uint8(v___x_520_, sizeof(void*)*2 + 1, v_responseBody_504_);
lean_ctor_set_uint8(v___x_520_, sizeof(void*)*2 + 2, v___y_519_);
return v___x_520_;
}
}
v___jp_521_:
{
lean_object* v_state_527_; 
v_state_527_ = lean_ctor_get(v___y_523_, 0);
lean_inc(v_state_527_);
lean_dec_ref(v___y_523_);
if (lean_obj_tag(v_state_527_) == 3)
{
lean_object* v_body_528_; 
v_body_528_ = lean_ctor_get(v_state_527_, 0);
lean_inc(v_body_528_);
lean_dec_ref_known(v_state_527_, 1);
if (lean_obj_tag(v_body_528_) == 0)
{
lean_object* v_remaining_529_; lean_object* v___x_530_; uint8_t v___x_531_; 
v_remaining_529_ = lean_ctor_get(v_body_528_, 0);
lean_inc(v_remaining_529_);
lean_dec_ref_known(v_body_528_, 1);
v___x_530_ = lean_unsigned_to_nat(0u);
v___x_531_ = lean_nat_dec_eq(v_remaining_529_, v___x_530_);
lean_dec(v_remaining_529_);
if (v___x_531_ == 0)
{
v___y_506_ = v___y_522_;
v___y_507_ = v___y_524_;
v___y_508_ = v___y_525_;
v___y_509_ = v___y_526_;
goto v___jp_505_;
}
else
{
uint8_t v___x_532_; lean_object* v___x_533_; 
v___x_532_ = 0;
v___x_533_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_533_, 0, v___y_525_);
lean_ctor_set(v___x_533_, 1, v___y_522_);
lean_ctor_set_uint8(v___x_533_, sizeof(void*)*2, v_handlerRunning_503_);
lean_ctor_set_uint8(v___x_533_, sizeof(void*)*2 + 1, v_responseBody_504_);
lean_ctor_set_uint8(v___x_533_, sizeof(void*)*2 + 2, v___x_532_);
return v___x_533_;
}
}
else
{
lean_dec(v_body_528_);
v___y_506_ = v___y_522_;
v___y_507_ = v___y_524_;
v___y_508_ = v___y_525_;
v___y_509_ = v___y_526_;
goto v___jp_505_;
}
}
else
{
uint8_t v___x_534_; 
v___x_534_ = 0;
v___y_514_ = v___y_522_;
v_state_515_ = v_state_527_;
v___y_516_ = v___y_524_;
v___y_517_ = v___y_525_;
v___y_518_ = v___y_526_;
v___y_519_ = v___x_534_;
goto v___jp_513_;
}
}
v___jp_535_:
{
if (v___y_538_ == 0)
{
lean_object* v___x_542_; 
lean_dec_ref(v___y_537_);
lean_dec_ref(v___y_536_);
v___x_542_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_542_, 0, v___y_539_);
lean_ctor_set(v___x_542_, 1, v___y_541_);
lean_ctor_set_uint8(v___x_542_, sizeof(void*)*2, v_handlerRunning_503_);
lean_ctor_set_uint8(v___x_542_, sizeof(void*)*2 + 1, v_responseBody_504_);
lean_ctor_set_uint8(v___x_542_, sizeof(void*)*2 + 2, v___y_538_);
return v___x_542_;
}
else
{
lean_object* v_state_543_; 
v_state_543_ = lean_ctor_get(v___y_537_, 0);
lean_inc(v_state_543_);
lean_dec_ref(v___y_537_);
switch(lean_obj_tag(v_state_543_))
{
case 4:
{
uint8_t v___x_544_; lean_object* v___x_545_; 
lean_dec_ref(v___y_536_);
v___x_544_ = 0;
v___x_545_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_545_, 0, v___y_539_);
lean_ctor_set(v___x_545_, 1, v___y_541_);
lean_ctor_set_uint8(v___x_545_, sizeof(void*)*2, v_handlerRunning_503_);
lean_ctor_set_uint8(v___x_545_, sizeof(void*)*2 + 1, v_responseBody_504_);
lean_ctor_set_uint8(v___x_545_, sizeof(void*)*2 + 2, v___x_544_);
return v___x_545_;
}
case 5:
{
uint8_t v___x_546_; lean_object* v___x_547_; 
lean_dec_ref(v___y_536_);
v___x_546_ = 0;
v___x_547_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v___x_547_, 0, v___y_539_);
lean_ctor_set(v___x_547_, 1, v___y_541_);
lean_ctor_set_uint8(v___x_547_, sizeof(void*)*2, v_handlerRunning_503_);
lean_ctor_set_uint8(v___x_547_, sizeof(void*)*2 + 1, v_responseBody_504_);
lean_ctor_set_uint8(v___x_547_, sizeof(void*)*2 + 2, v___x_546_);
return v___x_547_;
}
default: 
{
switch(lean_obj_tag(v_state_543_))
{
case 2:
{
v___y_522_ = v___y_541_;
v___y_523_ = v___y_536_;
v___y_524_ = v___y_538_;
v___y_525_ = v___y_539_;
v___y_526_ = v___y_540_;
goto v___jp_521_;
}
case 3:
{
lean_dec_ref_known(v_state_543_, 1);
v___y_522_ = v___y_541_;
v___y_523_ = v___y_536_;
v___y_524_ = v___y_538_;
v___y_525_ = v___y_539_;
v___y_526_ = v___y_540_;
goto v___jp_521_;
}
case 4:
{
v___y_522_ = v___y_541_;
v___y_523_ = v___y_536_;
v___y_524_ = v___y_538_;
v___y_525_ = v___y_539_;
v___y_526_ = v___y_540_;
goto v___jp_521_;
}
case 5:
{
v___y_522_ = v___y_541_;
v___y_523_ = v___y_536_;
v___y_524_ = v___y_538_;
v___y_525_ = v___y_539_;
v___y_526_ = v___y_540_;
goto v___jp_521_;
}
default: 
{
lean_object* v_state_548_; uint8_t v___x_549_; 
lean_dec(v_state_543_);
v_state_548_ = lean_ctor_get(v___y_536_, 0);
lean_inc(v_state_548_);
lean_dec_ref(v___y_536_);
v___x_549_ = 0;
v___y_514_ = v___y_541_;
v_state_515_ = v_state_548_;
v___y_516_ = v___y_538_;
v___y_517_ = v___y_539_;
v___y_518_ = v___y_540_;
v___y_519_ = v___x_549_;
goto v___jp_513_;
}
}
}
}
}
}
v___jp_550_:
{
if (v___y_551_ == 0)
{
lean_object* v___x_558_; 
lean_dec(v___y_553_);
v___x_558_ = lean_box(0);
v___y_536_ = v___y_552_;
v___y_537_ = v___y_554_;
v___y_538_ = v___y_555_;
v___y_539_ = v___y_557_;
v___y_540_ = v___y_556_;
v___y_541_ = v___x_558_;
goto v___jp_535_;
}
else
{
v___y_536_ = v___y_552_;
v___y_537_ = v___y_554_;
v___y_538_ = v___y_555_;
v___y_539_ = v___y_557_;
v___y_540_ = v___y_556_;
v___y_541_ = v___y_553_;
goto v___jp_535_;
}
}
v___jp_559_:
{
lean_object* v___x_566_; 
v___x_566_ = lean_box(0);
v___y_551_ = v___y_560_;
v___y_552_ = v___y_561_;
v___y_553_ = v___y_562_;
v___y_554_ = v___y_563_;
v___y_555_ = v___y_564_;
v___y_556_ = v___y_565_;
v___y_557_ = v___x_566_;
goto v___jp_550_;
}
v___jp_567_:
{
lean_object* v___x_575_; 
v___x_575_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_575_, 0, v___y_574_);
v___y_551_ = v___y_568_;
v___y_552_ = v___y_569_;
v___y_553_ = v___y_570_;
v___y_554_ = v___y_571_;
v___y_555_ = v___y_572_;
v___y_556_ = v___y_573_;
v___y_557_ = v___x_575_;
goto v___jp_550_;
}
v___jp_576_:
{
uint8_t v___x_585_; 
v___x_585_ = lean_nat_dec_le(v___y_584_, v___y_577_);
if (v___x_585_ == 0)
{
lean_dec(v___y_584_);
v___y_568_ = v___y_578_;
v___y_569_ = v___y_579_;
v___y_570_ = v___y_580_;
v___y_571_ = v___y_581_;
v___y_572_ = v___y_582_;
v___y_573_ = v___y_583_;
v___y_574_ = v___y_577_;
goto v___jp_567_;
}
else
{
lean_dec(v___y_577_);
v___y_568_ = v___y_578_;
v___y_569_ = v___y_579_;
v___y_570_ = v___y_580_;
v___y_571_ = v___y_581_;
v___y_572_ = v___y_582_;
v___y_573_ = v___y_583_;
v___y_574_ = v___y_584_;
goto v___jp_567_;
}
}
v___jp_586_:
{
if (v___y_588_ == 0)
{
lean_dec(v___y_590_);
lean_dec(v___y_587_);
lean_dec(v_inputWanted_502_);
v___y_560_ = v___y_588_;
v___y_561_ = v___y_589_;
v___y_562_ = v___y_595_;
v___y_563_ = v___y_591_;
v___y_564_ = v___y_592_;
v___y_565_ = v___y_594_;
goto v___jp_559_;
}
else
{
uint8_t v_peerClosed_596_; 
v_peerClosed_596_ = lean_ctor_get_uint8(v___y_589_, sizeof(void*)*6);
if (v_peerClosed_596_ == 0)
{
uint8_t v_inputStopped_597_; 
v_inputStopped_597_ = lean_ctor_get_uint8(v___y_589_, sizeof(void*)*6 + 1);
if (v_inputStopped_597_ == 0)
{
if (v___y_593_ == 0)
{
if (lean_obj_tag(v_inputWanted_502_) == 0)
{
v___y_577_ = v___y_587_;
v___y_578_ = v___y_588_;
v___y_579_ = v___y_589_;
v___y_580_ = v___y_595_;
v___y_581_ = v___y_591_;
v___y_582_ = v___y_592_;
v___y_583_ = v___y_594_;
v___y_584_ = v___y_590_;
goto v___jp_576_;
}
else
{
lean_object* v_val_598_; 
v_val_598_ = lean_ctor_get(v_inputWanted_502_, 0);
lean_inc(v_val_598_);
lean_dec_ref_known(v_inputWanted_502_, 1);
if (lean_obj_tag(v_val_598_) == 0)
{
v___y_577_ = v___y_587_;
v___y_578_ = v___y_588_;
v___y_579_ = v___y_589_;
v___y_580_ = v___y_595_;
v___y_581_ = v___y_591_;
v___y_582_ = v___y_592_;
v___y_583_ = v___y_594_;
v___y_584_ = v___y_590_;
goto v___jp_576_;
}
else
{
lean_object* v_val_599_; 
lean_dec(v___y_590_);
v_val_599_ = lean_ctor_get(v_val_598_, 0);
lean_inc(v_val_599_);
lean_dec_ref_known(v_val_598_, 1);
v___y_577_ = v___y_587_;
v___y_578_ = v___y_588_;
v___y_579_ = v___y_589_;
v___y_580_ = v___y_595_;
v___y_581_ = v___y_591_;
v___y_582_ = v___y_592_;
v___y_583_ = v___y_594_;
v___y_584_ = v_val_599_;
goto v___jp_576_;
}
}
}
else
{
lean_dec(v___y_590_);
lean_dec(v___y_587_);
lean_dec(v_inputWanted_502_);
v___y_560_ = v___y_588_;
v___y_561_ = v___y_589_;
v___y_562_ = v___y_595_;
v___y_563_ = v___y_591_;
v___y_564_ = v___y_592_;
v___y_565_ = v___y_594_;
goto v___jp_559_;
}
}
else
{
lean_dec(v___y_590_);
lean_dec(v___y_587_);
lean_dec(v_inputWanted_502_);
v___y_560_ = v___y_588_;
v___y_561_ = v___y_589_;
v___y_562_ = v___y_595_;
v___y_563_ = v___y_591_;
v___y_564_ = v___y_592_;
v___y_565_ = v___y_594_;
goto v___jp_559_;
}
}
else
{
lean_dec(v___y_590_);
lean_dec(v___y_587_);
lean_dec(v_inputWanted_502_);
v___y_560_ = v___y_588_;
v___y_561_ = v___y_589_;
v___y_562_ = v___y_595_;
v___y_563_ = v___y_591_;
v___y_564_ = v___y_592_;
v___y_565_ = v___y_594_;
goto v___jp_559_;
}
}
}
v___jp_600_:
{
switch(lean_obj_tag(v_timer_501_))
{
case 0:
{
lean_object* v___x_611_; lean_object* v___x_612_; 
v___x_611_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_611_, 0, v___y_604_);
v___x_612_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_612_, 0, v___x_611_);
v___y_587_ = v___y_601_;
v___y_588_ = v___y_602_;
v___y_589_ = v___y_603_;
v___y_590_ = v___y_606_;
v___y_591_ = v___y_605_;
v___y_592_ = v___y_607_;
v___y_593_ = v___y_609_;
v___y_594_ = v___y_608_;
v___y_595_ = v___x_612_;
goto v___jp_586_;
}
case 1:
{
lean_object* v_deadline_613_; lean_object* v___x_615_; uint8_t v_isShared_616_; uint8_t v_isSharedCheck_621_; 
lean_dec(v___y_604_);
v_deadline_613_ = lean_ctor_get(v_timer_501_, 0);
v_isSharedCheck_621_ = !lean_is_exclusive(v_timer_501_);
if (v_isSharedCheck_621_ == 0)
{
v___x_615_ = v_timer_501_;
v_isShared_616_ = v_isSharedCheck_621_;
goto v_resetjp_614_;
}
else
{
lean_inc(v_deadline_613_);
lean_dec(v_timer_501_);
v___x_615_ = lean_box(0);
v_isShared_616_ = v_isSharedCheck_621_;
goto v_resetjp_614_;
}
v_resetjp_614_:
{
lean_object* v___x_618_; 
if (v_isShared_616_ == 0)
{
lean_ctor_set_tag(v___x_615_, 0);
v___x_618_ = v___x_615_;
goto v_reusejp_617_;
}
else
{
lean_object* v_reuseFailAlloc_620_; 
v_reuseFailAlloc_620_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_620_, 0, v_deadline_613_);
v___x_618_ = v_reuseFailAlloc_620_;
goto v_reusejp_617_;
}
v_reusejp_617_:
{
lean_object* v___x_619_; 
v___x_619_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_619_, 0, v___x_618_);
v___y_587_ = v___y_601_;
v___y_588_ = v___y_602_;
v___y_589_ = v___y_603_;
v___y_590_ = v___y_606_;
v___y_591_ = v___y_605_;
v___y_592_ = v___y_607_;
v___y_593_ = v___y_609_;
v___y_594_ = v___y_608_;
v___y_595_ = v___x_619_;
goto v___jp_586_;
}
}
}
default: 
{
lean_dec(v___y_604_);
if (v___y_610_ == 0)
{
lean_object* v___x_622_; 
lean_dec_ref_known(v_timer_501_, 1);
v___x_622_ = lean_box(0);
v___y_587_ = v___y_601_;
v___y_588_ = v___y_602_;
v___y_589_ = v___y_603_;
v___y_590_ = v___y_606_;
v___y_591_ = v___y_605_;
v___y_592_ = v___y_607_;
v___y_593_ = v___y_609_;
v___y_594_ = v___y_608_;
v___y_595_ = v___x_622_;
goto v___jp_586_;
}
else
{
lean_object* v_timeout_623_; lean_object* v___x_625_; uint8_t v_isShared_626_; uint8_t v_isSharedCheck_631_; 
v_timeout_623_ = lean_ctor_get(v_timer_501_, 0);
v_isSharedCheck_631_ = !lean_is_exclusive(v_timer_501_);
if (v_isSharedCheck_631_ == 0)
{
v___x_625_ = v_timer_501_;
v_isShared_626_ = v_isSharedCheck_631_;
goto v_resetjp_624_;
}
else
{
lean_inc(v_timeout_623_);
lean_dec(v_timer_501_);
v___x_625_ = lean_box(0);
v_isShared_626_ = v_isSharedCheck_631_;
goto v_resetjp_624_;
}
v_resetjp_624_:
{
lean_object* v___x_628_; 
if (v_isShared_626_ == 0)
{
lean_ctor_set_tag(v___x_625_, 1);
v___x_628_ = v___x_625_;
goto v_reusejp_627_;
}
else
{
lean_object* v_reuseFailAlloc_630_; 
v_reuseFailAlloc_630_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_630_, 0, v_timeout_623_);
v___x_628_ = v_reuseFailAlloc_630_;
goto v_reusejp_627_;
}
v_reusejp_627_:
{
lean_object* v___x_629_; 
v___x_629_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_629_, 0, v___x_628_);
v___y_587_ = v___y_601_;
v___y_588_ = v___y_602_;
v___y_589_ = v___y_603_;
v___y_590_ = v___y_606_;
v___y_591_ = v___y_605_;
v___y_592_ = v___y_607_;
v___y_593_ = v___y_609_;
v___y_594_ = v___y_608_;
v___y_595_ = v___x_629_;
goto v___jp_586_;
}
}
}
}
}
}
v___jp_632_:
{
if (lean_obj_tag(v_inputWanted_502_) == 0)
{
if (v___y_640_ == 0)
{
v___y_601_ = v___y_633_;
v___y_602_ = v___y_634_;
v___y_603_ = v___y_635_;
v___y_604_ = v___y_636_;
v___y_605_ = v___y_637_;
v___y_606_ = v___y_638_;
v___y_607_ = v___y_641_;
v___y_608_ = v___y_642_;
v___y_609_ = v___y_643_;
v___y_610_ = v___y_639_;
goto v___jp_600_;
}
else
{
v___y_601_ = v___y_633_;
v___y_602_ = v___y_634_;
v___y_603_ = v___y_635_;
v___y_604_ = v___y_636_;
v___y_605_ = v___y_637_;
v___y_606_ = v___y_638_;
v___y_607_ = v___y_641_;
v___y_608_ = v___y_642_;
v___y_609_ = v___y_643_;
v___y_610_ = v___y_640_;
goto v___jp_600_;
}
}
else
{
uint8_t v___x_644_; 
v___x_644_ = 1;
v___y_601_ = v___y_633_;
v___y_602_ = v___y_634_;
v___y_603_ = v___y_635_;
v___y_604_ = v___y_636_;
v___y_605_ = v___y_637_;
v___y_606_ = v___y_638_;
v___y_607_ = v___y_641_;
v___y_608_ = v___y_642_;
v___y_609_ = v___y_643_;
v___y_610_ = v___x_644_;
goto v___jp_600_;
}
}
v___jp_648_:
{
lean_object* v_input_653_; lean_object* v_keepAliveTimeout_654_; lean_object* v_maximumRecvSize_655_; lean_object* v_defaultPayloadBytes_656_; lean_object* v_array_657_; lean_object* v_idx_658_; lean_object* v___x_659_; lean_object* v___x_660_; uint8_t v___x_661_; 
v_input_653_ = lean_ctor_get(v_reader_645_, 1);
v_keepAliveTimeout_654_ = lean_ctor_get(v_cfg_496_, 5);
lean_inc(v_keepAliveTimeout_654_);
v_maximumRecvSize_655_ = lean_ctor_get(v_cfg_496_, 8);
lean_inc(v_maximumRecvSize_655_);
v_defaultPayloadBytes_656_ = lean_ctor_get(v_cfg_496_, 9);
lean_inc(v_defaultPayloadBytes_656_);
lean_dec_ref(v_cfg_496_);
v_array_657_ = lean_ctor_get(v_input_653_, 0);
v_idx_658_ = lean_ctor_get(v_input_653_, 1);
v___x_659_ = lean_byte_array_size(v_array_657_);
v___x_660_ = lean_nat_sub(v___x_659_, v_idx_658_);
v___x_661_ = lean_nat_dec_le(v_maximumRecvSize_655_, v___x_660_);
lean_dec(v___x_660_);
if (v___x_661_ == 0)
{
v___y_633_ = v_maximumRecvSize_655_;
v___y_634_ = v___y_652_;
v___y_635_ = v_reader_645_;
v___y_636_ = v_keepAliveTimeout_654_;
v___y_637_ = v_writer_646_;
v___y_638_ = v_defaultPayloadBytes_656_;
v___y_639_ = v___y_649_;
v___y_640_ = v___y_651_;
v___y_641_ = v___y_650_;
v___y_642_ = v_pullBodyStalled_647_;
v___y_643_ = v___x_661_;
goto v___jp_632_;
}
else
{
if (lean_obj_tag(v_inputWanted_502_) == 0)
{
v___y_633_ = v_maximumRecvSize_655_;
v___y_634_ = v___y_652_;
v___y_635_ = v_reader_645_;
v___y_636_ = v_keepAliveTimeout_654_;
v___y_637_ = v_writer_646_;
v___y_638_ = v_defaultPayloadBytes_656_;
v___y_639_ = v___y_649_;
v___y_640_ = v___y_651_;
v___y_641_ = v___y_650_;
v___y_642_ = v_pullBodyStalled_647_;
v___y_643_ = v___x_661_;
goto v___jp_632_;
}
else
{
uint8_t v___x_662_; 
v___x_662_ = 0;
v___y_633_ = v_maximumRecvSize_655_;
v___y_634_ = v___y_652_;
v___y_635_ = v_reader_645_;
v___y_636_ = v_keepAliveTimeout_654_;
v___y_637_ = v_writer_646_;
v___y_638_ = v_defaultPayloadBytes_656_;
v___y_639_ = v___y_649_;
v___y_640_ = v___y_651_;
v___y_641_ = v___y_650_;
v___y_642_ = v_pullBodyStalled_647_;
v___y_643_ = v___x_662_;
goto v___jp_632_;
}
}
}
v___jp_664_:
{
if (v_handlerRunning_503_ == 0)
{
uint8_t v___x_668_; 
v___x_668_ = 1;
v___y_649_ = v___y_665_;
v___y_650_ = v___y_666_;
v___y_651_ = v___y_667_;
v___y_652_ = v___x_668_;
goto v___jp_648_;
}
else
{
if (v_responseBody_504_ == 0)
{
switch(lean_obj_tag(v_state_663_))
{
case 2:
{
v___y_649_ = v___y_665_;
v___y_650_ = v___y_666_;
v___y_651_ = v___y_667_;
v___y_652_ = v_handlerRunning_503_;
goto v___jp_648_;
}
case 3:
{
v___y_649_ = v___y_665_;
v___y_650_ = v___y_666_;
v___y_651_ = v___y_667_;
v___y_652_ = v_handlerRunning_503_;
goto v___jp_648_;
}
case 4:
{
v___y_649_ = v___y_665_;
v___y_650_ = v___y_666_;
v___y_651_ = v___y_667_;
v___y_652_ = v_handlerRunning_503_;
goto v___jp_648_;
}
case 5:
{
v___y_649_ = v___y_665_;
v___y_650_ = v___y_666_;
v___y_651_ = v___y_667_;
v___y_652_ = v_handlerRunning_503_;
goto v___jp_648_;
}
default: 
{
if (v___y_665_ == 0)
{
v___y_649_ = v___y_665_;
v___y_650_ = v___y_666_;
v___y_651_ = v___y_667_;
v___y_652_ = v___y_667_;
goto v___jp_648_;
}
else
{
v___y_649_ = v___y_665_;
v___y_650_ = v___y_666_;
v___y_651_ = v___y_667_;
v___y_652_ = v___y_665_;
goto v___jp_648_;
}
}
}
}
else
{
v___y_649_ = v___y_665_;
v___y_650_ = v___y_666_;
v___y_651_ = v___y_667_;
v___y_652_ = v_responseBody_504_;
goto v___jp_648_;
}
}
}
v___jp_669_:
{
if (v_pullBodyStalled_647_ == 0)
{
v___y_665_ = v___y_670_;
v___y_666_ = v___y_671_;
v___y_667_ = v_pullBodyStalled_647_;
goto v___jp_664_;
}
else
{
v___y_665_ = v___y_670_;
v___y_666_ = v___y_671_;
v___y_667_ = v___y_671_;
goto v___jp_664_;
}
}
v___jp_672_:
{
lean_object* v_state_676_; 
v_state_676_ = lean_ctor_get(v_reader_645_, 0);
if (lean_obj_tag(v_state_676_) == 3)
{
v___y_670_ = v___y_673_;
v___y_671_ = v___y_674_;
goto v___jp_669_;
}
else
{
if (v___y_675_ == 0)
{
v___y_665_ = v___y_673_;
v___y_666_ = v___y_674_;
v___y_667_ = v___y_674_;
goto v___jp_664_;
}
else
{
v___y_670_ = v___y_673_;
v___y_671_ = v___y_674_;
goto v___jp_669_;
}
}
}
v___jp_677_:
{
lean_object* v_state_680_; 
v_state_680_ = lean_ctor_get(v_reader_645_, 0);
if (lean_obj_tag(v_state_680_) == 3)
{
lean_object* v_body_681_; 
v_body_681_ = lean_ctor_get(v_state_680_, 0);
if (lean_obj_tag(v_body_681_) == 0)
{
lean_object* v_remaining_682_; lean_object* v___x_683_; uint8_t v___x_684_; 
v_remaining_682_ = lean_ctor_get(v_body_681_, 0);
v___x_683_ = lean_unsigned_to_nat(0u);
v___x_684_ = lean_nat_dec_eq(v_remaining_682_, v___x_683_);
if (v___x_684_ == 0)
{
v___y_673_ = v___y_678_;
v___y_674_ = v___y_679_;
v___y_675_ = v___x_684_;
goto v___jp_672_;
}
else
{
v___y_665_ = v___y_678_;
v___y_666_ = v___y_679_;
v___y_667_ = v___y_679_;
goto v___jp_664_;
}
}
else
{
uint8_t v___x_685_; 
v___x_685_ = 0;
v___y_673_ = v___y_678_;
v___y_674_ = v___y_679_;
v___y_675_ = v___x_685_;
goto v___jp_672_;
}
}
else
{
uint8_t v___x_686_; 
v___x_686_ = 0;
v___y_673_ = v___y_678_;
v___y_674_ = v___y_679_;
v___y_675_ = v___x_686_;
goto v___jp_672_;
}
}
v___jp_687_:
{
if (v___y_688_ == 0)
{
v___y_665_ = v___y_688_;
v___y_666_ = v___y_688_;
v___y_667_ = v___y_688_;
goto v___jp_664_;
}
else
{
switch(lean_obj_tag(v_state_663_))
{
case 4:
{
v___y_665_ = v_bodyInterested_499_;
v___y_666_ = v___y_688_;
v___y_667_ = v___y_688_;
goto v___jp_664_;
}
case 5:
{
v___y_665_ = v_bodyInterested_499_;
v___y_666_ = v___y_688_;
v___y_667_ = v___y_688_;
goto v___jp_664_;
}
default: 
{
switch(lean_obj_tag(v_state_663_))
{
case 2:
{
v___y_678_ = v_bodyInterested_499_;
v___y_679_ = v___y_688_;
goto v___jp_677_;
}
case 3:
{
v___y_678_ = v_bodyInterested_499_;
v___y_679_ = v___y_688_;
goto v___jp_677_;
}
case 4:
{
v___y_678_ = v_bodyInterested_499_;
v___y_679_ = v___y_688_;
goto v___jp_677_;
}
case 5:
{
v___y_678_ = v_bodyInterested_499_;
v___y_679_ = v___y_688_;
goto v___jp_677_;
}
default: 
{
uint8_t v___x_689_; 
v___x_689_ = 0;
v___y_673_ = v_bodyInterested_499_;
v___y_674_ = v___y_688_;
v___y_675_ = v___x_689_;
goto v___jp_672_;
}
}
}
}
}
}
v___jp_690_:
{
lean_object* v_state_692_; 
v_state_692_ = lean_ctor_get(v_reader_645_, 0);
if (lean_obj_tag(v_state_692_) == 3)
{
v___y_688_ = v_bodyOpen_498_;
goto v___jp_687_;
}
else
{
if (v___y_691_ == 0)
{
v___y_665_ = v___y_691_;
v___y_666_ = v___y_691_;
v___y_667_ = v___y_691_;
goto v___jp_664_;
}
else
{
v___y_688_ = v_bodyOpen_498_;
goto v___jp_687_;
}
}
}
v___jp_693_:
{
lean_object* v_state_694_; 
v_state_694_ = lean_ctor_get(v_reader_645_, 0);
if (lean_obj_tag(v_state_694_) == 3)
{
lean_object* v_body_695_; 
v_body_695_ = lean_ctor_get(v_state_694_, 0);
if (lean_obj_tag(v_body_695_) == 0)
{
lean_object* v_remaining_696_; lean_object* v___x_697_; uint8_t v___x_698_; 
v_remaining_696_ = lean_ctor_get(v_body_695_, 0);
v___x_697_ = lean_unsigned_to_nat(0u);
v___x_698_ = lean_nat_dec_eq(v_remaining_696_, v___x_697_);
if (v___x_698_ == 0)
{
v___y_691_ = v___x_698_;
goto v___jp_690_;
}
else
{
uint8_t v___x_699_; 
v___x_699_ = 0;
v___y_665_ = v___x_699_;
v___y_666_ = v___x_699_;
v___y_667_ = v___x_699_;
goto v___jp_664_;
}
}
else
{
uint8_t v___x_700_; 
v___x_700_ = 0;
v___y_691_ = v___x_700_;
goto v___jp_690_;
}
}
else
{
uint8_t v___x_701_; 
v___x_701_ = 0;
v___y_691_ = v___x_701_;
goto v___jp_690_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_sources___boxed(lean_object* v_cfg_705_, lean_object* v_s_706_, lean_object* v_bodyOpen_707_, lean_object* v_bodyInterested_708_){
_start:
{
uint8_t v_bodyOpen_boxed_709_; uint8_t v_bodyInterested_boxed_710_; lean_object* v_res_711_; 
v_bodyOpen_boxed_709_ = lean_unbox(v_bodyOpen_707_);
v_bodyInterested_boxed_710_ = lean_unbox(v_bodyInterested_708_);
v_res_711_ = l_Std_Http_Server_Driver_sources(v_cfg_705_, v_s_706_, v_bodyOpen_boxed_709_, v_bodyInterested_boxed_710_);
return v_res_711_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Server_Driver_writesBody(lean_object* v_s_712_, lean_object* v_head_713_, lean_object* v_size_714_){
_start:
{
lean_object* v_machine_715_; lean_object* v_writer_716_; lean_object* v_state_717_; 
v_machine_715_ = lean_ctor_get(v_s_712_, 0);
lean_inc_ref(v_machine_715_);
lean_dec_ref(v_s_712_);
v_writer_716_ = lean_ctor_get(v_machine_715_, 1);
v_state_717_ = lean_ctor_get(v_writer_716_, 0);
if (lean_obj_tag(v_state_717_) == 1)
{
lean_object* v___x_718_; lean_object* v_writer_719_; lean_object* v_framing_720_; 
v___x_718_ = l_Std_Http_Protocol_H1_Machine_sendResponse(v_machine_715_, v_head_713_, v_size_714_);
v_writer_719_ = lean_ctor_get(v___x_718_, 1);
lean_inc_ref(v_writer_719_);
lean_dec_ref(v___x_718_);
v_framing_720_ = lean_ctor_get(v_writer_719_, 1);
lean_inc(v_framing_720_);
lean_dec_ref(v_writer_719_);
if (lean_obj_tag(v_framing_720_) == 2)
{
uint8_t v___x_721_; 
lean_dec_ref_known(v_framing_720_, 1);
v___x_721_ = 0;
return v___x_721_;
}
else
{
uint8_t v___x_722_; 
lean_dec(v_framing_720_);
v___x_722_ = 1;
return v___x_722_;
}
}
else
{
uint8_t v___x_723_; 
lean_dec_ref(v_machine_715_);
lean_dec(v_size_714_);
lean_dec_ref(v_head_713_);
v___x_723_ = 0;
return v___x_723_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_writesBody___boxed(lean_object* v_s_724_, lean_object* v_head_725_, lean_object* v_size_726_){
_start:
{
uint8_t v_res_727_; lean_object* v_r_728_; 
v_res_727_ = l_Std_Http_Server_Driver_writesBody(v_s_724_, v_head_725_, v_size_726_);
v_r_728_ = lean_box(v_res_727_);
return v_r_728_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Server_Driver_peerMayStillSend(lean_object* v_s_729_){
_start:
{
lean_object* v_machine_730_; lean_object* v_timer_731_; uint8_t v_requestEnded_732_; lean_object* v_reader_733_; lean_object* v_error_734_; uint8_t v___y_736_; 
v_machine_730_ = lean_ctor_get(v_s_729_, 0);
v_timer_731_ = lean_ctor_get(v_s_729_, 2);
v_requestEnded_732_ = lean_ctor_get_uint8(v_s_729_, sizeof(void*)*6 + 2);
v_reader_733_ = lean_ctor_get(v_machine_730_, 0);
v_error_734_ = lean_ctor_get(v_machine_730_, 6);
if (lean_obj_tag(v_error_734_) == 0)
{
lean_object* v_input_741_; lean_object* v_state_742_; lean_object* v_array_743_; lean_object* v_idx_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; uint8_t v___x_748_; 
v_input_741_ = lean_ctor_get(v_reader_733_, 1);
v_state_742_ = lean_ctor_get(v_reader_733_, 0);
v_array_743_ = lean_ctor_get(v_input_741_, 0);
v_idx_744_ = lean_ctor_get(v_input_741_, 1);
v___x_745_ = lean_unsigned_to_nat(0u);
v___x_746_ = lean_byte_array_size(v_array_743_);
v___x_747_ = lean_nat_sub(v___x_746_, v_idx_744_);
v___x_748_ = lean_nat_dec_lt(v___x_745_, v___x_747_);
lean_dec(v___x_747_);
if (v___x_748_ == 0)
{
if (lean_obj_tag(v_state_742_) == 3)
{
uint8_t v___x_749_; 
v___x_749_ = 1;
v___y_736_ = v___x_749_;
goto v___jp_735_;
}
else
{
v___y_736_ = v___x_748_;
goto v___jp_735_;
}
}
else
{
v___y_736_ = v___x_748_;
goto v___jp_735_;
}
}
else
{
uint8_t v___x_750_; 
v___x_750_ = 1;
v___y_736_ = v___x_750_;
goto v___jp_735_;
}
v___jp_735_:
{
uint8_t v_peerClosed_737_; 
v_peerClosed_737_ = lean_ctor_get_uint8(v_reader_733_, sizeof(void*)*6);
if (v_peerClosed_737_ == 0)
{
if (v_requestEnded_732_ == 0)
{
uint8_t v___x_738_; 
v___x_738_ = 1;
return v___x_738_;
}
else
{
uint8_t v_inputStopped_739_; 
v_inputStopped_739_ = lean_ctor_get_uint8(v_reader_733_, sizeof(void*)*6 + 1);
if (v_inputStopped_739_ == 0)
{
if (v___y_736_ == 0)
{
if (lean_obj_tag(v_timer_731_) == 2)
{
return v_requestEnded_732_;
}
else
{
return v_peerClosed_737_;
}
}
else
{
return v___y_736_;
}
}
else
{
if (lean_obj_tag(v_timer_731_) == 2)
{
return v_requestEnded_732_;
}
else
{
return v_peerClosed_737_;
}
}
}
}
else
{
uint8_t v___x_740_; 
v___x_740_ = 0;
return v___x_740_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_peerMayStillSend___boxed(lean_object* v_s_751_){
_start:
{
uint8_t v_res_752_; lean_object* v_r_753_; 
v_res_752_ = l_Std_Http_Server_Driver_peerMayStillSend(v_s_751_);
lean_dec_ref(v_s_751_);
v_r_753_ = lean_box(v_res_752_);
return v_r_753_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_needsWrittenOutput(lean_object* v_x_754_){
_start:
{
switch(lean_obj_tag(v_x_754_))
{
case 0:
{
lean_object* v_head_755_; uint8_t v_method_756_; uint8_t v___x_757_; 
v_head_755_ = lean_ctor_get(v_x_754_, 0);
v_method_756_ = lean_ctor_get_uint8(v_head_755_, sizeof(void*)*2);
v___x_757_ = l_Std_Http_Method_isSafe(v_method_756_);
if (v___x_757_ == 0)
{
uint8_t v___x_758_; 
v___x_758_ = 1;
return v___x_758_;
}
else
{
uint8_t v___x_759_; 
v___x_759_ = 0;
return v___x_759_;
}
}
case 7:
{
uint8_t v___x_760_; 
v___x_760_ = 1;
return v___x_760_;
}
default: 
{
uint8_t v___x_761_; 
v___x_761_ = 0;
return v___x_761_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_needsWrittenOutput___boxed(lean_object* v_x_762_){
_start:
{
uint8_t v_res_763_; lean_object* v_r_764_; 
v_res_763_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_needsWrittenOutput(v_x_762_);
lean_dec(v_x_762_);
v_r_764_ = lean_box(v_res_763_);
return v_r_764_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_finish(lean_object* v_s_778_, lean_object* v_cmds_779_){
_start:
{
lean_object* v_machine_780_; lean_object* v_timer_781_; lean_object* v_inputWanted_782_; uint8_t v_handlerRunning_783_; uint8_t v_responseBody_784_; lean_object* v_pendingHead_785_; uint8_t v_requestEnded_786_; lean_object* v_dateSecond_787_; lean_object* v___x_789_; uint8_t v_isShared_790_; uint8_t v_isSharedCheck_798_; 
v_machine_780_ = lean_ctor_get(v_s_778_, 0);
v_timer_781_ = lean_ctor_get(v_s_778_, 2);
v_inputWanted_782_ = lean_ctor_get(v_s_778_, 3);
v_handlerRunning_783_ = lean_ctor_get_uint8(v_s_778_, sizeof(void*)*6);
v_responseBody_784_ = lean_ctor_get_uint8(v_s_778_, sizeof(void*)*6 + 1);
v_pendingHead_785_ = lean_ctor_get(v_s_778_, 4);
v_requestEnded_786_ = lean_ctor_get_uint8(v_s_778_, sizeof(void*)*6 + 2);
v_dateSecond_787_ = lean_ctor_get(v_s_778_, 5);
v_isSharedCheck_798_ = !lean_is_exclusive(v_s_778_);
if (v_isSharedCheck_798_ == 0)
{
lean_object* v_unused_799_; 
v_unused_799_ = lean_ctor_get(v_s_778_, 1);
lean_dec(v_unused_799_);
v___x_789_ = v_s_778_;
v_isShared_790_ = v_isSharedCheck_798_;
goto v_resetjp_788_;
}
else
{
lean_inc(v_dateSecond_787_);
lean_inc(v_pendingHead_785_);
lean_inc(v_inputWanted_782_);
lean_inc(v_timer_781_);
lean_inc(v_machine_780_);
lean_dec(v_s_778_);
v___x_789_ = lean_box(0);
v_isShared_790_ = v_isSharedCheck_798_;
goto v_resetjp_788_;
}
v_resetjp_788_:
{
lean_object* v___x_791_; lean_object* v___x_793_; 
v___x_791_ = lean_box(4);
if (v_isShared_790_ == 0)
{
lean_ctor_set(v___x_789_, 1, v___x_791_);
v___x_793_ = v___x_789_;
goto v_reusejp_792_;
}
else
{
lean_object* v_reuseFailAlloc_797_; 
v_reuseFailAlloc_797_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_797_, 0, v_machine_780_);
lean_ctor_set(v_reuseFailAlloc_797_, 1, v___x_791_);
lean_ctor_set(v_reuseFailAlloc_797_, 2, v_timer_781_);
lean_ctor_set(v_reuseFailAlloc_797_, 3, v_inputWanted_782_);
lean_ctor_set(v_reuseFailAlloc_797_, 4, v_pendingHead_785_);
lean_ctor_set(v_reuseFailAlloc_797_, 5, v_dateSecond_787_);
lean_ctor_set_uint8(v_reuseFailAlloc_797_, sizeof(void*)*6, v_handlerRunning_783_);
lean_ctor_set_uint8(v_reuseFailAlloc_797_, sizeof(void*)*6 + 1, v_responseBody_784_);
lean_ctor_set_uint8(v_reuseFailAlloc_797_, sizeof(void*)*6 + 2, v_requestEnded_786_);
v___x_793_ = v_reuseFailAlloc_797_;
goto v_reusejp_792_;
}
v_reusejp_792_:
{
lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v___x_796_; 
v___x_794_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_finish___closed__2));
v___x_795_ = l_Array_append___redArg(v_cmds_779_, v___x_794_);
v___x_796_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_796_, 0, v___x_793_);
lean_ctor_set(v___x_796_, 1, v___x_795_);
return v___x_796_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_abortWith(lean_object* v_s_800_, lean_object* v_status_801_, lean_object* v_cmds_802_){
_start:
{
lean_object* v_machine_803_; lean_object* v_stage_804_; lean_object* v_timer_805_; lean_object* v_inputWanted_806_; uint8_t v_responseBody_807_; lean_object* v_pendingHead_808_; uint8_t v_requestEnded_809_; lean_object* v_dateSecond_810_; lean_object* v___x_812_; uint8_t v_isShared_813_; uint8_t v_isSharedCheck_823_; 
v_machine_803_ = lean_ctor_get(v_s_800_, 0);
v_stage_804_ = lean_ctor_get(v_s_800_, 1);
v_timer_805_ = lean_ctor_get(v_s_800_, 2);
v_inputWanted_806_ = lean_ctor_get(v_s_800_, 3);
v_responseBody_807_ = lean_ctor_get_uint8(v_s_800_, sizeof(void*)*6 + 1);
v_pendingHead_808_ = lean_ctor_get(v_s_800_, 4);
v_requestEnded_809_ = lean_ctor_get_uint8(v_s_800_, sizeof(void*)*6 + 2);
v_dateSecond_810_ = lean_ctor_get(v_s_800_, 5);
v_isSharedCheck_823_ = !lean_is_exclusive(v_s_800_);
if (v_isSharedCheck_823_ == 0)
{
v___x_812_ = v_s_800_;
v_isShared_813_ = v_isSharedCheck_823_;
goto v_resetjp_811_;
}
else
{
lean_inc(v_dateSecond_810_);
lean_inc(v_pendingHead_808_);
lean_inc(v_inputWanted_806_);
lean_inc(v_timer_805_);
lean_inc(v_stage_804_);
lean_inc(v_machine_803_);
lean_dec(v_s_800_);
v___x_812_ = lean_box(0);
v_isShared_813_ = v_isSharedCheck_823_;
goto v_resetjp_811_;
}
v_resetjp_811_:
{
lean_object* v___x_814_; uint8_t v___x_815_; lean_object* v___x_817_; 
v___x_814_ = l_Std_Http_Protocol_H1_Machine_closeWithError(v_machine_803_, v_status_801_);
v___x_815_ = 0;
if (v_isShared_813_ == 0)
{
lean_ctor_set(v___x_812_, 0, v___x_814_);
v___x_817_ = v___x_812_;
goto v_reusejp_816_;
}
else
{
lean_object* v_reuseFailAlloc_822_; 
v_reuseFailAlloc_822_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_822_, 0, v___x_814_);
lean_ctor_set(v_reuseFailAlloc_822_, 1, v_stage_804_);
lean_ctor_set(v_reuseFailAlloc_822_, 2, v_timer_805_);
lean_ctor_set(v_reuseFailAlloc_822_, 3, v_inputWanted_806_);
lean_ctor_set(v_reuseFailAlloc_822_, 4, v_pendingHead_808_);
lean_ctor_set(v_reuseFailAlloc_822_, 5, v_dateSecond_810_);
lean_ctor_set_uint8(v_reuseFailAlloc_822_, sizeof(void*)*6 + 2, v_requestEnded_809_);
v___x_817_ = v_reuseFailAlloc_822_;
goto v_reusejp_816_;
}
v_reusejp_816_:
{
lean_ctor_set_uint8(v___x_817_, sizeof(void*)*6, v___x_815_);
lean_ctor_set_uint8(v___x_817_, sizeof(void*)*6 + 1, v___x_815_);
if (v_responseBody_807_ == 0)
{
lean_object* v___x_818_; 
v___x_818_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_818_, 0, v___x_817_);
lean_ctor_set(v___x_818_, 1, v_cmds_802_);
return v___x_818_;
}
else
{
lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; 
v___x_819_ = lean_box(9);
v___x_820_ = lean_array_push(v_cmds_802_, v___x_819_);
v___x_821_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_821_, 0, v___x_817_);
lean_ctor_set(v___x_821_, 1, v___x_820_);
return v___x_821_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_endPass(lean_object* v_s_824_, lean_object* v_cmds_825_){
_start:
{
uint8_t v___y_827_; lean_object* v___y_828_; lean_object* v___y_829_; uint8_t v___y_830_; lean_object* v___y_831_; uint8_t v___y_832_; lean_object* v___y_833_; lean_object* v___y_834_; lean_object* v___y_835_; lean_object* v___y_836_; uint8_t v___y_840_; lean_object* v___y_841_; lean_object* v___y_842_; uint8_t v___y_843_; lean_object* v___y_844_; lean_object* v___y_845_; uint8_t v___y_846_; lean_object* v___y_847_; lean_object* v___y_848_; uint8_t v___y_851_; lean_object* v___y_852_; lean_object* v___y_853_; uint8_t v___y_854_; lean_object* v___y_855_; lean_object* v___y_856_; uint8_t v___y_857_; lean_object* v___y_858_; lean_object* v___y_859_; uint8_t v___y_862_; lean_object* v___y_863_; lean_object* v___y_864_; uint8_t v___y_865_; lean_object* v___y_866_; lean_object* v___y_867_; uint8_t v___y_868_; lean_object* v___y_869_; lean_object* v___y_870_; uint8_t v___y_871_; uint8_t v___y_873_; lean_object* v___y_874_; lean_object* v___y_875_; lean_object* v_state_876_; uint8_t v___y_877_; lean_object* v___y_878_; uint8_t v___y_879_; lean_object* v___y_880_; lean_object* v___y_881_; lean_object* v___y_882_; uint8_t v___y_883_; uint8_t v___y_885_; lean_object* v___y_886_; lean_object* v___y_887_; lean_object* v_reader_888_; uint8_t v___y_889_; lean_object* v___y_890_; lean_object* v___y_891_; uint8_t v___y_892_; lean_object* v___y_893_; lean_object* v___y_894_; lean_object* v_machine_901_; lean_object* v_timer_902_; lean_object* v_inputWanted_903_; uint8_t v_handlerRunning_904_; uint8_t v_responseBody_905_; lean_object* v_pendingHead_906_; uint8_t v_requestEnded_907_; lean_object* v_dateSecond_908_; lean_object* v_snd_909_; lean_object* v_pendingHead_918_; 
v_pendingHead_918_ = lean_ctor_get(v_s_824_, 4);
lean_inc(v_pendingHead_918_);
if (lean_obj_tag(v_pendingHead_918_) == 0)
{
lean_object* v_machine_919_; lean_object* v_timer_920_; lean_object* v_inputWanted_921_; uint8_t v_handlerRunning_922_; uint8_t v_responseBody_923_; uint8_t v_requestEnded_924_; lean_object* v_dateSecond_925_; 
v_machine_919_ = lean_ctor_get(v_s_824_, 0);
lean_inc_ref(v_machine_919_);
v_timer_920_ = lean_ctor_get(v_s_824_, 2);
lean_inc(v_timer_920_);
v_inputWanted_921_ = lean_ctor_get(v_s_824_, 3);
lean_inc(v_inputWanted_921_);
v_handlerRunning_922_ = lean_ctor_get_uint8(v_s_824_, sizeof(void*)*6);
v_responseBody_923_ = lean_ctor_get_uint8(v_s_824_, sizeof(void*)*6 + 1);
v_requestEnded_924_ = lean_ctor_get_uint8(v_s_824_, sizeof(void*)*6 + 2);
v_dateSecond_925_ = lean_ctor_get(v_s_824_, 5);
lean_inc(v_dateSecond_925_);
lean_dec_ref(v_s_824_);
v_machine_901_ = v_machine_919_;
v_timer_902_ = v_timer_920_;
v_inputWanted_903_ = v_inputWanted_921_;
v_handlerRunning_904_ = v_handlerRunning_922_;
v_responseBody_905_ = v_responseBody_923_;
v_pendingHead_906_ = v_pendingHead_918_;
v_requestEnded_907_ = v_requestEnded_924_;
v_dateSecond_908_ = v_dateSecond_925_;
v_snd_909_ = v_cmds_825_;
goto v___jp_900_;
}
else
{
lean_object* v_machine_926_; lean_object* v_timer_927_; lean_object* v_inputWanted_928_; uint8_t v_responseBody_929_; uint8_t v_requestEnded_930_; lean_object* v_dateSecond_931_; lean_object* v_val_932_; lean_object* v___x_934_; uint8_t v_isShared_935_; uint8_t v_isSharedCheck_942_; 
v_machine_926_ = lean_ctor_get(v_s_824_, 0);
lean_inc_ref(v_machine_926_);
v_timer_927_ = lean_ctor_get(v_s_824_, 2);
lean_inc(v_timer_927_);
v_inputWanted_928_ = lean_ctor_get(v_s_824_, 3);
lean_inc(v_inputWanted_928_);
v_responseBody_929_ = lean_ctor_get_uint8(v_s_824_, sizeof(void*)*6 + 1);
v_requestEnded_930_ = lean_ctor_get_uint8(v_s_824_, sizeof(void*)*6 + 2);
v_dateSecond_931_ = lean_ctor_get(v_s_824_, 5);
lean_inc(v_dateSecond_931_);
lean_dec_ref(v_s_824_);
v_val_932_ = lean_ctor_get(v_pendingHead_918_, 0);
v_isSharedCheck_942_ = !lean_is_exclusive(v_pendingHead_918_);
if (v_isSharedCheck_942_ == 0)
{
v___x_934_ = v_pendingHead_918_;
v_isShared_935_ = v_isSharedCheck_942_;
goto v_resetjp_933_;
}
else
{
lean_inc(v_val_932_);
lean_dec(v_pendingHead_918_);
v___x_934_ = lean_box(0);
v_isShared_935_ = v_isSharedCheck_942_;
goto v_resetjp_933_;
}
v_resetjp_933_:
{
uint8_t v___x_936_; lean_object* v___x_937_; lean_object* v___x_939_; 
v___x_936_ = 1;
v___x_937_ = lean_box(0);
if (v_isShared_935_ == 0)
{
lean_ctor_set_tag(v___x_934_, 3);
v___x_939_ = v___x_934_;
goto v_reusejp_938_;
}
else
{
lean_object* v_reuseFailAlloc_941_; 
v_reuseFailAlloc_941_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_941_, 0, v_val_932_);
v___x_939_ = v_reuseFailAlloc_941_;
goto v_reusejp_938_;
}
v_reusejp_938_:
{
lean_object* v___x_940_; 
v___x_940_ = lean_array_push(v_cmds_825_, v___x_939_);
v_machine_901_ = v_machine_926_;
v_timer_902_ = v_timer_927_;
v_inputWanted_903_ = v_inputWanted_928_;
v_handlerRunning_904_ = v___x_936_;
v_responseBody_905_ = v_responseBody_929_;
v_pendingHead_906_ = v___x_937_;
v_requestEnded_907_ = v_requestEnded_930_;
v_dateSecond_908_ = v_dateSecond_931_;
v_snd_909_ = v___x_940_;
goto v___jp_900_;
}
}
}
v___jp_826_:
{
lean_object* v___x_837_; lean_object* v___x_838_; 
lean_inc(v___y_836_);
v___x_837_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_837_, 0, v___y_829_);
lean_ctor_set(v___x_837_, 1, v___y_836_);
lean_ctor_set(v___x_837_, 2, v___y_833_);
lean_ctor_set(v___x_837_, 3, v___y_828_);
lean_ctor_set(v___x_837_, 4, v___y_835_);
lean_ctor_set(v___x_837_, 5, v___y_834_);
lean_ctor_set_uint8(v___x_837_, sizeof(void*)*6, v___y_827_);
lean_ctor_set_uint8(v___x_837_, sizeof(void*)*6 + 1, v___y_830_);
lean_ctor_set_uint8(v___x_837_, sizeof(void*)*6 + 2, v___y_832_);
v___x_838_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_838_, 0, v___x_837_);
lean_ctor_set(v___x_838_, 1, v___y_831_);
return v___x_838_;
}
v___jp_839_:
{
lean_object* v___x_849_; 
v___x_849_ = lean_box(0);
v___y_827_ = v___y_840_;
v___y_828_ = v___y_841_;
v___y_829_ = v___y_842_;
v___y_830_ = v___y_843_;
v___y_831_ = v___y_844_;
v___y_832_ = v___y_846_;
v___y_833_ = v___y_845_;
v___y_834_ = v___y_848_;
v___y_835_ = v___y_847_;
v___y_836_ = v___x_849_;
goto v___jp_826_;
}
v___jp_850_:
{
lean_object* v___x_860_; 
v___x_860_ = lean_box(3);
v___y_827_ = v___y_851_;
v___y_828_ = v___y_852_;
v___y_829_ = v___y_853_;
v___y_830_ = v___y_854_;
v___y_831_ = v___y_855_;
v___y_832_ = v___y_857_;
v___y_833_ = v___y_856_;
v___y_834_ = v___y_859_;
v___y_835_ = v___y_858_;
v___y_836_ = v___x_860_;
goto v___jp_826_;
}
v___jp_861_:
{
if (v___y_871_ == 0)
{
v___y_840_ = v___y_862_;
v___y_841_ = v___y_863_;
v___y_842_ = v___y_864_;
v___y_843_ = v___y_865_;
v___y_844_ = v___y_866_;
v___y_845_ = v___y_867_;
v___y_846_ = v___y_868_;
v___y_847_ = v___y_869_;
v___y_848_ = v___y_870_;
goto v___jp_839_;
}
else
{
v___y_851_ = v___y_862_;
v___y_852_ = v___y_863_;
v___y_853_ = v___y_864_;
v___y_854_ = v___y_865_;
v___y_855_ = v___y_866_;
v___y_856_ = v___y_867_;
v___y_857_ = v___y_868_;
v___y_858_ = v___y_869_;
v___y_859_ = v___y_870_;
goto v___jp_850_;
}
}
v___jp_872_:
{
if (lean_obj_tag(v_state_876_) == 3)
{
lean_dec_ref_known(v_state_876_, 1);
v___y_851_ = v___y_873_;
v___y_852_ = v___y_874_;
v___y_853_ = v___y_875_;
v___y_854_ = v___y_877_;
v___y_855_ = v___y_878_;
v___y_856_ = v___y_880_;
v___y_857_ = v___y_879_;
v___y_858_ = v___y_882_;
v___y_859_ = v___y_881_;
goto v___jp_850_;
}
else
{
lean_dec(v_state_876_);
v___y_862_ = v___y_873_;
v___y_863_ = v___y_874_;
v___y_864_ = v___y_875_;
v___y_865_ = v___y_877_;
v___y_866_ = v___y_878_;
v___y_867_ = v___y_880_;
v___y_868_ = v___y_879_;
v___y_869_ = v___y_882_;
v___y_870_ = v___y_881_;
v___y_871_ = v___y_883_;
goto v___jp_861_;
}
}
v___jp_884_:
{
lean_object* v_state_895_; 
v_state_895_ = lean_ctor_get(v_reader_888_, 0);
lean_inc(v_state_895_);
lean_dec_ref(v_reader_888_);
if (lean_obj_tag(v_state_895_) == 3)
{
lean_object* v_body_896_; 
v_body_896_ = lean_ctor_get(v_state_895_, 0);
lean_inc(v_body_896_);
lean_dec_ref_known(v_state_895_, 1);
if (lean_obj_tag(v_body_896_) == 0)
{
lean_object* v_remaining_897_; lean_object* v___x_898_; uint8_t v___x_899_; 
v_remaining_897_ = lean_ctor_get(v_body_896_, 0);
lean_inc(v_remaining_897_);
lean_dec_ref_known(v_body_896_, 1);
v___x_898_ = lean_unsigned_to_nat(0u);
v___x_899_ = lean_nat_dec_eq(v_remaining_897_, v___x_898_);
lean_dec(v_remaining_897_);
if (v___x_899_ == 0)
{
v___y_851_ = v___y_885_;
v___y_852_ = v___y_886_;
v___y_853_ = v___y_887_;
v___y_854_ = v___y_889_;
v___y_855_ = v___y_890_;
v___y_856_ = v___y_891_;
v___y_857_ = v___y_892_;
v___y_858_ = v___y_893_;
v___y_859_ = v___y_894_;
goto v___jp_850_;
}
else
{
v___y_862_ = v___y_885_;
v___y_863_ = v___y_886_;
v___y_864_ = v___y_887_;
v___y_865_ = v___y_889_;
v___y_866_ = v___y_890_;
v___y_867_ = v___y_891_;
v___y_868_ = v___y_892_;
v___y_869_ = v___y_893_;
v___y_870_ = v___y_894_;
v___y_871_ = v___y_889_;
goto v___jp_861_;
}
}
else
{
lean_dec(v_body_896_);
v___y_851_ = v___y_885_;
v___y_852_ = v___y_886_;
v___y_853_ = v___y_887_;
v___y_854_ = v___y_889_;
v___y_855_ = v___y_890_;
v___y_856_ = v___y_891_;
v___y_857_ = v___y_892_;
v___y_858_ = v___y_893_;
v___y_859_ = v___y_894_;
goto v___jp_850_;
}
}
else
{
v___y_873_ = v___y_885_;
v___y_874_ = v___y_886_;
v___y_875_ = v___y_887_;
v_state_876_ = v_state_895_;
v___y_877_ = v___y_889_;
v___y_878_ = v___y_890_;
v___y_879_ = v___y_892_;
v___y_880_ = v___y_891_;
v___y_881_ = v___y_894_;
v___y_882_ = v___y_893_;
v___y_883_ = v___y_889_;
goto v___jp_872_;
}
}
v___jp_900_:
{
if (lean_obj_tag(v_inputWanted_903_) == 0)
{
if (v_handlerRunning_904_ == 0)
{
if (v_responseBody_905_ == 0)
{
lean_object* v_writer_910_; lean_object* v_state_911_; 
v_writer_910_ = lean_ctor_get(v_machine_901_, 1);
v_state_911_ = lean_ctor_get(v_writer_910_, 0);
switch(lean_obj_tag(v_state_911_))
{
case 4:
{
v___y_840_ = v_handlerRunning_904_;
v___y_841_ = v_inputWanted_903_;
v___y_842_ = v_machine_901_;
v___y_843_ = v_responseBody_905_;
v___y_844_ = v_snd_909_;
v___y_845_ = v_timer_902_;
v___y_846_ = v_requestEnded_907_;
v___y_847_ = v_pendingHead_906_;
v___y_848_ = v_dateSecond_908_;
goto v___jp_839_;
}
case 5:
{
v___y_840_ = v_handlerRunning_904_;
v___y_841_ = v_inputWanted_903_;
v___y_842_ = v_machine_901_;
v___y_843_ = v_responseBody_905_;
v___y_844_ = v_snd_909_;
v___y_845_ = v_timer_902_;
v___y_846_ = v_requestEnded_907_;
v___y_847_ = v_pendingHead_906_;
v___y_848_ = v_dateSecond_908_;
goto v___jp_839_;
}
default: 
{
switch(lean_obj_tag(v_state_911_))
{
case 2:
{
lean_object* v_reader_912_; 
v_reader_912_ = lean_ctor_get(v_machine_901_, 0);
lean_inc_ref(v_reader_912_);
v___y_885_ = v_handlerRunning_904_;
v___y_886_ = v_inputWanted_903_;
v___y_887_ = v_machine_901_;
v_reader_888_ = v_reader_912_;
v___y_889_ = v_responseBody_905_;
v___y_890_ = v_snd_909_;
v___y_891_ = v_timer_902_;
v___y_892_ = v_requestEnded_907_;
v___y_893_ = v_pendingHead_906_;
v___y_894_ = v_dateSecond_908_;
goto v___jp_884_;
}
case 3:
{
lean_object* v_reader_913_; 
v_reader_913_ = lean_ctor_get(v_machine_901_, 0);
lean_inc_ref(v_reader_913_);
v___y_885_ = v_handlerRunning_904_;
v___y_886_ = v_inputWanted_903_;
v___y_887_ = v_machine_901_;
v_reader_888_ = v_reader_913_;
v___y_889_ = v_responseBody_905_;
v___y_890_ = v_snd_909_;
v___y_891_ = v_timer_902_;
v___y_892_ = v_requestEnded_907_;
v___y_893_ = v_pendingHead_906_;
v___y_894_ = v_dateSecond_908_;
goto v___jp_884_;
}
case 4:
{
lean_object* v_reader_914_; 
v_reader_914_ = lean_ctor_get(v_machine_901_, 0);
lean_inc_ref(v_reader_914_);
v___y_885_ = v_handlerRunning_904_;
v___y_886_ = v_inputWanted_903_;
v___y_887_ = v_machine_901_;
v_reader_888_ = v_reader_914_;
v___y_889_ = v_responseBody_905_;
v___y_890_ = v_snd_909_;
v___y_891_ = v_timer_902_;
v___y_892_ = v_requestEnded_907_;
v___y_893_ = v_pendingHead_906_;
v___y_894_ = v_dateSecond_908_;
goto v___jp_884_;
}
case 5:
{
lean_object* v_reader_915_; 
v_reader_915_ = lean_ctor_get(v_machine_901_, 0);
lean_inc_ref(v_reader_915_);
v___y_885_ = v_handlerRunning_904_;
v___y_886_ = v_inputWanted_903_;
v___y_887_ = v_machine_901_;
v_reader_888_ = v_reader_915_;
v___y_889_ = v_responseBody_905_;
v___y_890_ = v_snd_909_;
v___y_891_ = v_timer_902_;
v___y_892_ = v_requestEnded_907_;
v___y_893_ = v_pendingHead_906_;
v___y_894_ = v_dateSecond_908_;
goto v___jp_884_;
}
default: 
{
lean_object* v_reader_916_; lean_object* v_state_917_; 
v_reader_916_ = lean_ctor_get(v_machine_901_, 0);
v_state_917_ = lean_ctor_get(v_reader_916_, 0);
lean_inc(v_state_917_);
v___y_873_ = v_handlerRunning_904_;
v___y_874_ = v_inputWanted_903_;
v___y_875_ = v_machine_901_;
v_state_876_ = v_state_917_;
v___y_877_ = v_responseBody_905_;
v___y_878_ = v_snd_909_;
v___y_879_ = v_requestEnded_907_;
v___y_880_ = v_timer_902_;
v___y_881_ = v_dateSecond_908_;
v___y_882_ = v_pendingHead_906_;
v___y_883_ = v_responseBody_905_;
goto v___jp_872_;
}
}
}
}
}
else
{
v___y_851_ = v_handlerRunning_904_;
v___y_852_ = v_inputWanted_903_;
v___y_853_ = v_machine_901_;
v___y_854_ = v_responseBody_905_;
v___y_855_ = v_snd_909_;
v___y_856_ = v_timer_902_;
v___y_857_ = v_requestEnded_907_;
v___y_858_ = v_pendingHead_906_;
v___y_859_ = v_dateSecond_908_;
goto v___jp_850_;
}
}
else
{
v___y_851_ = v_handlerRunning_904_;
v___y_852_ = v_inputWanted_903_;
v___y_853_ = v_machine_901_;
v___y_854_ = v_responseBody_905_;
v___y_855_ = v_snd_909_;
v___y_856_ = v_timer_902_;
v___y_857_ = v_requestEnded_907_;
v___y_858_ = v_pendingHead_906_;
v___y_859_ = v_dateSecond_908_;
goto v___jp_850_;
}
}
else
{
v___y_851_ = v_handlerRunning_904_;
v___y_852_ = v_inputWanted_903_;
v___y_853_ = v_machine_901_;
v___y_854_ = v_responseBody_905_;
v___y_855_ = v_snd_909_;
v___y_856_ = v_timer_902_;
v___y_857_ = v_requestEnded_907_;
v___y_858_ = v_pendingHead_906_;
v___y_859_ = v_dateSecond_908_;
goto v___jp_850_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents(lean_object* v_cfg_969_, lean_object* v_now_970_, lean_object* v_s_971_, lean_object* v_cmds_972_, lean_object* v_x_973_){
_start:
{
lean_object* v___y_975_; 
if (lean_obj_tag(v_x_973_) == 0)
{
lean_object* v___x_1004_; 
v___x_1004_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_endPass(v_s_971_, v_cmds_972_);
return v___x_1004_;
}
else
{
lean_object* v_head_1005_; 
v_head_1005_ = lean_ctor_get(v_x_973_, 0);
lean_inc(v_head_1005_);
switch(lean_obj_tag(v_head_1005_))
{
case 0:
{
lean_object* v_tail_1006_; lean_object* v_head_1007_; lean_object* v___x_1009_; uint8_t v_isShared_1010_; uint8_t v_isSharedCheck_1046_; 
v_tail_1006_ = lean_ctor_get(v_x_973_, 1);
lean_inc(v_tail_1006_);
lean_dec_ref_known(v_x_973_, 2);
v_head_1007_ = lean_ctor_get(v_head_1005_, 0);
v_isSharedCheck_1046_ = !lean_is_exclusive(v_head_1005_);
if (v_isSharedCheck_1046_ == 0)
{
v___x_1009_ = v_head_1005_;
v_isShared_1010_ = v_isSharedCheck_1046_;
goto v_resetjp_1008_;
}
else
{
lean_inc(v_head_1007_);
lean_dec(v_head_1005_);
v___x_1009_ = lean_box(0);
v_isShared_1010_ = v_isSharedCheck_1046_;
goto v_resetjp_1008_;
}
v_resetjp_1008_:
{
lean_object* v_machine_1011_; lean_object* v_stage_1012_; lean_object* v_inputWanted_1013_; uint8_t v_handlerRunning_1014_; uint8_t v_responseBody_1015_; lean_object* v_dateSecond_1016_; lean_object* v___x_1018_; uint8_t v_isShared_1019_; uint8_t v_isSharedCheck_1043_; 
v_machine_1011_ = lean_ctor_get(v_s_971_, 0);
v_stage_1012_ = lean_ctor_get(v_s_971_, 1);
v_inputWanted_1013_ = lean_ctor_get(v_s_971_, 3);
v_handlerRunning_1014_ = lean_ctor_get_uint8(v_s_971_, sizeof(void*)*6);
v_responseBody_1015_ = lean_ctor_get_uint8(v_s_971_, sizeof(void*)*6 + 1);
v_dateSecond_1016_ = lean_ctor_get(v_s_971_, 5);
v_isSharedCheck_1043_ = !lean_is_exclusive(v_s_971_);
if (v_isSharedCheck_1043_ == 0)
{
lean_object* v_unused_1044_; lean_object* v_unused_1045_; 
v_unused_1044_ = lean_ctor_get(v_s_971_, 4);
lean_dec(v_unused_1044_);
v_unused_1045_ = lean_ctor_get(v_s_971_, 2);
lean_dec(v_unused_1045_);
v___x_1018_ = v_s_971_;
v_isShared_1019_ = v_isSharedCheck_1043_;
goto v_resetjp_1017_;
}
else
{
lean_inc(v_dateSecond_1016_);
lean_inc(v_inputWanted_1013_);
lean_inc(v_stage_1012_);
lean_inc(v_machine_1011_);
lean_dec(v_s_971_);
v___x_1018_ = lean_box(0);
v_isShared_1019_ = v_isSharedCheck_1043_;
goto v_resetjp_1017_;
}
v_resetjp_1017_:
{
lean_object* v_lingeringTimeout_1020_; lean_object* v___x_1022_; 
v_lingeringTimeout_1020_ = lean_ctor_get(v_cfg_969_, 4);
lean_inc(v_lingeringTimeout_1020_);
if (v_isShared_1010_ == 0)
{
lean_ctor_set_tag(v___x_1009_, 2);
lean_ctor_set(v___x_1009_, 0, v_lingeringTimeout_1020_);
v___x_1022_ = v___x_1009_;
goto v_reusejp_1021_;
}
else
{
lean_object* v_reuseFailAlloc_1042_; 
v_reuseFailAlloc_1042_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1042_, 0, v_lingeringTimeout_1020_);
v___x_1022_ = v_reuseFailAlloc_1042_;
goto v_reusejp_1021_;
}
v_reusejp_1021_:
{
lean_object* v___x_1023_; uint8_t v___x_1024_; lean_object* v_s_1026_; 
lean_inc(v_head_1007_);
v___x_1023_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1023_, 0, v_head_1007_);
v___x_1024_ = 0;
if (v_isShared_1019_ == 0)
{
lean_ctor_set(v___x_1018_, 4, v___x_1023_);
lean_ctor_set(v___x_1018_, 2, v___x_1022_);
v_s_1026_ = v___x_1018_;
goto v_reusejp_1025_;
}
else
{
lean_object* v_reuseFailAlloc_1041_; 
v_reuseFailAlloc_1041_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1041_, 0, v_machine_1011_);
lean_ctor_set(v_reuseFailAlloc_1041_, 1, v_stage_1012_);
lean_ctor_set(v_reuseFailAlloc_1041_, 2, v___x_1022_);
lean_ctor_set(v_reuseFailAlloc_1041_, 3, v_inputWanted_1013_);
lean_ctor_set(v_reuseFailAlloc_1041_, 4, v___x_1023_);
lean_ctor_set(v_reuseFailAlloc_1041_, 5, v_dateSecond_1016_);
lean_ctor_set_uint8(v_reuseFailAlloc_1041_, sizeof(void*)*6, v_handlerRunning_1014_);
lean_ctor_set_uint8(v_reuseFailAlloc_1041_, sizeof(void*)*6 + 1, v_responseBody_1015_);
v_s_1026_ = v_reuseFailAlloc_1041_;
goto v_reusejp_1025_;
}
v_reusejp_1025_:
{
uint8_t v___x_1027_; uint8_t v___x_1028_; lean_object* v___x_1029_; 
lean_ctor_set_uint8(v_s_1026_, sizeof(void*)*6 + 2, v___x_1024_);
v___x_1027_ = 0;
v___x_1028_ = 1;
v___x_1029_ = l_Std_Http_Protocol_H1_Message_Head_getSize(v___x_1027_, v_head_1007_, v___x_1028_);
lean_dec(v_head_1007_);
if (lean_obj_tag(v___x_1029_) == 0)
{
v_s_971_ = v_s_1026_;
v_x_973_ = v_tail_1006_;
goto _start;
}
else
{
lean_object* v_val_1031_; lean_object* v___x_1033_; uint8_t v_isShared_1034_; uint8_t v_isSharedCheck_1040_; 
v_val_1031_ = lean_ctor_get(v___x_1029_, 0);
v_isSharedCheck_1040_ = !lean_is_exclusive(v___x_1029_);
if (v_isSharedCheck_1040_ == 0)
{
v___x_1033_ = v___x_1029_;
v_isShared_1034_ = v_isSharedCheck_1040_;
goto v_resetjp_1032_;
}
else
{
lean_inc(v_val_1031_);
lean_dec(v___x_1029_);
v___x_1033_ = lean_box(0);
v_isShared_1034_ = v_isSharedCheck_1040_;
goto v_resetjp_1032_;
}
v_resetjp_1032_:
{
lean_object* v___x_1036_; 
if (v_isShared_1034_ == 0)
{
lean_ctor_set_tag(v___x_1033_, 5);
v___x_1036_ = v___x_1033_;
goto v_reusejp_1035_;
}
else
{
lean_object* v_reuseFailAlloc_1039_; 
v_reuseFailAlloc_1039_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1039_, 0, v_val_1031_);
v___x_1036_ = v_reuseFailAlloc_1039_;
goto v_reusejp_1035_;
}
v_reusejp_1035_:
{
lean_object* v___x_1037_; 
v___x_1037_ = lean_array_push(v_cmds_972_, v___x_1036_);
v_s_971_ = v_s_1026_;
v_cmds_972_ = v___x_1037_;
v_x_973_ = v_tail_1006_;
goto _start;
}
}
}
}
}
}
}
}
case 1:
{
lean_object* v_tail_1047_; lean_object* v_size_1048_; lean_object* v___x_1050_; uint8_t v_isShared_1051_; uint8_t v_isSharedCheck_1072_; 
v_tail_1047_ = lean_ctor_get(v_x_973_, 1);
lean_inc(v_tail_1047_);
lean_dec_ref_known(v_x_973_, 2);
v_size_1048_ = lean_ctor_get(v_head_1005_, 0);
v_isSharedCheck_1072_ = !lean_is_exclusive(v_head_1005_);
if (v_isSharedCheck_1072_ == 0)
{
v___x_1050_ = v_head_1005_;
v_isShared_1051_ = v_isSharedCheck_1072_;
goto v_resetjp_1049_;
}
else
{
lean_inc(v_size_1048_);
lean_dec(v_head_1005_);
v___x_1050_ = lean_box(0);
v_isShared_1051_ = v_isSharedCheck_1072_;
goto v_resetjp_1049_;
}
v_resetjp_1049_:
{
lean_object* v_machine_1052_; lean_object* v_stage_1053_; lean_object* v_timer_1054_; uint8_t v_handlerRunning_1055_; uint8_t v_responseBody_1056_; lean_object* v_pendingHead_1057_; uint8_t v_requestEnded_1058_; lean_object* v_dateSecond_1059_; lean_object* v___x_1061_; uint8_t v_isShared_1062_; uint8_t v_isSharedCheck_1070_; 
v_machine_1052_ = lean_ctor_get(v_s_971_, 0);
v_stage_1053_ = lean_ctor_get(v_s_971_, 1);
v_timer_1054_ = lean_ctor_get(v_s_971_, 2);
v_handlerRunning_1055_ = lean_ctor_get_uint8(v_s_971_, sizeof(void*)*6);
v_responseBody_1056_ = lean_ctor_get_uint8(v_s_971_, sizeof(void*)*6 + 1);
v_pendingHead_1057_ = lean_ctor_get(v_s_971_, 4);
v_requestEnded_1058_ = lean_ctor_get_uint8(v_s_971_, sizeof(void*)*6 + 2);
v_dateSecond_1059_ = lean_ctor_get(v_s_971_, 5);
v_isSharedCheck_1070_ = !lean_is_exclusive(v_s_971_);
if (v_isSharedCheck_1070_ == 0)
{
lean_object* v_unused_1071_; 
v_unused_1071_ = lean_ctor_get(v_s_971_, 3);
lean_dec(v_unused_1071_);
v___x_1061_ = v_s_971_;
v_isShared_1062_ = v_isSharedCheck_1070_;
goto v_resetjp_1060_;
}
else
{
lean_inc(v_dateSecond_1059_);
lean_inc(v_pendingHead_1057_);
lean_inc(v_timer_1054_);
lean_inc(v_stage_1053_);
lean_inc(v_machine_1052_);
lean_dec(v_s_971_);
v___x_1061_ = lean_box(0);
v_isShared_1062_ = v_isSharedCheck_1070_;
goto v_resetjp_1060_;
}
v_resetjp_1060_:
{
lean_object* v___x_1064_; 
if (v_isShared_1051_ == 0)
{
v___x_1064_ = v___x_1050_;
goto v_reusejp_1063_;
}
else
{
lean_object* v_reuseFailAlloc_1069_; 
v_reuseFailAlloc_1069_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1069_, 0, v_size_1048_);
v___x_1064_ = v_reuseFailAlloc_1069_;
goto v_reusejp_1063_;
}
v_reusejp_1063_:
{
lean_object* v___x_1066_; 
if (v_isShared_1062_ == 0)
{
lean_ctor_set(v___x_1061_, 3, v___x_1064_);
v___x_1066_ = v___x_1061_;
goto v_reusejp_1065_;
}
else
{
lean_object* v_reuseFailAlloc_1068_; 
v_reuseFailAlloc_1068_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1068_, 0, v_machine_1052_);
lean_ctor_set(v_reuseFailAlloc_1068_, 1, v_stage_1053_);
lean_ctor_set(v_reuseFailAlloc_1068_, 2, v_timer_1054_);
lean_ctor_set(v_reuseFailAlloc_1068_, 3, v___x_1064_);
lean_ctor_set(v_reuseFailAlloc_1068_, 4, v_pendingHead_1057_);
lean_ctor_set(v_reuseFailAlloc_1068_, 5, v_dateSecond_1059_);
lean_ctor_set_uint8(v_reuseFailAlloc_1068_, sizeof(void*)*6, v_handlerRunning_1055_);
lean_ctor_set_uint8(v_reuseFailAlloc_1068_, sizeof(void*)*6 + 1, v_responseBody_1056_);
lean_ctor_set_uint8(v_reuseFailAlloc_1068_, sizeof(void*)*6 + 2, v_requestEnded_1058_);
v___x_1066_ = v_reuseFailAlloc_1068_;
goto v_reusejp_1065_;
}
v_reusejp_1065_:
{
v_s_971_ = v___x_1066_;
v_x_973_ = v_tail_1047_;
goto _start;
}
}
}
}
}
case 2:
{
lean_object* v_err_1073_; 
lean_dec_ref_known(v_x_973_, 2);
v_err_1073_ = lean_ctor_get(v_head_1005_, 0);
lean_inc(v_err_1073_);
lean_dec_ref_known(v_head_1005_, 1);
switch(lean_obj_tag(v_err_1073_))
{
case 0:
{
lean_object* v___x_1074_; 
v___x_1074_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__1));
v___y_975_ = v___x_1074_;
goto v___jp_974_;
}
case 1:
{
lean_object* v___x_1075_; 
v___x_1075_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__2));
v___y_975_ = v___x_1075_;
goto v___jp_974_;
}
case 2:
{
lean_object* v___x_1076_; 
v___x_1076_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__3));
v___y_975_ = v___x_1076_;
goto v___jp_974_;
}
case 3:
{
lean_object* v___x_1077_; 
v___x_1077_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__4));
v___y_975_ = v___x_1077_;
goto v___jp_974_;
}
case 4:
{
lean_object* v___x_1078_; 
v___x_1078_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__5));
v___y_975_ = v___x_1078_;
goto v___jp_974_;
}
case 5:
{
lean_object* v___x_1079_; 
v___x_1079_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__6));
v___y_975_ = v___x_1079_;
goto v___jp_974_;
}
case 6:
{
lean_object* v___x_1080_; 
v___x_1080_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__7));
v___y_975_ = v___x_1080_;
goto v___jp_974_;
}
case 7:
{
lean_object* v___x_1081_; 
v___x_1081_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__8));
v___y_975_ = v___x_1081_;
goto v___jp_974_;
}
case 8:
{
lean_object* v___x_1082_; 
v___x_1082_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__9));
v___y_975_ = v___x_1082_;
goto v___jp_974_;
}
case 9:
{
lean_object* v___x_1083_; 
v___x_1083_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__10));
v___y_975_ = v___x_1083_;
goto v___jp_974_;
}
case 10:
{
lean_object* v___x_1084_; 
v___x_1084_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__11));
v___y_975_ = v___x_1084_;
goto v___jp_974_;
}
case 11:
{
lean_object* v___x_1085_; 
v___x_1085_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__12));
v___y_975_ = v___x_1085_;
goto v___jp_974_;
}
case 12:
{
lean_object* v___x_1086_; 
v___x_1086_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__13));
v___y_975_ = v___x_1086_;
goto v___jp_974_;
}
default: 
{
lean_object* v_message_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; 
v_message_1087_ = lean_ctor_get(v_err_1073_, 0);
lean_inc_ref(v_message_1087_);
lean_dec_ref_known(v_err_1073_, 1);
v___x_1088_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__14));
v___x_1089_ = lean_string_append(v___x_1088_, v_message_1087_);
lean_dec_ref(v_message_1087_);
v___y_975_ = v___x_1089_;
goto v___jp_974_;
}
}
}
case 4:
{
lean_object* v_tail_1090_; lean_object* v_machine_1091_; lean_object* v_stage_1092_; lean_object* v_timer_1093_; lean_object* v_inputWanted_1094_; uint8_t v_handlerRunning_1095_; uint8_t v_responseBody_1096_; lean_object* v_pendingHead_1097_; lean_object* v_dateSecond_1098_; lean_object* v___x_1100_; uint8_t v_isShared_1101_; uint8_t v_isSharedCheck_1109_; 
v_tail_1090_ = lean_ctor_get(v_x_973_, 1);
lean_inc(v_tail_1090_);
lean_dec_ref_known(v_x_973_, 2);
v_machine_1091_ = lean_ctor_get(v_s_971_, 0);
v_stage_1092_ = lean_ctor_get(v_s_971_, 1);
v_timer_1093_ = lean_ctor_get(v_s_971_, 2);
v_inputWanted_1094_ = lean_ctor_get(v_s_971_, 3);
v_handlerRunning_1095_ = lean_ctor_get_uint8(v_s_971_, sizeof(void*)*6);
v_responseBody_1096_ = lean_ctor_get_uint8(v_s_971_, sizeof(void*)*6 + 1);
v_pendingHead_1097_ = lean_ctor_get(v_s_971_, 4);
v_dateSecond_1098_ = lean_ctor_get(v_s_971_, 5);
v_isSharedCheck_1109_ = !lean_is_exclusive(v_s_971_);
if (v_isSharedCheck_1109_ == 0)
{
v___x_1100_ = v_s_971_;
v_isShared_1101_ = v_isSharedCheck_1109_;
goto v_resetjp_1099_;
}
else
{
lean_inc(v_dateSecond_1098_);
lean_inc(v_pendingHead_1097_);
lean_inc(v_inputWanted_1094_);
lean_inc(v_timer_1093_);
lean_inc(v_stage_1092_);
lean_inc(v_machine_1091_);
lean_dec(v_s_971_);
v___x_1100_ = lean_box(0);
v_isShared_1101_ = v_isSharedCheck_1109_;
goto v_resetjp_1099_;
}
v_resetjp_1099_:
{
lean_object* v___x_1102_; lean_object* v_cmds_1103_; uint8_t v___x_1104_; lean_object* v___x_1106_; 
v___x_1102_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__16));
v_cmds_1103_ = lean_array_push(v_cmds_972_, v___x_1102_);
v___x_1104_ = 1;
if (v_isShared_1101_ == 0)
{
v___x_1106_ = v___x_1100_;
goto v_reusejp_1105_;
}
else
{
lean_object* v_reuseFailAlloc_1108_; 
v_reuseFailAlloc_1108_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1108_, 0, v_machine_1091_);
lean_ctor_set(v_reuseFailAlloc_1108_, 1, v_stage_1092_);
lean_ctor_set(v_reuseFailAlloc_1108_, 2, v_timer_1093_);
lean_ctor_set(v_reuseFailAlloc_1108_, 3, v_inputWanted_1094_);
lean_ctor_set(v_reuseFailAlloc_1108_, 4, v_pendingHead_1097_);
lean_ctor_set(v_reuseFailAlloc_1108_, 5, v_dateSecond_1098_);
lean_ctor_set_uint8(v_reuseFailAlloc_1108_, sizeof(void*)*6, v_handlerRunning_1095_);
lean_ctor_set_uint8(v_reuseFailAlloc_1108_, sizeof(void*)*6 + 1, v_responseBody_1096_);
v___x_1106_ = v_reuseFailAlloc_1108_;
goto v_reusejp_1105_;
}
v_reusejp_1105_:
{
lean_ctor_set_uint8(v___x_1106_, sizeof(void*)*6 + 2, v___x_1104_);
v_s_971_ = v___x_1106_;
v_cmds_972_ = v_cmds_1103_;
v_x_973_ = v_tail_1090_;
goto _start;
}
}
}
case 6:
{
lean_object* v_tail_1110_; lean_object* v_machine_1111_; lean_object* v_stage_1112_; lean_object* v_inputWanted_1113_; lean_object* v_pendingHead_1114_; uint8_t v_requestEnded_1115_; lean_object* v_dateSecond_1116_; lean_object* v___x_1118_; uint8_t v_isShared_1119_; uint8_t v_isSharedCheck_1139_; 
v_tail_1110_ = lean_ctor_get(v_x_973_, 1);
lean_inc(v_tail_1110_);
lean_dec_ref_known(v_x_973_, 2);
v_machine_1111_ = lean_ctor_get(v_s_971_, 0);
v_stage_1112_ = lean_ctor_get(v_s_971_, 1);
v_inputWanted_1113_ = lean_ctor_get(v_s_971_, 3);
v_pendingHead_1114_ = lean_ctor_get(v_s_971_, 4);
v_requestEnded_1115_ = lean_ctor_get_uint8(v_s_971_, sizeof(void*)*6 + 2);
v_dateSecond_1116_ = lean_ctor_get(v_s_971_, 5);
v_isSharedCheck_1139_ = !lean_is_exclusive(v_s_971_);
if (v_isSharedCheck_1139_ == 0)
{
lean_object* v_unused_1140_; 
v_unused_1140_ = lean_ctor_get(v_s_971_, 2);
lean_dec(v_unused_1140_);
v___x_1118_ = v_s_971_;
v_isShared_1119_ = v_isSharedCheck_1139_;
goto v_resetjp_1117_;
}
else
{
lean_inc(v_dateSecond_1116_);
lean_inc(v_pendingHead_1114_);
lean_inc(v_inputWanted_1113_);
lean_inc(v_stage_1112_);
lean_inc(v_machine_1111_);
lean_dec(v_s_971_);
v___x_1118_ = lean_box(0);
v_isShared_1119_ = v_isSharedCheck_1139_;
goto v_resetjp_1117_;
}
v_resetjp_1117_:
{
lean_object* v___y_1121_; lean_object* v_reader_1129_; lean_object* v_input_1130_; lean_object* v_array_1131_; lean_object* v_idx_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; uint8_t v___x_1136_; 
v_reader_1129_ = lean_ctor_get(v_machine_1111_, 0);
v_input_1130_ = lean_ctor_get(v_reader_1129_, 1);
v_array_1131_ = lean_ctor_get(v_input_1130_, 0);
v_idx_1132_ = lean_ctor_get(v_input_1130_, 1);
v___x_1133_ = lean_unsigned_to_nat(0u);
v___x_1134_ = lean_byte_array_size(v_array_1131_);
v___x_1135_ = lean_nat_sub(v___x_1134_, v_idx_1132_);
v___x_1136_ = lean_nat_dec_lt(v___x_1133_, v___x_1135_);
lean_dec(v___x_1135_);
if (v___x_1136_ == 0)
{
lean_object* v___x_1137_; 
v___x_1137_ = lean_box(0);
v___y_1121_ = v___x_1137_;
goto v___jp_1120_;
}
else
{
lean_object* v___x_1138_; 
v___x_1138_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_headerDeadline(v_cfg_969_, v_now_970_);
v___y_1121_ = v___x_1138_;
goto v___jp_1120_;
}
v___jp_1120_:
{
lean_object* v___x_1122_; lean_object* v_cmds_1123_; uint8_t v___x_1124_; lean_object* v___x_1126_; 
v___x_1122_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__17));
v_cmds_1123_ = l_Array_append___redArg(v_cmds_972_, v___x_1122_);
v___x_1124_ = 0;
if (v_isShared_1119_ == 0)
{
lean_ctor_set(v___x_1118_, 2, v___y_1121_);
v___x_1126_ = v___x_1118_;
goto v_reusejp_1125_;
}
else
{
lean_object* v_reuseFailAlloc_1128_; 
v_reuseFailAlloc_1128_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1128_, 0, v_machine_1111_);
lean_ctor_set(v_reuseFailAlloc_1128_, 1, v_stage_1112_);
lean_ctor_set(v_reuseFailAlloc_1128_, 2, v___y_1121_);
lean_ctor_set(v_reuseFailAlloc_1128_, 3, v_inputWanted_1113_);
lean_ctor_set(v_reuseFailAlloc_1128_, 4, v_pendingHead_1114_);
lean_ctor_set(v_reuseFailAlloc_1128_, 5, v_dateSecond_1116_);
lean_ctor_set_uint8(v_reuseFailAlloc_1128_, sizeof(void*)*6 + 2, v_requestEnded_1115_);
v___x_1126_ = v_reuseFailAlloc_1128_;
goto v_reusejp_1125_;
}
v_reusejp_1125_:
{
lean_ctor_set_uint8(v___x_1126_, sizeof(void*)*6, v___x_1124_);
lean_ctor_set_uint8(v___x_1126_, sizeof(void*)*6 + 1, v___x_1124_);
v_s_971_ = v___x_1126_;
v_cmds_972_ = v_cmds_1123_;
v_x_973_ = v_tail_1110_;
goto _start;
}
}
}
}
case 7:
{
lean_object* v_pendingHead_1141_; 
v_pendingHead_1141_ = lean_ctor_get(v_s_971_, 4);
lean_inc(v_pendingHead_1141_);
if (lean_obj_tag(v_pendingHead_1141_) == 0)
{
lean_object* v_tail_1142_; 
v_tail_1142_ = lean_ctor_get(v_x_973_, 1);
lean_inc(v_tail_1142_);
lean_dec_ref_known(v_x_973_, 2);
v_x_973_ = v_tail_1142_;
goto _start;
}
else
{
lean_object* v_tail_1144_; lean_object* v___x_1146_; uint8_t v_isShared_1147_; uint8_t v_isSharedCheck_1178_; 
v_tail_1144_ = lean_ctor_get(v_x_973_, 1);
v_isSharedCheck_1178_ = !lean_is_exclusive(v_x_973_);
if (v_isSharedCheck_1178_ == 0)
{
lean_object* v_unused_1179_; 
v_unused_1179_ = lean_ctor_get(v_x_973_, 0);
lean_dec(v_unused_1179_);
v___x_1146_ = v_x_973_;
v_isShared_1147_ = v_isSharedCheck_1178_;
goto v_resetjp_1145_;
}
else
{
lean_inc(v_tail_1144_);
lean_dec(v_x_973_);
v___x_1146_ = lean_box(0);
v_isShared_1147_ = v_isSharedCheck_1178_;
goto v_resetjp_1145_;
}
v_resetjp_1145_:
{
lean_object* v_machine_1148_; lean_object* v_timer_1149_; lean_object* v_inputWanted_1150_; uint8_t v_handlerRunning_1151_; uint8_t v_responseBody_1152_; uint8_t v_requestEnded_1153_; lean_object* v_dateSecond_1154_; lean_object* v___x_1156_; uint8_t v_isShared_1157_; uint8_t v_isSharedCheck_1175_; 
v_machine_1148_ = lean_ctor_get(v_s_971_, 0);
v_timer_1149_ = lean_ctor_get(v_s_971_, 2);
v_inputWanted_1150_ = lean_ctor_get(v_s_971_, 3);
v_handlerRunning_1151_ = lean_ctor_get_uint8(v_s_971_, sizeof(void*)*6);
v_responseBody_1152_ = lean_ctor_get_uint8(v_s_971_, sizeof(void*)*6 + 1);
v_requestEnded_1153_ = lean_ctor_get_uint8(v_s_971_, sizeof(void*)*6 + 2);
v_dateSecond_1154_ = lean_ctor_get(v_s_971_, 5);
v_isSharedCheck_1175_ = !lean_is_exclusive(v_s_971_);
if (v_isSharedCheck_1175_ == 0)
{
lean_object* v_unused_1176_; lean_object* v_unused_1177_; 
v_unused_1176_ = lean_ctor_get(v_s_971_, 4);
lean_dec(v_unused_1176_);
v_unused_1177_ = lean_ctor_get(v_s_971_, 1);
lean_dec(v_unused_1177_);
v___x_1156_ = v_s_971_;
v_isShared_1157_ = v_isSharedCheck_1175_;
goto v_resetjp_1155_;
}
else
{
lean_inc(v_dateSecond_1154_);
lean_inc(v_inputWanted_1150_);
lean_inc(v_timer_1149_);
lean_inc(v_machine_1148_);
lean_dec(v_s_971_);
v___x_1156_ = lean_box(0);
v_isShared_1157_ = v_isSharedCheck_1175_;
goto v_resetjp_1155_;
}
v_resetjp_1155_:
{
lean_object* v_val_1158_; lean_object* v___x_1159_; lean_object* v___x_1161_; 
v_val_1158_ = lean_ctor_get(v_pendingHead_1141_, 0);
lean_inc(v_val_1158_);
v___x_1159_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1159_, 0, v_tail_1144_);
lean_inc_ref(v_pendingHead_1141_);
if (v_isShared_1157_ == 0)
{
lean_ctor_set(v___x_1156_, 1, v___x_1159_);
v___x_1161_ = v___x_1156_;
goto v_reusejp_1160_;
}
else
{
lean_object* v_reuseFailAlloc_1174_; 
v_reuseFailAlloc_1174_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1174_, 0, v_machine_1148_);
lean_ctor_set(v_reuseFailAlloc_1174_, 1, v___x_1159_);
lean_ctor_set(v_reuseFailAlloc_1174_, 2, v_timer_1149_);
lean_ctor_set(v_reuseFailAlloc_1174_, 3, v_inputWanted_1150_);
lean_ctor_set(v_reuseFailAlloc_1174_, 4, v_pendingHead_1141_);
lean_ctor_set(v_reuseFailAlloc_1174_, 5, v_dateSecond_1154_);
v___x_1161_ = v_reuseFailAlloc_1174_;
goto v_reusejp_1160_;
}
v_reusejp_1160_:
{
lean_object* v___x_1163_; uint8_t v_isShared_1164_; uint8_t v_isSharedCheck_1172_; 
v_isSharedCheck_1172_ = !lean_is_exclusive(v_pendingHead_1141_);
if (v_isSharedCheck_1172_ == 0)
{
lean_object* v_unused_1173_; 
v_unused_1173_ = lean_ctor_get(v_pendingHead_1141_, 0);
lean_dec(v_unused_1173_);
v___x_1163_ = v_pendingHead_1141_;
v_isShared_1164_ = v_isSharedCheck_1172_;
goto v_resetjp_1162_;
}
else
{
lean_dec(v_pendingHead_1141_);
v___x_1163_ = lean_box(0);
v_isShared_1164_ = v_isSharedCheck_1172_;
goto v_resetjp_1162_;
}
v_resetjp_1162_:
{
lean_object* v___x_1166_; 
lean_ctor_set_uint8(v___x_1161_, sizeof(void*)*6, v_handlerRunning_1151_);
lean_ctor_set_uint8(v___x_1161_, sizeof(void*)*6 + 1, v_responseBody_1152_);
lean_ctor_set_uint8(v___x_1161_, sizeof(void*)*6 + 2, v_requestEnded_1153_);
if (v_isShared_1164_ == 0)
{
lean_ctor_set_tag(v___x_1163_, 4);
v___x_1166_ = v___x_1163_;
goto v_reusejp_1165_;
}
else
{
lean_object* v_reuseFailAlloc_1171_; 
v_reuseFailAlloc_1171_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1171_, 0, v_val_1158_);
v___x_1166_ = v_reuseFailAlloc_1171_;
goto v_reusejp_1165_;
}
v_reusejp_1165_:
{
lean_object* v___x_1167_; lean_object* v___x_1169_; 
v___x_1167_ = lean_array_push(v_cmds_972_, v___x_1166_);
if (v_isShared_1147_ == 0)
{
lean_ctor_set_tag(v___x_1146_, 0);
lean_ctor_set(v___x_1146_, 1, v___x_1167_);
lean_ctor_set(v___x_1146_, 0, v___x_1161_);
v___x_1169_ = v___x_1146_;
goto v_reusejp_1168_;
}
else
{
lean_object* v_reuseFailAlloc_1170_; 
v_reuseFailAlloc_1170_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1170_, 0, v___x_1161_);
lean_ctor_set(v_reuseFailAlloc_1170_, 1, v___x_1167_);
v___x_1169_ = v_reuseFailAlloc_1170_;
goto v_reusejp_1168_;
}
v_reusejp_1168_:
{
return v___x_1169_;
}
}
}
}
}
}
}
}
default: 
{
lean_object* v_tail_1180_; 
lean_dec(v_head_1005_);
v_tail_1180_ = lean_ctor_get(v_x_973_, 1);
lean_inc(v_tail_1180_);
lean_dec_ref_known(v_x_973_, 2);
v_x_973_ = v_tail_1180_;
goto _start;
}
}
}
v___jp_974_:
{
lean_object* v_machine_976_; lean_object* v_stage_977_; lean_object* v_timer_978_; uint8_t v_handlerRunning_979_; uint8_t v_responseBody_980_; uint8_t v_requestEnded_981_; lean_object* v_dateSecond_982_; lean_object* v___x_984_; uint8_t v_isShared_985_; uint8_t v_isSharedCheck_1001_; 
v_machine_976_ = lean_ctor_get(v_s_971_, 0);
v_stage_977_ = lean_ctor_get(v_s_971_, 1);
v_timer_978_ = lean_ctor_get(v_s_971_, 2);
v_handlerRunning_979_ = lean_ctor_get_uint8(v_s_971_, sizeof(void*)*6);
v_responseBody_980_ = lean_ctor_get_uint8(v_s_971_, sizeof(void*)*6 + 1);
v_requestEnded_981_ = lean_ctor_get_uint8(v_s_971_, sizeof(void*)*6 + 2);
v_dateSecond_982_ = lean_ctor_get(v_s_971_, 5);
v_isSharedCheck_1001_ = !lean_is_exclusive(v_s_971_);
if (v_isSharedCheck_1001_ == 0)
{
lean_object* v_unused_1002_; lean_object* v_unused_1003_; 
v_unused_1002_ = lean_ctor_get(v_s_971_, 4);
lean_dec(v_unused_1002_);
v_unused_1003_ = lean_ctor_get(v_s_971_, 3);
lean_dec(v_unused_1003_);
v___x_984_ = v_s_971_;
v_isShared_985_ = v_isSharedCheck_1001_;
goto v_resetjp_983_;
}
else
{
lean_inc(v_dateSecond_982_);
lean_inc(v_timer_978_);
lean_inc(v_stage_977_);
lean_inc(v_machine_976_);
lean_dec(v_s_971_);
v___x_984_ = lean_box(0);
v_isShared_985_ = v_isSharedCheck_1001_;
goto v_resetjp_983_;
}
v_resetjp_983_:
{
lean_object* v___x_986_; lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v_cmds_995_; lean_object* v___x_996_; lean_object* v___x_998_; 
lean_inc_ref(v___y_975_);
v___x_986_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_986_, 0, v___y_975_);
v___x_987_ = lean_alloc_ctor(11, 1, 0);
lean_ctor_set(v___x_987_, 0, v___x_986_);
v___x_988_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___closed__0));
v___x_989_ = lean_string_append(v___x_988_, v___y_975_);
lean_dec_ref(v___y_975_);
v___x_990_ = lean_alloc_ctor(7, 1, 0);
lean_ctor_set(v___x_990_, 0, v___x_989_);
v___x_991_ = lean_unsigned_to_nat(2u);
v___x_992_ = lean_mk_empty_array_with_capacity(v___x_991_);
v___x_993_ = lean_array_push(v___x_992_, v___x_987_);
v___x_994_ = lean_array_push(v___x_993_, v___x_990_);
v_cmds_995_ = l_Array_append___redArg(v_cmds_972_, v___x_994_);
lean_dec_ref(v___x_994_);
v___x_996_ = lean_box(0);
if (v_isShared_985_ == 0)
{
lean_ctor_set(v___x_984_, 4, v___x_996_);
lean_ctor_set(v___x_984_, 3, v___x_996_);
v___x_998_ = v___x_984_;
goto v_reusejp_997_;
}
else
{
lean_object* v_reuseFailAlloc_1000_; 
v_reuseFailAlloc_1000_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1000_, 0, v_machine_976_);
lean_ctor_set(v_reuseFailAlloc_1000_, 1, v_stage_977_);
lean_ctor_set(v_reuseFailAlloc_1000_, 2, v_timer_978_);
lean_ctor_set(v_reuseFailAlloc_1000_, 3, v___x_996_);
lean_ctor_set(v_reuseFailAlloc_1000_, 4, v___x_996_);
lean_ctor_set(v_reuseFailAlloc_1000_, 5, v_dateSecond_982_);
lean_ctor_set_uint8(v_reuseFailAlloc_1000_, sizeof(void*)*6, v_handlerRunning_979_);
lean_ctor_set_uint8(v_reuseFailAlloc_1000_, sizeof(void*)*6 + 1, v_responseBody_980_);
lean_ctor_set_uint8(v_reuseFailAlloc_1000_, sizeof(void*)*6 + 2, v_requestEnded_981_);
v___x_998_ = v_reuseFailAlloc_1000_;
goto v_reusejp_997_;
}
v_reusejp_997_:
{
lean_object* v___x_999_; 
v___x_999_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_endPass(v___x_998_, v_cmds_995_);
return v___x_999_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___boxed(lean_object* v_cfg_1182_, lean_object* v_now_1183_, lean_object* v_s_1184_, lean_object* v_cmds_1185_, lean_object* v_x_1186_){
_start:
{
lean_object* v_res_1187_; 
v_res_1187_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents(v_cfg_1182_, v_now_1183_, v_s_1184_, v_cmds_1185_, v_x_1186_);
lean_dec(v_now_1183_);
lean_dec_ref(v_cfg_1182_);
return v_res_1187_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass_spec__0(lean_object* v_as_1188_, size_t v_i_1189_, size_t v_stop_1190_){
_start:
{
uint8_t v___x_1191_; 
v___x_1191_ = lean_usize_dec_eq(v_i_1189_, v_stop_1190_);
if (v___x_1191_ == 0)
{
lean_object* v___x_1192_; uint8_t v___x_1193_; 
v___x_1192_ = lean_array_uget_borrowed(v_as_1188_, v_i_1189_);
v___x_1193_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_needsWrittenOutput(v___x_1192_);
if (v___x_1193_ == 0)
{
size_t v___x_1194_; size_t v___x_1195_; 
v___x_1194_ = ((size_t)1ULL);
v___x_1195_ = lean_usize_add(v_i_1189_, v___x_1194_);
v_i_1189_ = v___x_1195_;
goto _start;
}
else
{
return v___x_1193_;
}
}
else
{
uint8_t v___x_1197_; 
v___x_1197_ = 0;
return v___x_1197_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass_spec__0___boxed(lean_object* v_as_1198_, lean_object* v_i_1199_, lean_object* v_stop_1200_){
_start:
{
size_t v_i_boxed_1201_; size_t v_stop_boxed_1202_; uint8_t v_res_1203_; lean_object* v_r_1204_; 
v_i_boxed_1201_ = lean_unbox_usize(v_i_1199_);
lean_dec(v_i_1199_);
v_stop_boxed_1202_ = lean_unbox_usize(v_stop_1200_);
lean_dec(v_stop_1200_);
v_res_1203_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass_spec__0(v_as_1198_, v_i_boxed_1201_, v_stop_boxed_1202_);
lean_dec_ref(v_as_1198_);
v_r_1204_ = lean_box(v_res_1203_);
return v_r_1204_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass(lean_object* v_s_1207_){
_start:
{
lean_object* v_machine_1208_; lean_object* v_timer_1209_; lean_object* v_inputWanted_1210_; uint8_t v_handlerRunning_1211_; uint8_t v_responseBody_1212_; lean_object* v_pendingHead_1213_; uint8_t v_requestEnded_1214_; lean_object* v_dateSecond_1215_; lean_object* v___y_1217_; lean_object* v___y_1218_; lean_object* v___y_1219_; lean_object* v_reader_1224_; lean_object* v_writer_1225_; lean_object* v_state_1226_; uint8_t v___x_1227_; 
v_machine_1208_ = lean_ctor_get(v_s_1207_, 0);
v_timer_1209_ = lean_ctor_get(v_s_1207_, 2);
v_inputWanted_1210_ = lean_ctor_get(v_s_1207_, 3);
v_handlerRunning_1211_ = lean_ctor_get_uint8(v_s_1207_, sizeof(void*)*6);
v_responseBody_1212_ = lean_ctor_get_uint8(v_s_1207_, sizeof(void*)*6 + 1);
v_pendingHead_1213_ = lean_ctor_get(v_s_1207_, 4);
v_requestEnded_1214_ = lean_ctor_get_uint8(v_s_1207_, sizeof(void*)*6 + 2);
v_dateSecond_1215_ = lean_ctor_get(v_s_1207_, 5);
v_reader_1224_ = lean_ctor_get(v_machine_1208_, 0);
v_writer_1225_ = lean_ctor_get(v_machine_1208_, 1);
v_state_1226_ = lean_ctor_get(v_reader_1224_, 0);
v___x_1227_ = 0;
if (lean_obj_tag(v_state_1226_) == 6)
{
lean_object* v_state_1246_; 
v_state_1246_ = lean_ctor_get(v_writer_1225_, 0);
if (lean_obj_tag(v_state_1246_) == 5)
{
lean_object* v_outputData_1247_; lean_object* v_size_1248_; lean_object* v___x_1249_; uint8_t v___x_1250_; 
v_outputData_1247_ = lean_ctor_get(v_writer_1225_, 4);
v_size_1248_ = lean_ctor_get(v_outputData_1247_, 1);
v___x_1249_ = lean_unsigned_to_nat(0u);
v___x_1250_ = lean_nat_dec_eq(v_size_1248_, v___x_1249_);
if (v___x_1250_ == 0)
{
lean_inc(v_dateSecond_1215_);
lean_inc(v_pendingHead_1213_);
lean_inc(v_inputWanted_1210_);
lean_inc(v_timer_1209_);
lean_inc_ref(v_machine_1208_);
lean_dec_ref(v_s_1207_);
goto v___jp_1228_;
}
else
{
lean_object* v___x_1251_; lean_object* v___x_1252_; 
v___x_1251_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1252_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_finish(v_s_1207_, v___x_1251_);
return v___x_1252_;
}
}
else
{
lean_inc(v_dateSecond_1215_);
lean_inc(v_pendingHead_1213_);
lean_inc(v_inputWanted_1210_);
lean_inc(v_timer_1209_);
lean_inc_ref(v_machine_1208_);
lean_dec_ref(v_s_1207_);
goto v___jp_1228_;
}
}
else
{
lean_inc(v_dateSecond_1215_);
lean_inc(v_pendingHead_1213_);
lean_inc(v_inputWanted_1210_);
lean_inc(v_timer_1209_);
lean_inc_ref(v_machine_1208_);
lean_dec_ref(v_s_1207_);
goto v___jp_1228_;
}
v___jp_1216_:
{
lean_object* v___x_1220_; lean_object* v___x_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; 
v___x_1220_ = lean_array_to_list(v___y_1218_);
v___x_1221_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1221_, 0, v___x_1220_);
v___x_1222_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_1222_, 0, v___y_1217_);
lean_ctor_set(v___x_1222_, 1, v___x_1221_);
lean_ctor_set(v___x_1222_, 2, v_timer_1209_);
lean_ctor_set(v___x_1222_, 3, v_inputWanted_1210_);
lean_ctor_set(v___x_1222_, 4, v_pendingHead_1213_);
lean_ctor_set(v___x_1222_, 5, v_dateSecond_1215_);
lean_ctor_set_uint8(v___x_1222_, sizeof(void*)*6, v_handlerRunning_1211_);
lean_ctor_set_uint8(v___x_1222_, sizeof(void*)*6 + 1, v_responseBody_1212_);
lean_ctor_set_uint8(v___x_1222_, sizeof(void*)*6 + 2, v_requestEnded_1214_);
v___x_1223_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1223_, 0, v___x_1222_);
lean_ctor_set(v___x_1223_, 1, v___y_1219_);
return v___x_1223_;
}
v___jp_1228_:
{
lean_object* v___x_1229_; lean_object* v_snd_1230_; lean_object* v_fst_1231_; lean_object* v_events_1232_; lean_object* v_output_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v_cmds_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; uint8_t v___x_1240_; 
v___x_1229_ = l_Std_Http_Protocol_H1_Machine_step(v___x_1227_, v_machine_1208_);
v_snd_1230_ = lean_ctor_get(v___x_1229_, 1);
lean_inc(v_snd_1230_);
v_fst_1231_ = lean_ctor_get(v___x_1229_, 0);
lean_inc(v_fst_1231_);
lean_dec_ref(v___x_1229_);
v_events_1232_ = lean_ctor_get(v_snd_1230_, 0);
lean_inc_ref(v_events_1232_);
v_output_1233_ = lean_ctor_get(v_snd_1230_, 1);
lean_inc_ref(v_output_1233_);
lean_dec(v_snd_1230_);
v___x_1234_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1234_, 0, v_output_1233_);
v___x_1235_ = lean_unsigned_to_nat(1u);
v___x_1236_ = lean_mk_empty_array_with_capacity(v___x_1235_);
v_cmds_1237_ = lean_array_push(v___x_1236_, v___x_1234_);
v___x_1238_ = lean_unsigned_to_nat(0u);
v___x_1239_ = lean_array_get_size(v_events_1232_);
v___x_1240_ = lean_nat_dec_lt(v___x_1238_, v___x_1239_);
if (v___x_1240_ == 0)
{
v___y_1217_ = v_fst_1231_;
v___y_1218_ = v_events_1232_;
v___y_1219_ = v_cmds_1237_;
goto v___jp_1216_;
}
else
{
if (v___x_1240_ == 0)
{
v___y_1217_ = v_fst_1231_;
v___y_1218_ = v_events_1232_;
v___y_1219_ = v_cmds_1237_;
goto v___jp_1216_;
}
else
{
size_t v___x_1241_; size_t v___x_1242_; uint8_t v___x_1243_; 
v___x_1241_ = ((size_t)0ULL);
v___x_1242_ = lean_usize_of_nat(v___x_1239_);
v___x_1243_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass_spec__0(v_events_1232_, v___x_1241_, v___x_1242_);
if (v___x_1243_ == 0)
{
v___y_1217_ = v_fst_1231_;
v___y_1218_ = v_events_1232_;
v___y_1219_ = v_cmds_1237_;
goto v___jp_1216_;
}
else
{
lean_object* v___x_1244_; lean_object* v___x_1245_; 
v___x_1244_ = lean_box(1);
v___x_1245_ = lean_array_push(v_cmds_1237_, v___x_1244_);
v___y_1217_ = v_fst_1231_;
v___y_1218_ = v_events_1232_;
v___y_1219_ = v___x_1245_;
goto v___jp_1216_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_timeOut(lean_object* v_s_1255_){
_start:
{
lean_object* v___y_1257_; lean_object* v_timer_1265_; 
v_timer_1265_ = lean_ctor_get(v_s_1255_, 2);
if (lean_obj_tag(v_timer_1265_) == 1)
{
lean_object* v___x_1266_; 
v___x_1266_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_timeOut___closed__0));
v___y_1257_ = v___x_1266_;
goto v___jp_1256_;
}
else
{
lean_object* v___x_1267_; 
v___x_1267_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_timeOut___closed__1));
v___y_1257_ = v___x_1267_;
goto v___jp_1256_;
}
v___jp_1256_:
{
lean_object* v___x_1258_; lean_object* v___x_1259_; lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; 
v___x_1258_ = lean_box(31);
lean_inc_ref(v___y_1257_);
v___x_1259_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_1259_, 0, v___y_1257_);
v___x_1260_ = lean_alloc_ctor(11, 1, 0);
lean_ctor_set(v___x_1260_, 0, v___x_1259_);
v___x_1261_ = lean_unsigned_to_nat(1u);
v___x_1262_ = lean_mk_empty_array_with_capacity(v___x_1261_);
v___x_1263_ = lean_array_push(v___x_1262_, v___x_1260_);
v___x_1264_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_abortWith(v_s_1255_, v___x_1258_, v___x_1263_);
return v___x_1264_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond_spec__0(lean_object* v_as_1268_, size_t v_i_1269_, size_t v_stop_1270_, lean_object* v_b_1271_){
_start:
{
uint8_t v___x_1272_; 
v___x_1272_ = lean_usize_dec_eq(v_i_1269_, v_stop_1270_);
if (v___x_1272_ == 0)
{
lean_object* v___x_1273_; lean_object* v_data_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; size_t v___x_1277_; size_t v___x_1278_; 
v___x_1273_ = lean_array_uget_borrowed(v_as_1268_, v_i_1269_);
v_data_1274_ = lean_ctor_get(v___x_1273_, 0);
v___x_1275_ = lean_byte_array_size(v_data_1274_);
v___x_1276_ = lean_nat_add(v_b_1271_, v___x_1275_);
lean_dec(v_b_1271_);
v___x_1277_ = ((size_t)1ULL);
v___x_1278_ = lean_usize_add(v_i_1269_, v___x_1277_);
v_i_1269_ = v___x_1278_;
v_b_1271_ = v___x_1276_;
goto _start;
}
else
{
return v_b_1271_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond_spec__0___boxed(lean_object* v_as_1280_, lean_object* v_i_1281_, lean_object* v_stop_1282_, lean_object* v_b_1283_){
_start:
{
size_t v_i_boxed_1284_; size_t v_stop_boxed_1285_; lean_object* v_res_1286_; 
v_i_boxed_1284_ = lean_unbox_usize(v_i_1281_);
lean_dec(v_i_1281_);
v_stop_boxed_1285_ = lean_unbox_usize(v_stop_1282_);
lean_dec(v_stop_1282_);
v_res_1286_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond_spec__0(v_as_1280_, v_i_boxed_1284_, v_stop_boxed_1285_, v_b_1283_);
lean_dec_ref(v_as_1280_);
return v_res_1286_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond(lean_object* v_s_1291_, lean_object* v_head_1292_, lean_object* v_size_1293_, lean_object* v_first_1294_){
_start:
{
lean_object* v_machine_1295_; lean_object* v_stage_1296_; lean_object* v_timer_1297_; lean_object* v_inputWanted_1298_; uint8_t v_responseBody_1299_; lean_object* v_pendingHead_1300_; uint8_t v_requestEnded_1301_; lean_object* v_dateSecond_1302_; uint8_t v_writes_1303_; lean_object* v_machine_1304_; uint8_t v___x_1305_; lean_object* v___y_1307_; 
v_machine_1295_ = lean_ctor_get(v_s_1291_, 0);
lean_inc_ref(v_machine_1295_);
v_stage_1296_ = lean_ctor_get(v_s_1291_, 1);
lean_inc(v_stage_1296_);
v_timer_1297_ = lean_ctor_get(v_s_1291_, 2);
lean_inc(v_timer_1297_);
v_inputWanted_1298_ = lean_ctor_get(v_s_1291_, 3);
lean_inc(v_inputWanted_1298_);
v_responseBody_1299_ = lean_ctor_get_uint8(v_s_1291_, sizeof(void*)*6 + 1);
v_pendingHead_1300_ = lean_ctor_get(v_s_1291_, 4);
lean_inc(v_pendingHead_1300_);
v_requestEnded_1301_ = lean_ctor_get_uint8(v_s_1291_, sizeof(void*)*6 + 2);
v_dateSecond_1302_ = lean_ctor_get(v_s_1291_, 5);
lean_inc(v_dateSecond_1302_);
lean_inc(v_size_1293_);
lean_inc_ref(v_head_1292_);
v_writes_1303_ = l_Std_Http_Server_Driver_writesBody(v_s_1291_, v_head_1292_, v_size_1293_);
v_machine_1304_ = l_Std_Http_Protocol_H1_Machine_sendResponse(v_machine_1295_, v_head_1292_, v_size_1293_);
v___x_1305_ = 0;
if (v_writes_1303_ == 0)
{
lean_object* v_s_1311_; lean_object* v___x_1312_; lean_object* v___x_1313_; 
lean_dec_ref(v_first_1294_);
v_s_1311_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_s_1311_, 0, v_machine_1304_);
lean_ctor_set(v_s_1311_, 1, v_stage_1296_);
lean_ctor_set(v_s_1311_, 2, v_timer_1297_);
lean_ctor_set(v_s_1311_, 3, v_inputWanted_1298_);
lean_ctor_set(v_s_1311_, 4, v_pendingHead_1300_);
lean_ctor_set(v_s_1311_, 5, v_dateSecond_1302_);
lean_ctor_set_uint8(v_s_1311_, sizeof(void*)*6, v___x_1305_);
lean_ctor_set_uint8(v_s_1311_, sizeof(void*)*6 + 1, v_responseBody_1299_);
lean_ctor_set_uint8(v_s_1311_, sizeof(void*)*6 + 2, v_requestEnded_1301_);
v___x_1312_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond___closed__0));
v___x_1313_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1313_, 0, v_s_1311_);
lean_ctor_set(v___x_1313_, 1, v___x_1312_);
return v___x_1313_;
}
else
{
if (lean_obj_tag(v_first_1294_) == 0)
{
lean_object* v_a_1314_; lean_object* v___x_1316_; uint8_t v_isShared_1317_; uint8_t v_isSharedCheck_1327_; 
v_a_1314_ = lean_ctor_get(v_first_1294_, 0);
v_isSharedCheck_1327_ = !lean_is_exclusive(v_first_1294_);
if (v_isSharedCheck_1327_ == 0)
{
v___x_1316_ = v_first_1294_;
v_isShared_1317_ = v_isSharedCheck_1327_;
goto v_resetjp_1315_;
}
else
{
lean_inc(v_a_1314_);
lean_dec(v_first_1294_);
v___x_1316_ = lean_box(0);
v_isShared_1317_ = v_isSharedCheck_1327_;
goto v_resetjp_1315_;
}
v_resetjp_1315_:
{
lean_object* v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1321_; 
v___x_1318_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_1318_, 0, v_machine_1304_);
lean_ctor_set(v___x_1318_, 1, v_stage_1296_);
lean_ctor_set(v___x_1318_, 2, v_timer_1297_);
lean_ctor_set(v___x_1318_, 3, v_inputWanted_1298_);
lean_ctor_set(v___x_1318_, 4, v_pendingHead_1300_);
lean_ctor_set(v___x_1318_, 5, v_dateSecond_1302_);
lean_ctor_set_uint8(v___x_1318_, sizeof(void*)*6, v___x_1305_);
lean_ctor_set_uint8(v___x_1318_, sizeof(void*)*6 + 1, v_writes_1303_);
lean_ctor_set_uint8(v___x_1318_, sizeof(void*)*6 + 2, v_requestEnded_1301_);
v___x_1319_ = lean_box(52);
if (v_isShared_1317_ == 0)
{
lean_ctor_set_tag(v___x_1316_, 11);
v___x_1321_ = v___x_1316_;
goto v_reusejp_1320_;
}
else
{
lean_object* v_reuseFailAlloc_1326_; 
v_reuseFailAlloc_1326_ = lean_alloc_ctor(11, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1326_, 0, v_a_1314_);
v___x_1321_ = v_reuseFailAlloc_1326_;
goto v_reusejp_1320_;
}
v_reusejp_1320_:
{
lean_object* v___x_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; 
v___x_1322_ = lean_unsigned_to_nat(1u);
v___x_1323_ = lean_mk_empty_array_with_capacity(v___x_1322_);
v___x_1324_ = lean_array_push(v___x_1323_, v___x_1321_);
v___x_1325_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_abortWith(v___x_1318_, v___x_1319_, v___x_1324_);
return v___x_1325_;
}
}
}
else
{
lean_object* v_a_1328_; 
v_a_1328_ = lean_ctor_get(v_first_1294_, 0);
lean_inc(v_a_1328_);
lean_dec_ref_known(v_first_1294_, 1);
if (lean_obj_tag(v_a_1328_) == 0)
{
lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; 
v___x_1329_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_1329_, 0, v_machine_1304_);
lean_ctor_set(v___x_1329_, 1, v_stage_1296_);
lean_ctor_set(v___x_1329_, 2, v_timer_1297_);
lean_ctor_set(v___x_1329_, 3, v_inputWanted_1298_);
lean_ctor_set(v___x_1329_, 4, v_pendingHead_1300_);
lean_ctor_set(v___x_1329_, 5, v_dateSecond_1302_);
lean_ctor_set_uint8(v___x_1329_, sizeof(void*)*6, v___x_1305_);
lean_ctor_set_uint8(v___x_1329_, sizeof(void*)*6 + 1, v_writes_1303_);
lean_ctor_set_uint8(v___x_1329_, sizeof(void*)*6 + 2, v_requestEnded_1301_);
v___x_1330_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1331_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1331_, 0, v___x_1329_);
lean_ctor_set(v___x_1331_, 1, v___x_1330_);
return v___x_1331_;
}
else
{
lean_object* v_val_1332_; 
v_val_1332_ = lean_ctor_get(v_a_1328_, 0);
lean_inc(v_val_1332_);
lean_dec_ref_known(v_a_1328_, 1);
if (lean_obj_tag(v_val_1332_) == 0)
{
lean_object* v_writer_1333_; lean_object* v_reader_1334_; lean_object* v_config_1335_; lean_object* v_request_1336_; lean_object* v_response_1337_; lean_object* v_events_1338_; lean_object* v_error_1339_; lean_object* v_date_1340_; uint8_t v_keepAlive_1341_; uint8_t v_pullBodyStalled_1342_; lean_object* v___x_1344_; uint8_t v_isShared_1345_; uint8_t v_isSharedCheck_1364_; 
v_writer_1333_ = lean_ctor_get(v_machine_1304_, 1);
v_reader_1334_ = lean_ctor_get(v_machine_1304_, 0);
v_config_1335_ = lean_ctor_get(v_machine_1304_, 2);
v_request_1336_ = lean_ctor_get(v_machine_1304_, 3);
v_response_1337_ = lean_ctor_get(v_machine_1304_, 4);
v_events_1338_ = lean_ctor_get(v_machine_1304_, 5);
v_error_1339_ = lean_ctor_get(v_machine_1304_, 6);
v_date_1340_ = lean_ctor_get(v_machine_1304_, 7);
v_keepAlive_1341_ = lean_ctor_get_uint8(v_machine_1304_, sizeof(void*)*8);
v_pullBodyStalled_1342_ = lean_ctor_get_uint8(v_machine_1304_, sizeof(void*)*8 + 1);
v_isSharedCheck_1364_ = !lean_is_exclusive(v_machine_1304_);
if (v_isSharedCheck_1364_ == 0)
{
v___x_1344_ = v_machine_1304_;
v_isShared_1345_ = v_isSharedCheck_1364_;
goto v_resetjp_1343_;
}
else
{
lean_inc(v_date_1340_);
lean_inc(v_error_1339_);
lean_inc(v_events_1338_);
lean_inc(v_response_1337_);
lean_inc(v_request_1336_);
lean_inc(v_config_1335_);
lean_inc(v_writer_1333_);
lean_inc(v_reader_1334_);
lean_dec(v_machine_1304_);
v___x_1344_ = lean_box(0);
v_isShared_1345_ = v_isSharedCheck_1364_;
goto v_resetjp_1343_;
}
v_resetjp_1343_:
{
lean_object* v_state_1346_; lean_object* v_framing_1347_; lean_object* v_userData_1348_; lean_object* v_userDataBytes_1349_; lean_object* v_outputData_1350_; lean_object* v___x_1352_; uint8_t v_isShared_1353_; uint8_t v_isSharedCheck_1363_; 
v_state_1346_ = lean_ctor_get(v_writer_1333_, 0);
v_framing_1347_ = lean_ctor_get(v_writer_1333_, 1);
v_userData_1348_ = lean_ctor_get(v_writer_1333_, 2);
v_userDataBytes_1349_ = lean_ctor_get(v_writer_1333_, 3);
v_outputData_1350_ = lean_ctor_get(v_writer_1333_, 4);
v_isSharedCheck_1363_ = !lean_is_exclusive(v_writer_1333_);
if (v_isSharedCheck_1363_ == 0)
{
v___x_1352_ = v_writer_1333_;
v_isShared_1353_ = v_isSharedCheck_1363_;
goto v_resetjp_1351_;
}
else
{
lean_inc(v_outputData_1350_);
lean_inc(v_userDataBytes_1349_);
lean_inc(v_userData_1348_);
lean_inc(v_framing_1347_);
lean_inc(v_state_1346_);
lean_dec(v_writer_1333_);
v___x_1352_ = lean_box(0);
v_isShared_1353_ = v_isSharedCheck_1363_;
goto v_resetjp_1351_;
}
v_resetjp_1351_:
{
lean_object* v___x_1355_; 
if (v_isShared_1353_ == 0)
{
v___x_1355_ = v___x_1352_;
goto v_reusejp_1354_;
}
else
{
lean_object* v_reuseFailAlloc_1362_; 
v_reuseFailAlloc_1362_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1362_, 0, v_state_1346_);
lean_ctor_set(v_reuseFailAlloc_1362_, 1, v_framing_1347_);
lean_ctor_set(v_reuseFailAlloc_1362_, 2, v_userData_1348_);
lean_ctor_set(v_reuseFailAlloc_1362_, 3, v_userDataBytes_1349_);
lean_ctor_set(v_reuseFailAlloc_1362_, 4, v_outputData_1350_);
v___x_1355_ = v_reuseFailAlloc_1362_;
goto v_reusejp_1354_;
}
v_reusejp_1354_:
{
lean_object* v___x_1357_; 
lean_ctor_set_uint8(v___x_1355_, sizeof(void*)*5, v_writes_1303_);
if (v_isShared_1345_ == 0)
{
lean_ctor_set(v___x_1344_, 1, v___x_1355_);
v___x_1357_ = v___x_1344_;
goto v_reusejp_1356_;
}
else
{
lean_object* v_reuseFailAlloc_1361_; 
v_reuseFailAlloc_1361_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v_reuseFailAlloc_1361_, 0, v_reader_1334_);
lean_ctor_set(v_reuseFailAlloc_1361_, 1, v___x_1355_);
lean_ctor_set(v_reuseFailAlloc_1361_, 2, v_config_1335_);
lean_ctor_set(v_reuseFailAlloc_1361_, 3, v_request_1336_);
lean_ctor_set(v_reuseFailAlloc_1361_, 4, v_response_1337_);
lean_ctor_set(v_reuseFailAlloc_1361_, 5, v_events_1338_);
lean_ctor_set(v_reuseFailAlloc_1361_, 6, v_error_1339_);
lean_ctor_set(v_reuseFailAlloc_1361_, 7, v_date_1340_);
lean_ctor_set_uint8(v_reuseFailAlloc_1361_, sizeof(void*)*8, v_keepAlive_1341_);
lean_ctor_set_uint8(v_reuseFailAlloc_1361_, sizeof(void*)*8 + 1, v_pullBodyStalled_1342_);
v___x_1357_ = v_reuseFailAlloc_1361_;
goto v_reusejp_1356_;
}
v_reusejp_1356_:
{
lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; 
v___x_1358_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_1358_, 0, v___x_1357_);
lean_ctor_set(v___x_1358_, 1, v_stage_1296_);
lean_ctor_set(v___x_1358_, 2, v_timer_1297_);
lean_ctor_set(v___x_1358_, 3, v_inputWanted_1298_);
lean_ctor_set(v___x_1358_, 4, v_pendingHead_1300_);
lean_ctor_set(v___x_1358_, 5, v_dateSecond_1302_);
lean_ctor_set_uint8(v___x_1358_, sizeof(void*)*6, v___x_1305_);
lean_ctor_set_uint8(v___x_1358_, sizeof(void*)*6 + 1, v_responseBody_1299_);
lean_ctor_set_uint8(v___x_1358_, sizeof(void*)*6 + 2, v_requestEnded_1301_);
v___x_1359_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond___closed__0));
v___x_1360_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1360_, 0, v___x_1358_);
lean_ctor_set(v___x_1360_, 1, v___x_1359_);
return v___x_1360_;
}
}
}
}
}
else
{
lean_object* v_val_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v___x_1368_; lean_object* v___x_1369_; lean_object* v___x_1370_; uint8_t v___x_1371_; 
v_val_1365_ = lean_ctor_get(v_val_1332_, 0);
lean_inc(v_val_1365_);
lean_dec_ref_known(v_val_1332_, 1);
v___x_1366_ = lean_unsigned_to_nat(1u);
v___x_1367_ = lean_mk_empty_array_with_capacity(v___x_1366_);
v___x_1368_ = lean_array_push(v___x_1367_, v_val_1365_);
v___x_1369_ = lean_array_get_size(v___x_1368_);
v___x_1370_ = lean_unsigned_to_nat(0u);
v___x_1371_ = lean_nat_dec_eq(v___x_1369_, v___x_1370_);
if (v___x_1371_ == 0)
{
lean_object* v_writer_1372_; lean_object* v_reader_1373_; lean_object* v_config_1374_; lean_object* v_request_1375_; lean_object* v_response_1376_; lean_object* v_events_1377_; lean_object* v_error_1378_; lean_object* v_date_1379_; uint8_t v_keepAlive_1380_; uint8_t v_pullBodyStalled_1381_; lean_object* v___x_1383_; uint8_t v_isShared_1384_; uint8_t v_isSharedCheck_1408_; 
v_writer_1372_ = lean_ctor_get(v_machine_1304_, 1);
v_reader_1373_ = lean_ctor_get(v_machine_1304_, 0);
v_config_1374_ = lean_ctor_get(v_machine_1304_, 2);
v_request_1375_ = lean_ctor_get(v_machine_1304_, 3);
v_response_1376_ = lean_ctor_get(v_machine_1304_, 4);
v_events_1377_ = lean_ctor_get(v_machine_1304_, 5);
v_error_1378_ = lean_ctor_get(v_machine_1304_, 6);
v_date_1379_ = lean_ctor_get(v_machine_1304_, 7);
v_keepAlive_1380_ = lean_ctor_get_uint8(v_machine_1304_, sizeof(void*)*8);
v_pullBodyStalled_1381_ = lean_ctor_get_uint8(v_machine_1304_, sizeof(void*)*8 + 1);
v_isSharedCheck_1408_ = !lean_is_exclusive(v_machine_1304_);
if (v_isSharedCheck_1408_ == 0)
{
v___x_1383_ = v_machine_1304_;
v_isShared_1384_ = v_isSharedCheck_1408_;
goto v_resetjp_1382_;
}
else
{
lean_inc(v_date_1379_);
lean_inc(v_error_1378_);
lean_inc(v_events_1377_);
lean_inc(v_response_1376_);
lean_inc(v_request_1375_);
lean_inc(v_config_1374_);
lean_inc(v_writer_1372_);
lean_inc(v_reader_1373_);
lean_dec(v_machine_1304_);
v___x_1383_ = lean_box(0);
v_isShared_1384_ = v_isSharedCheck_1408_;
goto v_resetjp_1382_;
}
v_resetjp_1382_:
{
lean_object* v_state_1385_; lean_object* v_framing_1386_; lean_object* v_userData_1387_; lean_object* v_userDataBytes_1388_; uint8_t v_userClosedBody_1389_; lean_object* v_outputData_1390_; lean_object* v___x_1392_; uint8_t v_isShared_1393_; uint8_t v_isSharedCheck_1407_; 
v_state_1385_ = lean_ctor_get(v_writer_1372_, 0);
v_framing_1386_ = lean_ctor_get(v_writer_1372_, 1);
v_userData_1387_ = lean_ctor_get(v_writer_1372_, 2);
v_userDataBytes_1388_ = lean_ctor_get(v_writer_1372_, 3);
v_userClosedBody_1389_ = lean_ctor_get_uint8(v_writer_1372_, sizeof(void*)*5);
v_outputData_1390_ = lean_ctor_get(v_writer_1372_, 4);
v_isSharedCheck_1407_ = !lean_is_exclusive(v_writer_1372_);
if (v_isSharedCheck_1407_ == 0)
{
v___x_1392_ = v_writer_1372_;
v_isShared_1393_ = v_isSharedCheck_1407_;
goto v_resetjp_1391_;
}
else
{
lean_inc(v_outputData_1390_);
lean_inc(v_userDataBytes_1388_);
lean_inc(v_userData_1387_);
lean_inc(v_framing_1386_);
lean_inc(v_state_1385_);
lean_dec(v_writer_1372_);
v___x_1392_ = lean_box(0);
v_isShared_1393_ = v_isSharedCheck_1407_;
goto v_resetjp_1391_;
}
v_resetjp_1391_:
{
lean_object* v___x_1394_; lean_object* v___y_1396_; uint8_t v___x_1403_; 
v___x_1394_ = l_Array_append___redArg(v_userData_1387_, v___x_1368_);
v___x_1403_ = lean_nat_dec_lt(v___x_1370_, v___x_1369_);
if (v___x_1403_ == 0)
{
lean_dec_ref(v___x_1368_);
v___y_1396_ = v_userDataBytes_1388_;
goto v___jp_1395_;
}
else
{
size_t v___x_1404_; size_t v___x_1405_; lean_object* v___x_1406_; 
v___x_1404_ = ((size_t)0ULL);
v___x_1405_ = lean_usize_of_nat(v___x_1369_);
v___x_1406_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond_spec__0(v___x_1368_, v___x_1404_, v___x_1405_, v_userDataBytes_1388_);
lean_dec_ref(v___x_1368_);
v___y_1396_ = v___x_1406_;
goto v___jp_1395_;
}
v___jp_1395_:
{
lean_object* v___x_1398_; 
if (v_isShared_1393_ == 0)
{
lean_ctor_set(v___x_1392_, 3, v___y_1396_);
lean_ctor_set(v___x_1392_, 2, v___x_1394_);
v___x_1398_ = v___x_1392_;
goto v_reusejp_1397_;
}
else
{
lean_object* v_reuseFailAlloc_1402_; 
v_reuseFailAlloc_1402_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1402_, 0, v_state_1385_);
lean_ctor_set(v_reuseFailAlloc_1402_, 1, v_framing_1386_);
lean_ctor_set(v_reuseFailAlloc_1402_, 2, v___x_1394_);
lean_ctor_set(v_reuseFailAlloc_1402_, 3, v___y_1396_);
lean_ctor_set(v_reuseFailAlloc_1402_, 4, v_outputData_1390_);
lean_ctor_set_uint8(v_reuseFailAlloc_1402_, sizeof(void*)*5, v_userClosedBody_1389_);
v___x_1398_ = v_reuseFailAlloc_1402_;
goto v_reusejp_1397_;
}
v_reusejp_1397_:
{
lean_object* v___x_1400_; 
if (v_isShared_1384_ == 0)
{
lean_ctor_set(v___x_1383_, 1, v___x_1398_);
v___x_1400_ = v___x_1383_;
goto v_reusejp_1399_;
}
else
{
lean_object* v_reuseFailAlloc_1401_; 
v_reuseFailAlloc_1401_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v_reuseFailAlloc_1401_, 0, v_reader_1373_);
lean_ctor_set(v_reuseFailAlloc_1401_, 1, v___x_1398_);
lean_ctor_set(v_reuseFailAlloc_1401_, 2, v_config_1374_);
lean_ctor_set(v_reuseFailAlloc_1401_, 3, v_request_1375_);
lean_ctor_set(v_reuseFailAlloc_1401_, 4, v_response_1376_);
lean_ctor_set(v_reuseFailAlloc_1401_, 5, v_events_1377_);
lean_ctor_set(v_reuseFailAlloc_1401_, 6, v_error_1378_);
lean_ctor_set(v_reuseFailAlloc_1401_, 7, v_date_1379_);
lean_ctor_set_uint8(v_reuseFailAlloc_1401_, sizeof(void*)*8, v_keepAlive_1380_);
lean_ctor_set_uint8(v_reuseFailAlloc_1401_, sizeof(void*)*8 + 1, v_pullBodyStalled_1381_);
v___x_1400_ = v_reuseFailAlloc_1401_;
goto v_reusejp_1399_;
}
v_reusejp_1399_:
{
v___y_1307_ = v___x_1400_;
goto v___jp_1306_;
}
}
}
}
}
}
else
{
lean_dec_ref(v___x_1368_);
v___y_1307_ = v_machine_1304_;
goto v___jp_1306_;
}
}
}
}
}
v___jp_1306_:
{
lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; 
v___x_1308_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_1308_, 0, v___y_1307_);
lean_ctor_set(v___x_1308_, 1, v_stage_1296_);
lean_ctor_set(v___x_1308_, 2, v_timer_1297_);
lean_ctor_set(v___x_1308_, 3, v_inputWanted_1298_);
lean_ctor_set(v___x_1308_, 4, v_pendingHead_1300_);
lean_ctor_set(v___x_1308_, 5, v_dateSecond_1302_);
lean_ctor_set_uint8(v___x_1308_, sizeof(void*)*6, v___x_1305_);
lean_ctor_set_uint8(v___x_1308_, sizeof(void*)*6 + 1, v_writes_1303_);
lean_ctor_set_uint8(v___x_1308_, sizeof(void*)*6 + 2, v_requestEnded_1301_);
v___x_1309_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1310_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1310_, 0, v___x_1308_);
lean_ctor_set(v___x_1310_, 1, v___x_1309_);
return v___x_1310_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_apply(lean_object* v_cfg_1413_, lean_object* v_s_1414_, lean_object* v_now_1415_, lean_object* v_x_1416_){
_start:
{
lean_object* v_err_1418_; 
switch(lean_obj_tag(v_x_1416_))
{
case 0:
{
goto v___jp_1425_;
}
case 1:
{
lean_object* v_data_1431_; 
v_data_1431_ = lean_ctor_get(v_x_1416_, 0);
lean_inc(v_data_1431_);
lean_dec_ref_known(v_x_1416_, 1);
if (lean_obj_tag(v_data_1431_) == 0)
{
lean_object* v_machine_1432_; lean_object* v_reader_1433_; lean_object* v_stage_1434_; lean_object* v_timer_1435_; lean_object* v_inputWanted_1436_; uint8_t v_handlerRunning_1437_; uint8_t v_responseBody_1438_; lean_object* v_pendingHead_1439_; uint8_t v_requestEnded_1440_; lean_object* v_dateSecond_1441_; lean_object* v___x_1443_; uint8_t v_isShared_1444_; uint8_t v_isSharedCheck_1482_; 
v_machine_1432_ = lean_ctor_get(v_s_1414_, 0);
lean_inc_ref(v_machine_1432_);
v_reader_1433_ = lean_ctor_get(v_machine_1432_, 0);
lean_inc_ref(v_reader_1433_);
v_stage_1434_ = lean_ctor_get(v_s_1414_, 1);
v_timer_1435_ = lean_ctor_get(v_s_1414_, 2);
v_inputWanted_1436_ = lean_ctor_get(v_s_1414_, 3);
v_handlerRunning_1437_ = lean_ctor_get_uint8(v_s_1414_, sizeof(void*)*6);
v_responseBody_1438_ = lean_ctor_get_uint8(v_s_1414_, sizeof(void*)*6 + 1);
v_pendingHead_1439_ = lean_ctor_get(v_s_1414_, 4);
v_requestEnded_1440_ = lean_ctor_get_uint8(v_s_1414_, sizeof(void*)*6 + 2);
v_dateSecond_1441_ = lean_ctor_get(v_s_1414_, 5);
v_isSharedCheck_1482_ = !lean_is_exclusive(v_s_1414_);
if (v_isSharedCheck_1482_ == 0)
{
lean_object* v_unused_1483_; 
v_unused_1483_ = lean_ctor_get(v_s_1414_, 0);
lean_dec(v_unused_1483_);
v___x_1443_ = v_s_1414_;
v_isShared_1444_ = v_isSharedCheck_1482_;
goto v_resetjp_1442_;
}
else
{
lean_inc(v_dateSecond_1441_);
lean_inc(v_pendingHead_1439_);
lean_inc(v_inputWanted_1436_);
lean_inc(v_timer_1435_);
lean_inc(v_stage_1434_);
lean_dec(v_s_1414_);
v___x_1443_ = lean_box(0);
v_isShared_1444_ = v_isSharedCheck_1482_;
goto v_resetjp_1442_;
}
v_resetjp_1442_:
{
lean_object* v_writer_1445_; lean_object* v_config_1446_; lean_object* v_request_1447_; lean_object* v_response_1448_; lean_object* v_events_1449_; lean_object* v_error_1450_; lean_object* v_date_1451_; uint8_t v_keepAlive_1452_; lean_object* v___x_1454_; uint8_t v_isShared_1455_; uint8_t v_isSharedCheck_1480_; 
v_writer_1445_ = lean_ctor_get(v_machine_1432_, 1);
v_config_1446_ = lean_ctor_get(v_machine_1432_, 2);
v_request_1447_ = lean_ctor_get(v_machine_1432_, 3);
v_response_1448_ = lean_ctor_get(v_machine_1432_, 4);
v_events_1449_ = lean_ctor_get(v_machine_1432_, 5);
v_error_1450_ = lean_ctor_get(v_machine_1432_, 6);
v_date_1451_ = lean_ctor_get(v_machine_1432_, 7);
v_keepAlive_1452_ = lean_ctor_get_uint8(v_machine_1432_, sizeof(void*)*8);
v_isSharedCheck_1480_ = !lean_is_exclusive(v_machine_1432_);
if (v_isSharedCheck_1480_ == 0)
{
lean_object* v_unused_1481_; 
v_unused_1481_ = lean_ctor_get(v_machine_1432_, 0);
lean_dec(v_unused_1481_);
v___x_1454_ = v_machine_1432_;
v_isShared_1455_ = v_isSharedCheck_1480_;
goto v_resetjp_1453_;
}
else
{
lean_inc(v_date_1451_);
lean_inc(v_error_1450_);
lean_inc(v_events_1449_);
lean_inc(v_response_1448_);
lean_inc(v_request_1447_);
lean_inc(v_config_1446_);
lean_inc(v_writer_1445_);
lean_dec(v_machine_1432_);
v___x_1454_ = lean_box(0);
v_isShared_1455_ = v_isSharedCheck_1480_;
goto v_resetjp_1453_;
}
v_resetjp_1453_:
{
lean_object* v_state_1456_; lean_object* v_input_1457_; lean_object* v_messageCount_1458_; lean_object* v_bodyBytesRead_1459_; lean_object* v_headerBytesRead_1460_; uint8_t v_inputStopped_1461_; lean_object* v_lineScan_1462_; lean_object* v___x_1464_; uint8_t v_isShared_1465_; uint8_t v_isSharedCheck_1479_; 
v_state_1456_ = lean_ctor_get(v_reader_1433_, 0);
v_input_1457_ = lean_ctor_get(v_reader_1433_, 1);
v_messageCount_1458_ = lean_ctor_get(v_reader_1433_, 2);
v_bodyBytesRead_1459_ = lean_ctor_get(v_reader_1433_, 3);
v_headerBytesRead_1460_ = lean_ctor_get(v_reader_1433_, 4);
v_inputStopped_1461_ = lean_ctor_get_uint8(v_reader_1433_, sizeof(void*)*6 + 1);
v_lineScan_1462_ = lean_ctor_get(v_reader_1433_, 5);
v_isSharedCheck_1479_ = !lean_is_exclusive(v_reader_1433_);
if (v_isSharedCheck_1479_ == 0)
{
v___x_1464_ = v_reader_1433_;
v_isShared_1465_ = v_isSharedCheck_1479_;
goto v_resetjp_1463_;
}
else
{
lean_inc(v_lineScan_1462_);
lean_inc(v_headerBytesRead_1460_);
lean_inc(v_bodyBytesRead_1459_);
lean_inc(v_messageCount_1458_);
lean_inc(v_input_1457_);
lean_inc(v_state_1456_);
lean_dec(v_reader_1433_);
v___x_1464_ = lean_box(0);
v_isShared_1465_ = v_isSharedCheck_1479_;
goto v_resetjp_1463_;
}
v_resetjp_1463_:
{
uint8_t v___x_1466_; lean_object* v___x_1468_; 
v___x_1466_ = 1;
if (v_isShared_1465_ == 0)
{
v___x_1468_ = v___x_1464_;
goto v_reusejp_1467_;
}
else
{
lean_object* v_reuseFailAlloc_1478_; 
v_reuseFailAlloc_1478_ = lean_alloc_ctor(0, 6, 2);
lean_ctor_set(v_reuseFailAlloc_1478_, 0, v_state_1456_);
lean_ctor_set(v_reuseFailAlloc_1478_, 1, v_input_1457_);
lean_ctor_set(v_reuseFailAlloc_1478_, 2, v_messageCount_1458_);
lean_ctor_set(v_reuseFailAlloc_1478_, 3, v_bodyBytesRead_1459_);
lean_ctor_set(v_reuseFailAlloc_1478_, 4, v_headerBytesRead_1460_);
lean_ctor_set(v_reuseFailAlloc_1478_, 5, v_lineScan_1462_);
lean_ctor_set_uint8(v_reuseFailAlloc_1478_, sizeof(void*)*6 + 1, v_inputStopped_1461_);
v___x_1468_ = v_reuseFailAlloc_1478_;
goto v_reusejp_1467_;
}
v_reusejp_1467_:
{
uint8_t v___x_1469_; lean_object* v___x_1471_; 
lean_ctor_set_uint8(v___x_1468_, sizeof(void*)*6, v___x_1466_);
v___x_1469_ = 0;
if (v_isShared_1455_ == 0)
{
lean_ctor_set(v___x_1454_, 0, v___x_1468_);
v___x_1471_ = v___x_1454_;
goto v_reusejp_1470_;
}
else
{
lean_object* v_reuseFailAlloc_1477_; 
v_reuseFailAlloc_1477_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v_reuseFailAlloc_1477_, 0, v___x_1468_);
lean_ctor_set(v_reuseFailAlloc_1477_, 1, v_writer_1445_);
lean_ctor_set(v_reuseFailAlloc_1477_, 2, v_config_1446_);
lean_ctor_set(v_reuseFailAlloc_1477_, 3, v_request_1447_);
lean_ctor_set(v_reuseFailAlloc_1477_, 4, v_response_1448_);
lean_ctor_set(v_reuseFailAlloc_1477_, 5, v_events_1449_);
lean_ctor_set(v_reuseFailAlloc_1477_, 6, v_error_1450_);
lean_ctor_set(v_reuseFailAlloc_1477_, 7, v_date_1451_);
lean_ctor_set_uint8(v_reuseFailAlloc_1477_, sizeof(void*)*8, v_keepAlive_1452_);
v___x_1471_ = v_reuseFailAlloc_1477_;
goto v_reusejp_1470_;
}
v_reusejp_1470_:
{
lean_object* v___x_1473_; 
lean_ctor_set_uint8(v___x_1471_, sizeof(void*)*8 + 1, v___x_1469_);
if (v_isShared_1444_ == 0)
{
lean_ctor_set(v___x_1443_, 0, v___x_1471_);
v___x_1473_ = v___x_1443_;
goto v_reusejp_1472_;
}
else
{
lean_object* v_reuseFailAlloc_1476_; 
v_reuseFailAlloc_1476_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1476_, 0, v___x_1471_);
lean_ctor_set(v_reuseFailAlloc_1476_, 1, v_stage_1434_);
lean_ctor_set(v_reuseFailAlloc_1476_, 2, v_timer_1435_);
lean_ctor_set(v_reuseFailAlloc_1476_, 3, v_inputWanted_1436_);
lean_ctor_set(v_reuseFailAlloc_1476_, 4, v_pendingHead_1439_);
lean_ctor_set(v_reuseFailAlloc_1476_, 5, v_dateSecond_1441_);
lean_ctor_set_uint8(v_reuseFailAlloc_1476_, sizeof(void*)*6, v_handlerRunning_1437_);
lean_ctor_set_uint8(v_reuseFailAlloc_1476_, sizeof(void*)*6 + 1, v_responseBody_1438_);
lean_ctor_set_uint8(v_reuseFailAlloc_1476_, sizeof(void*)*6 + 2, v_requestEnded_1440_);
v___x_1473_ = v_reuseFailAlloc_1476_;
goto v_reusejp_1472_;
}
v_reusejp_1472_:
{
lean_object* v___x_1474_; lean_object* v___x_1475_; 
v___x_1474_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1475_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1475_, 0, v___x_1473_);
lean_ctor_set(v___x_1475_, 1, v___x_1474_);
return v___x_1475_;
}
}
}
}
}
}
}
else
{
lean_object* v_val_1484_; lean_object* v_machine_1485_; lean_object* v_stage_1486_; lean_object* v_timer_1487_; lean_object* v_inputWanted_1488_; uint8_t v_handlerRunning_1489_; uint8_t v_responseBody_1490_; lean_object* v_pendingHead_1491_; uint8_t v_requestEnded_1492_; lean_object* v_dateSecond_1493_; lean_object* v___x_1495_; uint8_t v_isShared_1496_; uint8_t v_isSharedCheck_1585_; 
v_val_1484_ = lean_ctor_get(v_data_1431_, 0);
lean_inc(v_val_1484_);
lean_dec_ref_known(v_data_1431_, 1);
v_machine_1485_ = lean_ctor_get(v_s_1414_, 0);
v_stage_1486_ = lean_ctor_get(v_s_1414_, 1);
v_timer_1487_ = lean_ctor_get(v_s_1414_, 2);
v_inputWanted_1488_ = lean_ctor_get(v_s_1414_, 3);
v_handlerRunning_1489_ = lean_ctor_get_uint8(v_s_1414_, sizeof(void*)*6);
v_responseBody_1490_ = lean_ctor_get_uint8(v_s_1414_, sizeof(void*)*6 + 1);
v_pendingHead_1491_ = lean_ctor_get(v_s_1414_, 4);
v_requestEnded_1492_ = lean_ctor_get_uint8(v_s_1414_, sizeof(void*)*6 + 2);
v_dateSecond_1493_ = lean_ctor_get(v_s_1414_, 5);
v_isSharedCheck_1585_ = !lean_is_exclusive(v_s_1414_);
if (v_isSharedCheck_1585_ == 0)
{
v___x_1495_ = v_s_1414_;
v_isShared_1496_ = v_isSharedCheck_1585_;
goto v_resetjp_1494_;
}
else
{
lean_inc(v_dateSecond_1493_);
lean_inc(v_pendingHead_1491_);
lean_inc(v_inputWanted_1488_);
lean_inc(v_timer_1487_);
lean_inc(v_stage_1486_);
lean_inc(v_machine_1485_);
lean_dec(v_s_1414_);
v___x_1495_ = lean_box(0);
v_isShared_1496_ = v_isSharedCheck_1585_;
goto v_resetjp_1494_;
}
v_resetjp_1494_:
{
lean_object* v___y_1498_; lean_object* v___y_1499_; lean_object* v___y_1506_; lean_object* v___y_1507_; lean_object* v___y_1508_; uint8_t v___y_1509_; lean_object* v___y_1510_; lean_object* v___y_1511_; lean_object* v___y_1512_; lean_object* v___y_1513_; lean_object* v___y_1514_; uint8_t v___y_1515_; lean_object* v___y_1516_; lean_object* v___y_1517_; lean_object* v_maxHeaderBytes_1518_; lean_object* v_maxStartLineLength_1519_; lean_object* v_maxChunkLineLength_1520_; lean_object* v___y_1521_; lean_object* v___y_1522_; uint8_t v___y_1523_; lean_object* v___y_1524_; lean_object* v___y_1525_; lean_object* v___y_1541_; 
if (lean_obj_tag(v_timer_1487_) == 0)
{
lean_object* v___x_1584_; 
v___x_1584_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_headerDeadline(v_cfg_1413_, v_now_1415_);
v___y_1541_ = v___x_1584_;
goto v___jp_1540_;
}
else
{
v___y_1541_ = v_timer_1487_;
goto v___jp_1540_;
}
v___jp_1497_:
{
lean_object* v___x_1501_; 
if (v_isShared_1496_ == 0)
{
lean_ctor_set(v___x_1495_, 2, v___y_1498_);
lean_ctor_set(v___x_1495_, 0, v___y_1499_);
v___x_1501_ = v___x_1495_;
goto v_reusejp_1500_;
}
else
{
lean_object* v_reuseFailAlloc_1504_; 
v_reuseFailAlloc_1504_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1504_, 0, v___y_1499_);
lean_ctor_set(v_reuseFailAlloc_1504_, 1, v_stage_1486_);
lean_ctor_set(v_reuseFailAlloc_1504_, 2, v___y_1498_);
lean_ctor_set(v_reuseFailAlloc_1504_, 3, v_inputWanted_1488_);
lean_ctor_set(v_reuseFailAlloc_1504_, 4, v_pendingHead_1491_);
lean_ctor_set(v_reuseFailAlloc_1504_, 5, v_dateSecond_1493_);
lean_ctor_set_uint8(v_reuseFailAlloc_1504_, sizeof(void*)*6, v_handlerRunning_1489_);
lean_ctor_set_uint8(v_reuseFailAlloc_1504_, sizeof(void*)*6 + 1, v_responseBody_1490_);
lean_ctor_set_uint8(v_reuseFailAlloc_1504_, sizeof(void*)*6 + 2, v_requestEnded_1492_);
v___x_1501_ = v_reuseFailAlloc_1504_;
goto v_reusejp_1500_;
}
v_reusejp_1500_:
{
lean_object* v___x_1502_; lean_object* v___x_1503_; 
v___x_1502_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1503_, 0, v___x_1501_);
lean_ctor_set(v___x_1503_, 1, v___x_1502_);
return v___x_1503_;
}
}
v___jp_1505_:
{
lean_object* v_array_1526_; lean_object* v_idx_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; uint8_t v___x_1533_; 
v_array_1526_ = lean_ctor_get(v___y_1511_, 0);
v_idx_1527_ = lean_ctor_get(v___y_1511_, 1);
v___x_1528_ = lean_nat_add(v___y_1525_, v_maxHeaderBytes_1518_);
lean_dec(v_maxHeaderBytes_1518_);
lean_dec(v___y_1525_);
v___x_1529_ = lean_nat_add(v___x_1528_, v_maxStartLineLength_1519_);
lean_dec(v_maxStartLineLength_1519_);
lean_dec(v___x_1528_);
v___x_1530_ = lean_nat_add(v___x_1529_, v_maxChunkLineLength_1520_);
lean_dec(v_maxChunkLineLength_1520_);
lean_dec(v___x_1529_);
v___x_1531_ = lean_byte_array_size(v_array_1526_);
v___x_1532_ = lean_nat_sub(v___x_1531_, v_idx_1527_);
v___x_1533_ = lean_nat_dec_lt(v___x_1530_, v___x_1532_);
lean_dec(v___x_1532_);
lean_dec(v___x_1530_);
if (v___x_1533_ == 0)
{
lean_dec_ref(v___y_1524_);
lean_dec_ref(v___y_1522_);
lean_dec(v___y_1521_);
lean_dec_ref(v___y_1517_);
lean_dec_ref(v___y_1516_);
lean_dec(v___y_1514_);
lean_dec(v___y_1513_);
lean_dec(v___y_1512_);
lean_dec_ref(v___y_1511_);
lean_dec_ref(v___y_1510_);
lean_dec_ref(v___y_1508_);
v___y_1498_ = v___y_1507_;
v___y_1499_ = v___y_1506_;
goto v___jp_1497_;
}
else
{
lean_object* v___x_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; lean_object* v___x_1539_; 
lean_dec_ref(v___y_1506_);
v___x_1534_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_apply___closed__0));
v___x_1535_ = lean_array_push(v___y_1508_, v___x_1534_);
v___x_1536_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_apply___closed__1));
v___x_1537_ = lean_box(6);
v___x_1538_ = lean_alloc_ctor(0, 6, 2);
lean_ctor_set(v___x_1538_, 0, v___x_1537_);
lean_ctor_set(v___x_1538_, 1, v___y_1511_);
lean_ctor_set(v___x_1538_, 2, v___y_1521_);
lean_ctor_set(v___x_1538_, 3, v___y_1512_);
lean_ctor_set(v___x_1538_, 4, v___y_1514_);
lean_ctor_set(v___x_1538_, 5, v___y_1510_);
lean_ctor_set_uint8(v___x_1538_, sizeof(void*)*6, v___y_1523_);
lean_ctor_set_uint8(v___x_1538_, sizeof(void*)*6 + 1, v___y_1515_);
v___x_1539_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_1539_, 0, v___x_1538_);
lean_ctor_set(v___x_1539_, 1, v___y_1516_);
lean_ctor_set(v___x_1539_, 2, v___y_1517_);
lean_ctor_set(v___x_1539_, 3, v___y_1524_);
lean_ctor_set(v___x_1539_, 4, v___y_1522_);
lean_ctor_set(v___x_1539_, 5, v___x_1535_);
lean_ctor_set(v___x_1539_, 6, v___x_1536_);
lean_ctor_set(v___x_1539_, 7, v___y_1513_);
lean_ctor_set_uint8(v___x_1539_, sizeof(void*)*8, v___y_1509_);
lean_ctor_set_uint8(v___x_1539_, sizeof(void*)*8 + 1, v___y_1509_);
v___y_1498_ = v___y_1507_;
v___y_1499_ = v___x_1539_;
goto v___jp_1497_;
}
}
v___jp_1540_:
{
lean_object* v_reader_1542_; lean_object* v_state_1543_; 
v_reader_1542_ = lean_ctor_get(v_machine_1485_, 0);
lean_inc_ref(v_reader_1542_);
v_state_1543_ = lean_ctor_get(v_reader_1542_, 0);
lean_inc(v_state_1543_);
if (lean_obj_tag(v_state_1543_) == 6)
{
lean_dec_ref(v_reader_1542_);
lean_dec(v_val_1484_);
v___y_1498_ = v___y_1541_;
v___y_1499_ = v_machine_1485_;
goto v___jp_1497_;
}
else
{
lean_object* v_error_1544_; 
v_error_1544_ = lean_ctor_get(v_machine_1485_, 6);
if (lean_obj_tag(v_error_1544_) == 0)
{
lean_object* v_config_1545_; lean_object* v_writer_1546_; lean_object* v_request_1547_; lean_object* v_response_1548_; lean_object* v_events_1549_; lean_object* v_date_1550_; uint8_t v_keepAlive_1551_; lean_object* v___x_1553_; uint8_t v_isShared_1554_; uint8_t v_isSharedCheck_1581_; 
lean_inc(v_error_1544_);
v_config_1545_ = lean_ctor_get(v_machine_1485_, 2);
v_writer_1546_ = lean_ctor_get(v_machine_1485_, 1);
v_request_1547_ = lean_ctor_get(v_machine_1485_, 3);
v_response_1548_ = lean_ctor_get(v_machine_1485_, 4);
v_events_1549_ = lean_ctor_get(v_machine_1485_, 5);
v_date_1550_ = lean_ctor_get(v_machine_1485_, 7);
v_keepAlive_1551_ = lean_ctor_get_uint8(v_machine_1485_, sizeof(void*)*8);
v_isSharedCheck_1581_ = !lean_is_exclusive(v_machine_1485_);
if (v_isSharedCheck_1581_ == 0)
{
lean_object* v_unused_1582_; lean_object* v_unused_1583_; 
v_unused_1582_ = lean_ctor_get(v_machine_1485_, 6);
lean_dec(v_unused_1582_);
v_unused_1583_ = lean_ctor_get(v_machine_1485_, 0);
lean_dec(v_unused_1583_);
v___x_1553_ = v_machine_1485_;
v_isShared_1554_ = v_isSharedCheck_1581_;
goto v_resetjp_1552_;
}
else
{
lean_inc(v_date_1550_);
lean_inc(v_events_1549_);
lean_inc(v_response_1548_);
lean_inc(v_request_1547_);
lean_inc(v_config_1545_);
lean_inc(v_writer_1546_);
lean_dec(v_machine_1485_);
v___x_1553_ = lean_box(0);
v_isShared_1554_ = v_isSharedCheck_1581_;
goto v_resetjp_1552_;
}
v_resetjp_1552_:
{
lean_object* v_input_1555_; lean_object* v_messageCount_1556_; lean_object* v_bodyBytesRead_1557_; lean_object* v_headerBytesRead_1558_; uint8_t v_peerClosed_1559_; uint8_t v_inputStopped_1560_; lean_object* v_lineScan_1561_; lean_object* v___x_1563_; uint8_t v_isShared_1564_; uint8_t v_isSharedCheck_1579_; 
v_input_1555_ = lean_ctor_get(v_reader_1542_, 1);
v_messageCount_1556_ = lean_ctor_get(v_reader_1542_, 2);
v_bodyBytesRead_1557_ = lean_ctor_get(v_reader_1542_, 3);
v_headerBytesRead_1558_ = lean_ctor_get(v_reader_1542_, 4);
v_peerClosed_1559_ = lean_ctor_get_uint8(v_reader_1542_, sizeof(void*)*6);
v_inputStopped_1560_ = lean_ctor_get_uint8(v_reader_1542_, sizeof(void*)*6 + 1);
v_lineScan_1561_ = lean_ctor_get(v_reader_1542_, 5);
v_isSharedCheck_1579_ = !lean_is_exclusive(v_reader_1542_);
if (v_isSharedCheck_1579_ == 0)
{
lean_object* v_unused_1580_; 
v_unused_1580_ = lean_ctor_get(v_reader_1542_, 0);
lean_dec(v_unused_1580_);
v___x_1563_ = v_reader_1542_;
v_isShared_1564_ = v_isSharedCheck_1579_;
goto v_resetjp_1562_;
}
else
{
lean_inc(v_lineScan_1561_);
lean_inc(v_headerBytesRead_1558_);
lean_inc(v_bodyBytesRead_1557_);
lean_inc(v_messageCount_1556_);
lean_inc(v_input_1555_);
lean_dec(v_reader_1542_);
v___x_1563_ = lean_box(0);
v_isShared_1564_ = v_isSharedCheck_1579_;
goto v_resetjp_1562_;
}
v_resetjp_1562_:
{
lean_object* v_maxHeaderBytes_1565_; lean_object* v_maxStartLineLength_1566_; lean_object* v_maxChunkLineLength_1567_; lean_object* v_maxBodySize_1568_; lean_object* v_maxBufferedBodyBytes_1569_; uint8_t v___x_1570_; lean_object* v___x_1571_; lean_object* v___x_1573_; 
v_maxHeaderBytes_1565_ = lean_ctor_get(v_config_1545_, 2);
lean_inc(v_maxHeaderBytes_1565_);
v_maxStartLineLength_1566_ = lean_ctor_get(v_config_1545_, 5);
lean_inc(v_maxStartLineLength_1566_);
v_maxChunkLineLength_1567_ = lean_ctor_get(v_config_1545_, 15);
lean_inc(v_maxChunkLineLength_1567_);
v_maxBodySize_1568_ = lean_ctor_get(v_config_1545_, 17);
v_maxBufferedBodyBytes_1569_ = lean_ctor_get(v_config_1545_, 18);
v___x_1570_ = 0;
v___x_1571_ = l_Std_Http_Protocol_H1_Input_append(v_input_1555_, v_val_1484_);
lean_inc_ref(v_lineScan_1561_);
lean_inc(v_headerBytesRead_1558_);
lean_inc(v_bodyBytesRead_1557_);
lean_inc(v_messageCount_1556_);
lean_inc_ref(v___x_1571_);
if (v_isShared_1564_ == 0)
{
lean_ctor_set(v___x_1563_, 1, v___x_1571_);
v___x_1573_ = v___x_1563_;
goto v_reusejp_1572_;
}
else
{
lean_object* v_reuseFailAlloc_1578_; 
v_reuseFailAlloc_1578_ = lean_alloc_ctor(0, 6, 2);
lean_ctor_set(v_reuseFailAlloc_1578_, 0, v_state_1543_);
lean_ctor_set(v_reuseFailAlloc_1578_, 1, v___x_1571_);
lean_ctor_set(v_reuseFailAlloc_1578_, 2, v_messageCount_1556_);
lean_ctor_set(v_reuseFailAlloc_1578_, 3, v_bodyBytesRead_1557_);
lean_ctor_set(v_reuseFailAlloc_1578_, 4, v_headerBytesRead_1558_);
lean_ctor_set(v_reuseFailAlloc_1578_, 5, v_lineScan_1561_);
lean_ctor_set_uint8(v_reuseFailAlloc_1578_, sizeof(void*)*6, v_peerClosed_1559_);
lean_ctor_set_uint8(v_reuseFailAlloc_1578_, sizeof(void*)*6 + 1, v_inputStopped_1560_);
v___x_1573_ = v_reuseFailAlloc_1578_;
goto v_reusejp_1572_;
}
v_reusejp_1572_:
{
lean_object* v_machine_1575_; 
lean_inc(v_date_1550_);
lean_inc_ref(v_events_1549_);
lean_inc_ref(v_response_1548_);
lean_inc_ref(v_request_1547_);
lean_inc_ref(v_config_1545_);
lean_inc_ref(v_writer_1546_);
if (v_isShared_1554_ == 0)
{
lean_ctor_set(v___x_1553_, 0, v___x_1573_);
v_machine_1575_ = v___x_1553_;
goto v_reusejp_1574_;
}
else
{
lean_object* v_reuseFailAlloc_1577_; 
v_reuseFailAlloc_1577_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v_reuseFailAlloc_1577_, 0, v___x_1573_);
lean_ctor_set(v_reuseFailAlloc_1577_, 1, v_writer_1546_);
lean_ctor_set(v_reuseFailAlloc_1577_, 2, v_config_1545_);
lean_ctor_set(v_reuseFailAlloc_1577_, 3, v_request_1547_);
lean_ctor_set(v_reuseFailAlloc_1577_, 4, v_response_1548_);
lean_ctor_set(v_reuseFailAlloc_1577_, 5, v_events_1549_);
lean_ctor_set(v_reuseFailAlloc_1577_, 6, v_error_1544_);
lean_ctor_set(v_reuseFailAlloc_1577_, 7, v_date_1550_);
lean_ctor_set_uint8(v_reuseFailAlloc_1577_, sizeof(void*)*8, v_keepAlive_1551_);
v_machine_1575_ = v_reuseFailAlloc_1577_;
goto v_reusejp_1574_;
}
v_reusejp_1574_:
{
lean_ctor_set_uint8(v_machine_1575_, sizeof(void*)*8 + 1, v___x_1570_);
if (lean_obj_tag(v_maxBufferedBodyBytes_1569_) == 0)
{
lean_inc(v_maxBodySize_1568_);
v___y_1506_ = v_machine_1575_;
v___y_1507_ = v___y_1541_;
v___y_1508_ = v_events_1549_;
v___y_1509_ = v___x_1570_;
v___y_1510_ = v_lineScan_1561_;
v___y_1511_ = v___x_1571_;
v___y_1512_ = v_bodyBytesRead_1557_;
v___y_1513_ = v_date_1550_;
v___y_1514_ = v_headerBytesRead_1558_;
v___y_1515_ = v_inputStopped_1560_;
v___y_1516_ = v_writer_1546_;
v___y_1517_ = v_config_1545_;
v_maxHeaderBytes_1518_ = v_maxHeaderBytes_1565_;
v_maxStartLineLength_1519_ = v_maxStartLineLength_1566_;
v_maxChunkLineLength_1520_ = v_maxChunkLineLength_1567_;
v___y_1521_ = v_messageCount_1556_;
v___y_1522_ = v_response_1548_;
v___y_1523_ = v_peerClosed_1559_;
v___y_1524_ = v_request_1547_;
v___y_1525_ = v_maxBodySize_1568_;
goto v___jp_1505_;
}
else
{
lean_object* v_val_1576_; 
v_val_1576_ = lean_ctor_get(v_maxBufferedBodyBytes_1569_, 0);
lean_inc(v_val_1576_);
v___y_1506_ = v_machine_1575_;
v___y_1507_ = v___y_1541_;
v___y_1508_ = v_events_1549_;
v___y_1509_ = v___x_1570_;
v___y_1510_ = v_lineScan_1561_;
v___y_1511_ = v___x_1571_;
v___y_1512_ = v_bodyBytesRead_1557_;
v___y_1513_ = v_date_1550_;
v___y_1514_ = v_headerBytesRead_1558_;
v___y_1515_ = v_inputStopped_1560_;
v___y_1516_ = v_writer_1546_;
v___y_1517_ = v_config_1545_;
v_maxHeaderBytes_1518_ = v_maxHeaderBytes_1565_;
v_maxStartLineLength_1519_ = v_maxStartLineLength_1566_;
v_maxChunkLineLength_1520_ = v_maxChunkLineLength_1567_;
v___y_1521_ = v_messageCount_1556_;
v___y_1522_ = v_response_1548_;
v___y_1523_ = v_peerClosed_1559_;
v___y_1524_ = v_request_1547_;
v___y_1525_ = v_val_1576_;
goto v___jp_1505_;
}
}
}
}
}
}
else
{
lean_dec(v_state_1543_);
lean_dec_ref(v_reader_1542_);
lean_dec(v_val_1484_);
v___y_1498_ = v___y_1541_;
v___y_1499_ = v_machine_1485_;
goto v___jp_1497_;
}
}
}
}
}
}
case 3:
{
lean_object* v_head_1586_; lean_object* v_size_1587_; lean_object* v_first_1588_; lean_object* v___x_1589_; 
v_head_1586_ = lean_ctor_get(v_x_1416_, 0);
lean_inc_ref(v_head_1586_);
v_size_1587_ = lean_ctor_get(v_x_1416_, 1);
lean_inc(v_size_1587_);
v_first_1588_ = lean_ctor_get(v_x_1416_, 2);
lean_inc_ref(v_first_1588_);
lean_dec_ref_known(v_x_1416_, 3);
v___x_1589_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond(v_s_1414_, v_head_1586_, v_size_1587_, v_first_1588_);
return v___x_1589_;
}
case 4:
{
lean_object* v_err_1590_; 
v_err_1590_ = lean_ctor_get(v_x_1416_, 0);
lean_inc(v_err_1590_);
lean_dec_ref_known(v_x_1416_, 1);
v_err_1418_ = v_err_1590_;
goto v___jp_1417_;
}
case 5:
{
lean_object* v_chunk_1591_; 
v_chunk_1591_ = lean_ctor_get(v_x_1416_, 0);
lean_inc(v_chunk_1591_);
lean_dec_ref_known(v_x_1416_, 1);
if (lean_obj_tag(v_chunk_1591_) == 0)
{
lean_object* v_machine_1592_; lean_object* v_writer_1593_; lean_object* v_stage_1594_; lean_object* v_timer_1595_; lean_object* v_inputWanted_1596_; uint8_t v_handlerRunning_1597_; lean_object* v_pendingHead_1598_; uint8_t v_requestEnded_1599_; lean_object* v_dateSecond_1600_; lean_object* v___x_1602_; uint8_t v_isShared_1603_; uint8_t v_isSharedCheck_1640_; 
v_machine_1592_ = lean_ctor_get(v_s_1414_, 0);
lean_inc_ref(v_machine_1592_);
v_writer_1593_ = lean_ctor_get(v_machine_1592_, 1);
lean_inc_ref(v_writer_1593_);
v_stage_1594_ = lean_ctor_get(v_s_1414_, 1);
v_timer_1595_ = lean_ctor_get(v_s_1414_, 2);
v_inputWanted_1596_ = lean_ctor_get(v_s_1414_, 3);
v_handlerRunning_1597_ = lean_ctor_get_uint8(v_s_1414_, sizeof(void*)*6);
v_pendingHead_1598_ = lean_ctor_get(v_s_1414_, 4);
v_requestEnded_1599_ = lean_ctor_get_uint8(v_s_1414_, sizeof(void*)*6 + 2);
v_dateSecond_1600_ = lean_ctor_get(v_s_1414_, 5);
v_isSharedCheck_1640_ = !lean_is_exclusive(v_s_1414_);
if (v_isSharedCheck_1640_ == 0)
{
lean_object* v_unused_1641_; 
v_unused_1641_ = lean_ctor_get(v_s_1414_, 0);
lean_dec(v_unused_1641_);
v___x_1602_ = v_s_1414_;
v_isShared_1603_ = v_isSharedCheck_1640_;
goto v_resetjp_1601_;
}
else
{
lean_inc(v_dateSecond_1600_);
lean_inc(v_pendingHead_1598_);
lean_inc(v_inputWanted_1596_);
lean_inc(v_timer_1595_);
lean_inc(v_stage_1594_);
lean_dec(v_s_1414_);
v___x_1602_ = lean_box(0);
v_isShared_1603_ = v_isSharedCheck_1640_;
goto v_resetjp_1601_;
}
v_resetjp_1601_:
{
lean_object* v_reader_1604_; lean_object* v_config_1605_; lean_object* v_request_1606_; lean_object* v_response_1607_; lean_object* v_events_1608_; lean_object* v_error_1609_; lean_object* v_date_1610_; uint8_t v_keepAlive_1611_; uint8_t v_pullBodyStalled_1612_; lean_object* v___x_1614_; uint8_t v_isShared_1615_; uint8_t v_isSharedCheck_1638_; 
v_reader_1604_ = lean_ctor_get(v_machine_1592_, 0);
v_config_1605_ = lean_ctor_get(v_machine_1592_, 2);
v_request_1606_ = lean_ctor_get(v_machine_1592_, 3);
v_response_1607_ = lean_ctor_get(v_machine_1592_, 4);
v_events_1608_ = lean_ctor_get(v_machine_1592_, 5);
v_error_1609_ = lean_ctor_get(v_machine_1592_, 6);
v_date_1610_ = lean_ctor_get(v_machine_1592_, 7);
v_keepAlive_1611_ = lean_ctor_get_uint8(v_machine_1592_, sizeof(void*)*8);
v_pullBodyStalled_1612_ = lean_ctor_get_uint8(v_machine_1592_, sizeof(void*)*8 + 1);
v_isSharedCheck_1638_ = !lean_is_exclusive(v_machine_1592_);
if (v_isSharedCheck_1638_ == 0)
{
lean_object* v_unused_1639_; 
v_unused_1639_ = lean_ctor_get(v_machine_1592_, 1);
lean_dec(v_unused_1639_);
v___x_1614_ = v_machine_1592_;
v_isShared_1615_ = v_isSharedCheck_1638_;
goto v_resetjp_1613_;
}
else
{
lean_inc(v_date_1610_);
lean_inc(v_error_1609_);
lean_inc(v_events_1608_);
lean_inc(v_response_1607_);
lean_inc(v_request_1606_);
lean_inc(v_config_1605_);
lean_inc(v_reader_1604_);
lean_dec(v_machine_1592_);
v___x_1614_ = lean_box(0);
v_isShared_1615_ = v_isSharedCheck_1638_;
goto v_resetjp_1613_;
}
v_resetjp_1613_:
{
lean_object* v_state_1616_; lean_object* v_framing_1617_; lean_object* v_userData_1618_; lean_object* v_userDataBytes_1619_; lean_object* v_outputData_1620_; lean_object* v___x_1622_; uint8_t v_isShared_1623_; uint8_t v_isSharedCheck_1637_; 
v_state_1616_ = lean_ctor_get(v_writer_1593_, 0);
v_framing_1617_ = lean_ctor_get(v_writer_1593_, 1);
v_userData_1618_ = lean_ctor_get(v_writer_1593_, 2);
v_userDataBytes_1619_ = lean_ctor_get(v_writer_1593_, 3);
v_outputData_1620_ = lean_ctor_get(v_writer_1593_, 4);
v_isSharedCheck_1637_ = !lean_is_exclusive(v_writer_1593_);
if (v_isSharedCheck_1637_ == 0)
{
v___x_1622_ = v_writer_1593_;
v_isShared_1623_ = v_isSharedCheck_1637_;
goto v_resetjp_1621_;
}
else
{
lean_inc(v_outputData_1620_);
lean_inc(v_userDataBytes_1619_);
lean_inc(v_userData_1618_);
lean_inc(v_framing_1617_);
lean_inc(v_state_1616_);
lean_dec(v_writer_1593_);
v___x_1622_ = lean_box(0);
v_isShared_1623_ = v_isSharedCheck_1637_;
goto v_resetjp_1621_;
}
v_resetjp_1621_:
{
uint8_t v___x_1624_; lean_object* v___x_1626_; 
v___x_1624_ = 1;
if (v_isShared_1623_ == 0)
{
v___x_1626_ = v___x_1622_;
goto v_reusejp_1625_;
}
else
{
lean_object* v_reuseFailAlloc_1636_; 
v_reuseFailAlloc_1636_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1636_, 0, v_state_1616_);
lean_ctor_set(v_reuseFailAlloc_1636_, 1, v_framing_1617_);
lean_ctor_set(v_reuseFailAlloc_1636_, 2, v_userData_1618_);
lean_ctor_set(v_reuseFailAlloc_1636_, 3, v_userDataBytes_1619_);
lean_ctor_set(v_reuseFailAlloc_1636_, 4, v_outputData_1620_);
v___x_1626_ = v_reuseFailAlloc_1636_;
goto v_reusejp_1625_;
}
v_reusejp_1625_:
{
lean_object* v___x_1628_; 
lean_ctor_set_uint8(v___x_1626_, sizeof(void*)*5, v___x_1624_);
if (v_isShared_1615_ == 0)
{
lean_ctor_set(v___x_1614_, 1, v___x_1626_);
v___x_1628_ = v___x_1614_;
goto v_reusejp_1627_;
}
else
{
lean_object* v_reuseFailAlloc_1635_; 
v_reuseFailAlloc_1635_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v_reuseFailAlloc_1635_, 0, v_reader_1604_);
lean_ctor_set(v_reuseFailAlloc_1635_, 1, v___x_1626_);
lean_ctor_set(v_reuseFailAlloc_1635_, 2, v_config_1605_);
lean_ctor_set(v_reuseFailAlloc_1635_, 3, v_request_1606_);
lean_ctor_set(v_reuseFailAlloc_1635_, 4, v_response_1607_);
lean_ctor_set(v_reuseFailAlloc_1635_, 5, v_events_1608_);
lean_ctor_set(v_reuseFailAlloc_1635_, 6, v_error_1609_);
lean_ctor_set(v_reuseFailAlloc_1635_, 7, v_date_1610_);
lean_ctor_set_uint8(v_reuseFailAlloc_1635_, sizeof(void*)*8, v_keepAlive_1611_);
lean_ctor_set_uint8(v_reuseFailAlloc_1635_, sizeof(void*)*8 + 1, v_pullBodyStalled_1612_);
v___x_1628_ = v_reuseFailAlloc_1635_;
goto v_reusejp_1627_;
}
v_reusejp_1627_:
{
uint8_t v___x_1629_; lean_object* v___x_1631_; 
v___x_1629_ = 0;
if (v_isShared_1603_ == 0)
{
lean_ctor_set(v___x_1602_, 0, v___x_1628_);
v___x_1631_ = v___x_1602_;
goto v_reusejp_1630_;
}
else
{
lean_object* v_reuseFailAlloc_1634_; 
v_reuseFailAlloc_1634_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1634_, 0, v___x_1628_);
lean_ctor_set(v_reuseFailAlloc_1634_, 1, v_stage_1594_);
lean_ctor_set(v_reuseFailAlloc_1634_, 2, v_timer_1595_);
lean_ctor_set(v_reuseFailAlloc_1634_, 3, v_inputWanted_1596_);
lean_ctor_set(v_reuseFailAlloc_1634_, 4, v_pendingHead_1598_);
lean_ctor_set(v_reuseFailAlloc_1634_, 5, v_dateSecond_1600_);
lean_ctor_set_uint8(v_reuseFailAlloc_1634_, sizeof(void*)*6, v_handlerRunning_1597_);
lean_ctor_set_uint8(v_reuseFailAlloc_1634_, sizeof(void*)*6 + 2, v_requestEnded_1599_);
v___x_1631_ = v_reuseFailAlloc_1634_;
goto v_reusejp_1630_;
}
v_reusejp_1630_:
{
lean_object* v___x_1632_; lean_object* v___x_1633_; 
lean_ctor_set_uint8(v___x_1631_, sizeof(void*)*6 + 1, v___x_1629_);
v___x_1632_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond___closed__0));
v___x_1633_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1633_, 0, v___x_1631_);
lean_ctor_set(v___x_1633_, 1, v___x_1632_);
return v___x_1633_;
}
}
}
}
}
}
}
else
{
lean_object* v_val_1642_; lean_object* v_machine_1643_; lean_object* v_stage_1644_; lean_object* v_timer_1645_; lean_object* v_inputWanted_1646_; uint8_t v_handlerRunning_1647_; uint8_t v_responseBody_1648_; lean_object* v_pendingHead_1649_; uint8_t v_requestEnded_1650_; lean_object* v_dateSecond_1651_; lean_object* v___x_1653_; uint8_t v_isShared_1654_; uint8_t v_isSharedCheck_1705_; 
v_val_1642_ = lean_ctor_get(v_chunk_1591_, 0);
lean_inc(v_val_1642_);
lean_dec_ref_known(v_chunk_1591_, 1);
v_machine_1643_ = lean_ctor_get(v_s_1414_, 0);
v_stage_1644_ = lean_ctor_get(v_s_1414_, 1);
v_timer_1645_ = lean_ctor_get(v_s_1414_, 2);
v_inputWanted_1646_ = lean_ctor_get(v_s_1414_, 3);
v_handlerRunning_1647_ = lean_ctor_get_uint8(v_s_1414_, sizeof(void*)*6);
v_responseBody_1648_ = lean_ctor_get_uint8(v_s_1414_, sizeof(void*)*6 + 1);
v_pendingHead_1649_ = lean_ctor_get(v_s_1414_, 4);
v_requestEnded_1650_ = lean_ctor_get_uint8(v_s_1414_, sizeof(void*)*6 + 2);
v_dateSecond_1651_ = lean_ctor_get(v_s_1414_, 5);
v_isSharedCheck_1705_ = !lean_is_exclusive(v_s_1414_);
if (v_isSharedCheck_1705_ == 0)
{
v___x_1653_ = v_s_1414_;
v_isShared_1654_ = v_isSharedCheck_1705_;
goto v_resetjp_1652_;
}
else
{
lean_inc(v_dateSecond_1651_);
lean_inc(v_pendingHead_1649_);
lean_inc(v_inputWanted_1646_);
lean_inc(v_timer_1645_);
lean_inc(v_stage_1644_);
lean_inc(v_machine_1643_);
lean_dec(v_s_1414_);
v___x_1653_ = lean_box(0);
v_isShared_1654_ = v_isSharedCheck_1705_;
goto v_resetjp_1652_;
}
v_resetjp_1652_:
{
lean_object* v___y_1656_; lean_object* v___x_1662_; lean_object* v___x_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; uint8_t v___x_1667_; 
v___x_1662_ = lean_unsigned_to_nat(1u);
v___x_1663_ = lean_mk_empty_array_with_capacity(v___x_1662_);
v___x_1664_ = lean_array_push(v___x_1663_, v_val_1642_);
v___x_1665_ = lean_array_get_size(v___x_1664_);
v___x_1666_ = lean_unsigned_to_nat(0u);
v___x_1667_ = lean_nat_dec_eq(v___x_1665_, v___x_1666_);
if (v___x_1667_ == 0)
{
lean_object* v_writer_1668_; lean_object* v_reader_1669_; lean_object* v_config_1670_; lean_object* v_request_1671_; lean_object* v_response_1672_; lean_object* v_events_1673_; lean_object* v_error_1674_; lean_object* v_date_1675_; uint8_t v_keepAlive_1676_; uint8_t v_pullBodyStalled_1677_; lean_object* v___x_1679_; uint8_t v_isShared_1680_; uint8_t v_isSharedCheck_1704_; 
v_writer_1668_ = lean_ctor_get(v_machine_1643_, 1);
v_reader_1669_ = lean_ctor_get(v_machine_1643_, 0);
v_config_1670_ = lean_ctor_get(v_machine_1643_, 2);
v_request_1671_ = lean_ctor_get(v_machine_1643_, 3);
v_response_1672_ = lean_ctor_get(v_machine_1643_, 4);
v_events_1673_ = lean_ctor_get(v_machine_1643_, 5);
v_error_1674_ = lean_ctor_get(v_machine_1643_, 6);
v_date_1675_ = lean_ctor_get(v_machine_1643_, 7);
v_keepAlive_1676_ = lean_ctor_get_uint8(v_machine_1643_, sizeof(void*)*8);
v_pullBodyStalled_1677_ = lean_ctor_get_uint8(v_machine_1643_, sizeof(void*)*8 + 1);
v_isSharedCheck_1704_ = !lean_is_exclusive(v_machine_1643_);
if (v_isSharedCheck_1704_ == 0)
{
v___x_1679_ = v_machine_1643_;
v_isShared_1680_ = v_isSharedCheck_1704_;
goto v_resetjp_1678_;
}
else
{
lean_inc(v_date_1675_);
lean_inc(v_error_1674_);
lean_inc(v_events_1673_);
lean_inc(v_response_1672_);
lean_inc(v_request_1671_);
lean_inc(v_config_1670_);
lean_inc(v_writer_1668_);
lean_inc(v_reader_1669_);
lean_dec(v_machine_1643_);
v___x_1679_ = lean_box(0);
v_isShared_1680_ = v_isSharedCheck_1704_;
goto v_resetjp_1678_;
}
v_resetjp_1678_:
{
lean_object* v_state_1681_; lean_object* v_framing_1682_; lean_object* v_userData_1683_; lean_object* v_userDataBytes_1684_; uint8_t v_userClosedBody_1685_; lean_object* v_outputData_1686_; lean_object* v___x_1688_; uint8_t v_isShared_1689_; uint8_t v_isSharedCheck_1703_; 
v_state_1681_ = lean_ctor_get(v_writer_1668_, 0);
v_framing_1682_ = lean_ctor_get(v_writer_1668_, 1);
v_userData_1683_ = lean_ctor_get(v_writer_1668_, 2);
v_userDataBytes_1684_ = lean_ctor_get(v_writer_1668_, 3);
v_userClosedBody_1685_ = lean_ctor_get_uint8(v_writer_1668_, sizeof(void*)*5);
v_outputData_1686_ = lean_ctor_get(v_writer_1668_, 4);
v_isSharedCheck_1703_ = !lean_is_exclusive(v_writer_1668_);
if (v_isSharedCheck_1703_ == 0)
{
v___x_1688_ = v_writer_1668_;
v_isShared_1689_ = v_isSharedCheck_1703_;
goto v_resetjp_1687_;
}
else
{
lean_inc(v_outputData_1686_);
lean_inc(v_userDataBytes_1684_);
lean_inc(v_userData_1683_);
lean_inc(v_framing_1682_);
lean_inc(v_state_1681_);
lean_dec(v_writer_1668_);
v___x_1688_ = lean_box(0);
v_isShared_1689_ = v_isSharedCheck_1703_;
goto v_resetjp_1687_;
}
v_resetjp_1687_:
{
lean_object* v___x_1690_; lean_object* v___y_1692_; uint8_t v___x_1699_; 
v___x_1690_ = l_Array_append___redArg(v_userData_1683_, v___x_1664_);
v___x_1699_ = lean_nat_dec_lt(v___x_1666_, v___x_1665_);
if (v___x_1699_ == 0)
{
lean_dec_ref(v___x_1664_);
v___y_1692_ = v_userDataBytes_1684_;
goto v___jp_1691_;
}
else
{
size_t v___x_1700_; size_t v___x_1701_; lean_object* v___x_1702_; 
v___x_1700_ = ((size_t)0ULL);
v___x_1701_ = lean_usize_of_nat(v___x_1665_);
v___x_1702_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond_spec__0(v___x_1664_, v___x_1700_, v___x_1701_, v_userDataBytes_1684_);
lean_dec_ref(v___x_1664_);
v___y_1692_ = v___x_1702_;
goto v___jp_1691_;
}
v___jp_1691_:
{
lean_object* v___x_1694_; 
if (v_isShared_1689_ == 0)
{
lean_ctor_set(v___x_1688_, 3, v___y_1692_);
lean_ctor_set(v___x_1688_, 2, v___x_1690_);
v___x_1694_ = v___x_1688_;
goto v_reusejp_1693_;
}
else
{
lean_object* v_reuseFailAlloc_1698_; 
v_reuseFailAlloc_1698_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1698_, 0, v_state_1681_);
lean_ctor_set(v_reuseFailAlloc_1698_, 1, v_framing_1682_);
lean_ctor_set(v_reuseFailAlloc_1698_, 2, v___x_1690_);
lean_ctor_set(v_reuseFailAlloc_1698_, 3, v___y_1692_);
lean_ctor_set(v_reuseFailAlloc_1698_, 4, v_outputData_1686_);
lean_ctor_set_uint8(v_reuseFailAlloc_1698_, sizeof(void*)*5, v_userClosedBody_1685_);
v___x_1694_ = v_reuseFailAlloc_1698_;
goto v_reusejp_1693_;
}
v_reusejp_1693_:
{
lean_object* v___x_1696_; 
if (v_isShared_1680_ == 0)
{
lean_ctor_set(v___x_1679_, 1, v___x_1694_);
v___x_1696_ = v___x_1679_;
goto v_reusejp_1695_;
}
else
{
lean_object* v_reuseFailAlloc_1697_; 
v_reuseFailAlloc_1697_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v_reuseFailAlloc_1697_, 0, v_reader_1669_);
lean_ctor_set(v_reuseFailAlloc_1697_, 1, v___x_1694_);
lean_ctor_set(v_reuseFailAlloc_1697_, 2, v_config_1670_);
lean_ctor_set(v_reuseFailAlloc_1697_, 3, v_request_1671_);
lean_ctor_set(v_reuseFailAlloc_1697_, 4, v_response_1672_);
lean_ctor_set(v_reuseFailAlloc_1697_, 5, v_events_1673_);
lean_ctor_set(v_reuseFailAlloc_1697_, 6, v_error_1674_);
lean_ctor_set(v_reuseFailAlloc_1697_, 7, v_date_1675_);
lean_ctor_set_uint8(v_reuseFailAlloc_1697_, sizeof(void*)*8, v_keepAlive_1676_);
lean_ctor_set_uint8(v_reuseFailAlloc_1697_, sizeof(void*)*8 + 1, v_pullBodyStalled_1677_);
v___x_1696_ = v_reuseFailAlloc_1697_;
goto v_reusejp_1695_;
}
v_reusejp_1695_:
{
v___y_1656_ = v___x_1696_;
goto v___jp_1655_;
}
}
}
}
}
}
else
{
lean_dec_ref(v___x_1664_);
v___y_1656_ = v_machine_1643_;
goto v___jp_1655_;
}
v___jp_1655_:
{
lean_object* v___x_1658_; 
if (v_isShared_1654_ == 0)
{
lean_ctor_set(v___x_1653_, 0, v___y_1656_);
v___x_1658_ = v___x_1653_;
goto v_reusejp_1657_;
}
else
{
lean_object* v_reuseFailAlloc_1661_; 
v_reuseFailAlloc_1661_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1661_, 0, v___y_1656_);
lean_ctor_set(v_reuseFailAlloc_1661_, 1, v_stage_1644_);
lean_ctor_set(v_reuseFailAlloc_1661_, 2, v_timer_1645_);
lean_ctor_set(v_reuseFailAlloc_1661_, 3, v_inputWanted_1646_);
lean_ctor_set(v_reuseFailAlloc_1661_, 4, v_pendingHead_1649_);
lean_ctor_set(v_reuseFailAlloc_1661_, 5, v_dateSecond_1651_);
lean_ctor_set_uint8(v_reuseFailAlloc_1661_, sizeof(void*)*6, v_handlerRunning_1647_);
lean_ctor_set_uint8(v_reuseFailAlloc_1661_, sizeof(void*)*6 + 1, v_responseBody_1648_);
lean_ctor_set_uint8(v_reuseFailAlloc_1661_, sizeof(void*)*6 + 2, v_requestEnded_1650_);
v___x_1658_ = v_reuseFailAlloc_1661_;
goto v_reusejp_1657_;
}
v_reusejp_1657_:
{
lean_object* v___x_1659_; lean_object* v___x_1660_; 
v___x_1659_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1660_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1660_, 0, v___x_1658_);
lean_ctor_set(v___x_1660_, 1, v___x_1659_);
return v___x_1660_;
}
}
}
}
}
case 6:
{
lean_object* v_err_1706_; 
v_err_1706_ = lean_ctor_get(v_x_1416_, 0);
lean_inc(v_err_1706_);
lean_dec_ref_known(v_x_1416_, 1);
v_err_1418_ = v_err_1706_;
goto v___jp_1417_;
}
case 7:
{
uint8_t v_wanted_1707_; 
v_wanted_1707_ = lean_ctor_get_uint8(v_x_1416_, 0);
lean_dec_ref_known(v_x_1416_, 0);
if (v_wanted_1707_ == 0)
{
goto v___jp_1425_;
}
else
{
lean_object* v_machine_1708_; lean_object* v_stage_1709_; lean_object* v_timer_1710_; lean_object* v_inputWanted_1711_; uint8_t v_handlerRunning_1712_; uint8_t v_responseBody_1713_; lean_object* v_pendingHead_1714_; uint8_t v_requestEnded_1715_; lean_object* v_dateSecond_1716_; lean_object* v___x_1718_; uint8_t v_isShared_1719_; uint8_t v_isSharedCheck_1792_; 
v_machine_1708_ = lean_ctor_get(v_s_1414_, 0);
v_stage_1709_ = lean_ctor_get(v_s_1414_, 1);
v_timer_1710_ = lean_ctor_get(v_s_1414_, 2);
v_inputWanted_1711_ = lean_ctor_get(v_s_1414_, 3);
v_handlerRunning_1712_ = lean_ctor_get_uint8(v_s_1414_, sizeof(void*)*6);
v_responseBody_1713_ = lean_ctor_get_uint8(v_s_1414_, sizeof(void*)*6 + 1);
v_pendingHead_1714_ = lean_ctor_get(v_s_1414_, 4);
v_requestEnded_1715_ = lean_ctor_get_uint8(v_s_1414_, sizeof(void*)*6 + 2);
v_dateSecond_1716_ = lean_ctor_get(v_s_1414_, 5);
v_isSharedCheck_1792_ = !lean_is_exclusive(v_s_1414_);
if (v_isSharedCheck_1792_ == 0)
{
v___x_1718_ = v_s_1414_;
v_isShared_1719_ = v_isSharedCheck_1792_;
goto v_resetjp_1717_;
}
else
{
lean_inc(v_dateSecond_1716_);
lean_inc(v_pendingHead_1714_);
lean_inc(v_inputWanted_1711_);
lean_inc(v_timer_1710_);
lean_inc(v_stage_1709_);
lean_inc(v_machine_1708_);
lean_dec(v_s_1414_);
v___x_1718_ = lean_box(0);
v_isShared_1719_ = v_isSharedCheck_1792_;
goto v_resetjp_1717_;
}
v_resetjp_1717_:
{
uint8_t v___x_1720_; lean_object* v___x_1721_; lean_object* v_fst_1722_; lean_object* v_snd_1723_; lean_object* v___x_1725_; uint8_t v_isShared_1726_; uint8_t v_isSharedCheck_1791_; 
v___x_1720_ = 0;
v___x_1721_ = l___private_Std_Http_Protocol_H1_0__Std_Http_Protocol_H1_Machine_pullNextChunk(v___x_1720_, v_machine_1708_);
v_fst_1722_ = lean_ctor_get(v___x_1721_, 0);
v_snd_1723_ = lean_ctor_get(v___x_1721_, 1);
v_isSharedCheck_1791_ = !lean_is_exclusive(v___x_1721_);
if (v_isSharedCheck_1791_ == 0)
{
v___x_1725_ = v___x_1721_;
v_isShared_1726_ = v_isSharedCheck_1791_;
goto v_resetjp_1724_;
}
else
{
lean_inc(v_snd_1723_);
lean_inc(v_fst_1722_);
lean_dec(v___x_1721_);
v___x_1725_ = lean_box(0);
v_isShared_1726_ = v_isSharedCheck_1791_;
goto v_resetjp_1724_;
}
v_resetjp_1724_:
{
lean_object* v_reader_1727_; lean_object* v_writer_1728_; lean_object* v_config_1729_; lean_object* v_request_1730_; lean_object* v_response_1731_; lean_object* v_events_1732_; lean_object* v_error_1733_; lean_object* v_date_1734_; uint8_t v_keepAlive_1735_; lean_object* v___x_1737_; uint8_t v_isShared_1738_; uint8_t v_isSharedCheck_1790_; 
v_reader_1727_ = lean_ctor_get(v_fst_1722_, 0);
v_writer_1728_ = lean_ctor_get(v_fst_1722_, 1);
v_config_1729_ = lean_ctor_get(v_fst_1722_, 2);
v_request_1730_ = lean_ctor_get(v_fst_1722_, 3);
v_response_1731_ = lean_ctor_get(v_fst_1722_, 4);
v_events_1732_ = lean_ctor_get(v_fst_1722_, 5);
v_error_1733_ = lean_ctor_get(v_fst_1722_, 6);
v_date_1734_ = lean_ctor_get(v_fst_1722_, 7);
v_keepAlive_1735_ = lean_ctor_get_uint8(v_fst_1722_, sizeof(void*)*8);
v_isSharedCheck_1790_ = !lean_is_exclusive(v_fst_1722_);
if (v_isSharedCheck_1790_ == 0)
{
v___x_1737_ = v_fst_1722_;
v_isShared_1738_ = v_isSharedCheck_1790_;
goto v_resetjp_1736_;
}
else
{
lean_inc(v_date_1734_);
lean_inc(v_error_1733_);
lean_inc(v_events_1732_);
lean_inc(v_response_1731_);
lean_inc(v_request_1730_);
lean_inc(v_config_1729_);
lean_inc(v_writer_1728_);
lean_inc(v_reader_1727_);
lean_dec(v_fst_1722_);
v___x_1737_ = lean_box(0);
v_isShared_1738_ = v_isSharedCheck_1790_;
goto v_resetjp_1736_;
}
v_resetjp_1736_:
{
uint8_t v___y_1740_; uint8_t v___y_1772_; uint8_t v___y_1773_; uint8_t v___y_1776_; 
if (lean_obj_tag(v_snd_1723_) == 0)
{
lean_object* v_state_1785_; 
v_state_1785_ = lean_ctor_get(v_writer_1728_, 0);
switch(lean_obj_tag(v_state_1785_))
{
case 4:
{
uint8_t v___x_1786_; 
v___x_1786_ = 0;
v___y_1740_ = v___x_1786_;
goto v___jp_1739_;
}
case 5:
{
uint8_t v___x_1787_; 
v___x_1787_ = 0;
v___y_1740_ = v___x_1787_;
goto v___jp_1739_;
}
default: 
{
switch(lean_obj_tag(v_state_1785_))
{
case 2:
{
v___y_1776_ = v_wanted_1707_;
goto v___jp_1775_;
}
case 3:
{
v___y_1776_ = v_wanted_1707_;
goto v___jp_1775_;
}
case 4:
{
v___y_1776_ = v_wanted_1707_;
goto v___jp_1775_;
}
case 5:
{
v___y_1776_ = v_wanted_1707_;
goto v___jp_1775_;
}
default: 
{
uint8_t v___x_1788_; 
v___x_1788_ = 0;
v___y_1772_ = v_wanted_1707_;
v___y_1773_ = v___x_1788_;
goto v___jp_1771_;
}
}
}
}
}
else
{
uint8_t v___x_1789_; 
v___x_1789_ = 0;
v___y_1740_ = v___x_1789_;
goto v___jp_1739_;
}
v___jp_1739_:
{
lean_object* v___x_1742_; 
if (v_isShared_1738_ == 0)
{
v___x_1742_ = v___x_1737_;
goto v_reusejp_1741_;
}
else
{
lean_object* v_reuseFailAlloc_1770_; 
v_reuseFailAlloc_1770_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v_reuseFailAlloc_1770_, 0, v_reader_1727_);
lean_ctor_set(v_reuseFailAlloc_1770_, 1, v_writer_1728_);
lean_ctor_set(v_reuseFailAlloc_1770_, 2, v_config_1729_);
lean_ctor_set(v_reuseFailAlloc_1770_, 3, v_request_1730_);
lean_ctor_set(v_reuseFailAlloc_1770_, 4, v_response_1731_);
lean_ctor_set(v_reuseFailAlloc_1770_, 5, v_events_1732_);
lean_ctor_set(v_reuseFailAlloc_1770_, 6, v_error_1733_);
lean_ctor_set(v_reuseFailAlloc_1770_, 7, v_date_1734_);
lean_ctor_set_uint8(v_reuseFailAlloc_1770_, sizeof(void*)*8, v_keepAlive_1735_);
v___x_1742_ = v_reuseFailAlloc_1770_;
goto v_reusejp_1741_;
}
v_reusejp_1741_:
{
lean_ctor_set_uint8(v___x_1742_, sizeof(void*)*8 + 1, v___y_1740_);
if (lean_obj_tag(v_snd_1723_) == 0)
{
lean_object* v___x_1744_; 
if (v_isShared_1719_ == 0)
{
lean_ctor_set(v___x_1718_, 0, v___x_1742_);
v___x_1744_ = v___x_1718_;
goto v_reusejp_1743_;
}
else
{
lean_object* v_reuseFailAlloc_1749_; 
v_reuseFailAlloc_1749_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1749_, 0, v___x_1742_);
lean_ctor_set(v_reuseFailAlloc_1749_, 1, v_stage_1709_);
lean_ctor_set(v_reuseFailAlloc_1749_, 2, v_timer_1710_);
lean_ctor_set(v_reuseFailAlloc_1749_, 3, v_inputWanted_1711_);
lean_ctor_set(v_reuseFailAlloc_1749_, 4, v_pendingHead_1714_);
lean_ctor_set(v_reuseFailAlloc_1749_, 5, v_dateSecond_1716_);
lean_ctor_set_uint8(v_reuseFailAlloc_1749_, sizeof(void*)*6, v_handlerRunning_1712_);
lean_ctor_set_uint8(v_reuseFailAlloc_1749_, sizeof(void*)*6 + 1, v_responseBody_1713_);
lean_ctor_set_uint8(v_reuseFailAlloc_1749_, sizeof(void*)*6 + 2, v_requestEnded_1715_);
v___x_1744_ = v_reuseFailAlloc_1749_;
goto v_reusejp_1743_;
}
v_reusejp_1743_:
{
lean_object* v___x_1745_; lean_object* v___x_1747_; 
v___x_1745_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
if (v_isShared_1726_ == 0)
{
lean_ctor_set(v___x_1725_, 1, v___x_1745_);
lean_ctor_set(v___x_1725_, 0, v___x_1744_);
v___x_1747_ = v___x_1725_;
goto v_reusejp_1746_;
}
else
{
lean_object* v_reuseFailAlloc_1748_; 
v_reuseFailAlloc_1748_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1748_, 0, v___x_1744_);
lean_ctor_set(v_reuseFailAlloc_1748_, 1, v___x_1745_);
v___x_1747_ = v_reuseFailAlloc_1748_;
goto v_reusejp_1746_;
}
v_reusejp_1746_:
{
return v___x_1747_;
}
}
}
else
{
lean_object* v_val_1750_; uint8_t v_final_1751_; uint8_t v_incomplete_1752_; lean_object* v_chunk_1753_; lean_object* v___x_1755_; uint8_t v_isShared_1756_; uint8_t v_isSharedCheck_1769_; 
v_val_1750_ = lean_ctor_get(v_snd_1723_, 0);
lean_inc(v_val_1750_);
lean_dec_ref_known(v_snd_1723_, 1);
v_final_1751_ = lean_ctor_get_uint8(v_val_1750_, sizeof(void*)*1);
v_incomplete_1752_ = lean_ctor_get_uint8(v_val_1750_, sizeof(void*)*1 + 1);
v_chunk_1753_ = lean_ctor_get(v_val_1750_, 0);
v_isSharedCheck_1769_ = !lean_is_exclusive(v_val_1750_);
if (v_isSharedCheck_1769_ == 0)
{
v___x_1755_ = v_val_1750_;
v_isShared_1756_ = v_isSharedCheck_1769_;
goto v_resetjp_1754_;
}
else
{
lean_inc(v_chunk_1753_);
lean_dec(v_val_1750_);
v___x_1755_ = lean_box(0);
v_isShared_1756_ = v_isSharedCheck_1769_;
goto v_resetjp_1754_;
}
v_resetjp_1754_:
{
lean_object* v___x_1758_; 
if (v_isShared_1719_ == 0)
{
lean_ctor_set(v___x_1718_, 0, v___x_1742_);
v___x_1758_ = v___x_1718_;
goto v_reusejp_1757_;
}
else
{
lean_object* v_reuseFailAlloc_1768_; 
v_reuseFailAlloc_1768_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1768_, 0, v___x_1742_);
lean_ctor_set(v_reuseFailAlloc_1768_, 1, v_stage_1709_);
lean_ctor_set(v_reuseFailAlloc_1768_, 2, v_timer_1710_);
lean_ctor_set(v_reuseFailAlloc_1768_, 3, v_inputWanted_1711_);
lean_ctor_set(v_reuseFailAlloc_1768_, 4, v_pendingHead_1714_);
lean_ctor_set(v_reuseFailAlloc_1768_, 5, v_dateSecond_1716_);
lean_ctor_set_uint8(v_reuseFailAlloc_1768_, sizeof(void*)*6, v_handlerRunning_1712_);
lean_ctor_set_uint8(v_reuseFailAlloc_1768_, sizeof(void*)*6 + 1, v_responseBody_1713_);
lean_ctor_set_uint8(v_reuseFailAlloc_1768_, sizeof(void*)*6 + 2, v_requestEnded_1715_);
v___x_1758_ = v_reuseFailAlloc_1768_;
goto v_reusejp_1757_;
}
v_reusejp_1757_:
{
lean_object* v___x_1760_; 
if (v_isShared_1756_ == 0)
{
lean_ctor_set_tag(v___x_1755_, 6);
v___x_1760_ = v___x_1755_;
goto v_reusejp_1759_;
}
else
{
lean_object* v_reuseFailAlloc_1767_; 
v_reuseFailAlloc_1767_ = lean_alloc_ctor(6, 1, 2);
lean_ctor_set(v_reuseFailAlloc_1767_, 0, v_chunk_1753_);
v___x_1760_ = v_reuseFailAlloc_1767_;
goto v_reusejp_1759_;
}
v_reusejp_1759_:
{
lean_object* v___x_1761_; lean_object* v___x_1762_; lean_object* v___x_1763_; lean_object* v___x_1765_; 
lean_ctor_set_uint8(v___x_1760_, sizeof(void*)*1, v_incomplete_1752_);
lean_ctor_set_uint8(v___x_1760_, sizeof(void*)*1 + 1, v_final_1751_);
v___x_1761_ = lean_unsigned_to_nat(1u);
v___x_1762_ = lean_mk_empty_array_with_capacity(v___x_1761_);
v___x_1763_ = lean_array_push(v___x_1762_, v___x_1760_);
if (v_isShared_1726_ == 0)
{
lean_ctor_set(v___x_1725_, 1, v___x_1763_);
lean_ctor_set(v___x_1725_, 0, v___x_1758_);
v___x_1765_ = v___x_1725_;
goto v_reusejp_1764_;
}
else
{
lean_object* v_reuseFailAlloc_1766_; 
v_reuseFailAlloc_1766_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1766_, 0, v___x_1758_);
lean_ctor_set(v_reuseFailAlloc_1766_, 1, v___x_1763_);
v___x_1765_ = v_reuseFailAlloc_1766_;
goto v_reusejp_1764_;
}
v_reusejp_1764_:
{
return v___x_1765_;
}
}
}
}
}
}
}
v___jp_1771_:
{
lean_object* v_state_1774_; 
v_state_1774_ = lean_ctor_get(v_reader_1727_, 0);
if (lean_obj_tag(v_state_1774_) == 3)
{
v___y_1740_ = v___y_1772_;
goto v___jp_1739_;
}
else
{
v___y_1740_ = v___y_1773_;
goto v___jp_1739_;
}
}
v___jp_1775_:
{
lean_object* v_state_1777_; 
v_state_1777_ = lean_ctor_get(v_reader_1727_, 0);
if (lean_obj_tag(v_state_1777_) == 3)
{
lean_object* v_body_1778_; 
v_body_1778_ = lean_ctor_get(v_state_1777_, 0);
if (lean_obj_tag(v_body_1778_) == 0)
{
lean_object* v_remaining_1779_; lean_object* v___x_1780_; uint8_t v___x_1781_; 
v_remaining_1779_ = lean_ctor_get(v_body_1778_, 0);
v___x_1780_ = lean_unsigned_to_nat(0u);
v___x_1781_ = lean_nat_dec_eq(v_remaining_1779_, v___x_1780_);
if (v___x_1781_ == 0)
{
v___y_1772_ = v___y_1776_;
v___y_1773_ = v___x_1781_;
goto v___jp_1771_;
}
else
{
uint8_t v___x_1782_; 
v___x_1782_ = 0;
v___y_1740_ = v___x_1782_;
goto v___jp_1739_;
}
}
else
{
uint8_t v___x_1783_; 
v___x_1783_ = 0;
v___y_1772_ = v___y_1776_;
v___y_1773_ = v___x_1783_;
goto v___jp_1771_;
}
}
else
{
uint8_t v___x_1784_; 
v___x_1784_ = 0;
v___y_1772_ = v___y_1776_;
v___y_1773_ = v___x_1784_;
goto v___jp_1771_;
}
}
}
}
}
}
}
case 9:
{
uint8_t v_byTimer_1793_; 
v_byTimer_1793_ = lean_ctor_get_uint8(v_x_1416_, 0);
if (v_byTimer_1793_ == 0)
{
uint8_t v_deadline_1794_; 
v_deadline_1794_ = lean_ctor_get_uint8(v_x_1416_, 1);
lean_dec_ref_known(v_x_1416_, 0);
if (v_deadline_1794_ == 0)
{
lean_object* v___x_1795_; lean_object* v___x_1796_; lean_object* v___x_1797_; 
v___x_1795_ = lean_box(55);
v___x_1796_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1797_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_abortWith(v_s_1414_, v___x_1795_, v___x_1796_);
return v___x_1797_;
}
else
{
lean_object* v___x_1798_; 
v___x_1798_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_timeOut(v_s_1414_);
return v___x_1798_;
}
}
else
{
lean_object* v_timer_1799_; 
lean_dec_ref_known(v_x_1416_, 0);
v_timer_1799_ = lean_ctor_get(v_s_1414_, 2);
if (lean_obj_tag(v_timer_1799_) == 0)
{
lean_object* v___x_1800_; lean_object* v___x_1801_; 
v___x_1800_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1801_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_finish(v_s_1414_, v___x_1800_);
return v___x_1801_;
}
else
{
lean_object* v___x_1802_; 
v___x_1802_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_timeOut(v_s_1414_);
return v___x_1802_;
}
}
}
case 10:
{
lean_object* v___x_1803_; lean_object* v___x_1804_; 
v___x_1803_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1804_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_finish(v_s_1414_, v___x_1803_);
return v___x_1804_;
}
default: 
{
lean_dec(v_x_1416_);
goto v___jp_1428_;
}
}
v___jp_1417_:
{
lean_object* v___x_1419_; lean_object* v___x_1420_; lean_object* v___x_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; 
v___x_1419_ = lean_box(52);
v___x_1420_ = lean_alloc_ctor(11, 1, 0);
lean_ctor_set(v___x_1420_, 0, v_err_1418_);
v___x_1421_ = lean_unsigned_to_nat(1u);
v___x_1422_ = lean_mk_empty_array_with_capacity(v___x_1421_);
v___x_1423_ = lean_array_push(v___x_1422_, v___x_1420_);
v___x_1424_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_abortWith(v_s_1414_, v___x_1419_, v___x_1423_);
return v___x_1424_;
}
v___jp_1425_:
{
lean_object* v___x_1426_; lean_object* v___x_1427_; 
v___x_1426_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1427_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1427_, 0, v_s_1414_);
lean_ctor_set(v___x_1427_, 1, v___x_1426_);
return v___x_1427_;
}
v___jp_1428_:
{
lean_object* v___x_1429_; lean_object* v___x_1430_; 
v___x_1429_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1430_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1430_, 0, v_s_1414_);
lean_ctor_set(v___x_1430_, 1, v___x_1429_);
return v___x_1430_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_apply___boxed(lean_object* v_cfg_1805_, lean_object* v_s_1806_, lean_object* v_now_1807_, lean_object* v_x_1808_){
_start:
{
lean_object* v_res_1809_; 
v_res_1809_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_apply(v_cfg_1805_, v_s_1806_, v_now_1807_, v_x_1808_);
lean_dec(v_now_1807_);
lean_dec_ref(v_cfg_1805_);
return v_res_1809_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate_spec__0(lean_object* v_x_1810_, lean_object* v_x_1811_){
_start:
{
if (lean_obj_tag(v_x_1810_) == 0)
{
if (lean_obj_tag(v_x_1811_) == 0)
{
uint8_t v___x_1812_; 
v___x_1812_ = 1;
return v___x_1812_;
}
else
{
uint8_t v___x_1813_; 
v___x_1813_ = 0;
return v___x_1813_;
}
}
else
{
if (lean_obj_tag(v_x_1811_) == 0)
{
uint8_t v___x_1814_; 
v___x_1814_ = 0;
return v___x_1814_;
}
else
{
lean_object* v_val_1815_; lean_object* v_val_1816_; uint8_t v___x_1817_; 
v_val_1815_ = lean_ctor_get(v_x_1810_, 0);
v_val_1816_ = lean_ctor_get(v_x_1811_, 0);
v___x_1817_ = lean_int_dec_eq(v_val_1815_, v_val_1816_);
return v___x_1817_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate_spec__0___boxed(lean_object* v_x_1818_, lean_object* v_x_1819_){
_start:
{
uint8_t v_res_1820_; lean_object* v_r_1821_; 
v_res_1820_ = l_instBEqOption_beq___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate_spec__0(v_x_1818_, v_x_1819_);
lean_dec(v_x_1819_);
lean_dec(v_x_1818_);
v_r_1821_ = lean_box(v_res_1820_);
return v_r_1821_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate_spec__2(lean_object* v_a_1822_){
_start:
{
lean_object* v___x_1823_; 
v___x_1823_ = lean_nat_to_int(v_a_1822_);
return v___x_1823_;
}
}
LEAN_EXPORT lean_object* l_Int_cast___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate_spec__3(lean_object* v_a_1824_){
_start:
{
lean_object* v___x_1825_; 
v___x_1825_ = l_Rat_ofInt(v_a_1824_);
return v___x_1825_;
}
}
static lean_object* _init_l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___lam__0___closed__0(void){
_start:
{
lean_object* v___x_1826_; lean_object* v___x_1827_; 
v___x_1826_ = lean_unsigned_to_nat(1000000000u);
v___x_1827_ = lean_nat_to_int(v___x_1826_);
return v___x_1827_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___lam__0(lean_object* v_tz_1828_, lean_object* v___x_1829_, lean_object* v_second_1830_, lean_object* v_nano_1831_, lean_object* v_x_1832_){
_start:
{
lean_object* v_offset_1833_; lean_object* v___x_1834_; lean_object* v___x_1835_; lean_object* v___x_1836_; lean_object* v_nanos_1837_; lean_object* v___x_1838_; lean_object* v_nanos_1839_; lean_object* v___x_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; 
v_offset_1833_ = lean_ctor_get(v_tz_1828_, 0);
v___x_1834_ = lean_nat_to_int(v___x_1829_);
v___x_1835_ = lean_obj_once(&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___lam__0___closed__0, &l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___lam__0___closed__0_once, _init_l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___lam__0___closed__0);
v___x_1836_ = lean_int_mul(v_second_1830_, v___x_1835_);
v_nanos_1837_ = lean_int_add(v___x_1836_, v_nano_1831_);
lean_dec(v___x_1836_);
v___x_1838_ = lean_int_mul(v_offset_1833_, v___x_1835_);
v_nanos_1839_ = lean_int_add(v___x_1838_, v___x_1834_);
lean_dec(v___x_1834_);
lean_dec(v___x_1838_);
v___x_1840_ = lean_int_add(v_nanos_1837_, v_nanos_1839_);
lean_dec(v_nanos_1839_);
lean_dec(v_nanos_1837_);
v___x_1841_ = l_Std_Time_Duration_ofNanoseconds(v___x_1840_);
lean_dec(v___x_1840_);
v___x_1842_ = l_Std_Time_PlainDateTime_ofWallTime(v___x_1841_);
return v___x_1842_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___lam__0___boxed(lean_object* v_tz_1843_, lean_object* v___x_1844_, lean_object* v_second_1845_, lean_object* v_nano_1846_, lean_object* v_x_1847_){
_start:
{
lean_object* v_res_1848_; 
v_res_1848_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___lam__0(v_tz_1843_, v___x_1844_, v_second_1845_, v_nano_1846_, v_x_1847_);
lean_dec(v_nano_1846_);
lean_dec(v_second_1845_);
lean_dec_ref(v_tz_1843_);
return v_res_1848_;
}
}
static lean_object* _init_l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__0(void){
_start:
{
lean_object* v___x_1849_; lean_object* v___x_1850_; 
v___x_1849_ = lean_unsigned_to_nat(0u);
v___x_1850_ = lean_nat_to_int(v___x_1849_);
return v___x_1850_;
}
}
static lean_object* _init_l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__3(void){
_start:
{
lean_object* v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; 
v___x_1854_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__2));
v___x_1855_ = lean_obj_once(&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__0, &l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__0_once, _init_l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__0);
v___x_1856_ = l_Std_Time_TimeZone_ZoneRules_fixedOffsetZone(v___x_1855_, v___x_1854_, v___x_1854_);
return v___x_1856_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate(lean_object* v_cfg_1857_, lean_object* v_s_1858_, lean_object* v_wall_1859_){
_start:
{
if (lean_obj_tag(v_wall_1859_) == 0)
{
return v_s_1858_;
}
else
{
uint8_t v_generateDate_1860_; 
v_generateDate_1860_ = lean_ctor_get_uint8(v_cfg_1857_, sizeof(void*)*28 + 1);
if (v_generateDate_1860_ == 0)
{
lean_dec_ref_known(v_wall_1859_, 1);
return v_s_1858_;
}
else
{
lean_object* v_val_1861_; lean_object* v___x_1863_; uint8_t v_isShared_1864_; uint8_t v_isSharedCheck_1919_; 
v_val_1861_ = lean_ctor_get(v_wall_1859_, 0);
v_isSharedCheck_1919_ = !lean_is_exclusive(v_wall_1859_);
if (v_isSharedCheck_1919_ == 0)
{
v___x_1863_ = v_wall_1859_;
v_isShared_1864_ = v_isSharedCheck_1919_;
goto v_resetjp_1862_;
}
else
{
lean_inc(v_val_1861_);
lean_dec(v_wall_1859_);
v___x_1863_ = lean_box(0);
v_isShared_1864_ = v_isSharedCheck_1919_;
goto v_resetjp_1862_;
}
v_resetjp_1862_:
{
lean_object* v_second_1865_; lean_object* v_nano_1866_; lean_object* v_machine_1867_; lean_object* v_stage_1868_; lean_object* v_timer_1869_; lean_object* v_inputWanted_1870_; uint8_t v_handlerRunning_1871_; uint8_t v_responseBody_1872_; lean_object* v_pendingHead_1873_; uint8_t v_requestEnded_1874_; lean_object* v_dateSecond_1875_; lean_object* v___x_1877_; 
v_second_1865_ = lean_ctor_get(v_val_1861_, 0);
v_nano_1866_ = lean_ctor_get(v_val_1861_, 1);
v_machine_1867_ = lean_ctor_get(v_s_1858_, 0);
lean_inc_ref(v_machine_1867_);
v_stage_1868_ = lean_ctor_get(v_s_1858_, 1);
v_timer_1869_ = lean_ctor_get(v_s_1858_, 2);
v_inputWanted_1870_ = lean_ctor_get(v_s_1858_, 3);
v_handlerRunning_1871_ = lean_ctor_get_uint8(v_s_1858_, sizeof(void*)*6);
v_responseBody_1872_ = lean_ctor_get_uint8(v_s_1858_, sizeof(void*)*6 + 1);
v_pendingHead_1873_ = lean_ctor_get(v_s_1858_, 4);
v_requestEnded_1874_ = lean_ctor_get_uint8(v_s_1858_, sizeof(void*)*6 + 2);
v_dateSecond_1875_ = lean_ctor_get(v_s_1858_, 5);
lean_inc(v_second_1865_);
if (v_isShared_1864_ == 0)
{
lean_ctor_set(v___x_1863_, 0, v_second_1865_);
v___x_1877_ = v___x_1863_;
goto v_reusejp_1876_;
}
else
{
lean_object* v_reuseFailAlloc_1918_; 
v_reuseFailAlloc_1918_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1918_, 0, v_second_1865_);
v___x_1877_ = v_reuseFailAlloc_1918_;
goto v_reusejp_1876_;
}
v_reusejp_1876_:
{
uint8_t v___x_1878_; 
v___x_1878_ = l_instBEqOption_beq___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate_spec__0(v_dateSecond_1875_, v___x_1877_);
if (v___x_1878_ == 0)
{
lean_object* v___x_1880_; uint8_t v_isShared_1881_; uint8_t v_isSharedCheck_1911_; 
lean_inc(v_pendingHead_1873_);
lean_inc(v_inputWanted_1870_);
lean_inc(v_timer_1869_);
lean_inc(v_stage_1868_);
v_isSharedCheck_1911_ = !lean_is_exclusive(v_s_1858_);
if (v_isSharedCheck_1911_ == 0)
{
lean_object* v_unused_1912_; lean_object* v_unused_1913_; lean_object* v_unused_1914_; lean_object* v_unused_1915_; lean_object* v_unused_1916_; lean_object* v_unused_1917_; 
v_unused_1912_ = lean_ctor_get(v_s_1858_, 5);
lean_dec(v_unused_1912_);
v_unused_1913_ = lean_ctor_get(v_s_1858_, 4);
lean_dec(v_unused_1913_);
v_unused_1914_ = lean_ctor_get(v_s_1858_, 3);
lean_dec(v_unused_1914_);
v_unused_1915_ = lean_ctor_get(v_s_1858_, 2);
lean_dec(v_unused_1915_);
v_unused_1916_ = lean_ctor_get(v_s_1858_, 1);
lean_dec(v_unused_1916_);
v_unused_1917_ = lean_ctor_get(v_s_1858_, 0);
lean_dec(v_unused_1917_);
v___x_1880_ = v_s_1858_;
v_isShared_1881_ = v_isSharedCheck_1911_;
goto v_resetjp_1879_;
}
else
{
lean_dec(v_s_1858_);
v___x_1880_ = lean_box(0);
v_isShared_1881_ = v_isSharedCheck_1911_;
goto v_resetjp_1879_;
}
v_resetjp_1879_:
{
lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v_reader_1884_; lean_object* v_writer_1885_; lean_object* v_config_1886_; lean_object* v_request_1887_; lean_object* v_response_1888_; lean_object* v_events_1889_; lean_object* v_error_1890_; uint8_t v_keepAlive_1891_; uint8_t v_pullBodyStalled_1892_; lean_object* v___x_1894_; uint8_t v_isShared_1895_; uint8_t v_isSharedCheck_1909_; 
v___x_1882_ = lean_unsigned_to_nat(0u);
v___x_1883_ = lean_obj_once(&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__3, &l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__3_once, _init_l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__3);
v_reader_1884_ = lean_ctor_get(v_machine_1867_, 0);
v_writer_1885_ = lean_ctor_get(v_machine_1867_, 1);
v_config_1886_ = lean_ctor_get(v_machine_1867_, 2);
v_request_1887_ = lean_ctor_get(v_machine_1867_, 3);
v_response_1888_ = lean_ctor_get(v_machine_1867_, 4);
v_events_1889_ = lean_ctor_get(v_machine_1867_, 5);
v_error_1890_ = lean_ctor_get(v_machine_1867_, 6);
v_keepAlive_1891_ = lean_ctor_get_uint8(v_machine_1867_, sizeof(void*)*8);
v_pullBodyStalled_1892_ = lean_ctor_get_uint8(v_machine_1867_, sizeof(void*)*8 + 1);
v_isSharedCheck_1909_ = !lean_is_exclusive(v_machine_1867_);
if (v_isSharedCheck_1909_ == 0)
{
lean_object* v_unused_1910_; 
v_unused_1910_ = lean_ctor_get(v_machine_1867_, 7);
lean_dec(v_unused_1910_);
v___x_1894_ = v_machine_1867_;
v_isShared_1895_ = v_isSharedCheck_1909_;
goto v_resetjp_1893_;
}
else
{
lean_inc(v_error_1890_);
lean_inc(v_events_1889_);
lean_inc(v_response_1888_);
lean_inc(v_request_1887_);
lean_inc(v_config_1886_);
lean_inc(v_writer_1885_);
lean_inc(v_reader_1884_);
lean_dec(v_machine_1867_);
v___x_1894_ = lean_box(0);
v_isShared_1895_ = v_isSharedCheck_1909_;
goto v_resetjp_1893_;
}
v_resetjp_1893_:
{
lean_object* v_tz_1896_; lean_object* v___f_1897_; lean_object* v___x_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v_date_1901_; lean_object* v___x_1902_; lean_object* v___x_1904_; 
v_tz_1896_ = l_Std_Time_TimeZone_ZoneRules_timezoneAt(v___x_1883_, v_val_1861_);
lean_inc(v_nano_1866_);
lean_inc(v_second_1865_);
lean_inc_ref(v_tz_1896_);
v___f_1897_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1897_, 0, v_tz_1896_);
lean_closure_set(v___f_1897_, 1, v___x_1882_);
lean_closure_set(v___f_1897_, 2, v_second_1865_);
lean_closure_set(v___f_1897_, 3, v_nano_1866_);
v___x_1898_ = lean_mk_thunk(v___f_1897_);
v___x_1899_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1899_, 0, v___x_1898_);
lean_ctor_set(v___x_1899_, 1, v_val_1861_);
lean_ctor_set(v___x_1899_, 2, v___x_1883_);
lean_ctor_set(v___x_1899_, 3, v_tz_1896_);
v___x_1900_ = l_Std_Time_DateTime_toHTTPDateString(v___x_1899_);
v_date_1901_ = l_Std_Http_Header_Value_ofString_x21(v___x_1900_);
v___x_1902_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1902_, 0, v_date_1901_);
if (v_isShared_1895_ == 0)
{
lean_ctor_set(v___x_1894_, 7, v___x_1902_);
v___x_1904_ = v___x_1894_;
goto v_reusejp_1903_;
}
else
{
lean_object* v_reuseFailAlloc_1908_; 
v_reuseFailAlloc_1908_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v_reuseFailAlloc_1908_, 0, v_reader_1884_);
lean_ctor_set(v_reuseFailAlloc_1908_, 1, v_writer_1885_);
lean_ctor_set(v_reuseFailAlloc_1908_, 2, v_config_1886_);
lean_ctor_set(v_reuseFailAlloc_1908_, 3, v_request_1887_);
lean_ctor_set(v_reuseFailAlloc_1908_, 4, v_response_1888_);
lean_ctor_set(v_reuseFailAlloc_1908_, 5, v_events_1889_);
lean_ctor_set(v_reuseFailAlloc_1908_, 6, v_error_1890_);
lean_ctor_set(v_reuseFailAlloc_1908_, 7, v___x_1902_);
lean_ctor_set_uint8(v_reuseFailAlloc_1908_, sizeof(void*)*8, v_keepAlive_1891_);
lean_ctor_set_uint8(v_reuseFailAlloc_1908_, sizeof(void*)*8 + 1, v_pullBodyStalled_1892_);
v___x_1904_ = v_reuseFailAlloc_1908_;
goto v_reusejp_1903_;
}
v_reusejp_1903_:
{
lean_object* v___x_1906_; 
if (v_isShared_1881_ == 0)
{
lean_ctor_set(v___x_1880_, 5, v___x_1877_);
lean_ctor_set(v___x_1880_, 0, v___x_1904_);
v___x_1906_ = v___x_1880_;
goto v_reusejp_1905_;
}
else
{
lean_object* v_reuseFailAlloc_1907_; 
v_reuseFailAlloc_1907_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1907_, 0, v___x_1904_);
lean_ctor_set(v_reuseFailAlloc_1907_, 1, v_stage_1868_);
lean_ctor_set(v_reuseFailAlloc_1907_, 2, v_timer_1869_);
lean_ctor_set(v_reuseFailAlloc_1907_, 3, v_inputWanted_1870_);
lean_ctor_set(v_reuseFailAlloc_1907_, 4, v_pendingHead_1873_);
lean_ctor_set(v_reuseFailAlloc_1907_, 5, v___x_1877_);
lean_ctor_set_uint8(v_reuseFailAlloc_1907_, sizeof(void*)*6, v_handlerRunning_1871_);
lean_ctor_set_uint8(v_reuseFailAlloc_1907_, sizeof(void*)*6 + 1, v_responseBody_1872_);
lean_ctor_set_uint8(v_reuseFailAlloc_1907_, sizeof(void*)*6 + 2, v_requestEnded_1874_);
v___x_1906_ = v_reuseFailAlloc_1907_;
goto v_reusejp_1905_;
}
v_reusejp_1905_:
{
return v___x_1906_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_1877_);
lean_dec_ref(v_machine_1867_);
lean_dec(v_val_1861_);
return v_s_1858_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___boxed(lean_object* v_cfg_1920_, lean_object* v_s_1921_, lean_object* v_wall_1922_){
_start:
{
lean_object* v_res_1923_; 
v_res_1923_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate(v_cfg_1920_, v_s_1921_, v_wall_1922_);
lean_dec_ref(v_cfg_1920_);
return v_res_1923_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate_spec__1(lean_object* v_a_1924_){
_start:
{
lean_object* v___x_1925_; lean_object* v___x_1926_; 
v___x_1925_ = lean_nat_to_int(v_a_1924_);
v___x_1926_ = l_Rat_ofInt(v___x_1925_);
return v___x_1926_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_step(lean_object* v_cfg_1927_, lean_object* v_s_1928_, lean_object* v_now_1929_, lean_object* v_input_1930_, lean_object* v_wall_1931_){
_start:
{
lean_object* v_s_1932_; lean_object* v_stage_1939_; 
v_s_1932_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate(v_cfg_1927_, v_s_1928_, v_wall_1931_);
v_stage_1939_ = lean_ctor_get(v_s_1932_, 1);
switch(lean_obj_tag(v_stage_1939_))
{
case 0:
{
lean_object* v___x_1940_; 
lean_dec(v_input_1930_);
v___x_1940_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass(v_s_1932_);
return v___x_1940_;
}
case 1:
{
if (lean_obj_tag(v_input_1930_) == 2)
{
uint8_t v_ok_1941_; 
v_ok_1941_ = lean_ctor_get_uint8(v_input_1930_, 0);
lean_dec_ref_known(v_input_1930_, 0);
if (v_ok_1941_ == 0)
{
lean_object* v___x_1942_; lean_object* v___x_1943_; 
v___x_1942_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1943_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_finish(v_s_1932_, v___x_1942_);
return v___x_1943_;
}
else
{
lean_object* v_events_1944_; lean_object* v___x_1945_; lean_object* v___x_1946_; 
v_events_1944_ = lean_ctor_get(v_stage_1939_, 0);
lean_inc(v_events_1944_);
v___x_1945_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1946_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents(v_cfg_1927_, v_now_1929_, v_s_1932_, v___x_1945_, v_events_1944_);
return v___x_1946_;
}
}
else
{
lean_dec(v_input_1930_);
goto v___jp_1936_;
}
}
case 2:
{
lean_object* v_machine_1947_; lean_object* v_timer_1948_; lean_object* v_inputWanted_1949_; uint8_t v_handlerRunning_1950_; uint8_t v_responseBody_1951_; lean_object* v_pendingHead_1952_; uint8_t v_requestEnded_1953_; lean_object* v_dateSecond_1954_; lean_object* v_events_1955_; lean_object* v___y_1957_; 
v_machine_1947_ = lean_ctor_get(v_s_1932_, 0);
v_timer_1948_ = lean_ctor_get(v_s_1932_, 2);
v_inputWanted_1949_ = lean_ctor_get(v_s_1932_, 3);
v_handlerRunning_1950_ = lean_ctor_get_uint8(v_s_1932_, sizeof(void*)*6);
v_responseBody_1951_ = lean_ctor_get_uint8(v_s_1932_, sizeof(void*)*6 + 1);
v_pendingHead_1952_ = lean_ctor_get(v_s_1932_, 4);
v_requestEnded_1953_ = lean_ctor_get_uint8(v_s_1932_, sizeof(void*)*6 + 2);
v_dateSecond_1954_ = lean_ctor_get(v_s_1932_, 5);
v_events_1955_ = lean_ctor_get(v_stage_1939_, 0);
if (lean_obj_tag(v_input_1930_) == 8)
{
lean_object* v___x_1961_; uint8_t v_isShared_1962_; uint8_t v_isSharedCheck_1977_; 
lean_inc(v_events_1955_);
lean_inc(v_dateSecond_1954_);
lean_inc(v_pendingHead_1952_);
lean_inc(v_inputWanted_1949_);
lean_inc(v_timer_1948_);
lean_inc_ref(v_machine_1947_);
lean_inc_ref(v_stage_1939_);
v_isSharedCheck_1977_ = !lean_is_exclusive(v_s_1932_);
if (v_isSharedCheck_1977_ == 0)
{
lean_object* v_unused_1978_; lean_object* v_unused_1979_; lean_object* v_unused_1980_; lean_object* v_unused_1981_; lean_object* v_unused_1982_; lean_object* v_unused_1983_; 
v_unused_1978_ = lean_ctor_get(v_s_1932_, 5);
lean_dec(v_unused_1978_);
v_unused_1979_ = lean_ctor_get(v_s_1932_, 4);
lean_dec(v_unused_1979_);
v_unused_1980_ = lean_ctor_get(v_s_1932_, 3);
lean_dec(v_unused_1980_);
v_unused_1981_ = lean_ctor_get(v_s_1932_, 2);
lean_dec(v_unused_1981_);
v_unused_1982_ = lean_ctor_get(v_s_1932_, 1);
lean_dec(v_unused_1982_);
v_unused_1983_ = lean_ctor_get(v_s_1932_, 0);
lean_dec(v_unused_1983_);
v___x_1961_ = v_s_1932_;
v_isShared_1962_ = v_isSharedCheck_1977_;
goto v_resetjp_1960_;
}
else
{
lean_dec(v_s_1932_);
v___x_1961_ = lean_box(0);
v_isShared_1962_ = v_isSharedCheck_1977_;
goto v_resetjp_1960_;
}
v_resetjp_1960_:
{
uint8_t v_accept_1963_; lean_object* v___y_1965_; 
v_accept_1963_ = lean_ctor_get_uint8(v_input_1930_, 0);
lean_dec_ref_known(v_input_1930_, 0);
if (v_accept_1963_ == 0)
{
lean_object* v___x_1975_; 
v___x_1975_ = lean_box(40);
v___y_1965_ = v___x_1975_;
goto v___jp_1964_;
}
else
{
lean_object* v___x_1976_; 
v___x_1976_ = lean_box(0);
v___y_1965_ = v___x_1976_;
goto v___jp_1964_;
}
v___jp_1964_:
{
uint8_t v___x_1966_; lean_object* v___x_1967_; 
v___x_1966_ = 0;
lean_inc(v___y_1965_);
v___x_1967_ = l_Std_Http_Protocol_H1_Machine_canContinue(v___x_1966_, v_machine_1947_, v___y_1965_);
if (v_accept_1963_ == 0)
{
lean_object* v___x_1968_; lean_object* v___x_1970_; 
lean_dec(v_pendingHead_1952_);
v___x_1968_ = lean_box(0);
if (v_isShared_1962_ == 0)
{
lean_ctor_set(v___x_1961_, 4, v___x_1968_);
lean_ctor_set(v___x_1961_, 0, v___x_1967_);
v___x_1970_ = v___x_1961_;
goto v_reusejp_1969_;
}
else
{
lean_object* v_reuseFailAlloc_1971_; 
v_reuseFailAlloc_1971_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1971_, 0, v___x_1967_);
lean_ctor_set(v_reuseFailAlloc_1971_, 1, v_stage_1939_);
lean_ctor_set(v_reuseFailAlloc_1971_, 2, v_timer_1948_);
lean_ctor_set(v_reuseFailAlloc_1971_, 3, v_inputWanted_1949_);
lean_ctor_set(v_reuseFailAlloc_1971_, 4, v___x_1968_);
lean_ctor_set(v_reuseFailAlloc_1971_, 5, v_dateSecond_1954_);
lean_ctor_set_uint8(v_reuseFailAlloc_1971_, sizeof(void*)*6, v_handlerRunning_1950_);
lean_ctor_set_uint8(v_reuseFailAlloc_1971_, sizeof(void*)*6 + 1, v_responseBody_1951_);
lean_ctor_set_uint8(v_reuseFailAlloc_1971_, sizeof(void*)*6 + 2, v_requestEnded_1953_);
v___x_1970_ = v_reuseFailAlloc_1971_;
goto v_reusejp_1969_;
}
v_reusejp_1969_:
{
v___y_1957_ = v___x_1970_;
goto v___jp_1956_;
}
}
else
{
lean_object* v_s_1973_; 
if (v_isShared_1962_ == 0)
{
lean_ctor_set(v___x_1961_, 0, v___x_1967_);
v_s_1973_ = v___x_1961_;
goto v_reusejp_1972_;
}
else
{
lean_object* v_reuseFailAlloc_1974_; 
v_reuseFailAlloc_1974_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1974_, 0, v___x_1967_);
lean_ctor_set(v_reuseFailAlloc_1974_, 1, v_stage_1939_);
lean_ctor_set(v_reuseFailAlloc_1974_, 2, v_timer_1948_);
lean_ctor_set(v_reuseFailAlloc_1974_, 3, v_inputWanted_1949_);
lean_ctor_set(v_reuseFailAlloc_1974_, 4, v_pendingHead_1952_);
lean_ctor_set(v_reuseFailAlloc_1974_, 5, v_dateSecond_1954_);
lean_ctor_set_uint8(v_reuseFailAlloc_1974_, sizeof(void*)*6, v_handlerRunning_1950_);
lean_ctor_set_uint8(v_reuseFailAlloc_1974_, sizeof(void*)*6 + 1, v_responseBody_1951_);
lean_ctor_set_uint8(v_reuseFailAlloc_1974_, sizeof(void*)*6 + 2, v_requestEnded_1953_);
v_s_1973_ = v_reuseFailAlloc_1974_;
goto v_reusejp_1972_;
}
v_reusejp_1972_:
{
v___y_1957_ = v_s_1973_;
goto v___jp_1956_;
}
}
}
}
}
else
{
lean_dec(v_input_1930_);
goto v___jp_1936_;
}
v___jp_1956_:
{
lean_object* v___x_1958_; lean_object* v___x_1959_; 
v___x_1958_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1959_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents(v_cfg_1927_, v_now_1929_, v___y_1957_, v___x_1958_, v_events_1955_);
return v___x_1959_;
}
}
case 3:
{
lean_object* v_machine_1984_; lean_object* v_timer_1985_; uint8_t v_handlerRunning_1986_; uint8_t v_responseBody_1987_; lean_object* v_pendingHead_1988_; uint8_t v_requestEnded_1989_; lean_object* v_dateSecond_1990_; lean_object* v___x_1992_; uint8_t v_isShared_1993_; uint8_t v_isSharedCheck_2013_; 
lean_inc(v_stage_1939_);
v_machine_1984_ = lean_ctor_get(v_s_1932_, 0);
v_timer_1985_ = lean_ctor_get(v_s_1932_, 2);
v_handlerRunning_1986_ = lean_ctor_get_uint8(v_s_1932_, sizeof(void*)*6);
v_responseBody_1987_ = lean_ctor_get_uint8(v_s_1932_, sizeof(void*)*6 + 1);
v_pendingHead_1988_ = lean_ctor_get(v_s_1932_, 4);
v_requestEnded_1989_ = lean_ctor_get_uint8(v_s_1932_, sizeof(void*)*6 + 2);
v_dateSecond_1990_ = lean_ctor_get(v_s_1932_, 5);
v_isSharedCheck_2013_ = !lean_is_exclusive(v_s_1932_);
if (v_isSharedCheck_2013_ == 0)
{
lean_object* v_unused_2014_; lean_object* v_unused_2015_; 
v_unused_2014_ = lean_ctor_get(v_s_1932_, 3);
lean_dec(v_unused_2014_);
v_unused_2015_ = lean_ctor_get(v_s_1932_, 1);
lean_dec(v_unused_2015_);
v___x_1992_ = v_s_1932_;
v_isShared_1993_ = v_isSharedCheck_2013_;
goto v_resetjp_1991_;
}
else
{
lean_inc(v_dateSecond_1990_);
lean_inc(v_pendingHead_1988_);
lean_inc(v_timer_1985_);
lean_inc(v_machine_1984_);
lean_dec(v_s_1932_);
v___x_1992_ = lean_box(0);
v_isShared_1993_ = v_isSharedCheck_2013_;
goto v_resetjp_1991_;
}
v_resetjp_1991_:
{
lean_object* v___x_1994_; lean_object* v___x_1996_; 
v___x_1994_ = lean_box(0);
if (v_isShared_1993_ == 0)
{
lean_ctor_set(v___x_1992_, 3, v___x_1994_);
v___x_1996_ = v___x_1992_;
goto v_reusejp_1995_;
}
else
{
lean_object* v_reuseFailAlloc_2012_; 
v_reuseFailAlloc_2012_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_2012_, 0, v_machine_1984_);
lean_ctor_set(v_reuseFailAlloc_2012_, 1, v_stage_1939_);
lean_ctor_set(v_reuseFailAlloc_2012_, 2, v_timer_1985_);
lean_ctor_set(v_reuseFailAlloc_2012_, 3, v___x_1994_);
lean_ctor_set(v_reuseFailAlloc_2012_, 4, v_pendingHead_1988_);
lean_ctor_set(v_reuseFailAlloc_2012_, 5, v_dateSecond_1990_);
lean_ctor_set_uint8(v_reuseFailAlloc_2012_, sizeof(void*)*6, v_handlerRunning_1986_);
lean_ctor_set_uint8(v_reuseFailAlloc_2012_, sizeof(void*)*6 + 1, v_responseBody_1987_);
lean_ctor_set_uint8(v_reuseFailAlloc_2012_, sizeof(void*)*6 + 2, v_requestEnded_1989_);
v___x_1996_ = v_reuseFailAlloc_2012_;
goto v_reusejp_1995_;
}
v_reusejp_1995_:
{
lean_object* v___x_1997_; lean_object* v_fst_1998_; lean_object* v_stage_1999_; 
v___x_1997_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_apply(v_cfg_1927_, v___x_1996_, v_now_1929_, v_input_1930_);
v_fst_1998_ = lean_ctor_get(v___x_1997_, 0);
v_stage_1999_ = lean_ctor_get(v_fst_1998_, 1);
if (lean_obj_tag(v_stage_1999_) == 4)
{
return v___x_1997_;
}
else
{
lean_object* v_snd_2000_; lean_object* v___x_2001_; lean_object* v_fst_2002_; lean_object* v_snd_2003_; lean_object* v___x_2005_; uint8_t v_isShared_2006_; uint8_t v_isSharedCheck_2011_; 
lean_inc(v_fst_1998_);
v_snd_2000_ = lean_ctor_get(v___x_1997_, 1);
lean_inc(v_snd_2000_);
lean_dec_ref(v___x_1997_);
v___x_2001_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass(v_fst_1998_);
v_fst_2002_ = lean_ctor_get(v___x_2001_, 0);
v_snd_2003_ = lean_ctor_get(v___x_2001_, 1);
v_isSharedCheck_2011_ = !lean_is_exclusive(v___x_2001_);
if (v_isSharedCheck_2011_ == 0)
{
v___x_2005_ = v___x_2001_;
v_isShared_2006_ = v_isSharedCheck_2011_;
goto v_resetjp_2004_;
}
else
{
lean_inc(v_snd_2003_);
lean_inc(v_fst_2002_);
lean_dec(v___x_2001_);
v___x_2005_ = lean_box(0);
v_isShared_2006_ = v_isSharedCheck_2011_;
goto v_resetjp_2004_;
}
v_resetjp_2004_:
{
lean_object* v___x_2007_; lean_object* v___x_2009_; 
v___x_2007_ = l_Array_append___redArg(v_snd_2000_, v_snd_2003_);
lean_dec(v_snd_2003_);
if (v_isShared_2006_ == 0)
{
lean_ctor_set(v___x_2005_, 1, v___x_2007_);
v___x_2009_ = v___x_2005_;
goto v_reusejp_2008_;
}
else
{
lean_object* v_reuseFailAlloc_2010_; 
v_reuseFailAlloc_2010_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2010_, 0, v_fst_2002_);
lean_ctor_set(v_reuseFailAlloc_2010_, 1, v___x_2007_);
v___x_2009_ = v_reuseFailAlloc_2010_;
goto v_reusejp_2008_;
}
v_reusejp_2008_:
{
return v___x_2009_;
}
}
}
}
}
}
case 4:
{
if (lean_obj_tag(v_input_1930_) == 2)
{
lean_object* v_machine_2016_; lean_object* v_timer_2017_; lean_object* v_inputWanted_2018_; uint8_t v_handlerRunning_2019_; uint8_t v_responseBody_2020_; lean_object* v_pendingHead_2021_; uint8_t v_requestEnded_2022_; lean_object* v_dateSecond_2023_; uint8_t v_ok_2024_; lean_object* v___x_2026_; uint8_t v_isShared_2027_; uint8_t v_isSharedCheck_2040_; 
v_machine_2016_ = lean_ctor_get(v_s_1932_, 0);
v_timer_2017_ = lean_ctor_get(v_s_1932_, 2);
v_inputWanted_2018_ = lean_ctor_get(v_s_1932_, 3);
v_handlerRunning_2019_ = lean_ctor_get_uint8(v_s_1932_, sizeof(void*)*6);
v_responseBody_2020_ = lean_ctor_get_uint8(v_s_1932_, sizeof(void*)*6 + 1);
v_pendingHead_2021_ = lean_ctor_get(v_s_1932_, 4);
v_requestEnded_2022_ = lean_ctor_get_uint8(v_s_1932_, sizeof(void*)*6 + 2);
v_dateSecond_2023_ = lean_ctor_get(v_s_1932_, 5);
v_ok_2024_ = lean_ctor_get_uint8(v_input_1930_, 0);
v_isSharedCheck_2040_ = !lean_is_exclusive(v_input_1930_);
if (v_isSharedCheck_2040_ == 0)
{
v___x_2026_ = v_input_1930_;
v_isShared_2027_ = v_isSharedCheck_2040_;
goto v_resetjp_2025_;
}
else
{
lean_dec(v_input_1930_);
v___x_2026_ = lean_box(0);
v_isShared_2027_ = v_isSharedCheck_2040_;
goto v_resetjp_2025_;
}
v_resetjp_2025_:
{
lean_object* v___x_2028_; lean_object* v___x_2029_; uint8_t v___y_2031_; 
v___x_2028_ = lean_box(5);
lean_inc(v_dateSecond_2023_);
lean_inc(v_pendingHead_2021_);
lean_inc(v_inputWanted_2018_);
lean_inc(v_timer_2017_);
lean_inc_ref(v_machine_2016_);
v___x_2029_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_2029_, 0, v_machine_2016_);
lean_ctor_set(v___x_2029_, 1, v___x_2028_);
lean_ctor_set(v___x_2029_, 2, v_timer_2017_);
lean_ctor_set(v___x_2029_, 3, v_inputWanted_2018_);
lean_ctor_set(v___x_2029_, 4, v_pendingHead_2021_);
lean_ctor_set(v___x_2029_, 5, v_dateSecond_2023_);
lean_ctor_set_uint8(v___x_2029_, sizeof(void*)*6, v_handlerRunning_2019_);
lean_ctor_set_uint8(v___x_2029_, sizeof(void*)*6 + 1, v_responseBody_2020_);
lean_ctor_set_uint8(v___x_2029_, sizeof(void*)*6 + 2, v_requestEnded_2022_);
if (v_ok_2024_ == 0)
{
lean_dec_ref(v_s_1932_);
v___y_2031_ = v_ok_2024_;
goto v___jp_2030_;
}
else
{
uint8_t v___x_2039_; 
v___x_2039_ = l_Std_Http_Server_Driver_peerMayStillSend(v_s_1932_);
lean_dec_ref(v_s_1932_);
v___y_2031_ = v___x_2039_;
goto v___jp_2030_;
}
v___jp_2030_:
{
lean_object* v___x_2033_; 
if (v_isShared_2027_ == 0)
{
lean_ctor_set_tag(v___x_2026_, 12);
v___x_2033_ = v___x_2026_;
goto v_reusejp_2032_;
}
else
{
lean_object* v_reuseFailAlloc_2038_; 
v_reuseFailAlloc_2038_ = lean_alloc_ctor(12, 0, 1);
v___x_2033_ = v_reuseFailAlloc_2038_;
goto v_reusejp_2032_;
}
v_reusejp_2032_:
{
lean_object* v___x_2034_; lean_object* v___x_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; 
lean_ctor_set_uint8(v___x_2033_, 0, v___y_2031_);
v___x_2034_ = lean_unsigned_to_nat(1u);
v___x_2035_ = lean_mk_empty_array_with_capacity(v___x_2034_);
v___x_2036_ = lean_array_push(v___x_2035_, v___x_2033_);
v___x_2037_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2037_, 0, v___x_2029_);
lean_ctor_set(v___x_2037_, 1, v___x_2036_);
return v___x_2037_;
}
}
}
}
else
{
lean_dec(v_input_1930_);
goto v___jp_1933_;
}
}
default: 
{
lean_dec(v_input_1930_);
goto v___jp_1933_;
}
}
v___jp_1933_:
{
lean_object* v___x_1934_; lean_object* v___x_1935_; 
v___x_1934_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1935_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1935_, 0, v_s_1932_);
lean_ctor_set(v___x_1935_, 1, v___x_1934_);
return v___x_1935_;
}
v___jp_1936_:
{
lean_object* v___x_1937_; lean_object* v___x_1938_; 
v___x_1937_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1938_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1938_, 0, v_s_1932_);
lean_ctor_set(v___x_1938_, 1, v___x_1937_);
return v___x_1938_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_step___boxed(lean_object* v_cfg_2041_, lean_object* v_s_2042_, lean_object* v_now_2043_, lean_object* v_input_2044_, lean_object* v_wall_2045_){
_start:
{
lean_object* v_res_2046_; 
v_res_2046_ = l_Std_Http_Server_Driver_step(v_cfg_2041_, v_s_2042_, v_now_2043_, v_input_2044_, v_wall_2045_);
lean_dec(v_now_2043_);
lean_dec_ref(v_cfg_2041_);
return v_res_2046_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_step_match__3_splitter___redArg(lean_object* v_x_2047_, lean_object* v_input_2048_, lean_object* v_h__1_2049_, lean_object* v_h__2_2050_, lean_object* v_h__3_2051_, lean_object* v_h__4_2052_, lean_object* v_h__5_2053_, lean_object* v_h__6_2054_, lean_object* v_h__7_2055_, lean_object* v_h__8_2056_, lean_object* v_h__9_2057_){
_start:
{
switch(lean_obj_tag(v_x_2047_))
{
case 0:
{
lean_object* v___x_2058_; 
lean_dec(v_h__8_2056_);
lean_dec(v_h__7_2055_);
lean_dec(v_h__6_2054_);
lean_dec(v_h__5_2053_);
lean_dec(v_h__4_2052_);
lean_dec(v_h__3_2051_);
lean_dec(v_h__2_2050_);
lean_dec(v_h__1_2049_);
v___x_2058_ = lean_apply_1(v_h__9_2057_, v_input_2048_);
return v___x_2058_;
}
case 1:
{
lean_dec(v_h__9_2057_);
lean_dec(v_h__8_2056_);
lean_dec(v_h__7_2055_);
lean_dec(v_h__6_2054_);
lean_dec(v_h__3_2051_);
lean_dec(v_h__2_2050_);
lean_dec(v_h__1_2049_);
if (lean_obj_tag(v_input_2048_) == 2)
{
lean_object* v_events_2059_; uint8_t v_ok_2060_; lean_object* v___x_2061_; lean_object* v___x_2062_; 
lean_dec(v_h__5_2053_);
v_events_2059_ = lean_ctor_get(v_x_2047_, 0);
lean_inc(v_events_2059_);
lean_dec_ref_known(v_x_2047_, 1);
v_ok_2060_ = lean_ctor_get_uint8(v_input_2048_, 0);
lean_dec_ref_known(v_input_2048_, 0);
v___x_2061_ = lean_box(v_ok_2060_);
v___x_2062_ = lean_apply_2(v_h__4_2052_, v_events_2059_, v___x_2061_);
return v___x_2062_;
}
else
{
lean_object* v_events_2063_; lean_object* v___x_2064_; 
lean_dec(v_h__4_2052_);
v_events_2063_ = lean_ctor_get(v_x_2047_, 0);
lean_inc(v_events_2063_);
lean_dec_ref_known(v_x_2047_, 1);
v___x_2064_ = lean_apply_3(v_h__5_2053_, v_events_2063_, v_input_2048_, lean_box(0));
return v___x_2064_;
}
}
case 2:
{
lean_dec(v_h__9_2057_);
lean_dec(v_h__8_2056_);
lean_dec(v_h__5_2053_);
lean_dec(v_h__4_2052_);
lean_dec(v_h__3_2051_);
lean_dec(v_h__2_2050_);
lean_dec(v_h__1_2049_);
if (lean_obj_tag(v_input_2048_) == 8)
{
lean_object* v_events_2065_; uint8_t v_accept_2066_; lean_object* v___x_2067_; lean_object* v___x_2068_; 
lean_dec(v_h__7_2055_);
v_events_2065_ = lean_ctor_get(v_x_2047_, 0);
lean_inc(v_events_2065_);
lean_dec_ref_known(v_x_2047_, 1);
v_accept_2066_ = lean_ctor_get_uint8(v_input_2048_, 0);
lean_dec_ref_known(v_input_2048_, 0);
v___x_2067_ = lean_box(v_accept_2066_);
v___x_2068_ = lean_apply_2(v_h__6_2054_, v_events_2065_, v___x_2067_);
return v___x_2068_;
}
else
{
lean_object* v_events_2069_; lean_object* v___x_2070_; 
lean_dec(v_h__6_2054_);
v_events_2069_ = lean_ctor_get(v_x_2047_, 0);
lean_inc(v_events_2069_);
lean_dec_ref_known(v_x_2047_, 1);
v___x_2070_ = lean_apply_3(v_h__7_2055_, v_events_2069_, v_input_2048_, lean_box(0));
return v___x_2070_;
}
}
case 3:
{
lean_object* v___x_2071_; 
lean_dec(v_h__9_2057_);
lean_dec(v_h__7_2055_);
lean_dec(v_h__6_2054_);
lean_dec(v_h__5_2053_);
lean_dec(v_h__4_2052_);
lean_dec(v_h__3_2051_);
lean_dec(v_h__2_2050_);
lean_dec(v_h__1_2049_);
v___x_2071_ = lean_apply_1(v_h__8_2056_, v_input_2048_);
return v___x_2071_;
}
case 4:
{
lean_dec(v_h__9_2057_);
lean_dec(v_h__8_2056_);
lean_dec(v_h__7_2055_);
lean_dec(v_h__6_2054_);
lean_dec(v_h__5_2053_);
lean_dec(v_h__4_2052_);
lean_dec(v_h__1_2049_);
if (lean_obj_tag(v_input_2048_) == 2)
{
uint8_t v_ok_2072_; lean_object* v___x_2073_; lean_object* v___x_2074_; 
lean_dec(v_h__3_2051_);
v_ok_2072_ = lean_ctor_get_uint8(v_input_2048_, 0);
lean_dec_ref_known(v_input_2048_, 0);
v___x_2073_ = lean_box(v_ok_2072_);
v___x_2074_ = lean_apply_1(v_h__2_2050_, v___x_2073_);
return v___x_2074_;
}
else
{
lean_object* v___x_2075_; 
lean_dec(v_h__2_2050_);
v___x_2075_ = lean_apply_2(v_h__3_2051_, v_input_2048_, lean_box(0));
return v___x_2075_;
}
}
default: 
{
lean_object* v___x_2076_; 
lean_dec(v_h__9_2057_);
lean_dec(v_h__8_2056_);
lean_dec(v_h__7_2055_);
lean_dec(v_h__6_2054_);
lean_dec(v_h__5_2053_);
lean_dec(v_h__4_2052_);
lean_dec(v_h__3_2051_);
lean_dec(v_h__2_2050_);
v___x_2076_ = lean_apply_1(v_h__1_2049_, v_input_2048_);
return v___x_2076_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_step_match__3_splitter(lean_object* v_motive_2077_, lean_object* v_x_2078_, lean_object* v_input_2079_, lean_object* v_h__1_2080_, lean_object* v_h__2_2081_, lean_object* v_h__3_2082_, lean_object* v_h__4_2083_, lean_object* v_h__5_2084_, lean_object* v_h__6_2085_, lean_object* v_h__7_2086_, lean_object* v_h__8_2087_, lean_object* v_h__9_2088_){
_start:
{
switch(lean_obj_tag(v_x_2078_))
{
case 0:
{
lean_object* v___x_2089_; 
lean_dec(v_h__8_2087_);
lean_dec(v_h__7_2086_);
lean_dec(v_h__6_2085_);
lean_dec(v_h__5_2084_);
lean_dec(v_h__4_2083_);
lean_dec(v_h__3_2082_);
lean_dec(v_h__2_2081_);
lean_dec(v_h__1_2080_);
v___x_2089_ = lean_apply_1(v_h__9_2088_, v_input_2079_);
return v___x_2089_;
}
case 1:
{
lean_dec(v_h__9_2088_);
lean_dec(v_h__8_2087_);
lean_dec(v_h__7_2086_);
lean_dec(v_h__6_2085_);
lean_dec(v_h__3_2082_);
lean_dec(v_h__2_2081_);
lean_dec(v_h__1_2080_);
if (lean_obj_tag(v_input_2079_) == 2)
{
lean_object* v_events_2090_; uint8_t v_ok_2091_; lean_object* v___x_2092_; lean_object* v___x_2093_; 
lean_dec(v_h__5_2084_);
v_events_2090_ = lean_ctor_get(v_x_2078_, 0);
lean_inc(v_events_2090_);
lean_dec_ref_known(v_x_2078_, 1);
v_ok_2091_ = lean_ctor_get_uint8(v_input_2079_, 0);
lean_dec_ref_known(v_input_2079_, 0);
v___x_2092_ = lean_box(v_ok_2091_);
v___x_2093_ = lean_apply_2(v_h__4_2083_, v_events_2090_, v___x_2092_);
return v___x_2093_;
}
else
{
lean_object* v_events_2094_; lean_object* v___x_2095_; 
lean_dec(v_h__4_2083_);
v_events_2094_ = lean_ctor_get(v_x_2078_, 0);
lean_inc(v_events_2094_);
lean_dec_ref_known(v_x_2078_, 1);
v___x_2095_ = lean_apply_3(v_h__5_2084_, v_events_2094_, v_input_2079_, lean_box(0));
return v___x_2095_;
}
}
case 2:
{
lean_dec(v_h__9_2088_);
lean_dec(v_h__8_2087_);
lean_dec(v_h__5_2084_);
lean_dec(v_h__4_2083_);
lean_dec(v_h__3_2082_);
lean_dec(v_h__2_2081_);
lean_dec(v_h__1_2080_);
if (lean_obj_tag(v_input_2079_) == 8)
{
lean_object* v_events_2096_; uint8_t v_accept_2097_; lean_object* v___x_2098_; lean_object* v___x_2099_; 
lean_dec(v_h__7_2086_);
v_events_2096_ = lean_ctor_get(v_x_2078_, 0);
lean_inc(v_events_2096_);
lean_dec_ref_known(v_x_2078_, 1);
v_accept_2097_ = lean_ctor_get_uint8(v_input_2079_, 0);
lean_dec_ref_known(v_input_2079_, 0);
v___x_2098_ = lean_box(v_accept_2097_);
v___x_2099_ = lean_apply_2(v_h__6_2085_, v_events_2096_, v___x_2098_);
return v___x_2099_;
}
else
{
lean_object* v_events_2100_; lean_object* v___x_2101_; 
lean_dec(v_h__6_2085_);
v_events_2100_ = lean_ctor_get(v_x_2078_, 0);
lean_inc(v_events_2100_);
lean_dec_ref_known(v_x_2078_, 1);
v___x_2101_ = lean_apply_3(v_h__7_2086_, v_events_2100_, v_input_2079_, lean_box(0));
return v___x_2101_;
}
}
case 3:
{
lean_object* v___x_2102_; 
lean_dec(v_h__9_2088_);
lean_dec(v_h__7_2086_);
lean_dec(v_h__6_2085_);
lean_dec(v_h__5_2084_);
lean_dec(v_h__4_2083_);
lean_dec(v_h__3_2082_);
lean_dec(v_h__2_2081_);
lean_dec(v_h__1_2080_);
v___x_2102_ = lean_apply_1(v_h__8_2087_, v_input_2079_);
return v___x_2102_;
}
case 4:
{
lean_dec(v_h__9_2088_);
lean_dec(v_h__8_2087_);
lean_dec(v_h__7_2086_);
lean_dec(v_h__6_2085_);
lean_dec(v_h__5_2084_);
lean_dec(v_h__4_2083_);
lean_dec(v_h__1_2080_);
if (lean_obj_tag(v_input_2079_) == 2)
{
uint8_t v_ok_2103_; lean_object* v___x_2104_; lean_object* v___x_2105_; 
lean_dec(v_h__3_2082_);
v_ok_2103_ = lean_ctor_get_uint8(v_input_2079_, 0);
lean_dec_ref_known(v_input_2079_, 0);
v___x_2104_ = lean_box(v_ok_2103_);
v___x_2105_ = lean_apply_1(v_h__2_2081_, v___x_2104_);
return v___x_2105_;
}
else
{
lean_object* v___x_2106_; 
lean_dec(v_h__2_2081_);
v___x_2106_ = lean_apply_2(v_h__3_2082_, v_input_2079_, lean_box(0));
return v___x_2106_;
}
}
default: 
{
lean_object* v___x_2107_; 
lean_dec(v_h__9_2088_);
lean_dec(v_h__8_2087_);
lean_dec(v_h__7_2086_);
lean_dec(v_h__6_2085_);
lean_dec(v_h__5_2084_);
lean_dec(v_h__4_2083_);
lean_dec(v_h__3_2082_);
lean_dec(v_h__2_2081_);
v___x_2107_ = lean_apply_1(v_h__1_2080_, v_input_2079_);
return v___x_2107_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_endPass_match__3_splitter___redArg(lean_object* v_x_2108_, lean_object* v_h__1_2109_){
_start:
{
lean_object* v_fst_2110_; lean_object* v_snd_2111_; lean_object* v___x_2112_; 
v_fst_2110_ = lean_ctor_get(v_x_2108_, 0);
lean_inc(v_fst_2110_);
v_snd_2111_ = lean_ctor_get(v_x_2108_, 1);
lean_inc(v_snd_2111_);
lean_dec_ref(v_x_2108_);
v___x_2112_ = lean_apply_2(v_h__1_2109_, v_fst_2110_, v_snd_2111_);
return v___x_2112_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_endPass_match__3_splitter(lean_object* v_motive_2113_, lean_object* v_x_2114_, lean_object* v_h__1_2115_){
_start:
{
lean_object* v_fst_2116_; lean_object* v_snd_2117_; lean_object* v___x_2118_; 
v_fst_2116_ = lean_ctor_get(v_x_2114_, 0);
lean_inc(v_fst_2116_);
v_snd_2117_ = lean_ctor_get(v_x_2114_, 1);
lean_inc(v_snd_2117_);
lean_dec_ref(v_x_2114_);
v___x_2118_ = lean_apply_2(v_h__1_2115_, v_fst_2116_, v_snd_2117_);
return v___x_2118_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_step_match__1_splitter___redArg(lean_object* v_x_2119_, lean_object* v_h__1_2120_, lean_object* v_h__2_2121_){
_start:
{
if (lean_obj_tag(v_x_2119_) == 4)
{
lean_object* v___x_2122_; lean_object* v___x_2123_; 
lean_dec(v_h__2_2121_);
v___x_2122_ = lean_box(0);
v___x_2123_ = lean_apply_1(v_h__1_2120_, v___x_2122_);
return v___x_2123_;
}
else
{
lean_object* v___x_2124_; 
lean_dec(v_h__1_2120_);
v___x_2124_ = lean_apply_2(v_h__2_2121_, v_x_2119_, lean_box(0));
return v___x_2124_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_step_match__1_splitter(lean_object* v_motive_2125_, lean_object* v_x_2126_, lean_object* v_h__1_2127_, lean_object* v_h__2_2128_){
_start:
{
if (lean_obj_tag(v_x_2126_) == 4)
{
lean_object* v___x_2129_; lean_object* v___x_2130_; 
lean_dec(v_h__2_2128_);
v___x_2129_ = lean_box(0);
v___x_2130_ = lean_apply_1(v_h__1_2127_, v___x_2129_);
return v___x_2130_;
}
else
{
lean_object* v___x_2131_; 
lean_dec(v_h__1_2127_);
v___x_2131_ = lean_apply_2(v_h__2_2128_, v_x_2126_, lean_box(0));
return v___x_2131_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate_match__1_splitter___redArg(lean_object* v_wall_2132_, lean_object* v_h__1_2133_, lean_object* v_h__2_2134_){
_start:
{
if (lean_obj_tag(v_wall_2132_) == 0)
{
lean_object* v___x_2135_; lean_object* v___x_2136_; 
lean_dec(v_h__1_2133_);
v___x_2135_ = lean_box(0);
v___x_2136_ = lean_apply_1(v_h__2_2134_, v___x_2135_);
return v___x_2136_;
}
else
{
lean_object* v_val_2137_; lean_object* v___x_2138_; 
lean_dec(v_h__2_2134_);
v_val_2137_ = lean_ctor_get(v_wall_2132_, 0);
lean_inc(v_val_2137_);
lean_dec_ref_known(v_wall_2132_, 1);
v___x_2138_ = lean_apply_1(v_h__1_2133_, v_val_2137_);
return v___x_2138_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate_match__1_splitter(lean_object* v_motive_2139_, lean_object* v_wall_2140_, lean_object* v_h__1_2141_, lean_object* v_h__2_2142_){
_start:
{
if (lean_obj_tag(v_wall_2140_) == 0)
{
lean_object* v___x_2143_; lean_object* v___x_2144_; 
lean_dec(v_h__1_2141_);
v___x_2143_ = lean_box(0);
v___x_2144_ = lean_apply_1(v_h__2_2142_, v___x_2143_);
return v___x_2144_;
}
else
{
lean_object* v_val_2145_; lean_object* v___x_2146_; 
lean_dec(v_h__2_2142_);
v_val_2145_ = lean_ctor_get(v_wall_2140_, 0);
lean_inc(v_val_2145_);
lean_dec_ref_known(v_wall_2140_, 1);
v___x_2146_ = lean_apply_1(v_h__1_2141_, v_val_2145_);
return v___x_2146_;
}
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
