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
lean_inc(v_pendingHead_1152_);
if (!lean_is_scalar(v_pendingHead_1152_))
{
lean_object* v_tail_1155_; lean_object* v___x_1157_; uint8_t v_isShared_1158_; uint8_t v_isSharedCheck_1189_; 
v_tail_1155_ = lean_ctor_get(v_x_984_, 1);
v_isSharedCheck_1189_ = !lean_is_exclusive(v_x_984_);
if (v_isSharedCheck_1189_ == 0)
{
lean_object* v_unused_1190_; 
v_unused_1190_ = lean_ctor_get(v_x_984_, 0);
lean_dec(v_unused_1190_);
v___x_1157_ = v_x_984_;
v_isShared_1158_ = v_isSharedCheck_1189_;
goto v_resetjp_1156_;
}
else
{
lean_inc(v_tail_1155_);
lean_dec(v_x_984_);
v___x_1157_ = lean_box(0);
v_isShared_1158_ = v_isSharedCheck_1189_;
goto v_resetjp_1156_;
}
v_resetjp_1156_:
{
lean_object* v_machine_1159_; lean_object* v_timer_1160_; lean_object* v_inputWanted_1161_; uint8_t v_handlerRunning_1162_; uint8_t v_responseBody_1163_; uint8_t v_requestEnded_1164_; lean_object* v_dateSecond_1165_; lean_object* v___x_1167_; uint8_t v_isShared_1168_; uint8_t v_isSharedCheck_1186_; 
v_machine_1159_ = lean_ctor_get(v_s_982_, 0);
v_timer_1160_ = lean_ctor_get(v_s_982_, 2);
v_inputWanted_1161_ = lean_ctor_get(v_s_982_, 3);
v_handlerRunning_1162_ = lean_ctor_get_uint8(v_s_982_, sizeof(void*)*6);
v_responseBody_1163_ = lean_ctor_get_uint8(v_s_982_, sizeof(void*)*6 + 1);
v_requestEnded_1164_ = lean_ctor_get_uint8(v_s_982_, sizeof(void*)*6 + 2);
v_dateSecond_1165_ = lean_ctor_get(v_s_982_, 5);
v_isSharedCheck_1186_ = !lean_is_exclusive(v_s_982_);
if (v_isSharedCheck_1186_ == 0)
{
lean_object* v_unused_1187_; lean_object* v_unused_1188_; 
v_unused_1187_ = lean_ctor_get(v_s_982_, 4);
lean_dec(v_unused_1187_);
v_unused_1188_ = lean_ctor_get(v_s_982_, 1);
lean_dec(v_unused_1188_);
v___x_1167_ = v_s_982_;
v_isShared_1168_ = v_isSharedCheck_1186_;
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
v_isShared_1168_ = v_isSharedCheck_1186_;
goto v_resetjp_1166_;
}
v_resetjp_1166_:
{
lean_object* v_val_1169_; lean_object* v___x_1170_; lean_object* v___x_1172_; 
v_val_1169_ = lean_ctor_get(v_pendingHead_1152_, 0);
lean_inc(v_val_1169_);
v___x_1170_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1170_, 0, v_tail_1155_);
lean_inc_ref(v_pendingHead_1152_);
if (v_isShared_1168_ == 0)
{
lean_ctor_set(v___x_1167_, 1, v___x_1170_);
v___x_1172_ = v___x_1167_;
goto v_reusejp_1171_;
}
else
{
lean_object* v_reuseFailAlloc_1185_; 
v_reuseFailAlloc_1185_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1185_, 0, v_machine_1159_);
lean_ctor_set(v_reuseFailAlloc_1185_, 1, v___x_1170_);
lean_ctor_set(v_reuseFailAlloc_1185_, 2, v_timer_1160_);
lean_ctor_set(v_reuseFailAlloc_1185_, 3, v_inputWanted_1161_);
lean_ctor_set(v_reuseFailAlloc_1185_, 4, v_pendingHead_1152_);
lean_ctor_set(v_reuseFailAlloc_1185_, 5, v_dateSecond_1165_);
v___x_1172_ = v_reuseFailAlloc_1185_;
goto v_reusejp_1171_;
}
v_reusejp_1171_:
{
lean_object* v___x_1174_; uint8_t v_isShared_1175_; uint8_t v_isSharedCheck_1183_; 
v_isSharedCheck_1183_ = !lean_is_exclusive(v_pendingHead_1152_);
if (v_isSharedCheck_1183_ == 0)
{
lean_object* v_unused_1184_; 
v_unused_1184_ = lean_ctor_get(v_pendingHead_1152_, 0);
lean_dec(v_unused_1184_);
v___x_1174_ = v_pendingHead_1152_;
v_isShared_1175_ = v_isSharedCheck_1183_;
goto v_resetjp_1173_;
}
else
{
lean_dec(v_pendingHead_1152_);
v___x_1174_ = lean_box(0);
v_isShared_1175_ = v_isSharedCheck_1183_;
goto v_resetjp_1173_;
}
v_resetjp_1173_:
{
lean_object* v___x_1177_; 
lean_ctor_set_uint8(v___x_1172_, sizeof(void*)*6, v_handlerRunning_1162_);
lean_ctor_set_uint8(v___x_1172_, sizeof(void*)*6 + 1, v_responseBody_1163_);
lean_ctor_set_uint8(v___x_1172_, sizeof(void*)*6 + 2, v_requestEnded_1164_);
if (v_isShared_1175_ == 0)
{
lean_ctor_set_tag(v___x_1174_, 4);
v___x_1177_ = v___x_1174_;
goto v_reusejp_1176_;
}
else
{
lean_object* v_reuseFailAlloc_1182_; 
v_reuseFailAlloc_1182_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1182_, 0, v_val_1169_);
v___x_1177_ = v_reuseFailAlloc_1182_;
goto v_reusejp_1176_;
}
v_reusejp_1176_:
{
lean_object* v___x_1178_; lean_object* v___x_1180_; 
v___x_1178_ = lean_array_push(v_cmds_983_, v___x_1177_);
if (v_isShared_1158_ == 0)
{
lean_ctor_set_tag(v___x_1157_, 0);
lean_ctor_set(v___x_1157_, 1, v___x_1178_);
lean_ctor_set(v___x_1157_, 0, v___x_1172_);
v___x_1180_ = v___x_1157_;
goto v_reusejp_1179_;
}
else
{
lean_object* v_reuseFailAlloc_1181_; 
v_reuseFailAlloc_1181_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1181_, 0, v___x_1172_);
lean_ctor_set(v_reuseFailAlloc_1181_, 1, v___x_1178_);
v___x_1180_ = v_reuseFailAlloc_1181_;
goto v_reusejp_1179_;
}
v_reusejp_1179_:
{
return v___x_1180_;
}
}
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
lean_object* v_tail_1191_; 
lean_dec(v_head_1016_);
v_tail_1191_ = lean_ctor_get(v_x_984_, 1);
lean_inc(v_tail_1191_);
lean_dec_ref_known(v_x_984_, 2);
v_x_984_ = v_tail_1191_;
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
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents___boxed(lean_object* v_cfg_1193_, lean_object* v_now_1194_, lean_object* v_s_1195_, lean_object* v_cmds_1196_, lean_object* v_x_1197_){
_start:
{
lean_object* v_res_1198_; 
v_res_1198_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents(v_cfg_1193_, v_now_1194_, v_s_1195_, v_cmds_1196_, v_x_1197_);
lean_dec(v_now_1194_);
lean_dec_ref(v_cfg_1193_);
return v_res_1198_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass_spec__0(lean_object* v_as_1199_, size_t v_i_1200_, size_t v_stop_1201_){
_start:
{
uint8_t v___x_1202_; 
v___x_1202_ = lean_usize_dec_eq(v_i_1200_, v_stop_1201_);
if (v___x_1202_ == 0)
{
lean_object* v___x_1203_; uint8_t v___x_1204_; 
v___x_1203_ = lean_array_uget_borrowed(v_as_1199_, v_i_1200_);
v___x_1204_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_needsWrittenOutput(v___x_1203_);
if (v___x_1204_ == 0)
{
size_t v___x_1205_; size_t v___x_1206_; 
v___x_1205_ = ((size_t)1ULL);
v___x_1206_ = lean_usize_add(v_i_1200_, v___x_1205_);
v_i_1200_ = v___x_1206_;
goto _start;
}
else
{
return v___x_1204_;
}
}
else
{
uint8_t v___x_1208_; 
v___x_1208_ = 0;
return v___x_1208_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass_spec__0___boxed(lean_object* v_as_1209_, lean_object* v_i_1210_, lean_object* v_stop_1211_){
_start:
{
size_t v_i_boxed_1212_; size_t v_stop_boxed_1213_; uint8_t v_res_1214_; lean_object* v_r_1215_; 
v_i_boxed_1212_ = lean_unbox_usize(v_i_1210_);
lean_dec(v_i_1210_);
v_stop_boxed_1213_ = lean_unbox_usize(v_stop_1211_);
lean_dec(v_stop_1211_);
v_res_1214_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass_spec__0(v_as_1209_, v_i_boxed_1212_, v_stop_boxed_1213_);
lean_dec_ref(v_as_1209_);
v_r_1215_ = lean_box(v_res_1214_);
return v_r_1215_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass(lean_object* v_s_1218_){
_start:
{
lean_object* v_machine_1219_; lean_object* v_timer_1220_; lean_object* v_inputWanted_1221_; uint8_t v_handlerRunning_1222_; uint8_t v_responseBody_1223_; lean_object* v_pendingHead_1224_; uint8_t v_requestEnded_1225_; lean_object* v_dateSecond_1226_; lean_object* v___y_1228_; lean_object* v___y_1229_; lean_object* v___y_1230_; lean_object* v_reader_1235_; lean_object* v_writer_1236_; lean_object* v_state_1237_; uint8_t v___x_1238_; 
v_machine_1219_ = lean_ctor_get(v_s_1218_, 0);
v_timer_1220_ = lean_ctor_get(v_s_1218_, 2);
v_inputWanted_1221_ = lean_ctor_get(v_s_1218_, 3);
v_handlerRunning_1222_ = lean_ctor_get_uint8(v_s_1218_, sizeof(void*)*6);
v_responseBody_1223_ = lean_ctor_get_uint8(v_s_1218_, sizeof(void*)*6 + 1);
v_pendingHead_1224_ = lean_ctor_get(v_s_1218_, 4);
v_requestEnded_1225_ = lean_ctor_get_uint8(v_s_1218_, sizeof(void*)*6 + 2);
v_dateSecond_1226_ = lean_ctor_get(v_s_1218_, 5);
v_reader_1235_ = lean_ctor_get(v_machine_1219_, 0);
v_writer_1236_ = lean_ctor_get(v_machine_1219_, 1);
v_state_1237_ = lean_ctor_get(v_reader_1235_, 0);
v___x_1238_ = 0;
if (lean_obj_tag(v_state_1237_) == 6)
{
lean_object* v_state_1257_; 
v_state_1257_ = lean_ctor_get(v_writer_1236_, 0);
if (lean_obj_tag(v_state_1257_) == 5)
{
lean_object* v_outputData_1258_; lean_object* v_size_1259_; lean_object* v___x_1260_; uint8_t v___x_1261_; 
v_outputData_1258_ = lean_ctor_get(v_writer_1236_, 4);
v_size_1259_ = lean_ctor_get(v_outputData_1258_, 1);
v___x_1260_ = lean_unsigned_to_nat(0u);
v___x_1261_ = lean_nat_dec_eq(v_size_1259_, v___x_1260_);
if (v___x_1261_ == 0)
{
lean_inc(v_dateSecond_1226_);
lean_inc(v_pendingHead_1224_);
lean_inc(v_inputWanted_1221_);
lean_inc(v_timer_1220_);
lean_inc_ref(v_machine_1219_);
lean_dec_ref(v_s_1218_);
goto v___jp_1239_;
}
else
{
lean_object* v___x_1262_; lean_object* v___x_1263_; 
v___x_1262_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1263_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_finish(v_s_1218_, v___x_1262_);
return v___x_1263_;
}
}
else
{
lean_inc(v_dateSecond_1226_);
lean_inc(v_pendingHead_1224_);
lean_inc(v_inputWanted_1221_);
lean_inc(v_timer_1220_);
lean_inc_ref(v_machine_1219_);
lean_dec_ref(v_s_1218_);
goto v___jp_1239_;
}
}
else
{
lean_inc(v_dateSecond_1226_);
lean_inc(v_pendingHead_1224_);
lean_inc(v_inputWanted_1221_);
lean_inc(v_timer_1220_);
lean_inc_ref(v_machine_1219_);
lean_dec_ref(v_s_1218_);
goto v___jp_1239_;
}
v___jp_1227_:
{
lean_object* v___x_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; 
v___x_1231_ = lean_array_to_list(v___y_1228_);
v___x_1232_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1232_, 0, v___x_1231_);
v___x_1233_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_1233_, 0, v___y_1229_);
lean_ctor_set(v___x_1233_, 1, v___x_1232_);
lean_ctor_set(v___x_1233_, 2, v_timer_1220_);
lean_ctor_set(v___x_1233_, 3, v_inputWanted_1221_);
lean_ctor_set(v___x_1233_, 4, v_pendingHead_1224_);
lean_ctor_set(v___x_1233_, 5, v_dateSecond_1226_);
lean_ctor_set_uint8(v___x_1233_, sizeof(void*)*6, v_handlerRunning_1222_);
lean_ctor_set_uint8(v___x_1233_, sizeof(void*)*6 + 1, v_responseBody_1223_);
lean_ctor_set_uint8(v___x_1233_, sizeof(void*)*6 + 2, v_requestEnded_1225_);
v___x_1234_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1234_, 0, v___x_1233_);
lean_ctor_set(v___x_1234_, 1, v___y_1230_);
return v___x_1234_;
}
v___jp_1239_:
{
lean_object* v___x_1240_; lean_object* v_snd_1241_; lean_object* v_fst_1242_; lean_object* v_events_1243_; lean_object* v_output_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; lean_object* v_cmds_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; uint8_t v___x_1251_; 
v___x_1240_ = l_Std_Http_Protocol_H1_Machine_step(v___x_1238_, v_machine_1219_);
v_snd_1241_ = lean_ctor_get(v___x_1240_, 1);
lean_inc(v_snd_1241_);
v_fst_1242_ = lean_ctor_get(v___x_1240_, 0);
lean_inc(v_fst_1242_);
lean_dec_ref(v___x_1240_);
v_events_1243_ = lean_ctor_get(v_snd_1241_, 0);
lean_inc_ref(v_events_1243_);
v_output_1244_ = lean_ctor_get(v_snd_1241_, 1);
lean_inc_ref(v_output_1244_);
lean_dec(v_snd_1241_);
v___x_1245_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1245_, 0, v_output_1244_);
v___x_1246_ = lean_unsigned_to_nat(1u);
v___x_1247_ = lean_mk_empty_array_with_capacity(v___x_1246_);
v_cmds_1248_ = lean_array_push(v___x_1247_, v___x_1245_);
v___x_1249_ = lean_unsigned_to_nat(0u);
v___x_1250_ = lean_array_get_size(v_events_1243_);
v___x_1251_ = lean_nat_dec_lt(v___x_1249_, v___x_1250_);
if (v___x_1251_ == 0)
{
v___y_1228_ = v_events_1243_;
v___y_1229_ = v_fst_1242_;
v___y_1230_ = v_cmds_1248_;
goto v___jp_1227_;
}
else
{
if (v___x_1251_ == 0)
{
v___y_1228_ = v_events_1243_;
v___y_1229_ = v_fst_1242_;
v___y_1230_ = v_cmds_1248_;
goto v___jp_1227_;
}
else
{
size_t v___x_1252_; size_t v___x_1253_; uint8_t v___x_1254_; 
v___x_1252_ = ((size_t)0ULL);
v___x_1253_ = lean_usize_of_nat(v___x_1250_);
v___x_1254_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass_spec__0(v_events_1243_, v___x_1252_, v___x_1253_);
if (v___x_1254_ == 0)
{
v___y_1228_ = v_events_1243_;
v___y_1229_ = v_fst_1242_;
v___y_1230_ = v_cmds_1248_;
goto v___jp_1227_;
}
else
{
lean_object* v___x_1255_; lean_object* v___x_1256_; 
v___x_1255_ = lean_box(1);
v___x_1256_ = lean_array_push(v_cmds_1248_, v___x_1255_);
v___y_1228_ = v_events_1243_;
v___y_1229_ = v_fst_1242_;
v___y_1230_ = v___x_1256_;
goto v___jp_1227_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_timeOut(lean_object* v_s_1266_){
_start:
{
lean_object* v___y_1268_; lean_object* v_timer_1276_; 
v_timer_1276_ = lean_ctor_get(v_s_1266_, 2);
if (lean_obj_tag(v_timer_1276_) == 1)
{
lean_object* v___x_1277_; 
v___x_1277_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_timeOut___closed__0));
v___y_1268_ = v___x_1277_;
goto v___jp_1267_;
}
else
{
lean_object* v___x_1278_; 
v___x_1278_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_timeOut___closed__1));
v___y_1268_ = v___x_1278_;
goto v___jp_1267_;
}
v___jp_1267_:
{
lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; 
v___x_1269_ = lean_box(31);
lean_inc_ref(v___y_1268_);
v___x_1270_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_1270_, 0, v___y_1268_);
v___x_1271_ = lean_alloc_ctor(11, 1, 0);
lean_ctor_set(v___x_1271_, 0, v___x_1270_);
v___x_1272_ = lean_unsigned_to_nat(1u);
v___x_1273_ = lean_mk_empty_array_with_capacity(v___x_1272_);
v___x_1274_ = lean_array_push(v___x_1273_, v___x_1271_);
v___x_1275_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_abortWith(v_s_1266_, v___x_1269_, v___x_1274_);
return v___x_1275_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond_spec__0(lean_object* v_as_1279_, size_t v_i_1280_, size_t v_stop_1281_, lean_object* v_b_1282_){
_start:
{
uint8_t v___x_1283_; 
v___x_1283_ = lean_usize_dec_eq(v_i_1280_, v_stop_1281_);
if (v___x_1283_ == 0)
{
lean_object* v___x_1284_; lean_object* v_data_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; size_t v___x_1288_; size_t v___x_1289_; 
v___x_1284_ = lean_array_uget_borrowed(v_as_1279_, v_i_1280_);
v_data_1285_ = lean_ctor_get(v___x_1284_, 0);
v___x_1286_ = lean_byte_array_size(v_data_1285_);
v___x_1287_ = lean_nat_add(v_b_1282_, v___x_1286_);
lean_dec(v_b_1282_);
v___x_1288_ = ((size_t)1ULL);
v___x_1289_ = lean_usize_add(v_i_1280_, v___x_1288_);
v_i_1280_ = v___x_1289_;
v_b_1282_ = v___x_1287_;
goto _start;
}
else
{
return v_b_1282_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond_spec__0___boxed(lean_object* v_as_1291_, lean_object* v_i_1292_, lean_object* v_stop_1293_, lean_object* v_b_1294_){
_start:
{
size_t v_i_boxed_1295_; size_t v_stop_boxed_1296_; lean_object* v_res_1297_; 
v_i_boxed_1295_ = lean_unbox_usize(v_i_1292_);
lean_dec(v_i_1292_);
v_stop_boxed_1296_ = lean_unbox_usize(v_stop_1293_);
lean_dec(v_stop_1293_);
v_res_1297_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond_spec__0(v_as_1291_, v_i_boxed_1295_, v_stop_boxed_1296_, v_b_1294_);
lean_dec_ref(v_as_1291_);
return v_res_1297_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond(lean_object* v_s_1302_, lean_object* v_head_1303_, lean_object* v_size_1304_, lean_object* v_first_1305_){
_start:
{
lean_object* v_machine_1306_; lean_object* v_stage_1307_; lean_object* v_timer_1308_; lean_object* v_inputWanted_1309_; uint8_t v_responseBody_1310_; lean_object* v_pendingHead_1311_; uint8_t v_requestEnded_1312_; lean_object* v_dateSecond_1313_; uint8_t v_writes_1314_; lean_object* v_machine_1315_; uint8_t v___x_1316_; lean_object* v___y_1318_; 
v_machine_1306_ = lean_ctor_get(v_s_1302_, 0);
lean_inc_ref(v_machine_1306_);
v_stage_1307_ = lean_ctor_get(v_s_1302_, 1);
lean_inc(v_stage_1307_);
v_timer_1308_ = lean_ctor_get(v_s_1302_, 2);
lean_inc(v_timer_1308_);
v_inputWanted_1309_ = lean_ctor_get(v_s_1302_, 3);
lean_inc(v_inputWanted_1309_);
v_responseBody_1310_ = lean_ctor_get_uint8(v_s_1302_, sizeof(void*)*6 + 1);
v_pendingHead_1311_ = lean_ctor_get(v_s_1302_, 4);
lean_inc(v_pendingHead_1311_);
v_requestEnded_1312_ = lean_ctor_get_uint8(v_s_1302_, sizeof(void*)*6 + 2);
v_dateSecond_1313_ = lean_ctor_get(v_s_1302_, 5);
lean_inc(v_dateSecond_1313_);
lean_inc(v_size_1304_);
lean_inc_ref(v_head_1303_);
v_writes_1314_ = l_Std_Http_Server_Driver_writesBody(v_s_1302_, v_head_1303_, v_size_1304_);
v_machine_1315_ = l_Std_Http_Protocol_H1_Machine_sendResponse(v_machine_1306_, v_head_1303_, v_size_1304_);
v___x_1316_ = 0;
if (v_writes_1314_ == 0)
{
lean_object* v_s_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; 
lean_dec_ref(v_first_1305_);
v_s_1322_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_s_1322_, 0, v_machine_1315_);
lean_ctor_set(v_s_1322_, 1, v_stage_1307_);
lean_ctor_set(v_s_1322_, 2, v_timer_1308_);
lean_ctor_set(v_s_1322_, 3, v_inputWanted_1309_);
lean_ctor_set(v_s_1322_, 4, v_pendingHead_1311_);
lean_ctor_set(v_s_1322_, 5, v_dateSecond_1313_);
lean_ctor_set_uint8(v_s_1322_, sizeof(void*)*6, v___x_1316_);
lean_ctor_set_uint8(v_s_1322_, sizeof(void*)*6 + 1, v_responseBody_1310_);
lean_ctor_set_uint8(v_s_1322_, sizeof(void*)*6 + 2, v_requestEnded_1312_);
v___x_1323_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond___closed__0));
v___x_1324_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1324_, 0, v_s_1322_);
lean_ctor_set(v___x_1324_, 1, v___x_1323_);
return v___x_1324_;
}
else
{
if (lean_ptr_tag(v_first_1305_) == 0)
{
lean_object* v_a_1325_; lean_object* v___x_1327_; uint8_t v_isShared_1328_; uint8_t v_isSharedCheck_1338_; 
v_a_1325_ = lean_ctor_get(v_first_1305_, 0);
v_isSharedCheck_1338_ = !lean_is_exclusive(v_first_1305_);
if (v_isSharedCheck_1338_ == 0)
{
v___x_1327_ = v_first_1305_;
v_isShared_1328_ = v_isSharedCheck_1338_;
goto v_resetjp_1326_;
}
else
{
lean_inc(v_a_1325_);
lean_dec(v_first_1305_);
v___x_1327_ = lean_box(0);
v_isShared_1328_ = v_isSharedCheck_1338_;
goto v_resetjp_1326_;
}
v_resetjp_1326_:
{
lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1332_; 
v___x_1329_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_1329_, 0, v_machine_1315_);
lean_ctor_set(v___x_1329_, 1, v_stage_1307_);
lean_ctor_set(v___x_1329_, 2, v_timer_1308_);
lean_ctor_set(v___x_1329_, 3, v_inputWanted_1309_);
lean_ctor_set(v___x_1329_, 4, v_pendingHead_1311_);
lean_ctor_set(v___x_1329_, 5, v_dateSecond_1313_);
lean_ctor_set_uint8(v___x_1329_, sizeof(void*)*6, v___x_1316_);
lean_ctor_set_uint8(v___x_1329_, sizeof(void*)*6 + 1, v_writes_1314_);
lean_ctor_set_uint8(v___x_1329_, sizeof(void*)*6 + 2, v_requestEnded_1312_);
v___x_1330_ = lean_box(52);
if (v_isShared_1328_ == 0)
{
lean_ctor_set_tag(v___x_1327_, 11);
v___x_1332_ = v___x_1327_;
goto v_reusejp_1331_;
}
else
{
lean_object* v_reuseFailAlloc_1337_; 
v_reuseFailAlloc_1337_ = lean_alloc_ctor(11, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1337_, 0, v_a_1325_);
v___x_1332_ = v_reuseFailAlloc_1337_;
goto v_reusejp_1331_;
}
v_reusejp_1331_:
{
lean_object* v___x_1333_; lean_object* v___x_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; 
v___x_1333_ = lean_unsigned_to_nat(1u);
v___x_1334_ = lean_mk_empty_array_with_capacity(v___x_1333_);
v___x_1335_ = lean_array_push(v___x_1334_, v___x_1332_);
v___x_1336_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_abortWith(v___x_1329_, v___x_1330_, v___x_1335_);
return v___x_1336_;
}
}
}
else
{
lean_object* v_a_1339_; 
v_a_1339_ = lean_ctor_get(v_first_1305_, 0);
lean_inc(v_a_1339_);
lean_dec_ref_known(v_first_1305_, 1);
if (!lean_is_scalar(v_a_1339_))
{
lean_object* v_val_1343_; 
v_val_1343_ = lean_ctor_get(v_a_1339_, 0);
lean_inc(v_val_1343_);
lean_dec_ref_known(v_a_1339_, 1);
if (!lean_is_scalar(v_val_1343_))
{
lean_object* v_val_1376_; lean_object* v___x_1377_; lean_object* v___x_1378_; lean_object* v___x_1379_; lean_object* v___x_1380_; lean_object* v___x_1381_; uint8_t v___x_1382_; 
v_val_1376_ = lean_ctor_get(v_val_1343_, 0);
lean_inc(v_val_1376_);
lean_dec_ref_known(v_val_1343_, 1);
v___x_1377_ = lean_unsigned_to_nat(1u);
v___x_1378_ = lean_mk_empty_array_with_capacity(v___x_1377_);
v___x_1379_ = lean_array_push(v___x_1378_, v_val_1376_);
v___x_1380_ = lean_array_get_size(v___x_1379_);
v___x_1381_ = lean_unsigned_to_nat(0u);
v___x_1382_ = lean_nat_dec_eq(v___x_1380_, v___x_1381_);
if (v___x_1382_ == 0)
{
lean_object* v_writer_1383_; lean_object* v_reader_1384_; lean_object* v_config_1385_; lean_object* v_request_1386_; lean_object* v_response_1387_; lean_object* v_events_1388_; lean_object* v_error_1389_; lean_object* v_date_1390_; uint8_t v_keepAlive_1391_; uint8_t v_pullBodyStalled_1392_; lean_object* v___x_1394_; uint8_t v_isShared_1395_; uint8_t v_isSharedCheck_1419_; 
v_writer_1383_ = lean_ctor_get(v_machine_1315_, 1);
v_reader_1384_ = lean_ctor_get(v_machine_1315_, 0);
v_config_1385_ = lean_ctor_get(v_machine_1315_, 2);
v_request_1386_ = lean_ctor_get(v_machine_1315_, 3);
v_response_1387_ = lean_ctor_get(v_machine_1315_, 4);
v_events_1388_ = lean_ctor_get(v_machine_1315_, 5);
v_error_1389_ = lean_ctor_get(v_machine_1315_, 6);
v_date_1390_ = lean_ctor_get(v_machine_1315_, 7);
v_keepAlive_1391_ = lean_ctor_get_uint8(v_machine_1315_, sizeof(void*)*8);
v_pullBodyStalled_1392_ = lean_ctor_get_uint8(v_machine_1315_, sizeof(void*)*8 + 1);
v_isSharedCheck_1419_ = !lean_is_exclusive(v_machine_1315_);
if (v_isSharedCheck_1419_ == 0)
{
v___x_1394_ = v_machine_1315_;
v_isShared_1395_ = v_isSharedCheck_1419_;
goto v_resetjp_1393_;
}
else
{
lean_inc(v_date_1390_);
lean_inc(v_error_1389_);
lean_inc(v_events_1388_);
lean_inc(v_response_1387_);
lean_inc(v_request_1386_);
lean_inc(v_config_1385_);
lean_inc(v_writer_1383_);
lean_inc(v_reader_1384_);
lean_dec(v_machine_1315_);
v___x_1394_ = lean_box(0);
v_isShared_1395_ = v_isSharedCheck_1419_;
goto v_resetjp_1393_;
}
v_resetjp_1393_:
{
lean_object* v_state_1396_; lean_object* v_framing_1397_; lean_object* v_userData_1398_; lean_object* v_userDataBytes_1399_; uint8_t v_userClosedBody_1400_; lean_object* v_outputData_1401_; lean_object* v___x_1403_; uint8_t v_isShared_1404_; uint8_t v_isSharedCheck_1418_; 
v_state_1396_ = lean_ctor_get(v_writer_1383_, 0);
v_framing_1397_ = lean_ctor_get(v_writer_1383_, 1);
v_userData_1398_ = lean_ctor_get(v_writer_1383_, 2);
v_userDataBytes_1399_ = lean_ctor_get(v_writer_1383_, 3);
v_userClosedBody_1400_ = lean_ctor_get_uint8(v_writer_1383_, sizeof(void*)*5);
v_outputData_1401_ = lean_ctor_get(v_writer_1383_, 4);
v_isSharedCheck_1418_ = !lean_is_exclusive(v_writer_1383_);
if (v_isSharedCheck_1418_ == 0)
{
v___x_1403_ = v_writer_1383_;
v_isShared_1404_ = v_isSharedCheck_1418_;
goto v_resetjp_1402_;
}
else
{
lean_inc(v_outputData_1401_);
lean_inc(v_userDataBytes_1399_);
lean_inc(v_userData_1398_);
lean_inc(v_framing_1397_);
lean_inc(v_state_1396_);
lean_dec(v_writer_1383_);
v___x_1403_ = lean_box(0);
v_isShared_1404_ = v_isSharedCheck_1418_;
goto v_resetjp_1402_;
}
v_resetjp_1402_:
{
lean_object* v___x_1405_; lean_object* v___y_1407_; uint8_t v___x_1414_; 
v___x_1405_ = l_Array_append___redArg(v_userData_1398_, v___x_1379_);
v___x_1414_ = lean_nat_dec_lt(v___x_1381_, v___x_1380_);
if (v___x_1414_ == 0)
{
lean_dec_ref(v___x_1379_);
v___y_1407_ = v_userDataBytes_1399_;
goto v___jp_1406_;
}
else
{
size_t v___x_1415_; size_t v___x_1416_; lean_object* v___x_1417_; 
v___x_1415_ = ((size_t)0ULL);
v___x_1416_ = lean_usize_of_nat(v___x_1380_);
v___x_1417_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond_spec__0(v___x_1379_, v___x_1415_, v___x_1416_, v_userDataBytes_1399_);
lean_dec_ref(v___x_1379_);
v___y_1407_ = v___x_1417_;
goto v___jp_1406_;
}
v___jp_1406_:
{
lean_object* v___x_1409_; 
if (v_isShared_1404_ == 0)
{
lean_ctor_set(v___x_1403_, 3, v___y_1407_);
lean_ctor_set(v___x_1403_, 2, v___x_1405_);
v___x_1409_ = v___x_1403_;
goto v_reusejp_1408_;
}
else
{
lean_object* v_reuseFailAlloc_1413_; 
v_reuseFailAlloc_1413_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1413_, 0, v_state_1396_);
lean_ctor_set(v_reuseFailAlloc_1413_, 1, v_framing_1397_);
lean_ctor_set(v_reuseFailAlloc_1413_, 2, v___x_1405_);
lean_ctor_set(v_reuseFailAlloc_1413_, 3, v___y_1407_);
lean_ctor_set(v_reuseFailAlloc_1413_, 4, v_outputData_1401_);
lean_ctor_set_uint8(v_reuseFailAlloc_1413_, sizeof(void*)*5, v_userClosedBody_1400_);
v___x_1409_ = v_reuseFailAlloc_1413_;
goto v_reusejp_1408_;
}
v_reusejp_1408_:
{
lean_object* v___x_1411_; 
if (v_isShared_1395_ == 0)
{
lean_ctor_set(v___x_1394_, 1, v___x_1409_);
v___x_1411_ = v___x_1394_;
goto v_reusejp_1410_;
}
else
{
lean_object* v_reuseFailAlloc_1412_; 
v_reuseFailAlloc_1412_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v_reuseFailAlloc_1412_, 0, v_reader_1384_);
lean_ctor_set(v_reuseFailAlloc_1412_, 1, v___x_1409_);
lean_ctor_set(v_reuseFailAlloc_1412_, 2, v_config_1385_);
lean_ctor_set(v_reuseFailAlloc_1412_, 3, v_request_1386_);
lean_ctor_set(v_reuseFailAlloc_1412_, 4, v_response_1387_);
lean_ctor_set(v_reuseFailAlloc_1412_, 5, v_events_1388_);
lean_ctor_set(v_reuseFailAlloc_1412_, 6, v_error_1389_);
lean_ctor_set(v_reuseFailAlloc_1412_, 7, v_date_1390_);
lean_ctor_set_uint8(v_reuseFailAlloc_1412_, sizeof(void*)*8, v_keepAlive_1391_);
lean_ctor_set_uint8(v_reuseFailAlloc_1412_, sizeof(void*)*8 + 1, v_pullBodyStalled_1392_);
v___x_1411_ = v_reuseFailAlloc_1412_;
goto v_reusejp_1410_;
}
v_reusejp_1410_:
{
v___y_1318_ = v___x_1411_;
goto v___jp_1317_;
}
}
}
}
}
}
else
{
lean_dec_ref(v___x_1379_);
v___y_1318_ = v_machine_1315_;
goto v___jp_1317_;
}
}
else
{
lean_object* v_writer_1344_; lean_object* v_reader_1345_; lean_object* v_config_1346_; lean_object* v_request_1347_; lean_object* v_response_1348_; lean_object* v_events_1349_; lean_object* v_error_1350_; lean_object* v_date_1351_; uint8_t v_keepAlive_1352_; uint8_t v_pullBodyStalled_1353_; lean_object* v___x_1355_; uint8_t v_isShared_1356_; uint8_t v_isSharedCheck_1375_; 
v_writer_1344_ = lean_ctor_get(v_machine_1315_, 1);
v_reader_1345_ = lean_ctor_get(v_machine_1315_, 0);
v_config_1346_ = lean_ctor_get(v_machine_1315_, 2);
v_request_1347_ = lean_ctor_get(v_machine_1315_, 3);
v_response_1348_ = lean_ctor_get(v_machine_1315_, 4);
v_events_1349_ = lean_ctor_get(v_machine_1315_, 5);
v_error_1350_ = lean_ctor_get(v_machine_1315_, 6);
v_date_1351_ = lean_ctor_get(v_machine_1315_, 7);
v_keepAlive_1352_ = lean_ctor_get_uint8(v_machine_1315_, sizeof(void*)*8);
v_pullBodyStalled_1353_ = lean_ctor_get_uint8(v_machine_1315_, sizeof(void*)*8 + 1);
v_isSharedCheck_1375_ = !lean_is_exclusive(v_machine_1315_);
if (v_isSharedCheck_1375_ == 0)
{
v___x_1355_ = v_machine_1315_;
v_isShared_1356_ = v_isSharedCheck_1375_;
goto v_resetjp_1354_;
}
else
{
lean_inc(v_date_1351_);
lean_inc(v_error_1350_);
lean_inc(v_events_1349_);
lean_inc(v_response_1348_);
lean_inc(v_request_1347_);
lean_inc(v_config_1346_);
lean_inc(v_writer_1344_);
lean_inc(v_reader_1345_);
lean_dec(v_machine_1315_);
v___x_1355_ = lean_box(0);
v_isShared_1356_ = v_isSharedCheck_1375_;
goto v_resetjp_1354_;
}
v_resetjp_1354_:
{
lean_object* v_state_1357_; lean_object* v_framing_1358_; lean_object* v_userData_1359_; lean_object* v_userDataBytes_1360_; lean_object* v_outputData_1361_; lean_object* v___x_1363_; uint8_t v_isShared_1364_; uint8_t v_isSharedCheck_1374_; 
v_state_1357_ = lean_ctor_get(v_writer_1344_, 0);
v_framing_1358_ = lean_ctor_get(v_writer_1344_, 1);
v_userData_1359_ = lean_ctor_get(v_writer_1344_, 2);
v_userDataBytes_1360_ = lean_ctor_get(v_writer_1344_, 3);
v_outputData_1361_ = lean_ctor_get(v_writer_1344_, 4);
v_isSharedCheck_1374_ = !lean_is_exclusive(v_writer_1344_);
if (v_isSharedCheck_1374_ == 0)
{
v___x_1363_ = v_writer_1344_;
v_isShared_1364_ = v_isSharedCheck_1374_;
goto v_resetjp_1362_;
}
else
{
lean_inc(v_outputData_1361_);
lean_inc(v_userDataBytes_1360_);
lean_inc(v_userData_1359_);
lean_inc(v_framing_1358_);
lean_inc(v_state_1357_);
lean_dec(v_writer_1344_);
v___x_1363_ = lean_box(0);
v_isShared_1364_ = v_isSharedCheck_1374_;
goto v_resetjp_1362_;
}
v_resetjp_1362_:
{
lean_object* v___x_1366_; 
if (v_isShared_1364_ == 0)
{
v___x_1366_ = v___x_1363_;
goto v_reusejp_1365_;
}
else
{
lean_object* v_reuseFailAlloc_1373_; 
v_reuseFailAlloc_1373_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1373_, 0, v_state_1357_);
lean_ctor_set(v_reuseFailAlloc_1373_, 1, v_framing_1358_);
lean_ctor_set(v_reuseFailAlloc_1373_, 2, v_userData_1359_);
lean_ctor_set(v_reuseFailAlloc_1373_, 3, v_userDataBytes_1360_);
lean_ctor_set(v_reuseFailAlloc_1373_, 4, v_outputData_1361_);
v___x_1366_ = v_reuseFailAlloc_1373_;
goto v_reusejp_1365_;
}
v_reusejp_1365_:
{
lean_object* v___x_1368_; 
lean_ctor_set_uint8(v___x_1366_, sizeof(void*)*5, v_writes_1314_);
if (v_isShared_1356_ == 0)
{
lean_ctor_set(v___x_1355_, 1, v___x_1366_);
v___x_1368_ = v___x_1355_;
goto v_reusejp_1367_;
}
else
{
lean_object* v_reuseFailAlloc_1372_; 
v_reuseFailAlloc_1372_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v_reuseFailAlloc_1372_, 0, v_reader_1345_);
lean_ctor_set(v_reuseFailAlloc_1372_, 1, v___x_1366_);
lean_ctor_set(v_reuseFailAlloc_1372_, 2, v_config_1346_);
lean_ctor_set(v_reuseFailAlloc_1372_, 3, v_request_1347_);
lean_ctor_set(v_reuseFailAlloc_1372_, 4, v_response_1348_);
lean_ctor_set(v_reuseFailAlloc_1372_, 5, v_events_1349_);
lean_ctor_set(v_reuseFailAlloc_1372_, 6, v_error_1350_);
lean_ctor_set(v_reuseFailAlloc_1372_, 7, v_date_1351_);
lean_ctor_set_uint8(v_reuseFailAlloc_1372_, sizeof(void*)*8, v_keepAlive_1352_);
lean_ctor_set_uint8(v_reuseFailAlloc_1372_, sizeof(void*)*8 + 1, v_pullBodyStalled_1353_);
v___x_1368_ = v_reuseFailAlloc_1372_;
goto v_reusejp_1367_;
}
v_reusejp_1367_:
{
lean_object* v___x_1369_; lean_object* v___x_1370_; lean_object* v___x_1371_; 
v___x_1369_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_1369_, 0, v___x_1368_);
lean_ctor_set(v___x_1369_, 1, v_stage_1307_);
lean_ctor_set(v___x_1369_, 2, v_timer_1308_);
lean_ctor_set(v___x_1369_, 3, v_inputWanted_1309_);
lean_ctor_set(v___x_1369_, 4, v_pendingHead_1311_);
lean_ctor_set(v___x_1369_, 5, v_dateSecond_1313_);
lean_ctor_set_uint8(v___x_1369_, sizeof(void*)*6, v___x_1316_);
lean_ctor_set_uint8(v___x_1369_, sizeof(void*)*6 + 1, v_responseBody_1310_);
lean_ctor_set_uint8(v___x_1369_, sizeof(void*)*6 + 2, v_requestEnded_1312_);
v___x_1370_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond___closed__0));
v___x_1371_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1371_, 0, v___x_1369_);
lean_ctor_set(v___x_1371_, 1, v___x_1370_);
return v___x_1371_;
}
}
}
}
}
}
else
{
lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; 
v___x_1340_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_1340_, 0, v_machine_1315_);
lean_ctor_set(v___x_1340_, 1, v_stage_1307_);
lean_ctor_set(v___x_1340_, 2, v_timer_1308_);
lean_ctor_set(v___x_1340_, 3, v_inputWanted_1309_);
lean_ctor_set(v___x_1340_, 4, v_pendingHead_1311_);
lean_ctor_set(v___x_1340_, 5, v_dateSecond_1313_);
lean_ctor_set_uint8(v___x_1340_, sizeof(void*)*6, v___x_1316_);
lean_ctor_set_uint8(v___x_1340_, sizeof(void*)*6 + 1, v_writes_1314_);
lean_ctor_set_uint8(v___x_1340_, sizeof(void*)*6 + 2, v_requestEnded_1312_);
v___x_1341_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1342_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1342_, 0, v___x_1340_);
lean_ctor_set(v___x_1342_, 1, v___x_1341_);
return v___x_1342_;
}
}
}
v___jp_1317_:
{
lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; 
v___x_1319_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_1319_, 0, v___y_1318_);
lean_ctor_set(v___x_1319_, 1, v_stage_1307_);
lean_ctor_set(v___x_1319_, 2, v_timer_1308_);
lean_ctor_set(v___x_1319_, 3, v_inputWanted_1309_);
lean_ctor_set(v___x_1319_, 4, v_pendingHead_1311_);
lean_ctor_set(v___x_1319_, 5, v_dateSecond_1313_);
lean_ctor_set_uint8(v___x_1319_, sizeof(void*)*6, v___x_1316_);
lean_ctor_set_uint8(v___x_1319_, sizeof(void*)*6 + 1, v_writes_1314_);
lean_ctor_set_uint8(v___x_1319_, sizeof(void*)*6 + 2, v_requestEnded_1312_);
v___x_1320_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1321_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1321_, 0, v___x_1319_);
lean_ctor_set(v___x_1321_, 1, v___x_1320_);
return v___x_1321_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_apply(lean_object* v_cfg_1424_, lean_object* v_s_1425_, lean_object* v_now_1426_, lean_object* v_x_1427_){
_start:
{
lean_object* v_err_1429_; 
switch(lean_obj_tag(v_x_1427_))
{
case 0:
{
goto v___jp_1436_;
}
case 1:
{
lean_object* v_data_1442_; 
v_data_1442_ = lean_ctor_get(v_x_1427_, 0);
lean_inc(v_data_1442_);
lean_dec_ref_known(v_x_1427_, 1);
if (!lean_is_scalar(v_data_1442_))
{
lean_object* v_val_1496_; lean_object* v_machine_1497_; lean_object* v_stage_1498_; lean_object* v_timer_1499_; lean_object* v_inputWanted_1500_; uint8_t v_handlerRunning_1501_; uint8_t v_responseBody_1502_; lean_object* v_pendingHead_1503_; uint8_t v_requestEnded_1504_; lean_object* v_dateSecond_1505_; lean_object* v___x_1507_; uint8_t v_isShared_1508_; uint8_t v_isSharedCheck_1599_; 
v_val_1496_ = lean_ctor_get(v_data_1442_, 0);
lean_inc(v_val_1496_);
lean_dec_ref_known(v_data_1442_, 1);
v_machine_1497_ = lean_ctor_get(v_s_1425_, 0);
v_stage_1498_ = lean_ctor_get(v_s_1425_, 1);
v_timer_1499_ = lean_ctor_get(v_s_1425_, 2);
v_inputWanted_1500_ = lean_ctor_get(v_s_1425_, 3);
v_handlerRunning_1501_ = lean_ctor_get_uint8(v_s_1425_, sizeof(void*)*6);
v_responseBody_1502_ = lean_ctor_get_uint8(v_s_1425_, sizeof(void*)*6 + 1);
v_pendingHead_1503_ = lean_ctor_get(v_s_1425_, 4);
v_requestEnded_1504_ = lean_ctor_get_uint8(v_s_1425_, sizeof(void*)*6 + 2);
v_dateSecond_1505_ = lean_ctor_get(v_s_1425_, 5);
v_isSharedCheck_1599_ = !lean_is_exclusive(v_s_1425_);
if (v_isSharedCheck_1599_ == 0)
{
v___x_1507_ = v_s_1425_;
v_isShared_1508_ = v_isSharedCheck_1599_;
goto v_resetjp_1506_;
}
else
{
lean_inc(v_dateSecond_1505_);
lean_inc(v_pendingHead_1503_);
lean_inc(v_inputWanted_1500_);
lean_inc(v_timer_1499_);
lean_inc(v_stage_1498_);
lean_inc(v_machine_1497_);
lean_dec(v_s_1425_);
v___x_1507_ = lean_box(0);
v_isShared_1508_ = v_isSharedCheck_1599_;
goto v_resetjp_1506_;
}
v_resetjp_1506_:
{
lean_object* v___y_1510_; lean_object* v___y_1511_; uint8_t v___y_1518_; lean_object* v___y_1519_; lean_object* v___y_1520_; lean_object* v_maxHeaderBytes_1521_; lean_object* v_maxStartLineLength_1522_; lean_object* v_maxChunkLineLength_1523_; lean_object* v___y_1524_; lean_object* v___y_1525_; lean_object* v___y_1526_; lean_object* v___y_1527_; lean_object* v___y_1528_; uint8_t v___y_1529_; lean_object* v___y_1530_; lean_object* v___y_1531_; lean_object* v___y_1532_; lean_object* v___y_1533_; lean_object* v___y_1534_; uint8_t v___y_1535_; lean_object* v___y_1536_; lean_object* v___y_1537_; lean_object* v___y_1538_; lean_object* v___y_1554_; 
if (lean_obj_tag(v_timer_1499_) == 0)
{
lean_object* v___x_1598_; 
v___x_1598_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_headerDeadline(v_cfg_1424_, v_now_1426_);
v___y_1554_ = v___x_1598_;
goto v___jp_1553_;
}
else
{
v___y_1554_ = v_timer_1499_;
goto v___jp_1553_;
}
v___jp_1509_:
{
lean_object* v___x_1513_; 
if (v_isShared_1508_ == 0)
{
lean_ctor_set(v___x_1507_, 2, v___y_1510_);
lean_ctor_set(v___x_1507_, 0, v___y_1511_);
v___x_1513_ = v___x_1507_;
goto v_reusejp_1512_;
}
else
{
lean_object* v_reuseFailAlloc_1516_; 
v_reuseFailAlloc_1516_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1516_, 0, v___y_1511_);
lean_ctor_set(v_reuseFailAlloc_1516_, 1, v_stage_1498_);
lean_ctor_set(v_reuseFailAlloc_1516_, 2, v___y_1510_);
lean_ctor_set(v_reuseFailAlloc_1516_, 3, v_inputWanted_1500_);
lean_ctor_set(v_reuseFailAlloc_1516_, 4, v_pendingHead_1503_);
lean_ctor_set(v_reuseFailAlloc_1516_, 5, v_dateSecond_1505_);
lean_ctor_set_uint8(v_reuseFailAlloc_1516_, sizeof(void*)*6, v_handlerRunning_1501_);
lean_ctor_set_uint8(v_reuseFailAlloc_1516_, sizeof(void*)*6 + 1, v_responseBody_1502_);
lean_ctor_set_uint8(v_reuseFailAlloc_1516_, sizeof(void*)*6 + 2, v_requestEnded_1504_);
v___x_1513_ = v_reuseFailAlloc_1516_;
goto v_reusejp_1512_;
}
v_reusejp_1512_:
{
lean_object* v___x_1514_; lean_object* v___x_1515_; 
v___x_1514_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1515_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1515_, 0, v___x_1513_);
lean_ctor_set(v___x_1515_, 1, v___x_1514_);
return v___x_1515_;
}
}
v___jp_1517_:
{
lean_object* v_array_1539_; lean_object* v_idx_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; lean_object* v___x_1544_; lean_object* v___x_1545_; uint8_t v___x_1546_; 
v_array_1539_ = lean_ctor_get(v___y_1524_, 0);
v_idx_1540_ = lean_ctor_get(v___y_1524_, 1);
v___x_1541_ = lean_nat_add(v___y_1538_, v_maxHeaderBytes_1521_);
lean_dec(v_maxHeaderBytes_1521_);
lean_dec(v___y_1538_);
v___x_1542_ = lean_nat_add(v___x_1541_, v_maxStartLineLength_1522_);
lean_dec(v_maxStartLineLength_1522_);
lean_dec(v___x_1541_);
v___x_1543_ = lean_nat_add(v___x_1542_, v_maxChunkLineLength_1523_);
lean_dec(v_maxChunkLineLength_1523_);
lean_dec(v___x_1542_);
v___x_1544_ = lean_byte_array_size(v_array_1539_);
v___x_1545_ = lean_nat_sub(v___x_1544_, v_idx_1540_);
v___x_1546_ = lean_nat_dec_lt(v___x_1543_, v___x_1545_);
lean_dec(v___x_1545_);
lean_dec(v___x_1543_);
if (v___x_1546_ == 0)
{
lean_dec_ref(v___y_1537_);
lean_dec_ref(v___y_1536_);
lean_dec(v___y_1534_);
lean_dec_ref(v___y_1533_);
lean_dec_ref(v___y_1532_);
lean_dec(v___y_1531_);
lean_dec_ref(v___y_1530_);
lean_dec(v___y_1527_);
lean_dec_ref(v___y_1526_);
lean_dec_ref(v___y_1524_);
lean_dec_ref(v___y_1520_);
lean_dec(v___y_1519_);
v___y_1510_ = v___y_1525_;
v___y_1511_ = v___y_1528_;
goto v___jp_1509_;
}
else
{
lean_object* v___x_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; lean_object* v___x_1552_; 
lean_dec_ref(v___y_1528_);
v___x_1547_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_apply___closed__0));
v___x_1548_ = lean_array_push(v___y_1526_, v___x_1547_);
v___x_1549_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_apply___closed__1));
v___x_1550_ = lean_box(6);
v___x_1551_ = lean_alloc_ctor(0, 7, 2);
lean_ctor_set(v___x_1551_, 0, v___x_1550_);
lean_ctor_set(v___x_1551_, 1, v___y_1524_);
lean_ctor_set(v___x_1551_, 2, v___y_1519_);
lean_ctor_set(v___x_1551_, 3, v___y_1534_);
lean_ctor_set(v___x_1551_, 4, v___y_1527_);
lean_ctor_set(v___x_1551_, 5, v___y_1532_);
lean_ctor_set(v___x_1551_, 6, v___y_1533_);
lean_ctor_set_uint8(v___x_1551_, sizeof(void*)*7, v___y_1529_);
lean_ctor_set_uint8(v___x_1551_, sizeof(void*)*7 + 1, v___y_1535_);
v___x_1552_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_1552_, 0, v___x_1551_);
lean_ctor_set(v___x_1552_, 1, v___y_1530_);
lean_ctor_set(v___x_1552_, 2, v___y_1520_);
lean_ctor_set(v___x_1552_, 3, v___y_1536_);
lean_ctor_set(v___x_1552_, 4, v___y_1537_);
lean_ctor_set(v___x_1552_, 5, v___x_1548_);
lean_ctor_set(v___x_1552_, 6, v___x_1549_);
lean_ctor_set(v___x_1552_, 7, v___y_1531_);
lean_ctor_set_uint8(v___x_1552_, sizeof(void*)*8, v___y_1518_);
lean_ctor_set_uint8(v___x_1552_, sizeof(void*)*8 + 1, v___y_1518_);
v___y_1510_ = v___y_1525_;
v___y_1511_ = v___x_1552_;
goto v___jp_1509_;
}
}
v___jp_1553_:
{
lean_object* v_reader_1555_; lean_object* v_state_1556_; 
v_reader_1555_ = lean_ctor_get(v_machine_1497_, 0);
lean_inc_ref(v_reader_1555_);
v_state_1556_ = lean_ctor_get(v_reader_1555_, 0);
lean_inc(v_state_1556_);
if (lean_obj_tag(v_state_1556_) == 6)
{
lean_dec_ref(v_reader_1555_);
lean_dec(v_val_1496_);
v___y_1510_ = v___y_1554_;
v___y_1511_ = v_machine_1497_;
goto v___jp_1509_;
}
else
{
lean_object* v_error_1557_; 
v_error_1557_ = lean_ctor_get(v_machine_1497_, 6);
if (!lean_is_scalar(v_error_1557_))
{
lean_dec(v_state_1556_);
lean_dec_ref(v_reader_1555_);
lean_dec(v_val_1496_);
v___y_1510_ = v___y_1554_;
v___y_1511_ = v_machine_1497_;
goto v___jp_1509_;
}
else
{
lean_object* v_config_1558_; lean_object* v_writer_1559_; lean_object* v_request_1560_; lean_object* v_response_1561_; lean_object* v_events_1562_; lean_object* v_date_1563_; uint8_t v_keepAlive_1564_; lean_object* v___x_1566_; uint8_t v_isShared_1567_; uint8_t v_isSharedCheck_1595_; 
lean_inc(v_error_1557_);
v_config_1558_ = lean_ctor_get(v_machine_1497_, 2);
v_writer_1559_ = lean_ctor_get(v_machine_1497_, 1);
v_request_1560_ = lean_ctor_get(v_machine_1497_, 3);
v_response_1561_ = lean_ctor_get(v_machine_1497_, 4);
v_events_1562_ = lean_ctor_get(v_machine_1497_, 5);
v_date_1563_ = lean_ctor_get(v_machine_1497_, 7);
v_keepAlive_1564_ = lean_ctor_get_uint8(v_machine_1497_, sizeof(void*)*8);
v_isSharedCheck_1595_ = !lean_is_exclusive(v_machine_1497_);
if (v_isSharedCheck_1595_ == 0)
{
lean_object* v_unused_1596_; lean_object* v_unused_1597_; 
v_unused_1596_ = lean_ctor_get(v_machine_1497_, 6);
lean_dec(v_unused_1596_);
v_unused_1597_ = lean_ctor_get(v_machine_1497_, 0);
lean_dec(v_unused_1597_);
v___x_1566_ = v_machine_1497_;
v_isShared_1567_ = v_isSharedCheck_1595_;
goto v_resetjp_1565_;
}
else
{
lean_inc(v_date_1563_);
lean_inc(v_events_1562_);
lean_inc(v_response_1561_);
lean_inc(v_request_1560_);
lean_inc(v_config_1558_);
lean_inc(v_writer_1559_);
lean_dec(v_machine_1497_);
v___x_1566_ = lean_box(0);
v_isShared_1567_ = v_isSharedCheck_1595_;
goto v_resetjp_1565_;
}
v_resetjp_1565_:
{
lean_object* v_input_1568_; lean_object* v_messageCount_1569_; lean_object* v_bodyBytesRead_1570_; lean_object* v_headerBytesRead_1571_; uint8_t v_peerClosed_1572_; lean_object* v_trailers_1573_; uint8_t v_inputStopped_1574_; lean_object* v_lineScan_1575_; lean_object* v___x_1577_; uint8_t v_isShared_1578_; uint8_t v_isSharedCheck_1593_; 
v_input_1568_ = lean_ctor_get(v_reader_1555_, 1);
v_messageCount_1569_ = lean_ctor_get(v_reader_1555_, 2);
v_bodyBytesRead_1570_ = lean_ctor_get(v_reader_1555_, 3);
v_headerBytesRead_1571_ = lean_ctor_get(v_reader_1555_, 4);
v_peerClosed_1572_ = lean_ctor_get_uint8(v_reader_1555_, sizeof(void*)*7);
v_trailers_1573_ = lean_ctor_get(v_reader_1555_, 5);
v_inputStopped_1574_ = lean_ctor_get_uint8(v_reader_1555_, sizeof(void*)*7 + 1);
v_lineScan_1575_ = lean_ctor_get(v_reader_1555_, 6);
v_isSharedCheck_1593_ = !lean_is_exclusive(v_reader_1555_);
if (v_isSharedCheck_1593_ == 0)
{
lean_object* v_unused_1594_; 
v_unused_1594_ = lean_ctor_get(v_reader_1555_, 0);
lean_dec(v_unused_1594_);
v___x_1577_ = v_reader_1555_;
v_isShared_1578_ = v_isSharedCheck_1593_;
goto v_resetjp_1576_;
}
else
{
lean_inc(v_lineScan_1575_);
lean_inc(v_trailers_1573_);
lean_inc(v_headerBytesRead_1571_);
lean_inc(v_bodyBytesRead_1570_);
lean_inc(v_messageCount_1569_);
lean_inc(v_input_1568_);
lean_dec(v_reader_1555_);
v___x_1577_ = lean_box(0);
v_isShared_1578_ = v_isSharedCheck_1593_;
goto v_resetjp_1576_;
}
v_resetjp_1576_:
{
lean_object* v_maxHeaderBytes_1579_; lean_object* v_maxStartLineLength_1580_; lean_object* v_maxChunkLineLength_1581_; lean_object* v_maxBodySize_1582_; lean_object* v_maxBufferedBodyBytes_1583_; uint8_t v___x_1584_; lean_object* v___x_1585_; lean_object* v___x_1587_; 
v_maxHeaderBytes_1579_ = lean_ctor_get(v_config_1558_, 2);
lean_inc(v_maxHeaderBytes_1579_);
v_maxStartLineLength_1580_ = lean_ctor_get(v_config_1558_, 5);
lean_inc(v_maxStartLineLength_1580_);
v_maxChunkLineLength_1581_ = lean_ctor_get(v_config_1558_, 15);
lean_inc(v_maxChunkLineLength_1581_);
v_maxBodySize_1582_ = lean_ctor_get(v_config_1558_, 17);
v_maxBufferedBodyBytes_1583_ = lean_ctor_get(v_config_1558_, 18);
v___x_1584_ = 0;
v___x_1585_ = l_Std_Http_Protocol_H1_Input_append(v_input_1568_, v_val_1496_);
lean_inc_ref(v_lineScan_1575_);
lean_inc_ref(v_trailers_1573_);
lean_inc(v_headerBytesRead_1571_);
lean_inc(v_bodyBytesRead_1570_);
lean_inc(v_messageCount_1569_);
lean_inc_ref(v___x_1585_);
if (v_isShared_1578_ == 0)
{
lean_ctor_set(v___x_1577_, 1, v___x_1585_);
v___x_1587_ = v___x_1577_;
goto v_reusejp_1586_;
}
else
{
lean_object* v_reuseFailAlloc_1592_; 
v_reuseFailAlloc_1592_ = lean_alloc_ctor(0, 7, 2);
lean_ctor_set(v_reuseFailAlloc_1592_, 0, v_state_1556_);
lean_ctor_set(v_reuseFailAlloc_1592_, 1, v___x_1585_);
lean_ctor_set(v_reuseFailAlloc_1592_, 2, v_messageCount_1569_);
lean_ctor_set(v_reuseFailAlloc_1592_, 3, v_bodyBytesRead_1570_);
lean_ctor_set(v_reuseFailAlloc_1592_, 4, v_headerBytesRead_1571_);
lean_ctor_set(v_reuseFailAlloc_1592_, 5, v_trailers_1573_);
lean_ctor_set(v_reuseFailAlloc_1592_, 6, v_lineScan_1575_);
lean_ctor_set_uint8(v_reuseFailAlloc_1592_, sizeof(void*)*7, v_peerClosed_1572_);
lean_ctor_set_uint8(v_reuseFailAlloc_1592_, sizeof(void*)*7 + 1, v_inputStopped_1574_);
v___x_1587_ = v_reuseFailAlloc_1592_;
goto v_reusejp_1586_;
}
v_reusejp_1586_:
{
lean_object* v_machine_1589_; 
lean_inc(v_date_1563_);
lean_inc_ref(v_events_1562_);
lean_inc_ref(v_response_1561_);
lean_inc_ref(v_request_1560_);
lean_inc_ref(v_config_1558_);
lean_inc_ref(v_writer_1559_);
if (v_isShared_1567_ == 0)
{
lean_ctor_set(v___x_1566_, 0, v___x_1587_);
v_machine_1589_ = v___x_1566_;
goto v_reusejp_1588_;
}
else
{
lean_object* v_reuseFailAlloc_1591_; 
v_reuseFailAlloc_1591_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v_reuseFailAlloc_1591_, 0, v___x_1587_);
lean_ctor_set(v_reuseFailAlloc_1591_, 1, v_writer_1559_);
lean_ctor_set(v_reuseFailAlloc_1591_, 2, v_config_1558_);
lean_ctor_set(v_reuseFailAlloc_1591_, 3, v_request_1560_);
lean_ctor_set(v_reuseFailAlloc_1591_, 4, v_response_1561_);
lean_ctor_set(v_reuseFailAlloc_1591_, 5, v_events_1562_);
lean_ctor_set(v_reuseFailAlloc_1591_, 6, v_error_1557_);
lean_ctor_set(v_reuseFailAlloc_1591_, 7, v_date_1563_);
lean_ctor_set_uint8(v_reuseFailAlloc_1591_, sizeof(void*)*8, v_keepAlive_1564_);
v_machine_1589_ = v_reuseFailAlloc_1591_;
goto v_reusejp_1588_;
}
v_reusejp_1588_:
{
lean_ctor_set_uint8(v_machine_1589_, sizeof(void*)*8 + 1, v___x_1584_);
if (!lean_is_scalar(v_maxBufferedBodyBytes_1583_))
{
lean_object* v_val_1590_; 
v_val_1590_ = lean_ctor_get(v_maxBufferedBodyBytes_1583_, 0);
lean_inc(v_val_1590_);
v___y_1518_ = v___x_1584_;
v___y_1519_ = v_messageCount_1569_;
v___y_1520_ = v_config_1558_;
v_maxHeaderBytes_1521_ = v_maxHeaderBytes_1579_;
v_maxStartLineLength_1522_ = v_maxStartLineLength_1580_;
v_maxChunkLineLength_1523_ = v_maxChunkLineLength_1581_;
v___y_1524_ = v___x_1585_;
v___y_1525_ = v___y_1554_;
v___y_1526_ = v_events_1562_;
v___y_1527_ = v_headerBytesRead_1571_;
v___y_1528_ = v_machine_1589_;
v___y_1529_ = v_peerClosed_1572_;
v___y_1530_ = v_writer_1559_;
v___y_1531_ = v_date_1563_;
v___y_1532_ = v_trailers_1573_;
v___y_1533_ = v_lineScan_1575_;
v___y_1534_ = v_bodyBytesRead_1570_;
v___y_1535_ = v_inputStopped_1574_;
v___y_1536_ = v_request_1560_;
v___y_1537_ = v_response_1561_;
v___y_1538_ = v_val_1590_;
goto v___jp_1517_;
}
else
{
lean_inc(v_maxBodySize_1582_);
v___y_1518_ = v___x_1584_;
v___y_1519_ = v_messageCount_1569_;
v___y_1520_ = v_config_1558_;
v_maxHeaderBytes_1521_ = v_maxHeaderBytes_1579_;
v_maxStartLineLength_1522_ = v_maxStartLineLength_1580_;
v_maxChunkLineLength_1523_ = v_maxChunkLineLength_1581_;
v___y_1524_ = v___x_1585_;
v___y_1525_ = v___y_1554_;
v___y_1526_ = v_events_1562_;
v___y_1527_ = v_headerBytesRead_1571_;
v___y_1528_ = v_machine_1589_;
v___y_1529_ = v_peerClosed_1572_;
v___y_1530_ = v_writer_1559_;
v___y_1531_ = v_date_1563_;
v___y_1532_ = v_trailers_1573_;
v___y_1533_ = v_lineScan_1575_;
v___y_1534_ = v_bodyBytesRead_1570_;
v___y_1535_ = v_inputStopped_1574_;
v___y_1536_ = v_request_1560_;
v___y_1537_ = v_response_1561_;
v___y_1538_ = v_maxBodySize_1582_;
goto v___jp_1517_;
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
lean_object* v_machine_1443_; lean_object* v_reader_1444_; lean_object* v_stage_1445_; lean_object* v_timer_1446_; lean_object* v_inputWanted_1447_; uint8_t v_handlerRunning_1448_; uint8_t v_responseBody_1449_; lean_object* v_pendingHead_1450_; uint8_t v_requestEnded_1451_; lean_object* v_dateSecond_1452_; lean_object* v___x_1454_; uint8_t v_isShared_1455_; uint8_t v_isSharedCheck_1494_; 
v_machine_1443_ = lean_ctor_get(v_s_1425_, 0);
lean_inc_ref(v_machine_1443_);
v_reader_1444_ = lean_ctor_get(v_machine_1443_, 0);
lean_inc_ref(v_reader_1444_);
v_stage_1445_ = lean_ctor_get(v_s_1425_, 1);
v_timer_1446_ = lean_ctor_get(v_s_1425_, 2);
v_inputWanted_1447_ = lean_ctor_get(v_s_1425_, 3);
v_handlerRunning_1448_ = lean_ctor_get_uint8(v_s_1425_, sizeof(void*)*6);
v_responseBody_1449_ = lean_ctor_get_uint8(v_s_1425_, sizeof(void*)*6 + 1);
v_pendingHead_1450_ = lean_ctor_get(v_s_1425_, 4);
v_requestEnded_1451_ = lean_ctor_get_uint8(v_s_1425_, sizeof(void*)*6 + 2);
v_dateSecond_1452_ = lean_ctor_get(v_s_1425_, 5);
v_isSharedCheck_1494_ = !lean_is_exclusive(v_s_1425_);
if (v_isSharedCheck_1494_ == 0)
{
lean_object* v_unused_1495_; 
v_unused_1495_ = lean_ctor_get(v_s_1425_, 0);
lean_dec(v_unused_1495_);
v___x_1454_ = v_s_1425_;
v_isShared_1455_ = v_isSharedCheck_1494_;
goto v_resetjp_1453_;
}
else
{
lean_inc(v_dateSecond_1452_);
lean_inc(v_pendingHead_1450_);
lean_inc(v_inputWanted_1447_);
lean_inc(v_timer_1446_);
lean_inc(v_stage_1445_);
lean_dec(v_s_1425_);
v___x_1454_ = lean_box(0);
v_isShared_1455_ = v_isSharedCheck_1494_;
goto v_resetjp_1453_;
}
v_resetjp_1453_:
{
lean_object* v_writer_1456_; lean_object* v_config_1457_; lean_object* v_request_1458_; lean_object* v_response_1459_; lean_object* v_events_1460_; lean_object* v_error_1461_; lean_object* v_date_1462_; uint8_t v_keepAlive_1463_; lean_object* v___x_1465_; uint8_t v_isShared_1466_; uint8_t v_isSharedCheck_1492_; 
v_writer_1456_ = lean_ctor_get(v_machine_1443_, 1);
v_config_1457_ = lean_ctor_get(v_machine_1443_, 2);
v_request_1458_ = lean_ctor_get(v_machine_1443_, 3);
v_response_1459_ = lean_ctor_get(v_machine_1443_, 4);
v_events_1460_ = lean_ctor_get(v_machine_1443_, 5);
v_error_1461_ = lean_ctor_get(v_machine_1443_, 6);
v_date_1462_ = lean_ctor_get(v_machine_1443_, 7);
v_keepAlive_1463_ = lean_ctor_get_uint8(v_machine_1443_, sizeof(void*)*8);
v_isSharedCheck_1492_ = !lean_is_exclusive(v_machine_1443_);
if (v_isSharedCheck_1492_ == 0)
{
lean_object* v_unused_1493_; 
v_unused_1493_ = lean_ctor_get(v_machine_1443_, 0);
lean_dec(v_unused_1493_);
v___x_1465_ = v_machine_1443_;
v_isShared_1466_ = v_isSharedCheck_1492_;
goto v_resetjp_1464_;
}
else
{
lean_inc(v_date_1462_);
lean_inc(v_error_1461_);
lean_inc(v_events_1460_);
lean_inc(v_response_1459_);
lean_inc(v_request_1458_);
lean_inc(v_config_1457_);
lean_inc(v_writer_1456_);
lean_dec(v_machine_1443_);
v___x_1465_ = lean_box(0);
v_isShared_1466_ = v_isSharedCheck_1492_;
goto v_resetjp_1464_;
}
v_resetjp_1464_:
{
lean_object* v_state_1467_; lean_object* v_input_1468_; lean_object* v_messageCount_1469_; lean_object* v_bodyBytesRead_1470_; lean_object* v_headerBytesRead_1471_; lean_object* v_trailers_1472_; uint8_t v_inputStopped_1473_; lean_object* v_lineScan_1474_; lean_object* v___x_1476_; uint8_t v_isShared_1477_; uint8_t v_isSharedCheck_1491_; 
v_state_1467_ = lean_ctor_get(v_reader_1444_, 0);
v_input_1468_ = lean_ctor_get(v_reader_1444_, 1);
v_messageCount_1469_ = lean_ctor_get(v_reader_1444_, 2);
v_bodyBytesRead_1470_ = lean_ctor_get(v_reader_1444_, 3);
v_headerBytesRead_1471_ = lean_ctor_get(v_reader_1444_, 4);
v_trailers_1472_ = lean_ctor_get(v_reader_1444_, 5);
v_inputStopped_1473_ = lean_ctor_get_uint8(v_reader_1444_, sizeof(void*)*7 + 1);
v_lineScan_1474_ = lean_ctor_get(v_reader_1444_, 6);
v_isSharedCheck_1491_ = !lean_is_exclusive(v_reader_1444_);
if (v_isSharedCheck_1491_ == 0)
{
v___x_1476_ = v_reader_1444_;
v_isShared_1477_ = v_isSharedCheck_1491_;
goto v_resetjp_1475_;
}
else
{
lean_inc(v_lineScan_1474_);
lean_inc(v_trailers_1472_);
lean_inc(v_headerBytesRead_1471_);
lean_inc(v_bodyBytesRead_1470_);
lean_inc(v_messageCount_1469_);
lean_inc(v_input_1468_);
lean_inc(v_state_1467_);
lean_dec(v_reader_1444_);
v___x_1476_ = lean_box(0);
v_isShared_1477_ = v_isSharedCheck_1491_;
goto v_resetjp_1475_;
}
v_resetjp_1475_:
{
uint8_t v___x_1478_; lean_object* v___x_1480_; 
v___x_1478_ = 1;
if (v_isShared_1477_ == 0)
{
v___x_1480_ = v___x_1476_;
goto v_reusejp_1479_;
}
else
{
lean_object* v_reuseFailAlloc_1490_; 
v_reuseFailAlloc_1490_ = lean_alloc_ctor(0, 7, 2);
lean_ctor_set(v_reuseFailAlloc_1490_, 0, v_state_1467_);
lean_ctor_set(v_reuseFailAlloc_1490_, 1, v_input_1468_);
lean_ctor_set(v_reuseFailAlloc_1490_, 2, v_messageCount_1469_);
lean_ctor_set(v_reuseFailAlloc_1490_, 3, v_bodyBytesRead_1470_);
lean_ctor_set(v_reuseFailAlloc_1490_, 4, v_headerBytesRead_1471_);
lean_ctor_set(v_reuseFailAlloc_1490_, 5, v_trailers_1472_);
lean_ctor_set(v_reuseFailAlloc_1490_, 6, v_lineScan_1474_);
lean_ctor_set_uint8(v_reuseFailAlloc_1490_, sizeof(void*)*7 + 1, v_inputStopped_1473_);
v___x_1480_ = v_reuseFailAlloc_1490_;
goto v_reusejp_1479_;
}
v_reusejp_1479_:
{
uint8_t v___x_1481_; lean_object* v___x_1483_; 
lean_ctor_set_uint8(v___x_1480_, sizeof(void*)*7, v___x_1478_);
v___x_1481_ = 0;
if (v_isShared_1466_ == 0)
{
lean_ctor_set(v___x_1465_, 0, v___x_1480_);
v___x_1483_ = v___x_1465_;
goto v_reusejp_1482_;
}
else
{
lean_object* v_reuseFailAlloc_1489_; 
v_reuseFailAlloc_1489_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v_reuseFailAlloc_1489_, 0, v___x_1480_);
lean_ctor_set(v_reuseFailAlloc_1489_, 1, v_writer_1456_);
lean_ctor_set(v_reuseFailAlloc_1489_, 2, v_config_1457_);
lean_ctor_set(v_reuseFailAlloc_1489_, 3, v_request_1458_);
lean_ctor_set(v_reuseFailAlloc_1489_, 4, v_response_1459_);
lean_ctor_set(v_reuseFailAlloc_1489_, 5, v_events_1460_);
lean_ctor_set(v_reuseFailAlloc_1489_, 6, v_error_1461_);
lean_ctor_set(v_reuseFailAlloc_1489_, 7, v_date_1462_);
lean_ctor_set_uint8(v_reuseFailAlloc_1489_, sizeof(void*)*8, v_keepAlive_1463_);
v___x_1483_ = v_reuseFailAlloc_1489_;
goto v_reusejp_1482_;
}
v_reusejp_1482_:
{
lean_object* v___x_1485_; 
lean_ctor_set_uint8(v___x_1483_, sizeof(void*)*8 + 1, v___x_1481_);
if (v_isShared_1455_ == 0)
{
lean_ctor_set(v___x_1454_, 0, v___x_1483_);
v___x_1485_ = v___x_1454_;
goto v_reusejp_1484_;
}
else
{
lean_object* v_reuseFailAlloc_1488_; 
v_reuseFailAlloc_1488_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1488_, 0, v___x_1483_);
lean_ctor_set(v_reuseFailAlloc_1488_, 1, v_stage_1445_);
lean_ctor_set(v_reuseFailAlloc_1488_, 2, v_timer_1446_);
lean_ctor_set(v_reuseFailAlloc_1488_, 3, v_inputWanted_1447_);
lean_ctor_set(v_reuseFailAlloc_1488_, 4, v_pendingHead_1450_);
lean_ctor_set(v_reuseFailAlloc_1488_, 5, v_dateSecond_1452_);
lean_ctor_set_uint8(v_reuseFailAlloc_1488_, sizeof(void*)*6, v_handlerRunning_1448_);
lean_ctor_set_uint8(v_reuseFailAlloc_1488_, sizeof(void*)*6 + 1, v_responseBody_1449_);
lean_ctor_set_uint8(v_reuseFailAlloc_1488_, sizeof(void*)*6 + 2, v_requestEnded_1451_);
v___x_1485_ = v_reuseFailAlloc_1488_;
goto v_reusejp_1484_;
}
v_reusejp_1484_:
{
lean_object* v___x_1486_; lean_object* v___x_1487_; 
v___x_1486_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1487_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1487_, 0, v___x_1485_);
lean_ctor_set(v___x_1487_, 1, v___x_1486_);
return v___x_1487_;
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
lean_object* v_head_1600_; lean_object* v_size_1601_; lean_object* v_first_1602_; lean_object* v___x_1603_; 
v_head_1600_ = lean_ctor_get(v_x_1427_, 0);
lean_inc_ref(v_head_1600_);
v_size_1601_ = lean_ctor_get(v_x_1427_, 1);
lean_inc(v_size_1601_);
v_first_1602_ = lean_ctor_get(v_x_1427_, 2);
lean_inc_ref(v_first_1602_);
lean_dec_ref_known(v_x_1427_, 3);
v___x_1603_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond(v_s_1425_, v_head_1600_, v_size_1601_, v_first_1602_);
return v___x_1603_;
}
case 4:
{
lean_object* v_err_1604_; 
v_err_1604_ = lean_ctor_get(v_x_1427_, 0);
lean_inc(v_err_1604_);
lean_dec_ref_known(v_x_1427_, 1);
v_err_1429_ = v_err_1604_;
goto v___jp_1428_;
}
case 5:
{
lean_object* v_chunk_1605_; 
v_chunk_1605_ = lean_ctor_get(v_x_1427_, 0);
lean_inc(v_chunk_1605_);
lean_dec_ref_known(v_x_1427_, 1);
if (!lean_is_scalar(v_chunk_1605_))
{
lean_object* v_val_1656_; lean_object* v_machine_1657_; lean_object* v_stage_1658_; lean_object* v_timer_1659_; lean_object* v_inputWanted_1660_; uint8_t v_handlerRunning_1661_; uint8_t v_responseBody_1662_; lean_object* v_pendingHead_1663_; uint8_t v_requestEnded_1664_; lean_object* v_dateSecond_1665_; lean_object* v___x_1667_; uint8_t v_isShared_1668_; uint8_t v_isSharedCheck_1719_; 
v_val_1656_ = lean_ctor_get(v_chunk_1605_, 0);
lean_inc(v_val_1656_);
lean_dec_ref_known(v_chunk_1605_, 1);
v_machine_1657_ = lean_ctor_get(v_s_1425_, 0);
v_stage_1658_ = lean_ctor_get(v_s_1425_, 1);
v_timer_1659_ = lean_ctor_get(v_s_1425_, 2);
v_inputWanted_1660_ = lean_ctor_get(v_s_1425_, 3);
v_handlerRunning_1661_ = lean_ctor_get_uint8(v_s_1425_, sizeof(void*)*6);
v_responseBody_1662_ = lean_ctor_get_uint8(v_s_1425_, sizeof(void*)*6 + 1);
v_pendingHead_1663_ = lean_ctor_get(v_s_1425_, 4);
v_requestEnded_1664_ = lean_ctor_get_uint8(v_s_1425_, sizeof(void*)*6 + 2);
v_dateSecond_1665_ = lean_ctor_get(v_s_1425_, 5);
v_isSharedCheck_1719_ = !lean_is_exclusive(v_s_1425_);
if (v_isSharedCheck_1719_ == 0)
{
v___x_1667_ = v_s_1425_;
v_isShared_1668_ = v_isSharedCheck_1719_;
goto v_resetjp_1666_;
}
else
{
lean_inc(v_dateSecond_1665_);
lean_inc(v_pendingHead_1663_);
lean_inc(v_inputWanted_1660_);
lean_inc(v_timer_1659_);
lean_inc(v_stage_1658_);
lean_inc(v_machine_1657_);
lean_dec(v_s_1425_);
v___x_1667_ = lean_box(0);
v_isShared_1668_ = v_isSharedCheck_1719_;
goto v_resetjp_1666_;
}
v_resetjp_1666_:
{
lean_object* v___y_1670_; lean_object* v___x_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; lean_object* v___x_1679_; lean_object* v___x_1680_; uint8_t v___x_1681_; 
v___x_1676_ = lean_unsigned_to_nat(1u);
v___x_1677_ = lean_mk_empty_array_with_capacity(v___x_1676_);
v___x_1678_ = lean_array_push(v___x_1677_, v_val_1656_);
v___x_1679_ = lean_array_get_size(v___x_1678_);
v___x_1680_ = lean_unsigned_to_nat(0u);
v___x_1681_ = lean_nat_dec_eq(v___x_1679_, v___x_1680_);
if (v___x_1681_ == 0)
{
lean_object* v_writer_1682_; lean_object* v_reader_1683_; lean_object* v_config_1684_; lean_object* v_request_1685_; lean_object* v_response_1686_; lean_object* v_events_1687_; lean_object* v_error_1688_; lean_object* v_date_1689_; uint8_t v_keepAlive_1690_; uint8_t v_pullBodyStalled_1691_; lean_object* v___x_1693_; uint8_t v_isShared_1694_; uint8_t v_isSharedCheck_1718_; 
v_writer_1682_ = lean_ctor_get(v_machine_1657_, 1);
v_reader_1683_ = lean_ctor_get(v_machine_1657_, 0);
v_config_1684_ = lean_ctor_get(v_machine_1657_, 2);
v_request_1685_ = lean_ctor_get(v_machine_1657_, 3);
v_response_1686_ = lean_ctor_get(v_machine_1657_, 4);
v_events_1687_ = lean_ctor_get(v_machine_1657_, 5);
v_error_1688_ = lean_ctor_get(v_machine_1657_, 6);
v_date_1689_ = lean_ctor_get(v_machine_1657_, 7);
v_keepAlive_1690_ = lean_ctor_get_uint8(v_machine_1657_, sizeof(void*)*8);
v_pullBodyStalled_1691_ = lean_ctor_get_uint8(v_machine_1657_, sizeof(void*)*8 + 1);
v_isSharedCheck_1718_ = !lean_is_exclusive(v_machine_1657_);
if (v_isSharedCheck_1718_ == 0)
{
v___x_1693_ = v_machine_1657_;
v_isShared_1694_ = v_isSharedCheck_1718_;
goto v_resetjp_1692_;
}
else
{
lean_inc(v_date_1689_);
lean_inc(v_error_1688_);
lean_inc(v_events_1687_);
lean_inc(v_response_1686_);
lean_inc(v_request_1685_);
lean_inc(v_config_1684_);
lean_inc(v_writer_1682_);
lean_inc(v_reader_1683_);
lean_dec(v_machine_1657_);
v___x_1693_ = lean_box(0);
v_isShared_1694_ = v_isSharedCheck_1718_;
goto v_resetjp_1692_;
}
v_resetjp_1692_:
{
lean_object* v_state_1695_; lean_object* v_framing_1696_; lean_object* v_userData_1697_; lean_object* v_userDataBytes_1698_; uint8_t v_userClosedBody_1699_; lean_object* v_outputData_1700_; lean_object* v___x_1702_; uint8_t v_isShared_1703_; uint8_t v_isSharedCheck_1717_; 
v_state_1695_ = lean_ctor_get(v_writer_1682_, 0);
v_framing_1696_ = lean_ctor_get(v_writer_1682_, 1);
v_userData_1697_ = lean_ctor_get(v_writer_1682_, 2);
v_userDataBytes_1698_ = lean_ctor_get(v_writer_1682_, 3);
v_userClosedBody_1699_ = lean_ctor_get_uint8(v_writer_1682_, sizeof(void*)*5);
v_outputData_1700_ = lean_ctor_get(v_writer_1682_, 4);
v_isSharedCheck_1717_ = !lean_is_exclusive(v_writer_1682_);
if (v_isSharedCheck_1717_ == 0)
{
v___x_1702_ = v_writer_1682_;
v_isShared_1703_ = v_isSharedCheck_1717_;
goto v_resetjp_1701_;
}
else
{
lean_inc(v_outputData_1700_);
lean_inc(v_userDataBytes_1698_);
lean_inc(v_userData_1697_);
lean_inc(v_framing_1696_);
lean_inc(v_state_1695_);
lean_dec(v_writer_1682_);
v___x_1702_ = lean_box(0);
v_isShared_1703_ = v_isSharedCheck_1717_;
goto v_resetjp_1701_;
}
v_resetjp_1701_:
{
lean_object* v___x_1704_; lean_object* v___y_1706_; uint8_t v___x_1713_; 
v___x_1704_ = l_Array_append___redArg(v_userData_1697_, v___x_1678_);
v___x_1713_ = lean_nat_dec_lt(v___x_1680_, v___x_1679_);
if (v___x_1713_ == 0)
{
lean_dec_ref(v___x_1678_);
v___y_1706_ = v_userDataBytes_1698_;
goto v___jp_1705_;
}
else
{
size_t v___x_1714_; size_t v___x_1715_; lean_object* v___x_1716_; 
v___x_1714_ = ((size_t)0ULL);
v___x_1715_ = lean_usize_of_nat(v___x_1679_);
v___x_1716_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond_spec__0(v___x_1678_, v___x_1714_, v___x_1715_, v_userDataBytes_1698_);
lean_dec_ref(v___x_1678_);
v___y_1706_ = v___x_1716_;
goto v___jp_1705_;
}
v___jp_1705_:
{
lean_object* v___x_1708_; 
if (v_isShared_1703_ == 0)
{
lean_ctor_set(v___x_1702_, 3, v___y_1706_);
lean_ctor_set(v___x_1702_, 2, v___x_1704_);
v___x_1708_ = v___x_1702_;
goto v_reusejp_1707_;
}
else
{
lean_object* v_reuseFailAlloc_1712_; 
v_reuseFailAlloc_1712_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1712_, 0, v_state_1695_);
lean_ctor_set(v_reuseFailAlloc_1712_, 1, v_framing_1696_);
lean_ctor_set(v_reuseFailAlloc_1712_, 2, v___x_1704_);
lean_ctor_set(v_reuseFailAlloc_1712_, 3, v___y_1706_);
lean_ctor_set(v_reuseFailAlloc_1712_, 4, v_outputData_1700_);
lean_ctor_set_uint8(v_reuseFailAlloc_1712_, sizeof(void*)*5, v_userClosedBody_1699_);
v___x_1708_ = v_reuseFailAlloc_1712_;
goto v_reusejp_1707_;
}
v_reusejp_1707_:
{
lean_object* v___x_1710_; 
if (v_isShared_1694_ == 0)
{
lean_ctor_set(v___x_1693_, 1, v___x_1708_);
v___x_1710_ = v___x_1693_;
goto v_reusejp_1709_;
}
else
{
lean_object* v_reuseFailAlloc_1711_; 
v_reuseFailAlloc_1711_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v_reuseFailAlloc_1711_, 0, v_reader_1683_);
lean_ctor_set(v_reuseFailAlloc_1711_, 1, v___x_1708_);
lean_ctor_set(v_reuseFailAlloc_1711_, 2, v_config_1684_);
lean_ctor_set(v_reuseFailAlloc_1711_, 3, v_request_1685_);
lean_ctor_set(v_reuseFailAlloc_1711_, 4, v_response_1686_);
lean_ctor_set(v_reuseFailAlloc_1711_, 5, v_events_1687_);
lean_ctor_set(v_reuseFailAlloc_1711_, 6, v_error_1688_);
lean_ctor_set(v_reuseFailAlloc_1711_, 7, v_date_1689_);
lean_ctor_set_uint8(v_reuseFailAlloc_1711_, sizeof(void*)*8, v_keepAlive_1690_);
lean_ctor_set_uint8(v_reuseFailAlloc_1711_, sizeof(void*)*8 + 1, v_pullBodyStalled_1691_);
v___x_1710_ = v_reuseFailAlloc_1711_;
goto v_reusejp_1709_;
}
v_reusejp_1709_:
{
v___y_1670_ = v___x_1710_;
goto v___jp_1669_;
}
}
}
}
}
}
else
{
lean_dec_ref(v___x_1678_);
v___y_1670_ = v_machine_1657_;
goto v___jp_1669_;
}
v___jp_1669_:
{
lean_object* v___x_1672_; 
if (v_isShared_1668_ == 0)
{
lean_ctor_set(v___x_1667_, 0, v___y_1670_);
v___x_1672_ = v___x_1667_;
goto v_reusejp_1671_;
}
else
{
lean_object* v_reuseFailAlloc_1675_; 
v_reuseFailAlloc_1675_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1675_, 0, v___y_1670_);
lean_ctor_set(v_reuseFailAlloc_1675_, 1, v_stage_1658_);
lean_ctor_set(v_reuseFailAlloc_1675_, 2, v_timer_1659_);
lean_ctor_set(v_reuseFailAlloc_1675_, 3, v_inputWanted_1660_);
lean_ctor_set(v_reuseFailAlloc_1675_, 4, v_pendingHead_1663_);
lean_ctor_set(v_reuseFailAlloc_1675_, 5, v_dateSecond_1665_);
lean_ctor_set_uint8(v_reuseFailAlloc_1675_, sizeof(void*)*6, v_handlerRunning_1661_);
lean_ctor_set_uint8(v_reuseFailAlloc_1675_, sizeof(void*)*6 + 1, v_responseBody_1662_);
lean_ctor_set_uint8(v_reuseFailAlloc_1675_, sizeof(void*)*6 + 2, v_requestEnded_1664_);
v___x_1672_ = v_reuseFailAlloc_1675_;
goto v_reusejp_1671_;
}
v_reusejp_1671_:
{
lean_object* v___x_1673_; lean_object* v___x_1674_; 
v___x_1673_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1674_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1674_, 0, v___x_1672_);
lean_ctor_set(v___x_1674_, 1, v___x_1673_);
return v___x_1674_;
}
}
}
}
else
{
lean_object* v_machine_1606_; lean_object* v_writer_1607_; lean_object* v_stage_1608_; lean_object* v_timer_1609_; lean_object* v_inputWanted_1610_; uint8_t v_handlerRunning_1611_; lean_object* v_pendingHead_1612_; uint8_t v_requestEnded_1613_; lean_object* v_dateSecond_1614_; lean_object* v___x_1616_; uint8_t v_isShared_1617_; uint8_t v_isSharedCheck_1654_; 
v_machine_1606_ = lean_ctor_get(v_s_1425_, 0);
lean_inc_ref(v_machine_1606_);
v_writer_1607_ = lean_ctor_get(v_machine_1606_, 1);
lean_inc_ref(v_writer_1607_);
v_stage_1608_ = lean_ctor_get(v_s_1425_, 1);
v_timer_1609_ = lean_ctor_get(v_s_1425_, 2);
v_inputWanted_1610_ = lean_ctor_get(v_s_1425_, 3);
v_handlerRunning_1611_ = lean_ctor_get_uint8(v_s_1425_, sizeof(void*)*6);
v_pendingHead_1612_ = lean_ctor_get(v_s_1425_, 4);
v_requestEnded_1613_ = lean_ctor_get_uint8(v_s_1425_, sizeof(void*)*6 + 2);
v_dateSecond_1614_ = lean_ctor_get(v_s_1425_, 5);
v_isSharedCheck_1654_ = !lean_is_exclusive(v_s_1425_);
if (v_isSharedCheck_1654_ == 0)
{
lean_object* v_unused_1655_; 
v_unused_1655_ = lean_ctor_get(v_s_1425_, 0);
lean_dec(v_unused_1655_);
v___x_1616_ = v_s_1425_;
v_isShared_1617_ = v_isSharedCheck_1654_;
goto v_resetjp_1615_;
}
else
{
lean_inc(v_dateSecond_1614_);
lean_inc(v_pendingHead_1612_);
lean_inc(v_inputWanted_1610_);
lean_inc(v_timer_1609_);
lean_inc(v_stage_1608_);
lean_dec(v_s_1425_);
v___x_1616_ = lean_box(0);
v_isShared_1617_ = v_isSharedCheck_1654_;
goto v_resetjp_1615_;
}
v_resetjp_1615_:
{
lean_object* v_reader_1618_; lean_object* v_config_1619_; lean_object* v_request_1620_; lean_object* v_response_1621_; lean_object* v_events_1622_; lean_object* v_error_1623_; lean_object* v_date_1624_; uint8_t v_keepAlive_1625_; uint8_t v_pullBodyStalled_1626_; lean_object* v___x_1628_; uint8_t v_isShared_1629_; uint8_t v_isSharedCheck_1652_; 
v_reader_1618_ = lean_ctor_get(v_machine_1606_, 0);
v_config_1619_ = lean_ctor_get(v_machine_1606_, 2);
v_request_1620_ = lean_ctor_get(v_machine_1606_, 3);
v_response_1621_ = lean_ctor_get(v_machine_1606_, 4);
v_events_1622_ = lean_ctor_get(v_machine_1606_, 5);
v_error_1623_ = lean_ctor_get(v_machine_1606_, 6);
v_date_1624_ = lean_ctor_get(v_machine_1606_, 7);
v_keepAlive_1625_ = lean_ctor_get_uint8(v_machine_1606_, sizeof(void*)*8);
v_pullBodyStalled_1626_ = lean_ctor_get_uint8(v_machine_1606_, sizeof(void*)*8 + 1);
v_isSharedCheck_1652_ = !lean_is_exclusive(v_machine_1606_);
if (v_isSharedCheck_1652_ == 0)
{
lean_object* v_unused_1653_; 
v_unused_1653_ = lean_ctor_get(v_machine_1606_, 1);
lean_dec(v_unused_1653_);
v___x_1628_ = v_machine_1606_;
v_isShared_1629_ = v_isSharedCheck_1652_;
goto v_resetjp_1627_;
}
else
{
lean_inc(v_date_1624_);
lean_inc(v_error_1623_);
lean_inc(v_events_1622_);
lean_inc(v_response_1621_);
lean_inc(v_request_1620_);
lean_inc(v_config_1619_);
lean_inc(v_reader_1618_);
lean_dec(v_machine_1606_);
v___x_1628_ = lean_box(0);
v_isShared_1629_ = v_isSharedCheck_1652_;
goto v_resetjp_1627_;
}
v_resetjp_1627_:
{
lean_object* v_state_1630_; lean_object* v_framing_1631_; lean_object* v_userData_1632_; lean_object* v_userDataBytes_1633_; lean_object* v_outputData_1634_; lean_object* v___x_1636_; uint8_t v_isShared_1637_; uint8_t v_isSharedCheck_1651_; 
v_state_1630_ = lean_ctor_get(v_writer_1607_, 0);
v_framing_1631_ = lean_ctor_get(v_writer_1607_, 1);
v_userData_1632_ = lean_ctor_get(v_writer_1607_, 2);
v_userDataBytes_1633_ = lean_ctor_get(v_writer_1607_, 3);
v_outputData_1634_ = lean_ctor_get(v_writer_1607_, 4);
v_isSharedCheck_1651_ = !lean_is_exclusive(v_writer_1607_);
if (v_isSharedCheck_1651_ == 0)
{
v___x_1636_ = v_writer_1607_;
v_isShared_1637_ = v_isSharedCheck_1651_;
goto v_resetjp_1635_;
}
else
{
lean_inc(v_outputData_1634_);
lean_inc(v_userDataBytes_1633_);
lean_inc(v_userData_1632_);
lean_inc(v_framing_1631_);
lean_inc(v_state_1630_);
lean_dec(v_writer_1607_);
v___x_1636_ = lean_box(0);
v_isShared_1637_ = v_isSharedCheck_1651_;
goto v_resetjp_1635_;
}
v_resetjp_1635_:
{
uint8_t v___x_1638_; lean_object* v___x_1640_; 
v___x_1638_ = 1;
if (v_isShared_1637_ == 0)
{
v___x_1640_ = v___x_1636_;
goto v_reusejp_1639_;
}
else
{
lean_object* v_reuseFailAlloc_1650_; 
v_reuseFailAlloc_1650_ = lean_alloc_ctor(0, 5, 1);
lean_ctor_set(v_reuseFailAlloc_1650_, 0, v_state_1630_);
lean_ctor_set(v_reuseFailAlloc_1650_, 1, v_framing_1631_);
lean_ctor_set(v_reuseFailAlloc_1650_, 2, v_userData_1632_);
lean_ctor_set(v_reuseFailAlloc_1650_, 3, v_userDataBytes_1633_);
lean_ctor_set(v_reuseFailAlloc_1650_, 4, v_outputData_1634_);
v___x_1640_ = v_reuseFailAlloc_1650_;
goto v_reusejp_1639_;
}
v_reusejp_1639_:
{
lean_object* v___x_1642_; 
lean_ctor_set_uint8(v___x_1640_, sizeof(void*)*5, v___x_1638_);
if (v_isShared_1629_ == 0)
{
lean_ctor_set(v___x_1628_, 1, v___x_1640_);
v___x_1642_ = v___x_1628_;
goto v_reusejp_1641_;
}
else
{
lean_object* v_reuseFailAlloc_1649_; 
v_reuseFailAlloc_1649_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v_reuseFailAlloc_1649_, 0, v_reader_1618_);
lean_ctor_set(v_reuseFailAlloc_1649_, 1, v___x_1640_);
lean_ctor_set(v_reuseFailAlloc_1649_, 2, v_config_1619_);
lean_ctor_set(v_reuseFailAlloc_1649_, 3, v_request_1620_);
lean_ctor_set(v_reuseFailAlloc_1649_, 4, v_response_1621_);
lean_ctor_set(v_reuseFailAlloc_1649_, 5, v_events_1622_);
lean_ctor_set(v_reuseFailAlloc_1649_, 6, v_error_1623_);
lean_ctor_set(v_reuseFailAlloc_1649_, 7, v_date_1624_);
lean_ctor_set_uint8(v_reuseFailAlloc_1649_, sizeof(void*)*8, v_keepAlive_1625_);
lean_ctor_set_uint8(v_reuseFailAlloc_1649_, sizeof(void*)*8 + 1, v_pullBodyStalled_1626_);
v___x_1642_ = v_reuseFailAlloc_1649_;
goto v_reusejp_1641_;
}
v_reusejp_1641_:
{
uint8_t v___x_1643_; lean_object* v___x_1645_; 
v___x_1643_ = 0;
if (v_isShared_1617_ == 0)
{
lean_ctor_set(v___x_1616_, 0, v___x_1642_);
v___x_1645_ = v___x_1616_;
goto v_reusejp_1644_;
}
else
{
lean_object* v_reuseFailAlloc_1648_; 
v_reuseFailAlloc_1648_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1648_, 0, v___x_1642_);
lean_ctor_set(v_reuseFailAlloc_1648_, 1, v_stage_1608_);
lean_ctor_set(v_reuseFailAlloc_1648_, 2, v_timer_1609_);
lean_ctor_set(v_reuseFailAlloc_1648_, 3, v_inputWanted_1610_);
lean_ctor_set(v_reuseFailAlloc_1648_, 4, v_pendingHead_1612_);
lean_ctor_set(v_reuseFailAlloc_1648_, 5, v_dateSecond_1614_);
lean_ctor_set_uint8(v_reuseFailAlloc_1648_, sizeof(void*)*6, v_handlerRunning_1611_);
lean_ctor_set_uint8(v_reuseFailAlloc_1648_, sizeof(void*)*6 + 2, v_requestEnded_1613_);
v___x_1645_ = v_reuseFailAlloc_1648_;
goto v_reusejp_1644_;
}
v_reusejp_1644_:
{
lean_object* v___x_1646_; lean_object* v___x_1647_; 
lean_ctor_set_uint8(v___x_1645_, sizeof(void*)*6 + 1, v___x_1643_);
v___x_1646_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_respond___closed__0));
v___x_1647_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1647_, 0, v___x_1645_);
lean_ctor_set(v___x_1647_, 1, v___x_1646_);
return v___x_1647_;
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
lean_object* v_err_1720_; 
v_err_1720_ = lean_ctor_get(v_x_1427_, 0);
lean_inc(v_err_1720_);
lean_dec_ref_known(v_x_1427_, 1);
v_err_1429_ = v_err_1720_;
goto v___jp_1428_;
}
case 7:
{
uint8_t v_wanted_1721_; 
v_wanted_1721_ = lean_ctor_get_uint8(v_x_1427_, 0);
lean_dec_ref_known(v_x_1427_, 0);
if (v_wanted_1721_ == 0)
{
goto v___jp_1436_;
}
else
{
lean_object* v_machine_1722_; lean_object* v_stage_1723_; lean_object* v_timer_1724_; lean_object* v_inputWanted_1725_; uint8_t v_handlerRunning_1726_; uint8_t v_responseBody_1727_; lean_object* v_pendingHead_1728_; uint8_t v_requestEnded_1729_; lean_object* v_dateSecond_1730_; lean_object* v___x_1732_; uint8_t v_isShared_1733_; uint8_t v_isSharedCheck_1805_; 
v_machine_1722_ = lean_ctor_get(v_s_1425_, 0);
v_stage_1723_ = lean_ctor_get(v_s_1425_, 1);
v_timer_1724_ = lean_ctor_get(v_s_1425_, 2);
v_inputWanted_1725_ = lean_ctor_get(v_s_1425_, 3);
v_handlerRunning_1726_ = lean_ctor_get_uint8(v_s_1425_, sizeof(void*)*6);
v_responseBody_1727_ = lean_ctor_get_uint8(v_s_1425_, sizeof(void*)*6 + 1);
v_pendingHead_1728_ = lean_ctor_get(v_s_1425_, 4);
v_requestEnded_1729_ = lean_ctor_get_uint8(v_s_1425_, sizeof(void*)*6 + 2);
v_dateSecond_1730_ = lean_ctor_get(v_s_1425_, 5);
v_isSharedCheck_1805_ = !lean_is_exclusive(v_s_1425_);
if (v_isSharedCheck_1805_ == 0)
{
v___x_1732_ = v_s_1425_;
v_isShared_1733_ = v_isSharedCheck_1805_;
goto v_resetjp_1731_;
}
else
{
lean_inc(v_dateSecond_1730_);
lean_inc(v_pendingHead_1728_);
lean_inc(v_inputWanted_1725_);
lean_inc(v_timer_1724_);
lean_inc(v_stage_1723_);
lean_inc(v_machine_1722_);
lean_dec(v_s_1425_);
v___x_1732_ = lean_box(0);
v_isShared_1733_ = v_isSharedCheck_1805_;
goto v_resetjp_1731_;
}
v_resetjp_1731_:
{
uint8_t v___x_1734_; lean_object* v___x_1735_; lean_object* v_fst_1736_; lean_object* v_snd_1737_; lean_object* v___x_1739_; uint8_t v_isShared_1740_; uint8_t v_isSharedCheck_1804_; 
v___x_1734_ = 0;
v___x_1735_ = l___private_Std_Http_Protocol_H1_0__Std_Http_Protocol_H1_Machine_pullNextChunk(v___x_1734_, v_machine_1722_);
v_fst_1736_ = lean_ctor_get(v___x_1735_, 0);
v_snd_1737_ = lean_ctor_get(v___x_1735_, 1);
v_isSharedCheck_1804_ = !lean_is_exclusive(v___x_1735_);
if (v_isSharedCheck_1804_ == 0)
{
v___x_1739_ = v___x_1735_;
v_isShared_1740_ = v_isSharedCheck_1804_;
goto v_resetjp_1738_;
}
else
{
lean_inc(v_snd_1737_);
lean_inc(v_fst_1736_);
lean_dec(v___x_1735_);
v___x_1739_ = lean_box(0);
v_isShared_1740_ = v_isSharedCheck_1804_;
goto v_resetjp_1738_;
}
v_resetjp_1738_:
{
lean_object* v_reader_1741_; lean_object* v_writer_1742_; lean_object* v_config_1743_; lean_object* v_request_1744_; lean_object* v_response_1745_; lean_object* v_events_1746_; lean_object* v_error_1747_; lean_object* v_date_1748_; uint8_t v_keepAlive_1749_; lean_object* v___x_1751_; uint8_t v_isShared_1752_; uint8_t v_isSharedCheck_1803_; 
v_reader_1741_ = lean_ctor_get(v_fst_1736_, 0);
v_writer_1742_ = lean_ctor_get(v_fst_1736_, 1);
v_config_1743_ = lean_ctor_get(v_fst_1736_, 2);
v_request_1744_ = lean_ctor_get(v_fst_1736_, 3);
v_response_1745_ = lean_ctor_get(v_fst_1736_, 4);
v_events_1746_ = lean_ctor_get(v_fst_1736_, 5);
v_error_1747_ = lean_ctor_get(v_fst_1736_, 6);
v_date_1748_ = lean_ctor_get(v_fst_1736_, 7);
v_keepAlive_1749_ = lean_ctor_get_uint8(v_fst_1736_, sizeof(void*)*8);
v_isSharedCheck_1803_ = !lean_is_exclusive(v_fst_1736_);
if (v_isSharedCheck_1803_ == 0)
{
v___x_1751_ = v_fst_1736_;
v_isShared_1752_ = v_isSharedCheck_1803_;
goto v_resetjp_1750_;
}
else
{
lean_inc(v_date_1748_);
lean_inc(v_error_1747_);
lean_inc(v_events_1746_);
lean_inc(v_response_1745_);
lean_inc(v_request_1744_);
lean_inc(v_config_1743_);
lean_inc(v_writer_1742_);
lean_inc(v_reader_1741_);
lean_dec(v_fst_1736_);
v___x_1751_ = lean_box(0);
v_isShared_1752_ = v_isSharedCheck_1803_;
goto v_resetjp_1750_;
}
v_resetjp_1750_:
{
uint8_t v___y_1754_; uint8_t v___y_1786_; uint8_t v___y_1787_; 
if (!lean_is_scalar(v_snd_1737_))
{
uint8_t v___x_1802_; 
v___x_1802_ = 0;
v___y_1754_ = v___x_1802_;
goto v___jp_1753_;
}
else
{
lean_object* v_state_1789_; 
v_state_1789_ = lean_ctor_get(v_writer_1742_, 0);
switch(lean_obj_tag(v_state_1789_))
{
case 4:
{
uint8_t v___x_1790_; 
v___x_1790_ = 0;
v___y_1754_ = v___x_1790_;
goto v___jp_1753_;
}
case 5:
{
uint8_t v___x_1791_; 
v___x_1791_ = 0;
v___y_1754_ = v___x_1791_;
goto v___jp_1753_;
}
default: 
{
switch(lean_obj_tag(v_state_1789_))
{
case 0:
{
uint8_t v___x_1792_; 
v___x_1792_ = 0;
v___y_1786_ = v_wanted_1721_;
v___y_1787_ = v___x_1792_;
goto v___jp_1785_;
}
case 1:
{
uint8_t v___x_1793_; 
v___x_1793_ = 0;
v___y_1786_ = v_wanted_1721_;
v___y_1787_ = v___x_1793_;
goto v___jp_1785_;
}
default: 
{
lean_object* v_state_1794_; 
v_state_1794_ = lean_ctor_get(v_reader_1741_, 0);
if (lean_obj_tag(v_state_1794_) == 3)
{
lean_object* v_body_1795_; 
v_body_1795_ = lean_ctor_get(v_state_1794_, 0);
if (lean_obj_tag(v_body_1795_) == 0)
{
lean_object* v_remaining_1796_; lean_object* v___x_1797_; uint8_t v___x_1798_; 
v_remaining_1796_ = lean_ctor_get(v_body_1795_, 0);
v___x_1797_ = lean_unsigned_to_nat(0u);
v___x_1798_ = lean_nat_dec_eq(v_remaining_1796_, v___x_1797_);
if (v___x_1798_ == 0)
{
v___y_1786_ = v_wanted_1721_;
v___y_1787_ = v___x_1798_;
goto v___jp_1785_;
}
else
{
uint8_t v___x_1799_; 
v___x_1799_ = 0;
v___y_1754_ = v___x_1799_;
goto v___jp_1753_;
}
}
else
{
uint8_t v___x_1800_; 
v___x_1800_ = 0;
v___y_1786_ = v_wanted_1721_;
v___y_1787_ = v___x_1800_;
goto v___jp_1785_;
}
}
else
{
uint8_t v___x_1801_; 
v___x_1801_ = 0;
v___y_1786_ = v_wanted_1721_;
v___y_1787_ = v___x_1801_;
goto v___jp_1785_;
}
}
}
}
}
}
v___jp_1753_:
{
lean_object* v___x_1756_; 
if (v_isShared_1752_ == 0)
{
v___x_1756_ = v___x_1751_;
goto v_reusejp_1755_;
}
else
{
lean_object* v_reuseFailAlloc_1784_; 
v_reuseFailAlloc_1784_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v_reuseFailAlloc_1784_, 0, v_reader_1741_);
lean_ctor_set(v_reuseFailAlloc_1784_, 1, v_writer_1742_);
lean_ctor_set(v_reuseFailAlloc_1784_, 2, v_config_1743_);
lean_ctor_set(v_reuseFailAlloc_1784_, 3, v_request_1744_);
lean_ctor_set(v_reuseFailAlloc_1784_, 4, v_response_1745_);
lean_ctor_set(v_reuseFailAlloc_1784_, 5, v_events_1746_);
lean_ctor_set(v_reuseFailAlloc_1784_, 6, v_error_1747_);
lean_ctor_set(v_reuseFailAlloc_1784_, 7, v_date_1748_);
lean_ctor_set_uint8(v_reuseFailAlloc_1784_, sizeof(void*)*8, v_keepAlive_1749_);
v___x_1756_ = v_reuseFailAlloc_1784_;
goto v_reusejp_1755_;
}
v_reusejp_1755_:
{
lean_ctor_set_uint8(v___x_1756_, sizeof(void*)*8 + 1, v___y_1754_);
if (!lean_is_scalar(v_snd_1737_))
{
lean_object* v_val_1764_; uint8_t v_final_1765_; uint8_t v_incomplete_1766_; lean_object* v_chunk_1767_; lean_object* v___x_1769_; uint8_t v_isShared_1770_; uint8_t v_isSharedCheck_1783_; 
v_val_1764_ = lean_ctor_get(v_snd_1737_, 0);
lean_inc(v_val_1764_);
lean_dec_ref_known(v_snd_1737_, 1);
v_final_1765_ = lean_ctor_get_uint8(v_val_1764_, sizeof(void*)*1);
v_incomplete_1766_ = lean_ctor_get_uint8(v_val_1764_, sizeof(void*)*1 + 1);
v_chunk_1767_ = lean_ctor_get(v_val_1764_, 0);
v_isSharedCheck_1783_ = !lean_is_exclusive(v_val_1764_);
if (v_isSharedCheck_1783_ == 0)
{
v___x_1769_ = v_val_1764_;
v_isShared_1770_ = v_isSharedCheck_1783_;
goto v_resetjp_1768_;
}
else
{
lean_inc(v_chunk_1767_);
lean_dec(v_val_1764_);
v___x_1769_ = lean_box(0);
v_isShared_1770_ = v_isSharedCheck_1783_;
goto v_resetjp_1768_;
}
v_resetjp_1768_:
{
lean_object* v___x_1772_; 
if (v_isShared_1733_ == 0)
{
lean_ctor_set(v___x_1732_, 0, v___x_1756_);
v___x_1772_ = v___x_1732_;
goto v_reusejp_1771_;
}
else
{
lean_object* v_reuseFailAlloc_1782_; 
v_reuseFailAlloc_1782_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1782_, 0, v___x_1756_);
lean_ctor_set(v_reuseFailAlloc_1782_, 1, v_stage_1723_);
lean_ctor_set(v_reuseFailAlloc_1782_, 2, v_timer_1724_);
lean_ctor_set(v_reuseFailAlloc_1782_, 3, v_inputWanted_1725_);
lean_ctor_set(v_reuseFailAlloc_1782_, 4, v_pendingHead_1728_);
lean_ctor_set(v_reuseFailAlloc_1782_, 5, v_dateSecond_1730_);
lean_ctor_set_uint8(v_reuseFailAlloc_1782_, sizeof(void*)*6, v_handlerRunning_1726_);
lean_ctor_set_uint8(v_reuseFailAlloc_1782_, sizeof(void*)*6 + 1, v_responseBody_1727_);
lean_ctor_set_uint8(v_reuseFailAlloc_1782_, sizeof(void*)*6 + 2, v_requestEnded_1729_);
v___x_1772_ = v_reuseFailAlloc_1782_;
goto v_reusejp_1771_;
}
v_reusejp_1771_:
{
lean_object* v___x_1774_; 
if (v_isShared_1770_ == 0)
{
lean_ctor_set_tag(v___x_1769_, 6);
v___x_1774_ = v___x_1769_;
goto v_reusejp_1773_;
}
else
{
lean_object* v_reuseFailAlloc_1781_; 
v_reuseFailAlloc_1781_ = lean_alloc_ctor(6, 1, 2);
lean_ctor_set(v_reuseFailAlloc_1781_, 0, v_chunk_1767_);
v___x_1774_ = v_reuseFailAlloc_1781_;
goto v_reusejp_1773_;
}
v_reusejp_1773_:
{
lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; lean_object* v___x_1779_; 
lean_ctor_set_uint8(v___x_1774_, sizeof(void*)*1, v_incomplete_1766_);
lean_ctor_set_uint8(v___x_1774_, sizeof(void*)*1 + 1, v_final_1765_);
v___x_1775_ = lean_unsigned_to_nat(1u);
v___x_1776_ = lean_mk_empty_array_with_capacity(v___x_1775_);
v___x_1777_ = lean_array_push(v___x_1776_, v___x_1774_);
if (v_isShared_1740_ == 0)
{
lean_ctor_set(v___x_1739_, 1, v___x_1777_);
lean_ctor_set(v___x_1739_, 0, v___x_1772_);
v___x_1779_ = v___x_1739_;
goto v_reusejp_1778_;
}
else
{
lean_object* v_reuseFailAlloc_1780_; 
v_reuseFailAlloc_1780_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1780_, 0, v___x_1772_);
lean_ctor_set(v_reuseFailAlloc_1780_, 1, v___x_1777_);
v___x_1779_ = v_reuseFailAlloc_1780_;
goto v_reusejp_1778_;
}
v_reusejp_1778_:
{
return v___x_1779_;
}
}
}
}
}
else
{
lean_object* v___x_1758_; 
if (v_isShared_1733_ == 0)
{
lean_ctor_set(v___x_1732_, 0, v___x_1756_);
v___x_1758_ = v___x_1732_;
goto v_reusejp_1757_;
}
else
{
lean_object* v_reuseFailAlloc_1763_; 
v_reuseFailAlloc_1763_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1763_, 0, v___x_1756_);
lean_ctor_set(v_reuseFailAlloc_1763_, 1, v_stage_1723_);
lean_ctor_set(v_reuseFailAlloc_1763_, 2, v_timer_1724_);
lean_ctor_set(v_reuseFailAlloc_1763_, 3, v_inputWanted_1725_);
lean_ctor_set(v_reuseFailAlloc_1763_, 4, v_pendingHead_1728_);
lean_ctor_set(v_reuseFailAlloc_1763_, 5, v_dateSecond_1730_);
lean_ctor_set_uint8(v_reuseFailAlloc_1763_, sizeof(void*)*6, v_handlerRunning_1726_);
lean_ctor_set_uint8(v_reuseFailAlloc_1763_, sizeof(void*)*6 + 1, v_responseBody_1727_);
lean_ctor_set_uint8(v_reuseFailAlloc_1763_, sizeof(void*)*6 + 2, v_requestEnded_1729_);
v___x_1758_ = v_reuseFailAlloc_1763_;
goto v_reusejp_1757_;
}
v_reusejp_1757_:
{
lean_object* v___x_1759_; lean_object* v___x_1761_; 
v___x_1759_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
if (v_isShared_1740_ == 0)
{
lean_ctor_set(v___x_1739_, 1, v___x_1759_);
lean_ctor_set(v___x_1739_, 0, v___x_1758_);
v___x_1761_ = v___x_1739_;
goto v_reusejp_1760_;
}
else
{
lean_object* v_reuseFailAlloc_1762_; 
v_reuseFailAlloc_1762_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1762_, 0, v___x_1758_);
lean_ctor_set(v_reuseFailAlloc_1762_, 1, v___x_1759_);
v___x_1761_ = v_reuseFailAlloc_1762_;
goto v_reusejp_1760_;
}
v_reusejp_1760_:
{
return v___x_1761_;
}
}
}
}
}
v___jp_1785_:
{
lean_object* v_state_1788_; 
v_state_1788_ = lean_ctor_get(v_reader_1741_, 0);
if (lean_obj_tag(v_state_1788_) == 3)
{
v___y_1754_ = v___y_1786_;
goto v___jp_1753_;
}
else
{
v___y_1754_ = v___y_1787_;
goto v___jp_1753_;
}
}
}
}
}
}
}
case 9:
{
uint8_t v_byTimer_1806_; 
v_byTimer_1806_ = lean_ctor_get_uint8(v_x_1427_, 0);
if (v_byTimer_1806_ == 0)
{
uint8_t v_deadline_1807_; 
v_deadline_1807_ = lean_ctor_get_uint8(v_x_1427_, 1);
lean_dec_ref_known(v_x_1427_, 0);
if (v_deadline_1807_ == 0)
{
lean_object* v___x_1808_; lean_object* v___x_1809_; lean_object* v___x_1810_; 
v___x_1808_ = lean_box(55);
v___x_1809_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1810_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_abortWith(v_s_1425_, v___x_1808_, v___x_1809_);
return v___x_1810_;
}
else
{
lean_object* v___x_1811_; 
v___x_1811_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_timeOut(v_s_1425_);
return v___x_1811_;
}
}
else
{
lean_object* v_timer_1812_; 
lean_dec_ref_known(v_x_1427_, 0);
v_timer_1812_ = lean_ctor_get(v_s_1425_, 2);
if (lean_obj_tag(v_timer_1812_) == 0)
{
lean_object* v___x_1813_; lean_object* v___x_1814_; 
v___x_1813_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1814_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_finish(v_s_1425_, v___x_1813_);
return v___x_1814_;
}
else
{
lean_object* v___x_1815_; 
v___x_1815_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_timeOut(v_s_1425_);
return v___x_1815_;
}
}
}
case 10:
{
lean_object* v___x_1816_; lean_object* v___x_1817_; 
v___x_1816_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1817_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_finish(v_s_1425_, v___x_1816_);
return v___x_1817_;
}
default: 
{
lean_dec(v_x_1427_);
goto v___jp_1439_;
}
}
v___jp_1428_:
{
lean_object* v___x_1430_; lean_object* v___x_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; 
v___x_1430_ = lean_box(52);
v___x_1431_ = lean_alloc_ctor(11, 1, 0);
lean_ctor_set(v___x_1431_, 0, v_err_1429_);
v___x_1432_ = lean_unsigned_to_nat(1u);
v___x_1433_ = lean_mk_empty_array_with_capacity(v___x_1432_);
v___x_1434_ = lean_array_push(v___x_1433_, v___x_1431_);
v___x_1435_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_abortWith(v_s_1425_, v___x_1430_, v___x_1434_);
return v___x_1435_;
}
v___jp_1436_:
{
lean_object* v___x_1437_; lean_object* v___x_1438_; 
v___x_1437_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1438_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1438_, 0, v_s_1425_);
lean_ctor_set(v___x_1438_, 1, v___x_1437_);
return v___x_1438_;
}
v___jp_1439_:
{
lean_object* v___x_1440_; lean_object* v___x_1441_; 
v___x_1440_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1441_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1441_, 0, v_s_1425_);
lean_ctor_set(v___x_1441_, 1, v___x_1440_);
return v___x_1441_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_apply___boxed(lean_object* v_cfg_1818_, lean_object* v_s_1819_, lean_object* v_now_1820_, lean_object* v_x_1821_){
_start:
{
lean_object* v_res_1822_; 
v_res_1822_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_apply(v_cfg_1818_, v_s_1819_, v_now_1820_, v_x_1821_);
lean_dec(v_now_1820_);
lean_dec_ref(v_cfg_1818_);
return v_res_1822_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate_spec__0(lean_object* v_x_1823_, lean_object* v_x_1824_){
_start:
{
if (!lean_is_scalar(v_x_1823_))
{
if (!lean_is_scalar(v_x_1824_))
{
lean_object* v_val_1828_; lean_object* v_val_1829_; uint8_t v___x_1830_; 
v_val_1828_ = lean_ctor_get(v_x_1823_, 0);
v_val_1829_ = lean_ctor_get(v_x_1824_, 0);
v___x_1830_ = lean_int_dec_eq(v_val_1828_, v_val_1829_);
return v___x_1830_;
}
else
{
uint8_t v___x_1827_; 
v___x_1827_ = 0;
return v___x_1827_;
}
}
else
{
if (!lean_is_scalar(v_x_1824_))
{
uint8_t v___x_1826_; 
v___x_1826_ = 0;
return v___x_1826_;
}
else
{
uint8_t v___x_1825_; 
v___x_1825_ = 1;
return v___x_1825_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate_spec__0___boxed(lean_object* v_x_1831_, lean_object* v_x_1832_){
_start:
{
uint8_t v_res_1833_; lean_object* v_r_1834_; 
v_res_1833_ = l_instBEqOption_beq___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate_spec__0(v_x_1831_, v_x_1832_);
lean_dec(v_x_1832_);
lean_dec(v_x_1831_);
v_r_1834_ = lean_box(v_res_1833_);
return v_r_1834_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate_spec__2(lean_object* v_a_1835_){
_start:
{
lean_object* v___x_1836_; 
v___x_1836_ = lean_nat_to_int(v_a_1835_);
return v___x_1836_;
}
}
LEAN_EXPORT lean_object* l_Int_cast___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate_spec__3(lean_object* v_a_1837_){
_start:
{
lean_object* v___x_1838_; 
v___x_1838_ = l_Rat_ofInt(v_a_1837_);
return v___x_1838_;
}
}
static lean_object* _init_l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___lam__0___closed__0(void){
_start:
{
lean_object* v___x_1839_; lean_object* v___x_1840_; 
v___x_1839_ = lean_unsigned_to_nat(1000000000u);
v___x_1840_ = lean_nat_to_int(v___x_1839_);
return v___x_1840_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___lam__0(lean_object* v_tz_1841_, lean_object* v___x_1842_, lean_object* v_second_1843_, lean_object* v_nano_1844_, lean_object* v_x_1845_){
_start:
{
lean_object* v_offset_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; lean_object* v___x_1849_; lean_object* v_nanos_1850_; lean_object* v___x_1851_; lean_object* v_nanos_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; 
v_offset_1846_ = lean_ctor_get(v_tz_1841_, 0);
v___x_1847_ = lean_nat_to_int(v___x_1842_);
v___x_1848_ = lean_obj_once(&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___lam__0___closed__0, &l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___lam__0___closed__0_once, _init_l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___lam__0___closed__0);
v___x_1849_ = lean_int_mul(v_second_1843_, v___x_1848_);
v_nanos_1850_ = lean_int_add(v___x_1849_, v_nano_1844_);
lean_dec(v___x_1849_);
v___x_1851_ = lean_int_mul(v_offset_1846_, v___x_1848_);
v_nanos_1852_ = lean_int_add(v___x_1851_, v___x_1847_);
lean_dec(v___x_1847_);
lean_dec(v___x_1851_);
v___x_1853_ = lean_int_add(v_nanos_1850_, v_nanos_1852_);
lean_dec(v_nanos_1852_);
lean_dec(v_nanos_1850_);
v___x_1854_ = l_Std_Time_Duration_ofNanoseconds(v___x_1853_);
lean_dec(v___x_1853_);
v___x_1855_ = l_Std_Time_PlainDateTime_ofWallTime(v___x_1854_);
return v___x_1855_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___lam__0___boxed(lean_object* v_tz_1856_, lean_object* v___x_1857_, lean_object* v_second_1858_, lean_object* v_nano_1859_, lean_object* v_x_1860_){
_start:
{
lean_object* v_res_1861_; 
v_res_1861_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___lam__0(v_tz_1856_, v___x_1857_, v_second_1858_, v_nano_1859_, v_x_1860_);
lean_dec(v_nano_1859_);
lean_dec(v_second_1858_);
lean_dec_ref(v_tz_1856_);
return v_res_1861_;
}
}
static lean_object* _init_l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__0(void){
_start:
{
lean_object* v___x_1862_; lean_object* v___x_1863_; 
v___x_1862_ = lean_unsigned_to_nat(0u);
v___x_1863_ = lean_nat_to_int(v___x_1862_);
return v___x_1863_;
}
}
static lean_object* _init_l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__3(void){
_start:
{
lean_object* v___x_1867_; lean_object* v___x_1868_; lean_object* v___x_1869_; 
v___x_1867_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__2));
v___x_1868_ = lean_obj_once(&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__0, &l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__0_once, _init_l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__0);
v___x_1869_ = l_Std_Time_TimeZone_ZoneRules_fixedOffsetZone(v___x_1868_, v___x_1867_, v___x_1867_);
return v___x_1869_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate(lean_object* v_cfg_1870_, lean_object* v_s_1871_, lean_object* v_wall_1872_){
_start:
{
if (!lean_is_scalar(v_wall_1872_))
{
uint8_t v_generateDate_1873_; 
v_generateDate_1873_ = lean_ctor_get_uint8(v_cfg_1870_, sizeof(void*)*28 + 1);
if (v_generateDate_1873_ == 0)
{
lean_dec_ref_known(v_wall_1872_, 1);
return v_s_1871_;
}
else
{
lean_object* v_val_1874_; lean_object* v___x_1876_; uint8_t v_isShared_1877_; uint8_t v_isSharedCheck_1932_; 
v_val_1874_ = lean_ctor_get(v_wall_1872_, 0);
v_isSharedCheck_1932_ = !lean_is_exclusive(v_wall_1872_);
if (v_isSharedCheck_1932_ == 0)
{
v___x_1876_ = v_wall_1872_;
v_isShared_1877_ = v_isSharedCheck_1932_;
goto v_resetjp_1875_;
}
else
{
lean_inc(v_val_1874_);
lean_dec(v_wall_1872_);
v___x_1876_ = lean_box(0);
v_isShared_1877_ = v_isSharedCheck_1932_;
goto v_resetjp_1875_;
}
v_resetjp_1875_:
{
lean_object* v_second_1878_; lean_object* v_nano_1879_; lean_object* v_machine_1880_; lean_object* v_stage_1881_; lean_object* v_timer_1882_; lean_object* v_inputWanted_1883_; uint8_t v_handlerRunning_1884_; uint8_t v_responseBody_1885_; lean_object* v_pendingHead_1886_; uint8_t v_requestEnded_1887_; lean_object* v_dateSecond_1888_; lean_object* v___x_1890_; 
v_second_1878_ = lean_ctor_get(v_val_1874_, 0);
v_nano_1879_ = lean_ctor_get(v_val_1874_, 1);
v_machine_1880_ = lean_ctor_get(v_s_1871_, 0);
lean_inc_ref(v_machine_1880_);
v_stage_1881_ = lean_ctor_get(v_s_1871_, 1);
v_timer_1882_ = lean_ctor_get(v_s_1871_, 2);
v_inputWanted_1883_ = lean_ctor_get(v_s_1871_, 3);
v_handlerRunning_1884_ = lean_ctor_get_uint8(v_s_1871_, sizeof(void*)*6);
v_responseBody_1885_ = lean_ctor_get_uint8(v_s_1871_, sizeof(void*)*6 + 1);
v_pendingHead_1886_ = lean_ctor_get(v_s_1871_, 4);
v_requestEnded_1887_ = lean_ctor_get_uint8(v_s_1871_, sizeof(void*)*6 + 2);
v_dateSecond_1888_ = lean_ctor_get(v_s_1871_, 5);
lean_inc(v_second_1878_);
if (v_isShared_1877_ == 0)
{
lean_ctor_set(v___x_1876_, 0, v_second_1878_);
v___x_1890_ = v___x_1876_;
goto v_reusejp_1889_;
}
else
{
lean_object* v_reuseFailAlloc_1931_; 
v_reuseFailAlloc_1931_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1931_, 0, v_second_1878_);
v___x_1890_ = v_reuseFailAlloc_1931_;
goto v_reusejp_1889_;
}
v_reusejp_1889_:
{
uint8_t v___x_1891_; 
v___x_1891_ = l_instBEqOption_beq___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate_spec__0(v_dateSecond_1888_, v___x_1890_);
if (v___x_1891_ == 0)
{
lean_object* v___x_1893_; uint8_t v_isShared_1894_; uint8_t v_isSharedCheck_1924_; 
lean_inc(v_pendingHead_1886_);
lean_inc(v_inputWanted_1883_);
lean_inc(v_timer_1882_);
lean_inc(v_stage_1881_);
v_isSharedCheck_1924_ = !lean_is_exclusive(v_s_1871_);
if (v_isSharedCheck_1924_ == 0)
{
lean_object* v_unused_1925_; lean_object* v_unused_1926_; lean_object* v_unused_1927_; lean_object* v_unused_1928_; lean_object* v_unused_1929_; lean_object* v_unused_1930_; 
v_unused_1925_ = lean_ctor_get(v_s_1871_, 5);
lean_dec(v_unused_1925_);
v_unused_1926_ = lean_ctor_get(v_s_1871_, 4);
lean_dec(v_unused_1926_);
v_unused_1927_ = lean_ctor_get(v_s_1871_, 3);
lean_dec(v_unused_1927_);
v_unused_1928_ = lean_ctor_get(v_s_1871_, 2);
lean_dec(v_unused_1928_);
v_unused_1929_ = lean_ctor_get(v_s_1871_, 1);
lean_dec(v_unused_1929_);
v_unused_1930_ = lean_ctor_get(v_s_1871_, 0);
lean_dec(v_unused_1930_);
v___x_1893_ = v_s_1871_;
v_isShared_1894_ = v_isSharedCheck_1924_;
goto v_resetjp_1892_;
}
else
{
lean_dec(v_s_1871_);
v___x_1893_ = lean_box(0);
v_isShared_1894_ = v_isSharedCheck_1924_;
goto v_resetjp_1892_;
}
v_resetjp_1892_:
{
lean_object* v___x_1895_; lean_object* v___x_1896_; lean_object* v_reader_1897_; lean_object* v_writer_1898_; lean_object* v_config_1899_; lean_object* v_request_1900_; lean_object* v_response_1901_; lean_object* v_events_1902_; lean_object* v_error_1903_; uint8_t v_keepAlive_1904_; uint8_t v_pullBodyStalled_1905_; lean_object* v___x_1907_; uint8_t v_isShared_1908_; uint8_t v_isSharedCheck_1922_; 
v___x_1895_ = lean_unsigned_to_nat(0u);
v___x_1896_ = lean_obj_once(&l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__3, &l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__3_once, _init_l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___closed__3);
v_reader_1897_ = lean_ctor_get(v_machine_1880_, 0);
v_writer_1898_ = lean_ctor_get(v_machine_1880_, 1);
v_config_1899_ = lean_ctor_get(v_machine_1880_, 2);
v_request_1900_ = lean_ctor_get(v_machine_1880_, 3);
v_response_1901_ = lean_ctor_get(v_machine_1880_, 4);
v_events_1902_ = lean_ctor_get(v_machine_1880_, 5);
v_error_1903_ = lean_ctor_get(v_machine_1880_, 6);
v_keepAlive_1904_ = lean_ctor_get_uint8(v_machine_1880_, sizeof(void*)*8);
v_pullBodyStalled_1905_ = lean_ctor_get_uint8(v_machine_1880_, sizeof(void*)*8 + 1);
v_isSharedCheck_1922_ = !lean_is_exclusive(v_machine_1880_);
if (v_isSharedCheck_1922_ == 0)
{
lean_object* v_unused_1923_; 
v_unused_1923_ = lean_ctor_get(v_machine_1880_, 7);
lean_dec(v_unused_1923_);
v___x_1907_ = v_machine_1880_;
v_isShared_1908_ = v_isSharedCheck_1922_;
goto v_resetjp_1906_;
}
else
{
lean_inc(v_error_1903_);
lean_inc(v_events_1902_);
lean_inc(v_response_1901_);
lean_inc(v_request_1900_);
lean_inc(v_config_1899_);
lean_inc(v_writer_1898_);
lean_inc(v_reader_1897_);
lean_dec(v_machine_1880_);
v___x_1907_ = lean_box(0);
v_isShared_1908_ = v_isSharedCheck_1922_;
goto v_resetjp_1906_;
}
v_resetjp_1906_:
{
lean_object* v_tz_1909_; lean_object* v___f_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v_date_1914_; lean_object* v___x_1915_; lean_object* v___x_1917_; 
v_tz_1909_ = l_Std_Time_TimeZone_ZoneRules_timezoneAt(v___x_1896_, v_val_1874_);
lean_inc(v_nano_1879_);
lean_inc(v_second_1878_);
lean_inc_ref(v_tz_1909_);
v___f_1910_ = lean_alloc_closure((void*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___lam__0___boxed), 5, 4);
lean_closure_set(v___f_1910_, 0, v_tz_1909_);
lean_closure_set(v___f_1910_, 1, v___x_1895_);
lean_closure_set(v___f_1910_, 2, v_second_1878_);
lean_closure_set(v___f_1910_, 3, v_nano_1879_);
v___x_1911_ = lean_mk_thunk(v___f_1910_);
v___x_1912_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1912_, 0, v___x_1911_);
lean_ctor_set(v___x_1912_, 1, v_val_1874_);
lean_ctor_set(v___x_1912_, 2, v___x_1896_);
lean_ctor_set(v___x_1912_, 3, v_tz_1909_);
v___x_1913_ = l_Std_Time_DateTime_toHTTPDateString(v___x_1912_);
v_date_1914_ = l_Std_Http_Header_Value_ofString_x21(v___x_1913_);
v___x_1915_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1915_, 0, v_date_1914_);
if (v_isShared_1908_ == 0)
{
lean_ctor_set(v___x_1907_, 7, v___x_1915_);
v___x_1917_ = v___x_1907_;
goto v_reusejp_1916_;
}
else
{
lean_object* v_reuseFailAlloc_1921_; 
v_reuseFailAlloc_1921_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v_reuseFailAlloc_1921_, 0, v_reader_1897_);
lean_ctor_set(v_reuseFailAlloc_1921_, 1, v_writer_1898_);
lean_ctor_set(v_reuseFailAlloc_1921_, 2, v_config_1899_);
lean_ctor_set(v_reuseFailAlloc_1921_, 3, v_request_1900_);
lean_ctor_set(v_reuseFailAlloc_1921_, 4, v_response_1901_);
lean_ctor_set(v_reuseFailAlloc_1921_, 5, v_events_1902_);
lean_ctor_set(v_reuseFailAlloc_1921_, 6, v_error_1903_);
lean_ctor_set(v_reuseFailAlloc_1921_, 7, v___x_1915_);
lean_ctor_set_uint8(v_reuseFailAlloc_1921_, sizeof(void*)*8, v_keepAlive_1904_);
lean_ctor_set_uint8(v_reuseFailAlloc_1921_, sizeof(void*)*8 + 1, v_pullBodyStalled_1905_);
v___x_1917_ = v_reuseFailAlloc_1921_;
goto v_reusejp_1916_;
}
v_reusejp_1916_:
{
lean_object* v___x_1919_; 
if (v_isShared_1894_ == 0)
{
lean_ctor_set(v___x_1893_, 5, v___x_1890_);
lean_ctor_set(v___x_1893_, 0, v___x_1917_);
v___x_1919_ = v___x_1893_;
goto v_reusejp_1918_;
}
else
{
lean_object* v_reuseFailAlloc_1920_; 
v_reuseFailAlloc_1920_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1920_, 0, v___x_1917_);
lean_ctor_set(v_reuseFailAlloc_1920_, 1, v_stage_1881_);
lean_ctor_set(v_reuseFailAlloc_1920_, 2, v_timer_1882_);
lean_ctor_set(v_reuseFailAlloc_1920_, 3, v_inputWanted_1883_);
lean_ctor_set(v_reuseFailAlloc_1920_, 4, v_pendingHead_1886_);
lean_ctor_set(v_reuseFailAlloc_1920_, 5, v___x_1890_);
lean_ctor_set_uint8(v_reuseFailAlloc_1920_, sizeof(void*)*6, v_handlerRunning_1884_);
lean_ctor_set_uint8(v_reuseFailAlloc_1920_, sizeof(void*)*6 + 1, v_responseBody_1885_);
lean_ctor_set_uint8(v_reuseFailAlloc_1920_, sizeof(void*)*6 + 2, v_requestEnded_1887_);
v___x_1919_ = v_reuseFailAlloc_1920_;
goto v_reusejp_1918_;
}
v_reusejp_1918_:
{
return v___x_1919_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_1890_);
lean_dec_ref(v_machine_1880_);
lean_dec(v_val_1874_);
return v_s_1871_;
}
}
}
}
}
else
{
return v_s_1871_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate___boxed(lean_object* v_cfg_1933_, lean_object* v_s_1934_, lean_object* v_wall_1935_){
_start:
{
lean_object* v_res_1936_; 
v_res_1936_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate(v_cfg_1933_, v_s_1934_, v_wall_1935_);
lean_dec_ref(v_cfg_1933_);
return v_res_1936_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate_spec__1(lean_object* v_a_1937_){
_start:
{
lean_object* v___x_1938_; lean_object* v___x_1939_; 
v___x_1938_ = lean_nat_to_int(v_a_1937_);
v___x_1939_ = l_Rat_ofInt(v___x_1938_);
return v___x_1939_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_step(lean_object* v_cfg_1940_, lean_object* v_s_1941_, lean_object* v_now_1942_, lean_object* v_input_1943_, lean_object* v_wall_1944_){
_start:
{
lean_object* v_s_1945_; lean_object* v_stage_1952_; 
v_s_1945_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_refreshDate(v_cfg_1940_, v_s_1941_, v_wall_1944_);
v_stage_1952_ = lean_ctor_get(v_s_1945_, 1);
switch(lean_obj_tag(v_stage_1952_))
{
case 0:
{
lean_object* v___x_1953_; 
lean_dec(v_input_1943_);
v___x_1953_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass(v_s_1945_);
return v___x_1953_;
}
case 1:
{
if (lean_obj_tag(v_input_1943_) == 2)
{
uint8_t v_ok_1954_; 
v_ok_1954_ = lean_ctor_get_uint8(v_input_1943_, 0);
lean_dec_ref_known(v_input_1943_, 0);
if (v_ok_1954_ == 0)
{
lean_object* v___x_1955_; lean_object* v___x_1956_; 
v___x_1955_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1956_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_finish(v_s_1945_, v___x_1955_);
return v___x_1956_;
}
else
{
lean_object* v_events_1957_; lean_object* v___x_1958_; lean_object* v___x_1959_; 
v_events_1957_ = lean_ctor_get(v_stage_1952_, 0);
lean_inc(v_events_1957_);
v___x_1958_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1959_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents(v_cfg_1940_, v_now_1942_, v_s_1945_, v___x_1958_, v_events_1957_);
return v___x_1959_;
}
}
else
{
lean_dec(v_input_1943_);
goto v___jp_1949_;
}
}
case 2:
{
lean_object* v_machine_1960_; lean_object* v_timer_1961_; lean_object* v_inputWanted_1962_; uint8_t v_handlerRunning_1963_; uint8_t v_responseBody_1964_; lean_object* v_pendingHead_1965_; uint8_t v_requestEnded_1966_; lean_object* v_dateSecond_1967_; lean_object* v_events_1968_; lean_object* v___y_1970_; 
v_machine_1960_ = lean_ctor_get(v_s_1945_, 0);
v_timer_1961_ = lean_ctor_get(v_s_1945_, 2);
v_inputWanted_1962_ = lean_ctor_get(v_s_1945_, 3);
v_handlerRunning_1963_ = lean_ctor_get_uint8(v_s_1945_, sizeof(void*)*6);
v_responseBody_1964_ = lean_ctor_get_uint8(v_s_1945_, sizeof(void*)*6 + 1);
v_pendingHead_1965_ = lean_ctor_get(v_s_1945_, 4);
v_requestEnded_1966_ = lean_ctor_get_uint8(v_s_1945_, sizeof(void*)*6 + 2);
v_dateSecond_1967_ = lean_ctor_get(v_s_1945_, 5);
v_events_1968_ = lean_ctor_get(v_stage_1952_, 0);
if (lean_obj_tag(v_input_1943_) == 8)
{
lean_object* v___x_1974_; uint8_t v_isShared_1975_; uint8_t v_isSharedCheck_1990_; 
lean_inc(v_events_1968_);
lean_inc(v_dateSecond_1967_);
lean_inc(v_pendingHead_1965_);
lean_inc(v_inputWanted_1962_);
lean_inc(v_timer_1961_);
lean_inc_ref(v_stage_1952_);
lean_inc_ref(v_machine_1960_);
v_isSharedCheck_1990_ = !lean_is_exclusive(v_s_1945_);
if (v_isSharedCheck_1990_ == 0)
{
lean_object* v_unused_1991_; lean_object* v_unused_1992_; lean_object* v_unused_1993_; lean_object* v_unused_1994_; lean_object* v_unused_1995_; lean_object* v_unused_1996_; 
v_unused_1991_ = lean_ctor_get(v_s_1945_, 5);
lean_dec(v_unused_1991_);
v_unused_1992_ = lean_ctor_get(v_s_1945_, 4);
lean_dec(v_unused_1992_);
v_unused_1993_ = lean_ctor_get(v_s_1945_, 3);
lean_dec(v_unused_1993_);
v_unused_1994_ = lean_ctor_get(v_s_1945_, 2);
lean_dec(v_unused_1994_);
v_unused_1995_ = lean_ctor_get(v_s_1945_, 1);
lean_dec(v_unused_1995_);
v_unused_1996_ = lean_ctor_get(v_s_1945_, 0);
lean_dec(v_unused_1996_);
v___x_1974_ = v_s_1945_;
v_isShared_1975_ = v_isSharedCheck_1990_;
goto v_resetjp_1973_;
}
else
{
lean_dec(v_s_1945_);
v___x_1974_ = lean_box(0);
v_isShared_1975_ = v_isSharedCheck_1990_;
goto v_resetjp_1973_;
}
v_resetjp_1973_:
{
uint8_t v_accept_1976_; lean_object* v___y_1978_; 
v_accept_1976_ = lean_ctor_get_uint8(v_input_1943_, 0);
lean_dec_ref_known(v_input_1943_, 0);
if (v_accept_1976_ == 0)
{
lean_object* v___x_1988_; 
v___x_1988_ = lean_box(40);
v___y_1978_ = v___x_1988_;
goto v___jp_1977_;
}
else
{
lean_object* v___x_1989_; 
v___x_1989_ = lean_box(0);
v___y_1978_ = v___x_1989_;
goto v___jp_1977_;
}
v___jp_1977_:
{
uint8_t v___x_1979_; lean_object* v___x_1980_; 
v___x_1979_ = 0;
lean_inc(v___y_1978_);
v___x_1980_ = l_Std_Http_Protocol_H1_Machine_canContinue(v___x_1979_, v_machine_1960_, v___y_1978_);
if (v_accept_1976_ == 0)
{
lean_object* v___x_1981_; lean_object* v___x_1983_; 
lean_dec(v_pendingHead_1965_);
v___x_1981_ = lean_box(0);
if (v_isShared_1975_ == 0)
{
lean_ctor_set(v___x_1974_, 4, v___x_1981_);
lean_ctor_set(v___x_1974_, 0, v___x_1980_);
v___x_1983_ = v___x_1974_;
goto v_reusejp_1982_;
}
else
{
lean_object* v_reuseFailAlloc_1984_; 
v_reuseFailAlloc_1984_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1984_, 0, v___x_1980_);
lean_ctor_set(v_reuseFailAlloc_1984_, 1, v_stage_1952_);
lean_ctor_set(v_reuseFailAlloc_1984_, 2, v_timer_1961_);
lean_ctor_set(v_reuseFailAlloc_1984_, 3, v_inputWanted_1962_);
lean_ctor_set(v_reuseFailAlloc_1984_, 4, v___x_1981_);
lean_ctor_set(v_reuseFailAlloc_1984_, 5, v_dateSecond_1967_);
lean_ctor_set_uint8(v_reuseFailAlloc_1984_, sizeof(void*)*6, v_handlerRunning_1963_);
lean_ctor_set_uint8(v_reuseFailAlloc_1984_, sizeof(void*)*6 + 1, v_responseBody_1964_);
lean_ctor_set_uint8(v_reuseFailAlloc_1984_, sizeof(void*)*6 + 2, v_requestEnded_1966_);
v___x_1983_ = v_reuseFailAlloc_1984_;
goto v_reusejp_1982_;
}
v_reusejp_1982_:
{
v___y_1970_ = v___x_1983_;
goto v___jp_1969_;
}
}
else
{
lean_object* v_s_1986_; 
if (v_isShared_1975_ == 0)
{
lean_ctor_set(v___x_1974_, 0, v___x_1980_);
v_s_1986_ = v___x_1974_;
goto v_reusejp_1985_;
}
else
{
lean_object* v_reuseFailAlloc_1987_; 
v_reuseFailAlloc_1987_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_1987_, 0, v___x_1980_);
lean_ctor_set(v_reuseFailAlloc_1987_, 1, v_stage_1952_);
lean_ctor_set(v_reuseFailAlloc_1987_, 2, v_timer_1961_);
lean_ctor_set(v_reuseFailAlloc_1987_, 3, v_inputWanted_1962_);
lean_ctor_set(v_reuseFailAlloc_1987_, 4, v_pendingHead_1965_);
lean_ctor_set(v_reuseFailAlloc_1987_, 5, v_dateSecond_1967_);
lean_ctor_set_uint8(v_reuseFailAlloc_1987_, sizeof(void*)*6, v_handlerRunning_1963_);
lean_ctor_set_uint8(v_reuseFailAlloc_1987_, sizeof(void*)*6 + 1, v_responseBody_1964_);
lean_ctor_set_uint8(v_reuseFailAlloc_1987_, sizeof(void*)*6 + 2, v_requestEnded_1966_);
v_s_1986_ = v_reuseFailAlloc_1987_;
goto v_reusejp_1985_;
}
v_reusejp_1985_:
{
v___y_1970_ = v_s_1986_;
goto v___jp_1969_;
}
}
}
}
}
else
{
lean_dec(v_input_1943_);
goto v___jp_1949_;
}
v___jp_1969_:
{
lean_object* v___x_1971_; lean_object* v___x_1972_; 
v___x_1971_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1972_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_processEvents(v_cfg_1940_, v_now_1942_, v___y_1970_, v___x_1971_, v_events_1968_);
return v___x_1972_;
}
}
case 3:
{
lean_object* v_machine_1997_; lean_object* v_timer_1998_; uint8_t v_handlerRunning_1999_; uint8_t v_responseBody_2000_; lean_object* v_pendingHead_2001_; uint8_t v_requestEnded_2002_; lean_object* v_dateSecond_2003_; lean_object* v___x_2005_; uint8_t v_isShared_2006_; uint8_t v_isSharedCheck_2026_; 
lean_inc(v_stage_1952_);
v_machine_1997_ = lean_ctor_get(v_s_1945_, 0);
v_timer_1998_ = lean_ctor_get(v_s_1945_, 2);
v_handlerRunning_1999_ = lean_ctor_get_uint8(v_s_1945_, sizeof(void*)*6);
v_responseBody_2000_ = lean_ctor_get_uint8(v_s_1945_, sizeof(void*)*6 + 1);
v_pendingHead_2001_ = lean_ctor_get(v_s_1945_, 4);
v_requestEnded_2002_ = lean_ctor_get_uint8(v_s_1945_, sizeof(void*)*6 + 2);
v_dateSecond_2003_ = lean_ctor_get(v_s_1945_, 5);
v_isSharedCheck_2026_ = !lean_is_exclusive(v_s_1945_);
if (v_isSharedCheck_2026_ == 0)
{
lean_object* v_unused_2027_; lean_object* v_unused_2028_; 
v_unused_2027_ = lean_ctor_get(v_s_1945_, 3);
lean_dec(v_unused_2027_);
v_unused_2028_ = lean_ctor_get(v_s_1945_, 1);
lean_dec(v_unused_2028_);
v___x_2005_ = v_s_1945_;
v_isShared_2006_ = v_isSharedCheck_2026_;
goto v_resetjp_2004_;
}
else
{
lean_inc(v_dateSecond_2003_);
lean_inc(v_pendingHead_2001_);
lean_inc(v_timer_1998_);
lean_inc(v_machine_1997_);
lean_dec(v_s_1945_);
v___x_2005_ = lean_box(0);
v_isShared_2006_ = v_isSharedCheck_2026_;
goto v_resetjp_2004_;
}
v_resetjp_2004_:
{
lean_object* v___x_2007_; lean_object* v___x_2009_; 
v___x_2007_ = lean_box(0);
if (v_isShared_2006_ == 0)
{
lean_ctor_set(v___x_2005_, 3, v___x_2007_);
v___x_2009_ = v___x_2005_;
goto v_reusejp_2008_;
}
else
{
lean_object* v_reuseFailAlloc_2025_; 
v_reuseFailAlloc_2025_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v_reuseFailAlloc_2025_, 0, v_machine_1997_);
lean_ctor_set(v_reuseFailAlloc_2025_, 1, v_stage_1952_);
lean_ctor_set(v_reuseFailAlloc_2025_, 2, v_timer_1998_);
lean_ctor_set(v_reuseFailAlloc_2025_, 3, v___x_2007_);
lean_ctor_set(v_reuseFailAlloc_2025_, 4, v_pendingHead_2001_);
lean_ctor_set(v_reuseFailAlloc_2025_, 5, v_dateSecond_2003_);
lean_ctor_set_uint8(v_reuseFailAlloc_2025_, sizeof(void*)*6, v_handlerRunning_1999_);
lean_ctor_set_uint8(v_reuseFailAlloc_2025_, sizeof(void*)*6 + 1, v_responseBody_2000_);
lean_ctor_set_uint8(v_reuseFailAlloc_2025_, sizeof(void*)*6 + 2, v_requestEnded_2002_);
v___x_2009_ = v_reuseFailAlloc_2025_;
goto v_reusejp_2008_;
}
v_reusejp_2008_:
{
lean_object* v___x_2010_; lean_object* v_fst_2011_; lean_object* v_stage_2012_; 
v___x_2010_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_apply(v_cfg_1940_, v___x_2009_, v_now_1942_, v_input_1943_);
v_fst_2011_ = lean_ctor_get(v___x_2010_, 0);
v_stage_2012_ = lean_ctor_get(v_fst_2011_, 1);
if (lean_obj_tag(v_stage_2012_) == 4)
{
return v___x_2010_;
}
else
{
lean_object* v_snd_2013_; lean_object* v___x_2014_; lean_object* v_fst_2015_; lean_object* v_snd_2016_; lean_object* v___x_2018_; uint8_t v_isShared_2019_; uint8_t v_isSharedCheck_2024_; 
lean_inc(v_fst_2011_);
v_snd_2013_ = lean_ctor_get(v___x_2010_, 1);
lean_inc(v_snd_2013_);
lean_dec_ref(v___x_2010_);
v___x_2014_ = l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass(v_fst_2011_);
v_fst_2015_ = lean_ctor_get(v___x_2014_, 0);
v_snd_2016_ = lean_ctor_get(v___x_2014_, 1);
v_isSharedCheck_2024_ = !lean_is_exclusive(v___x_2014_);
if (v_isSharedCheck_2024_ == 0)
{
v___x_2018_ = v___x_2014_;
v_isShared_2019_ = v_isSharedCheck_2024_;
goto v_resetjp_2017_;
}
else
{
lean_inc(v_snd_2016_);
lean_inc(v_fst_2015_);
lean_dec(v___x_2014_);
v___x_2018_ = lean_box(0);
v_isShared_2019_ = v_isSharedCheck_2024_;
goto v_resetjp_2017_;
}
v_resetjp_2017_:
{
lean_object* v___x_2020_; lean_object* v___x_2022_; 
v___x_2020_ = l_Array_append___redArg(v_snd_2013_, v_snd_2016_);
lean_dec(v_snd_2016_);
if (v_isShared_2019_ == 0)
{
lean_ctor_set(v___x_2018_, 1, v___x_2020_);
v___x_2022_ = v___x_2018_;
goto v_reusejp_2021_;
}
else
{
lean_object* v_reuseFailAlloc_2023_; 
v_reuseFailAlloc_2023_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2023_, 0, v_fst_2015_);
lean_ctor_set(v_reuseFailAlloc_2023_, 1, v___x_2020_);
v___x_2022_ = v_reuseFailAlloc_2023_;
goto v_reusejp_2021_;
}
v_reusejp_2021_:
{
return v___x_2022_;
}
}
}
}
}
}
case 4:
{
if (lean_obj_tag(v_input_1943_) == 2)
{
lean_object* v_machine_2029_; lean_object* v_timer_2030_; lean_object* v_inputWanted_2031_; uint8_t v_handlerRunning_2032_; uint8_t v_responseBody_2033_; lean_object* v_pendingHead_2034_; uint8_t v_requestEnded_2035_; lean_object* v_dateSecond_2036_; uint8_t v_ok_2037_; lean_object* v___x_2039_; uint8_t v_isShared_2040_; uint8_t v_isSharedCheck_2053_; 
v_machine_2029_ = lean_ctor_get(v_s_1945_, 0);
v_timer_2030_ = lean_ctor_get(v_s_1945_, 2);
v_inputWanted_2031_ = lean_ctor_get(v_s_1945_, 3);
v_handlerRunning_2032_ = lean_ctor_get_uint8(v_s_1945_, sizeof(void*)*6);
v_responseBody_2033_ = lean_ctor_get_uint8(v_s_1945_, sizeof(void*)*6 + 1);
v_pendingHead_2034_ = lean_ctor_get(v_s_1945_, 4);
v_requestEnded_2035_ = lean_ctor_get_uint8(v_s_1945_, sizeof(void*)*6 + 2);
v_dateSecond_2036_ = lean_ctor_get(v_s_1945_, 5);
v_ok_2037_ = lean_ctor_get_uint8(v_input_1943_, 0);
v_isSharedCheck_2053_ = !lean_is_exclusive(v_input_1943_);
if (v_isSharedCheck_2053_ == 0)
{
v___x_2039_ = v_input_1943_;
v_isShared_2040_ = v_isSharedCheck_2053_;
goto v_resetjp_2038_;
}
else
{
lean_dec(v_input_1943_);
v___x_2039_ = lean_box(0);
v_isShared_2040_ = v_isSharedCheck_2053_;
goto v_resetjp_2038_;
}
v_resetjp_2038_:
{
lean_object* v___x_2041_; lean_object* v___x_2042_; uint8_t v___y_2044_; 
v___x_2041_ = lean_box(5);
lean_inc(v_dateSecond_2036_);
lean_inc(v_pendingHead_2034_);
lean_inc(v_inputWanted_2031_);
lean_inc(v_timer_2030_);
lean_inc_ref(v_machine_2029_);
v___x_2042_ = lean_alloc_ctor(0, 6, 3);
lean_ctor_set(v___x_2042_, 0, v_machine_2029_);
lean_ctor_set(v___x_2042_, 1, v___x_2041_);
lean_ctor_set(v___x_2042_, 2, v_timer_2030_);
lean_ctor_set(v___x_2042_, 3, v_inputWanted_2031_);
lean_ctor_set(v___x_2042_, 4, v_pendingHead_2034_);
lean_ctor_set(v___x_2042_, 5, v_dateSecond_2036_);
lean_ctor_set_uint8(v___x_2042_, sizeof(void*)*6, v_handlerRunning_2032_);
lean_ctor_set_uint8(v___x_2042_, sizeof(void*)*6 + 1, v_responseBody_2033_);
lean_ctor_set_uint8(v___x_2042_, sizeof(void*)*6 + 2, v_requestEnded_2035_);
if (v_ok_2037_ == 0)
{
lean_dec_ref(v_s_1945_);
v___y_2044_ = v_ok_2037_;
goto v___jp_2043_;
}
else
{
uint8_t v___x_2052_; 
v___x_2052_ = l_Std_Http_Server_Driver_peerMayStillSend(v_s_1945_);
lean_dec_ref(v_s_1945_);
v___y_2044_ = v___x_2052_;
goto v___jp_2043_;
}
v___jp_2043_:
{
lean_object* v___x_2046_; 
if (v_isShared_2040_ == 0)
{
lean_ctor_set_tag(v___x_2039_, 12);
v___x_2046_ = v___x_2039_;
goto v_reusejp_2045_;
}
else
{
lean_object* v_reuseFailAlloc_2051_; 
v_reuseFailAlloc_2051_ = lean_alloc_ctor(12, 0, 1);
v___x_2046_ = v_reuseFailAlloc_2051_;
goto v_reusejp_2045_;
}
v_reusejp_2045_:
{
lean_object* v___x_2047_; lean_object* v___x_2048_; lean_object* v___x_2049_; lean_object* v___x_2050_; 
lean_ctor_set_uint8(v___x_2046_, 0, v___y_2044_);
v___x_2047_ = lean_unsigned_to_nat(1u);
v___x_2048_ = lean_mk_empty_array_with_capacity(v___x_2047_);
v___x_2049_ = lean_array_push(v___x_2048_, v___x_2046_);
v___x_2050_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2050_, 0, v___x_2042_);
lean_ctor_set(v___x_2050_, 1, v___x_2049_);
return v___x_2050_;
}
}
}
}
else
{
lean_dec(v_input_1943_);
goto v___jp_1946_;
}
}
case 5:
{
lean_dec(v_input_1943_);
goto v___jp_1946_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1946_:
{
lean_object* v___x_1947_; lean_object* v___x_1948_; 
v___x_1947_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1948_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1948_, 0, v_s_1945_);
lean_ctor_set(v___x_1948_, 1, v___x_1947_);
return v___x_1948_;
}
v___jp_1949_:
{
lean_object* v___x_1950_; lean_object* v___x_1951_; 
v___x_1950_ = ((lean_object*)(l___private_Std_Http_Server_Driver_0__Std_Http_Server_Driver_pass___closed__0));
v___x_1951_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1951_, 0, v_s_1945_);
lean_ctor_set(v___x_1951_, 1, v___x_1950_);
return v___x_1951_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Server_Driver_step___boxed(lean_object* v_cfg_2054_, lean_object* v_s_2055_, lean_object* v_now_2056_, lean_object* v_input_2057_, lean_object* v_wall_2058_){
_start:
{
lean_object* v_res_2059_; 
v_res_2059_ = l_Std_Http_Server_Driver_step(v_cfg_2054_, v_s_2055_, v_now_2056_, v_input_2057_, v_wall_2058_);
lean_dec(v_now_2056_);
lean_dec_ref(v_cfg_2054_);
return v_res_2059_;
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
