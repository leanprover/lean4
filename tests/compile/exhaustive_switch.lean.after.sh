# `Color.code`, `Shape.size` and `Msg.sum` each end their switch with an unreachable default
for f in l_Color_code l_Shape_size l_Msg_sum; do
  awk -v f="$f" 'index($0, " " f "(") && /^LEAN_EXPORT/ {p = 1} p && /^$/ {exit} p' exhaustive_switch.lean.c \
    | grep -q 'default: LEAN_UNREACHABLE();' || exit 1
done
# `Msg.sum` has no code for the constructor `never`
! grep -q '1000u' exhaustive_switch.lean.c || exit 1
# UBSan reports a reached `__builtin_unreachable()`, so the `switch` keeps a comparison
[[ "$(leanc --print-cflags)" != *-fsanitize=*undefined* ]] || exit 0
# `Info.toUInt64` and `Info.idxToUInt64` have one basic block without a comparison
leanc -O3 -DNDEBUG -S -emit-llvm -o _tmp_exhaustive_switch.ll exhaustive_switch.lean.c || exit 1
for f in l_Info_toUInt64 l_Info_idxToUInt64; do
  awk -v f="$f" 'index($0, "@" f "(") && /^define/ {p = 1} p; p && /^}/ {exit}' _tmp_exhaustive_switch.ll > _tmp_exhaustive_switch.body
  grep -q '^ *ret i64' _tmp_exhaustive_switch.body || exit 1
  ! grep -qE '^ *(br|switch|%.* = (icmp|select|phi|call|tail call)) ' _tmp_exhaustive_switch.body || exit 1
done
rm _tmp_exhaustive_switch.ll _tmp_exhaustive_switch.body
