# `Color.code` and `Shape.size` each end their switch with an unreachable default
for f in l_Color_code l_Shape_size; do
  awk -v f="$f" 'index($0, " " f "(") && /^LEAN_EXPORT/ {p = 1} p && /^$/ {exit} p' exhaustive_switch.lean.c \
    | grep -q 'default: LEAN_UNREACHABLE();' || exit 1
done
