# the body of the C function `$1`
body() { awk -v f="$1" 'p && /^(LEAN_EXPORT|static) / {exit} index($0, " " f "(") && /^LEAN_EXPORT/ && /\{$/ {p = 1} p' computed_goto.lean.c; }
tables() { body "$1" | grep -c "static const void \* const $1_match_[0-9]*\[\]"; }
# `exec` has one table, `classify` one for each of its five `match`es
[ "$(tables l_exec)" -eq 1 ] || exit 1
[ "$(tables l_classify)" -eq 5 ] || exit 1
[ "$(tables l_plain)" -eq 0 ] || exit 1
# without the `#if defined(__GNUC__)` blocks, no label of a table remains, and the `switch`es do
awk '/^#if defined\(__GNUC__\)$/ {skip = 1; next} skip && /^#endif$/ {skip = 0; next} !skip' \
  computed_goto.lean.c > _tmp_computed_goto.c
! grep -qE '_match_[0-9]+(_|\[)' _tmp_computed_goto.c || exit 1
[ "$(grep -c '^switch(' _tmp_computed_goto.c)" -ge 5 ] || exit 1
leanc -c -o _tmp_computed_goto.o _tmp_computed_goto.c || exit 1
rm _tmp_computed_goto.c _tmp_computed_goto.o
