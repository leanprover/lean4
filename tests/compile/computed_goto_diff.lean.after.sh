# prints `<function> <tables>` for each function of the C file, without the suffix `___redArg`
tables() {
  awk '/^(LEAN_EXPORT|static) .*\{$/ {f = $0; sub(/\(.*/, "", f); sub(/.* /, "", f); sub(/___redArg$/, "", f)}
       /static const void \* const .*_match_[0-9]+\[\]/ {n[f]++}
       END {for (f in n) print f, n[f]}' computed_goto_diff.lean.c | sort
}
# the same list from the comments `-- <n> table`; `f'` never has a table
expected() {
  awk '/^-- [0-9]+ table/ {n = $2}
       /^goto_pair / {match($0, /def [A-Za-z]+/); if (n > 0) print "l_" substr($0, RSTART + 4, RLENGTH - 4), n}
       /^big_enum / {print "l_" $3, n}' computed_goto_diff.lean | sort
}
diff <(expected) <(tables) || exit 1
