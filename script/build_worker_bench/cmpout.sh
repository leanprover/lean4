#!/usr/bin/env bash
# Compares the build outputs of two bench.sh runs: usage: cmpout.sh <out dir A> <out dir B>
A=$1; B=$2
same=0; diff=0; missing=0
while IFS= read -r f; do
  rel=${f#"$A/build/"}
  if [ ! -e "$B/build/$rel" ]; then missing=$((missing+1)); echo "missing: $rel"; continue; fi
  if cmp -s "$f" "$B/build/$rel"; then same=$((same+1)); else diff=$((diff+1)); echo "differs: $rel"; fi
done < <(find "$A/build" -type f \( -name '*.olean' -o -name '*.olean.*' -o -name '*.ilean' -o -name '*.c' -o -name '*.ir' -o -name '*.ir.sig' \) | sort)
echo "same=$same differ=$diff missing=$missing"
# messages: Lake prints them in completion order, so compare them sorted
norm() { grep -E "^(info|warning|error):" "$1/build.log" | sort; }
if diff <(norm "$A") <(norm "$B") > /dev/null; then echo "messages: same ($(norm "$A" | wc -l) lines)"; else echo "messages: DIFFER"; diff <(norm "$A") <(norm "$B") | head; fi
