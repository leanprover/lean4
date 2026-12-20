rm -rf .lake
lake build

for f in LeanCheckerTests/*.lean; do
    module="LeanCheckerTests.$(basename "$f" .lean)"
    if [[ -f "$f.export" ]]; then
        export_file="$TMP_DIR/$module.jsonl"
        export_err="$TMP_DIR/$module.err"
        lake env leanexport "$module" -- $(cat "$f.export") > "$export_file" 2> "$export_err"
        if [[ -s "$export_err" ]]; then
            cat "$export_err"
            fail "leanexport failed for $module"
        fi

        capture_only "$f.export" \
          lake env leanchecker --from-export "$export_file"
        check_out_file
        if grep -q "accepts the solution" "$f.export.out.produced"; then
            check_exit_is_success
        else
            check_exit_is_fail
        fi
    fi
done

grep -q '"mdata"' "$TMP_DIR/LeanCheckerTests.Mdata.jsonl" || fail "expected mdata in the export of LeanCheckerTests.Mdata"

# Types that differ only in binder information get separate nodes (#16672): exported after
# `explicitArgument`, the type and value of `instanceArgument` still have their `instImplicit` binder.
bi_export="$TMP_DIR/LeanCheckerTests.BinderInfo.jsonl"
lake env leanexport LeanCheckerTests.BinderInfo -- explicitArgument instanceArgument > "$bi_export"
[[ "$(grep -c '"binderInfo":"instImplicit"' "$bi_export")" == 2 ]] || fail "expected two instImplicit binders in the export of LeanCheckerTests.BinderInfo"

# Edited exports that the reader must reject: literals that do not denote a value (#16877), and
# lines that are not JSON as the format has it.
lit_export="$TMP_DIR/LeanCheckerTests.Lit.jsonl"
lake env leanexport LeanCheckerTests.Lit -- s n > "$lit_export"
capture_only "$TMP_DIR/Lit" lake env leanchecker --from-export "$lit_export"
check_exit_is_success

function check_rejected {
  local name="$1" msg="$2"; shift 2
  LC_ALL=C sed "$@" "$lit_export" > "$TMP_DIR/Lit.$name.jsonl"
  if cmp -s "$lit_export" "$TMP_DIR/Lit.$name.jsonl"; then
    fail "the edit for $name did not apply"
  fi
  capture_only "$TMP_DIR/Lit.$name" lake env leanchecker --from-export "$TMP_DIR/Lit.$name.jsonl"
  check_exit_is_fail
  check_out_contains "$msg"
}

check_rejected surrogate 'string escapes a surrogate without its pair' -e 's/"strVal":"a"/"strVal":"\\ud800"/'
check_rejected invalid-utf8 'string is not valid UTF-8' -e 's/"strVal":"a"/"strVal":"'$'\xff''"/'
check_rejected underscore 'malformed natVal literal' -e 's/"natVal":"10"/"natVal":"1_0"/'
check_rejected duplicate-key 'duplicate key' -e '2s/"pre":0,/"pre":0,"pre":0,/'
check_rejected unknown-key 'unknown key' -e '2s/"pre":0,/"pre":0,"prefix":0,/'
check_rejected trailing-comma "expected a key" -e '2s/}}$/,}}/'
check_rejected no-header 'the first line must be the `meta` header' -e '1d'
check_rejected sparse-index 'Name index 100000 out of order' -e '1a\
{"in":100000,"str":{"pre":0,"str":"sparse"}}'

# Requesting a missing constant fails unless `--ignore-missing` is given (#17326)
capture_fail lake env leanexport Init -- MissingExportRoot
check_out_contains "Constant MissingExportRoot not found in environment."
capture_fail lake env leanexport Init -- True.intro MissingExportRoot
check_out_contains "Constant MissingExportRoot not found in environment."
run lake env leanexport Init --ignore-missing -- True.intro MissingExportRoot
