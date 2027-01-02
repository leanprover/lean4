# In a build session (`LEAN_BUILD_SESSION`), `lean` hands its work to a build worker. The result
# must be that of a process of its own, and a worker that cannot be reached or that dies is an
# error.

# Build sessions are Linux-only.
[[ "$OSTYPE" == linux* ]] || exit 0

SRC="$TMP_DIR/src"
SESSION="$TMP_DIR/session"
mkdir -p "$SRC" "$SESSION"
cd "$SRC"

cat > Plain.lean <<'EOF'
def f (n : Nat) : Nat := n + 1
theorem f_eq : f 1 = 2 := rfl
#eval f 41
EOF

cat > Tasks.lean <<'EOF'
#eval show IO Unit from do
  let t ← IO.asTask (do IO.println "stdout from a task"; IO.eprintln "stderr from a task")
  discard <| IO.wait t
  IO.println s!"result {(Task.spawn fun _ => 6 * 7).get}"
EOF

cat > Error.lean <<'EOF'
theorem wrong : 1 = 2 := rfl
EOF

cat > State.lean <<'EOF'
initialize counter : IO.Ref Nat ← IO.mkRef 0
EOF

cat > UseState.lean <<'EOF'
import State
#eval show IO Unit from do
  counter.modify (· + 1)
  IO.println s!"counter {← counter.get}"
EOF

cat > Rand.lean <<'EOF'
#eval show IO Unit from do
  IO.println (← IO.rand 0 (2 ^ 60))
EOF

cat > Env.lean <<'EOF'
#eval show IO Unit from do
  IO.println ((← IO.getEnv "BUILD_SESSION_TEST").getD "unset")
EOF

cat > Chdir.lean <<'EOF'
#eval show IO Unit from do
  IO.Process.setCurrentDir "/"
  IO.println (← IO.currentDir)
EOF

cat > Exit.lean <<'EOF'
#eval IO.println "before the exit"
#eval (IO.Process.exit 3 : IO Unit)
#eval IO.println "after the exit"
EOF

cat > Endless.lean <<'EOF'
#eval show IO Unit from do
  let _ ← IO.asTask (prio := .dedicated) (do repeat IO.sleep 100)
  IO.println "done"
EOF

cat > Nested.lean <<'EOF'
#eval show IO Unit from do
  let out ← IO.Process.output { cmd := "lean", args := #["Plain.lean"] }
  IO.println s!"{out.exitCode} {out.stdout}"
EOF

cat > Slow.lean <<'EOF'
#eval IO.sleep 20000
EOF

# Runs `lean` on `<mod>.lean` with the outputs `<mod>.<tag>.*`.
# The variables of this script must not be ones that the environment exports, such as the `name`
# of a Nix shell: a client with another environment than its worker does the work itself.
run_lean() {
  local mod="$1" tag="$2"; shift 2
  local rc=0
  lean "$mod.lean" -o "$mod.$tag.olean" "$@" > "$mod.$tag.out" 2> "$mod.$tag.err" || rc=$?
  echo "$rc" > "$mod.$tag.rc"
}

# Fails with the log of the worker, which says why it declined a request or retired.
fail_with_log() {
  fail "$1; worker log: $(cat "$SESSION"/*.log 2>/dev/null | tail -20)"
}

same() {
  cmp -s "$1" "$2" || fail "$1 and $2 differ: $(head -c 2000 "$1" "$2")"
}

# The pid of the worker of slot 0, which holds the `alive` lock file open.
worker_pid() {
  local pid
  for pid in $(pgrep -u "$(id -u)" lean); do
    # no pipeline: with `pipefail`, a reader that stops at its first match fails the writer
    if [[ -n "$(find "/proc/$pid/fd" -lname "$SESSION/w0.sock.alive" 2>/dev/null)" ]]; then
      echo "$pid"
      return
    fi
  done
}

# what a process of its own does
for mod in Plain Tasks Error Exit Endless Nested; do
  run_lean "$mod" process
done
[[ "$(cat Exit.process.rc)" == 3 ]] || fail "unexpected exit code: $(cat Exit.process.rc)"
lean --js Plain.lean > Plain.process.json
lean State.lean -o State.olean || fail "cannot compile State.lean"
export LEAN_PATH="$SRC"
run_lean UseState process
[[ "$(cat UseState.process.out)" == "counter 1" ]] || fail "unexpected output: $(cat UseState.process.out)"

in_session() {
  # the session lasts as long as this lock is held; one worker, so that every request meets it
  flock -x 9
  export LEAN_BUILD_SESSION="$SESSION" LEAN_BUILD_WORKERS=1

  for mod in Plain Tasks Error; do
    run_lean "$mod" worker 9>&-
    same "$mod.process.rc" "$mod.worker.rc"
    same "$mod.process.out" "$mod.worker.out"
    same "$mod.process.err" "$mod.worker.err"
  done
  same Plain.process.olean Plain.worker.olean
  [[ -p "$SESSION/w0.sock" ]] || fail "no worker served the requests"
  first_worker="$(worker_pid)"
  [[ -n "$first_worker" ]] || fail_with_log "cannot find the worker"

  # every request starts from the state of a fresh process
  for i in 1 2; do
    run_lean UseState worker 9>&-
    same UseState.process.out UseState.worker.out
  done
  [[ "$(worker_pid)" == "$first_worker" ]] || fail_with_log "the worker did not serve all requests"
  ! grep -q "declined a request" "$SESSION/w0.sock.log" || fail_with_log "the worker declined a request"

  # every request has random numbers of its own, as every process has
  run_lean Rand worker 9>&-
  cp Rand.worker.out Rand.first.out
  run_lean Rand worker 9>&-
  ! cmp -s Rand.first.out Rand.worker.out \
    || fail "two requests got the same random number: $(cat Rand.worker.out)"
  [[ "$(worker_pid)" == "$first_worker" ]] || fail_with_log "the worker did not serve all requests"

  # a request sees the environment of its client, not that of the worker
  run_lean Env worker 9>&-
  [[ "$(cat Env.worker.out)" == "unset" ]] || fail "unexpected output: $(cat Env.worker.out)"
  BUILD_SESSION_TEST=client run_lean Env worker 9>&-
  [[ "$(cat Env.worker.out)" == "client" ]] || fail "unexpected output: $(cat Env.worker.out)"

  # A request that ends the process, that leaves a task running, or that starts `lean` gives
  # what a process gives, and the next request does not wait for what it left behind.
  for mod in Exit Endless Nested; do
    run_lean "$mod" worker 9>&-
    same "$mod.process.rc" "$mod.worker.rc"
    same "$mod.process.out" "$mod.worker.out"
    same "$mod.process.err" "$mod.worker.err"
  done
  # a command line that only the option parser of a process accepts
  lean --js Plain.lean > Plain.worker.json 9>&-
  same Plain.process.json Plain.worker.json

  # a worker that a request left in another working directory serves no further request
  first_worker="$(worker_pid)"
  run_lean Chdir worker 9>&-
  [[ "$(cat Chdir.worker.out)" == "/" ]] || fail "unexpected output: $(cat Chdir.worker.out)"
  run_lean Plain worker 9>&-
  same Plain.process.out Plain.worker.out
  second_worker="$(worker_pid)"
  [[ -n "$second_worker" && "$second_worker" != "$first_worker" ]] \
    || fail_with_log "the worker did not retire after the working directory changed (workers '$first_worker', '$second_worker')"

  # a worker that dies during a request is an error, and the next request gets a new worker
  ( sleep 1; kill -KILL "$second_worker" ) 9>&- &
  run_lean Slow worker 9>&-
  wait
  [[ "$(cat Slow.worker.rc)" != 0 ]] || fail "the request of a killed worker succeeded"
  grep -q "the worker died during the request" Slow.worker.err \
    || fail "unexpected error: $(cat Slow.worker.err)"
  run_lean Plain worker 9>&-
  same Plain.process.rc Plain.worker.rc
  same Plain.process.out Plain.worker.out
}
( in_session ) 9> "$SESSION/session.lock" || exit 1

# a session that does not exist is an error
LEAN_BUILD_SESSION="$TMP_DIR/no-such-session" run_lean Plain missing
[[ "$(cat Plain.missing.rc)" != 0 ]] || fail "lean succeeded in a session that does not exist"
grep -q "build session" Plain.missing.err || fail "unexpected error: $(cat Plain.missing.err)"
