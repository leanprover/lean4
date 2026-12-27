#!/usr/bin/env python3
"""Pure import cost: N sequential elaborations of a file that only imports, as N `lean` processes
and as N requests to one `lean --build-worker`.

usage: importbench.py <lean> <N> <header line>...
"""
import json, os, resource, subprocess, sys, tempfile, time

lean, n = sys.argv[1], int(sys.argv[2])
header = "\n".join(sys.argv[3:]) + "\n"
d = tempfile.mkdtemp(prefix="importbench", dir=os.environ.get("TMPDIR", "/tmp"))
src = os.path.join(d, "T.lean")
open(src, "w").write(header)

def cpu():
    r = resource.getrusage(resource.RUSAGE_CHILDREN)
    return r.ru_utime, r.ru_stime

# warm the page cache
subprocess.run([lean, src], check=True)

u0, s0 = cpu(); t0 = time.time()
for _ in range(n):
    subprocess.run([lean, src], check=True)
t1 = time.time(); u1, s1 = cpu()
print(f"processes: wall {1000 * (t1 - t0) / n:7.1f} ms  user {1000 * (u1 - u0) / n:7.1f} ms  sys {1000 * (s1 - s0) / n:7.1f} ms  per import")

for leak in (False, True):
    env = dict(os.environ)
    if leak:
        env["LEAN_BUILD_WORKER_LEAK"] = "1"
    u0, s0 = cpu()
    w = subprocess.Popen([lean, "--build-worker"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, env=env)
    def req(i):
        w.stdin.write(json.dumps({"id": i, "args": [src]}) + "\n"); w.stdin.flush()
        r = json.loads(w.stdout.readline())
        assert r["exitCode"] == 0, r
    ta = time.time(); req(0); tb = time.time()
    for i in range(1, n + 1):
        req(i)
    tc = time.time()
    w.stdin.close(); w.wait()
    u1, s1 = cpu()
    name = "worker, leak" if leak else "worker      "
    print(f"{name}: first request {1000 * (tb - ta):7.1f} ms wall; later requests wall {1000 * (tc - tb) / n:7.1f} ms per import; "
          f"whole process user {1000 * (u1 - u0) / (n + 1):7.1f} ms  sys {1000 * (s1 - s0) / (n + 1):7.1f} ms per import")
