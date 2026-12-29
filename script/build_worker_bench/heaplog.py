#!/usr/bin/env python3
"""Summarizes `build worker: heap log` lines of a worker log.
usage: heaplog.py <worker.log>"""
import re, sys
rows = []
for line in open(sys.argv[1], errors='replace'):
    m = re.search(r'heap log: request committed (\d+) KB used (\d+) KB; main committed (\d+) KB used (\d+) KB; process (\d+) KB; purged (\d)', line)
    if m:
        rows.append(tuple(int(x) for x in m.groups()))
n = len(rows)
if not n:
    sys.exit("no heap log lines")
req = sorted(r[0] / 1024 for r in rows)
tot = sum(req)
def pct(p): return req[min(n - 1, int(p * n))]
print(f"requests: {n}; request heap committed MB: mean {tot/n:.0f}, median {pct(.5):.0f}, p90 {pct(.9):.0f}, p99 {pct(.99):.0f}, max {req[-1]:.0f}")
print("threshold MB: share of requests at or above it, share of all committed memory in them")
for t in (64, 128, 256, 512, 1024, 2048):
    big = [x for x in req if x >= t]
    print(f"  {t:5d}: {100*len(big)/n:5.1f}% of requests, {100*sum(big)/tot:5.1f}% of memory")
used = sorted(r[1] / max(r[0], 1) for r in rows)
print(f"request heap used/committed: median {used[n//2]:.2f}")
# the log lines of all workers interleave; the order within the file is close to time order
k = max(1, n // 8)
print("main heap over the session (mean over consecutive eighths of the log): committed MB, used MB, process MB after request")
for i in range(0, n, k):
    part = rows[i:i + k]
    print(f"  {i:6d}: {sum(r[2] for r in part)/len(part)/1024:7.1f} {sum(r[3] for r in part)/len(part)/1024:7.1f} {sum(r[4] for r in part)/len(part)/1024:8.1f}")
print(f"purged: {sum(r[5] for r in rows)} of {n} requests")
