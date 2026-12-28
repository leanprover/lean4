#!/usr/bin/env python3
"""Lists the requests one worker served up to and including a module, as <pkg>:<module path>.

usage: preds.py <worker.log> <downstream root> <module path substring, e.g. Batteries/Classes/RatCast.lean>
"""
import sys

log, root, needle = sys.argv[1], sys.argv[2].rstrip("/") + "/", sys.argv[3]
segments, cur = [], []
for line in open(log, errors="replace"):
    if line.startswith("build worker: request "):
        cur.append(line[len("build worker: request "):].strip())
    elif "session ended" in line:
        segments.append(cur); cur = []
if cur:
    segments.append(cur)
for seg in segments:
    for i, f in enumerate(seg):
        if f.endswith(needle):
            out = []
            for g in seg[:i + 1]:
                rel = g[len(root):] if g.startswith(root) else g
                pkg, _, mod = rel.partition("/")
                out.append(f"{pkg}:{mod[:-5] if mod.endswith('.lean') else mod}")
            print(" ".join(out))
            sys.exit(0)
sys.exit(1)
