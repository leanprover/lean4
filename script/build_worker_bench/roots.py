#!/usr/bin/env python3
"""Finds the modules whose outputs differ between two runs although none of their imports differ.

usage: roots.py <sums A> <sums B> <downstream root>
"""
import os, re, sys

def load(p):
    d = {}
    for l in open(p):
        h, f = l.split(None, 1)
        d[f.strip()] = h
    return d

a, b = load(sys.argv[1]), load(sys.argv[2])
root = sys.argv[3]
diff_files = [f for f in a if b.get(f) != a[f]]
# file -> (package dir, module name)
def mod_of(f):
    m = re.match(r"\./([^/]+)/\.lake/build/lib/lean/(.*?)\.(olean(\.server|\.private)?|ilean|ir(\.sig)?)$", f)
    return (m.group(1), m.group(2).replace("/", ".")) if m else None

diff_mods = {}
for f in diff_files:
    pm = mod_of(f)
    if pm:
        diff_mods.setdefault(pm[1], (pm[0], []))[1].append(f.rsplit(".lake/build/lib/lean/", 1)[1].split("/")[-1].split(".", 1)[1])
print(f"{len(diff_files)} differing files in {len(diff_mods)} modules")

imp = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.«»']+)")
def imports(pkg, mod):
    p = os.path.join(root, pkg, mod.replace(".", "/") + ".lean")
    res = []
    try:
        for l in open(p, encoding="utf-8"):
            m = imp.match(l)
            if m:
                res.append(m.group(1))
            elif l.strip() and not l.lstrip().startswith(("--", "/-", "module", "prelude", "import", "public", "meta")) and res:
                break
    except OSError:
        pass
    return res

roots = []
for mod, (pkg, kinds) in sorted(diff_mods.items()):
    if not any(i in diff_mods for i in imports(pkg, mod)):
        roots.append((pkg, mod, kinds))
print(f"{len(roots)} roots (no differing direct import):")
for pkg, mod, kinds in roots:
    print(f"  {pkg}: {mod}  [{', '.join(sorted(kinds))}]")
