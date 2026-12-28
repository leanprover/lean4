#!/usr/bin/env python3
"""Groups the traps of the request heap debug mode by resolved backtrace.

usage: traps.py <symbol table from nm> <log>... [--skip <symbol substring>]
"""
import bisect, collections, re, sys

args = sys.argv[1:]
skip = []
while "--skip" in args:
    i = args.index("--skip")
    skip.append(args[i + 1])
    del args[i:i + 2]
syms = []
for l in open(args[0]):
    p = l.split(None, 2)
    if len(p) == 3 and p[1] in 'tTwW':
        syms.append((int(p[0], 16), p[2].strip()))
addrs = [a for a, _ in syms]

def resolve(off):
    i = bisect.bisect_right(addrs, off) - 1
    return syms[i][1] if i >= 0 else "?"

rx = re.compile(r"libleanshared\.so\((?:\+0x([0-9a-f]+)|([^)]*))\)")
stacks = collections.Counter()
for f in args[1:]:
    cur = None
    for line in open(f, errors="replace"):
        if "invalid memory access" in line:
            if cur is not None:
                stacks[tuple(cur)] += 1
            cur = []
        elif cur is not None:
            m = rx.search(line)
            if m:
                name = resolve(int(m.group(1), 16)) if m.group(1) else m.group(2).split("+0x")[0]
                if "print_backtrace" in name or "request_debug_segv" in name:
                    continue
                if len(cur) < 14:
                    cur.append(name[:120])
    if cur is not None:
        stacks[tuple(cur)] += 1
shown = 0
for st, n in stacks.most_common():
    if any(any(s in fr for fr in st) for s in skip):
        continue
    print(n)
    for fr in st:
        print("    ", fr)
    shown += 1
    if shown >= 8:
        break
