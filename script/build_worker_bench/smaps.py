#!/usr/bin/env python3
"""Attributes the anonymous memory of worker processes from saved /proc/<pid>/smaps files and the
allocator's arena tables (`arenas.<pid>` next to `smaps.<pid>`).
usage: smaps.py <directory>"""
import re, sys, collections, glob, os
def load(path):
    vmas = []
    for line in open(path, errors='replace'):
        m = re.match(r'([0-9a-f]+)-([0-9a-f]+) (\S+) \S+ \S+ \S+\s*(.*)', line)
        if m:
            vmas.append([int(m[1], 16), int(m[2], 16), m[3], m[4].strip(), 0])
        else:
            m = re.match(r'Anonymous:\s+(\d+) kB', line)
            if m and vmas:
                vmas[-1][4] = int(m[1])
    return vmas
def arenas(path):
    out = []
    if os.path.exists(path):
        for line in open(path, errors='replace'):
            m = re.search(r'arena \d+ at (0x[0-9A-Fa-f]+): \d+ slices \((\d+) MiB\)(, exclusive)?', line)
            if m:
                lo = int(m[1], 16)
                out.append((lo, lo + (int(m[2]) << 20), bool(m[3])))
    return out
tot = collections.Counter(); cnt = collections.Counter()
files = sorted(glob.glob(os.path.join(sys.argv[1], 'smaps.*')))
for path in files:
    ars = arenas(path.replace('smaps.', 'arenas.'))
    prev = None
    for v in load(path):
        lo, hi, perm, name, anon = v
        key = None
        for alo, ahi, excl in ars:
            # an arena starts a little after the start of its mapping
            if lo < ahi and hi > alo - (1 << 20):
                key = 'allocator: request arena' if excl else 'allocator: main arena'
        if key is None:
            if name == '':
                size = hi - lo
                if prev and prev[1] == lo and prev[2].startswith('---') and (1 << 20) <= size <= (64 << 20):
                    key = 'thread stacks (unnamed, after a guard page)'
                else:
                    key = 'other unnamed mappings'
            elif '.olean' in name or name.endswith(('.ir', '.sig')):
                key = 'module files (private copies of pages)'
            elif '.so' in name or name.endswith('/lean'):
                key = 'binaries: ' + name.split('/')[-1]
            else:
                key = name
        tot[key] += anon; cnt[key] += 1
        prev = v
n = len(files)
print(f"mean over {n} processes")
for k, v in tot.most_common():
    if v // n >= 100:
        print(f"{v/n/1024:8.1f} MB anonymous in {cnt[k]/n:7.1f} mappings: {k}")
print(f"{sum(tot.values())/n/1024:8.1f} MB total")
