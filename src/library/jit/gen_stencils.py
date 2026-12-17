#!/usr/bin/env python3
"""Builds `stencils.inc`, the stencil table of the copy-and-patch JIT (x86-64 ELF).

Usage: gen_stencils.py <clang> <lean include dir with config.h> <out dir>

1. Writes `ext_stencils.inc`: one stencil `ext_<f>` for each `static inline` function `f` of
   `lean.h` with integer-class or floating-point parameters.
2. Compiles `stencils.c` to an object file, one section per stencil.
3. Reads code and relocations of each stencil and writes `stencils.inc`.
"""
import os, re, struct, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
HOLES = ['A', 'B', 'C', 'D', 'E'] + [f'X{i}' for i in range(16)] + ['K', 'F', 'FN', 'CONTINUE', 'TARGET']
HOLE_ID = {f'_JIT_{h}': i for i, h in enumerate(HOLES)}
MAX_EXT_ARGS = 12
ACC_EXT = {f'lean_{t}_{o}' for t in ['nat', 'uint32', 'uint64', 'usize'] for o in ['add', 'sub', 'dec_eq', 'dec_lt', 'dec_le']} | \
    {'lean_array_get_borrowed', 'lean_array_fget_borrowed', 'lean_array_uget_borrowed', 'lean_array_get_size', 'lean_array_size',
     'lean_uint32_to_nat', 'lean_usize_to_nat', 'lean_nat_mul', 'lean_nat_div', 'lean_nat_mod', 'lean_string_length', 'lean_string_utf8_byte_size'}

INT_TYPES = {
    'lean_obj_arg', 'b_lean_obj_arg', 'u_lean_obj_arg', 'lean_obj_res', 'b_lean_obj_res',
    'uint8_t', 'uint16_t', 'uint32_t', 'uint64_t', 'size_t', 'bool', 'unsigned', 'unsigned int',
    'int8_t', 'int16_t', 'int32_t', 'int64_t', 'int', 'char', 'uint8', 'ptrdiff_t', 'intptr_t',
    'uintptr_t', 'lean_external_class *', 'lean_object *',
}
SIGNED_TO_UNSIGNED = {'int8_t': 'uint8_t', 'int16_t': 'uint16_t', 'int32_t': 'uint32_t', 'int': 'uint32_t',
                      'int64_t': 'uint64_t', 'char': 'uint8_t', 'ptrdiff_t': 'uint64_t', 'intptr_t': 'uint64_t'}


def norm_type(t):
    t = re.sub(r'\b(const|LEAN_EXPORT|LEAN_ALWAYS_INLINE|LEAN_ATTR_MALLOC|static|inline)\b', '', t)
    t = re.sub(r'\s*\*\s*', ' *', t)
    return ' '.join(t.split())


def classify(t):
    if t == 'void':
        return 'void'
    if t == 'double':
        return 'f64'
    if t == 'float':
        return 'f32'
    if '*' in t or t in INT_TYPES:
        return 'int'
    return None


def parse_param(p):
    p = norm_type(p)
    m = re.match(r'^(.*?)(\w+)$', p)
    if not m or not m.group(1).strip():
        return None
    return norm_type(m.group(1))


def gen_ext(clang, inc_dir, out):
    src = subprocess.check_output([clang, '-E', '-P', '-DNDEBUG', '-std=gnu11', '-I', inc_dir, '-I', os.path.join(HERE, '..', '..', 'include'),
                                   os.path.join(HERE, '..', '..', 'include', 'lean', 'lean.h')]).decode()
    src = re.sub(r'__attribute__\s*\(\((?:[^()]|\([^()]*\))*\)\)', '', src)
    src = re.sub(r'\b__inline\b', 'inline', src)
    pat = re.compile(r'static inline\s+((?:LEAN_\w+\s+)*[A-Za-z_][\w\s\*]*?)\s*\b(lean_\w+)\s*\(([^)]*)\)\s*\{', re.S)
    seen, lines, names = set(), [], []
    for m in pat.finditer(src):
        ret, name, ps = norm_type(m.group(1)), m.group(2), m.group(3).strip()
        if name in seen:
            continue
        rk = classify(ret)
        if rk is None:
            continue
        params = [] if ps in ('', 'void') else [parse_param(p) for p in ps.split(',')]
        if any(p is None or classify(p) in (None, 'void') for p in params) or len(params) > MAX_EXT_ARGS:
            continue
        seen.add(name)
        args = []
        for i, p in enumerate(params):
            k = classify(p)
            args.append(f'F64(X{i})' if k == 'f64' else f'F32(X{i})' if k == 'f32' else f'({p})SLOT(X{i})')
        call = f'{name}({", ".join(args)})'
        if rk == 'void':
            body = f'{call};'
        elif rk == 'f64':
            body = f'SET_F64(A, {call});'
        elif rk == 'f32':
            body = f'SET_F32(A, {call});'
        elif '*' in ret:
            body = f'SLOT(A) = (u64)(uintptr_t){call};'
        else:
            body = f'SLOT(A) = (u64)({SIGNED_TO_UNSIGNED.get(ret, ret)}){call};'
        sync = 'SYNC(); ' if re.search(r'thunk|task|apply|io_|closure|panic|dbg', name) else ''
        lines.append(f'OP(ext_{name}) {{ {sync}{body} NEXT(); }}')
        # a test fused with the branch on its result: `fp[A] = f(..); if (fp[A] == B) goto TARGET`
        if not sync and ret in ('uint8_t', 'bool') and all(classify(p) == 'int' for p in params):
            lines.append(f'OP(extbr_{name}) {{ u64 r_ = (u64)(uint8_t){call}; SLOT(A) = r_; if (r_ == IMM(B)) GOTO(); NEXT(); }}')
            if name in ACC_EXT:
                for i in range(min(2, len(params))):
                    lines.append(f'OP(extbr_{name}_r{i}) {{ u64 r_ = (u64)(uint8_t){call.replace(f"SLOT(X{i})", "ACC")}; SLOT(A) = r_; if (r_ == IMM(B)) GOTO(); NEXT(); }}')
        # variants that read argument `i` from `acc`, see `use_acc` in `ir_jit.h`
        if name in ACC_EXT:
            for i in range(min(2, len(params))):
                if classify(params[i]) == 'int':
                    lines.append(f'OP(ext_{name}_r{i}) {{ {sync}{body.replace(f"SLOT(X{i})", "ACC")} NEXT(); }}')
        names.append(name)
    open(out, 'w').write('/* generated by gen_stencils.py */\n' + '\n'.join(lines) + '\n')
    return names


class Elf:
    def __init__(self, data):
        self.d = data
        shoff, = struct.unpack_from('<Q', data, 0x28)
        shentsize, shnum, shstrndx = struct.unpack_from('<HHH', data, 0x3A)
        self.sh = []
        for i in range(shnum):
            name, typ, flags, addr, off, size, link, info, align, entsize = struct.unpack_from('<IIQQQQIIQQ', data, shoff + i * shentsize)
            self.sh.append(dict(name=name, type=typ, flags=flags, off=off, size=size, link=link, info=info, align=align, entsize=entsize))
        strtab = self.sh[shstrndx]
        for s in self.sh:
            s['name'] = self.cstr(strtab['off'] + s['name'])
        symtab = next(s for s in self.sh if s['type'] == 2)
        symstr = self.sh[symtab['link']]
        self.syms = []
        for i in range(symtab['size'] // 24):
            name, info, other, shndx, value, size = struct.unpack_from('<IBBHQQ', data, symtab['off'] + i * 24)
            self.syms.append(dict(name=self.cstr(symstr['off'] + name), type=info & 0xf, shndx=shndx, value=value))

    def cstr(self, off):
        return self.d[off:self.d.index(b'\0', off)].decode()

    def data(self, s):
        return self.d[s['off']:s['off'] + s['size']] if s['type'] != 8 else bytes(s['size'])

    def relas(self, idx):
        for s in self.sh:
            if s['type'] == 4 and s['info'] == idx:
                for i in range(s['size'] // 24):
                    off, info, addend = struct.unpack_from('<QQq', self.d, s['off'] + i * 24)
                    yield off, info & 0xffffffff, info >> 32, addend


def uleb(b, i):
    r = sh = 0
    while True:
        x = b[i]; i += 1
        r |= (x & 0x7f) << sh; sh += 7
        if not x & 0x80: return r, i


def cfi_scan(prog):
    """total code advance and saved registers of a CFI program; rejects unknown opcodes"""
    i, adv, regs = 0, 0, set()
    while i < len(prog):
        op = prog[i]; i += 1
        hi, lo = op & 0xc0, op & 0x3f
        if hi == 0x40: adv += lo
        elif hi == 0x80: regs.add(lo); _, i = uleb(prog, i)
        elif hi == 0xc0: pass
        elif op == 0x00: pass
        elif op == 0x02: adv += prog[i]; i += 1
        elif op == 0x03: adv += struct.unpack_from('<H', prog, i)[0]; i += 2
        elif op == 0x04: adv += struct.unpack_from('<I', prog, i)[0]; i += 4
        elif op in (0x0e, 0x0d, 0x08, 0x07): _, i = uleb(prog, i)
        elif op == 0x0c: _, i = uleb(prog, i); _, i = uleb(prog, i)
        elif op in (0x0a, 0x0b): pass
        else: sys.exit(f'unsupported CFI opcode {op:#x}')
    return adv, regs


def parse_eh_frame(elf):
    """the CIE record and, per stencil, its CFI program"""
    idx = next(i for i, s in enumerate(elf.sh) if s['name'] == '.eh_frame')
    data = elf.data(elf.sh[idx])
    # FDE pc_begin relocations name the stencil section
    begin_sec = {}
    for off, typ, symi, addend in elf.relas(idx):
        sym = elf.syms[symi]
        begin_sec[off] = elf.sh[sym['shndx']]['name']
    cie, cfis, pos = None, {}, 0
    while pos < len(data):
        length, = struct.unpack_from('<I', data, pos)
        if length == 0: break
        cie_id, = struct.unpack_from('<I', data, pos + 4)
        rec = data[pos:pos + 4 + length]
        if cie_id == 0:
            if cie is not None and rec != cie: sys.exit('stencils use more than one CIE')
            cie = rec
        else:
            sec = begin_sec[pos + 8]
            aug_len, i = uleb(rec, 16)
            prog = rec[i + aug_len:]
            while prog and prog[-1] == 0: prog = prog[:-1]
            adv, regs = cfi_scan(prog)
            if sec.startswith('.text.op_'): cfis[sec[len('.text.op_'):]] = (bytes(prog), adv, regs)
        pos += 4 + length
    if cie[9:12] != b'zR\0': sys.exit('unexpected CIE augmentation')
    return bytes(cie), cfis


R_X86_64_64, R_X86_64_PC32, R_X86_64_PLT32, R_X86_64_32, R_X86_64_32S = 1, 2, 4, 10, 11
KIND_HOLE, KIND_EXTERN, KIND_BLOB = 0, 1, 2


def main():
    clang, inc_dir, out_dir = sys.argv[1:4]
    gen_ext(clang, inc_dir, os.path.join(HERE, 'ext_stencils.inc'))
    obj = os.path.join(out_dir, 'stencils.o')
    flags = ['-c', '-O2', '-DJIT_STENCIL', '-DNDEBUG', '-std=gnu11', '-fno-pic', '-fno-pie', '-mcmodel=small',
             '-ffunction-sections', '-fdata-sections', '-fasynchronous-unwind-tables',
             '-fno-stack-protector', '-fno-jump-tables', '-fomit-frame-pointer', '-fcf-protection=none',
             '-fno-exceptions', '-Wno-unused-command-line-argument',
             '-I', inc_dir, '-I', os.path.join(HERE, '..', '..', 'include'), '-I', HERE]
    subprocess.check_call([clang] + flags + [os.path.join(HERE, 'stencils.c'), '-o', obj])
    elf = Elf(open(obj, 'rb').read())

    externs, blobs, blob_ids = [], [], {}
    stencils = []
    for idx, s in enumerate(elf.sh):
        if not s['name'].startswith('.text.op_'):
            continue
        name = s['name'][len('.text.op_'):]
        code = bytearray(elf.data(s))
        relocs = []
        for off, typ, symi, addend in elf.relas(idx):
            sym = elf.syms[symi]
            if typ not in (R_X86_64_64, R_X86_64_PC32, R_X86_64_PLT32, R_X86_64_32, R_X86_64_32S):
                sys.exit(f'stencil {name}: unsupported relocation type {typ} against {sym["name"]}')
            if sym['shndx'] == 0:
                if sym['name'] in HOLE_ID:
                    relocs.append((off, typ, KIND_HOLE, HOLE_ID[sym['name']], addend))
                else:
                    if sym['name'] not in externs:
                        externs.append(sym['name'])
                    relocs.append((off, typ, KIND_EXTERN, externs.index(sym['name']), addend))
            else:
                sec = elf.sh[sym['shndx']]
                if sec['name'].startswith('.text'):
                    sys.exit(f'stencil {name}: reference to code section {sec["name"]}')
                key = sym['shndx']
                if key not in blob_ids:
                    blob_ids[key] = len(blobs)
                    blobs.append((sec['name'], bytes(elf.data(sec)), max(sec['align'], 1)))
                relocs.append((off, typ, KIND_BLOB, blob_ids[key], addend + sym['value']))
        # drop a final `jmp _JIT_CONTINUE`: the next stencil follows directly
        cont = HOLE_ID['_JIT_CONTINUE']
        if len(code) >= 5 and code[-5] == 0xE9 and any(r[0] == len(code) - 4 and r[2] == KIND_HOLE and r[3] == cont for r in relocs):
            relocs = [r for r in relocs if r[0] != len(code) - 4]
            del code[-5:]
        mask = 0
        for r in relocs:
            if r[2] == KIND_HOLE: mask |= 1 << r[3]
        stencils.append((name, bytes(code), sorted(relocs), mask))

    cie, cfis = parse_eh_frame(elf)
    o = ['/* generated by gen_stencils.py; do not edit */']
    o.append('#include "library/jit/stencil_ops.h"')
    for i, (sname, data, align) in enumerate(blobs):
        o.append(f'static const uint8_t jit_blob_{i}[] = {{{",".join(str(b) for b in data) or "0"}}}; /* {sname} */')
    o.append('static const jit_blob jit_blobs[] = {' + ', '.join(f'{{jit_blob_{i}, {len(d)}, {a}}}' for i, (_, d, a) in enumerate(blobs)) + '};')
    o.append(f'static const unsigned jit_num_blobs = {len(blobs)};')
    o.append('static const char * const jit_extern_names[] = {' + ', '.join(f'"{e}"' for e in externs) + '};')
    o.append('#define JIT_EXTERNS(X) ' + ' '.join(f'X({e})' for e in externs))
    o.append(f'static const unsigned jit_num_externs = {len(externs)};')
    for n, code, relocs, _ in stencils:
        o.append(f'static const uint8_t jit_code_{n}[] = {{{",".join(str(b) for b in code)}}};')
        if relocs:
            o.append(f'static const jit_reloc jit_relocs_{n}[] = {{' + ', '.join(f'{{{off}, {typ}, {k}, {i}, {a}}}' for off, typ, k, i, a in relocs) + '};')
    saved = set()
    for n, _, _, _ in stencils:
        prog, adv, regs = cfis[n]
        saved |= regs
        o.append(f'static const uint8_t jit_cfi_{n}[] = {{{",".join(str(b) for b in prog) or "0"}}};')
    o.append(f'static const uint8_t jit_cie[] = {{{",".join(str(b) for b in cie)}}};')
    o.append('static const uint8_t jit_cfi_saved_regs[] = {' + ','.join(str(r) for r in sorted(saved)) + '};')
    o.append('static const jit_stencil jit_stencils[] = {')
    for n, code, relocs, mask in stencils:
        prog, adv, _ = cfis[n]
        o.append(f'  {{"{n}", jit_code_{n}, {len(code)}, {f"jit_relocs_{n}" if relocs else "nullptr"}, {len(relocs)}, {mask:#x}, jit_cfi_{n}, {len(prog)}, {adv}}},')
    o.append('};')
    open(os.path.join(HERE, 'stencils.inc'), 'w').write('\n'.join(o) + '\n')
    # the interpreter build of `stencils.c` needs hole ids and per-op masks
    h = ['/* generated by gen_stencils.py; do not edit */']
    h.append('enum jit_hole { ' + ', '.join(f'JIT_HOLE_{x}' for x in HOLES) + ' };')
    h.append('enum jit_op { ' + ', '.join(f'JIT_OP_{n}' for n, _, _, _ in stencils) + ', JIT_OP_COUNT };')
    h.append('static const uint32_t jit_op_masks[] = {' + ', '.join(f'{m:#x}' for _, _, _, m in stencils) + '};')
    cont = 1 << HOLES.index('CONTINUE')
    h.extend(f'#define JIT_MASK_{n} {m & ~cont:#x}u' for n, _, _, m in stencils)
    h.append('#define JIT_OPS(X) ' + ' '.join(f'X({n})' for n, _, _, _ in stencils))
    open(os.path.join(HERE, 'stencil_ops.h'), 'w').write('\n'.join(h) + '\n')
    print(f'{len(stencils)} stencils, {sum(len(c) for _, c, _, _ in stencils)} bytes, {len(externs)} externs, {len(blobs)} blobs')


if __name__ == '__main__':
    main()
