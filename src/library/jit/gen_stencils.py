#!/usr/bin/env python3
"""Builds `stencil_ops.h`, the op list of the bytecode interpreter (x86-64 ELF).

Usage: gen_stencils.py <clang> <lean include dir with config.h> <out dir>

1. Writes `ext_stencils.inc`: one stencil `ext_<f>` for each `static inline` function `f` of
   `lean.h` with integer-class or floating-point parameters.
2. Compiles `stencils.c` to an object file, one section per stencil.
3. Reads the hole relocations of each stencil and writes the operand mask of each op.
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

    def relas(self, idx):
        for s in self.sh:
            if s['type'] == 4 and s['info'] == idx:
                for i in range(s['size'] // 24):
                    off, info, addend = struct.unpack_from('<QQq', self.d, s['off'] + i * 24)
                    yield off, info & 0xffffffff, info >> 32, addend


def main():
    clang, inc_dir, out_dir = sys.argv[1:4]
    gen_ext(clang, inc_dir, os.path.join(HERE, 'ext_stencils.inc'))
    obj = os.path.join(out_dir, 'stencils.o')
    flags = ['-c', '-O2', '-DJIT_STENCIL', '-DNDEBUG', '-std=gnu11', '-fno-pic', '-fno-pie', '-mcmodel=small',
             '-ffunction-sections', '-fdata-sections',
             '-fno-stack-protector', '-fno-jump-tables', '-fomit-frame-pointer', '-fcf-protection=none',
             '-fno-exceptions', '-Wno-unused-command-line-argument',
             '-I', inc_dir, '-I', os.path.join(HERE, '..', '..', 'include'), '-I', HERE]
    subprocess.check_call([clang] + flags + [os.path.join(HERE, 'stencils.c'), '-o', obj])
    elf = Elf(open(obj, 'rb').read())

    stencils = []
    for idx, s in enumerate(elf.sh):
        if not s['name'].startswith('.text.op_'):
            continue
        mask = 0
        for off, typ, symi, addend in elf.relas(idx):
            name = elf.syms[symi]['name']
            if elf.syms[symi]['shndx'] == 0 and name in HOLE_ID:
                mask |= 1 << HOLE_ID[name]
        stencils.append((s['name'][len('.text.op_'):], None, None, mask))
    # the interpreter build of `stencils.c` needs hole ids and per-op masks
    h = ['/* generated by gen_stencils.py; do not edit */']
    h.append('enum jit_hole { ' + ', '.join(f'JIT_HOLE_{x}' for x in HOLES) + ' };')
    h.append('enum jit_op { ' + ', '.join(f'JIT_OP_{n}' for n, _, _, _ in stencils) + ', JIT_OP_COUNT };')
    h.append('static const uint32_t jit_op_masks[] = {' + ', '.join(f'{m:#x}' for _, _, _, m in stencils) + '};')
    cont = 1 << HOLES.index('CONTINUE')
    h.extend(f'#define JIT_MASK_{n} {m & ~cont:#x}u' for n, _, _, m in stencils)
    h.append('#define JIT_OPS(X) ' + ' '.join(f'X({n})' for n, _, _, _ in stencils))
    open(os.path.join(HERE, 'stencil_ops.h'), 'w').write('\n'.join(h) + '\n')
    print(f'{len(stencils)} stencils')


if __name__ == '__main__':
    main()
