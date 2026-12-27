#!/usr/bin/env python3
"""Generates the synthetic benchmark package: LAYERS x WIDTH modules that each import `Lean`.

usage: gen.py <dir> [layers] [width] [module|plain] [heavy]
"""
import os, sys

d = sys.argv[1]
layers = int(sys.argv[2]) if len(sys.argv) > 2 else 10
width = int(sys.argv[3]) if len(sys.argv) > 3 else 20
is_module = len(sys.argv) > 4 and sys.argv[4] == "module"
heavy = int(sys.argv[5]) if len(sys.argv) > 5 else 0
# "umbrella": each module imports one module per lower layer that imports that whole layer, so
# all modules of a layer have the same header
umbrella = len(sys.argv) > 6 and sys.argv[6] == "umbrella"

os.makedirs(os.path.join(d, "WB"), exist_ok=True)
open(os.path.join(d, "lakefile.toml"), "w").write('name = "wb"\ndefaultTargets = ["WB"]\n\n[[lean_lib]]\nname = "WB"\n')

hdr = "module\n\n" if is_module else ""
pub = "public " if is_module else ""
sec = "public section\n" if is_module else ""
meta = "public meta " if is_module else ""

# A user-defined environment extension, registered by an `initialize` declaration that runs when
# the module is first imported in a process.
open(os.path.join(d, "WB", "Ext.lean"), "w").write(f"""{hdr}{meta}import Lean
{sec}
open Lean Elab Command

{"meta " if is_module else ""}initialize wbExt : SimplePersistentEnvExtension Nat (Array Nat) ←
  registerSimplePersistentEnvExtension {{
    addEntryFn := Array.push
    addImportedFn := fun ess => ess.foldl (· ++ ·) #[]
  }}

elab "wb_note " n:num : command => modifyEnv (wbExt.addEntry · n.getNat)

elab "wb_count" : command => do
  logInfo m!"notes: {{(wbExt.getState (← getEnv)).size}}"
""")

names = []
for l in range(layers):
    for m in range(width):
        name = f"L{l}M{m}"
        names.append(name)
        imports = [f"{pub}import Lean"]
        deps = []
        if l > 0:
            deps = sorted({f"L{l-1}M{(m + k * 7) % width}" for k in range(3)})
            if umbrella:
                imports.append(f"{pub}import WB.Layer{l-1}")
            else:
                imports += [f"{pub}import WB.{x}" for x in deps]
        use_ext = m % 2 == 0
        if use_ext or umbrella:
            imports.append(f"{pub}import WB.Ext")
        body = [hdr + "\n".join(imports), sec, f"namespace WB.{name}", ""]
        body.append(f"def f (n : Nat) : Nat := n + {m + 1}")
        body.append("theorem f_pos (n : Nat) : f n > 0 := by unfold f; omega")
        body.append("theorem add_comm' (a b : Nat) : a + b = b + a := by omega")
        body.append("structure S where\n  x : Nat\n  y : Nat\n  deriving Repr, BEq, Inhabited")
        prev = " + ".join(f"WB.{x}.f s.y" for x in deps) or "s.y"
        body.append(f"def g (s : S) : Nat := f s.x + {prev}")
        body.append("theorem g_pos (s : S) : g s > 0 := by unfold g f; omega")
        for h in range(heavy):
            body.append(f"theorem h{h} (xs ys : List Nat) : (xs ++ ys).length + {h} = ys.length + xs.length + {h} := by\n  simp [Nat.add_comm]")
            body.append(f"def k{h} (xs : Array Nat) : Nat := Id.run do\n  let mut s := {h}\n  for x in xs do\n    s := s + f x\n  return s")
        if use_ext:
            body.append(f"wb_note {l * width + m}")
            body.append("wb_count")
        body.append(f"\nend WB.{name}\n")
        open(os.path.join(d, "WB", name + ".lean"), "w").write("\n".join(body))

if umbrella:
    for l in range(layers):
        open(os.path.join(d, "WB", f"Layer{l}.lean"), "w").write(
            hdr + "\n".join(f"{pub}import WB.L{l}M{m}" for m in range(width)) + "\n")
open(os.path.join(d, "WB.lean"), "w").write(
    hdr + "\n".join(f"{pub}import WB.{n}" for n in names) + "\n")
print(f"{len(names) + 2} modules in {d}")
