module
meta import Lean.Compiler.LCNF.ToImpureType

/-! Check that field relevance agrees with the final layout, including through nested
trivial structures and across a mutually recursive block. -/

open Lean Compiler LCNF

set_option compiler.postponeCompile false

inductive Flag where
  | direct (x : ST.Internal.Void Unit)
  | wrapped (x : ST.Out Unit (ST.Internal.Void Unit))
  | erased (x : ST.Out Unit (PLift True))

mutual
  inductive Tree where
    | leaf (x : ST.Out Unit (ST.Out Unit (PLift True)))
    | node (xs : ST.Out Unit Forest)

  inductive Forest where
    | single (t : Tree)
    | count (x : ST.Internal.Void Unit) (n : ST.Out Unit UInt32)
end

run_meta do
  for (name, expected) in [(``Flag, ImpureType.uint8), (``Tree, ImpureType.tobject),
                           (``Forest, ImpureType.object)] do
    let .inductInfo info ← getConstInfo name | unreachable!
    for ctor in info.ctors do
      let .ctorInfo ci ← getConstInfo ctor | unreachable!
      let layout ← getCtorLayout ctor
      unless (← ctorHasRelevantField ci) == layout.ctorInfo.isRef do
        logError m!"field relevance disagrees with the layout of {ctor}"
    let actual ← nameToImpureType name
    unless actual == expected do
      logError m!"expected {expected} for {name}, got {actual}"
