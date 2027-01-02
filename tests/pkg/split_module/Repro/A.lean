module

/-!
A `Decidable` instance built with `split` on a match whose body is exposed. Its splitter must be
public, or importers cannot unfold the instance.
-/

@[expose] public section

inductive Shape where
  | circle | square | triangle | hexagon

def IsRound : Shape → Prop
  | .circle => True
  | _ => False

instance instIsRound (s : Shape) : Decidable (IsRound s) := by
  unfold IsRound
  split <;> infer_instance

def IsSquare : Shape → Prop
  | .square => True
  | _ => False

/--
Splits on `IsSquare.match_1` in a proof only, for a `Decidable` value, so the computational
splitter is realized on the proof's branch; it stays private there.
-/
theorem isSquare_square : IsSquare .square := by
  let d : (s : Shape) → Decidable (IsSquare s) := fun s => by
    unfold IsSquare; split <;> infer_instance
  exact @of_decide_eq_true _ (d .square) rfl

/-- After the proof, an exposed definition splits on the same match, so needs a public copy. -/
def decSquare0 (s : Shape) : Decidable (IsSquare s) := by
  unfold IsSquare
  split <;> infer_instance

end

/-- The user-facing names of the splitters still resolve, to this module's private copies. -/
example := @IsSquare.match_1.splitter
example := @IsSquare.match_1.psplitter
