module
public import BoxCore

/-! # Minimal disconnected pairs and their alternating presentations -/

@[expose] public section
namespace DegreeBox

variable {n : Nat}

/-- Smaller changes, including presentations leaving some common copies on both
    sides, cannot separate a fibre. -/
def Shorter (c : Caps n) (m : Nat) : Prop :=
  ∀ U R B : Graph n, Fits c (U ++ R) → Fits c (U ++ B) → Same R B →
    R.length + B.length < m → Reach (Fits c) (U ++ R) (U ++ B)

/-- Remove the common multiset from a minimum disconnected change. -/
structure Minimal (c : Caps n) (U R B : Graph n) : Prop where
  left : Fits c (U ++ R)
  right : Fits c (U ++ B)
  same : Same R B
  apart : Apart R B
  bad : ¬ Reach (Fits c) (U ++ R) (U ++ B)
  shorter : Shorter c (R.length + B.length)

/-- An even closed walk presenting both colours of a minimum change. -/
def Critical (c : Caps n) (a : Fin n) (w : List (Fin n)) : Prop :=
  w.length % 2 = 1 ∧
  ∃ U : Graph n, Minimal c U (evens (walk a w a)) (odds (walk a w a))

end DegreeBox
