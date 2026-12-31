module
public import IsoCore
public import BoxFacts

/-! # Local budgets for traversing a single alternating trail -/

@[expose] public section
namespace DegreeBox.Upper

variable {n : Nat}

/-- A path costing at most one less than half the supplied length. -/
def Fast (c : Caps n) (X Y : Graph n) (m : Nat) : Prop :=
  ∃ k, Path (Fits c) X Y k ∧ 2 * k + 2 ≤ m

/-- The two colour classes of an even closed walk, in arbitrary orders. -/
def One (R B : Graph n) : Prop :=
  ∃ (a : Fin n) (w : List (Fin n)), w.length % 2 = 1 ∧
    R.Perm (evens (walk a w a)) ∧ B.Perm (odds (walk a w a))

/-- Every shorter alternating closed walk can be performed within budget. -/
def Below (c : Caps n) (m : Nat) : Prop :=
  ∀ U R B : Graph n, Fits c (U ++ R) → Fits c (U ++ B) →
    Apart R B → One R B → R.length + B.length < m →
    Fast c (U ++ R) (U ++ B) (R.length + B.length)

/-- A failure of the local path budget with all shorter cases available. -/
structure Gap (c : Caps n) (U R B : Graph n) : Prop where
  left : Fits c (U ++ R)
  right : Fits c (U ++ B)
  apart : Apart R B
  bad : ¬ Fast c (U ++ R) (U ++ B) (R.length + B.length)
  shorter : Below c (R.length + B.length)

/-- An even closed walk that fails its budget on some common background. -/
def Hard (c : Caps n) (a : Fin n) (w : List (Fin n)) : Prop :=
  w.length % 2 = 1 ∧
  ∃ U : Graph n, Gap c U (evens (walk a w a)) (odds (walk a w a))

end DegreeBox.Upper
