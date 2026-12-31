module
public import BoxMinDefs

/-! # Restrictions on occurrences at positions of given parity -/

@[expose] public section
namespace DegreeBox

variable {n : Nat}

/-- A label occurs at most once per parity. Every support edge joining
    opposite parities is used somewhere in the walk. -/
structure Regular (c : Caps n) (a : Fin n) (w : List (Fin n)) : Prop where
  even : (evens (a :: w)).Nodup
  odd : (odds (a :: w)).Nodup
  uses : ∀ s ∈ evens (a :: w), ∀ t ∈ odds (a :: w), s ≠ t → 0 < c (edge s t) →
    edge s t ∈ walk a w a

end DegreeBox
