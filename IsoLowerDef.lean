module
public import IsoCore
public import BoxFacts

/-! # Accounting for copies cancelled between signed squares -/

@[expose] public section
namespace DegreeBox.Lower

variable {n : Nat}

/-- The net change of the two lists of copies agrees with the endpoint change. -/
def Net (X Y R B : Graph n) : Prop := (B ++ X).Perm (R ++ Y)

/-- A balanced nonempty group of copies, allowing cancellations across colours. -/
structure Part (n : Nat) where
  red : Graph n
  blue : Graph n
  rc : Clean red
  bc : Clean blue
  same : Same red blue
  eq : red.length = blue.length
  pos : 0 < red.length

/-- All the red copies of the given groups. -/
def rs (D : List (Part n)) := D.flatMap Part.red
/-- All the blue copies of the given groups. -/
def bs (D : List (Part n)) := D.flatMap Part.blue

end DegreeBox.Lower
