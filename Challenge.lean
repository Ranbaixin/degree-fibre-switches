module
public import Std

/-!
# Four-cycle switches in an integer box

Each unordered pair is stored in increasing order, with one list entry
per copy. Capacities on the other ordered pairs are immaterial.
-/

@[expose] public section
namespace DegreeBox

abbrev Edge (n : Nat) := Fin n × Fin n
abbrev Graph (n : Nat) := List (Edge n)
abbrev Caps (n : Nat) := Edge n → Nat

variable {n : Nat}

/-- Sort the two labels to encode an unordered pair. -/
def edge (a b : Fin n) : Edge n := if a.val ≤ b.val then (a,b) else (b,a)

/-- Increasing endpoints enforce the absence of loops. Copies are allowed. -/
def Clean (G : Graph n) : Prop := ∀ e ∈ G, e.1.val < e.2.val

/-- Number of copies incident to a given vertex. -/
def deg (G : Graph n) (v : Fin n) : Nat :=
  (G.filter (fun e => decide (e.1 = v ∨ e.2 = v))).length

/-- Equality of labelled degrees. -/
def Same (X Y : Graph n) : Prop := ∀ v, deg X v = deg Y v

/-- A residual state, after subtracting all the lower bounds. -/
def Fits (c : Caps n) (X : Graph n) : Prop := Clean X ∧ ∀ e, X.count e ≤ c e

/-- State of the original box with lower multiset L and width function c. -/
def InBox (L : Graph n) (c : Caps n) (X : Graph n) : Prop :=
  Clean X ∧ ∀ e, L.count e ≤ X.count e ∧ X.count e ≤ L.count e + c e

/-- Remove one copy of ab and de, then insert one copy of bd and ea. -/
def Switch (X Y : Graph n) : Prop :=
  ∃ (a b d e : Fin n) (U : Graph n), [a,b,d,e].Nodup ∧
    X.Perm (edge a b :: edge d e :: U) ∧ Y.Perm (edge b d :: edge e a :: U)

/-- Paths stay inside the specified set of states. Permuting copies costs no move. -/
inductive Reach (P : Graph n → Prop) : Graph n → Graph n → Prop where
  | perm {X Y} : P X → P Y → X.Perm Y → Reach P X Y
  | step {X Y} : P X → P Y → Switch X Y → Reach P X Y
  | trans {X Y Z} : Reach P X Y → Reach P Y Z → Reach P X Z

/-- No unordered pair appears on both lists. -/
def Apart {α : Type} (R B : List α) : Prop := ∀ e ∈ R, e ∉ B

/-- The elements at positions 0, 2, 4, ... . -/
def evens {α : Type} : List α → List α
  | [] => []
  | [x] => [x]
  | x :: _ :: xs => x :: evens xs

/-- The elements at positions 1, 3, 5, ... . -/
def odds {α : Type} (l : List α) : List α := evens l.tail

/-- Traversed edges from a via the displayed internal vertices to b. -/
def walk (a : Fin n) (w : List (Fin n)) (b : Fin n) : Graph n :=
  match w with
  | [] => [edge a b]
  | x :: xs => edge a x :: walk x xs b

/-- A simple even cycle with no odd-distance chord. The alternating
    classes can have internal support edges. -/
def Hole (c : Caps n) (a : Fin n) (w : List (Fin n)) : Prop :=
  (a :: w).Nodup ∧ 6 ≤ w.length + 1 ∧ w.length % 2 = 1 ∧
  Fits c (walk a w a) ∧
  ∀ s ∈ evens (a :: w), ∀ t ∈ odds (a :: w), 0 < c (edge s t) →
    edge s t ∈ walk a w a

/-- Full sum of absolute differences. Only strictly increasing pairs can
    contribute when both lists have canonical, loopless entries. -/
def full (X Y : Graph n) : Nat :=
  ((List.finRange n).map (fun a => ((List.finRange n).map (fun b =>
    X.count (a,b) - Y.count (a,b) + (Y.count (a,b) - X.count (a,b)))).sum)).sum

/-- Length counts square switches. Reordering the list of copies costs zero. -/
inductive Path {n : Nat} (P : Graph n → Prop) : Graph n → Graph n → Nat → Prop where
  | perm {X Y} : P X → P Y → X.Perm Y → Path P X Y 0
  | step {X Y} : P X → P Y → Switch X Y → Path P X Y 1
  | trans {X Y Z} {i j} : Path P X Y i → Path P Y Z j → Path P X Z (i + j)

/-- There is a path of this length and all paths have at least this length. -/
def Dist {n : Nat} (P : Graph n → Prop) (X Y : Graph n) (m : Nat) : Prop :=
  Path P X Y m ∧ ∀ j, Path P X Y j → m ≤ j

end DegreeBox

namespace DegreeBox.Parts

variable {n : Nat}

/-- Coordinatewise residual copies of each colour, after full cancellation. -/
def Residue (X Y R B : Graph n) : Prop :=
  ∀ e : Edge n, R.count e = X.count e - Y.count e ∧
    B.count e = Y.count e - X.count e

/-- A nonempty alternating closed walk in the residual copies, starting in red. -/
def Trail (R B : Graph n) : Prop :=
  ∃ (a : Fin n) (w : List (Fin n)),
    w.length % 2 = 1 ∧ Clean (walk a w a) ∧ Apart R B ∧
    R = evens (walk a w a) ∧ B = odds (walk a w a)

/-- Partition each list of copies by permutations into k paired parts of type Q. -/
def Pieces (Q : Graph n → Graph n → Prop) : Nat → Graph n → Graph n → Prop
  | 0, R, B => R = [] ∧ B = []
  | k + 1, R, B => ∃ A D S T : Graph n, R.Perm (A ++ S) ∧ B.Perm (D ++ T) ∧
      Q A D ∧ Pieces Q k S T

/-- The maximum must be attained. -/
def Top (P : Nat → Prop) (p : Nat) : Prop :=
  P p ∧ ∀ q, P q → q ≤ p

/-- The two residual lists have a common decomposition into k paired parts. -/
def Attains (Q : Graph n → Graph n → Prop) (X Y : Graph n) (k : Nat) : Prop :=
  ∃ R B, Residue X Y R B ∧ Pieces Q k R B

/-- The greatest number of alternating closed trails in a partition of the discrepancy. -/
def IsP (X Y : Graph n) (p : Nat) : Prop :=
  Top (Attains Trail X Y) p

end DegreeBox.Parts

namespace DegreeBox

variable {n : Nat}

/-- Two odd closed trails in the original widths, with only the root shared
    and no support edge joining nonroot vertices on the two sides. -/
def SplitOdd (c : Caps n) (a : Fin n) (u v : List (Fin n)) : Prop :=
  u.length % 2 = 0 ∧ v.length % 2 = 0 ∧
  Fits c (walk a u a ++ walk a v a) ∧
  ∀ s ∈ u, s ≠ a → ∀ t ∈ v, t ≠ a → s ≠ t ∧ c (edge s t) = 0

/-- Every long simple even cycle has an odd-distance chord, and every
    one-root pair of odd closed trails has a crossing edge. -/
def Criteria (c : Caps n) : Prop :=
  (∀ a w, ¬ Hole c a w) ∧ (∀ a u v, ¬ SplitOdd c a u v)

/-- All degree fibres of this state space are connected. -/
def Connected (P : Graph n → Prop) : Prop :=
  ∀ X Y, P X → P Y → Same X Y → Reach P X Y

/-- Both shortest lengths equal half the full discrepancy minus the
    largest number of alternating closed trails. The unrestricted state
    space Clean has all the same labels and no multiplicity bounds. -/
def Isometric (P : Graph n → Prop) : Prop :=
  ∀ X Y, P X → P Y → Same X Y →
    ∃ p, Parts.IsP X Y p ∧ Dist P X Y (full X Y / 2 - p) ∧
      Dist Clean X Y (full X Y / 2 - p)

/-- Some c means finite residual width c. None means no upper bound. -/
abbrev Limits (n : Nat) := Edge n → Option Nat

/-- A mixed box uses the lower multiset even at unbounded coordinates. -/
def InMixed (L : Graph n) (C : Limits n) (X : Graph n) : Prop :=
  Clean X ∧ ∀ e, L.count e ≤ X.count e ∧
    ∀ k, C e = some k → X.count e ≤ L.count e + k

/-- Replace every infinite width by m, keeping the finite widths intact. -/
def cap (C : Limits n) (m : Nat) : Caps n := fun e => (C e).getD m

/-- Test all finite trails. Each has a finite common bound on the
    numbers of copies it uses at the unbounded pairs. A positive
    replacement bound keeps the support graph unchanged. -/
def MixedCriteria (C : Limits n) : Prop :=
  ∀ j, Criteria (cap C (j + 2))

/-- For finite upper bounds, universal connectivity, preservation of unrestricted
    distance with the alternating-trail formula, and the structural tests agree.
    Capping every width at two preserves these tests. -/
theorem finite_isometry {n : Nat} (L : Graph n) (c : Caps n) (hL : Clean L) :
    (Connected (InBox L c) ↔ Isometric (InBox L c)) ∧
    (Isometric (InBox L c) ↔ Criteria c) ∧
    (Criteria c ↔ Criteria (fun e => min (c e) 2)) := by
  sorry

/-- With arbitrary infinite upper bounds, the exact distance formula on all
    fibres is still equivalent to the tests, determined by widths capped at two. -/
theorem mixed_isometry {n : Nat} (L : Graph n) (C : Limits n) (hL : Clean L) :
    (Isometric (InMixed L C) ↔ MixedCriteria C) ∧
    (MixedCriteria C ↔ Criteria (fun e => min (cap C 2 e) 2)) := by
  sorry

/-- A pair of odd closed trails in the box truncated at two copies.
    Both start at a and may return there internally. Outside a the
    vertex sets are disjoint, with no support edge between them. -/
def Separated (c : Caps n) (a : Fin n) (u v : List (Fin n)) : Prop :=
  u.length % 2 = 0 ∧ v.length % 2 = 0 ∧
  Fits (fun e => min (c e) 2) (walk a u a ++ walk a v a) ∧
  ∀ s ∈ u, s ≠ a → ∀ t ∈ v, t ≠ a → s ≠ t ∧ c (edge s t) = 0

/-- At least one of the two obstruction families has a witness within the budget. -/
def Obstruction (c : Caps n) (k : Nat) : Prop :=
  (∃ a w, Hole c a w ∧ w.length + 1 ≤ k) ∨
  (∃ a u v, Separated c a u v ∧ u.length + v.length + 2 ≤ k)

/-- A disconnected pair in some degree fibre of the original box. -/
def Disconnected (L : Graph n) (c : Caps n) (k : Nat) : Prop :=
  ∃ X Y, InBox L c X ∧ InBox L c Y ∧ Same X Y ∧
    ¬ Reach (InBox L c) X Y ∧ full X Y ≤ k

/-- Across all labelled degree vectors, a disconnected pair with full
    discrepancy at most k exists exactly when a cycle or a pair of
    separated trails of total length at most k exists. -/
theorem first_disconnection {n : Nat} (L : Graph n) (c : Caps n) (hL : Clean L) (k : Nat) :
    Disconnected L c k ↔ Obstruction c k := by
  sorry

/-- Empty families, the first finite discrepancy, truncation at two, and
    monotonicity under widening with unchanged positive support. -/
theorem layer_consequences {n : Nat} (L : Graph n) (c : Caps n) (hL : Clean L) :
    ((∀ X Y, InBox L c X → InBox L c Y → Same X Y → Reach (InBox L c) X Y) ↔
      ¬ ∃ k, Obstruction c k) ∧
    (∀ k, Disconnected L c k → (∀ m, m < k → ¬ Disconnected L c m) →
      6 ≤ k ∧ k % 2 = 0) ∧
    (∀ k, Disconnected L (fun e => min (c e) 2) k ↔ Disconnected L c k) ∧
    (∀ d : Caps n, (∀ e : Edge n, e.1.val < e.2.val →
      c e ≤ d e ∧ (0 < c e ↔ 0 < d e)) →
      ∀ k, Disconnected L c k → Disconnected L d k) := by
  sorry

end DegreeBox

/-!
# The six labels in Figure 1 and a saturated alternative

In Figure 1 of Ogawa, Hara and Takemura (2013, p. 195), start at
the top and number the vertices clockwise. Label i in the figure
description is represented by i - 1 in Fin 6.
-/

namespace DegreeBox.Figure

/-- Unit capacities on the octahedron, zero on the pairs 14, 25, 36. -/
def box : Caps 6 := fun e =>
  if e ∈ ([(0,1),(0,2),(0,4),(0,5),(1,2),(1,3),(1,5),(2,3),(2,4),(3,4),(3,5),(4,5)] :
    Graph 6) then 1 else 0

/-- Edges 16, 23, 45. -/
def first : Graph 6 := [(1,2),(3,4),(0,5)]

/-- Edges 12, 34, 56. -/
def second : Graph 6 := [(0,1),(2,3),(4,5)]

/-- Common edges 26 and 35 in the two printed states. -/
def printed : Graph 6 := [(1,5),(2,4)]

/-- Full triangle 13, 15, 35 giving the replacement states. -/
def saturated : Graph 6 := [(0,2),(0,4),(2,4)]

/-- Both states are allowed, their labelled degrees agree, and
    their full discrepancy is six. -/
def pairInBox (U : Graph 6) : Prop :=
  Fits box (U ++ first) ∧ Fits box (U ++ second) ∧
  Same (U ++ first) (U ++ second) ∧ full (U ++ first) (U ++ second) = 6

/-- Three legal switches join the printed states. With the full
    triangle in place of their common edges the states are disconnected. -/
theorem figure_one :
    pairInBox printed ∧
    (∃ P Q, Fits box P ∧ Fits box Q ∧ Switch (printed ++ first) P ∧
      Switch P Q ∧ Switch Q (printed ++ second)) ∧
    Reach (Fits box) (printed ++ first) (printed ++ second) ∧
    pairInBox saturated ∧ ¬ Reach (Fits box) (saturated ++ first) (saturated ++ second) := by
  sorry

end DegreeBox.Figure
