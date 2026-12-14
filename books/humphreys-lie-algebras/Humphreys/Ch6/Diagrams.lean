module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Tactic.Ring

/-! # Rank-two weight diagrams

Weights are pairs of fundamental coordinates, with the short root first
when lengths differ. A diagram is a list of dominant representatives and
multiplicities. Expansion gives one entry per basis vector. Alternants
are represented by two lists, one for each sign. Comparison after moving
negative terms across the equality is equality of multisets of exponents.
-/
@[expose] public section
namespace HumphreysCh6
abbrev Point := ℤ × ℤ
abbrev Diagram := List (Point × ℕ)

def reflect₁ (p : Point) : Point := (-p.1, p.2 + p.1)
def reflect₂ (k : ℤ) (p : Point) : Point := (p.1 + k * p.2, -p.2)

def rotations (k : ℤ) (p : Point) : List Point :=
  let r := reflect₁ ∘ reflect₂ k
  let a := r p
  let b := r a
  let c := r b
  let d := r c
  if k = 1 then [p,a,b] else if k = 2 then [p,a,b,c] else [p,a,b,c,d,r d]

def orbit (k : ℤ) (p : Point) := (rotations k p ++ rotations k (reflect₁ p)).eraseDups

def expand (k : ℤ) (D : Diagram) : List Point :=
  D.flatMap fun (p,n) => (orbit k p).flatMap fun q => List.replicate n q

def exampleOne : Diagram := [((1,3),1), ((2,1),1), ((0,2),2), ((1,0),2)]
def figureOne : Diagram := [((4,3),1), ((2,4),1), ((0,5),1), ((5,1),1),
  ((3,2),2), ((1,3),2), ((4,0),2), ((2,1),3), ((0,2),3), ((1,0),4)]
def hexagon : Diagram := [((2,2),1), ((3,0),1), ((0,3),1), ((1,1),2), ((0,0),3)]
def tableTwo : Diagram := [((1,2),1), ((4,0),1), ((2,1),2), ((0,2),2), ((3,0),3),
  ((1,1),5), ((2,0),7), ((0,1),7), ((1,0),10), ((0,0),10)]

/-- Each row is a full orbit. The two generating reflections preserve
each row and the multiplicities read from Table 1 are constant on it. -/
def rowCheck (k : ℤ) (D : Diagram) : Bool :=
  D.all fun (p,n) => (orbit k p).all fun x =>
    (orbit k p).contains (reflect₁ x) && (orbit k p).contains (reflect₂ k x) &&
    (expand k D).count x == n

theorem exercise_22_3 : rowCheck 1 exampleOne = true ∧
    exampleOne.map (fun x => (orbit 1 x.1).length) = [6,6,3,3] ∧
    (expand 1 exampleOne).length = 24 := by decide

set_option maxRecDepth 4096 in
theorem exercise_22_6 : tableTwo.map (fun x => (orbit 3 x.1).length) =
    [12,6,12,6,6,12,6,6,6,1] ∧ (expand 3 tableTwo).length = 286 := by decide +kernel

def plusPoint (p q : Point) : Point := (p.1+q.1,p.2+q.2)
def convolve (xs ys : List Point) := xs.flatMap fun x => ys.map (plusPoint x)

def beforePoint (a b : Point) : Bool :=
  if a.1 = b.1 then decide (a.2 ≤ b.2) else decide (a.1 < b.1)

def alternating (k : ℤ) (p : Point) : List Point × List Point :=
  let q := plusPoint p (1,1)
  (rotations k q, rotations k (reflect₁ q))

/-- A character times the Weyl denominator equals the shifted numerator. -/
def WeylIdentity (k : ℤ) (p : Point) (D : Diagram) : Prop :=
  let den := alternating k (0,0)
  let num := alternating k p
  (convolve (expand k D) den.1 ++ num.2).Perm (convolve (expand k D) den.2 ++ num.1)

def putPoint (p : Point) : List Point → List Point
  | [] => [p]
  | q :: qs => if beforePoint p q then p :: q :: qs else q :: putPoint p qs

def sortPoints : List Point → List Point
  | [] => []
  | p :: ps => putPoint p (sortPoints ps)

private theorem putPerm (p : Point) (xs : List Point) : (putPoint p xs).Perm (p :: xs) := by
  induction xs with
  | nil => exact .refl _
  | cons q qs ih =>
    rw [putPoint]
    split
    · exact .refl _
    exact (ih.cons q).trans (.swap _ _ _)

private theorem sortPerm (x : List Point) : (sortPoints x).Perm x := by
  induction x with
  | nil => exact .refl _
  | cons p ps ih => exact (putPerm p _).trans (ih.cons _)

theorem bySorting {x y : List Point} (h : sortPoints x = sortPoints y) : x.Perm y :=
  (sortPerm x).symm.trans (by rw [h]; exact sortPerm y)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem exercise_22_4 : WeylIdentity 1 (4,3) figureOne := by
  apply bySorting
  decide +kernel


/-- Six times the squared norm, in the normalization of Example 1. -/
def normSix (p : Point) := 2 * (p.1 ^ 2 + p.2 ^ 2 + p.1 * p.2)

/-- The sum for one positive root. The maximum coordinate sum is four
in this diagram. Each positive root increases that sum by at least one. -/
def stringSum (x α : Point) (pairing : ℤ) : ℤ :=
  ([1,2,3,4] : List ℤ).map (fun j =>
    let y := plusPoint x (j*α.1, j*α.2)
    6 * (pairing + 2*j) * ((expand 1 hexagon).count y : ℤ)) |>.sum

def freudenthalCheck (x : Point) (m : ℕ) : Bool :=
  (normSix (3,3) - normSix (plusPoint x (1,1))) * (m : ℤ) ==
    stringSum x (2,-1) x.1 + stringSum x (-1,2) x.2 + stringSum x (1,1) (x.1+x.2)

set_option maxHeartbeats 1200000 in
theorem exercise_22_5 :
    hexagon.all (fun row => freudenthalCheck row.1 row.2) = true ∧
    (expand 1 hexagon).length = 27 ∧ (expand 1 hexagon).count (0,0) = 3 ∧
    WeylIdentity 1 (2,2) hexagon := by
  refine ⟨by decide +kernel, by decide, by decide, ?_⟩
  apply bySorting
  decide +kernel

/-- With short root first the outer orbit has size eight. The four
inner points have multiplicity two. In the book's B₂ order swap axes. -/
def squareDiagram : Diagram := [((1,1),1), ((1,0),2)]

set_option maxHeartbeats 1200000 in
theorem exercise_21_2 : WeylIdentity 2 (1,1) squareDiagram ∧
    (expand 2 squareDiagram).length = 16 := by
  refine ⟨?_, by decide⟩
  apply bySorting
  decide +kernel

end HumphreysCh6
