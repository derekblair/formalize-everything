module

public import Humphreys.Ch6.Diagrams
public import Mathlib.Data.Finset.Range

/-! # Exercise 24.3. Two independent checks of Table 1 -/
public section
namespace HumphreysCh6

/-- In the simple root basis a partition of (u,v) is determined by
the multiplicity z of the nonsimple root. -/
theorem exercise_24_3_partition (u v z : ℕ) :
    (∃ x y : ℕ, x+z = u ∧ y+z = v) ↔ z ∈ Finset.range (min u v + 1) := by
  rw [Finset.mem_range]
  constructor
  · rintro ⟨x,y,hx,hy⟩; omega
  · intro h; exact ⟨u-z,v-z, by omega, by omega⟩

/-- Convert from fundamental coordinates. The two numerators have
denominator three. Non-lattice points have no partitions. -/
def partitionsA (p : Point) : ℤ :=
  let x := 2*p.1+p.2
  let y := p.1+2*p.2
  if x % 3 = 0 ∧ y % 3 = 0 then max 0 (min (x/3) (y/3) + 1) else 0

def kostantA (p q : Point) : ℤ :=
  let f := fun x : Point => partitionsA (x.1-q.1-1, x.2-q.2-1)
  let a := alternating 1 p
  (a.1.map f).sum - (a.2.map f).sum

set_option maxHeartbeats 1000000 in
theorem exercise_24_3 : WeylIdentity 1 (1,3) exampleOne ∧
    exampleOne.all (fun row => kostantA (1,3) row.1 == (row.2 : ℤ)) = true := by
  refine ⟨?_, by decide⟩
  apply bySorting
  decide +kernel
end HumphreysCh6
