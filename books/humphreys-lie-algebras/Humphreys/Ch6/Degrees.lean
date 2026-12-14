import Humphreys.Ch6.Formulas

/-! # Exercise 24.7. Evaluating the product over positive coroots

For the rank-two systems each list gives the positive coroots in the
simple coroot basis. In type B the second root is short, in G the first.
For C the orthogonal coordinates of λ are the tail sums of its fundamental
coordinates. The positive coroots are eᵢ and eᵢ ± eⱼ for i < j. -/
namespace HumphreysCh6
open Module TauCeti

theorem exercise_24_7_coefficients {ι K M N : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [Finite ι]
    (P : RootPairing ι K M N) [P.IsCrystallographic] (b : P.Base) (i : ι) :
    P.coroot i = ∑ j : b.flip.support,
      b.flip.toWeightBasisInt.repr (P.flip.rootSpanMem ℤ i) j • P.coroot j := by
  classical
  have h := congrArg Subtype.val
    (b.flip.toWeightBasisInt.sum_repr (P.flip.rootSpanMem ℤ i))
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower,
    RootPairing.Base.coe_toWeightBasisInt_apply] at h
  exact h.symm

def rankTwoDegree (roots : List (ℚ × ℚ)) (m n : ℚ) :=
  (roots.map fun c => (c.1*(m+1) + c.2*(n+1)) / (c.1+c.2)).prod

theorem exercise_24_7_A (m n : ℚ) :
    rankTwoDegree [(1,0),(0,1),(1,1)] m n = (m+1)*(n+1)*(m+n+2)/2 := by
  norm_num [rankTwoDegree]; ring

theorem exercise_24_7_B (m n : ℚ) :
    rankTwoDegree [(1,0),(0,1),(1,1),(2,1)] m n =
      (m+1)*(n+1)*(m+n+2)*(2*m+n+3)/6 := by
  norm_num [rankTwoDegree]; ring

theorem exercise_24_7_G (m n : ℚ) :
    rankTwoDegree [(1,0),(0,1),(1,1),(1,2),(1,3),(2,3)] m n =
      (m+1)*(n+1)*(m+n+2)*(m+2*n+3)*(m+3*n+4)*(2*m+3*n+5)/120 := by
  norm_num [rankTwoDegree]; ring

def tailWeight {r : ℕ} (m : Fin r → ℚ) (i : Fin r) := ∑ j ∈ Finset.Ici i, m j

theorem exercise_24_7_C {r : ℕ} (m : Fin r → ℚ) :
    let d := fun i : Fin r => (r : ℚ) - i.val
    let x := fun i => tailWeight m i + d i
    (∏ i, x i / d i) * (∏ i, ∏ j ∈ Finset.Ioi i,
        ((x i - x j) / (d i - d j)) * ((x i + x j) / (d i + d j))) =
    (∏ i, x i / d i) * (∏ i, ∏ j ∈ Finset.Ioi i,
        (x i ^ 2 - x j ^ 2) / (d i ^ 2 - d j ^ 2)) := by
  dsimp only
  congr 1
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  rw [div_mul_div_comm]; congr 1 <;> ring
end HumphreysCh6
