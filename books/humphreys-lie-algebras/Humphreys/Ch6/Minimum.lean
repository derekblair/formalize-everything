import Humphreys.Ch6.Degrees

/-! # Exercise 24.2. The minimum in fundamental coordinates

In the Weyl formula all denominators are fixed. Rows of c are the
positive coroots, including the coordinate vectors. In the simple case
every nonzero highest weight gives a faithful representation. For a
product of two rank-one factors the condition is instead that both
coordinates be nonzero, since a zero coordinate makes that whole
factor act trivially. -/
namespace HumphreysCh6
open Finset
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]

def degreeNumerator (c : J → I → ℕ) (m : I → ℕ) :=
  ∏ j, ∑ i, c j i * (m i + 1)

/-- Guarded minimum principle for the Weyl product. -/
theorem minimum_nonzero (c : J → I → ℕ)
    (positive : ∀ j, ∃ i, 0 < c j i)
    (simple : ∀ i, ∃ j, c j = Pi.single i 1)
    (m : I → ℕ) (hm : m ≠ 0)
    (least : ∀ n : I → ℕ, n ≠ 0 → degreeNumerator c m ≤ degreeNumerator c n) :
    ∃ i, m = Pi.single i 1 := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
  let n : I → ℕ := Pi.single i 1
  have hn : n ≠ 0 := by intro h; simpa [n] using congrFun h i
  have hle : ∀ a, n a ≤ m a := by
    intro a
    by_cases h : a = i
    · subst a; simpa [n] using Nat.one_le_iff_ne_zero.mpr hi
    simp [n, Pi.single_eq_of_ne h]
  refine ⟨i, ?_⟩
  change m = n
  by_contra h
  obtain ⟨a,ha⟩ := Function.ne_iff.mp h
  obtain ⟨j,hj⟩ := simple a
  apply (least n hn).not_gt
  unfold degreeNumerator
  rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ (fun t =>
    ∑ u, c t u * (m u + 1)) (mem_univ j)]
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right _ _) (Nat.mul_le_mul_left _ _)
  · simp only [hj, Pi.single_apply, ite_mul, zero_mul, one_mul, sum_ite_eq', mem_univ,
      ite_true]
    exact Nat.succ_lt_succ (lt_of_le_of_ne (hle a) (Ne.symm ha))
  · refine prod_pos fun t _ => ?_
    obtain ⟨u,hu⟩ := positive t
    exact lt_of_lt_of_le (Nat.mul_pos hu (Nat.succ_pos (n u)))
      (single_le_sum (f := fun v => c t v * (n v + 1)) (fun _ _ => Nat.zero_le _) (mem_univ u))
  · exact prod_le_prod fun t _ => sum_le_sum fun u _ =>
      Nat.mul_le_mul_left _ (Nat.succ_le_succ (hle u))

/-- In A₁ × A₁ the least faithful pair is (1,1), of degree four.
Neither of the two fundamental weights is faithful. -/
theorem minimum_pair :
    (∀ m n : ℕ, 0 < m → 0 < n → 4 ≤ (m+1)*(n+1)) ∧
    ((1:ℕ)+1)*(1+1) = 4 ∧
    ((1,1) : ℕ × ℕ) ∉ ({(1,0),(0,1)} : Set (ℕ × ℕ)) := by
  refine ⟨fun m n hm hn => ?_, rfl, by simp⟩
  exact Nat.mul_le_mul (show 2 ≤ m+1 by omega) (show 2 ≤ n+1 by omega)
/-- The printed minimization works when all fundamental representations
are faithful and the zero weight is excluded. Compare the Weyl numerators
after cancelling the common positive denominator. -/
theorem minimum_faithful (c : J → I → ℕ)
    (positive : ∀ j, ∃ i, 0 < c j i)
    (simple : ∀ i, ∃ j, c j = Pi.single i 1)
    (faithful : (I → ℕ) → Prop) (zero : ¬ faithful 0)
    (fund : ∀ i, faithful (Pi.single i 1))
    (m : I → ℕ) (hm : faithful m)
    (least : ∀ n, faithful n → degreeNumerator c m ≤ degreeNumerator c n) :
    ∃ i, m = Pi.single i 1 := by
  apply minimum_nonzero c positive simple m (fun h => zero (h ▸ hm))
  intro n hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  refine le_trans (least _ (fund i)) (prod_le_prod fun j _ => sum_le_sum fun a _ =>
    Nat.mul_le_mul_left _ (Nat.succ_le_succ ?_))
  by_cases ha : a = i
  · subst a; simpa using Nat.one_le_iff_ne_zero.mpr hi
  simp [Pi.single_eq_of_ne ha]

end HumphreysCh6
