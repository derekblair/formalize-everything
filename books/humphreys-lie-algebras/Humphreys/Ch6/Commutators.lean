module

public import TauCeti.Algebra.Lie.AdjointAction.Basic
public import Mathlib.Tactic.NoncommRing

/-! # Humphreys §21. Commutators in the enveloping algebra

In an associative algebra left multiplication by y splits as ad y plus
right multiplication by y. These operators commute. The identities below
therefore also hold before any choice of representation. -/

public section
attribute [local instance 100] LieRing.ofAssociativeRing

namespace HumphreysCh6
open LieAlgebra Finset
variable {A : Type*} [Ring A]

theorem lemma_21_4 (y z : A) (k : ℕ) :
    ⁅y ^ k, z⁆ = ∑ i ∈ range k,
      k.choose (i+1) • ((ad ℤ A y ^ (i+1)) z * y ^ (k - (i+1))) := by
  let D := ad ℤ A y
  let R : Module.End ℤ A := LinearMap.mulRight ℤ y
  have hc : Commute D R := by
    change D * R = R * D
    ext x
    change ⁅y, x * y⁆ = ⁅y, x⁆ * y
    simp [Ring.lie_def, sub_mul, mul_assoc]
  have hd : D + R = LinearMap.mulLeft ℤ y := by
    ext x
    change ⁅y, x⁆ + x * y = y * x
    simp [Ring.lie_def]
  have h := hc.add_pow k
  rw [hd, LinearMap.pow_mulLeft] at h
  have he := DFunLike.congr_fun h z
  rw [LinearMap.mulLeft_apply, LinearMap.sum_apply] at he
  have he' : y ^ k * z = ∑ i ∈ range (k+1),
      k.choose i • ((D ^ i) z * y ^ (k-i)) := by
    rw [he]
    refine sum_congr rfl fun i _ => ?_
    rw [ (Nat.cast_commute (k.choose i) _).eq.symm, ← nsmul_eq_mul, LinearMap.smul_apply, (hc.pow_pow i (k-i)).eq]
    simp [R, LinearMap.pow_mulRight]
  rw [Ring.lie_def, he', sum_range_succ']
  simp [D]

/-- Exercise 9. Truncate the expansion after the linear term. -/
theorem exercise_21_9_linear (x y : A) (h : ⁅y, ⁅x, y⁆⁆ = 0) (k : ℕ) :
    ⁅x, y ^ (k+1)⁆ = (k+1) • (⁅x, y⁆ * y ^ k) := by
  have hh : ⁅y,x⁆ = -⁅x,y⁆ := by rw [Ring.lie_def, Ring.lie_def, neg_sub]
  rw [← lie_skew, lemma_21_4, sum_range_succ', sum_eq_zero]
  · rw [pow_one, ad_apply, hh, neg_mul, smul_neg, zero_add, neg_neg, Nat.choose_one_right, show k+1-(0+1) = k by omega]
  intro i _
  rw [show i+1+1 = i+2 by omega, pow_add, mul_apply_eq_comp, pow_two, mul_apply_eq_comp]
  rw [ad_apply ℤ A y x, hh, map_neg, ad_apply, h]; simp

theorem lemma_21_2a (x y : A) (h : ⁅x, y⁆ = 0) (k : ℕ) :
    ⁅x, y ^ (k+1)⁆ = 0 := by
  rw [exercise_21_9_linear x y (by simp [h])]
  simp [h]

theorem lemma_21_2b (h y : A) (a : ℤ) (hy : ⁅h, y⁆ = a • y) (k : ℕ) :
    ⁅h, y ^ (k+1)⁆ = (k+1) • (a • y ^ (k+1)) := by
  rw [exercise_21_9_linear h y (by rw [hy, lie_smul, lie_self, smul_zero]), hy, smul_mul_assoc, pow_succ']

/-- Only the quadratic correction survives for a pair of opposite generators. -/
theorem exercise_21_9_quadratic (x y h : A) (hxy : ⁅x, y⁆ = h) (hhy : ⁅h, y⁆ = -2 * y)
    (k : ℕ) :
    ⁅x, y ^ (k+2)⁆ = (k+2) • (h * y ^ (k+1)) + ((k+2)*(k+1)) • y ^ (k+1) := by
  have h1 : (ad ℤ A y) x = -h := by change ⁅y,x⁆ = -h; rw [← hxy, Ring.lie_def, Ring.lie_def, neg_sub]
  have h2 : (ad ℤ A y ^ 2) x = -2 * y := by
    rw [pow_two, mul_apply_eq_comp, h1]
    simp [hhy]
  have h3 : (ad ℤ A y ^ 3) x = 0 := by
    rw [pow_succ', mul_apply_eq_comp, h2]
    simp [Ring.lie_def]
    noncomm_ring
  have hc := Nat.add_one_mul_choose_eq (k+1) 1
  rw [Nat.choose_one_right] at hc
  rw [← lie_skew, lemma_21_4, sum_range_succ', sum_range_succ', sum_eq_zero]
  · have ht : -2 * y * y ^ k = -((2 : ℕ) • y ^ (k+1)) := by rw [neg_mul, neg_mul, mul_assoc, ← pow_succ', two_smul, two_mul]
    rw [zero_add, show 0+1+1 = 2 by rfl, h2, Nat.add_sub_cancel, ht, smul_neg, ← mul_smul, ← hc, pow_one, h1, Nat.choose_one_right, show k+2-(0+1) = k+1 by omega, neg_mul, smul_neg, neg_add, neg_neg, neg_neg, add_comm]
  intro i _
  rw [show i + 1 + 1 + 1 = i + 3 by omega, pow_add, mul_apply_eq_comp, h3]
  simp

theorem lemma_21_2c (x y h : A) (hxy : ⁅x, y⁆ = h) (hhy : ⁅h, y⁆ = -2 * y) (k : ℕ) :
    ⁅x, y ^ (k+1)⁆ = (k+1) • (y ^ k * (h - k)) := by
  cases k with
  | zero => simpa
  | succ k =>
    have hb := lemma_21_2b h y (-2) (by simpa using hhy) k
    rw [Ring.lie_def, sub_eq_iff_eq_add] at hb
    rw [exercise_21_9_quadratic x y h hxy hhy k, hb, mul_sub, ← nsmul_eq_mul',
      mul_smul, ← smul_add]
    simp only [neg_smul, two_smul ℤ, smul_neg, smul_add, smul_sub]
    abel

end HumphreysCh6
