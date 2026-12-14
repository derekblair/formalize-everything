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

theorem lemma_21_2a (x y : A) (h : ⁅x, y⁆ = 0) (k : ℕ) :
    ⁅x, y ^ (k+1)⁆ = 0 := by
  rw [Ring.lie_def, sub_eq_zero] at h ⊢
  exact (Commute.pow_right h _).eq

theorem lemma_21_2b (h y : A) (a : ℤ) (hy : ⁅h, y⁆ = a • y) (k : ℕ) :
    ⁅h, y ^ (k+1)⁆ = (k+1) • (a • y ^ (k+1)) := by
  induction k with
  | zero => simpa using hy
  | succ k ih =>
    rw [pow_succ y (k+1), Ring.lie_def, mul_assoc, ← mul_assoc h, ← mul_assoc (y ^ _),
      ← sub_add_sub_cancel (h * y ^ (k+1) * y) (y ^ (k+1) * h * y),
      ← sub_mul, ← Ring.lie_def, ih, mul_assoc, mul_assoc, ← mul_sub, ← Ring.lie_def, hy,
      smul_mul_assoc, smul_mul_assoc, mul_smul_comm, succ_nsmul _ (k+1)]

theorem lemma_21_2c (x y h : A) (hxy : ⁅x, y⁆ = h) (hhy : ⁅h, y⁆ = -2 * y) (k : ℕ) :
    ⁅x, y ^ (k+1)⁆ = (k+1) • (y ^ k * (h - k)) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    have hcomm : h * y = y * h + -2 * y := by
      rw [Ring.lie_def] at hhy
      rw [add_comm, ← hhy, sub_add_cancel]
    have step : ⁅x, y ^ (k+1+1)⁆ = ⁅x, y ^ (k+1)⁆ * y + y ^ (k+1) * ⁅x, y⁆ := by
      rw [pow_succ y (k+1)]
      simp only [Ring.lie_def]
      noncomm_ring
    rw [step, ih, hxy, smul_mul_assoc, mul_assoc, sub_mul, hcomm, pow_succ y k]
    simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, (Nat.cast_commute k y).eq]
    noncomm_ring
    rw [← mul_assoc (y ^ k) y (k : A), ← (Nat.cast_commute k (y ^ k * y)).eq]
    abel

end HumphreysCh6
