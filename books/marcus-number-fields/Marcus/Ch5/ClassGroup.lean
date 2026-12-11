import Mathlib

/-!
# Marcus, Chapter 5 — finiteness of the ideal class group (`T35`, `T35.C1`)

`T35` gives a constant `λ > 0` (we may take Minkowski's constant, via Mathlib) such that every
nonzero ideal `I` of `𝓞 K` contains `α ≠ 0` with `|N(α)| ≤ λ ‖I‖`; `T35.C1` deduces, for *any*
such `λ`, that every ideal class contains an integral ideal of norm `≤ λ`, and that the class group
is finite.

Norms: `N(α)` is `Algebra.norm ℤ α ∈ ℤ` for `α ∈ 𝓞 K`, and `‖I‖` is `Ideal.absNorm I`.
-/

open NumberField NumberField.InfinitePlace Module
open scoped nonZeroDivisors Real

namespace Marcus

variable (K : Type*) [Field K] [NumberField K]

namespace Aux.ch5

/-- Minkowski's bound for integral ideals: a nonzero ideal `I` of `𝓞 K` contains `α ≠ 0` with
`|N(α)| ≤ (n!/nⁿ) (4/π)^s ‖I‖ √|d_K|` (Mathlib's fractional-ideal version, specialised). -/
theorem exists_ne_zero_mem_ideal_norm_le (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ∃ α ∈ I, α ≠ 0 ∧ |(Algebra.norm ℤ α : ℝ)| ≤
      (finrank ℚ K).factorial / (finrank ℚ K : ℝ) ^ (finrank ℚ K) *
        (4 / π) ^ nrComplexPlaces K * Ideal.absNorm I * √|(discr K : ℝ)| := by
  have hI' : I ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero hI
  obtain ⟨_, ⟨a, ha, rfl⟩, h_nz, h_nm⟩ :=
    exists_ne_zero_mem_ideal_of_norm_le_mul_sqrt_discr K (FractionalIdeal.mk0 K ⟨I, hI'⟩)
  refine ⟨a, ha, ?_, ?_⟩
  · rintro rfl
    exact h_nz (by simp)
  · rw [FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm] at h_nm
    have hn : ((Algebra.norm ℤ a : ℤ) : ℚ) = Algebra.norm ℚ ((a : 𝓞 K) : K) :=
      Algebra.coe_norm_int a
    have key : |(Algebra.norm ℤ a : ℝ)| = |((Algebra.norm ℚ ((a : 𝓞 K) : K) : ℚ) : ℝ)| := by
      rw [← hn]; push_cast; rfl
    rw [key]
    convert h_nm using 1
    · simp
    · push_cast
      ring

end Aux.ch5

/-- **`T35`** — Marcus, Theorem 35 (p. 91).
There is a constant `λ > 0`, depending only on `K`, such that every nonzero ideal `I` of `𝓞 K`
contains a nonzero `α` with `|N(α)| ≤ λ ‖I‖`. -/
theorem T35 : ∃ c : ℝ, 0 < c ∧ ∀ I : Ideal (𝓞 K), I ≠ ⊥ →
    ∃ α ∈ I, α ≠ 0 ∧ |(Algebra.norm ℤ α : ℝ)| ≤ c * Ideal.absNorm I := by
  refine ⟨(finrank ℚ K).factorial / (finrank ℚ K : ℝ) ^ (finrank ℚ K) *
    (4 / π) ^ nrComplexPlaces K * √|(discr K : ℝ)|, ?_, fun I hI => ?_⟩
  · have hd : (0 : ℝ) < |(discr K : ℝ)| := by
      rw [abs_pos]; exact_mod_cast discr_ne_zero K
    have hn : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
    positivity
  · obtain ⟨α, hα, h0, hle⟩ := Aux.ch5.exists_ne_zero_mem_ideal_norm_le K I hI
    exact ⟨α, hα, h0, hle.trans_eq (by ring)⟩

/-- **`T35.C1`** — Marcus, Theorem 35, Corollary 1 (p. 91).
For any constant `λ` as in `T35`, every ideal class contains a nonzero integral ideal `J` with
`‖J‖ ≤ λ`; and the ideal class group of `𝓞 K` is finite. -/
theorem T35.C1 (c : ℝ) (hc : ∀ I : Ideal (𝓞 K), I ≠ ⊥ →
      ∃ α ∈ I, α ≠ 0 ∧ |(Algebra.norm ℤ α : ℝ)| ≤ c * Ideal.absNorm I) :
    (∀ C : ClassGroup (𝓞 K), ∃ J : (Ideal (𝓞 K))⁰,
      ClassGroup.mk0 J = C ∧ (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) ≤ c) ∧
    Finite (ClassGroup (𝓞 K)) := by
  refine ⟨fun C => ?_, inferInstance⟩
  obtain ⟨J, hJ⟩ := ClassGroup.mk0_surjective C⁻¹
  obtain ⟨a, ha, h_nz, h_nm⟩ := hc J (nonZeroDivisors.coe_ne_zero J)
  obtain ⟨I₀, hI⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr ha)
  have hI0 : I₀ ≠ 0 := by
    rintro rfl
    rw [mul_zero, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] at hI
    exact h_nz hI
  let I : (Ideal (𝓞 K))⁰ := ⟨I₀, mem_nonZeroDivisors_iff_ne_zero.mpr hI0⟩
  refine ⟨I, ?_, ?_⟩
  · suffices ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹ by rw [this, hJ, inv_inv]
    exact ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨a, h_nz, by rw [mul_comm, hI]⟩
  · have h1 : (Ideal.absNorm (Ideal.span {a}) : ℝ) = |(Algebra.norm ℤ a : ℝ)| := by
      rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
    rw [hI, map_mul, Nat.cast_mul] at h1
    have hJpos : (0 : ℝ) < Ideal.absNorm (J : Ideal (𝓞 K)) := by
      exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors J
    rw [← h1, mul_comm c] at h_nm
    exact le_of_mul_le_mul_left h_nm hJpos

end Marcus
