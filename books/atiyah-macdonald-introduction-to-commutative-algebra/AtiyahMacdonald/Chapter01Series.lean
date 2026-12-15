module

public import AtiyahMacdonald.Chapter01Exercises
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Data.ZMod.Basic

/-! # Formal power series (Exercise 5) -/

public section

namespace AtiyahMacdonald.Chapter01.Exercises

open PowerSeries

variable {R : Type*} [CommRing R]

theorem seriesJacobson (f : R⟦X⟧) :
    f ∈ Ring.jacobson R⟦X⟧ ↔ constantCoeff f ∈ Ring.jacobson R := by
  simp only [Ring.mem_jacobson_iff, isUnit_iff_constantCoeff, map_add, map_mul, map_one]
  exact ⟨fun h a => by simpa using h (C a), fun h g => h _⟩

theorem seriesMaximal (M : Ideal R⟦X⟧) (hm : M.IsMaximal) :
    (M.comap C).IsMaximal ∧ M = (M.comap C).map C ⊔ Ideal.span {X} := by
  have hx : X ∈ M := by
    have hle : Ring.jacobson R⟦X⟧ ≤ M := by
      rw [← Ideal.jacobson_bot]
      exact sInf_le ⟨bot_le, hm⟩
    exact hle ((seriesJacobson X).mpr (by simp))
  have hc (f : R⟦X⟧) (hf : f ∈ M) : C (constantCoeff f) ∈ M := by
    have hsub : f - C (constantCoeff f) ∈ M := by
      rw [sub_const_eq_X_mul_shift]
      exact M.mul_mem_right _ hx
    simpa using M.sub_mem hf hsub
  constructor
  · refine Ideal.isMaximal_iff.mpr ⟨fun h => hm.isPrime.one_notMem (by
      simpa using (show C (1 : R) ∈ M from h)), ?_⟩
    intro J a hJ ha haJ
    have h := (Ideal.isMaximal_iff.mp hm).2 (J.comap constantCoeff) (C a)
      (fun f hf => hJ (hc f hf)) ha (by simpa using haJ)
    simpa using h
  · refine le_antisymm (fun f hf => ?_) (sup_le
      (Ideal.map_le_iff_le_comap.mpr le_rfl) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)))
    have h₁ : C (constantCoeff f) ∈ (M.comap C).map C :=
      Ideal.mem_map_of_mem _ (hc f hf : constantCoeff f ∈ M.comap C)
    have h₂ : f - C (constantCoeff f) ∈ Ideal.span {X} := by
      rw [Ideal.mem_span_singleton, X_dvd_iff]
      simp
    exact Submodule.mem_sup.mpr ⟨_, h₁, _, h₂, add_sub_cancel ..⟩

theorem exercise05 (f : R⟦X⟧) :
    (IsUnit f ↔ IsUnit (constantCoeff f)) ∧
    (IsNilpotent f → ∀ n, IsNilpotent (coeff n f)) ∧
    (f ∈ Ring.jacobson R⟦X⟧ ↔ constantCoeff f ∈ Ring.jacobson R) ∧
    (∀ M : Ideal R⟦X⟧, M.IsMaximal →
      (M.comap C).IsMaximal ∧ M = (M.comap C).map C ⊔ Ideal.span {X}) ∧
    (∀ P : Ideal R, P.IsPrime → ∃ Q : Ideal R⟦X⟧, Q.IsPrime ∧ Q.comap C = P) := by
  refine ⟨isUnit_iff_constantCoeff, ?_, seriesJacobson f, seriesMaximal, ?_⟩
  · intro h n
    rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
    intro P hp
    have : P.IsPrime := hp
    have he := (h.map (PowerSeries.map (Ideal.Quotient.mk P))).eq_zero
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, he, map_zero]
  · intro P hp
    refine ⟨P.comap constantCoeff, hp.comap _, ?_⟩
    ext
    simp

/-- In component n only the monomial 2 X^n survives, modulo 2^(n+1). -/
theorem exercise05Converse :
    ∃ f : (∀ n : ℕ, ZMod (2 ^ (n + 1)))⟦X⟧,
      (∀ n, IsNilpotent (coeff n f)) ∧ ¬ IsNilpotent f := by
  let A := fun n : ℕ => ZMod (2 ^ (n + 1))
  let f : (∀ n, A n)⟦X⟧ := mk fun i n => if i = n then 2 else 0
  refine ⟨f, fun n => ⟨n + 1, ?_⟩, ?_⟩
  · funext i
    rw [Pi.pow_apply, Pi.zero_apply, show coeff n f = _ from coeff_mk n _]
    by_cases h : n = i
    · subst i
      simp only [ite_true]
      exact_mod_cast (ZMod.natCast_eq_zero_iff (2 ^ (n + 1)) (2 ^ (n + 1))).mpr dvd_rfl
    · simp [h]
  · rintro ⟨n, hn⟩
    let π := Pi.evalRingHom A n
    have he : PowerSeries.map π f = C (2 : A n) * X ^ n := by
      ext i
      rw [coeff_map, coeff_C_mul_X_pow]
      simp [π, f]
    have hz := congrArg (PowerSeries.map π) hn
    rw [map_pow, map_zero, he, mul_pow, ← map_pow, ← pow_mul] at hz
    have hc := congrArg (coeff (n * n) (R := A n)) hz
    simp only [coeff_C_mul_X_pow, ↓reduceIte, map_zero] at hc
    have hd : 2 ^ (n + 1) ∣ (2 : ℕ) ^ n := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      simpa [A] using hc
    exact (not_le.mpr (pow_lt_pow_right₀ (by decide : (1 : ℕ) < 2) (Nat.lt_succ_self n)))
      (Nat.le_of_dvd (by positivity) hd)

end AtiyahMacdonald.Chapter01.Exercises
