import Marcus.Ch6.Defs

/-!
# Marcus, Chapter 6 — the regulator (`X42`, and the determinant part of Theorem 41)

* `X42`: `|det|` of the `(r+s-1)`-minor of the logarithmic matrix does not depend on the
  fundamental system of units nor on the omitted column; `X42.a` (Marcus's exercise on the
  regulator of an arbitrary family of units): `reg(u) = [U : ⟨u, W⟩] · reg(R)`, and
  `reg(u) ≠ 0` exactly when `⟨u⟩` has finite index in `U`.
* `T41.a`: for any family `v₁, …, v_{r+s-1}` spanning the log lattice `Λ_U` over `ℤ`, `reg(R)` is
  the absolute value of the determinant obtained by deleting any column (Marcus's Theorem 41,
  second part, in the second edition).
-/

open NumberField NumberField.InfinitePlace NumberField.Units
open NumberField.Units.dirichletUnitTheorem
open scoped Real

namespace Marcus

namespace Aux.ch6

variable (K : Type*) [Field K] [NumberField K]

/-- If the log vectors of `u` span the log vectors of all units over `ℤ`, then every unit is a
root of unity times a product of powers of the `u i`. -/
theorem exists_torsion_mul_prod_of_span {u : Fin (rank K) → (𝓞 K)ˣ}
    (hspan : ∀ x : (𝓞 K)ˣ, ∃ k : Fin (rank K) → ℤ,
      (fun w : InfinitePlace K ↦ (mult w : ℝ) * Real.log (w x)) =
        ∑ i, k i • fun w : InfinitePlace K ↦ (mult w : ℝ) * Real.log (w (u i))) :
    ∀ x : (𝓞 K)ˣ, ∃ ζ ∈ torsion K, ∃ k : Fin (rank K) → ℤ, x = ζ * ∏ i, u i ^ k i := by
  intro x
  obtain ⟨k, hk⟩ := hspan x
  refine ⟨x * (∏ i, u i ^ k i)⁻¹, ?_, k, (inv_mul_cancel_right x _).symm⟩
  rw [← logEmbedding_eq_zero_iff]
  funext w
  have h := congrFun hk w.1
  simp only [Finset.sum_apply, Pi.smul_apply] at h
  simp only [ofMul_mul, ofMul_inv, map_add, map_neg, ofMul_prod, ofMul_zpow, map_sum, map_zsmul,
    Pi.add_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, logEmbedding_component,
    Pi.zero_apply]
  rw [h, add_neg_cancel]

end Aux.ch6

open Aux.ch6

variable (K : Type*) [Field K] [NumberField K]

open scoped Classical in
/-- **`X42`** — Marcus, Exercise 6.11 (pp. 125–126).
For any two fundamental systems of units `u`, `v`, any omitted places `w₁`, `w₂` and any
indexings, the two `(r+s-1)`-minors of the logarithmic matrices have the same `|det|`, namely
`reg(K)`. -/
theorem X42 (u v : Fin (rank K) → (𝓞 K)ˣ) (hu : IsFundamentalSystem K u)
    (hv : IsFundamentalSystem K v) (w₁ w₂ : InfinitePlace K)
    (e₁ : {w // w ≠ w₁} ≃ Fin (rank K)) (e₂ : {w // w ≠ w₂} ≃ Fin (rank K)) :
    |(logMinor K u w₁ e₁).det| = |(logMinor K v w₂ e₂).det| ∧
      |(logMinor K u w₁ e₁).det| = regulator K := by
  rw [← C6.D2 K u hu w₁ e₁, ← C6.D2 K v hv w₂ e₂]
  exact ⟨rfl, rfl⟩

open scoped Classical in
/-- **`X42`** — Marcus, Exercise 6.11 (pp. 125–126), for an arbitrary family of `r+s-1` units `u`
(Marcus's exercise on `reg(u)`): `reg(u) = [U : ⟨u⟩ W] · reg(K)` (the index is `0` when infinite),
and `reg(u) ≠ 0` exactly when `⟨u⟩` has finite index in `U`. Here `reg(u)` is Mathlib's
`regOfFamily u`, the `|det|` of any `(r+s-1)`-minor of the log matrix of `u`. -/
theorem X42.a (u : Fin (rank K) → (𝓞 K)ˣ) :
    regOfFamily u = (Subgroup.closure (Set.range u) ⊔ torsion K).index * regulator K ∧
      (regOfFamily u ≠ 0 ↔ (Subgroup.closure (Set.range u)).FiniteIndex) ∧
      (∀ (w' : InfinitePlace K) (e : {w // w ≠ w'} ≃ Fin (rank K)),
        regOfFamily u = |(logMinor K u w' e).det|) := by
  refine ⟨?_, regOfFamily_ne_zero_iff.trans isMaxRank_iff_closure_finiteIndex,
    fun w' e ↦ regOfFamily_eq_det u w' e⟩
  rw [← regOfFamily_div_regulator u, div_mul_cancel₀ _ (regulator_ne_zero K)]

open scoped Classical in
/-- **`T41`** — Marcus, Theorem 41 (second edition, p. 124), second part.
If `v₁, …, v_{r+s-1}` lie in the log lattice `Λ_U` (each `vᵢ` is the log vector of a unit) and span
it over `ℤ`, then for every omitted place `w'`, `reg(K)` is `|det|` of the matrix of the `vᵢ`
with the column of `w'` deleted. -/
theorem T41.a (v : Fin (rank K) → InfinitePlace K → ℝ)
    (hv : ∀ i, ∃ u : (𝓞 K)ˣ, v i = fun w : InfinitePlace K ↦ (mult w : ℝ) * Real.log (w u))
    (hspan : ∀ x : (𝓞 K)ˣ, ∃ k : Fin (rank K) → ℤ,
      (fun w : InfinitePlace K ↦ (mult w : ℝ) * Real.log (w x)) = ∑ i, k i • v i)
    (w' : InfinitePlace K) (e : {w // w ≠ w'} ≃ Fin (rank K)) :
    regulator K = |(Matrix.of fun i w : {w // w ≠ w'} ↦ v (e i) w).det| := by
  classical
  choose u hu using hv
  have hspan' : ∀ x : (𝓞 K)ˣ, ∃ k : Fin (rank K) → ℤ,
      (fun w : InfinitePlace K ↦ (mult w : ℝ) * Real.log (w x)) =
        ∑ i, k i • fun w : InfinitePlace K ↦ (mult w : ℝ) * Real.log (w (u i)) := by
    intro x
    obtain ⟨k, hk⟩ := hspan x
    exact ⟨k, by rw [hk]; simp_rw [← hu]⟩
  rw [← regOfFamily_eq_regulator K (exists_torsion_mul_prod_of_span K hspan'),
    regOfFamily_eq_det u w' e]
  congr 2
  ext i w
  simp only [Matrix.of_apply, hu]

end Marcus
