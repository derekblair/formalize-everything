import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.NumberField.Quadratic.DedekindZeta
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization
import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol
import Marcus.Hard.AbelianZeta.LValueOne

/-!
# Marcus, Theorems 44, 44 Cor. 2 and 47 for quadratic fields

For a quadratic field `K` with discriminant `d_K`, the nontrivial element of `X_K` is the
primitive Kronecker character `χ_K = (d_K / ·)` of conductor `|d_K|`, realized upstream as
`fundamentalDiscriminantChar (discr K) _` (with values in `ℤ`, cast to `ℂ`). This file records
the quadratic cases of Theorem 44 and its Corollary 2, and, for imaginary quadratic fields, the
class number formula of Theorem 47 up to the sign of the character sum.
-/

open Finset Module NumberField NumberField.InfinitePlace NumberField.Units
open TauCeti.Multiquadratic TauCeti.NumberField
open Complex
open scoped Real ComplexConjugate

namespace Marcus

/-- **`T44`** — Marcus, Theorem 44 (p. 137).
For a quadratic field `K`, the Kronecker character `χ_K = (d_K / ·)` mod `|d_K|` is primitive,
and `ζ_K(s) = ζ(s) L(s, χ_K)` for `Re s > 1`. -/
theorem T44.d (K : Type*) [Field K] [NumberField K] (hK : finrank ℚ K = 2) :
    DirichletCharacter.IsPrimitive
      ((fundamentalDiscriminantChar (discr K) (isFundamentalDiscr_discr hK)).ringHomComp
        (Int.castRingHom ℂ)) ∧
    ∀ s : ℂ, 1 < s.re → dedekindZeta K s = riemannZeta s * DirichletCharacter.LFunction
      ((fundamentalDiscriminantChar (discr K) (isFundamentalDiscr_discr hK)).ringHomComp
        (Int.castRingHom ℂ)) s :=
  ⟨(DirichletCharacter.isPrimitive_ringHomComp_iff _ (Int.castRingHom ℂ) Int.cast_injective).mpr
      (isPrimitive_fundamentalDiscriminantChar _),
    fun _ hs ↦ dedekindZeta_eq_riemannZeta_mul_LFunction hK hs⟩

/-- **`T44.C2`** — Marcus, Theorem 44, Corollary 2 (p. 139).
For a quadratic field `K`, `2^{r₁} (2π)^{r₂} h · reg(K) / (w √|d_K|) = L(1, χ_K)`. -/
theorem T44.C2.b (K : Type*) [Field K] [NumberField K] (hK : finrank ℚ K = 2) :
    (((2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K * regulator K * classNumber K) /
        (torsionOrder K * Real.sqrt |(discr K : ℝ)|) : ℝ) : ℂ) =
      DirichletCharacter.LFunction
        ((fundamentalDiscriminantChar (discr K) (isFundamentalDiscr_discr hK)).ringHomComp
          (Int.castRingHom ℂ)) 1 := by
  have h := dedekindZeta_residue_eq_LFunction_one hK
  rwa [dedekindZeta_residue_def] at h

/-- **`T47`** — Marcus, Theorem 47 (p. 147).
Imaginary quadratic case up to sign: for an imaginary quadratic field `K` with `f = |d_K|` and
`w = #(𝓞 K)ˣ` roots of unity, `h = (w / 2f) · |∑_{x=1}^{f-1} χ_K(x) x|`. -/
theorem T47.a (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K]
    (hK : finrank ℚ K = 2) :
    (classNumber K : ℝ) = Nat.card (𝓞 K)ˣ / (2 * (discr K).natAbs) *
      |((∑ x ∈ Icc 1 ((discr K).natAbs - 1),
        fundamentalDiscriminantChar (discr K) (isFundamentalDiscr_discr hK) x * x : ℤ) : ℝ)| := by
  set χZ := fundamentalDiscriminantChar (discr K) (isFundamentalDiscr_discr hK)
  set χ : DirichletCharacter ℂ (discr K).natAbs := χZ.ringHomComp (Int.castRingHom ℂ) with hχdef
  have hf : 1 < (discr K).natAbs := by
    have h2 := abs_discr_gt_two (K := K) (by omega)
    have : (2 : ℤ) < (discr K).natAbs := by rw [Int.natCast_natAbs]; exact h2
    omega
  have hprim : χ.IsPrimitive := (T44.d K hK).1
  have hdneg : discr K < 0 := by
    have hs := sign_discr (K := K)
    have hc : nrComplexPlaces K = 1 := by
      have := IsTotallyComplex.finrank (K := K)
      omega
    rw [hc, pow_one] at hs
    exact Int.sign_eq_neg_one_iff_neg.mp hs
  have hodd : χ.Odd := by
    change χ (-1) = -1
    rw [hχdef, MulChar.ringHomComp_apply]
    simp only [χZ, fundamentalDiscriminantChar, TauCeti.kroneckerChar_neg_one,
      Int.sign_eq_neg_one_of_neg hdneg, eq_intCast, Int.cast_neg, Int.cast_one]
  have hL := T46.b hf χ hprim hodd
  have hτ : ‖∑ k ∈ Icc 1 (discr K).natAbs, χ k * cexp (2 * π * I / (discr K).natAbs) ^ k‖ =
      Real.sqrt (discr K).natAbs := by
    rw [← Aux.hard_zeta.gaussSum_eq_sum_Icc χ hf]
    exact DirichletCharacter.norm_gaussSum_stdAddChar hprim
  have hconj : ∀ x : ℕ, conj (χ x) = ((χZ x : ℤ) : ℂ) := by
    intro x
    rw [hχdef, MulChar.ringHomComp_apply, eq_intCast, map_intCast]
  have hS : ∑ x ∈ Icc 1 ((discr K).natAbs - 1), conj (χ x) * (x : ℂ) =
      (((∑ x ∈ Icc 1 ((discr K).natAbs - 1), χZ x * x : ℤ) : ℝ) : ℂ) := by
    push_cast
    exact sum_congr rfl fun x _ ↦ by rw [hconj]
  have hclass := classNumber_eq_card_units_mul_LFunction_one (K := K) hK
  rw [hL, hS] at hclass
  have hnorm := congrArg norm hclass
  have hfpos : (0 : ℝ) < (discr K).natAbs := by exact_mod_cast (by omega : 0 < (discr K).natAbs)
  have habs : |(discr K : ℝ)| = (discr K).natAbs := by rw [Nat.cast_natAbs, Int.cast_abs]
  simp only [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real, Complex.norm_I,
    Real.norm_eq_abs, habs, hτ, norm_pow, Complex.norm_ofNat, abs_of_pos Real.pi_pos,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_one] at hnorm
  rw [hnorm]
  have hsq : Real.sqrt ((discr K).natAbs : ℝ) ^ 2 = (discr K).natAbs := Real.sq_sqrt hfpos.le
  field_simp
  rw [hsq]
