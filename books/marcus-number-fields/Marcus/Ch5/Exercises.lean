import Mathlib
import TauCeti.NumberTheory.ClassNumberOne.HeegnerNumbers
import TauCeti.NumberTheory.NumberField.WorkedExamples.SqrtNegFive.ClassNumber
import TauCeti.NumberTheory.NumberField.Quadratic.ClassNumber
import TauCeti.NumberTheory.NumberField.WorkedExamples.Cubic23.Reciprocal
import TauCeti.NumberTheory.BinaryQuadraticForm.Reduction
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.PicEquivalence
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ClassNumber
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.Narrow.Equivalence
import TauCeti.NumberTheory.NumberField.Global.Orders.Maximal
import TauCeti.NumberTheory.NumberField.Global.Orders.Discriminant
import TauCeti.NumberTheory.QuadraticOrder.Field
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.NumberTheory.NumberField.Quadratic.NegativePell
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.Units.Torsion
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt2.Units
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt5.Units
import TauCeti.NumberTheory.NumberField.Quadratic.Model


/-!
# Marcus, Chapter 5 — exercises (`X34`–`X39`)

* `X34` (Ex. 5.3): UFD ⟺ PID ⟺ class number one;
* `X35` (Ex. 5.6–5.21): explicit class numbers (quadratic cases from TauCeti, the cubic field of
  `x³ - x - 1` via TauCeti's `Cubic23`); the pure cubic fields `ℚ(∛2)`, `ℚ(∛6)` are in `Marcus.Hard.PureCubic.ClassNumber`;
* `X36` (Ex. 5.22–5.30): ideal classes of quadratic fields versus classes of binary quadratic
  forms, and Gauss reduction (TauCeti `BinaryQuadraticForm`);
* `X37` (Ex. 5.31–5.32): the volume `2^r (π/2)^s tⁿ / n!` of Marcus's octahedral region, for
  arbitrary `r, s` (proof modelled on Mathlib's `convexBodySum_volume`);
* `X38` (Ex. 5.33–5.41): units of imaginary and real quadratic fields, their description by
  Pell-type equations, Pell's equation, and the CM unit index;
* `X39` (Ex. 5.43): Hermite's finiteness theorem.
-/

open NumberField NumberField.InfinitePlace NumberField.Units Module Polynomial
open scoped nonZeroDivisors MatrixGroups

namespace Marcus

/-! ### `X34` -/

/-- **`X34`** (general form) — Marcus, Chapter 5, Exercise 3 (p. 102).
For every Dedekind domain `R`: `R` is a UFD iff it is a PID, iff its ideal class group has exactly
one element. -/
theorem X34.dedekind (R : Type*) [CommRing R] [IsDedekindDomain R] :
    (UniqueFactorizationMonoid R ↔ IsPrincipalIdealRing R) ∧
      (IsPrincipalIdealRing R ↔ Nat.card (ClassGroup R) = 1) := by
  refine ⟨⟨fun _ => IsPrincipalIdealRing.of_isDedekindDomain_of_uniqueFactorizationMonoid R,
    fun _ => inferInstance⟩, ?_⟩
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · intro _
    refine ⟨⟨fun C D => ?_⟩, inferInstance⟩
    suffices h : ∀ C : ClassGroup R, C = 1 by rw [h C, h D]
    intro C
    obtain ⟨⟨I, hI⟩, rfl⟩ := ClassGroup.mk0_surjective C
    exact (ClassGroup.mk0_eq_one_iff hI).mpr (IsPrincipalIdealRing.principal I)
  · rintro ⟨hsub, -⟩
    refine ⟨fun I => ?_⟩
    by_cases hI : I = ⊥
    · subst hI
      exact bot_isPrincipal
    · have hI' : I ∈ (Ideal R)⁰ := mem_nonZeroDivisors_of_ne_zero hI
      exact (ClassGroup.mk0_eq_one_iff hI').mp (Subsingleton.elim _ _)

/-- **`X34`** — Marcus, Chapter 5, Exercise 3 (p. 102).
For the ring of integers `R` of a number field: `R` is a UFD iff `R` is a PID iff the class number
`h(R)` equals `1`. -/
theorem X34 (K : Type*) [Field K] [NumberField K] :
    (UniqueFactorizationMonoid (𝓞 K) ↔ IsPrincipalIdealRing (𝓞 K)) ∧
      (IsPrincipalIdealRing (𝓞 K) ↔ classNumber K = 1) :=
  ⟨(X34.dedekind (𝓞 K)).1, classNumber_eq_one_iff.symm⟩

/-! ### `X35` -/

namespace Aux.ch5

theorem irreducible_X_pow_three_sub_X_sub_one : Irreducible (X ^ 3 - X - 1 : ℚ[X]) := by
  have := Monic.irreducible_map_of_natDegree_eq_three (K := ℚ) (g := (X ^ 3 - X - 1 : ℤ[X]))
    (by monicity!) (by compute_degree!) fun m hm => by
      have h2 := congrArg (Int.cast : ℤ → ZMod 2) hm
      push_cast [eval_add, eval_sub, eval_pow, eval_X, eval_one] at h2
      generalize (m : ZMod 2) = y at h2
      revert y
      decide
  simpa using this

end Aux.ch5

/-- **`X35`** — Marcus, Chapter 5, Exercises 6–21 (pp. 103–105), quadratic part.
Explicit class numbers of quadratic fields `ℚ(√m)` (here modelled as `QuadraticAlgebra ℚ m 0`):
`h = 1` for the imaginary fields with `m = -1, -2, -3, -7, -11, -19, -43, -67, -163`, `h = 1` for
the real fields `ℚ(√2)` and `ℚ(√5)`, and `h = 2 > 1` for `ℚ(√-5)`. -/
theorem X35 :
    (∀ (d : ℕ) [NeZero d], (d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 7 ∨ d = 11 ∨ d = 19 ∨ d = 43 ∨ d = 67 ∨
        d = 163) → classNumber (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) = 1) ∧
    (haveI : Fact (¬ IsSquare (2 : ℤ)) := ⟨Int.prime_two.not_isSquare⟩;
      classNumber (QuadraticAlgebra ℚ ((2 : ℤ) : ℚ) 0) = 1) ∧
    (haveI : Fact (¬ IsSquare (5 : ℤ)) :=
      ⟨(Int.prime_iff_natAbs_prime.mpr (by norm_num)).not_isSquare⟩;
      classNumber (QuadraticAlgebra ℚ ((5 : ℤ) : ℚ) 0) = 1) ∧
    classNumber (QuadraticAlgebra ℚ ((-5 : ℤ) : ℚ) 0) = 2 := by
  refine ⟨fun d _ hd => TauCeti.classNumber_eq_one_of_mem_heegnerNumbers
    (TauCeti.mem_heegnerNumbers.mpr hd), ?_, ?_, TauCeti.NumberField.SqrtNegFive.classNumber_eq_two⟩
  · have : Fact (¬ IsSquare (2 : ℤ)) := ⟨Int.prime_two.not_isSquare⟩
    exact QuadraticAlgebra.classNumber_eq_one_of_mod_four_ne_one_of_natAbs_le_two
      (Int.prime_iff_natAbs_prime.mpr (by norm_num)).squarefree (by decide) (by decide)
  · have : Fact (¬ IsSquare (5 : ℤ)) :=
      ⟨(Int.prime_iff_natAbs_prime.mpr (by norm_num)).not_isSquare⟩
    exact QuadraticAlgebra.classNumber_eq_one_of_mod_four_eq_one_of_natAbs_le_nine
      (Int.prime_iff_natAbs_prime.mpr (by norm_num)).squarefree (by decide) (by decide)

/-- **`X35`** (cubic part) — Marcus, Chapter 5, Exercises 6–21 (pp. 103–105).
A number field generated by a root `α` of `x³ - x - 1` has class number `1`. -/
theorem X35.cubic {K : Type*} [Field K] [NumberField K] {α : K} (hα : α ^ 3 - α - 1 = 0)
    (hgen : Algebra.adjoin ℚ {α} = ⊤) : classNumber K = 1 := by
  -- `-α` is a root of `x³ - x + 1`, the presentation used by TauCeti's `Cubic23`.
  have hr : (-α) ^ 3 - (-α) + 1 = 0 := by linear_combination -hα
  have hgen' : Algebra.adjoin ℚ {-α} = ⊤ := by
    rw [eq_top_iff, ← hgen, Algebra.adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe]
    have := neg_mem (Algebra.self_mem_adjoin_singleton ℚ (-α))
    rwa [neg_neg] at this
  obtain ⟨θ, hmin, hθgen⟩ :=
    TauCeti.NumberField.Cubic23.exists_minpoly_eq_and_adjoin_eq_top_of_root hr hgen'
  exact TauCeti.NumberField.Cubic23.classNumber_eq_one hmin hθgen

/-- The hypotheses of `X35.cubic` are satisfiable: `ℚ[x]/(x³ - x - 1)` is a number field generated
by a root of `x³ - x - 1`. -/
theorem X35.cubic_exists :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (α : K),
      α ^ 3 - α - 1 = 0 ∧ Algebra.adjoin ℚ {α} = ⊤ := by
  have : Fact (Irreducible (X ^ 3 - X - 1 : ℚ[X])) :=
    ⟨Aux.ch5.irreducible_X_pow_three_sub_X_sub_one⟩
  refine ⟨AdjoinRoot (X ^ 3 - X - 1 : ℚ[X]), inferInstance, inferInstance,
    AdjoinRoot.root _, ?_, ?_⟩
  · have := AdjoinRoot.eval₂_root (X ^ 3 - X - 1 : ℚ[X])
    simpa [eval₂_sub, eval₂_pow, eval₂_X, eval₂_one] using this
  · convert (AdjoinRoot.adjoinRoot_eq_top (f := (X ^ 3 - X - 1 : ℚ[X]))) <;>
      exact Subsingleton.elim _ _

/-! ### `X36` -/

open TauCeti TauCeti.BinaryQuadraticForm in
/-- **`X36`** (imaginary quadratic correspondence) — Marcus, Chapter 5, Exercises 22–30
(pp. 105–108). Let `-n < 0` be a fundamental discriminant and `K = ℚ(√-n)`. Then `disc K = -n`;
the order of discriminant `-n` is the maximal order (`𝓞 K`); TauCeti's form-to-ideal map, sending
the proper class of a primitive positive-definite form of discriminant `-n` to the class of its
attached ideal, is a bijection onto the Picard group of that order; and that Picard group is the
ideal class group of `K` (`= Cl⁺(𝓞 K)` since `K` has no real embedding). Hence form classes and
ideal classes of `K` are in bijection. -/
theorem X36.imaginary (n : ℕ) [NeZero n] (hfund : Int.IsFundamentalDiscr (-n)) :
    discr (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) = -n ∧
    QuadraticOrder.numberFieldOrder (-n) hfund.emod_four_eq_zero_or_one =
      GlobalNumberFields.maximalNumberFieldOrder (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0) ∧
    Function.Bijective (posDefProperClassToPic n hfund.emod_four_eq_zero_or_one) ∧
    Nonempty (GlobalNumberFields.Pic (GlobalNumberFields.maximalNumberFieldOrder
      (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)) ≃*
        ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0))) ∧
    Nonempty (PosDefProperClass n ≃ ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0))) := by
  have hn := hfund.emod_four_eq_zero_or_one
  have h := (QuadraticOrder.numberFieldOrder_eq_maximal_iff _ hn).2 hfund
  refine ⟨?_, h, ⟨posDefProperClassToPic_injective n hn, posDefProperClassToPic_surjective n hn⟩,
    ⟨GlobalNumberFields.maximalOrderPicEquiv _⟩, ⟨(posDefProperClassEquivPic n hn).trans ?_⟩⟩
  · rw [← GlobalNumberFields.NumberFieldOrder.discr_maximal, ← h,
      QuadraticOrder.numberFieldOrder_discr]
  · rw [h]
    exact (GlobalNumberFields.maximalOrderPicEquiv (QuadraticAlgebra ℚ ((-n : ℤ) : ℚ) 0)).toEquiv

open TauCeti TauCeti.BinaryQuadraticForm in
/-- **`X36`** (real quadratic correspondence) — Marcus, Chapter 5, Exercises 22–30 (pp. 105–108).
Let `D > 0` be a fundamental discriminant (not a square) and `K = ℚ(√D)`. Then `disc K = D`; the
order of discriminant `D` is the maximal order (`𝓞 K`); TauCeti's form-to-ideal map, sending the
proper (`SL₂(ℤ)`) class of a primitive form of discriminant `D` to the narrow class of its attached
ideal, is a bijection onto the narrow Picard group of that order; and that group is the narrow class
group `Cl⁺` of `K`. Hence form classes and narrow ideal classes of `K` are in bijection. -/
theorem X36.real (D : ℤ) [Fact (¬ IsSquare D)] (hpos : 0 < D) (hfund : Int.IsFundamentalDiscr D) :
    discr (QuadraticAlgebra ℚ (D : ℚ) 0) = D ∧
    QuadraticOrder.numberFieldOrder D hfund.emod_four_eq_zero_or_one =
      GlobalNumberFields.maximalNumberFieldOrder (QuadraticAlgebra ℚ (D : ℚ) 0) ∧
    Function.Bijective (properClassToNarrowPic D hfund.emod_four_eq_zero_or_one) ∧
    Nonempty (GlobalNumberFields.NarrowPic (GlobalNumberFields.maximalNumberFieldOrder
      (QuadraticAlgebra ℚ (D : ℚ) 0)) ≃* NarrowClassGroup (QuadraticAlgebra ℚ (D : ℚ) 0)) ∧
    Nonempty (MulAction.orbitRel.Quotient SL(2, ℤ) (primitiveForms D) ≃
      NarrowClassGroup (QuadraticAlgebra ℚ (D : ℚ) 0)) := by
  have hn := hfund.emod_four_eq_zero_or_one
  have h := (QuadraticOrder.numberFieldOrder_eq_maximal_iff _ hn).2 hfund
  refine ⟨?_, h, ⟨(properClassEquivNarrowPic D hn hpos).injective,
    properClassToNarrowPic_surjective D hn⟩, ⟨GlobalNumberFields.maximalOrderNarrowPicEquiv _⟩,
    ⟨(properClassEquivNarrowPic D hn hpos).trans ?_⟩⟩
  · rw [← GlobalNumberFields.NumberFieldOrder.discr_maximal, ← h,
      QuadraticOrder.numberFieldOrder_discr]
  · rw [h]
    exact (GlobalNumberFields.maximalOrderNarrowPicEquiv _).toEquiv

open TauCeti TauCeti.BinaryQuadraticForm in
/-- **`X36`** (Gauss reduction) — Marcus, Chapter 5, Exercises 22–30 (pp. 105–108).
Let `D > 0`. Every positive-definite form of discriminant `-D` is properly equivalent to a reduced
form; a reduced form is the only reduced form in its class; and a reduced form
`a x² + b x y + c y²` of discriminant `-D` satisfies `|b| ≤ a ≤ c` and `a ≤ √(D/3)`. -/
theorem X36 (D : ℕ) [NeZero D] :
    (∀ f : posDef D, ∃ γ : SL(2, ℤ), IsReducedForm (γ • f).1) ∧
    (∀ (f : posDef D) (γ : SL(2, ℤ)), IsReducedForm f.1 → IsReducedForm (γ • f).1 → γ • f = f) ∧
    (∀ f : TauCeti.BinaryQuadraticForm ℤ, f.discrim = -D → IsReducedForm f →
      |f.b| ≤ f.a ∧ f.a ≤ f.c ∧ (f.a : ℝ) ≤ √((D : ℝ) / 3)) := by
  refine ⟨exists_smul_isReducedForm, fun f γ hf hγ => ?_, fun f hD hf => ?_⟩
  · exact orbit_mk_injOn_isReducedForm hγ hf (Quotient.sound' ⟨γ, rfl⟩)
  · obtain ⟨hb, hac, -⟩ := hf
    refine ⟨hb, hac, ?_⟩
    rw [TauCeti.BinaryQuadraticForm.discrim_def, discrim] at hD
    have ha0 : 0 ≤ f.a := (abs_nonneg _).trans hb
    have hb2 : f.b ^ 2 ≤ f.a ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    have hac2 : f.a * f.a ≤ f.a * f.c := mul_le_mul_of_nonneg_left hac ha0
    have h3 : 3 * f.a ^ 2 ≤ (D : ℤ) := by nlinarith
    have h3' : (f.a : ℝ) ^ 2 ≤ (D : ℝ) / 3 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
      exact_mod_cast (by linarith : f.a ^ 2 * 3 ≤ (D : ℤ))
    exact (le_abs_self _).trans (Real.abs_le_sqrt h3')

/-! ### `X37` -/

section X37

open MeasureTheory MeasureTheory.Measure Real
open scoped Pointwise

namespace Aux.ch5

/-- Marcus's gauge `∑ |x_i| + 2 ∑ ‖z_j‖` on `ℝ^r × ℂ^s`. -/
noncomputable def octGauge (r s : ℕ) (x : (Fin r → ℝ) × (Fin s → ℂ)) : ℝ :=
  ∑ i, |x.1 i| + 2 * ∑ j, ‖x.2 j‖

theorem octGauge_nonneg (r s : ℕ) (x : (Fin r → ℝ) × (Fin s → ℂ)) : 0 ≤ octGauge r s x := by
  unfold octGauge
  have h1 : 0 ≤ ∑ i, |x.1 i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have h2 : 0 ≤ ∑ j, ‖x.2 j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
  linarith

theorem octGauge_zero (r s : ℕ) : octGauge r s 0 = 0 := by
  simp [octGauge]

theorem octGauge_neg (r s : ℕ) (x : (Fin r → ℝ) × (Fin s → ℂ)) :
    octGauge r s (-x) = octGauge r s x := by
  simp [octGauge]

theorem octGauge_add_le (r s : ℕ) (x y : (Fin r → ℝ) × (Fin s → ℂ)) :
    octGauge r s (x + y) ≤ octGauge r s x + octGauge r s y := by
  unfold octGauge
  have h1 : ∑ i, |(x + y).1 i| ≤ ∑ i, |x.1 i| + ∑ i, |y.1 i| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => abs_add_le _ _
  have h2 : ∑ j, ‖(x + y).2 j‖ ≤ ∑ j, ‖x.2 j‖ + ∑ j, ‖y.2 j‖ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => norm_add_le _ _
  linarith

theorem octGauge_smul (r s : ℕ) (c : ℝ) (x : (Fin r → ℝ) × (Fin s → ℂ)) :
    octGauge r s (c • x) = |c| * octGauge r s x := by
  simp only [octGauge, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, abs_mul,
    norm_smul, Real.norm_eq_abs, ← Finset.mul_sum]
  ring

theorem octGauge_eq_zero (r s : ℕ) {x : (Fin r → ℝ) × (Fin s → ℂ)} (hx : octGauge r s x = 0) :
    x = 0 := by
  unfold octGauge at hx
  have h1 : 0 ≤ ∑ i, |x.1 i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have h2 : 0 ≤ ∑ j, ‖x.2 j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
  have e1 : ∑ i, |x.1 i| = 0 := by linarith
  have e2 : ∑ j, ‖x.2 j‖ = 0 := by linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg _] at e1
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => norm_nonneg _] at e2
  ext i
  · simpa using e1 i (Finset.mem_univ _)
  · simpa using e2 i (Finset.mem_univ _)

theorem finrank_octSpace (r s : ℕ) : finrank ℝ ((Fin r → ℝ) × (Fin s → ℂ)) = r + 2 * s := by
  rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex, mul_comm]

theorem integral_exp_neg_octGauge (r s : ℕ) :
    ∫ x : (Fin r → ℝ) × (Fin s → ℂ), Real.exp (-octGauge r s x) = 2 ^ r * (π / 2) ^ s := by
  calc
    _ = (∫ x : Fin r → ℝ, ∏ i, Real.exp (-‖x i‖)) *
          (∫ x : Fin s → ℂ, ∏ j, Real.exp (-2 * ‖x j‖)) := by
      simp_rw [octGauge, neg_add, ← neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib, exp_add,
        exp_sum, ← integral_prod_mul, volume_eq_prod, Real.norm_eq_abs]
    _ = (∫ x : ℝ, Real.exp (-|x|)) ^ r * (∫ x : ℂ, Real.exp (-2 * ‖x‖)) ^ s := by
      rw [integral_fintype_prod_volume_eq_pow (fun x => Real.exp (-‖x‖)),
        integral_fintype_prod_volume_eq_pow (fun x => Real.exp (-2 * ‖x‖))]
      simp_rw [norm_eq_abs, Fintype.card_fin]
    _ = (2 * Gamma (1 / 1 + 1)) ^ r * (π * (2 : ℝ) ^ (-(2 : ℝ) / 1) * Gamma (2 / 1 + 1)) ^ s := by
      rw [integral_comp_abs (f := fun x => Real.exp (-x)), ← integral_exp_neg_rpow zero_lt_one,
        ← Complex.integral_exp_neg_mul_rpow le_rfl zero_lt_two]
      simp_rw [Real.rpow_one]
    _ = 2 ^ r * (π / 2) ^ s := by
      simp_rw [div_one, one_add_one_eq_two, Gamma_add_one two_ne_zero, Gamma_two, mul_one,
        mul_assoc, ← Real.rpow_add_one two_ne_zero, show (-2 : ℝ) + 1 = -1 by norm_num,
        Real.rpow_neg_one, div_eq_mul_inv]

end Aux.ch5

/-- **`X37`** — Marcus, Chapter 5, Exercises 31–32 (p. 108).
For `r, s ≥ 0`, `n = r + 2s` and `t > 0`, the region of `ℝ^r × ℂ^s` (that is, of `ℝⁿ` with the
complex coordinates `y_j + i z_j`) where `∑ |x_i| + 2 ∑ √(y_j² + z_j²) ≤ t` has volume
`2^r (π/2)^s tⁿ / n!`. -/
theorem X37 (r s : ℕ) (t : ℝ) (ht : 0 < t) :
    volume {x : (Fin r → ℝ) × (Fin s → ℂ) | ∑ i, |x.1 i| + 2 * ∑ j, ‖x.2 j‖ ≤ t} =
      ENNReal.ofReal (2 ^ r * (π / 2) ^ s * t ^ (r + 2 * s) / (r + 2 * s).factorial) := by
  change volume {x | Aux.ch5.octGauge r s x ≤ t} = _
  have : IsAddHaarMeasure (volume : Measure ((Fin r → ℝ) × (Fin s → ℂ))) :=
    prod.instIsAddHaarMeasure _ _
  have hscale : {x | Aux.ch5.octGauge r s x ≤ t} = t • {x | Aux.ch5.octGauge r s x ≤ 1} := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne', Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      Aux.ch5.octGauge_smul, abs_inv, abs_of_pos ht, inv_mul_le_iff₀ ht, mul_one]
  rw [hscale, addHaar_smul, Aux.ch5.finrank_octSpace, abs_of_pos (pow_pos ht _)]
  obtain hn | hn := Nat.eq_zero_or_pos (r + 2 * s)
  · have hr : r = 0 := by omega
    have hs : s = 0 := by omega
    subst hr hs
    have huniv : {x : (Fin 0 → ℝ) × (Fin 0 → ℂ) | Aux.ch5.octGauge 0 0 x ≤ 1} = Set.univ := by
      ext x
      simp [Aux.ch5.octGauge]
    rw [huniv, volume_eq_prod, ← Set.univ_prod_univ, Measure.prod_prod]
    simp [volume_pi]
  · have : Nontrivial ((Fin r → ℝ) × (Fin s → ℂ)) := by
      rcases Nat.eq_zero_or_pos r with hr | hr
      · have : 0 < s := by omega
        have : Nonempty (Fin s) := ⟨⟨0, this⟩⟩
        infer_instance
      · have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
        infer_instance
    rw [measure_le_eq_lt _ (Aux.ch5.octGauge_zero r s) (Aux.ch5.octGauge_neg r s)
      (Aux.ch5.octGauge_add_le r s) (Aux.ch5.octGauge_eq_zero r s)
      (fun c x => le_of_eq (Aux.ch5.octGauge_smul r s c x))]
    rw [measure_lt_one_eq_integral_div_gamma (g := Aux.ch5.octGauge r s) volume
      (Aux.ch5.octGauge_zero r s) (Aux.ch5.octGauge_neg r s) (Aux.ch5.octGauge_add_le r s)
      (Aux.ch5.octGauge_eq_zero r s) (fun c x => le_of_eq (Aux.ch5.octGauge_smul r s c x))
      zero_lt_one]
    simp_rw [Real.rpow_one, Aux.ch5.integral_exp_neg_octGauge, Aux.ch5.finrank_octSpace, div_one]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show ((r + 2 * s : ℕ) : ℝ) = ((r + 2 * s : ℕ) : ℝ) from rfl, Real.Gamma_nat_eq_factorial]
    ring

end X37

/-! ### `X38` -/

/-- **`X38`** (imaginary quadratic units) — Marcus, Chapter 5, Exercises 33–41 (pp. 108–109).
If `K = ℚ(√d)` with `d < 0` squarefree, every unit of `𝓞 K` is a root of unity, and there are `4`
units if `d = -1`, `6` if `d = -3`, and `2` (namely `±1`) otherwise. -/
theorem X38.imaginary {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}
    (hK : finrank ℚ K = 2) (hmin : minpoly ℤ θ = X ^ 2 - C d) (hd : Squarefree d)
    (hneg : d < 0) :
    (∀ u : (𝓞 K)ˣ, u ∈ torsion K) ∧
      Nat.card (𝓞 K)ˣ = if d = -1 then 4 else if d = -3 then 6 else 2 := by
  have := isTotallyComplex_of_minpoly_eq_X_sq_sub_C_of_neg hmin hneg
  exact ⟨fun u => (TauCeti.NumberField.Units.torsion_eq_top_of_isTotallyComplex hK) ▸
    Subgroup.mem_top u, TauCeti.NumberField.Units.card_units_of_isTotallyComplex hK hmin hd⟩

/-- **`X38`** (real quadratic units) — Marcus, Chapter 5, Exercises 33–41 (pp. 108–109).
A quadratic field with a real embedding has a unit `ε` of infinite order such that every unit is
`± εⁿ` for some `n ∈ ℤ`. -/
theorem X38.real {K : Type*} [Field K] [NumberField K] (hK : finrank ℚ K = 2)
    {w : InfinitePlace K} (hw : w.IsReal) :
    ∃ ε : (𝓞 K)ˣ, (∀ n : ℤ, ε ^ n = 1 → n = 0) ∧
      ∀ u : (𝓞 K)ˣ, ∃ n : ℤ, u = ε ^ n ∨ u = -ε ^ n := by
  classical
  have hr : 0 < nrRealPlaces K := Fintype.card_pos_iff.mpr ⟨⟨w, hw⟩⟩
  have h2 := card_add_two_mul_card_eq_rank K
  have hrank : rank K = 1 := by
    rw [rank, card_eq_nrRealPlaces_add_nrComplexPlaces]
    omega
  have h0 : 0 < rank K := by omega
  let i₀ : Fin (rank K) := ⟨0, h0⟩
  have hprod : ∀ m : Fin (rank K) → ℤ, ∏ i, fundSystem K i ^ m i = fundSystem K i₀ ^ m i₀ := by
    intro m
    refine Finset.prod_eq_single i₀ (fun j _ hj => absurd (Fin.ext ?_) hj) (by simp)
    have := j.2
    simp only [i₀]
    omega
  refine ⟨fundSystem K i₀, fun n hn => ?_, fun u => ?_⟩
  · obtain ⟨_, -, huniq⟩ := exist_unique_eq_mul_prod K 1
    have e1 := huniq (1, fun _ => 0) (by simp)
    have e2 := huniq (1, fun _ => n) (by dsimp only; rw [hprod]; simp [hn])
    have := congrArg (fun p => p.2 i₀) (e2.trans e1.symm)
    simpa using this
  · obtain ⟨⟨ζ, m⟩, hu, -⟩ := exist_unique_eq_mul_prod K u
    rw [hprod] at hu
    refine ⟨m i₀, ?_⟩
    rcases TauCeti.NumberField.Units.torsion_eq_one_or_neg_one_of_isReal hw ζ with h | h
    · left
      rw [hu, h, one_mul]
    · right
      rw [hu, h, neg_one_mul]

/-- **`X38`** (Pell's equation) — Marcus, Chapter 5, Exercises 33–41 (pp. 108–109).
For `d > 0` not a square: `x + y√d ∈ ℤ[√d]` is a unit of norm `1` exactly when
`x² - d y² = 1`; every unit of `ℤ[√d]` has norm `±1`; and the solutions of Pell's equation
`x² - d y² = 1` are exactly `± εⁿ` (`n ∈ ℤ`) for a fundamental solution `ε`. -/
theorem X38.pell {d : ℤ} (h₀ : 0 < d) (hd : ¬ IsSquare d) :
    (∀ x y : ℤ, x ^ 2 - d * y ^ 2 = 1 ↔
      IsUnit (⟨x, y⟩ : ℤ√d) ∧ Zsqrtd.norm (⟨x, y⟩ : ℤ√d) = 1) ∧
    (∀ u : ℤ√d, IsUnit u ↔ u.norm = 1 ∨ u.norm = -1) ∧
    ∃ ε : Pell.Solution₁ d, Pell.IsFundamental ε ∧
      ∀ a : Pell.Solution₁ d, ∃ n : ℤ, a = ε ^ n ∨ a = -ε ^ n := by
  refine ⟨fun x y => ?_, fun u => ?_, ?_⟩
  · have hn : Zsqrtd.norm (⟨x, y⟩ : ℤ√d) = x ^ 2 - d * y ^ 2 := by
      rw [Zsqrtd.norm_def]
      ring
    rw [hn]
    refine ⟨fun h => ⟨Zsqrtd.norm_eq_one_iff.mp ?_, h⟩, fun h => h.2⟩
    rw [hn, h]
    rfl
  · rw [Zsqrtd.isUnit_iff_norm_isUnit, Int.isUnit_iff]
  · obtain ⟨ε, hε⟩ := Pell.IsFundamental.exists_of_not_isSquare h₀ hd
    exact ⟨ε, hε, hε.eq_zpow_or_neg_zpow⟩

/-- **`X38`** (negative Pell equation) — Marcus, Chapter 5, Exercises 33–41 (pp. 108–109).
For `K = ℚ(√d)` with `d` squarefree: `x² - d y² = -1` is solvable in integers iff `𝓞 K` has a
unit of norm `-1`. -/
theorem X38.negPell {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) :
    (∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) ↔
      ∃ u : (𝓞 K)ˣ, Algebra.norm ℚ ((u : 𝓞 K) : K) = -1 :=
  exists_sq_sub_mul_sq_eq_neg_one_iff_exists_norm_eq_neg_one hmin hgen hsf

namespace Aux.ch5

theorem isUnit_iff_quadNorm {d : ℤ} [Fact (¬ IsSquare d)]
    (y : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) :
    IsUnit y ↔ ((y : QuadraticAlgebra ℚ (d : ℚ) 0).re ^ 2 -
        d * (y : QuadraticAlgebra ℚ (d : ℚ) 0).im ^ 2 = 1 ∨
      (y : QuadraticAlgebra ℚ (d : ℚ) 0).re ^ 2 -
        d * (y : QuadraticAlgebra ℚ (d : ℚ) 0).im ^ 2 = -1) := by
  rw [NumberField.isUnit_iff_norm, RingOfIntegers.coe_norm, Algebra.norm_quadraticAlgebra_apply,
    QuadraticAlgebra.norm_def, abs_eq zero_le_one]
  have key : ∀ z : QuadraticAlgebra ℚ (d : ℚ) 0,
      z.re * z.re + 0 * z.re * z.im - (d : ℚ) * z.im * z.im = z.re ^ 2 - d * z.im ^ 2 := by
    intro z; ring
  rw [key]

theorem two_dvd_sub_of_sq_sub_mul_sq {a b d : ℤ} (hd4 : d % 4 = 1)
    (h : a ^ 2 - d * b ^ 2 = 4 ∨ a ^ 2 - d * b ^ 2 = -4) : (2 : ℤ) ∣ a - b := by
  obtain ⟨k, hk⟩ : ∃ k, d = 4 * k + 1 := ⟨d / 4, by omega⟩
  have hdvd : (4 : ℤ) ∣ a ^ 2 - b ^ 2 := by
    rcases h with h | h
    · exact ⟨1 + k * b ^ 2, by rw [hk] at h; linear_combination h⟩
    · exact ⟨-1 + k * b ^ 2, by rw [hk] at h; linear_combination h⟩
  have key : ∀ x y : ZMod 4, x ^ 2 - y ^ 2 = 0 → (x - y) * 2 = 0 := by decide
  have h1 : ((a ^ 2 - b ^ 2 : ℤ) : ZMod 4) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr (by exact_mod_cast hdvd)
  push_cast at h1
  have h2 : (((a - b) * 2 : ℤ) : ZMod 4) = 0 := by push_cast; exact key _ _ h1
  have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp h2
  push_cast at h3
  omega

end Aux.ch5

open QuadraticAlgebra in
/-- **`X38`** (units of quadratic fields via Pell-type equations) — Marcus, Chapter 5,
Exercises 33–41 (pp. 108–109). Let `d` be a squarefree non-square integer (of either sign) and
`K = ℚ(√d)`, modelled as `QuadraticAlgebra ℚ d 0`. If `d ≡ 1 (mod 4)`, the units of `𝓞 K` are
exactly the numbers `(a + b√d)/2` with `a, b ∈ ℤ` and `a² - d b² = ±4`; otherwise they are exactly
the numbers `a + b√d` with `a, b ∈ ℤ` and `a² - d b² = ±1`. -/
theorem X38.units_iff_pell (d : ℤ) [Fact (¬ IsSquare d)] (hsf : Squarefree d) :
    (d % 4 = 1 → ∀ x : QuadraticAlgebra ℚ (d : ℚ) 0,
      (∃ u : (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))ˣ,
          ((u : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) : QuadraticAlgebra ℚ (d : ℚ) 0) = x) ↔
        ∃ a b : ℤ, x = ⟨(a : ℚ) / 2, (b : ℚ) / 2⟩ ∧
          (a ^ 2 - d * b ^ 2 = 4 ∨ a ^ 2 - d * b ^ 2 = -4)) ∧
    (d % 4 ≠ 1 → ∀ x : QuadraticAlgebra ℚ (d : ℚ) 0,
      (∃ u : (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))ˣ,
          ((u : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) : QuadraticAlgebra ℚ (d : ℚ) 0) = x) ↔
        ∃ a b : ℤ, x = ⟨(a : ℚ), (b : ℚ)⟩ ∧
          (a ^ 2 - d * b ^ 2 = 1 ∨ a ^ 2 - d * b ^ 2 = -1)) := by
  refine ⟨fun hd4 x => ⟨?_, ?_⟩, fun hd4 x => ⟨?_, ?_⟩⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := (isIntegral_iff_of_mod_four_eq_one hsf hd4 _).mp
      (RingOfIntegers.isIntegral_coe (u : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)))
    have hu := (Aux.ch5.isUnit_iff_quadNorm (u : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))).mp u.isUnit
    have hre : ((u : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) : QuadraticAlgebra ℚ (d : ℚ) 0).re =
        ((2 * m + n : ℤ) : ℚ) / 2 := by push_cast; linarith
    have him : ((u : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) : QuadraticAlgebra ℚ (d : ℚ) 0).im =
        (n : ℚ) / 2 := by linarith
    refine ⟨2 * m + n, n, QuadraticAlgebra.ext hre him, ?_⟩
    rw [hre, him] at hu
    rcases hu with h | h
    · left
      have : (((2 * m + n) ^ 2 - d * n ^ 2 : ℤ) : ℚ) = 4 := by
        push_cast at h ⊢; linear_combination 4 * h
      exact_mod_cast this
    · right
      have : (((2 * m + n) ^ 2 - d * n ^ 2 : ℤ) : ℚ) = -4 := by
        push_cast at h ⊢; linear_combination 4 * h
      exact_mod_cast this
  · rintro ⟨a, b, rfl, h⟩
    obtain ⟨c, hc⟩ := Aux.ch5.two_dvd_sub_of_sq_sub_mul_sq hd4 h
    have hint : IsIntegral ℤ (⟨(a : ℚ) / 2, (b : ℚ) / 2⟩ : QuadraticAlgebra ℚ (d : ℚ) 0) := by
      refine (isIntegral_iff_of_mod_four_eq_one hsf hd4 _).mpr ⟨⟨c, ?_⟩, ⟨b, ?_⟩⟩
      · have : ((a - b : ℤ) : ℚ) = ((2 * c : ℤ) : ℚ) := by rw [hc]
        push_cast at this
        dsimp only
        linarith
      · dsimp only
        ring
    have hy : IsUnit (⟨_, hint⟩ : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) := by
      refine (Aux.ch5.isUnit_iff_quadNorm _).mpr ?_
      show ((a : ℚ) / 2) ^ 2 - d * ((b : ℚ) / 2) ^ 2 = 1 ∨
        ((a : ℚ) / 2) ^ 2 - d * ((b : ℚ) / 2) ^ 2 = -1
      rcases h with h | h
      · left
        have := congrArg (Int.cast : ℤ → ℚ) h
        push_cast at this
        linear_combination this / 4
      · right
        have := congrArg (Int.cast : ℤ → ℚ) h
        push_cast at this
        linear_combination this / 4
    exact ⟨hy.unit, rfl⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := (isIntegral_iff_of_mod_four_ne_one hsf hd4 _).mp
      (RingOfIntegers.isIntegral_coe (u : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)))
    have hu := (Aux.ch5.isUnit_iff_quadNorm (u : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))).mp u.isUnit
    refine ⟨m, n, QuadraticAlgebra.ext hm hn, ?_⟩
    rw [hm, hn] at hu
    rcases hu with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  · rintro ⟨a, b, rfl, h⟩
    have hint : IsIntegral ℤ (⟨(a : ℚ), (b : ℚ)⟩ : QuadraticAlgebra ℚ (d : ℚ) 0) :=
      (isIntegral_iff_of_mod_four_ne_one hsf hd4 _).mpr ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    have hy : IsUnit (⟨_, hint⟩ : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) := by
      refine (Aux.ch5.isUnit_iff_quadNorm _).mpr ?_
      show (a : ℚ) ^ 2 - d * (b : ℚ) ^ 2 = 1 ∨ (a : ℚ) ^ 2 - d * (b : ℚ) ^ 2 = -1
      rcases h with h | h
      · left; exact_mod_cast h
      · right; exact_mod_cast h
    exact ⟨hy.unit, rfl⟩

/-- **`X38`** (fundamental units) — Marcus, Chapter 5, Exercises 33–41 (pp. 108–109).
In `K = ℚ(√2)` (generated by `θ` with `θ² = 2`) the element `1 + √2` is a unit generating the unit
group modulo `±1`; in `K = ℚ(√5)` (generated by `θ` with `θ² = θ + 1`) the golden ratio `θ` is a
unit generating the unit group modulo `±1`. -/
theorem X38.fundamentalUnits {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    (minpoly ℤ θ = X ^ 2 - 2 →
      ∃ u : (𝓞 K)ˣ, (u : 𝓞 K) = 1 + θ ∧ Subgroup.closure {u} ⊔ torsion K = ⊤) ∧
    (minpoly ℤ θ = X ^ 2 - X - 1 →
      ∃ u : (𝓞 K)ˣ, (u : 𝓞 K) = θ ∧ Subgroup.closure {u} ⊔ torsion K = ⊤) := by
  refine ⟨fun hmin => ?_, fun hmin => ?_⟩
  · obtain ⟨u, hu⟩ := TauCeti.NumberField.Sqrt2.isUnit_one_add hmin
    exact ⟨u, hu, TauCeti.NumberField.Sqrt2.closure_sup_torsion_eq_top hmin hgen hu⟩
  · let u : (𝓞 K)ˣ :=
      Units.mkOfMulEqOne θ (θ - 1) (TauCeti.NumberField.Sqrt5.mul_sub_one_eq_one hmin)
    have hu : (u : 𝓞 K) = θ := Units.val_mkOfMulEqOne _
    exact ⟨u, hu, TauCeti.NumberField.Sqrt5.closure_sup_torsion_eq_top hmin hgen hu⟩

/-- **`X38`** (CM fields) — Marcus, Chapter 5, Exercises 33–41 (pp. 108–109).
For a CM field `K` with maximal real subfield `K⁺`, the subgroup `W · U⁺` of the unit group
generated by the roots of unity and the units of `K⁺` has index `1` or `2`. -/
theorem X38 {K : Type*} [Field K] [NumberField K] [IsCMField K] :
    (IsCMField.realUnits K ⊔ torsion K).index = 1 ∨
      (IsCMField.realUnits K ⊔ torsion K).index = 2 :=
  IsCMField.indexRealUnits_eq_one_or_two K

/-! ### `X39` -/

/-- **`X39`** — Marcus, Chapter 5, Exercise 43 (pp. 109–110) (Hermite).
For every bound `B`, only finitely many number fields `K ⊆ ℂ` have `|disc K| ≤ B`. -/
theorem X39 (B : ℝ) :
    {K : {F : IntermediateField ℚ ℂ // FiniteDimensional ℚ F} |
      haveI : NumberField K := @NumberField.mk _ _ inferInstance K.prop
      |(discr K : ℝ)| ≤ B}.Finite := by
  refine (NumberField.finite_of_discr_bdd ℂ ⌊B⌋₊).subset ?_
  intro K hK
  have : NumberField K := @NumberField.mk _ _ inferInstance K.prop
  simp only [Set.mem_ofPred_eq] at hK ⊢
  rw [Int.abs_eq_natAbs]
  have h1 : ((discr K).natAbs : ℝ) ≤ B := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact hK
  exact_mod_cast Nat.le_floor h1

end Marcus
