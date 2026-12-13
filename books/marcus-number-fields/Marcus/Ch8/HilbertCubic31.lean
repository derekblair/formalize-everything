import Mathlib
import Marcus.Ch8.Conductors
import Marcus.Ch8.DihedralCubic23
import TauCeti.FieldTheory.GaloisGroups.Cubic
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
import TauCeti.NumberTheory.NumberField.Index.Discriminant
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.NumberTheory.NumberField.Quadratic.TotalRamification
import TauCeti.RingTheory.DedekindDomain.Different.Derivative
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Hilbert class field of `ℚ(√-31)` from the cubic `X³ + X + 1` (Marcus, Ex. 8.22–8.26)

This file constructs and verifies the Hilbert class field of `K = ℚ(√-31)` as the splitting field
`L` of the monic irreducible cubic `f₃₁(X) = X³ + X + 1` of discriminant `−31`:

* `E = ℚ(θ)` with `minpoly ℤ θ = X³ + X + 1` is a non-Galois cubic field of discriminant `−31`
  and monogenic ring of integers `𝓞 E = ℤ[θ]`.
* Any splitting field `L` of `X³ + X + 1` over `ℚ` has dihedral Galois group `Gal(L/ℚ) ≃* D₆`
  (`DihedralGroup 3`) and unique quadratic subfield `K ≃ ℚ(√-31)` of discriminant `−31`.
* Over `K`, the cyclic cubic extension `L/K` is unramified at every finite and infinite place
  (away from `31` via the Bezout identity `(-18X + 27)(X³ + X + 1) + (6X² - 9X + 4)(3X² + 1) = 31`;
  above `31` via the unramified prime `𝔭₃ = ker(𝓞 E →+* ZMod 31, θ ↦ 3)` where `f₃₁'(3) = 28 ≠ 0`,
  comparing ramification indices along `E ⊆ L` and `K ⊆ L`), giving `abelianConductor K L = 1` and
  `3 ≤ classNumber K`.
* Minkowski's bound `M_K = (2/π)√31 < 4` together with splitting of `(2)` and inertness of `(3)` in
  `ℚ(√-31)` forces `classNumber K ≤ 3`, so `classNumber K = 3` and `L = hilbertClassField K`.
-/

open IsDedekindDomain NumberField Polynomial TauCeti TauCeti.ClassFieldTheory
  TauCeti.GlobalNumberFields
open scoped NumberField nonZeroDivisors

namespace Marcus

namespace Aux.ch8_x59_cubic31

/-! ### The polynomial `X³ + X + 1` and its invariants -/

/-- The defining cubic polynomial `X³ + X + 1` over `ℚ`. -/
noncomputable abbrev f31 : ℚ[X] := X ^ 3 + X + 1

/-- The integral defining polynomial `X³ + X + 1` over `ℤ`. -/
noncomputable abbrev f31Int : ℤ[X] := X ^ 3 + X + 1

theorem f31_monic : f31.Monic := by
  change (X ^ 3 + X + 1 : ℚ[X]).Monic
  monicity!

theorem f31Int_monic : f31Int.Monic := by
  change (X ^ 3 + X + 1 : ℤ[X]).Monic
  monicity!

theorem f31_natDegree : f31.natDegree = 3 := by
  change (X ^ 3 + X + 1 : ℚ[X]).natDegree = 3
  compute_degree; norm_num [coeff_one]

theorem f31Int_natDegree : f31Int.natDegree = 3 := by
  change (X ^ 3 + X + 1 : ℤ[X]).natDegree = 3
  compute_degree; norm_num [coeff_one]

theorem f31_discr : f31.discr = -31 := by
  change (X ^ 3 + X + 1 : ℚ[X]).discr = -31
  rw [Polynomial.discr_of_degree_eq_three (by compute_degree <;> norm_num [coeff_one])]
  simp only [coeff_add, coeff_X_pow, coeff_X, coeff_one]
  norm_num

theorem f31Int_discr : f31Int.discr = -31 := by
  change (X ^ 3 + X + 1 : ℤ[X]).discr = -31
  rw [Polynomial.discr_of_degree_eq_three (by compute_degree <;> norm_num [coeff_one])]
  simp only [coeff_add, coeff_X_pow, coeff_X, coeff_one]
  norm_num

theorem f31_irreducible : Irreducible f31 := by
  have h := Monic.irreducible_map_of_natDegree_eq_three (K := ℚ) (g := f31Int)
    f31Int_monic f31Int_natDegree fun m hm ↦ by
      have h2 := congrArg (Int.cast : ℤ → ZMod 2) hm
      push_cast [eval_add, eval_pow, eval_X, eval_one] at h2
      generalize (m : ZMod 2) = y at h2
      revert y
      decide
  simpa [f31, f31Int] using h

theorem f31_separable : f31.Separable := f31_irreducible.separable

theorem f31_hasGaloisLabel :
    TauCeti.HasGaloisLabel f31 (⟨1, by simp⟩ : TauCeti.TransitiveGroupIndex 3) :=
  (TauCeti.hasGaloisLabel_three_one_iff (by simp)).mpr
    ⟨f31_irreducible, f31_natDegree, by
      rw [f31_discr]
      rintro ⟨r, hr⟩
      nlinarith [mul_self_nonneg r]⟩

theorem neg31_not_isSquare : ¬ IsSquare (-31 : ℤ) := by
  rintro ⟨r, hr⟩
  nlinarith [mul_self_nonneg r]

theorem neg31_rat_not_isSquare : ¬ IsSquare ((-31 : ℤ) : ℚ) := by
  rintro ⟨r, hr⟩
  norm_num at hr
  nlinarith [mul_self_nonneg r]

theorem neg31_squarefree : Squarefree (-31 : ℤ) :=
  Int.squarefree_natAbs.mp (by norm_num : Nat.Prime 31).squarefree

/-! ### Invariants of `E = ℚ(θ)` and the unramified prime above `31` -/

/-- Any cubic field `E = ℚ(θ)` with `minpoly ℤ θ = X³ + X + 1` has degree `3`. -/
theorem finrank_cubic31 {E : Type*} [Field E] [NumberField E] {θ : 𝓞 E}
    (hmin : minpoly ℤ θ = X ^ 3 + X + 1) (hgen : Algebra.adjoin ℚ {(θ : E)} = ⊤) :
    Module.finrank ℚ E = 3 := by
  let t : TauCeti.NumberField.IntegralPrimitiveElement E := ⟨θ, hgen⟩
  rw [← NumberField.RingOfIntegers.rank E, ← t.finrank_adjoin,
    TauCeti.NumberField.IntegralPrimitiveElement.adjoin_def,
    (Algebra.adjoin.powerBasis' θ.isIntegral).finrank, Algebra.adjoin.powerBasis'_dim, hmin]
  exact f31Int_natDegree

/-- Because `discr(X³ + X + 1) = -31` is squarefree, `𝓞 E = ℤ[θ]` and `discr E = -31`. -/
theorem adjoin_and_discr_cubic31 {E : Type*} [Field E] [NumberField E] {θ : 𝓞 E}
    (hmin : minpoly ℤ θ = X ^ 3 + X + 1) (hgen : Algebra.adjoin ℚ {(θ : E)} = ⊤) :
    Algebra.adjoin ℤ {θ} = ⊤ ∧ NumberField.discr E = -31 := by
  let t : TauCeti.NumberField.IntegralPrimitiveElement E := ⟨θ, hgen⟩
  have hdiscr_min : (minpoly ℤ t.1).discr = -31 := by
    change (minpoly ℤ θ).discr = -31
    rw [hmin]
    exact f31Int_discr
  have hidx : t.index = 1 :=
    t.index_eq_one_of_squarefree_discr (hdiscr_min.symm ▸ neg31_squarefree)
  have hadj : Algebra.adjoin ℤ {θ} = ⊤ :=
    (TauCeti.NumberField.IntegralPrimitiveElement.index_eq_one_iff t).mp hidx
  have hd := t.discr_minpoly_eq_index_sq_mul_discr
  rw [hdiscr_min, hidx] at hd
  exact ⟨hadj, by simpa using hd.symm⟩

private theorem zmod31_root3 : (3 : ZMod 31) ^ 3 + 3 + 1 = 0 := by decide
private theorem zmod31_int31 : ((31 : ℤ) : ZMod 31) = 0 := by decide
private theorem zmod31_deriv3 : (3 : ZMod 31) * 3 ^ 2 + 1 ≠ 0 := by decide

/-- In `E = ℚ(θ)` with `minpoly ℤ θ = X³ + X + 1`, there exists a prime ideal `𝔭` of `𝓞 E` lying
over `(31)` with ramification index `1` (namely `ker(𝓞 E →+* ZMod 31, θ ↦ 3)`, where
`f₃₁'(3) = 28 ≠ 0 mod 31`). -/
theorem exists_unramified_prime_over_31 {E : Type*} [Field E] [NumberField E] {θ : 𝓞 E}
    (hmin : minpoly ℤ θ = X ^ 3 + X + 1) (hgen : Algebra.adjoin ℚ {(θ : E)} = ⊤) :
    ∃ 𝔭 : Ideal (𝓞 E), 𝔭.IsPrime ∧ 𝔭.LiesOver (Ideal.span {(31 : ℤ)}) ∧
      𝔭.ramificationIdx ℤ = 1 := by
  have ⟨hadj, _⟩ := adjoin_and_discr_cubic31 hmin hgen
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  let pb : PowerBasis ℤ (𝓞 E) := PowerBasis.ofAdjoinEqTop' θ.isIntegral hadj
  have hpb_gen : pb.gen = θ := PowerBasis.ofAdjoinEqTop'_gen θ.isIntegral hadj
  have h3root : aeval (3 : ZMod 31) (minpoly ℤ pb.gen) = 0 := by
    rw [hpb_gen, hmin]
    simp only [map_add, map_pow, aeval_X, map_one]
    exact zmod31_root3
  let φ : 𝓞 E →+* ZMod 31 := (pb.lift (3 : ZMod 31) h3root).toRingHom
  have hφθ : φ θ = (3 : ZMod 31) := by
    change (pb.lift (3 : ZMod 31) h3root) θ = (3 : ZMod 31)
    rw [← hpb_gen]
    exact pb.lift_gen (3 : ZMod 31) h3root
  have hφ_surj : Function.Surjective φ := fun z ↦ by
    refine ⟨((z.val : ℕ) : 𝓞 E), ?_⟩
    rw [map_natCast, ZMod.natCast_zmod_val]
  let 𝔭 : Ideal (𝓞 E) := RingHom.ker φ
  have h𝔭max : 𝔭.IsMaximal := RingHom.ker_isMaximal_of_surjective φ hφ_surj
  have h𝔭prime : 𝔭.IsPrime := h𝔭max.isPrime
  have h31prime : (Ideal.span {(31 : ℤ)} : Ideal ℤ).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).mpr
      (Int.prime_iff_natAbs_prime.mpr (by decide))
  have h31max : (Ideal.span {(31 : ℤ)} : Ideal ℤ).IsMaximal :=
    h31prime.isMaximal (by norm_num)
  have h𝔭over : 𝔭.LiesOver (Ideal.span {(31 : ℤ)}) := by
    rw [Ideal.liesOver_iff]
    refine h31max.eq_of_le (Ideal.comap_isPrime (algebraMap ℤ (𝓞 E)) 𝔭).ne_top ?_
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, RingHom.mem_ker]
    change φ ((31 : ℤ) : 𝓞 E) = 0
    rw [map_intCast]
    exact zmod31_int31
  have hθ_gen_Q : Algebra.adjoin ℚ {algebraMap (𝓞 E) E θ} = ⊤ := hgen
  have hp0 : aeval θ (X ^ 3 + X + 1 : ℤ[X]) = 0 := by
    have h := minpoly.aeval ℤ θ
    rwa [hmin] at h
  have hderiv : aeval θ (derivative (X ^ 3 + X + 1 : ℤ[X])) ∈ differentIdeal ℤ (𝓞 E) :=
    TauCeti.aeval_derivative_mem_differentIdeal_of_aeval_eq_zero (K := ℚ) (L := E) hθ_gen_Q hp0
  have hderiv_val : aeval θ (derivative (X ^ 3 + X + 1 : ℤ[X])) = 3 * θ ^ 2 + 1 := by
    have hd : derivative (X ^ 3 + X + 1 : ℤ[X]) = 3 * X ^ 2 + 1 := by
      rw [derivative_add, derivative_add, derivative_X_pow, derivative_X, derivative_one]
      simp [map_ofNat]
    rw [hd]
    simp only [map_add, map_mul, map_pow, aeval_X, map_one, map_ofNat]
  rw [hderiv_val] at hderiv
  have hnotmem : 3 * θ ^ 2 + 1 ∉ 𝔭 := by
    rw [RingHom.mem_ker, map_add, map_mul, map_pow, map_ofNat, map_one, hφθ]
    exact zmod31_deriv3
  have hunram : Algebra.IsUnramifiedAt ℤ 𝔭 := by
    by_contra hram
    exact hnotmem (Ideal.le_of_dvd (dvd_differentIdeal_iff (P := 𝔭).mpr hram) hderiv)
  exact ⟨𝔭, h𝔭prime, h𝔭over, Ideal.ramificationIdx_eq_one_iff.mpr hunram⟩

/-! ### Class number upper bound for `ℚ(√-31)` via Minkowski's bound -/

/-- In a quadratic number field, any two ideals of the same prime norm `p` either coincide or have
product `(p)`. -/
private theorem eq_or_mul_eq_span_of_absNorm_eq_prime {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) {p : ℕ} (hp : p.Prime)
    {P Q : Ideal (𝓞 K)} (hP : P.absNorm = p) (hQ : Q.absNorm = p) :
    P = Q ∨ P * Q = Ideal.span {(p : 𝓞 K)} := by
  have hPprime : P.IsPrime := Ideal.isPrime_of_irreducible_absNorm (hP ▸ hp)
  have hQprime : Q.IsPrime := Ideal.isPrime_of_irreducible_absNorm (hQ ▸ hp)
  have hPbot : P ≠ ⊥ := fun h ↦ hp.ne_zero (by simpa [h] using hP.symm)
  have hQbot : Q ≠ ⊥ := fun h ↦ hp.ne_zero (by simpa [h] using hQ.symm)
  have hPmax : P.IsMaximal := Ideal.IsPrime.isMaximal hPprime hPbot
  have hQmax : Q.IsMaximal := Ideal.IsPrime.isMaximal hQprime hQbot
  by_cases hPQ : P = Q
  · exact Or.inl hPQ
  · right
    have hpP : Ideal.span {(p : 𝓞 K)} ≤ P := by
      rw [← hP]; exact Ideal.span_singleton_absNorm_le P
    have hpQ : Ideal.span {(p : 𝓞 K)} ≤ Q := by
      rw [← hQ]; exact Ideal.span_singleton_absNorm_le Q
    have hcop : IsCoprime P Q := Ideal.isCoprime_iff_sup_eq.mpr
      (Ideal.IsMaximal.coprime_of_ne hPmax hQmax hPQ)
    have hle : Ideal.span {(p : 𝓞 K)} ≤ P * Q := by
      rw [Ideal.mul_eq_inf_of_isCoprime hcop]
      exact le_inf hpP hpQ
    obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle
    have hnorm_span : (Ideal.span {(p : 𝓞 K)}).absNorm = p ^ 2 := by
      rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank K, hK]
    have hnormJ : J.absNorm = 1 := by
      have hmul := congrArg Ideal.absNorm hJ
      rw [hnorm_span, map_mul, map_mul, hP, hQ, ← pow_two] at hmul
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (hmul.symm.trans (mul_one _).symm)
    rw [Ideal.absNorm_eq_one_iff.mp hnormJ, Ideal.mul_top] at hJ
    exact hJ.symm

/-- The class number of `ℚ(√-31)` is at most `3`. -/
theorem classNumber_quadNeg31_le_three :
    let _ : Fact (¬ IsSquare ((-31 : ℤ) : ℚ)) := ⟨neg31_rat_not_isSquare⟩
    NumberField.classNumber (QuadraticAlgebra ℚ ((-31 : ℤ) : ℚ) 0) ≤ 3 := by
  classical
  have _ : Fact (¬ IsSquare (-31 : ℤ)) := ⟨neg31_not_isSquare⟩
  have _ : Fact (¬ IsSquare ((-31 : ℤ) : ℚ)) := ⟨neg31_rat_not_isSquare⟩
  let K₀ := QuadraticAlgebra ℚ ((-31 : ℤ) : ℚ) 0
  have hfin : Module.finrank ℚ K₀ = 2 := QuadraticAlgebra.finrank_eq_two ((-31 : ℤ) : ℚ) 0
  have hdisc : NumberField.discr K₀ = -31 :=
    QuadraticAlgebra.discr_eq_of_mod_four_eq_one (d := -31) neg31_squarefree (by norm_num)
  have _ : IsTotallyComplex K₀ :=
    QuadraticAlgebra.isTotallyComplex_iff.mpr (by norm_num)
  have hcomplex : InfinitePlace.nrComplexPlaces K₀ = 1 :=
    InfinitePlace.nrComplexPlaces_eq_one_of_finrank_eq_two hfin
  -- Minkowski bound `< 4` (since `√31 < 6 < 2π`).
  have hM : (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K₀ *
      ((Module.finrank ℚ K₀).factorial / (Module.finrank ℚ K₀) ^ (Module.finrank ℚ K₀) *
        Real.sqrt |(NumberField.discr K₀ : ℝ)|) < 4 := by
    have hsqrt : Real.sqrt 31 < 6 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    rw [hcomplex, hfin, hdisc]
    norm_num [abs_of_nonneg]
    calc 4 / Real.pi * (1 / 2 * Real.sqrt 31) = 2 * Real.sqrt 31 / Real.pi := by ring
      _ < 4 := by
        rw [div_lt_iff₀ Real.pi_pos]
        nlinarith [Real.pi_gt_three]
  -- Construct a prime `P₂` of norm `2` via `𝓞 K₀ ≃ ℤ[(1+√-31)/2] →+* ZMod 2`.
  let eH := QuadraticAlgebra.ringOfIntegersEquivHalf (d := -31) neg31_squarefree (by norm_num)
  let proj2 : QuadraticAlgebra ℤ (((-31 : ℤ) - 1) / 4) 1 →+* ZMod 2 :=
    { toFun := fun z ↦ (z.re : ZMod 2)
      map_one' := by simp [QuadraticAlgebra.re_one]
      map_mul' := fun z w ↦ by
        simp only [QuadraticAlgebra.re_mul, Int.cast_add, Int.cast_mul]
        have h8 : ((((-31 : ℤ) - 1) / 4 : ℤ) : ZMod 2) = 0 := by decide
        rw [h8]
        ring
      map_zero' := by simp
      map_add' := fun z w ↦ by simp }
  let ψ : 𝓞 K₀ →+* ZMod 2 := proj2.comp eH.toRingHom
  have hψ_surj : Function.Surjective ψ := fun z ↦
    ⟨((z.val : ℕ) : 𝓞 K₀), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
  let P₂ : Ideal (𝓞 K₀) := RingHom.ker ψ
  have hP₂norm : P₂.absNorm = 2 := by
    rw [Ideal.absNorm_eq_natCard,
      Nat.card_congr (RingHom.quotientKerEquivOfSurjective hψ_surj).toEquiv,
      Nat.card_eq_fintype_card, ZMod.card]
  have hP₂nzd : P₂ ∈ (Ideal (𝓞 K₀))⁰ :=
    Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by omega)
  let c₂ : ClassGroup (𝓞 K₀) := ClassGroup.mk0 ⟨P₂, hP₂nzd⟩
  -- No ideal of `𝓞 K₀` has norm `3`, since `X² - X + 8` is irreducible mod `3`.
  have hno3 : ∀ I : Ideal (𝓞 K₀), I.absNorm ≠ 3 := by
    intro I hI3
    have hIprime : I.IsPrime := Ideal.isPrime_of_irreducible_absNorm (hI3 ▸ Nat.prime_three)
    have hIbot : I ≠ ⊥ := fun h ↦ by simp [h] at hI3
    have hImax : I.IsMaximal := hIprime.isMaximal hIbot
    let _ : Field (𝓞 K₀ ⧸ I) := Ideal.Quotient.field I
    have hcardQ : Nat.card (𝓞 K₀ ⧸ I) = 3 := by rw [← Ideal.absNorm_eq_natCard, hI3]
    have _ : Finite (𝓞 K₀ ⧸ I) := Nat.finite_of_card_ne_zero (by omega)
    let _ : Fintype (𝓞 K₀ ⧸ I) := Fintype.ofFinite _
    have hfcard : Fintype.card (𝓞 K₀ ⧸ I) = 3 := by rwa [Nat.card_eq_fintype_card] at hcardQ
    have h3mem : ((3 : ℕ) : 𝓞 K₀) ∈ I := by
      have h := Ideal.span_singleton_absNorm_le I (Ideal.mem_span_singleton_self _)
      rwa [hI3] at h
    have h3zero : (3 : 𝓞 K₀ ⧸ I) = 0 := by
      change ((3 : ℕ) : 𝓞 K₀ ⧸ I) = 0
      rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
      exact h3mem
    let ω₀ : 𝓞 K₀ := eH.symm ⟨0, 1⟩
    have hω₀ : ω₀ ^ 2 - ω₀ + 8 = 0 := by
      apply eH.injective
      simp only [ω₀, map_add, map_sub, map_pow, map_ofNat, map_zero, AlgEquiv.apply_symm_apply]
      ext <;> norm_num [sq]
    let q : 𝓞 K₀ ⧸ I := Ideal.Quotient.mk I ω₀
    have hq_poly : q ^ 2 - q + 8 = 0 := by
      have h := congrArg (Ideal.Quotient.mk I) hω₀
      simpa only [q, map_add, map_sub, map_pow, map_ofNat, map_zero] using h
    have hq3 : q ^ 3 - q = 0 := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · have hu : IsUnit q := isUnit_iff_ne_zero.mpr hq0
        have hucard : Fintype.card (𝓞 K₀ ⧸ I)ˣ = 2 := by
          rw [Fintype.card_units, hfcard]
        have hsq : hu.unit ^ 2 = 1 := by
          rw [← hucard]; exact pow_card_eq_one
        have hq2 : q ^ 2 = 1 := by
          have := congrArg Units.val hsq
          simpa using this
        linear_combination q * hq2
    have h10 : (1 : 𝓞 K₀ ⧸ I) = 0 := by
      linear_combination (q ^ 2 - q - 1) * hq_poly - (q - 2) * hq3
        - (3 * q ^ 2 - 3 * q - 3) * h3zero
    exact one_ne_zero h10
  -- Every ideal class lies in `{1, c₂, c₂⁻¹}`.
  have hmem : ∀ C : ClassGroup (𝓞 K₀), C ∈ ({1, c₂, c₂⁻¹} : Finset (ClassGroup (𝓞 K₀))) := by
    intro C
    obtain ⟨I, hIC, hIle⟩ := NumberField.exists_ideal_in_class_of_norm_le C
    have hIlt : (I.1.absNorm : ℝ) < 4 := hIle.trans_lt hM
    have hIle3 : I.1.absNorm ≤ 3 := by
      have : I.1.absNorm < 4 := by exact_mod_cast hIlt
      omega
    have hIpos : 0 < I.1.absNorm := Ideal.absNorm_pos_of_nonZeroDivisors I
    have hIne3 : I.1.absNorm ≠ 3 := hno3 I.1
    rw [← hIC]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases (by omega : I.1.absNorm = 1 ∨ I.1.absNorm = 2) with h1 | h2
    · left
      rw [ClassGroup.mk0_eq_one_iff, Ideal.absNorm_eq_one_iff.mp h1]
      exact ⟨1, by simp⟩
    · rcases eq_or_mul_eq_span_of_absNorm_eq_prime hfin Nat.prime_two h2 hP₂norm with heq | hmul
      · right; left
        exact congrArg ClassGroup.mk0 (Subtype.ext heq)
      · right; right
        apply eq_inv_of_mul_eq_one_left
        rw [← map_mul]
        have h2nzd : Ideal.span {((2 : ℕ) : 𝓞 K₀)} ∈ (Ideal (𝓞 K₀))⁰ :=
          Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by
            rw [Ideal.absNorm_span_natCast]; positivity)
        have hprod : I * ⟨P₂, hP₂nzd⟩ = ⟨Ideal.span {((2 : ℕ) : 𝓞 K₀)}, h2nzd⟩ :=
          Subtype.ext hmul
        rw [hprod, ClassGroup.mk0_eq_one_iff]
        exact ⟨((2 : ℕ) : 𝓞 K₀), rfl⟩
  change Fintype.card (ClassGroup (𝓞 K₀)) ≤ 3
  calc Fintype.card (ClassGroup (𝓞 K₀))
      = Finset.univ.card := by simp
    _ ≤ ({1, c₂, c₂⁻¹} : Finset (ClassGroup (𝓞 K₀))).card :=
        Finset.card_le_card fun C _ ↦ hmem C
    _ ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)

end Aux.ch8_x59_cubic31

/-! ### Main Hilbert class field theorem for `ℚ(√-31)` -/

open Aux.ch8_x61_cond Aux.ch8_x61_dihedral Aux.ch8_x59_cubic31

/-- **`X59`** (Hilbert class field of `ℚ(√-31)` via `X³ + X + 1`) — Marcus, Exercises 8.22–8.26
(pp. 174–175).

Let `E = ℚ(θ)` be generated by an algebraic integer `θ` with `minpoly ℤ θ = X³ + X + 1`, and let
`L` be any splitting field of `X³ + X + 1` over `ℚ` containing a quadratic subfield `K`. Then:
1. `E/ℚ` is non-Galois of discriminant `−31`.
2. `L/ℚ` has dihedral Galois group `Gal(L/ℚ) ≃* D₆` (`DihedralGroup 3`).
3. `K ≃ ℚ(√-31)` has discriminant `−31` and class number `3`.
4. `L/K` is an everywhere-unramified cyclic cubic extension (`abelianConductor K L = 1`), and
   every `K`-embedding `ι : L →ₐ[K] SeparableClosure K` maps `L` onto `hilbertClassField K`. -/
theorem X59.hilbert_cubic31
    (K E L : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Field L] [NumberField L]
    [Algebra K L] [IsScalarTower ℚ K L]
    [Polynomial.IsSplittingField ℚ L (X ^ 3 + X + 1 : ℚ[X])]
    (hKdeg : Module.finrank ℚ K = 2)
    (θ : 𝓞 E) (hmin : minpoly ℤ θ = X ^ 3 + X + 1)
    (hgen : Algebra.adjoin ℚ {(θ : E)} = ⊤) :
    ¬ IsGalois ℚ E ∧
    NumberField.discr E = -31 ∧
    Nonempty (Gal(L/ℚ) ≃* DihedralGroup 3) ∧
    NumberField.discr K = -31 ∧
    NumberField.classNumber K = 3 ∧
    Module.finrank K L = 3 ∧
    IsAbelianGalois K L ∧
    abelianConductor K L = Modulus.one K ∧
    ∀ (ι : L →ₐ[K] SeparableClosure K), ι.fieldRange = hilbertClassField K := by
  classical
  have hEdeg : Module.finrank ℚ E = 3 := finrank_cubic31 hmin hgen
  have hEdiscr : NumberField.discr E = -31 := (adjoin_and_discr_cubic31 hmin hgen).2
  -- Compare `L` with `f31.SplittingField` to get `IsGalois ℚ L`, `Gal(L/ℚ) ≃* D₆`, `[L : ℚ] = 6`.
  let eSplit : L ≃ₐ[ℚ] f31.SplittingField := Polynomial.IsSplittingField.algEquiv L f31
  have : IsGalois ℚ L := IsGalois.of_separable_splitting_field (p := f31) f31_separable
  obtain ⟨eGalS⟩ := nonempty_gal_mulEquiv_dihedralGroup3 f31_hasGaloisLabel
  let eGal : Gal(L/ℚ) ≃* DihedralGroup 3 := (galEquivOfAlgEquiv eSplit).trans eGalS
  have hLdeg : Module.finrank ℚ L = 6 := by
    rw [← IsGalois.card_aut_eq_finrank ℚ L, Nat.card_congr eGal.toEquiv,
      Nat.card_eq_fintype_card, DihedralGroup.card]
  have hminQ : minpoly ℚ (θ : E) = f31 := by
    have h1 := minpoly.isIntegrallyClosed_eq_field_fractions (R := ℤ) ℚ E θ.isIntegral
    rw [hmin] at h1
    simpa [f31] using h1
  have hEnotGal : ¬ IsGalois ℚ E := by
    intro hGalE
    have hsplitsE : (f31.map (algebraMap ℚ E)).Splits := by
      rw [← hminQ]
      exact hGalE.to_normal.splits (θ : E)
    let gLE : L →ₐ[ℚ] E := Polynomial.IsSplittingField.lift L f31 hsplitsE
    have hle : Module.finrank ℚ L ≤ Module.finrank ℚ E :=
      LinearMap.finrank_le_finrank_of_injective (f := gLE.toLinearMap) gLE.injective
    omega
  -- Embed `E →ₐ[ℚ] L`.
  have hsplits : (f31.map (algebraMap ℚ L)).Splits := Polynomial.IsSplittingField.splits L f31
  obtain ⟨αL, hαL⟩ := Polynomial.Splits.exists_eval_eq_zero hsplits (by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap ℚ L).injective]
    have hdeg := f31_natDegree
    rw [Polynomial.degree_eq_natDegree (by rintro h; simp [h] at hdeg), hdeg]
    decide)
  have hαL_aeval : aeval αL f31 = 0 := by simpa [aeval_def, Polynomial.eval_map] using hαL
  let pbE : PowerBasis ℚ E := PowerBasis.ofAdjoinEqTop' θ.isIntegral_coe.tower_top hgen
  have hpbE_gen : pbE.gen = (θ : E) :=
    PowerBasis.ofAdjoinEqTop'_gen θ.isIntegral_coe.tower_top hgen
  let fE : E →ₐ[ℚ] L := pbE.lift αL (by rw [hpbE_gen, hminQ]; exact hαL_aeval)
  -- Identify `K` with `K₀ = ℚ(√-31)` using the uniqueness of the quadratic subfield of `L`.
  obtain ⟨eRoots⟩ := Polynomial.nonempty_rootSet_equiv_fin f31_separable hsplits
  let δ : L := TauCeti.discrSqrt eRoots.symm
  have hδsq : δ ^ 2 = algebraMap ℚ L ((-31 : ℤ) : ℚ) := by
    have h := f31_monic.discrSqrt_sq eRoots.symm
    rw [f31_discr] at h
    simpa using h
  let K₁ : IntermediateField ℚ L := IntermediateField.adjoin ℚ {δ}
  have _ : Fact (¬ IsSquare (-31 : ℤ)) := ⟨neg31_not_isSquare⟩
  have _ : Fact (¬ IsSquare ((-31 : ℤ) : ℚ)) := ⟨neg31_rat_not_isSquare⟩
  let K₀ := QuadraticAlgebra ℚ ((-31 : ℤ) : ℚ) 0
  let δK₁ : K₁ := ⟨δ, IntermediateField.mem_adjoin_simple_self ℚ δ⟩
  have hδK₁sq : δK₁ ^ 2 = algebraMap ℚ K₁ ((-31 : ℤ) : ℚ) := by
    apply Subtype.ext
    change δ ^ 2 = algebraMap ℚ L ((-31 : ℤ) : ℚ)
    exact hδsq
  let φK₁ : K₀ →ₐ[ℚ] K₁ := QuadraticAlgebra.lift ⟨δK₁, by rw [← sq, hδK₁sq]; simp⟩
  have hφK₁_surj : Function.Surjective φK₁ := by
    have hsub : IntermediateField.adjoin ℚ {δ} ≤ (K₁.val.comp φK₁).fieldRange := by
      rw [IntermediateField.adjoin_simple_le_iff]
      refine ⟨QuadraticAlgebra.omega, ?_⟩
      have hω : φK₁ QuadraticAlgebra.omega = δK₁ :=
        congrArg Subtype.val
          (QuadraticAlgebra.lift.symm_apply_apply ⟨δK₁, by rw [← sq, hδK₁sq]; simp⟩)
      exact congrArg Subtype.val hω
    intro x
    obtain ⟨y, hy⟩ := hsub x.2
    exact ⟨y, Subtype.ext hy⟩
  let eK₁ : K₀ ≃ₐ[ℚ] K₁ := AlgEquiv.ofBijective φK₁ ⟨φK₁.injective, hφK₁_surj⟩
  have hK₁deg : Module.finrank ℚ K₁ = 2 := by
    rw [← eK₁.toLinearEquiv.finrank_eq]
    exact QuadraticAlgebra.finrank_eq_two ((-31 : ℤ) : ℚ) 0
  let fK : K →ₐ[ℚ] L := IsScalarTower.toAlgHom ℚ K L
  have hK₂deg : Module.finrank ℚ fK.fieldRange = 2 := by
    rw [← fK.equivFieldRange.toLinearEquiv.finrank_eq, hKdeg]
  have hK₁_eq_K₂ : K₁ = fK.fieldRange :=
    eq_of_finrank_eq_two_of_gal_dihedralGroup3 eGal hK₁deg hK₂deg
  let eK : K₀ ≃ₐ[ℚ] K :=
    (eK₁.trans (IntermediateField.equivOfEq hK₁_eq_K₂)).trans fK.equivFieldRange.symm
  have hKdiscr : NumberField.discr K = -31 := by
    rw [← NumberField.discr_eq_discr_of_ringEquiv (f := eK.toRingEquiv)]
    exact QuadraticAlgebra.discr_eq_of_mod_four_eq_one (d := -31) neg31_squarefree (by norm_num)
  have hKhle : NumberField.classNumber K ≤ 3 := by
    rw [← RingEquiv.classNumber_eq eK.toRingEquiv]
    exact classNumber_quadNeg31_le_three
  -- `L/K` is cyclic cubic, hence abelian Galois and unramified at infinite places.
  have hLKdeg : Module.finrank K L = 3 := by
    have ht := Module.finrank_mul_finrank ℚ K L
    rw [hKdeg, hLdeg] at ht
    omega
  have : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  have hLKcyc : IsCyclic Gal(L/K) := isCyclic_of_prime_card (p := 3) (hp := ⟨Nat.prime_three⟩)
    ((IsGalois.card_aut_eq_finrank K L).trans hLKdeg)
  have : IsAbelianGalois K L := ⟨⟩
  have : IsUnramifiedAtInfinitePlaces K L :=
    IsUnramifiedAtInfinitePlaces_of_odd_finrank (by rw [hLKdeg]; decide)
  -- `θL` is an integral root of `f31` generating `L` over `K`, putting `31 ∈ differentIdeal (𝓞 K) (𝓞 L)`.
  let θL : 𝓞 L := ⟨αL, ⟨f31Int, f31Int_monic, by simpa [f31, f31Int, aeval_def] using hαL_aeval⟩⟩
  have hαL_eq : αL ^ 3 + αL + 1 = 0 := by simpa [f31] using hαL_aeval
  have hθL_root : θL ^ 3 + θL + 1 = 0 := by
    apply RingOfIntegers.coe_injective
    simp only [map_add, map_pow, map_one, map_zero]
    exact hαL_eq
  have hθL_notMem_K : (θL : L) ∉ Set.range (algebraMap K L) := by
    rintro ⟨x, hx⟩
    let gE : E →ₐ[ℚ] K := pbE.lift x (by
      rw [hpbE_gen, hminQ]
      apply (algebraMap K L).injective
      have hcomp : algebraMap K L (aeval x f31) = aeval (algebraMap K L x) f31 := by simp [f31]
      rw [hcomp, hx, map_zero]
      exact hαL_aeval)
    have hdiv : Module.finrank ℚ E ∣ Module.finrank ℚ K := by
      let _ : Algebra E K := gE.toAlgebra
      have : IsScalarTower ℚ E K := IsScalarTower.of_algebraMap_eq fun q ↦ (gE.commutes q).symm
      exact ⟨Module.finrank E K, (Module.finrank_mul_finrank ℚ E K).symm⟩
    rw [hEdeg, hKdeg] at hdiv
    norm_num at hdiv
  have hθL_gen : Algebra.adjoin K {algebraMap (𝓞 L) L θL} = ⊤ := by
    have hI : IntermediateField.adjoin K {(θL : L)} = ⊤ := by
      have := IntermediateField.isSimpleOrder_of_finrank_prime K L
        (show Nat.Prime (Module.finrank K L) by rw [hLKdeg]; exact Nat.prime_three)
      rcases eq_bot_or_eq_top (IntermediateField.adjoin K {(θL : L)}) with hbot | htop
      · exfalso
        have hmem : (θL : L) ∈ (⊥ : IntermediateField K L) := by
          rw [← hbot]; exact IntermediateField.mem_adjoin_simple_self K (θL : L)
        obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp hmem
        exact hθL_notMem_K ⟨x, hx⟩
      · exact htop
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic _)]
    exact congrArg IntermediateField.toSubalgebra hI
  have h31_diff : (31 : 𝓞 L) ∈ differentIdeal (𝓞 K) (𝓞 L) := by
    let p : (𝓞 K)[X] := X ^ 3 + X + 1
    have hp0 : aeval θL p = 0 := by simpa [p] using hθL_root
    have hderiv : aeval θL (derivative p) ∈ differentIdeal (𝓞 K) (𝓞 L) :=
      TauCeti.aeval_derivative_mem_differentIdeal_of_aeval_eq_zero (K := K) (L := L) hθL_gen hp0
    have hderiv_val : aeval θL (derivative p) = 3 * θL ^ 2 + 1 := by
      have hd : derivative p = 3 * X ^ 2 + 1 := by
        dsimp only [p]
        rw [derivative_add, derivative_add, derivative_X_pow, derivative_X, derivative_one]
        simp [map_ofNat]
      rw [hd]
      simp only [map_add, map_mul, map_pow, aeval_X, map_one, map_ofNat]
    rw [hderiv_val] at hderiv
    have hbez : (6 * θL ^ 2 - 9 * θL + 4) * (3 * θL ^ 2 + 1) = (31 : 𝓞 L) := by
      linear_combination (18 * θL - 27) * hθL_root
    rw [← hbez]
    exact Ideal.mul_mem_left _ _ hderiv
  -- Every finite prime `w` of `𝓞 L` is unramified over `𝓞 K`.
  have hfin_unram : ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := by
    intro w
    by_cases h31w : (31 : 𝓞 L) ∈ w.asIdeal
    · -- Above `31`: compare `e(w | 31)` via `E ⊆ L` (`≤ 2`) and `K ⊆ L` (`2 ∣ e`).
      have : w.asIdeal.IsPrime := w.isPrime
      have : (Ideal.span {(31 : ℤ)} : Ideal ℤ).IsPrime :=
        (Ideal.span_singleton_prime (by norm_num)).mpr
          (Int.prime_iff_natAbs_prime.mpr (by decide))
      have : (Ideal.span {(31 : ℤ)} : Ideal ℤ).IsMaximal :=
        Ideal.IsPrime.isMaximal inferInstance (by norm_num)
      have hw_over31 : w.asIdeal.LiesOver (Ideal.span {(31 : ℤ)}) := by
        rw [Ideal.liesOver_iff]
        have hle : Ideal.span {(31 : ℤ)} ≤ Ideal.comap (algebraMap ℤ (𝓞 L)) w.asIdeal :=
          (Ideal.span_singleton_le_iff_mem _).mpr (by simpa using h31w)
        have hcomap_ne : Ideal.comap (algebraMap ℤ (𝓞 L)) w.asIdeal ≠ ⊤ :=
          Ideal.IsPrime.ne_top (Ideal.comap_isPrime _ _)
        exact Ideal.IsMaximal.eq_of_le inferInstance hcomap_ne hle
      let P : Ideal (𝓞 K) := w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L))
      have : P.IsPrime := Ideal.comap_isPrime _ _
      have : w.asIdeal.LiesOver P := ⟨rfl⟩
      have : P.LiesOver (Ideal.span {(31 : ℤ)}) := by
        rw [Ideal.liesOver_iff]
        change Ideal.span {(31 : ℤ)} = Ideal.comap (algebraMap ℤ (𝓞 K))
          (Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) w.asIdeal)
        rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq ℤ (𝓞 K) (𝓞 L)]
        exact hw_over31.over
      have h31ramK : 31 ∈ NumberField.ramifiedPrimes K := by
        rw [NumberField.mem_ramifiedPrimes_iff_dvd_discr (K := K) (by decide), hKdiscr]
        norm_num
      have hP_e : P.ramificationIdx ℤ = 2 :=
        NumberField.ramificationIdx_eq_two_of_mem_ramifiedPrimes hKdeg h31ramK P
      let _ : Algebra E L := fE.toAlgebra
      have : IsScalarTower ℚ E L := IsScalarTower.of_algebraMap_eq fun q ↦ (fE.commutes q).symm
      have hLEdeg : Module.finrank E L = 2 := by
        have ht := Module.finrank_mul_finrank ℚ E L
        rw [hEdeg, hLdeg] at ht
        omega
      obtain ⟨𝔭₃, h𝔭₃prime, h𝔭₃over, h𝔭₃e⟩ := exists_unramified_prime_over_31 hmin hgen
      have : 𝔭₃.IsPrime := h𝔭₃prime
      have : 𝔭₃.LiesOver (Ideal.span {(31 : ℤ)}) := h𝔭₃over
      have h𝔭₃bot : 𝔭₃ ≠ ⊥ :=
        Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(31 : ℤ)}) (by norm_num) 𝔭₃
      have : 𝔭₃.IsMaximal := h𝔭₃prime.isMaximal h𝔭₃bot
      obtain ⟨Q₀, -, hQ₀prime, hQ₀under⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 L) 𝔭₃ ⊥ (by simp)
      have : Q₀.IsPrime := hQ₀prime
      have hQ₀over : Q₀.LiesOver 𝔭₃ := ⟨hQ₀under.symm⟩
      have : Q₀.LiesOver (Ideal.span {(31 : ℤ)}) := Ideal.LiesOver.trans Q₀ 𝔭₃ _
      have hQ₀_le_E : Q₀.ramificationIdx (𝓞 E) ≤ 2 := by
        have hsum := Ideal.sum_ramification_inertia_eq_finrank 𝔭₃ (𝓞 L)
        rw [← IsFractionRing.finrank_eq (𝓞 E) E (𝓞 L) L, hLEdeg] at hsum
        let q₀ : 𝔭₃.primesOver (𝓞 L) := ⟨Q₀, hQ₀prime, hQ₀over⟩
        have hle_sum : q₀.1.ramificationIdx (𝓞 E) * q₀.1.inertiaDeg (𝓞 E) ≤
            ∑ q : 𝔭₃.primesOver (𝓞 L), q.1.ramificationIdx (𝓞 E) * q.1.inertiaDeg (𝓞 E) :=
          Finset.single_le_sum
            (f := fun q : 𝔭₃.primesOver (𝓞 L) ↦ q.1.ramificationIdx (𝓞 E) * q.1.inertiaDeg (𝓞 E))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q₀)
        have hfpos : 0 < Q₀.inertiaDeg (𝓞 E) := Ideal.inertiaDeg_pos Q₀ (𝓞 E)
        nlinarith
      have hQ₀_e : Q₀.ramificationIdx ℤ ≤ 2 := by
        rw [Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 E) (T := 𝓞 L) 𝔭₃ Q₀, h𝔭₃e, one_mul]
        exact hQ₀_le_E
      have hw_eq_Q₀ : w.asIdeal.ramificationIdx ℤ = Q₀.ramificationIdx ℤ :=
        Ideal.ramificationIdx_eq_of_isGaloisGroup (Ideal.span {(31 : ℤ)}) w.asIdeal Q₀ Gal(L/ℚ)
      have hwtower : w.asIdeal.ramificationIdx ℤ =
          P.ramificationIdx ℤ * w.asIdeal.ramificationIdx (𝓞 K) :=
        Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 K) (T := 𝓞 L) P w.asIdeal
      have hwpos : 0 < w.asIdeal.ramificationIdx (𝓞 K) :=
        Ideal.ramificationIdx_pos (𝓞 K) w.asIdeal
      have hwe1 : w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
        rw [hP_e] at hwtower
        omega
      exact Ideal.ramificationIdx_eq_one_iff.mp hwe1
    · by_contra hram
      exact h31w (Ideal.le_of_dvd (dvd_differentIdeal_iff.mpr hram) h31_diff)
  have hcondKL : abelianConductor K L = Modulus.one K := by
    apply Modulus.eq_one_of_dvd_one
    rw [← isAdmissibleModulus_iff_abelianConductor_dvd, isAdmissibleModulus_one_iff]
    exact ⟨hfin_unram, inferInstance⟩
  have hKh_eq : NumberField.classNumber K = 3 := by
    have hadm : IsAdmissibleModulus K L (Modulus.one K) := by
      rw [isAdmissibleModulus_one_iff]
      exact ⟨hfin_unram, inferInstance⟩
    have hsurj : Function.Surjective (rayClassArtinMap (K := K) (L := L) (Modulus.one K) hadm) :=
      rayClassArtinMap_surjective hadm
    have h3le : 3 ≤ NumberField.classNumber K := by
      have hle := Nat.card_le_card_of_surjective _ hsurj
      rw [IsGalois.card_aut_eq_finrank K L, hLKdeg,
        Nat.card_congr (oneEquivClassGroup (K := K)).toEquiv, Nat.card_eq_fintype_card] at hle
      exact hle
    omega
  refine ⟨hEnotGal, hEdiscr, ⟨eGal⟩, hKdiscr, hKh_eq, hLKdeg, inferInstance, hcondKL, fun ι ↦ ?_⟩
  exact fieldRange_eq_hilbertClassField_of_unramified_of_finrank_eq_classNumber ι
    hfin_unram inferInstance (hLKdeg.trans hKh_eq.symm)

end Marcus
