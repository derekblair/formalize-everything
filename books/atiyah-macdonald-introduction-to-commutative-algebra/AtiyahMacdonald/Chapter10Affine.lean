module
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.IntegralClosure.GoingDown
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Jacobson.Ring
public section
namespace AtiyahMacdonald.Chapter10

section Descent

variable (B : Type*) [CommRing B] {A : Type*} [CommRing A] [Algebra B A]

/-- Going down lifts a descent of any prescribed finite length. -/
theorem underHeight [Algebra.HasGoingDown B A] (m : Ideal A) [m.IsPrime] :
    (m.under B).height ≤ m.height := by
  by_cases ht : m.height = ⊤
  · exact ht.symm ▸ le_top
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp ht
  suffices ∀ n : ℕ, ∀ M : PrimeSpectrum A, Order.height M ≤ n →
      Order.height (PrimeSpectrum.comap (algebraMap B A) M) ≤ n by
    rw [← hn]
    let M : PrimeSpectrum A := ⟨m, inferInstance⟩
    rw [show m.under B = (PrimeSpectrum.comap (algebraMap B A) M).asIdeal from rfl,
      PrimeSpectrum.height_eq_orderHeight]
    exact this n M (by rw [← PrimeSpectrum.height_eq_orderHeight]; exact hn.ge)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M hM
    apply Order.height_le_coe_iff.mpr
    intro p hp
    obtain ⟨P, hP, hprime, hover⟩ := M.asIdeal.exists_ideal_lt_liesOver_of_lt
      (q := M.asIdeal.under B) (p := p.asIdeal) hp
    let Q : PrimeSpectrum A := ⟨P, hprime⟩
    have hQ := Order.height_le_coe_iff.mp hM Q hP
    obtain ⟨i, hi⟩ := ENat.ne_top_iff_exists.mp (hQ.trans_le le_top).ne
    have lt : i < n := by exact_mod_cast (hi.trans_lt hQ)
    have he : p = PrimeSpectrum.comap (algebraMap B A) Q :=
      PrimeSpectrum.ext (P.over_def p.asIdeal)
    rw [he]
    exact (ih i lt Q hi.ge).trans_lt (hi.trans_lt hQ)

/-- 11.26, in height form, valid for every prime. -/
theorem integralHeight [IsDomain B] [IsDomain A] [IsIntegrallyClosed B]
    [FaithfulSMul B A] [Algebra.IsIntegral B A] (m : Ideal A) [m.IsPrime] :
    m.height = (m.under B).height := by
  refine le_antisymm ?_ (underHeight B m)
  let M : PrimeSpectrum A := ⟨m, inferInstance⟩
  let f := PrimeSpectrum.comap (algebraMap B A)
  change M.asIdeal.height ≤ (f M).asIdeal.height
  rw [PrimeSpectrum.height_eq_orderHeight, PrimeSpectrum.height_eq_orderHeight]
  exact Order.height_le_height_apply_of_strictMono f
    (fun {x y} h => Ideal.IsIntegral.under_lt_under (R := B)
      (I := x.asIdeal) (J := y.asIdeal) h) M

/-- 11.26. -/
theorem integralLocalDimension [IsDomain B] [IsDomain A] [IsIntegrallyClosed B]
    [FaithfulSMul B A] [Algebra.IsIntegral B A] (m : Ideal A) [m.IsMaximal] :
    (m.under B).IsMaximal ∧
    ringKrullDim (Localization.AtPrime m) =
      ringKrullDim (Localization.AtPrime (m.under B)) := by
  refine ⟨Ideal.isMaximal_under_of_isIntegral_of_isMaximal m, ?_⟩
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height m,
    IsLocalization.AtPrime.ringKrullDim_eq_height (m.under B), integralHeight B m]

end Descent

open scoped nonZeroDivisors

universe u
variable (k A : Type u) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A]

private theorem affineSpaceHeight (n : ℕ) (m : Ideal (MvPolynomial (Fin n) k))
    [m.IsMaximal] : m.height = n := by
  induction n with
  | zero =>
    let e := (MvPolynomial.isEmptyRingEquiv k (Fin 0)).symm
    have := Ideal.comap_isMaximal_of_equiv e (p := m)
    rw [← e.height_comap m, Nat.cast_zero, Ideal.height_eq_zero_iff_eq_bot]
    exact Ideal.eq_bot_of_prime _
  | succ n ih =>
    let R := MvPolynomial (Fin n) k
    let e := (MvPolynomial.finSuccEquiv k n).symm.toRingEquiv
    let M := m.comap e
    have : M.IsMaximal := Ideal.comap_isMaximal_of_equiv e
    have : (M.under R).IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing M
    rw [← e.height_comap m, Polynomial.height_eq_height_add_one (M.under R) M, ih, Nat.cast_succ]

/-- 11.25 and Exercise 3. The point is a closed point of an integral affine variety. -/
theorem affineDimension :
    ∃ d : ℕ, Algebra.trdeg k (FractionRing A) = d ∧
      ∀ m : Ideal A, [m.IsMaximal] → ringKrullDim (Localization.AtPrime m) = d := by
  obtain ⟨d, g, inj, int⟩ := exists_integral_inj_algHom_of_fg k A
  let B := MvPolynomial (Fin d) k
  let : Algebra B A := g.toRingHom.toAlgebra
  have : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).mpr inj
  have : Algebra.IsIntegral B A := ⟨int⟩
  have : IsScalarTower k B A := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  refine ⟨d, ?_, ?_⟩
  · have := IsLocalization.isAlgebraic (FractionRing A) A⁰
    rw [← trdeg_add_eq k A, trdeg_eq_zero (R := A) (A := FractionRing A), add_zero,
      ← trdeg_add_eq k B, trdeg_eq_zero (R := B) (A := A), add_zero]
    simp [B, MvPolynomial.trdeg_of_isDomain]
  · intro m hm
    have := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := B) m
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height m, integralHeight B m,
      affineSpaceHeight k d]
    simp

include k in
/-- 11.27. -/
theorem closedPointDimension (m : Ideal A) [m.IsMaximal] :
    ringKrullDim A = ringKrullDim (Localization.AtPrime m) := by
  obtain ⟨d, _, hd⟩ := affineDimension k A
  rw [hd m]
  apply le_antisymm
  · apply (ringKrullDim_le_iff_isMaximal_height_le _).mpr
    intro p hp
    rw [← IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p), hd p]
  · rw [← hd m, IsLocalization.AtPrime.ringKrullDim_eq_height m]
    exact Ideal.height_le_ringKrullDim_of_isPrime

end AtiyahMacdonald.Chapter10
