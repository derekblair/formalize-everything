module

public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.IntegralClosure.GoingDown
public import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
public import Mathlib.Algebra.Polynomial.Expand

public section

namespace AtiyahMacdonald.Chapter05

open Algebra Ideal Polynomial
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- 5.12. Membership in the localized subring is expressed by a numerator
in the original closure and a denominator from S. -/
theorem localClosure (S : Submonoid A) (R : Type*) [CommRing R] [Algebra A R]
    [IsLocalization S R] {T : Type*} [CommRing T] [Algebra A T] [Algebra B T]
    [Algebra R T] [IsScalarTower A B T] [IsScalarTower A R T]
    [IsLocalization (algebraMapSubmonoid B S) T] (z : T) :
    IsIntegral R z ↔ ∃ (b : B) (_ : b ∈ integralClosure A B) (s : S),
      (s : A) • z = algebraMap B T b := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h.exists_multiple_integral_of_isLocalization S z
    obtain ⟨⟨b, ⟨_, a, ha, rfl⟩⟩, e⟩ := IsLocalization.surj (algebraMapSubmonoid B S) z
    change z * algebraMap B T (algebraMap A B a) = algebraMap B T b at e
    rw [← IsScalarTower.algebraMap_apply, mul_comm, ← Algebra.smul_def] at e
    change IsIntegral A ((m : A) • z) at hm
    have hmb : IsIntegral A (algebraMap B T ((m : A) • b)) := by
      change IsIntegral A (IsScalarTower.toAlgHom A B T ((m : A) • b))
      rw [map_smul]
      change IsIntegral A ((m : A) • algebraMap B T b)
      rw [← e, smul_comm]
      exact hm.smul a
    obtain ⟨c, hc, hi⟩ := IsLocalization.exists_isIntegral_smul_of_isIntegral_map S hmb
    refine ⟨_, hi, ⟨c, hc⟩ * m * ⟨a, ha⟩, ?_⟩
    simp only [Submonoid.coe_mul, mul_smul, e]
    change _ = IsScalarTower.toAlgHom A B T (c • (m : A) • b)
    rw [map_smul, map_smul]; rfl
  · rintro ⟨b, hb, s, e⟩
    obtain ⟨u, hu⟩ := IsLocalization.map_units R s
    have hi : IsIntegral R (algebraMap B T b) := (show IsIntegral A b from hb).algebraMap.tower_top
    rw [← e, ← IsScalarTower.algebraMap_smul R (s : A) z, ← hu] at hi
    simpa [smul_smul] using hi.smul (↑u⁻¹ : R)

/-- All non-leading coefficients belong to I, with no powers required. -/
def IntegralOverIdeal (I : Ideal A) (x : B) : Prop :=
  ∃ p : A[X], p.Monic ∧ aeval x p = 0 ∧ ∀ i ≠ p.natDegree, p.coeff i ∈ I

/-- 5.14, first in an integral extension. -/
theorem idealCriterion [Algebra.IsIntegral A B] (I : Ideal A) (x : B) :
    IntegralOverIdeal I x ↔ x ∈ (I.map (algebraMap A B)).radical := by
  constructor
  · rintro ⟨p, hp, he, h⟩
    let J := I.map (algebraMap A B)
    have e : p.map (algebraMap A (B ⧸ J)) = X ^ p.natDegree := by
      ext i
      by_cases hi : i = p.natDegree
      · simp [hi, hp]
      · rw [coeff_map, coeff_X_pow, ite_eq_right hi]
        rw [IsScalarTower.algebraMap_apply A B (B ⧸ J)]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ (h i hi))
    refine ⟨p.natDegree, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    have he' := congrArg (aeval (algebraMap B (B ⧸ J) x)) e
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, he, map_zero] at he'
    simpa [Ideal.Quotient.algebraMap_eq]
      using he'.symm
  · rintro ⟨n, hn⟩
    obtain ⟨p, hp, he, h⟩ := exists_monic_aeval_eq_zero_forall_mem_of_mem_map
      (show x ^ (n+1) ∈ I.map (algebraMap A B) by rw [pow_succ]; exact Ideal.mul_mem_right _ _ hn)
    refine ⟨expand A (n+1) p, hp.expand (by omega), by rw [expand_aeval, he], fun i hi ↦ ?_⟩
    rw [natDegree_expand] at hi
    rw [coeff_expand (by omega)]
    split
    · apply h
      exact fun e ↦ hi (by rw [← e, Nat.div_mul_cancel ‹_›])
    · exact I.zero_mem

/-- 5.14. The radical is taken inside C, then included in B. -/
theorem idealClosure (I : Ideal A) (x : B) :
    IntegralOverIdeal I x ↔ ∃ y : integralClosure A B,
      y ∈ (I.map (algebraMap A (integralClosure A B))).radical ∧ y.val = x := by
  simp only [← idealCriterion]
  constructor
  · rintro ⟨p, hp, he, h⟩
    let y : integralClosure A B := ⟨x, p, hp, he⟩
    refine ⟨y, ⟨p, hp, ?_, h⟩, rfl⟩
    apply (show Function.Injective (integralClosure A B).val from Subtype.val_injective)
    rw [map_zero, ← aeval_algHom_apply]
    exact he
  · rintro ⟨y, ⟨p, hp, he, h⟩, rfl⟩
    refine ⟨p, hp, ?_, h⟩
    change aeval ((integralClosure A B).val y) p = 0
    rw [aeval_algHom_apply, he, map_zero]

/-- The two closure assertions in 5.14. -/
theorem idealOperations {I : Ideal A} {x y : B} (hx : IntegralOverIdeal I x)
    (hy : IntegralOverIdeal I y) : IntegralOverIdeal I (x + y) ∧ IntegralOverIdeal I (x * y) := by
  simp only [idealClosure] at hx hy ⊢
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  let J := (I.map (algebraMap A (integralClosure A B))).radical
  exact ⟨⟨a+b, J.add_mem ha hb, rfl⟩, ⟨a*b, J.mul_mem_left a hb, rfl⟩⟩

/-- 5.15. Compute the polynomial in an ambient field containing B. -/
theorem minpolyRadical [FaithfulSMul A B] [IsDomain A] [IsDomain B] [IsIntegrallyClosed A]
    (K L : Type*) [Field K] [Field L] [Algebra A K] [IsFractionRing A K]
    [Algebra A L] [Algebra B L] [FaithfulSMul B L] [Algebra K L]
    [IsScalarTower A B L] [IsScalarTower A K L] {I : Ideal A} {x : B}
    (h : IntegralOverIdeal I x) :
    IsAlgebraic K (algebraMap B L x) ∧
    ∀ i ≠ (minpoly K (algebraMap B L x)).natDegree,
      (minpoly K (algebraMap B L x)).coeff i ∈ algebraMap A K '' (I.radical : Set A) := by
  obtain ⟨p, hp, he, hc⟩ := h
  have hx : IsIntegral A x := ⟨p, hp, he⟩
  refine ⟨(show IsIntegral K (algebraMap B L x) from hx.algebraMap.tower_top).isAlgebraic, ?_⟩
  rw [minpoly.isIntegrallyClosed_eq_field_fractions K L hx, (minpoly.monic hx).natDegree_map]
  intro i hi
  rw [coeff_map]
  refine ⟨_, Ideal.radical_mono ?_ (coeff_mem_radical_span_coeff_of_dvd _ _ hp
    (minpoly.monic hx) (minpoly.isIntegrallyClosed_dvd hx he) i hi), rfl⟩
  exact Ideal.span_le.mpr fun _ ⟨j, hj, e⟩ ↦ e ▸ hc j hj.ne

/-- 5.17 -/
theorem boundingBasis (A K L : Type*) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    ∃ (s : Finset L) (b : Module.Basis s K L),
      (integralClosure A L).toSubmodule ≤ Submodule.span A (Set.range b) := by
  classical
  obtain ⟨s, b, h⟩ := FiniteDimensional.exists_is_basis_integral A K L
  exact ⟨s, _, integralClosure_le_span_dualBasis b h⟩

end AtiyahMacdonald.Chapter05
