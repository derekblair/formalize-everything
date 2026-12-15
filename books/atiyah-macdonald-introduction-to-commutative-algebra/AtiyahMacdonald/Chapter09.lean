module

public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Tactic.TFAE

public section

namespace AtiyahMacdonald.Chapter09

open IsLocalRing
open scoped nonZeroDivisors NumberField

variable (A : Type*) [CommRing A] [IsDomain A]

theorem dimensionBound (hd : ringKrullDim A = 1) : Ring.DimensionLEOne A :=
  ⟨Ring.krullDimLE_one_iff_of_noZeroDivisors.mp (Ring.krullDimLE_iff.mpr hd.le) _⟩

omit [IsDomain A] in
theorem notField (hd : ringKrullDim A = 1) : ¬ IsField A := by
  intro h
  let := h.toField
  have : Ring.KrullDimLE 0 A := inferInstance
  have := Ring.krullDimLE_iff.mp this
  rw [hd] at this
  exact not_le_of_gt zero_lt_one this

/-- 9.2. The generator in the last clause is uniform over all ideals. -/
theorem dvrCriteria [IsNoetherianRing A] [IsLocalRing A] (hd : ringKrullDim A = 1) :
    List.TFAE [IsDiscreteValuationRing A, IsIntegrallyClosed A,
      (maximalIdeal A).IsPrincipal,
      Module.finrank (ResidueField A) (CotangentSpace A) = 1,
      ∀ I : Ideal A, I ≠ ⊥ → ∃ n : ℕ, I = maximalIdeal A ^ n,
      ∃ x : A, ∀ I : Ideal A, I ≠ ⊥ → ∃ n : ℕ, I = Ideal.span {x ^ n}] := by
  have d := IsDiscreteValuationRing.TFAE A (notField A hd)
  have := dimensionBound A hd
  tfae_have 1 → 2 := fun _ ↦ inferInstance
  tfae_have 2 → 1 := fun _ ↦ (d.out 3 1).mp (show IsDedekindDomain A from {})
  tfae_have 1 ↔ 3 := d.out 1 5
  tfae_have 1 ↔ 4 := d.out 1 6
  tfae_have 1 ↔ 5 := d.out 1 7
  tfae_have 1 → 6
  | h => by
    obtain ⟨x, hx⟩ := (show (maximalIdeal A).IsPrincipal from (d.out 1 5).mp h).principal
    refine ⟨x, fun I hi ↦ ?_⟩
    have hp : ∀ J : Ideal A, J ≠ ⊥ → ∃ n : ℕ, J = maximalIdeal A ^ n := (d.out 1 7).mp h
    obtain ⟨n, hn⟩ := hp I hi
    exact ⟨n, by rw [hn, hx, Ideal.span_singleton_pow]⟩
  tfae_have 6 → 3
  | ⟨x, h⟩ => by
    obtain ⟨n, hn⟩ := h _ (isField_iff_maximalIdeal_eq.not.mp (notField A hd))
    exact ⟨x ^ n, hn⟩
  tfae_finish

/-- The numerical dimension condition singles out the nonfields. -/
theorem dimensionOne (R : Type*) [CommRing R] [IsDedekindDomain R] :
    ringKrullDim R = 1 ↔ ¬ IsField R := by
  refine ⟨notField R, fun hf ↦ eq_of_le_of_not_lt
    (Ring.krullDimLE_iff (n := 1).mp inferInstance) fun h ↦ ?_⟩
  have : Ring.KrullDimLE 0 R := Ring.krullDimLE_iff.mpr (ENat.WithBot.lt_add_one_iff.mp h)
  exact hf Ring.KrullDimLE.isField_of_isDomain

/-- 9.5 -/
theorem integersDedekind (K : Type*) [Field K] [NumberField K] :
    IsDedekindDomain (𝓞 K) ∧ ringKrullDim (𝓞 K) = 1 :=
  ⟨inferInstance, (dimensionOne _).mpr (NumberField.RingOfIntegers.not_isField K)⟩

/-- 9.8, with the dimension convention on p. 93. -/
theorem fractionalCriterion :
    IsDedekindDomain A ↔ ∀ I : FractionalIdeal A⁰ (FractionRing A), I ≠ 0 → IsUnit I := by
  rw [isDedekindDomain_iff_mul_inv_cancel (K := FractionRing A)]
  simp only [FractionalIdeal.mul_inv_cancel_iff_isUnit, bot_eq_zero]

/-- 9.8 with dimension literally equal to one on the left. -/
theorem strictFractionalCriterion :
    (IsDedekindDomain A ∧ ringKrullDim A = 1) ↔
      (¬ IsField A) ∧ ∀ I : FractionalIdeal A⁰ (FractionRing A), I ≠ 0 → IsUnit I := by
  rw [← fractionalCriterion]
  exact ⟨fun h ↦ ⟨notField A h.2, h.1⟩, fun ⟨hf, hd⟩ ↦ ⟨hd, (dimensionOne A).mpr hf⟩⟩

/-- 9.7, excluding the field obstruction. -/
theorem localFractionalCriterion [IsLocalRing A] (h : ¬ IsField A) :
    IsDiscreteValuationRing A ↔
      ∀ I : FractionalIdeal A⁰ (FractionRing A), I ≠ 0 → IsUnit I := by
  rw [← fractionalCriterion]
  constructor
  · intro
    infer_instance
  · intro H
    exact ((IsDiscreteValuationRing.TFAE A h).out 3 1).mp H

theorem fieldObstruction (K : Type*) [Field K] :
    ¬ IsDiscreteValuationRing K ∧
      ∀ I : FractionalIdeal K⁰ (FractionRing K), I ≠ 0 → IsUnit I :=
  ⟨fun _ ↦ IsDiscreteValuationRing.not_isField K (Field.toIsField K),
    (fractionalCriterion K).mp inferInstance⟩

/-- 9.9. Units identify with precisely the nonzero fractional ideals. -/
theorem fractionalGroup (A : Type*) [CommRing A] [IsDedekindDomain A] :
    let f := Units.coeHom (FractionalIdeal A⁰ (FractionRing A))
    Function.Injective f ∧ Set.range f = {I | I ≠ 0} := by
  refine ⟨Units.val_injective, ?_⟩
  ext I
  exact ⟨fun ⟨u, hu⟩ ↦ by subst I; exact u.ne_zero, fun h ↦ (fractionalCriterion A).mp inferInstance I h⟩

end AtiyahMacdonald.Chapter09
