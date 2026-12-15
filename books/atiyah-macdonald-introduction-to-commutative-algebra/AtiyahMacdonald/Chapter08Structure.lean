module

public import AtiyahMacdonald.Chapter08
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.PrincipalIdealDomainOfPrime
public import Mathlib.Tactic.TFAE

public section

namespace AtiyahMacdonald.Chapter08

open IsLocalRing

/-- 8.7, existence. Use the localizations themselves as the factors. -/
theorem decomposition (A : Type*) [CommRing A] [IsArtinianRing A] :
    Finite (PrimeSpectrum A) ∧
    (∀ p : PrimeSpectrum A, IsArtinianRing (Localization.AtPrime p.asIdeal) ∧
      IsLocalRing (Localization.AtPrime p.asIdeal)) ∧
    Nonempty (A ≃+* ∀ p : PrimeSpectrum A, Localization.AtPrime p.asIdeal) :=
  ⟨inferInstance, fun _ ↦ ⟨inferInstance, inferInstance⟩,
    ⟨(PrimeSpectrum.toPiLocalizationEquiv A).toRingEquiv⟩⟩

section Uniqueness

variable {ι κ : Type*} {R : ι → Type*} {S : κ → Type*}
  [∀ i, CommRing (R i)] [∀ j, CommRing (S j)]

/-- One summand of the partition of unity maps to a unit, so agreement
on that coordinate suffices for agreement of the images. -/
private theorem coordinate [Finite ι] {B : Type*} [CommRing B] [IsLocalRing B]
    (f : (∀ i, R i) →+* B) :
    ∃ i, ∀ x y, x i = y i → f x = f y := by
  classical
  let := Fintype.ofFinite ι
  have h : IsUnit (∑ i, f (Pi.single i 1)) := by
    rw [← map_sum]
    have he : (∑ i, Pi.single i (1 : R i)) = (1 : ∀ i, R i) := by
      ext j
      simp [Finset.sum_apply]
    rw [he, map_one]
    exact isUnit_one
  obtain ⟨i, _, hi⟩ := exists_of_isUnit_sum h
  refine ⟨i, fun x y hxy ↦ hi.mul_left_cancel ?_⟩
  rw [← map_mul, ← map_mul]
  congr 1
  ext j
  by_cases hj : j = i
  · subst j
    simp [hxy]
  · simp [hj]

private theorem inverseIndex [∀ i, Nontrivial (R i)]
    (e : (∀ i, R i) ≃+* ∀ j, S j) (u : κ → ι) (v : ι → κ)
    (hu : ∀ j x y, x (u j) = y (u j) → e x j = e y j)
    (hv : ∀ i x y, x (v i) = y (v i) → e.symm x i = e.symm y i) :
    Function.LeftInverse u v := by
  classical
  intro i
  by_contra h
  have he := hv i _ _ (hu (v i) (Pi.single i 1) 0 (by simp [h]))
  simp at he

/-- 8.7, uniqueness. The isomorphism of products induces a bijection
of indices and an isomorphism on each matched pair of factors. -/
theorem uniqueFactors [Finite ι] [Finite κ] [∀ i, IsLocalRing (R i)]
    [∀ j, IsLocalRing (S j)] (e : (∀ i, R i) ≃+* ∀ j, S j) :
    ∃ σ : ι ≃ κ, Nonempty (∀ i, R i ≃+* S (σ i)) := by
  classical
  choose u hu using fun j ↦ coordinate ((Pi.evalRingHom S j).comp e.toRingHom)
  choose v hv using fun i ↦ coordinate ((Pi.evalRingHom R i).comp e.symm.toRingHom)
  have hl := inverseIndex e u v hu hv
  have hr := inverseIndex e.symm v u hv hu
  refine ⟨⟨v, u, hl, hr⟩, ⟨fun i ↦ ?_⟩⟩
  change R i ≃+* S (v i)
  have hf (x y : ∀ i, R i) (h : x i = y i) : e x (v i) = e y (v i) :=
    hu (v i) x y (by rw [hl i]; exact h)
  refine { toFun := fun x ↦ e (Pi.single i x) (v i)
           invFun := fun y ↦ e.symm (Pi.single (v i) y) i
           left_inv := fun x ↦ ?_
           right_inv := fun y ↦ ?_
           map_mul' := fun x y ↦ ?_
           map_add' := fun x y ↦ ?_ }
  · exact (hv i _ (e (Pi.single i x)) (by simp)).trans (by simp)
  · exact (hf _ (e.symm (Pi.single (v i) y)) (by simp)).trans (by simp)
  · exact (hf _ (Pi.single i x * Pi.single i y) (by simp)).trans (by simp)
  · exact (hf _ (Pi.single i x + Pi.single i y) (by simp)).trans (by simp)

end Uniqueness

/-- 8.8 -/
theorem principalCriteria (A : Type*) [CommRing A] [IsArtinianRing A] [IsLocalRing A] :
    List.TFAE [∀ I : Ideal A, I.IsPrincipal, (maximalIdeal A).IsPrincipal,
      Module.finrank (ResidueField A) (CotangentSpace A) ≤ 1] := by
  tfae_have 1 → 2 := fun h ↦ h _
  tfae_have 2 ↔ 3 := finrank_cotangentSpace_le_one_iff.symm
  tfae_have 2 → 1 := by
    intro h
    apply (IsPrincipalIdealRing.of_prime ?_).principal
    intro p hp
    rwa [eq_maximalIdeal (primeMaximal A p hp)]
  tfae_finish

end AtiyahMacdonald.Chapter08
