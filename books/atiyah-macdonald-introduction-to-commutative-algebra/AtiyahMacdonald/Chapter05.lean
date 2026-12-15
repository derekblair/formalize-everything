module

public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.Tactic.TFAE

public section

namespace AtiyahMacdonald.Chapter05

open Algebra Ideal
universe v
variable {A : Type*} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

/-- The faithful module implication works in any universe. -/
theorem integralOfAction (x : B) (M : Type*) [AddCommGroup M] [Module A M]
    [Module A[x] M] [IsScalarTower A A[x] M] [FaithfulSMul A[x] M] [Module.Finite A M] :
    IsIntegral A x := by
  let f : A[x] →ₐ[A] Module.End A M := Algebra.lsmul A A M
  have hf : Function.Injective f := fun _ _ h ↦
    eq_of_smul_eq_smul fun m : M ↦ DFunLike.congr_fun h m
  let y : A[x] := ⟨x, self_mem_adjoin_singleton A x⟩
  exact ((isIntegral_algHom_iff f hf).mp (Algebra.IsIntegral.isIntegral (f y))).map A[x].val

/-- 5.1. The regular representation supplies a witness in the universe of B. -/
theorem integralCriteria (x : B) :
    List.TFAE [IsIntegral A x, Module.Finite A A[x],
      ∃ C : Subalgebra A B, A[x] ≤ C ∧ Module.Finite A C,
      ∃ (M : Type v) (_ : AddCommGroup M) (_ : Module A M) (_ : Module A[x] M),
        IsScalarTower A A[x] M ∧ FaithfulSMul A[x] M ∧ Module.Finite A M] := by
  tfae_have 1 → 2 := finite_adjoin_simple_of_isIntegral
  tfae_have 2 → 3 := fun h ↦ ⟨_, le_rfl, h⟩
  tfae_have 3 → 4
  | ⟨C, h, hC⟩ => by
    let := (Subalgebra.inclusion h).toAlgebra
    let : IsScalarTower A A[x] C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact ⟨C, inferInstance, inferInstance, inferInstance, inferInstance,
      (faithfulSMul_iff_algebraMap_injective A[x] C).mpr (Subalgebra.inclusion_injective h), hC⟩
  tfae_have 4 → 1
  | ⟨M, _, _, _, _, _, _⟩ => integralOfAction x M
  tfae_finish

/-- 5.2 -/
theorem finiteAdjoin {s : Set B} (hs : s.Finite) (h : ∀ x ∈ s, IsIntegral A x) :
    Module.Finite A (adjoin A s) := finite_adjoin_of_finite_of_isIntegral hs h

/-- 5.3 -/
theorem closureSubring (A : Type*) [CommRing A] (B : Type*) [CommRing B] [Algebra A B] :
    ∃ C : Subring B, (∀ a, algebraMap A B a ∈ C) ∧ ∀ x, x ∈ C ↔ IsIntegral A x :=
  ⟨(integralClosure A B).toSubring, fun _ ↦ isIntegral_algebraMap, fun _ ↦ Iff.rfl⟩

/-- 5.4 -/
theorem transitive (A B C : Type*) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [Algebra.IsIntegral A B] [Algebra.IsIntegral B C] : Algebra.IsIntegral A C :=
  ⟨fun x ↦ isIntegral_trans x (Algebra.IsIntegral.isIntegral (R := B) x)⟩

/-- 5.5 -/
theorem closureClosed {x : B} (h : IsIntegral (integralClosure A B) x) :
    x ∈ integralClosure A B := isIntegral_trans x h

variable [Algebra.IsIntegral A B]

/-- 5.6 (i) -/
theorem quotientIntegral (A : Type*) [CommRing A] [Algebra A B] [Algebra.IsIntegral A B]
    (I : Ideal B) : (Ideal.quotientMap I (algebraMap A B) le_rfl).IsIntegral :=
  RingHom.IsIntegral.quotient _ (algebraMap_isIntegral_iff.mpr inferInstance)

/-- 5.6 (ii) -/
theorem localizationIntegral (S : Submonoid A) (B : Type*) [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] :
    (IsLocalization.map (Localization (algebraMapSubmonoid B S)) (algebraMap A B)
      (show S ≤ (algebraMapSubmonoid B S).comap _ from S.le_comap_map) :
        Localization S →+* _).IsIntegral := isIntegral_localization

/-- 5.7 -/
theorem fieldCriterion [IsDomain A] [IsDomain B] [FaithfulSMul A B] :
    IsField B ↔ IsField A :=
  ⟨isField_of_isIntegral_of_isField (FaithfulSMul.algebraMap_injective A B),
    isField_of_isIntegral_of_isField'⟩

/-- 5.8 -/
theorem maximalCriterion (A : Type*) [CommRing A] [Algebra A B] [Algebra.IsIntegral A B]
    (Q : Ideal B) [Q.IsPrime] : Q.IsMaximal ↔ (Q.under A).IsMaximal :=
  ⟨fun _ ↦ isMaximal_under_of_isIntegral_of_isMaximal Q,
   isMaximal_of_isIntegral_of_isMaximal_under Q⟩

/-- 5.9 -/
theorem incomparable {P Q : Ideal B} [P.IsPrime] [Q.IsPrime] (h : P ≤ Q)
    (e : P.under A = Q.under A) : P = Q := by
  by_contra ne
  exact (Ideal.IsIntegral.under_lt_under (lt_of_le_of_ne h ne) (R := A)).ne e

/-- 5.10 -/
theorem lyingOver (B : Type*) [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    [FaithfulSMul A B] (p : Ideal A) [p.IsPrime] :
    ∃ Q : Ideal B, Q.IsPrime ∧ Q.under A = p := by
  obtain ⟨Q, hp, he⟩ := (inferInstance : Nonempty (primesOver p B)).some
  exact ⟨Q, hp, he.over.symm⟩

end AtiyahMacdonald.Chapter05
