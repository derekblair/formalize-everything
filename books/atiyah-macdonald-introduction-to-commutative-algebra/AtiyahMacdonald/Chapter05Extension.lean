module

public import AtiyahMacdonald.Chapter05Valuations
public import Mathlib.RingTheory.TensorProduct.Nontrivial
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot
public import Mathlib.RingTheory.FiniteStability

public section

namespace AtiyahMacdonald.Chapter05

open Algebra TensorProduct
universe w

/-- 5.24 and Exercise 18. -/
theorem finiteFieldExtension (k L : Type*) [Field k] [Field L] [Algebra k L]
    [Algebra.FiniteType k L] : FiniteDimensional k L ∧ Algebra.IsAlgebraic k L := by
  have := finite_of_finite_type_of_isJacobsonRing k L
  exact ⟨this, inferInstance⟩

variable {A B : Type*} [CommRing A] [CommRing B] [IsDomain A] [Algebra A B]
  [Algebra.FiniteType A B]

/-- Clear one denominator for the images of all the generators. -/
theorem clearGenerators {L : Type*} [Field L] [Algebra A L] [FaithfulSMul A L]
    [Algebra.IsAlgebraic A L] (φ : B →ₐ[A] L) :
    ∃ u : A, u ≠ 0 ∧ ∀ (Ω : Type w) [Field Ω] [IsAlgClosed Ω] (f : A →+* Ω), f u ≠ 0 →
      ∃ g : B →+* Ω, ∀ a, g (algebraMap A B a) = f a := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := A) (A := B)
  obtain ⟨u, hu, hi⟩ := Algebra.IsAlgebraic.exists_integral_multiples A (s.image φ)
  let R := Localization.Away u
  have inj := FaithfulSMul.algebraMap_injective A L
  have hunit : IsUnit (algebraMap A L u) := isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ inj).mpr hu)
  let j : R →+* L := IsLocalization.Away.lift u hunit
  let := j.toAlgebra
  have : IsScalarTower A R L := IsScalarTower.of_algebraMap_eq fun a ↦
    (IsLocalization.Away.lift_eq u hunit a).symm
  have : FaithfulSMul R L := by
    apply (faithfulSMul_iff_algebraMap_injective R L).mpr
    rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers u)]
    intro x y
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, inj.eq_iff,
      (IsLocalization.injective R (powers_le_nonZeroDivisors_of_noZeroDivisors hu)).eq_iff]
  let C := integralClosure R L
  have : FaithfulSMul R C := (faithfulSMul_iff_algebraMap_injective R C).mpr fun x y e ↦
    (FaithfulSMul.algebraMap_injective R L) (congrArg Subtype.val e)
  have hφ : ∀ b, φ b ∈ C := by
    suffices h : ⊤ ≤ (C.restrictScalars A).comap φ from fun b ↦ h (Algebra.mem_top)
    rw [← hs]
    apply Algebra.adjoin_le
    intro b hb
    change IsIntegral R (φ b)
    have ht : IsIntegral R (u • φ b) := (hi _ (Finset.mem_image_of_mem φ hb)).tower_top
    obtain ⟨v, hv⟩ := IsLocalization.Away.algebraMap_isUnit (S := R) u
    rw [← IsScalarTower.algebraMap_smul R u, ← hv] at ht
    simpa [smul_smul] using ht.smul (↑v⁻¹ : R)
  refine ⟨u, hu, ?_⟩
  intro Ω _ _ f hf
  let F : R →+* Ω := IsLocalization.Away.lift u (isUnit_iff_ne_zero.mpr hf)
  obtain ⟨g, hg⟩ := exercise02 C F
  let ψ := φ.codRestrict (C.restrictScalars A) hφ
  refine ⟨g.comp ψ.toRingHom, fun a ↦ ?_⟩
  change g (ψ (algebraMap A B a)) = _
  rw [ψ.commutes]
  change g (algebraMap A C a) = _
  rw [IsScalarTower.algebraMap_apply A R C, hg]
  exact IsLocalization.Away.lift_eq u _ a

/-- Exercise 21. Take a closed point of the generic fiber. -/
theorem exercise21 (A B : Type*) [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [Algebra A B] [FaithfulSMul A B] [Algebra.FiniteType A B] :
    ∃ u : A, u ≠ 0 ∧ ∀ (Ω : Type w) [Field Ω] [IsAlgClosed Ω] (f : A →+* Ω), f u ≠ 0 →
      ∃ g : B →+* Ω, ∀ a, g (algebraMap A B a) = f a := by
  let K := FractionRing A
  let T := K ⊗[A] B
  have : Nontrivial T := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain
    A K B (IsFractionRing.injective A K) (FaithfulSMul.algebraMap_injective A B)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal T
  let L := T ⧸ m
  let := Ideal.Quotient.field m
  have := (finiteFieldExtension K L).2
  have := IsLocalization.isAlgebraic K (nonZeroDivisors A)
  have := Algebra.IsAlgebraic.trans A K L
  have : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).mpr (by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K))
  exact clearGenerators ((Ideal.Quotient.mkₐ A m).comp Algebra.TensorProduct.includeRight)

/-- 5.23. Inverting v first ensures its image stays nonzero. -/
theorem extension (A : Type*) [CommRing A] [IsDomain A] [IsDomain B] [Algebra A B]
    [FaithfulSMul A B] [Algebra.FiniteType A B] {v : B} (hv : v ≠ 0) :
    ∃ u : A, u ≠ 0 ∧ ∀ (Ω : Type w) [Field Ω] [IsAlgClosed Ω] (f : A →+* Ω), f u ≠ 0 →
      ∃ g : B →+* Ω, (∀ a, g (algebraMap A B a) = f a) ∧ g v ≠ 0 := by
  let D := Localization.Away v
  have := Localization.Away.isDomain hv
  have : FaithfulSMul A D := (faithfulSMul_iff_algebraMap_injective A D).mpr (by
    rw [IsScalarTower.algebraMap_eq A B D]
    exact (IsLocalization.injective D (powers_le_nonZeroDivisors_of_noZeroDivisors hv)).comp
      (FaithfulSMul.algebraMap_injective A B))
  obtain ⟨u, hu, h⟩ := exercise21.{w} A D
  refine ⟨u, hu, ?_⟩
  intro Ω _ _ f hf
  obtain ⟨g, hg⟩ := h Ω f hf
  exact ⟨g.comp (algebraMap B D), fun a ↦ by
    rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, hg],
    ((IsLocalization.Away.algebraMap_isUnit (S := D) v).map g).ne_zero⟩

end AtiyahMacdonald.Chapter05
