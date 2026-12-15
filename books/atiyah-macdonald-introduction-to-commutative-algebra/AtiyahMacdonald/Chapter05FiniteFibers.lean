module

public import AtiyahMacdonald.Chapter05Exercises
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

public section

namespace AtiyahMacdonald.Chapter05

open Polynomial Ideal

variable {A K L E : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
  [Field K] [Field L] [Field E] [Algebra A K] [IsFractionRing A K]
  [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L]
  [Algebra K E] [Algebra A E] [IsScalarTower A K E] [IsAlgClosed E]

/-- The roots in the algebraic closure are integral and are precisely the
images under field embeddings. Multiplicities need not be one. -/
private theorem conjugates (K E : Type*) [Field K] [Field E] [Algebra A K]
    [IsFractionRing A K] [Algebra K L] [IsScalarTower A K L] [FiniteDimensional K L]
    [Algebra K E] [Algebra A E] [IsScalarTower A K E] [IsAlgClosed E]
    (x : integralClosure A L) :
    ((minpoly A x).map (algebraMap A (integralClosure A E))).Splits ∧
    ∀ y ∈ ((minpoly A x).map (algebraMap A (integralClosure A E))).roots,
      ∃ σ : L →ₐ[K] E, σ x.val = y.val := by
  classical
  have hx := IsIntegralClosure.isIntegral A L x
  have he : ((minpoly A x).map (algebraMap A (integralClosure A E))).rootSet E =
      Set.range (fun σ : L →ₐ[K] E ↦ σ x.val) := by
    rw [rootSet_map, Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly,
      show minpoly K x.val = _ from minpoly.isIntegrallyClosed_eq_field_fractions K L hx,
      rootSet_map]
  have hs : ((minpoly A x).map (algebraMap A (integralClosure A E))).Splits := by
    apply Splits.of_splits_algebraMap (A := E) (IsAlgClosed.splits _)
    rw [he]
    rintro _ ⟨σ, rfl⟩
    exact ⟨⟨_, IsIntegral.map σ (show IsIntegral A x.val from x.property)⟩, rfl⟩
  refine ⟨hs, fun y hy ↦ ?_⟩
  change y.val ∈ Set.range (fun σ : L →ₐ[K] E ↦ σ x.val)
  rw [← he, rootSet, aroots, hs.roots_map_of_injective
    (IsIntegralClosure.algebraMap_injective (integralClosure A E) A E)]
  rw [Finset.mem_coe, Multiset.mem_toFinset]
  exact Multiset.mem_map.mpr ⟨y, hy, rfl⟩

/-- Exercise 15. Every prime in the fiber is the contraction of one
fixed prime in the absolute integral closure along some embedding. -/
theorem exercise15 (A K L : Type*) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [FiniteDimensional K L] (p : Ideal A) [p.IsPrime] :
    (p.primesOver (integralClosure A L)).Finite := by
  classical
  let E := AlgebraicClosure L
  have hinj : Function.Injective (algebraMap A E) := by
    rw [IsScalarTower.algebraMap_eq A K E]
    exact (algebraMap K E).injective.comp (IsFractionRing.injective A K)
  have : FaithfulSMul A (integralClosure A E) :=
    (faithfulSMul_iff_algebraMap_injective A _).mpr fun _ _ h ↦ hinj (congrArg Subtype.val h)
  obtain ⟨P, hP, hp⟩ := lyingOver (integralClosure A E) p
  let f (σ : L →ₐ[K] E) : integralClosure A L →ₐ[A] integralClosure A E :=
    ((σ.restrictScalars A).comp (integralClosure A L).val).codRestrict _ fun x ↦
      IsIntegral.map σ (show IsIntegral A x.val from x.property)
  let Q (σ : L →ₐ[K] E) := P.comap (f σ).toRingHom
  have hQ (σ) : (Q σ).IsPrime := hP.comap _
  have hu (σ) : (Q σ).under A = p := by
    unfold Q
    rw [← hp, under_def, under_def, comap_comap]
    exact congrArg (fun g ↦ P.comap g) (RingHom.ext (f σ).commutes)
  let := Fintype.ofFinite (L →ₐ[K] E)
  refine (Set.finite_range Q).subset ?_
  rintro q ⟨hq, hqp⟩
  have hq' : q.under A = p := hqp.over.symm
  let i : L →ₐ[K] E := IsScalarTower.toAlgHom K L E
  suffices ∃ σ ∈ Finset.univ, q ≤ Q σ by
    obtain ⟨σ, _, hσ⟩ := this
    exact ⟨σ, (incomparable hσ (hq'.trans (hu σ).symm)).symm⟩
  rw [← Ideal.subset_union_prime i i (fun σ _ _ _ ↦ hQ σ)]
  intro x hx
  have hc : (minpoly A x).coeff 0 ∈ q.under A :=
    coeff_zero_mem_comap_of_root_mem hx (minpoly.aeval A x)
  rw [hq', ← hp, under_def, Ideal.mem_comap, ← coeff_map] at hc
  obtain ⟨hs, hr⟩ := conjugates K E x
  rw [hs.coeff_zero_eq_prod_roots_of_monic
    ((minpoly.monic (IsIntegralClosure.isIntegral A L x)).map _),
    P.unit_mul_mem_iff_mem (isUnit_one.neg.pow _), hP.multiset_prod_mem_iff_exists_mem] at hc
  obtain ⟨y, hy, hyP⟩ := hc
  obtain ⟨σ, hσ⟩ := hr y hy
  refine Set.mem_biUnion (Finset.mem_univ σ) ?_
  change f σ x ∈ P
  rwa [show f σ x = y from Subtype.ext hσ]

end AtiyahMacdonald.Chapter05
