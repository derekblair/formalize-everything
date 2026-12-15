module

public import Mathlib.RingTheory.Noetherian.Orzech
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.Support
public import Mathlib.Topology.NoetherianSpace

public section

namespace AtiyahMacdonald.Chapter06

open TopologicalSpace PrimeSpectrum

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

theorem exercise01 (f : M →ₗ[A] M) :
    (IsNoetherian A M → Function.Surjective f → Function.Bijective f) ∧
    (IsArtinian A M → Function.Injective f → Function.Bijective f) :=
  ⟨fun _ ↦ IsNoetherian.bijective_of_surjective_endomorphism f,
    fun _ ↦ IsArtinian.bijective_of_injective_endomorphism f⟩

theorem exercise02 (h : ∀ S : Set {N : Submodule A M // N.FG},
    S.Nonempty → ∃ x ∈ S, ∀ y ∈ S, ¬x < y) : IsNoetherian A M := by
  rwa [isNoetherian_iff_fg_wellFounded, WellFoundedGT, WellFounded.wellFounded_iff_has_min]

theorem exercise03 (P Q : Submodule A M) :
    (IsNoetherian A (M ⧸ P) → IsNoetherian A (M ⧸ Q) → IsNoetherian A (M ⧸ P ⊓ Q)) ∧
    (IsArtinian A (M ⧸ P) → IsArtinian A (M ⧸ Q) → IsArtinian A (M ⧸ P ⊓ Q)) := by
  let f := P.mkQ.prod Q.mkQ
  have hk : LinearMap.ker f = P ⊓ Q := by simp [f, LinearMap.ker_prod]
  have hi := LinearMap.ker_eq_bot.mp ((P ⊓ Q).ker_liftQ_eq_bot f hk.ge hk.le)
  exact ⟨fun _ _ ↦ isNoetherian_of_injective _ hi, fun _ _ ↦ isArtinian_of_injective _ hi⟩

variable (A M)

/-- The action embeds the quotient into the endomorphism module. -/
theorem exercise04Noetherian [IsNoetherian A M] :
    IsNoetherianRing (A ⧸ Module.annihilator A M) := by
  have hk : LinearMap.ker (LinearMap.lsmul A M) = Module.annihilator A M :=
    SetLike.ext fun _ ↦ Module.mem_annihilator_iff_lsmul_eq_zero.symm
  apply isNoetherianRing_iff.mpr
  apply isNoetherian_of_tower A
  exact isNoetherian_of_injective _ (LinearMap.ker_eq_bot.mp
    ((Module.annihilator A M).ker_liftQ_eq_bot _ hk.ge hk.le))

variable (X : Type*) [TopologicalSpace X]

theorem exercise05 [NoetherianSpace X] :
    (∀ S : Set X, NoetherianSpace S) ∧ CompactSpace X :=
  ⟨fun _ ↦ inferInstance, inferInstance⟩

theorem exercise06 :
    List.TFAE [NoetherianSpace X, ∀ S : Opens X, IsCompact (S : Set X),
      ∀ S : Set X, IsCompact S] := by
  tfae_have 1 ↔ 2 := noetherianSpace_iff_opens X
  tfae_have 1 ↔ 3 := noetherianSpace_iff_isCompact
  tfae_finish

theorem exercise07 [NoetherianSpace X] :
    (∃ S : Set (Set X), S.Finite ∧ (∀ t ∈ S, IsClosed t) ∧
      (∀ t ∈ S, IsIrreducible t) ∧ Set.univ = ⋃₀ S) ∧ (irreducibleComponents X).Finite :=
  ⟨NoetherianSpace.exists_finite_set_isClosed_irreducible isClosed_univ,
    NoetherianSpace.finite_irreducibleComponents⟩

theorem exercise08Forward [IsNoetherianRing A] : NoetherianSpace (PrimeSpectrum A) :=
  inferInstance

theorem exercise09 [IsNoetherianRing A] : (minimalPrimes A).Finite :=
  minimalPrimes.finite_of_isNoetherianRing A

theorem exercise10 [IsNoetherian A M] :
    IsClosed (Module.support A M) ∧ NoetherianSpace (Module.support A M) := by
  rw [Module.support_eq_zeroLocus]
  refine ⟨isClosed_zeroLocus _, ?_⟩
  have := exercise04Noetherian A M
  let f := Ideal.Quotient.mk (Module.annihilator A M)
  have h := NoetherianSpace.range (comap f) (continuous_comap f)
  rwa [range_comap_of_surjective _ f Ideal.Quotient.mk_surjective, Ideal.mk_ker] at h

variable {A}

theorem exercise11 {B : Type*} [CommRing B] [NoetherianSpace (PrimeSpectrum B)]
    (f : A →+* B) : IsClosedMap (comap f) ↔
      ∀ (q : PrimeSpectrum B) (p : PrimeSpectrum A), comap f q ≤ p →
        ∃ q' ≥ q, comap f q' = p := by
  have e : SpecializingMap (comap f) ↔ ∀ (q : PrimeSpectrum B) (p : PrimeSpectrum A),
      comap f q ≤ p → ∃ q' ≥ q, comap f q' = p := by
    simp only [SpecializingMap, Relation.Fibration, flip, ge_iff_le, le_iff_specializes]
  rw [← e]
  refine ⟨IsClosedMap.specializingMap, fun h s hs ↦ ?_⟩
  obtain ⟨S, hS, hc, hi, rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hs
  rw [Set.image_sUnion]
  refine (hS.image _).isClosed_sUnion ?_
  rintro _ ⟨t, ht, rfl⟩
  rw [← (hi t ht).closure_genericPoint (hc t ht)]
  exact (specializingMap_iff_isClosed_image_closure_singleton (continuous_comap f)).mp h _

theorem exercise12Forward (R : Type*) [CommRing R] [NoetherianSpace (PrimeSpectrum R)] :
    WellFoundedGT (PrimeSpectrum R) := by
  let e : (PrimeSpectrum R)ᵒᵈ ↪o Closeds (PrimeSpectrum R) :=
    OrderEmbedding.ofMapLEIff (fun p ↦ ⟨zeroLocus p.ofDual.asIdeal, isClosed_zeroLocus _⟩)
      (by
        intro p q
        change zeroLocus (p.ofDual.asIdeal : Set R) ⊆ zeroLocus (q.ofDual.asIdeal : Set R) ↔
          q.ofDual.asIdeal ≤ p.ofDual.asIdeal
        rw [zeroLocus_subset_zeroLocus_iff, p.ofDual.isPrime.radical])
  exact e.wellFoundedLT

end AtiyahMacdonald.Chapter06
