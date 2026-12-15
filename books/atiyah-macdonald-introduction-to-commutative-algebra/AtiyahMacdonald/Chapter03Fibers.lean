module

public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! # Spectral images, restrictions and fibers (Exercises 20, 21 and 25) -/

public noncomputable section

namespace AtiyahMacdonald.Chapter03

open PrimeSpectrum TensorProduct

variable {A B : Type*} [CommRing A] [CommRing B]

theorem exercise20 (f : A →+* B) :
    ((∀ P : Ideal A, P.IsPrime → ∃ J : Ideal B, J.comap f = P) ↔
      Function.Surjective (comap f)) ∧
    ((∀ Q : Ideal B, Q.IsPrime → ∃ I : Ideal A, I.map f = Q) →
      Function.Injective (comap f)) := by
  constructor
  · constructor
    · intro h p
      apply (mem_range_comap_iff f).mpr
      obtain ⟨J, hj⟩ := h _ p.isPrime
      rw [← hj, Ideal.comap_map_comap]
    · intro h P hp
      obtain ⟨q, hq⟩ := h ⟨P, hp⟩
      exact ⟨q.asIdeal, congrArg PrimeSpectrum.asIdeal hq⟩
  · intro h p q he
    have fixed (x : PrimeSpectrum B) : (comap f x).asIdeal.map f = x.asIdeal := by
      change (x.asIdeal.comap f).map f = _
      obtain ⟨I, hi⟩ := h _ x.isPrime
      rw [← hi, Ideal.map_comap_map]
    exact PrimeSpectrum.ext ((fixed p).symm.trans (he.symm ▸ fixed q))

open DualNumber TrivSqZeroExt in
theorem exercise20Converse (k : Type*) [Field k] :
    Function.Injective (comap (algebraMap k k[ε])) ∧
    ¬ ∀ Q : Ideal k[ε], Q.IsPrime → ∃ I : Ideal k, I.map (algebraMap k k[ε]) = Q := by
  have test (p : PrimeSpectrum k[ε]) (x : k[ε]) : x ∈ p.asIdeal ↔ x.fst = 0 := by
    constructor
    · intro hx
      by_contra hn
      exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx
        (isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr hn)))
    · intro hx
      apply p.isPrime.mem_of_pow_mem 2
      have hz : x ^ 2 = 0 := by
        rw [pow_two]
        exact TrivSqZeroExt.ext (by simp [hx]) (by simp [hx])
      rw [hz]
      exact Ideal.zero_mem _
  refine ⟨fun p q _ => PrimeSpectrum.ext (Ideal.ext fun x => (test p x).trans (test q x).symm), ?_⟩
  intro h
  obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum k[ε]))
  obtain ⟨I, hi⟩ := h _ p.isPrime
  rcases I.eq_bot_or_top with rfl | rfl
  · have he := (test p ε).mpr rfl
    rw [← hi, Ideal.map_bot, Ideal.mem_bot] at he
    exact one_ne_zero (congrArg TrivSqZeroExt.snd he : (1 : k) = 0)
  · exact p.isPrime.ne_top (hi.symm.trans (Ideal.map_top _))

theorem exercise21 (f : A →+* B) (S : Submonoid A) (I : Ideal A) (a : A) :
    Topology.IsEmbedding (comap (algebraMap A (Localization S))) ∧
    Set.range (comap (algebraMap A (Localization.Away a))) = basicOpen a ∧
    (comap (algebraMap A (Localization S)) ∘
      comap (IsLocalization.map (Localization (S.map f)) f
        (Submonoid.le_comap_map S) : Localization S →+* _) =
      comap f ∘ comap (algebraMap B (Localization (S.map f)))) ∧
    Set.range (comap (algebraMap B (Localization (S.map f)))) =
      comap f ⁻¹' Set.range (comap (algebraMap A (Localization S))) ∧
    (comap (Ideal.Quotient.mk I) ∘ comap (Ideal.quotientMap (I.map f) f Ideal.le_comap_map) =
      comap f ∘ comap (Ideal.Quotient.mk (I.map f))) := by
  refine ⟨localization_comap_isEmbedding _ S, localization_away_comap_range _ a, ?_, ?_, ?_⟩
  · rw [← comap_comp, IsLocalization.map_comp, comap_comp]
  · rw [localization_comap_range _ (S.map f), localization_comap_range _ S]
    ext q
    change Disjoint (f '' (S : Set A)) (q.asIdeal : Set B) ↔
      Disjoint (S : Set A) (f ⁻¹' (q.asIdeal : Set B))
    exact Set.disjoint_image_left
  · rw [← comap_comp, Ideal.quotientMap_comp_mk, comap_comp]

variable (A B) [Algebra A B]

def exercise21Fiber (p : PrimeSpectrum A) :
    ↥(comap (algebraMap A B) ⁻¹' {p}) ≃ₜ PrimeSpectrum (p.asIdeal.ResidueField ⊗[A] B) :=
  preimageHomeomorphFiber A B p

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
def exercise21Quotient (p : PrimeSpectrum A) :
    let L := Localization (Algebra.algebraMapSubmonoid B p.asIdeal.primeCompl)
    PrimeSpectrum (p.asIdeal.ResidueField ⊗[A] B) ≃ₜ
      PrimeSpectrum (L ⧸ (p.asIdeal.map (algebraMap A B)).map (algebraMap B L)) :=
  homeomorphOfRingEquiv (Ideal.Fiber.algEquivAux₁ (S := B) p.asIdeal).toRingEquiv

variable {A B}

theorem rangeOfAlgHom {C : Type*} [CommRing C] [Algebra A C] (g : B →ₐ[A] C) :
    Set.range (comap (algebraMap A C)) ⊆ Set.range (comap (algebraMap A B)) := by
  rintro _ ⟨p, rfl⟩
  exact ⟨comap g.toRingHom p, by rw [← comap_comp_apply, show g.toRingHom.comp (algebraMap A B) = algebraMap A C from g.comp_algebraMap]⟩

/-- Corrected structure map for the tensor product, x ↦ x ⊗ 1. -/
theorem exercise25 (A B C : Type*) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] :
    Set.range (comap (algebraMap A (B ⊗[A] C))) =
      Set.range (comap (algebraMap A B)) ∩ Set.range (comap (algebraMap A C)) := by
  refine Set.Subset.antisymm (Set.subset_inter
    (rangeOfAlgHom Algebra.TensorProduct.includeLeft)
    (rangeOfAlgHom Algebra.TensorProduct.includeRight)) ?_
  rintro p ⟨hb, hc⟩
  let k := p.asIdeal.ResidueField
  have : Nontrivial (k ⊗[A] B) := (nontrivial_iff_mem_rangeComap p).mpr hb
  have : Nontrivial (k ⊗[A] C) := (nontrivial_iff_mem_rangeComap p).mpr hc
  apply (nontrivial_iff_mem_rangeComap p).mp
  let e := (Algebra.TensorProduct.cancelBaseChange A k k (k ⊗[A] B) C).toEquiv.trans
    (Algebra.TensorProduct.assoc A A A k B C).toEquiv
  exact e.injective.nontrivial

end AtiyahMacdonald.Chapter03
