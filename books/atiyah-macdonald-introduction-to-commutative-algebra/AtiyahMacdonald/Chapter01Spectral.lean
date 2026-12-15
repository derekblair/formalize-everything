module

public import AtiyahMacdonald.Chapter01Exercises
public import Mathlib.RingTheory.Ideal.Prod
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Contraction on spectra (Exercise 21) -/

public section

namespace AtiyahMacdonald.Chapter01.Exercises

open PrimeSpectrum

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

theorem exercise21 (f : A →+* B) (g : B →+* C) :
    (∀ a, comap f ⁻¹' (basicOpen a : Set (PrimeSpectrum A)) = basicOpen (f a)) ∧
    Continuous (comap f) ∧
    (∀ I : Ideal A, comap f ⁻¹' zeroLocus I = zeroLocus (I.map f)) ∧
    (∀ J : Ideal B, closure (comap f '' zeroLocus J) = zeroLocus (J.comap f)) ∧
    (Function.Surjective f → Topology.IsClosedEmbedding (comap f) ∧
      Set.range (comap f) = zeroLocus (RingHom.ker f)) ∧
    IsHomeomorph (comap (Ideal.Quotient.mk (nilradical A))) ∧
    (Function.Injective f → DenseRange (comap f)) ∧
    (DenseRange (comap f) ↔ RingHom.ker f ≤ nilradical A) ∧
    comap (g.comp f) = comap f ∘ comap g := by
  refine ⟨fun _ => rfl, continuous_comap f, fun I => ?_, closure_image_comap_zeroLocus f,
    fun hf => ⟨isClosedEmbedding_comap_of_surjective B f hf, range_comap_of_surjective B f hf⟩,
    isHomeomorph_iff_isEmbedding_surjective.mpr
      ⟨isEmbedding_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
       (comap_quotientMk_bijective_of_le_nilradical le_rfl).2⟩,
    fun hf => (denseRange_comap_iff_ker_le_nilRadical f).mpr ?_,
    denseRange_comap_iff_ker_le_nilRadical f, comap_comp f g⟩
  · rw [preimage_comap_zeroLocus]
    exact (zeroLocus_span _).symm
  · intro a ha
    have he : a = 0 := hf (RingHom.mem_ker.mp ha |>.trans (map_zero f).symm)
    rw [he]
    exact Ideal.zero_mem _

/-- The two points above the closed and generic points are both closed. -/
theorem exercise21vii [IsDomain A] (P : Ideal A) (hp : P.IsPrime) (hn : P ≠ ⊥)
    (hu : ∀ Q : Ideal A, Q.IsPrime → Q ≠ ⊥ → Q = P)
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K] :
    let f := (Ideal.Quotient.mk P).prod (algebraMap A K)
    Function.Bijective (comap f) ∧ ¬ IsHomeomorph (comap f) := by
  intro f
  have hm : P.IsMaximal := by
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal P hp.ne_top
    exact hu M hM.isPrime (fun h => hn (bot_unique (h ▸ hle))) ▸ hM
  let := Ideal.Quotient.field P
  let s : PrimeSpectrum ((A ⧸ P) × K) :=
    ⟨Ideal.prod ⊥ ⊤, Ideal.isPrime_ideal_prod_top⟩
  let t : PrimeSpectrum ((A ⧸ P) × K) :=
    ⟨RingHom.ker (RingHom.snd (A ⧸ P) K),
      (RingHom.ker_isMaximal_of_surjective _ fun a => ⟨(0, a), rfl⟩).isPrime⟩
  have hs : (comap f s).asIdeal = P := by
    ext a
    change ((Ideal.Quotient.mk P a, algebraMap A K a) ∈ Ideal.prod ⊥ ⊤) ↔ _
    simp [Ideal.mem_prod, Ideal.Quotient.eq_zero_iff_mem]
  have ht : (comap f t).asIdeal = ⊥ := by
    ext a
    change algebraMap A K a = 0 ↔ a ∈ (⊥ : Ideal A)
    simp [map_eq_zero_iff _ (IsFractionRing.injective A K)]
  have two (z : PrimeSpectrum ((A ⧸ P) × K)) : z = s ∨ z = t := by
    rcases (Ideal.ideal_prod_prime _).mp z.isPrime with ⟨p, h, e⟩ | ⟨p, h, e⟩
    · rw [p.eq_bot_or_top.resolve_right h.ne_top] at e
      exact Or.inl (PrimeSpectrum.ext e)
    · rw [p.eq_bot_or_top.resolve_right h.ne_top] at e
      right
      apply PrimeSpectrum.ext
      rw [e]
      ext a
      simp [Ideal.mem_prod, t, RingHom.mem_ker]
  have ne : comap f s ≠ comap f t := fun h =>
    hn (hs.symm.trans ((congrArg PrimeSpectrum.asIdeal h).trans ht))
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x y h
    rcases two x with rfl | rfl <;> rcases two y with rfl | rfl <;> grind
  · intro x
    by_cases h : x.asIdeal = ⊥
    · exact ⟨t, PrimeSpectrum.ext (ht.trans h.symm)⟩
    exact ⟨s, PrimeSpectrum.ext (hs.trans (hu _ x.isPrime h).symm)⟩
  · intro h
    have hc := h.isClosedMap _ ((isClosed_singleton_iff_isMaximal t).mpr
      (RingHom.ker_isMaximal_of_surjective (RingHom.snd (A ⧸ P) K) fun a => ⟨(0, a), rfl⟩))
    rw [Set.image_singleton, isClosed_singleton_iff_isMaximal, ht] at hc
    exact hn (hc.eq_of_le hp.ne_top bot_le).symm

end AtiyahMacdonald.Chapter01.Exercises
