module

public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.HopkinsLevitzki

public section

namespace AtiyahMacdonald.Chapter06

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- 6.7. Read the chains from zero upwards. The embedding records the old
terms in the refinement, including any prescribed endpoints. -/
theorem compositionSeriesLength (s : CompositionSeries (Submodule A M))
    (h₀ : s.head = ⊥) (h₁ : s.last = ⊤) :
    (∀ t : CompositionSeries (Submodule A M), t.head = ⊥ → t.last = ⊤ →
      t.length = s.length) ∧
    (∀ c : LTSeries (Submodule A M), ∃ (t : CompositionSeries (Submodule A M))
      (i : Fin (c.length + 1) ↪ Fin (t.length + 1)),
      t ∘ i = c ∧ t.head = ⊥ ∧ t.last = ⊤) := by
  constructor
  · intro t ht₀ ht₁
    exact_mod_cast (Module.length_compositionSeries t ht₀ ht₁).trans
      (Module.length_compositionSeries s h₀ h₁).symm
  · obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp
      (isFiniteLength_of_exists_compositionSeries ⟨s, h₀, h₁⟩)
    exact fun c ↦ c.exists_relSeries_covBy_and_head_eq_bot_and_last_eq_bot

/-- 6.8. Existence of a full composition series. -/
theorem compositionSeriesIff (A M : Type*) [CommRing A] [AddCommGroup M] [Module A M] :
    (∃ s : CompositionSeries (Submodule A M), s.head = ⊥ ∧ s.last = ⊤) ↔
      IsNoetherian A M ∧ IsArtinian A M :=
  isFiniteLength_iff_exists_compositionSeries.symm.trans isFiniteLength_iff_isNoetherian_isArtinian

/-- 6.9. The middle term being of finite length implies the same for both ends. -/
theorem lengthAdditive {L N : Type*} [AddCommGroup L] [Module A L] [AddCommGroup N]
    [Module A N] (f : L →ₗ[A] M) (g : M →ₗ[A] N) (hf : Function.Injective f)
    (he : Function.Exact f g) (hg : Function.Surjective g) (h : IsFiniteLength A M) :
    IsFiniteLength A L ∧ IsFiniteLength A N ∧
      Module.length A M = Module.length A L + Module.length A N :=
  ⟨h.of_injective hf, h.of_surjective hg, Module.length_eq_add_of_exact f g hf hg he⟩

/-- 6.10. Four finiteness criteria and the numerical formula. -/
theorem vectorSpace (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    List.TFAE [FiniteDimensional K V, IsFiniteLength K V, IsNoetherian K V, IsArtinian K V] ∧
    (FiniteDimensional K V → Module.length K V = Module.finrank K V) := by
  refine ⟨?_, fun _ ↦ Module.length_eq_finrank K V⟩
  have h := IsArtinianRing.tfae (R := K) (M := V)
  tfae_have 1 ↔ 2 := h.out 1 4
  tfae_have 1 ↔ 3 := h.out 1 2
  tfae_have 1 ↔ 4 := h.out 1 3
  tfae_finish

/-- 6.11. Multisets allow repeated factors. Each prime must contain a factor. -/
theorem maximalProduct (s : Multiset (Ideal A)) (hm : ∀ I ∈ s, Ideal.IsMaximal I)
    (hz : s.prod = ⊥) : IsNoetherianRing A ↔ IsArtinianRing A := by
  have h : Ring.KrullDimLE 0 A := by
    refine Ring.krullDimLE_zero_iff.mpr fun P hp ↦ ?_
    obtain ⟨I, hi, hle⟩ := hp.multiset_prod_le.mp (hz.le.trans (bot_le : (⊥ : Ideal A) ≤ P))
    exact (hm I hi).eq_of_le hp.ne_top hle ▸ hm I hi
  rw [isArtinianRing_iff_isNoetherianRing_krullDimLE_zero, and_iff_left h]

end AtiyahMacdonald.Chapter06
