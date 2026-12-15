module

public import AtiyahMacdonald.Chapter05Jacobson
public import Mathlib.RingTheory.Spectrum.Prime.Jacobson

public section

namespace AtiyahMacdonald.Chapter05

open TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

def VeryDense (S : Set X) : Prop :=
  ∀ Z : Set X, Z.Nonempty → IsLocallyClosed Z → (Z ∩ S).Nonempty

def restrictOpen (S : Set X) (U : Opens X) : Opens S :=
  ⟨Subtype.val ⁻¹' U, U.isOpen.preimage continuous_subtype_val⟩

/-- Exercise 26, the three tests for very dense subsets. -/
theorem exercise26topology (S : Set X) :
    List.TFAE [VeryDense S, ∀ E : Set X, IsClosed E → closure (E ∩ S) = E,
      Function.Bijective (restrictOpen S)] := by
  tfae_have 1 → 2 := by
    intro h E hE
    refine Set.Subset.antisymm (closure_minimal Set.inter_subset_left hE) ?_
    intro x hx
    apply mem_closure_iff.mpr
    intro U hU hu
    rw [← Set.inter_assoc]
    exact h _ ⟨x, hu, hx⟩ ⟨U, E, hU, hE, rfl⟩
  tfae_have 2 → 3 := by
    intro h
    constructor
    · intro U V he
      have e : (U : Set X)ᶜ ∩ S = (V : Set X)ᶜ ∩ S := by
        ext x
        by_cases hx : x ∈ S
        · have iff : x ∈ U ↔ x ∈ V :=
            SetLike.ext_iff.mp he (⟨x, hx⟩ : S)
          simp [hx, iff]
        · simp [hx]
      exact SetLike.coe_injective (compl_injective
        ((h _ U.isOpen.isClosed_compl).symm.trans
          ((congrArg closure e).trans (h _ V.isOpen.isClosed_compl))))
    · intro U
      obtain ⟨V, hV, he⟩ := isOpen_induced_iff.mp U.isOpen
      exact ⟨⟨V, hV⟩, SetLike.coe_injective he⟩
  tfae_have 3 → 1 := by
    rintro h _ ⟨x, hx⟩ ⟨U, E, hU, hE, rfl⟩
    by_contra hn
    have he : (⟨U, hU⟩ : Opens X) = ⟨U ∩ Eᶜ, hU.inter hE.isOpen_compl⟩ := by
      apply h.injective
      apply SetLike.ext
      intro y
      exact ⟨fun hy ↦ ⟨hy, fun ye ↦ hn ⟨y, ⟨hy, ye⟩, y.property⟩⟩, fun hy ↦ hy.1⟩
    have hx' : x ∈ (⟨U, hU⟩ : Opens X) := hx.1
    rw [he] at hx'
    exact hx'.2 hx.2
  tfae_finish

open PrimeSpectrum

/-- Exercise 26, spectral criteria. A nonmaximal prime failing the strict
intersection test of Exercise 23 would be isolated inside its closure. -/
theorem exercise26 (A : Type*) [CommRing A] :
    List.TFAE [IsJacobsonRing A,
      VeryDense {x : PrimeSpectrum A | x.asIdeal.IsMaximal},
      ∀ x : PrimeSpectrum A, IsLocallyClosed {x} → IsClosed {x}] := by
  have he : {x : PrimeSpectrum A | x.asIdeal.IsMaximal} = closedPoints (PrimeSpectrum A) :=
    Set.ext fun x ↦ (isClosed_singleton_iff_isMaximal x).symm
  tfae_have 1 → 2 := by
    rw [he]
    exact fun h ↦ jacobsonSpace_iff_locallyClosed.mp (isJacobsonRing_iff_jacobsonSpace.mp h)
  tfae_have 2 → 3 := by
    rw [he]
    intro h x hx
    obtain ⟨y, rfl : y = x, hy⟩ := h _ (Set.singleton_nonempty x) hx
    exact hy
  tfae_have 3 → 1 := by
    intro h
    apply jacobsonOfStrict
    intro p hp hn
    refine le_antisymm (le_sInf fun _ hi ↦ hi.1.le) ?_
    intro a ha
    by_contra hna
    let x : PrimeSpectrum A := ⟨p, hp⟩
    apply hn
    apply (isClosed_singleton_iff_isMaximal x).mp
    apply h
    refine ⟨basicOpen a, zeroLocus (p : Set A), (basicOpen a).isOpen, isClosed_zeroLocus _, ?_⟩
    ext y
    change y = x ↔ a ∉ y.asIdeal ∧ p ≤ y.asIdeal
    constructor
    · rintro rfl
      exact ⟨hna, le_rfl⟩
    · rintro ⟨hy, hl⟩
      exact PrimeSpectrum.ext (show y.asIdeal = p from
        (hl.eq_or_lt.resolve_right fun lt ↦ hy (Ideal.mem_sInf.mp ha ⟨lt, y.isPrime⟩)).symm)
  tfae_finish

end AtiyahMacdonald.Chapter05
