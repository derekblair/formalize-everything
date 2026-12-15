module

public import Mathlib.Topology.ContinuousMap.Ideals
public import Mathlib.RingTheory.Spectrum.Maximal.Topology

/-! # Recovering a compact Hausdorff space from its real functions -/

public section

namespace AtiyahMacdonald.Chapter01.Exercises

open ContinuousMap PrimeSpectrum TopologicalSpace

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

noncomputable def pointIdeal (x : X) : MaximalSpectrum C(X, ℝ) :=
  ⟨idealOfSet ℝ {x}ᶜ, idealOf_compl_singleton_isMaximal ℝ x⟩

theorem exercise26 (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    ∃ μ : X ≃ₜ MaximalSpectrum C(X, ℝ),
      (∀ x f, f ∈ (μ x).asIdeal ↔ f x = 0) ∧
      (∀ f : C(X, ℝ), μ '' {x | f x ≠ 0} = {m | f ∉ m.asIdeal}) ∧
      IsTopologicalBasis (Set.range fun f : C(X, ℝ) => {x | f x ≠ 0}) ∧
      IsTopologicalBasis (Set.range fun f : C(X, ℝ) =>
        {m : MaximalSpectrum C(X, ℝ) | f ∉ m.asIdeal}) := by
  have bij : Function.Bijective (pointIdeal (X := X)) := by
    constructor
    · intro x y h
      have he := congrArg (fun m : MaximalSpectrum C(X, ℝ) => setOfIdeal m.asIdeal) h
      simpa only [pointIdeal, setOfIdeal_ofSet_of_isOpen ℝ isClosed_singleton.isOpen_compl,
        compl_inj_iff, Set.singleton_eq_singleton_iff] using he
    · intro m
      have hm := m.isMaximal
      obtain ⟨x, hx⟩ := setOfIdeal_eq_compl_singleton m.asIdeal
      refine ⟨x, MaximalSpectrum.ext (hm.eq_of_le (pointIdeal x).isMaximal.ne_top ?_).symm⟩
      intro f hf
      apply (mem_idealOfSet_compl_singleton x f).mpr
      by_contra hn
      have h := mem_setOfIdeal.mpr ⟨f, hf, hn⟩
      rw [hx] at h
      exact h rfl
  let e := Equiv.ofBijective _ bij
  let D := fun f : C(X, ℝ) => {m : MaximalSpectrum C(X, ℝ) | f ∉ m.asIdeal}
  have basis : IsTopologicalBasis (Set.range D) := by
    have h := IsTopologicalBasis.induced (@MaximalSpectrum.toPrimeSpectrum C(X, ℝ) _)
      isTopologicalBasis_basic_opens
    rw [← Set.range_comp] at h
    exact h
  have pre (f : C(X, ℝ)) : e ⁻¹' D f = {x | f x ≠ 0} := by
    ext x
    exact not_congr (mem_idealOfSet_compl_singleton x f)
  have cont : Continuous e := by
    apply basis.continuous_iff.mpr
    rintro _ ⟨f, rfl⟩
    rw [pre]
    exact isOpen_ne_fun f.continuous continuous_const
  have op : IsOpenMap e := by
    intro U hU
    apply basis.isOpen_iff.mpr
    rintro _ ⟨x, hx, rfl⟩
    rw [← setOfIdeal_ofSet_of_isOpen ℝ hU, mem_setOfIdeal] at hx
    obtain ⟨f, hf, hn⟩ := hx
    refine ⟨D f, ⟨f, rfl⟩, (not_congr (mem_idealOfSet_compl_singleton x f)).mpr hn, ?_⟩
    intro m hm
    obtain ⟨y, rfl⟩ := e.surjective m
    refine ⟨y, ?_, rfl⟩
    rw [← setOfIdeal_ofSet_of_isOpen ℝ hU, mem_setOfIdeal]
    exact ⟨f, hf, (not_congr (mem_idealOfSet_compl_singleton y f)).mp hm⟩
  refine ⟨e.toHomeomorphOfContinuousOpen cont op, mem_idealOfSet_compl_singleton,
    fun f => ?_, ?_, basis⟩
  · change e '' {x | f x ≠ 0} = D f
    rw [← pre, Set.image_preimage_eq _ e.surjective]
  · have h := IsTopologicalBasis.induced e basis
    rw [← Set.range_comp, show Set.preimage e ∘ D = _ from funext pre] at h
    have ht : ‹TopologicalSpace X› = induced e inferInstance :=
      (e.toHomeomorphOfContinuousOpen cont op).isInducing.eq_induced
    rw [← ht] at h
    exact h

end AtiyahMacdonald.Chapter01.Exercises
