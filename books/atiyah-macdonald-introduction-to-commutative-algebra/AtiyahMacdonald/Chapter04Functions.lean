module

public import AtiyahMacdonald.Chapter04
public import AtiyahMacdonald.Chapter01Functions

public section

namespace AtiyahMacdonald.Chapter04.Exercises

/-- 6. Choose a point above each component. A function supported away
from all these points belongs to every component. -/
theorem exercise06 (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X] [Infinite X] :
    ¬ ∃ t : Finset (Ideal C(X, ℝ)), t.inf id = ⊥ ∧ ∀ J ∈ t, J.IsPrimary := by
  rintro ⟨t, he, ht⟩
  obtain ⟨μ, hμ, _, basis, _⟩ := Chapter01.Exercises.exercise26 X
  have points (J : t) : ∃ x : X, J.val.radical ≤ (μ x).asIdeal := by
    obtain ⟨m, hm, h⟩ := Ideal.exists_le_maximal J.val.radical
      (Ideal.isPrime_radical (ht J J.property)).ne_top
    exact ⟨μ.symm ⟨m, hm⟩, by rw [μ.apply_symm_apply]; exact h⟩
  choose p hp using points
  have hf := Set.finite_range p
  obtain ⟨x, hx⟩ := hf.exists_notMem
  obtain ⟨u, v, hu, hv, hxu, hpv, hd⟩ := normal_separation
    (isClosed_singleton (X := X) (x := x)) hf.isClosed (Set.disjoint_singleton_left.mpr hx)
  obtain ⟨_, ⟨f, rfl⟩, hfx, hfu⟩ := basis.exists_subset_of_mem_open (hxu (Set.mem_singleton x)) hu
  have hz : f ∈ t.inf id := by
    rw [Submodule.mem_finsetInf]
    intro J hJ
    let j : t := ⟨J, hJ⟩
    obtain ⟨_, ⟨g, rfl⟩, hg, hgv⟩ := basis.exists_subset_of_mem_open
      (hpv (Set.mem_range_self j)) hv
    have hfg : f * g = 0 := by
      ext y
      simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply, mul_eq_zero]
      by_cases hy : f y = 0
      · exact Or.inl hy
      exact Or.inr (by_contra fun h ↦ Set.disjoint_left.mp hd (hfu hy) (hgv h))
    exact ((Ideal.isPrimary_iff.mp (ht J hJ)).2 (show f * g ∈ J by rw [hfg]; exact J.zero_mem)).resolve_right
      fun h ↦ hg ((hμ _ _).mp (hp j h))
  rw [he, Submodule.mem_bot] at hz
  exact hfx (by rw [hz]; rfl)

end AtiyahMacdonald.Chapter04.Exercises
