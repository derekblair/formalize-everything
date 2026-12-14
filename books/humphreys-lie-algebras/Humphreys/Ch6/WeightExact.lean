import Humphreys.Ch6.Cyclic

/-! # Exactness of weight spaces for weight modules
The ambient representation can be infinite dimensional. Only the
particular weight space in the dimension identity must be finite. -/
noncomputable section
namespace HumphreysCh6
open LieModule Module
variable {K L M Q : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [AddCommGroup Q] [Module K Q] [LieRingModule L Q] [LieModule K L Q]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]

abbrev space (M : Type*) [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (μ : Dual K H) := weightSpace M (μ : H → K)

def SplitWeights (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
    (M : Type*) [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] :=
  ⨆ μ : Dual K H, space M μ = ⊤

def onSpace (φ : M →ₗ⁅K,L⁆ Q) (μ : Dual K H) : space M μ →ₗ[K] space Q μ :=
  φ.toLinearMap.restrict fun y hy => by
    change φ y ∈ weightSpace Q (μ : H → K)
    change y ∈ weightSpace M (μ : H → K) at hy
    rw [mem_weightSpace]
    intro h
    change ⁅h, φ y⁆ = _
    rw [LieSubalgebra.coe_bracket_of_module, ← φ.map_lie,
      ← LieSubalgebra.coe_bracket_of_module, (mem_weightSpace _ _).mp hy h, map_smul]

theorem weight_sum (hs : SplitWeights H M) (x : M) :
    ∃ f : Dual K H →₀ M, (∀ μ, f μ ∈ space M μ) ∧ ∑ μ ∈ f.support, f μ = x := by
  apply (Submodule.mem_iSup_iff_exists_finsupp
    (fun μ : Dual K H => (space M μ).toSubmodule) x).mp
  rw [← LieSubmodule.iSup_toSubmodule, show ⨆ μ : Dual K H, space M μ = ⊤ from hs]
  trivial

theorem split_of_sum (h : ∀ x : M, ∃ (s : Finset (Dual K H)) (f : Dual K H → M),
    (∀ μ, f μ ∈ space M μ) ∧ ∑ μ ∈ s, f μ = x) : SplitWeights H M := by
  apply top_unique
  intro x _
  obtain ⟨s, f, hf, rfl⟩ := h x
  exact sum_mem fun μ _ => (le_iSup (space M) μ) (hf μ)

theorem split_sub (hs : SplitWeights H M) (N : LieSubmodule K L M) : SplitWeights H N := by
  apply split_of_sum
  intro x
  obtain ⟨f, hf, he⟩ := weight_sum hs (x : M)
  have hn (μ : Dual K H) : f μ ∈ N := by
    by_cases h : μ ∈ f.support
    · exact component N μ f.support f hf h (he.symm ▸ x.property)
    · rw [Finsupp.notMem_support_iff.mp h]; exact zero_mem _
  refine ⟨f.support, fun μ => ⟨f μ, hn μ⟩, fun μ => ?_, ?_⟩
  · rw [space, mem_weightSpace]
    intro h
    exact Subtype.ext ((mem_weightSpace _ _).mp (hf μ) h)
  · apply Subtype.ext
    simpa using (show N.incl (∑ i ∈ f.support, (⟨f i, hn i⟩ : N)) = (x : M) by
      rw [map_sum]; exact he)

theorem split_image (hs : SplitWeights H M) (φ : M →ₗ⁅K,L⁆ Q)
    (hφ : Function.Surjective φ) : SplitWeights H Q := by
  apply split_of_sum
  intro y
  obtain ⟨x, rfl⟩ := hφ y
  obtain ⟨f, hf, he⟩ := weight_sum hs x
  exact ⟨f.support, fun μ => φ (f μ), fun μ => (onSpace φ μ ⟨f μ, hf μ⟩).property,
    by rw [← map_sum, he]⟩

theorem onSpace_surjective (hs : SplitWeights H M) (φ : M →ₗ⁅K,L⁆ Q)
    (hφ : Function.Surjective φ) (μ : Dual K H) : Function.Surjective (onSpace φ μ) := by
  classical
  intro y
  obtain ⟨x, hx⟩ := hφ (y : Q)
  obtain ⟨f, hf, he⟩ := weight_sum hs x
  let s := insert μ f.support
  have hsum : ∑ ν ∈ s, f ν = x := by
    rw [← he]
    exact (Finset.sum_subset (Finset.subset_insert _ _) fun i _ hi =>
      Finsupp.notMem_support_iff.mp hi).symm
  let g := fun ν => φ (f ν) - if ν = μ then (y : Q) else 0
  have hg (ν : Dual K H) : g ν ∈ space Q ν := by
    refine sub_mem (onSpace φ ν ⟨f ν, hf ν⟩).property ?_
    split
    · subst ν; exact y.property
    · exact zero_mem _
  have hμ : μ ∈ s := Finset.mem_insert_self ..
  have hz : ∑ ν ∈ s, g ν ∈ (⊥ : LieSubmodule K L Q) := by
    rw [LieSubmodule.mem_bot]
    simp only [g, Finset.sum_sub_distrib, ← map_sum, hsum, hx, Finset.sum_ite_eq',
      ite_eq_left hμ, sub_self]
  have h := component ⊥ μ s g hg hμ hz
  rw [LieSubmodule.mem_bot] at h
  exact ⟨⟨f μ, hf μ⟩, Subtype.ext (sub_eq_zero.mp (by simpa [g] using h : φ (f μ) - (y : Q) = 0))⟩

omit [H.IsCartanSubalgebra] in
theorem onSpace_injective (φ : M →ₗ⁅K,L⁆ Q) (hφ : Function.Injective φ) (μ : Dual K H) :
    Function.Injective (onSpace φ μ) := fun _ _ h => Subtype.ext (hφ (congrArg Subtype.val h))

theorem space_dim_add (hs : SplitWeights H M) (N : LieSubmodule K L M)
    (μ : Dual K H) [FiniteDimensional K (space M μ)] :
    finrank K (space M μ) = finrank K (space N μ) + finrank K (space (M ⧸ N) μ) := by
  let i := onSpace N.incl μ
  let q := onSpace (LieSubmodule.Quotient.mk' N) μ
  have he : LinearMap.range i = LinearMap.ker q := by
    ext x
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, rfl⟩
      exact Subtype.ext ((LieSubmodule.Quotient.mk_eq_zero N).mpr y.val.property)
    · intro hx
      have hx' : x.val ∈ N := (LieSubmodule.Quotient.mk_eq_zero N).mp (congrArg Subtype.val hx)
      refine ⟨⟨⟨x.val, hx'⟩, ?_⟩, rfl⟩
      rw [space, mem_weightSpace]
      intro h
      exact Subtype.ext ((mem_weightSpace _ _).mp x.property h)
  have hr := q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (onSpace_surjective hs _ (LieSubmodule.Quotient.surjective_mk' N) μ),
    finrank_top, ← he, LinearMap.finrank_range_of_inj
      (onSpace_injective N.incl (LieSubmodule.injective_incl N) μ), add_comm] at hr
  exact hr.symm
end HumphreysCh6
