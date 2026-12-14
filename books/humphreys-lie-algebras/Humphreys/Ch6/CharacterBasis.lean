import Humphreys.Ch6.Characters
import TauCeti.Algebra.Lie.HighestWeight.OrbitSum

/-! # Proposition 22.5A. The integral character basis

All coefficients live in the group ring of the full dual. The integral
lattice condition is imposed on the support. Different cosets of the root
lattice need not have a common upper bound in the root order. -/

namespace HumphreysCh6
open LieAlgebra Module TauCeti RootPairing
open scoped Classical

variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  (b : (IsKilling.rootSystem H).Base)
local notation "P" => IsKilling.rootSystem H

theorem maximal_in_finset (s : Finset (Dual K H)) (hs : s.Nonempty) :
    ∃ μ ∈ s, ∀ ν ∈ s, ν - μ ∈ posRootCone P b → ν = μ := by
  let below := fun μ : Dual K H => s.filter fun χ => μ - χ ∈ posRootCone P b
  obtain ⟨μ, hm, hmax⟩ := s.exists_max_image (fun μ => (below μ).card) hs
  refine ⟨μ, hm, fun ν hn hnm => ?_⟩
  have hle : below μ ⊆ below ν := by
    intro χ hχ
    obtain ⟨hx, hy⟩ := Finset.mem_filter.mp hχ
    exact Finset.mem_filter.mpr ⟨hx, by simpa using add_mem hnm hy⟩
  have he := Finset.eq_of_subset_of_card_le hle (hmax ν hn)
  have hn' : ν ∈ below μ := by rw [he]; simp [below, hn]
  exact sub_eq_zero.mp (eq_zero_of_add_eq_zero_of_mem_posRootCone P b hnm
    (Finset.mem_filter.mp hn').2 (by abel))

attribute [local instance] RootPairing.finite_weylGroup

private theorem orbit_mem {μ : Dual K H} (hm : IsDominantIntegral b μ) :
    (P).weightOrbitSum μ ∈ Submodule.span ℤ (Set.range (irreducibleFormalCharacter b)) := by
  induction he : ((P).dominantWeightsBelow b μ).card using Nat.strong_induction_on
      generalizing μ with
  | _ n ih =>
    have _ := finiteDimensional_irreducibleQuotient_of_isDominantIntegral hm
    have hh := formalCharacter_irreducibleQuotient_eq_orbitSum_add_lower (b := b) (lam := μ)
    rw [eq_sub_iff_add_eq.mpr hh.symm]
    refine Submodule.sub_mem _ (Submodule.subset_span
      ⟨⟨μ, hm⟩, irreducibleFormalCharacter_def b ⟨μ, hm⟩⟩) (Submodule.sum_mem _ fun ν hν => ?_)
    obtain ⟨hne, hν⟩ := Finset.mem_erase.mp hν
    refine Submodule.smul_mem _ _ (ih _ ?_
      (mem_dominantWeightsBelow_iff_isDominantIntegral.mp hν).2 rfl)
    rw [← he]
    exact Finset.card_lt_card (dominantWeightsBelow_ssubset_of_mem_of_ne
      (isDominantIntegral_iff.mp hm) hν hne)

theorem dominant_of_maximal {s : Finset (Dual K H)} {μ : Dual K H}
    (hmax : ∀ ν ∈ s, ν - μ ∈ posRootCone P b → ν = μ)
    (hr : ∀ i, (P).reflection i μ ∈ s)
    (hint : ∀ i, ∃ z : ℤ, (P).coroot' i μ = (z : K)) : IsDominantIntegral b μ := by
  rw [isDominantIntegral_iff_forall_coroot']
  intro i hi
  obtain ⟨z, hz'⟩ := hint i
  cases z with
  | ofNat k => exact ⟨k, by simpa using hz'⟩
  | negSucc k =>
    have hd : (P).reflection i μ - μ = (k+1) • (P).root i := by
      rw [(P).reflection_apply, hz', Int.cast_smul_eq_zsmul, negSucc_zsmul]
      abel
    have hn := hmax _ (hr i) (hd.symm ▸ nsmul_mem
      (root_mem_posRootCone_of_mem_posRoots P b (support_subset_posRoots P b hi)) (k+1))
    rw [hn, sub_self] at hd
    exact False.elim ((smul_ne_zero (Nat.succ_ne_zero k) ((P).ne_zero i)) hd.symm)

theorem proposition_22_5A (f : AddMonoidAlgebra ℤ (Dual K H))
    (hf : IsWeylInvariant P f)
    (hint : ∀ μ, f.coeff μ ≠ 0 → IsIntegralWeight μ) :
    f ∈ Submodule.span ℤ (Set.range (irreducibleFormalCharacter b)) := by
  induction he : f.coeff.support.card using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    by_cases hs : f.coeff.support.Nonempty
    · obtain ⟨μ, hm, hmax⟩ := maximal_in_finset b _ hs
      have hdom : IsDominantIntegral b μ := by
        apply dominant_of_maximal b hmax
        · intro i
          have hh := hf.coeff_smul (RootPairing.weylGroup.ofIdx P i) μ
          rw [weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul] at hh
          rwa [Finsupp.mem_support_iff, hh, ← Finsupp.mem_support_iff]
        · intro i
          obtain ⟨z, hz⟩ := (hint μ (Finsupp.mem_support_iff.mp hm)).exists_int_apply_coroot
            (i : LieModule.Weight K H L)
          exact ⟨z, by rw [rootSystem_coroot'_apply, IsKilling.rootSystem_coroot_apply, hz]⟩
      let g := f - f.coeff μ • (P).weightOrbitSum μ
      have hg : IsWeylInvariant P g :=
        hf.sub ((isWeylInvariant_weightOrbitSum μ).zsmul _)
      have hsub : g.coeff.support ⊂ f.coeff.support := by
        have hz (ν : Dual K H) (hn : ν ∈ (P).weylWeightOrbit μ) : g.coeff ν = 0 := by
          obtain ⟨w, rfl⟩ := mem_weylWeightOrbit.mp hn
          rw [hg.coeff_smul]
          simp only [g, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_one, sub_self, coeff_weightOrbitSum_of_mem (self_mem_weylWeightOrbit («P» := P) μ)]
        constructor
        · intro ν hν
          have hne := Finsupp.mem_support_iff.mp hν
          have ho : ν ∉ (P).weylWeightOrbit μ := fun h => hne (hz ν h)
          simp only [g, Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_smul_apply, coeff_weightOrbitSum_of_notMem ho, smul_zero, sub_zero] at hν
          exact Finsupp.mem_support_iff.mpr hν
        · exact fun h => (Finsupp.mem_support_iff.mp (h hm)) (hz μ (self_mem_weylWeightOrbit («P» := P) μ))
      have hmem := ih _ (he ▸ Finset.card_lt_card hsub) g hg
        (fun ν hν => hint ν (Finsupp.mem_support_iff.mp (hsub.1 (Finsupp.mem_support_iff.mpr hν)))) rfl
      simpa [g] using add_mem hmem (Submodule.smul_mem _ (f.coeff μ) (orbit_mem b hdom))
    · have h0 : f = 0 := by
        ext μ
        exact not_ne_iff.mp fun h => hs ⟨μ, Finsupp.mem_support_iff.mpr h⟩
      rw [h0]
      exact zero_mem _

end HumphreysCh6
