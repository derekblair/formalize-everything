import Humphreys.Ch6.Formulas
import TauCeti.LinearAlgebra.RootSystem.Inversions.StrongExchange

/-! # Exercise 24.13. Stabilization at a fixed distance from the top -/
namespace HumphreysCh6
open LieAlgebra LieModule Module TauCeti RootPairing
open scoped Classical
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  (b : (IsKilling.rootSystem H).Base)
local notation "P" => IsKilling.rootSystem H
local notation "ρ" => weylVector P b

theorem exercise_24_13 [Fintype (P).weylGroup] (γ : Dual K H) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      finrank K (weightSpace (irreducibleQuotient b (n • ρ))
        ((n • ρ - γ : Dual K H) : H → K)) = kostantPartition P b γ := by
  obtain ⟨N, hN⟩ := ((finite_setOf_isKostantPartition P b γ).biUnion
    (fun c _ => Set.finite_range c)).bddAbove
  refine ⟨N, fun n hn => ?_⟩
  have hd : IsDominantIntegral b (n • ρ) := by
    apply isDominantIntegral_iff_forall_coroot'.mpr
    exact fun i hi => ⟨n, by rw [map_nsmul, coroot'_weylVector P b hi, nsmul_one]⟩
  let _ := finiteDimensional_irreducibleQuotient_of_isDominantIntegral hd
  apply Int.ofNat_inj.mp
  rw [finrank_weightSpace_eq_kostantMultiplicity
    (isHighestWeightVector_irreducibleQuotientGenerator b (n • ρ))
    (lieSpan_irreducibleQuotientGenerator_eq_top b (n • ρ)),
    RootPairing.kostantMultiplicity_def, Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
  · simp
  intro w _ hw
  suffices kostantPartition P b (dotAction P b w (n • ρ) - (n • ρ - γ)) = 0 by simp [this]
  by_contra hne
  obtain ⟨c, hc⟩ := (kostantPartition_pos_iff P b _).mp (Nat.pos_of_ne_zero hne)
  let S := inversionsFinset P b w⁻¹
  have hs : S ⊆ posRootsFinset P b := inversionsFinset_subset_posRootsFinset P b _
  let d := fun i => c i + if i ∈ S then n+1 else 0
  have hd' : IsKostantPartition P b γ d := by
    constructor
    · intro j hj
      by_contra hj'
      have h1 : j ∉ S := fun h => hj' ((mem_posRootsFinset P b j).mp (hs h))
      have h2 : c j = 0 := Classical.byContradiction fun h => hj' (hc.1 h)
      exact hj (by simp [d, h1, h2])
    · simp only [d, add_smul, Finset.sum_add_distrib, hc.2, ite_smul, zero_smul,
        ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hs,
        ← Finset.smul_sum]
      rw [dotAction_def, ← succ_nsmul, smul_comm w, neg_eq_iff_eq_neg.mp
        (smul_weylVector_sub_weylVector P b w).symm]
      simp only [smul_neg, smul_sub, succ_nsmul]
      abel
  obtain ⟨i, hi⟩ := inversions_nonempty_of_ne_one («P» := P) (b := b) (inv_ne_one.mpr hw)
  have hi' : i ∈ S := (mem_inversionsFinset P b _ i).mpr hi
  have hb : d i ≤ N := hN (Set.mem_biUnion hd' (Set.mem_range_self i))
  simp only [d, ite_eq_left hi'] at hb
  omega

end HumphreysCh6
