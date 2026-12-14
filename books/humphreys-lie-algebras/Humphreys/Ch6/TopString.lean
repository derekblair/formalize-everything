import Humphreys.Ch6.Saturation
import Humphreys.Ch6.WeightExact

/-! # Exercise 22.1. A simple string from the top, without Freudenthal -/
namespace HumphreysCh6
open LieAlgebra LieModule Module TauCeti
open scoped Classical
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  (b : (IsKilling.rootSystem H).Base)
local notation "P" => IsKilling.rootSystem H

private theorem simple_partition {i : H.root} (hi : i ∈ b.support) (k : ℕ) :
    kostantPartition P b (k • (P).root i) ≤ 1 := by
  have : HasUniqueDiv (Dual K H) := .of_isTorsionFree K _
  have : HasUniqueDiv H := .of_isTorsionFree K _
  let T := {c : H.root → ℕ // IsKostantPartition P b (k • (P).root i) c}
  have he (c : T) : c.val = Pi.single i k := by
    have ho (j) (hj : j ≠ i) : c.val j = 0 := by
      by_contra h
      have hj' := c.property.1 (show j ∈ Function.support c.val from h)
      apply hj
      refine eq_of_nsmul_root_sub_root_mem_posRootCone P b hi hj' (n := k) ?_
      rw [← c.property.2, ← Finset.add_sum_erase _ _ ((mem_posRootsFinset P b j).mpr hj'),
        add_sub_right_comm]
      apply add_mem
      · obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero h
        rw [hm, succ_nsmul, add_sub_cancel_right]
        exact nsmul_mem (root_mem_posRootCone_of_mem_posRoots P b hj') m
      · refine AddSubmonoid.sum_mem _ fun a ha => nsmul_mem ?_ _
        exact root_mem_posRootCone_of_mem_posRoots P b
          ((mem_posRootsFinset P b a).mp (Finset.mem_of_mem_erase ha))
    funext j
    by_cases h : j = i
    · subst j
      rw [Pi.single_eq_same]
      apply IsAddTorsionFree.nsmul_left_injective ((P).ne_zero i)
      have ht := c.property.2
      rw [Finset.sum_eq_single_of_mem i ((mem_posRootsFinset P b i).mpr
        (support_subset_posRoots P b hi)) (fun a _ ha => by rw [ho a ha, zero_smul])] at ht
      exact ht
    rw [ho j h, Pi.single_eq_of_ne h]
  have hinj : Function.Injective (fun _ : T => ()) :=
    fun a c _ => Subtype.ext ((he a).trans (he c).symm)
  rw [kostantPartition_def]
  simpa only [Nat.card_eq_fintype_card, Fintype.card_unit] using Nat.card_le_card_of_injective _ hinj

theorem exercise_22_1 [Finite (P).weylGroup] {lam : Dual K H}
    (hl : IsDominantIntegral b lam) {i : H.root} (hi : i ∈ b.support)
    {k m : ℕ} (hm : (P).coroot' i lam = (m : K)) (hk : k ≤ m) :
    finrank K (space (irreducibleQuotient b lam) (lam - k • (P).root i)) = 1 := by
  let _ := finiteDimensional_irreducibleQuotient_of_isDominantIntegral hl
  have hv := isHighestWeightVector_irreducibleQuotientGenerator b lam
  have hs := proposition_21_3_string b hl hv.genWeightSpace_ne_bot i (z := m)
    (by simpa using hm) (k := k) (Or.inl ⟨by omega, by omega⟩)
  rw [natCast_zsmul, genWeightSpace_eq_weightSpace] at hs
  apply Nat.le_antisymm
  · obtain ⟨φ,hφ,_⟩ := exists_surjective_lieModuleHom_of_isHighestWeightVector b lam hv
      (lieSpan_irreducibleQuotientGenerator_eq_top b lam)
    have _ := theorem_20_2c (isHighestWeightVector_vermaGenerator b lam)
      (lieSpan_vermaGenerator_eq_top b lam) ((lam - k • (P).root i : Dual K H) : H → K)
    refine le_trans (LinearMap.finrank_le_finrank_of_surjective
      (onSpace_surjective (iSup_weightSpace_vermaModule_eq_top b lam) φ hφ _)) ?_
    unfold space
    rw [finrank_weightSpace_vermaModule, sub_sub_cancel]
    exact simple_partition b hi k
  · rw [ne_eq, ← LieSubmodule.toSubmodule_eq_bot, ← Submodule.finrank_eq_zero, LieSubmodule.finrank_toSubmodule] at hs
    exact Nat.one_le_iff_ne_zero.mpr hs
end HumphreysCh6
