import Humphreys.Ch6.Block

/-! # Proposition 24.2. A finite composition series

A series is represented by its successive simple factors and the submodules
at which it is spliced. The induction parameter counts dimensions at the
linked weights, with repetitions if the stabilizer is nontrivial. -/

namespace HumphreysCh6
open TauCeti LieAlgebra LieModule Module
universe u v
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
  {L : Type u} [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  (b : (IsKilling.rootSystem H).Base) (lam : Dual K H)
local notation "P" => IsKilling.rootSystem H

inductive Series : (M : Type v) → [AddCommGroup M] → [Module K M] →
    [LieRingModule L M] → [LieModule K L M] → List (Dual K H) → Prop where
  | simple {M : Type v} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
      {μ : Dual K H} (e : Nonempty (M ≃ₗ⁅K,L⁆ irreducibleQuotient b μ)) : Series M [μ]
  | splice {M : Type v} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
      (N : LieSubmodule K L M) {s t : List (Dual K H)}
      (left : Series N s) (right : Series (M ⧸ N) t) : Series M (s ++ t)

noncomputable def size [Fintype (IsKilling.rootSystem H).weylGroup]
    (M : Type v) [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] :=
  ∑ w : (P).weylGroup, finrank K (space M (dotAction P b w lam))

variable {b lam} {M : Type v} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

theorem highest_mem {v : M} (hv : IsHighestWeightVector b lam v) : v ∈ space M lam :=
  (mem_weightSpace _ _).mpr fun x => hv.lie_eq_smul x

theorem top_dimension {v : M} (hv : IsHighestWeightVector b lam v)
    (hg : LieSubmodule.lieSpan K L {v} = ⊤) : finrank K (space M lam) = 1 := by
  have he : (space M lam).toSubmodule = Submodule.span K {v} := by
    apply le_antisymm
    · rw [← theorem_20_2_top_line hv hg]
      exact weightSpace_le_genWeightSpace _ _
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (highest_mem hv))
  rw [← LieSubmodule.finrank_toSubmodule, he, finrank_span_singleton hv.ne_zero]

section
variable [Fintype (IsKilling.rootSystem H).weylGroup]

theorem InBlock.size_pos [Nontrivial M] (h : InBlock b lam M) : 0 < size b lam M := by
  obtain ⟨w, v, hv⟩ := h.highest
  have _ := h.finite (dotAction P b w lam)
  have _ : Nontrivial (space M (dotAction P b w lam)) :=
    nontrivial_of_ne ⟨v, highest_mem hv⟩ 0 (fun he => hv.ne_zero (congrArg Subtype.val he))
  exact lt_of_lt_of_le (finrank_pos (R := K) (M := space M (dotAction P b w lam)))
    (Finset.single_le_sum (f := fun w => finrank K (space M (dotAction P b w lam)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ w))

theorem InBlock.size_add (h : InBlock b lam M) (N : LieSubmodule K L M) :
    size b lam M = size b lam N + size b lam (M ⧸ N) := by
  unfold size
  rw [← Finset.sum_add_distrib]
  have _ := h.finite
  exact Finset.sum_congr rfl fun w _ => space_dim_add h.split N _
end

theorem InBlock.series [Nontrivial M] (h : InBlock b lam M) :
    ∃ s, Series b M s := by
  classical
  have _ := RootPairing.finite_weylGroup P
  let _ := Fintype.ofFinite (P).weylGroup
  induction he : size b lam M using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    by_cases hir : LieModule.IsIrreducible K L M
    · obtain ⟨w, v, hv⟩ := h.highest
      exact ⟨_, .simple (theorem_20_3A hv (isHighestWeightVector_irreducibleQuotientGenerator _ _))⟩
    obtain ⟨N, hN, ht⟩ : ∃ N : LieSubmodule K L M, N ≠ ⊥ ∧ N ≠ ⊤ := by
      by_contra! hc
      exact hir (LieModule.IsIrreducible.mk hc)
    have hn : Nontrivial N := (LieSubmodule.nontrivial_iff_ne_bot K L M).mpr hN
    have hq : Nontrivial (M ⧸ N) := by
      by_contra! hh
      exact ht (top_unique fun m _ => (LieSubmodule.Quotient.mk_eq_zero N).mp
        (Subsingleton.elim _ _))
    have hl := h.sub N
    have hr := h.image _ (LieSubmodule.Quotient.surjective_mk' N)
    have hs := h.size_add N
    have hp := hl.size_pos
    have hp' := hr.size_pos
    obtain ⟨s, hs⟩ := ih (size b lam N) (by omega) hl rfl
    obtain ⟨t, ht⟩ := ih (size b lam (M ⧸ N)) (by omega) hr rfl
    exact ⟨_, .splice N hs ht⟩
end HumphreysCh6
