import Humphreys.Ch6.Composition

/-! # Corollary 24.2. Unitriangular inversion over ℤ -/
noncomputable section
namespace HumphreysCh6
open TauCeti LieAlgebra Module
open scoped Classical
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
  {L : Type*} [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  (b : (IsKilling.rootSystem H).Base) (lam : Dual K H)
local notation "P" => IsKilling.rootSystem H

private theorem finite_lower : {μ | belowLinked b lam μ}.Finite := by
  have _ := RootPairing.finite_weylGroup P
  refine (Set.finite_range fun w => dotAction P b w lam).subset ?_
  exact fun _ h => (vermaCentralCharacter_eq_iff b).mp h.2

private def lowerSet := (finite_lower b lam).toFinset

private def lowerSpan := Submodule.span ℤ
  {f | ∃ μ, belowLinked b lam μ ∧ μ ≠ lam ∧ f = charVerma b μ}

private theorem descend {μ ν : Dual K H} (hm : belowLinked b lam μ) (hne : μ ≠ lam)
    (hn : belowLinked b μ ν) : belowLinked b lam ν ∧ ν ≠ lam := by
  refine ⟨⟨by simpa using add_mem hm.1 hn.1, hm.2.trans hn.2⟩, ?_⟩
  rintro rfl
  exact hne (sub_eq_zero.mp (eq_zero_of_add_eq_zero_of_mem_posRootCone P b hn.1 hm.1 (by abel)))

private theorem lower_mem {μ : Dual K H} (hm : belowLinked b lam μ) (hne : μ ≠ lam)
    (h : charSimple b μ - charVerma b μ ∈ lowerSpan b μ) : charSimple b μ ∈ lowerSpan b lam := by
  have hle : lowerSpan b μ ≤ lowerSpan b lam := by
    apply Submodule.span_mono
    rintro _ ⟨ν, hν, _, rfl⟩
    exact ⟨ν, (descend b lam hm hne hν).1, (descend b lam hm hne hν).2, rfl⟩
  have hv : charVerma b μ ∈ lowerSpan b lam := Submodule.subset_span ⟨μ, hm, hne, rfl⟩
  simpa using add_mem (hle h) hv

private theorem triangular_sum (s : List (Dual K H)) (hs : ∀ μ ∈ s, belowLinked b lam μ)
    (ih : ∀ μ, belowLinked b lam μ → μ ≠ lam → charSimple b μ ∈ lowerSpan b lam) :
    (s.map (charSimple b)).sum - s.count lam • charSimple b lam ∈ lowerSpan b lam := by
  induction s with
  | nil => simp
  | cons μ s h =>
    have hu := h fun ν hν => hs ν (List.mem_cons_of_mem _ hν)
    by_cases he : μ = lam
    · subst μ
      rw [List.map_cons, List.sum_cons, List.count_cons_self, succ_nsmul, add_comm _ (charSimple b lam), add_sub_add_left_eq_sub]
      exact hu
    · simpa [List.count_cons, he, add_sub_assoc] using
        add_mem (ih μ (hs μ List.mem_cons_self) he) hu

/-- The coefficient of Z(λ) is one. Only strictly lower linked Verma
characters are used in the correction, with integral coefficients. -/
theorem corollary_24_2 : charSimple b lam - charVerma b lam ∈
    Submodule.span ℤ {f | ∃ μ, belowLinked b lam μ ∧ μ ≠ lam ∧ f = charVerma b μ} := by
  change _ ∈ lowerSpan b lam
  induction he : (lowerSet b lam).card using Nat.strong_induction_on generalizing lam with
  | _ n ih =>
    obtain ⟨⟨s, hs⟩, hall⟩ := proposition_24_2 b lam
    obtain ⟨hl, hc⟩ := hall s hs
    have hh : charVerma b lam = (s.map (charSimple b)).sum := by
      funext χ
      rw [charVerma, (hs.factors (verma_inBlock b lam)).2 χ]
      clear he ih hl hc hs hall
      induction s with
      | nil => rfl
      | cons μ s h => simp [h]
    have ht := triangular_sum b lam s hl (by
      intro μ hm hne
      refine lower_mem b lam hm hne (ih _ ?_ μ rfl)
      rw [← he]
      apply Finset.card_lt_card
      simp only [Finset.ssubset_def, Finset.subset_iff, lowerSet, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq]
      exact ⟨fun ν hn => (descend b lam hm hne hn).1,
        fun h => (descend b lam hm hne (h (x := lam) ⟨by simp, rfl⟩)).2 rfl⟩)
    rw [hc, one_smul, ← hh] at ht
    simpa using (lowerSpan b lam).neg_mem ht
end HumphreysCh6
