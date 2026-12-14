import TauCeti.Algebra.Lie.SpecialLinear.Character
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! # Exercise 21.10. Diagonal coordinates for the special linear algebra -/
namespace HumphreysCh6
open Module TauCeti
alias exercise_21_10_sum := TauCeti.sum_specialLinearEpsilon
alias exercise_21_10_fundamental := TauCeti.specialLinearFundamentalWeight_eq_sum
alias exercise_21_10_pairing :=
  TauCeti.specialLinearFundamentalWeight_apply_specialLinearDiagonalCartanBasis
alias exercise_21_10_roots := TauCeti.coe_support_formalCharacter_specialLinear_adjoint

variable (r : ℕ) (K : Type*) [Field K]
local notation "D" => specialLinearDiagonalCartan r K
local notation "ε" => specialLinearEpsilon r K

theorem exercise_21_10_basis :
    LinearIndependent K (fun i : Fin r => ε i.castSucc) ∧
    Submodule.span K (Set.range (fun i : Fin r => ε i.castSucc)) = ⊤ := by
  have h : ⊤ ≤ Submodule.span K (Set.range (fun i : Fin r => ε i.castSucc)) := by
    rw [← (specialLinearDiagonalCartanBasis r K).dualBasis.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change specialLinearFundamentalWeight r K i ∈ _
    rw [specialLinearFundamentalWeight_eq_sum]
    refine Submodule.sum_mem _ fun j hj => Submodule.subset_span ?_
    have hj' := Finset.mem_Iic.mp hj
    exact ⟨⟨j.val, lt_of_le_of_lt (show j.val ≤ i.val from hj') i.isLt⟩, rfl⟩
  exact ⟨linearIndependent_of_top_le_span_of_card_eq_finrank h
    (finrank_eq_card_basis (specialLinearDiagonalCartanBasis r K).dualBasis).symm, top_unique h⟩

def simpleA (i : Fin r) := ε i.castSucc - ε i.succ

theorem exercise_21_10_reflection (i : Fin r) (j : Fin (r+1)) :
    ε j - ε j (specialLinearDiagonalCartanBasis r K i) • simpleA r K i =
      ε (Equiv.swap i.castSucc i.succ j) := by
  rw [specialLinearEpsilon_apply_specialLinearDiagonalCartanBasis]
  have h : i.castSucc ≠ i.succ := by intro e; have he := congrArg Fin.val e; simp at he
  by_cases h₁ : j = i.castSucc
  · subst j; simp [simpleA,h]
  by_cases h₂ : j = i.succ
  · subst j
    rw [ite_eq_right h.symm, ite_eq_left rfl, Equiv.swap_apply_right]
    ext x
    simp only [simpleA, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  simp [h₁,h₂,Equiv.swap_apply_of_ne_of_ne h₁ h₂]

/-- Every positive root is a sum of adjacent differences. -/
theorem exercise_21_10_positive (j k : Fin (r+1)) (h : j ≤ k) :
    ε j - ε k ∈ AddSubmonoid.closure (Set.range (simpleA r K)) := by
  induction k using Fin.induction with
  | zero =>
    rw [show j = 0 from le_antisymm h (Fin.zero_le _), sub_self]
    exact zero_mem _
  | succ i ih =>
    by_cases he : j = i.succ
    · rw [he, sub_self]; exact zero_mem _
    rw [← sub_add_sub_cancel (ε j) (ε i.castSucc) (ε i.succ)]
    have hj : j ≤ i.castSucc := by
      have hlt := lt_of_le_of_ne h he
      exact Nat.le_of_lt_succ (show j.val < i.val + 1 from hlt)
    apply add_mem (ih hj)
    exact AddSubmonoid.subset_closure (s := Set.range (simpleA r K)) ⟨i,rfl⟩

theorem exercise_21_10_base [CharZero K] : LinearIndependent K (simpleA r K) := by
  let S := Submodule.span K (Set.range (simpleA r K))
  have diff (i j : Fin (r+1)) : ε i - ε j ∈ S := by
    have pos (a b : Fin (r+1)) (hab : a ≤ b) : ε a - ε b ∈ S :=
      (AddSubmonoid.closure_le.mpr (show Set.range (simpleA r K) ⊆ S.toAddSubmonoid from
        Submodule.subset_span)) (exercise_21_10_positive r K a b hab)
    rcases le_total i j with hij | hji
    · exact pos _ _ hij
    simpa using S.neg_mem (pos _ _ hji)
  apply linearIndependent_of_top_le_span_of_card_eq_finrank _
    (finrank_eq_card_basis (specialLinearDiagonalCartanBasis r K).dualBasis).symm
  rw [← (exercise_21_10_basis r K).2]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  have h := S.sum_mem (t := Finset.univ) (fun j _ => diff i.castSucc j)
  rw [Finset.sum_sub_distrib, sum_specialLinearEpsilon, sub_zero, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul K] at h
  have hn : ((Finset.univ : Finset (Fin (r+1))).card : K) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr Finset.univ_nonempty)
  have ht := S.smul_mem ((Finset.univ : Finset (Fin (r+1))).card : K)⁻¹ h
  rwa [inv_smul_smul₀ hn] at ht
end HumphreysCh6
