import Humphreys.Ch6.Formulas
import Humphreys.Ch6.Singular

/-! # Tensor products (§§21, 24)

The shifted-orbit formula is given one output coefficient at a time.
This avoids making any arbitrary choice of conjugating element. -/
namespace HumphreysCh6
open TauCeti LieAlgebra Module
open scoped Classical

alias exercise_21_7_weights := TauCeti.exists_weight_add_eq
alias exercise_21_7_sums := TauCeti.genWeightSpace_tensorProduct_ne_bot
alias exercise_21_7_multiplicity := TauCeti.finrank_genWeightSpace_tensorProduct
alias exercise_24_9_characters :=
  TauCeti.irreducibleFormalCharacter_mul_eq_finsum_tensorMultiplicity_smul

variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  (b : (IsKilling.rootSystem H).Base) {lam mu nu : Dual K H}
  [Fintype (IsKilling.rootSystem H).weylGroup]
local notation "P" => IsKilling.rootSystem H

theorem exercise_21_7 (hl : IsDominantIntegral b lam) (hm : IsDominantIntegral b mu) :
    tensorMultiplicity b lam mu (lam + mu) = 1 := by
  have := (P).flip_isReduced
  have _ := finiteDimensional_irreducibleQuotient_of_isDominantIntegral hm
  have h := isDominantIntegral_iff_forall_coroot'.mp hl
  have hv := isHighestWeightVector_irreducibleQuotientGenerator b mu
  have hg := lieSpan_irreducibleQuotientGenerator_eq_top b mu
  apply Nat.cast_injective (R := ℤ)
  rw [tensorMultiplicity_eq_sum_weylSign_mul_formalCharacter_coeff b hl hm (hl.add hm),
    Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
  · simp [formalCharacter_coeff_eq_one_of_isHighestWeightVector_of_lieSpan_eq_top hv hg]
  · intro w _ hne
    apply mul_eq_zero_of_right
    by_contra hn
    have hu := sub_mem_posRootCone_of_formalCharacter_coeff_ne_zero hv hg hn
    have he := eq_zero_of_add_eq_zero_of_mem_posRootCone P b
      (sub_dotAction_mem_posRootCone_of_dominantIntegral h w) hu (by abel)
    exact hne (dotAction_injective_of_dominantIntegral h
      ((sub_eq_zero.mp he).symm.trans (dotAction_one P b lam).symm))

/-- Each input weight contributes its multiplicity times the signed count
of elements sending its translate to the requested shifted dominant weight. -/
theorem exercise_24_9 (hl : IsDominantIntegral b lam) (hm : IsDominantIntegral b mu)
    (hn : IsDominantIntegral b nu) :
    letI := finiteDimensional_irreducibleQuotient_of_isDominantIntegral hm
    let c := (formalCharacter K H (irreducibleQuotient b mu)).coeff
    (tensorMultiplicity b lam mu nu : ℤ) =
      ∑ χ ∈ c.support, c χ * ∑ w : (P).weylGroup,
        if dotAction P b w (lam + χ) = nu then (weylSign P b w : ℤ) else 0 := by
  have _ := finiteDimensional_irreducibleQuotient_of_isDominantIntegral hm
  let c := (formalCharacter K H (irreducibleQuotient b mu)).coeff
  dsimp only
  rw [tensorMultiplicity_eq_sum_weylSign_mul_formalCharacter_coeff b hl hm hn]
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm (s := c.support)]
  refine Finset.sum_congr rfl fun w _ => ?_
  let x := w⁻¹ • (nu - dotAction P b w lam)
  have he (χ : Dual K H) : dotAction P b w (lam + χ) = nu ↔ χ = x := by
    rw [show dotAction P b w (lam + χ) = w • χ + dotAction P b w lam by
      simp only [dotAction_def, smul_add]; abel, ← eq_sub_iff_add_eq]
    unfold x
    constructor
    · intro h; rw [← h, inv_smul_smul]
    · intro h; rw [h, smul_inv_smul]
  simp_rw [he]
  have hc : c x = c (nu - dotAction P b w lam) :=
    formalCharacter_coeff_weylGroup_smul _ _
  by_cases hx : x ∈ c.support
  · rw [Finset.sum_ite_eq' _ _ _, ite_eq_left hx, mul_comm]
    exact congrArg (fun a => a * (weylSign P b w : ℤ)) hc.symm
  · rw [Finset.sum_ite_eq' _ _ _, ite_eq_right hx]
    exact mul_eq_zero_of_right _ (hc.symm.trans (Finsupp.notMem_support_iff.mp hx))

omit [Fintype (IsKilling.rootSystem H).weylGroup] in
/-- A singular translate never reaches a shifted dominant weight. A regular
translate reaches a specified one by at most one group element. -/
theorem exercise_24_9_unique (hn : IsDominantIntegral b nu) {χ : Dual K H}
    {w v : (P).weylGroup} (hw : dotAction P b w χ = nu)
    (hv : dotAction P b v χ = nu) : w = v := by
  have := (P).flip_isReduced
  apply inv_injective
  apply dotAction_injective_of_dominantIntegral (isDominantIntegral_iff_forall_coroot'.mp hn)
  exact (show dotAction P b w⁻¹ nu = χ by rw [← hw, dotAction_inv_dotAction]).trans
    (show χ = dotAction P b v⁻¹ nu by rw [← hv, dotAction_inv_dotAction])

end HumphreysCh6
