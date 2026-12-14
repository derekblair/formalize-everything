import TauCeti.LinearAlgebra.RootSystem.Weyl.Denominator.Identity
import TauCeti.Algebra.Lie.HighestWeight.KostantMultiplicity
import TauCeti.Algebra.Lie.HighestWeight.RacahSpeiser
import TauCeti.Algebra.Lie.HighestWeight.Weyl.Dimension
import TauCeti.Algebra.Lie.HighestWeight.Weight.Verma

/-! # Humphreys §24. Weyl, Kostant and Steinberg

The denominator here is Δ = e(−δ)q. Thus its alternating law uses
the shifted action. The partition function P(ν) counts partitions of
ν into positive roots, so Humphreys's p(ν) is P(−ν). We take each
coefficient of an infinite Verma character separately. -/

noncomputable section
namespace HumphreysCh6
open TauCeti LieAlgebra LieModule Module

alias lemma_24_1B := TauCeti.isDotAlternating_weylDenominator
alias lemma_24_1C := TauCeti.sum_powerset_neg_one_pow_mul_kostantPartition
alias lemma_24_1D := TauCeti.finrank_weightSpace_vermaModule
alias theorem_24_2 := TauCeti.finrank_weightSpace_eq_kostantMultiplicity
alias lemma_24_3 := TauCeti.weylDenominator_eq_weylNumerator_zero
alias theorem_24_3 := TauCeti.formalCharacter_mul_weylDenominator_eq_weylNumerator
alias corollary_24_3 := TauCeti.finrank_eq_prod_coweightPairing_div

variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  (b : (IsKilling.rootSystem H).Base)

local notation "P" => IsKilling.rootSystem H

/-- At μ the coefficient of Δ ch Z(λ) is the Kronecker delta. -/
theorem lemma_24_1E [DecidableEq (Dual K H)] (lam mu : Dual K H) :
    ∑ T ∈ (posRootsFinset P b).powerset, (-1 : ℤ) ^ T.card *
      (finrank K (weightSpace (VermaModule b lam)
        ((mu + ∑ i ∈ T, (P).root i : Dual K H) : H → K)) : ℤ) =
      if lam = mu then 1 else 0 := by
  simp only [finrank_weightSpace_vermaModule, ← sub_sub]
  simpa only [sub_eq_zero] using sum_powerset_neg_one_pow_mul_kostantPartition P b (lam - mu)

/-- Substitute Kostant's formula in the coefficient of the tensor character
times the denominator. Both dot actions contribute a shift by −δ. -/
theorem theorem_24_4 [Fintype (P).weylGroup] {lam mu nu : Dual K H}
    (hlam : IsDominantIntegral b lam) (hmu : IsDominantIntegral b mu)
    (hnu : IsDominantIntegral b nu) :
    (tensorMultiplicity b lam mu nu : ℤ) =
      ∑ w : (P).weylGroup, ∑ t : (P).weylGroup,
        (weylSign P b w : ℤ) * (weylSign P b t : ℤ) *
          (kostantPartition P b (dotAction P b w lam + dotAction P b t mu - nu) : ℤ) := by
  let _ := finiteDimensional_irreducibleQuotient_of_isDominantIntegral hmu
  rw [tensorMultiplicity_eq_sum_weylSign_mul_formalCharacter_coeff b hlam hmu hnu]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [formalCharacter_coeff_eq_kostantMultiplicity
    (isHighestWeightVector_irreducibleQuotientGenerator b mu)
    (lieSpan_irreducibleQuotientGenerator_eq_top b mu), RootPairing.kostantMultiplicity_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mul_assoc, sub_sub_eq_add_sub, add_comm (dotAction P b t mu)]

end HumphreysCh6
