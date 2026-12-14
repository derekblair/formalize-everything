import TauCeti.Algebra.Lie.Sl2.Isotypic
import Humphreys.Ch6.Formulas

/-! # Rank one. Exercises 22.7, 24.1 and 24.4 -/
namespace HumphreysCh6
open TauCeti LieAlgebra LieModule Module
open scoped TensorProduct

alias exercise_22_7 := TauCeti.Sl2Std.isInternal_cgSummand
alias exercise_22_7_factors := TauCeti.Sl2Std.nonempty_lieModuleEquiv_cgSummand

variable (K : Type*) [Field K] [CharZero K]
local notation "𝔥" => slTwoDiagonalCartan K
local notation "Δ" => slTwoPositiveBase K

/-- Multiply the string by 1 − e(−2) and telescope, without using the
general character formula. -/
theorem exercise_24_1 (n : ℕ) :
    formalCharacter K 𝔥 (Sl2Std K n) * weylDenominator (IsKilling.rootSystem 𝔥) Δ =
      AddMonoidAlgebra.single (slTwoWeight (n : K)) 1 -
      AddMonoidAlgebra.single (slTwoWeight (-(n : K) - 2)) 1 := by
  let f := fun i : ℕ => AddMonoidAlgebra.single (slTwoWeight ((n : K) - 2 * i)) (1 : ℤ)
  rw [Sl2Std.formalCharacter_eq_sum, weylDenominator_slTwoPositiveBase, Finset.sum_mul]
  have step (i : ℕ) :
      f i * (1 - AddMonoidAlgebra.single (slTwoWeight (-2 : K)) 1) = f i - f (i+1) := by
    dsimp [f]
    rw [mul_sub, mul_one, AddMonoidAlgebra.single_mul_single, ← slTwoWeight_add, mul_one,
      Nat.cast_add, Nat.cast_one, show (n : K) - 2 * i + -2 = n - 2 * (i + 1) by ring]
  change (∑ i : Fin (n+1), f i.val * _) = _
  simp_rw [step]
  rw [← Finset.sum_range (f := fun i => f i - f (i+1)), Finset.sum_range_sub']
  simp only [f, Nat.cast_zero, mul_zero, sub_zero, Nat.cast_add, Nat.cast_one,
    show (n : K) - 2 * (n + 1) = -↑n - 2 by ring]

variable [IsAlgClosed K]

set_option maxHeartbeats 650000 in
/-- Comparing the multiplicities in the two models by denominator inversion
identifies the rank-one Steinberg sum with the Clebsch–Gordan count. -/
theorem exercise_24_4 (m n p : ℕ) :
    tensorMultiplicity Δ (slTwoWeight (m : K)) (slTwoWeight (n : K)) (slTwoWeight (p : K)) =
      (Finset.univ.filter fun k : Fin (min m n + 1) => p = m + n - 2 * k.val).card := by
  have dom (i : ℕ) : IsDominantIntegral Δ (slTwoWeight (i : K)) :=
    (Sl2Std.isHighestWeightVector_basis_zero (K := K) (n := i)).isDominantIntegral
  have _ := finiteDimensional_irreducibleQuotient_of_isDominantIntegral (dom m)
  have _ := finiteDimensional_irreducibleQuotient_of_isDominantIntegral (dom n)
  obtain ⟨e⟩ := Sl2Std.nonempty_lieModuleEquiv_irreducibleQuotient (K := K) (n := m)
  obtain ⟨d⟩ := Sl2Std.nonempty_lieModuleEquiv_irreducibleQuotient (K := K) (n := n)
  rw [tensorMultiplicity_def, ← Sl2Std.isotypicMultiplicity_tensor_irreducibleQuotient (K := K)]
  apply Nat.cast_injective (R := ℤ)
  rw [← coeff_formalCharacter_mul_weylDenominator_eq_isotypicMultiplicity Δ (dom p),
      ← coeff_formalCharacter_mul_weylDenominator_eq_isotypicMultiplicity Δ (dom p)]
  have ht : formalCharacter K 𝔥 (Sl2Std K m ⊗[K] Sl2Std K n) =
      formalCharacter K 𝔥 (Sl2Std K m) * formalCharacter K 𝔥 (Sl2Std K n) :=
    formalCharacter_tensor
  rw [ht, formalCharacter_congr (e.restrictLie 𝔥), formalCharacter_congr (d.restrictLie 𝔥),
    ← formalCharacter_tensor]
  rfl

end HumphreysCh6
