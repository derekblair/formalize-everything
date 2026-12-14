import Humphreys.Ch6.RankOne

/-! # Exercise 22.7. Clebsch–Gordan by characters

For n ≤ m, telescope the longer string and multiply by the shorter.
Read off the multiplicities by the coefficient test for Proposition 22.5A.
This argument does not use the internal decomposition. -/
namespace HumphreysCh6
open LieAlgebra LieModule Module TauCeti
open scoped TensorProduct
variable (K : Type*) [Field K] [CharZero K]
local notation "H₀" => slTwoDiagonalCartan K
local notation "Δ" => slTwoPositiveBase K
local notation "D" => weylDenominator (IsKilling.rootSystem H₀) Δ
local notation "ch" => formalCharacter K H₀

theorem exercise_22_7_character (m n : ℕ) (h : n ≤ m) :
    ch (Sl2Std K m ⊗[K] Sl2Std K n) * D =
    ∑ i : Fin (n+1), ch (Sl2Std K (m+n-2*i.val)) * D := by
  let e := fun a : K => AddMonoidAlgebra.single (slTwoWeight a) (1 : ℤ)
  have mul (a b : K) : e a * e b = e (a+b) := by
    simp only [e,AddMonoidAlgebra.single_mul_single,← slTwoWeight_add,mul_one]
  have ht : ch (Sl2Std K m ⊗[K] Sl2Std K n) = ch (Sl2Std K m) * ch (Sl2Std K n) :=
    formalCharacter_tensor
  rw [ht,mul_right_comm,exercise_24_1,Sl2Std.formalCharacter_eq_sum,Finset.mul_sum]
  simp_rw [exercise_24_1]
  change ∑ i : Fin (n+1), (e (m : K) - e (-(m : K)-2)) * e ((n : K)-2*i.val) =
    ∑ i : Fin (n+1), (e (↑(m+n-2*i.val : ℕ)) - e (-(↑(m+n-2*i.val : ℕ) : K)-2))
  simp_rw [sub_mul,mul]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [Nat.cast_sub (by omega : 2*i.val ≤ m+n)]
    push_cast
    congr 1
    ring
  · apply Fintype.sum_equiv (Fin.revPerm (n := n+1))
    intro i
    have he : (Fin.revPerm i).val = n-i.val := by simp [Fin.rev]
    rw [he,Nat.cast_sub (by omega : 2*(n-i.val) ≤ m+n),Nat.cast_mul,
      Nat.cast_sub (by omega : i.val ≤ n)]
    push_cast
    congr 1
    ring

variable [IsAlgClosed K]

set_option maxHeartbeats 1000000 in
theorem exercise_22_7_multiplicity (m n p : ℕ) (h : n ≤ m) :
    isotypicMultiplicity K (LieAlgebra.SpecialLinear.sl (Fin 2) K)
      (Sl2Std K m ⊗[K] Sl2Std K n) (irreducibleQuotient Δ (slTwoWeight (p : K))) =
    (Finset.univ.filter fun i : Fin (n+1) => p = m+n-2*i.val).card := by
  have dom (i : ℕ) : IsDominantIntegral Δ (slTwoWeight (i : K)) :=
    (Sl2Std.isHighestWeightVector_basis_zero (K := K) (n := i)).isDominantIntegral
  have := finiteDimensional_irreducibleQuotient_of_isDominantIntegral (dom p)
  let read : AddMonoidAlgebra ℤ (Dual K H₀) →+ ℤ :=
    { toFun := fun z => z.coeff (slTwoWeight (p : K))
      map_zero' := by simp
      map_add' := by intros; simp }
  have eval (d : ℕ) : read (ch (Sl2Std K d) * D) = if p = d then 1 else 0 := by
    change (ch (Sl2Std K d) * D).coeff (slTwoWeight (p : K)) = _
    have := finiteDimensional_irreducibleQuotient_of_isDominantIntegral (dom d)
    obtain ⟨e⟩ := Sl2Std.nonempty_lieModuleEquiv_irreducibleQuotient (K := K) (n := d)
    rw [formalCharacter_congr (e.restrictLie H₀)]
    have he := coeff_irreducibleFormalCharacter_mul_weylDenominator_of_isDominantIntegral Δ
      ⟨_,dom d⟩ (dom p)
    rw [irreducibleFormalCharacter_def] at he
    by_cases hpd : p = d
    · subst d
      simpa using he
    · simpa [slTwoWeight_inj,hpd,Ne.symm hpd] using he
  apply Nat.cast_injective (R := ℤ)
  rw [← coeff_formalCharacter_mul_weylDenominator_eq_isotypicMultiplicity Δ (dom p)]
  change read (ch (Sl2Std K m ⊗[K] Sl2Std K n) * D) = _
  rw [exercise_22_7_character K m n h,map_sum,Finset.card_filter]
  simp [eval]
end HumphreysCh6
