import Mathlib
import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.NumberTheory.Multiquadratic.Quadratic.TwoRank
import TauCeti.NumberTheory.NumberField.RamifiedPrimes

/-!
# Marcus, Exercise 8.27 — class numbers divisible by `n` (the case `n = 2^a`)

* `Marcus.Aux.ch8_x60.two_pow_dvd_classNumber`: for squarefree `d < 0` with `r` prime factors,
  `2^(r-1)` divides the class number of `ℚ(√d)` (Gauss's genus theory, through TauCeti's 2-rank
  formula for imaginary quadratic fields).
* `Marcus.X60.two_pow`: for every `a`, infinitely many imaginary quadratic fields `ℚ(√d)` have
  class number divisible by `2^a` (take `d = -p#` for large primes `p`).

The general case (`n` not a power of `2`) is not formalized.
-/

open NumberField Polynomial TauCeti.Multiquadratic

namespace Marcus

namespace Aux.ch8_x60

/-- A negative integer is not a square. -/
theorem fact_not_isSquare {d : ℤ} (hd : d < 0) : Fact (¬ IsSquare d) :=
  ⟨fun ⟨r, hr⟩ ↦ by nlinarith [mul_self_nonneg r]⟩

/-- Every prime factor of a squarefree `d` ramifies in `ℚ(√d)`. -/
theorem primeFactors_subset_ramifiedPrimes {d : ℤ} [Fact (¬ IsSquare d)] (hsf : Squarefree d) :
    (↑d.natAbs.primeFactors : Set ℕ) ⊆ ramifiedPrimes (QuadraticAlgebra ℚ (d : ℚ) 0) := by
  intro p hp
  rw [Finset.mem_coe, Nat.mem_primeFactors] at hp
  obtain ⟨hpp, hpd, -⟩ := hp
  rw [mem_ramifiedPrimes_iff_dvd_discr hpp]
  have hpd' : (p : ℤ) ∣ d := Int.natCast_dvd.2 hpd
  by_cases h4 : d % 4 = 1
  · rw [QuadraticAlgebra.discr_eq_of_mod_four_eq_one hsf h4]; exact hpd'
  · rw [QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one hsf h4]
    exact Dvd.dvd.mul_left hpd' 4

/-- `2^(r-1)` divides the class number of `ℚ(√d)` for squarefree `d < 0` with `r` prime factors. -/
theorem two_pow_dvd_classNumber {d : ℤ} (hd : d < 0) (hsf : Squarefree d) :
    letI := fact_not_isSquare hd
    2 ^ (d.natAbs.primeFactors.card - 1) ∣ classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) := by
  have := fact_not_isSquare hd
  set K := QuadraticAlgebra ℚ (d : ℚ) 0
  have hrank : TauCeti.ClassGroup.twoRank (𝓞 K) = (ramifiedPrimes K).ncard - 1 :=
    twoRank_eq_ncard_ramifiedPrimes_sub_one QuadraticAlgebra.minpoly_integralSqrt_omega
      QuadraticAlgebra.adjoin_integralSqrt_omega hsf hd
  have hcard : d.natAbs.primeFactors.card ≤ (ramifiedPrimes K).ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (primeFactors_subset_ramifiedPrimes hsf) (finite_ramifiedPrimes)
  have : Module.Finite (ZMod 2) (TauCeti.ElementaryTwoQuotient (ClassGroup (𝓞 K))) :=
    Module.Finite.of_finite
  have hdvd : 2 ^ TauCeti.ClassGroup.twoRank (𝓞 K) ∣ classNumber K := by
    rw [TauCeti.ClassGroup.twoRank, ← TauCeti.card_elementaryTwoQuotient_eq_two_pow_twoRank,
      TauCeti.card_elementaryTwoQuotient_eq_index_square, classNumber, ← Nat.card_eq_fintype_card]
    exact Subgroup.index_dvd_card _
  exact (pow_dvd_pow 2 (by omega)).trans hdvd

/-- `-primorial p` is squarefree, negative, and has at least `a + 1` prime factors once
`p ≥ nth Prime a`. -/
theorem primorial_mem {a p : ℕ} (hp : Nat.nth Nat.Prime a ≤ p) :
    (-(primorial p : ℤ)) < 0 ∧ Squarefree (-(primorial p : ℤ)) ∧
      a + 1 ≤ (-(primorial p : ℤ)).natAbs.primeFactors.card := by
  refine ⟨by simpa using primorial_pos p, ?_, ?_⟩
  · rw [← Int.squarefree_natAbs, Int.natAbs_neg, Int.natAbs_natCast]
    exact squarefree_primorial p
  · rw [Int.natAbs_neg, Int.natAbs_natCast, primeFactors_primorial]
    have hsub : (Finset.range (a + 1)).image (Nat.nth Nat.Prime) ⊆ Nat.primesLE p := by
      intro q hq
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hq
      rw [Nat.mem_primesLE]
      exact ⟨(Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) |>.trans hp,
        Nat.prime_nth_prime i⟩
    calc a + 1 = ((Finset.range (a + 1)).image (Nat.nth Nat.Prime)).card := by
          rw [Finset.card_image_of_injective _ (Nat.nth_injective Nat.infinite_setOfPred_prime),
            Finset.card_range]
      _ ≤ (Nat.primesLE p).card := Finset.card_le_card hsub

end Aux.ch8_x60

open Aux.ch8_x60

/-- **`X60`** (the case `n = 2^a`) — Marcus, Exercise 8.27 (p. 175).
For every `a`, there are infinitely many squarefree `d < 0` such that `2^a` divides the class
number of the imaginary quadratic field `ℚ(√d)`. -/
theorem X60.two_pow (a : ℕ) :
    Set.Infinite {d : ℤ | ∃ hd : d < 0, Squarefree d ∧
      letI := fact_not_isSquare hd
      2 ^ a ∣ classNumber (QuadraticAlgebra ℚ (d : ℚ) 0)} := by
  refine Set.infinite_of_not_bddBelow fun ⟨B, hB⟩ ↦ ?_
  obtain ⟨p, hpge, hpp⟩ := Nat.exists_infinite_primes (max (Nat.nth Nat.Prime a) (B.natAbs + 1))
  obtain ⟨hneg, hsf, hcard⟩ := primorial_mem (a := a) (le_of_max_le_left hpge)
  have hmem : (-(primorial p : ℤ)) ∈ {d : ℤ | ∃ hd : d < 0, Squarefree d ∧
      letI := fact_not_isSquare hd
      2 ^ a ∣ classNumber (QuadraticAlgebra ℚ (d : ℚ) 0)} :=
    ⟨hneg, hsf, (pow_dvd_pow 2 (by omega)).trans (two_pow_dvd_classNumber hneg hsf)⟩
  have h1 := hB hmem
  have h2 : p ≤ primorial p := Nat.le_of_dvd (primorial_pos p) hpp.dvd_primorial
  have h3 : B.natAbs + 1 ≤ p := le_of_max_le_right hpge
  omega

end Marcus
