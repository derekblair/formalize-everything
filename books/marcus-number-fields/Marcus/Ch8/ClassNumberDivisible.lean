import Mathlib
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.NumberTheory.Multiquadratic.Quadratic.TwoRank
import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.RingTheory.ClassGroup.Basic
import TauCeti.RingTheory.DedekindDomain.Factorization

/-!
# Marcus, Exercise 8.27 — infinitely many imaginary quadratic fields with class number divisible by `n`

* `Marcus.Aux.ch8_x60.two_pow_dvd_classNumber`, `Marcus.X60.two_pow`: the 2-power case via
  Gauss's genus theory (`2^(r-1) ∣ h(ℚ(√d))`).
* `Marcus.X60`: the general theorem (Nagell 1922) for every integer `n ≥ 1`. Given `n ≥ 2` and any
  bound `B`, choose a prime `p > max B (2n)` dividing `4^{n-1} (max B (2n))!^n - 1`, lift a root
  of `y^n ≡ 4 (mod p)` to `y ≡ 1 (mod 8)` with `y > 2^{2n} + 2`, `p ∣ y^n - 4`, and
  `p² ∤ y^n - 4`. Writing `y^n - 4 = s² m` with `m` squarefree gives `m ≡ 5 (mod 8)` (so `d = -m`
  has `d ≡ 3 (mod 4)`, `d ≤ -5`, `𝓞 K = ℤ[√d]`, `(𝓞 K)ˣ = {±1}`) and `p ∣ m` (so `d < -B`). The
  coprime factorization `(2 + s√d)(2 - s√d) = (y)^n` produces an ideal `𝔞` with `𝔞^n = (2 + s√d)`.
  No prime `q ∣ n` can give `𝔞^{n/q} = (β)`: `q = 2` contradicts oddness of `s`, and odd `q`
  forces `a ∣ 2` and `2^{q-1} a^q ≡ 2 (mod y)` for `β = a + b√d`, contradicting `y > 2^{2n} + 2`.
  Hence `[𝔞]` has exact order `n` in `Cl(𝓞 K)`, so `n ∣ h(ℚ(√d))`.
-/

open NumberField Polynomial TauCeti.Multiquadratic
open scoped nonZeroDivisors NumberField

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

/-! ### General case (Nagell 1922): ideal class of exact order `n` in `ℚ(√(-m))` -/

section GeneralNagell

/-- First-order Taylor expansion modulo `p ^ 2`: `(a + p)^n ≡ a^n + n a^{n-1} p (mod p²)`. -/
theorem sq_dvd_add_pow_sub_linear (a p : ℤ) : ∀ n : ℕ, 1 ≤ n →
    p ^ 2 ∣ ((a + p) ^ n - a ^ n - (n : ℤ) * a ^ (n - 1) * p) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · obtain ⟨r, hr⟩ := ih (by omega)
      have hpow : (a + p) ^ k = a ^ k + (k : ℤ) * a ^ (k - 1) * p + p ^ 2 * r := by linarith
      have hk1 : a ^ k = a ^ (k - 1) * a := by
        conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ k by omega), pow_succ]
      refine ⟨(k : ℤ) * a ^ (k - 1) + r * (a + p), ?_⟩
      rw [pow_succ, hpow, Nat.add_sub_cancel]
      push_cast
      linear_combination -(k : ℤ) * p * hk1

/-- Every positive natural number factors as `s ^ 2 * m` with `m` squarefree. -/
theorem exists_sq_mul_squarefree : ∀ M : ℕ, 0 < M → ∃ s m : ℕ, M = s ^ 2 * m ∧ Squarefree m := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
  intro hM
  by_cases hsf : Squarefree M
  · exact ⟨1, M, by simp, hsf⟩
  · rw [Squarefree] at hsf
    push Not at hsf
    obtain ⟨r, hrM, hru⟩ := hsf
    have hr0 : r ≠ 0 := by rintro rfl; simp at hrM; omega
    have hr1 : r ≠ 1 := fun h1 ↦ hru (h1 ▸ isUnit_one)
    have hr2 : 2 ≤ r := by omega
    obtain ⟨M', hMM'⟩ := hrM
    have hr2_ge : 4 ≤ r * r := by nlinarith
    have hM'pos : 0 < M' := by nlinarith
    have hM'lt : M' < M := by nlinarith
    obtain ⟨s', m', hm', hsf'⟩ := ih M' hM'lt hM'pos
    refine ⟨r * s', m', ?_, hsf'⟩
    rw [hMM', hm']
    ring

/-- Schur-type prime and CRT lift: for `n ≥ 2` and any bound `B`, there exist a prime `p > B` and
`y : ℕ` with `y % 8 = 1`, `2 ^ (2 * n) + 2 < y`, `p ∣ y ^ n - 4`, and `¬ p ^ 2 ∣ y ^ n - 4`. -/
theorem exists_prime_and_y {n : ℕ} (hn : 2 ≤ n) (B : ℕ) :
    ∃ p y : ℕ, p.Prime ∧ B < p ∧ y % 8 = 1 ∧ 2 ^ (2 * n) + 2 < y ∧
      p ∣ y ^ n - 4 ∧ ¬ p ^ 2 ∣ y ^ n - 4 := by
  let M₀ : ℕ := max B (2 * n)
  let F : ℕ := M₀.factorial
  have hFpos : 1 ≤ F := Nat.factorial_pos M₀
  have h4pow : 4 ≤ 4 ^ (n - 1) := by
    calc 4 = 4 ^ 1 := (pow_one 4).symm
      _ ≤ 4 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hFn : 1 ≤ F ^ n := one_le_pow₀ hFpos
  have hprod_ge : 4 ≤ 4 ^ (n - 1) * F ^ n := by nlinarith
  let N : ℕ := 4 ^ (n - 1) * F ^ n - 1
  have hN1 : N ≠ 1 := by omega
  let p : ℕ := N.minFac
  have hp : p.Prime := Nat.minFac_prime hN1
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hp_gt : M₀ < p := by
    by_contra hle
    push Not at hle
    have hpF : p ∣ F := Nat.dvd_factorial hp.pos hle
    have hpFn : p ∣ 4 ^ (n - 1) * F ^ n :=
      dvd_mul_of_dvd_right (dvd_pow hpF (by omega)) _
    have hp1 : p ∣ 1 := by
      have hsub : 4 ^ (n - 1) * F ^ n - N = 1 := by omega
      rw [← hsub]
      exact Nat.dvd_sub hpFn hpN
    exact hp.ne_one (Nat.dvd_one.mp hp1)
  have hpB : B < p := lt_of_le_of_lt (le_max_left B (2 * n)) hp_gt
  have hp2n : 2 * n < p := lt_of_le_of_lt (le_max_right B (2 * n)) hp_gt
  have hp2 : p ≠ 2 := by omega
  have hpn : ¬ p ∣ n := fun h ↦ by
    have := Nat.le_of_dvd (by omega) h
    omega
  let y₀ : ℕ := 4 * F
  have hy₀_ge : 4 ≤ y₀ := by omega
  have hy₀_pow : 4 ≤ y₀ ^ n := by
    calc 4 ≤ y₀ := hy₀_ge
      _ = y₀ ^ 1 := (pow_one y₀).symm
      _ ≤ y₀ ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  have hy₀_eq : y₀ ^ n - 4 = 4 * N := by
    have h1 : y₀ ^ n = 4 * (4 ^ (n - 1) * F ^ n) := by
      rw [mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
    omega
  have hp_y₀ : p ∣ y₀ ^ n - 4 := hy₀_eq ▸ dvd_mul_of_dvd_right hpN 4
  have hp_ndvd_y₀ : ¬ p ∣ y₀ := by
    intro h
    have hp_pow : p ∣ y₀ ^ n := dvd_pow h (by omega)
    have hp4 : p ∣ 4 := by
      have : y₀ ^ n - (y₀ ^ n - 4) = 4 := by omega
      rw [← this]
      exact Nat.dvd_sub hp_pow hp_y₀
    have := Nat.le_of_dvd (by decide) hp4
    omega
  have hexists_y₁ : ∃ y₁ : ℕ, 4 ≤ y₁ ∧ p ∣ y₁ ^ n - 4 ∧ ¬ p ^ 2 ∣ y₁ ^ n - 4 := by
    by_cases hsq : p ^ 2 ∣ y₀ ^ n - 4
    · refine ⟨y₀ + p, by omega, ?_, ?_⟩
      · have hmod : (y₀ + p) ^ n ≡ y₀ ^ n [MOD p] :=
          (((Nat.modEq_iff_dvd' (by omega)).mpr (by simp : p ∣ y₀ + p - y₀)).symm).pow n
        have hge : y₀ ^ n ≤ (y₀ + p) ^ n := Nat.pow_le_pow_left (by omega) n
        have hsub : p ∣ (y₀ + p) ^ n - y₀ ^ n :=
          (Nat.modEq_iff_dvd' hge).mp hmod.symm
        have heq : (y₀ + p) ^ n - 4 = ((y₀ + p) ^ n - y₀ ^ n) + (y₀ ^ n - 4) := by omega
        rw [heq]
        exact dvd_add hsub hp_y₀
      · intro hdiv2
        have htay := sq_dvd_add_pow_sub_linear (y₀ : ℤ) (p : ℤ) n (by omega)
        have hge : 4 ≤ (y₀ + p) ^ n := le_trans hy₀_pow (Nat.pow_le_pow_left (by omega) n)
        have h1 : (p : ℤ) ^ 2 ∣ ((y₀ + p : ℕ) : ℤ) ^ n - 4 := by
          have h := Int.natCast_dvd_natCast.mpr hdiv2
          rw [Nat.cast_pow, Nat.cast_sub hge, Nat.cast_pow] at h
          exact h
        have h2 : (p : ℤ) ^ 2 ∣ (y₀ : ℤ) ^ n - 4 := by
          have h := Int.natCast_dvd_natCast.mpr hsq
          rw [Nat.cast_pow, Nat.cast_sub hy₀_pow, Nat.cast_pow] at h
          exact h
        have h3 : (p : ℤ) ^ 2 ∣ (n : ℤ) * (y₀ : ℤ) ^ (n - 1) * (p : ℤ) := by
          have heq : (n : ℤ) * (y₀ : ℤ) ^ (n - 1) * (p : ℤ) =
              (((y₀ + p : ℕ) : ℤ) ^ n - 4) - ((y₀ : ℤ) ^ n - 4) -
                (((y₀ : ℤ) + (p : ℤ)) ^ n - (y₀ : ℤ) ^ n - (n : ℤ) * (y₀ : ℤ) ^ (n - 1) * (p : ℤ)) := by
            push_cast; ring
          rw [heq]
          exact dvd_sub (dvd_sub h1 h2) htay
        have h4 : (p : ℤ) ∣ (n : ℤ) * (y₀ : ℤ) ^ (n - 1) := by
          obtain ⟨t, ht⟩ := h3
          refine ⟨t, ?_⟩
          have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
          apply mul_right_cancel₀ hp0
          linarith
        have h4N : p ∣ n * y₀ ^ (n - 1) := by exact_mod_cast h4
        rcases hp.dvd_mul.mp h4N with hpn' | hpy
        · exact hpn hpn'
        · exact hp_ndvd_y₀ (hp.dvd_of_dvd_pow hpy)
    · exact ⟨y₀, hy₀_ge, hp_y₀, hsq⟩
  obtain ⟨y₁, hy₁_ge, hp_y₁, hp2_y₁⟩ := hexists_y₁
  have hcop : Nat.Coprime 8 (p ^ 2) := by
    have h2p : Nat.Coprime 2 p := hp.coprime_iff_not_dvd.mpr (fun h ↦ hp2
      ((Nat.prime_two.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one)) |>.symm
    have h8 : 8 = 2 ^ 3 := by decide
    rw [h8]
    exact (h2p.pow_left 3).pow_right 2
  let y₂ : ℕ := (Nat.chineseRemainder hcop 1 y₁).val
  have hy₂_8 : y₂ ≡ 1 [MOD 8] := (Nat.chineseRemainder hcop 1 y₁).property.1
  have hy₂_p : y₂ ≡ y₁ [MOD p ^ 2] := (Nat.chineseRemainder hcop 1 y₁).property.2
  let y : ℕ := y₂ + 8 * p ^ 2 * (2 ^ (2 * n) + 3)
  have hy_8 : y % 8 = 1 := by
    have h1 : y ≡ y₂ [MOD 8] := by
      show (y₂ + 8 * p ^ 2 * (2 ^ (2 * n) + 3)) % 8 = y₂ % 8
      rw [show 8 * p ^ 2 * (2 ^ (2 * n) + 3) = 8 * (p ^ 2 * (2 ^ (2 * n) + 3)) by ring,
        Nat.add_mul_mod_self_left]
    have h2 := h1.trans hy₂_8
    simpa [Nat.ModEq] using h2
  have hy_gt : 2 ^ (2 * n) + 2 < y := by
    have hp1 : 1 ≤ p ^ 2 := one_le_pow₀ hp.pos
    have h1 : 2 ^ (2 * n) + 3 ≤ 8 * p ^ 2 * (2 ^ (2 * n) + 3) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    show 2 ^ (2 * n) + 2 < y₂ + 8 * p ^ 2 * (2 ^ (2 * n) + 3)
    omega
  have hy_p2 : y ≡ y₁ [MOD p ^ 2] := by
    have h1 : y ≡ y₂ [MOD p ^ 2] := by
      show (y₂ + 8 * p ^ 2 * (2 ^ (2 * n) + 3)) % p ^ 2 = y₂ % p ^ 2
      rw [show 8 * p ^ 2 * (2 ^ (2 * n) + 3) = p ^ 2 * (8 * (2 ^ (2 * n) + 3)) by ring,
        Nat.add_mul_mod_self_left]
    exact h1.trans hy₂_p
  have hy_pow_ge : 4 ≤ y ^ n := by
    have : 4 ≤ y := by
      have : 1 ≤ 2 ^ (2 * n) := Nat.one_le_two_pow
      omega
    calc 4 ≤ y := this
      _ = y ^ 1 := (pow_one y).symm
      _ ≤ y ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  have hy₁_pow_ge : 4 ≤ y₁ ^ n := by
    calc 4 ≤ y₁ := hy₁_ge
      _ = y₁ ^ 1 := (pow_one y₁).symm
      _ ≤ y₁ ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_mod : y ^ n ≡ y₁ ^ n [MOD p ^ 2] := hy_p2.pow n
  have hsub_mod : (p : ℤ) ^ 2 ∣ (((y ^ n - 4 : ℕ) : ℤ) - ((y₁ ^ n - 4 : ℕ) : ℤ)) := by
    have h1 : (p : ℤ) ^ 2 ∣ ((y ^ n : ℕ) : ℤ) - ((y₁ ^ n : ℕ) : ℤ) := by
      have := Int.ModEq.dvd (show ((y₁ ^ n : ℕ) : ℤ) ≡ ((y ^ n : ℕ) : ℤ) [ZMOD ((p ^ 2 : ℕ) : ℤ)] from
        Int.natCast_modEq_iff.mpr hpow_mod.symm)
      simpa using this
    rw [Nat.cast_sub hy_pow_ge, Nat.cast_sub hy₁_pow_ge]
    convert h1 using 1
    push_cast
    ring
  have hp_y : p ∣ y ^ n - 4 := by
    have h1 : (p : ℤ) ∣ (((y ^ n - 4 : ℕ) : ℤ) - ((y₁ ^ n - 4 : ℕ) : ℤ)) :=
      (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)).trans hsub_mod
    have h2 : (p : ℤ) ∣ ((y₁ ^ n - 4 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hp_y₁
    have h3 : (p : ℤ) ∣ ((y ^ n - 4 : ℕ) : ℤ) := by
      have := dvd_add h1 h2
      simpa using this
    exact Int.natCast_dvd_natCast.mp h3
  have hp2_y : ¬ p ^ 2 ∣ y ^ n - 4 := by
    intro hdiv
    have h1 : (p : ℤ) ^ 2 ∣ ((y ^ n - 4 : ℕ) : ℤ) := by exact_mod_cast Int.natCast_dvd_natCast.mpr hdiv
    have h2 : (p : ℤ) ^ 2 ∣ ((y₁ ^ n - 4 : ℕ) : ℤ) := by
      have := dvd_sub h1 hsub_mod
      simpa using this
    exact hp2_y₁ (by exact_mod_cast h2)
  exact ⟨p, y, hp, hpB, hy_8, hy_gt, hp_y, hp2_y⟩

/-- For any odd `q` and any `a, b, d : ℤ`, `a ∣ (⟨a, b⟩ ^ q).re` in `QuadraticAlgebra ℤ d 0`. -/
theorem dvd_re_pow_odd (d a b : ℤ) {q : ℕ} (hq : Odd q) :
    a ∣ ((⟨a, b⟩ : QuadraticAlgebra ℤ d 0) ^ q).re := by
  -- Prove by induction on `k` (with `q = 2 * k + 1`) that `re` is a multiple of `a`.
  obtain ⟨k, rfl⟩ := hq
  suffices h : ∀ j : ℕ, a ∣ ((⟨a, b⟩ : QuadraticAlgebra ℤ d 0) ^ (2 * j + 1)).re ∧
      ∃ r : ℤ, ((⟨a, b⟩ : QuadraticAlgebra ℤ d 0) ^ (2 * j + 1)).im = r from (h k).1
  intro j
  induction j with
  | zero => exact ⟨by simp, b, by simp⟩
  | succ j ih =>
    obtain ⟨⟨c, hc⟩, _, _⟩ := ih
    set z : QuadraticAlgebra ℤ d 0 := ⟨a, b⟩ ^ (2 * j + 1)
    have hsq : (⟨a, b⟩ : QuadraticAlgebra ℤ d 0) ^ 2 = ⟨a ^ 2 + d * b ^ 2, 2 * a * b⟩ := by
      ext <;> simp [sq] <;> ring
    have hstep : (⟨a, b⟩ : QuadraticAlgebra ℤ d 0) ^ (2 * (j + 1) + 1) = z * ⟨a, b⟩ ^ 2 := by
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add]
    refine ⟨?_, _, rfl⟩
    rw [hstep, hsq, QuadraticAlgebra.re_mul, hc]
    refine ⟨c * (a ^ 2 + d * b ^ 2) + d * z.im * (2 * b), ?_⟩
    ring

/-- If `z * w = 0` in a commutative ring, then `z ^ (k + 1) + w ^ (k + 1) = (z + w) ^ (k + 1)`. -/
theorem pow_add_pow_eq_add_pow_of_mul_eq_zero {R : Type*} [CommRing R] {z w : R} (hzw : z * w = 0) :
    ∀ k : ℕ, z ^ (k + 1) + w ^ (k + 1) = (z + w) ^ (k + 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    calc z ^ (k + 1 + 1) + w ^ (k + 1 + 1)
        = (z ^ (k + 1) + w ^ (k + 1)) * (z + w) - z * w * (z ^ k + w ^ k) := by ring
      _ = (z + w) ^ (k + 1) * (z + w) - 0 * (z ^ k + w ^ k) := by rw [ih, hzw]
      _ = (z + w) ^ (k + 1 + 1) := by ring

/-- If `(y : ℤ) ∣ a ^ 2 - d * b ^ 2` with `y` odd and `q ≥ 1`, then
`(y : ℤ) ∣ 2 ^ (q - 1) * a ^ q - (⟨a, b⟩ ^ q).re` in `QuadraticAlgebra ℤ d 0`. -/
theorem dvd_re_pow_sub_two_pow (d a b : ℤ) {y q : ℕ} (hy_odd : Odd y) (hq : 1 ≤ q)
    (hnorm : (y : ℤ) ∣ a ^ 2 - d * b ^ 2) :
    (y : ℤ) ∣ (2 ^ (q - 1) * a ^ q - ((⟨a, b⟩ : QuadraticAlgebra ℤ d 0) ^ q).re) := by
  -- Map to `QuadraticAlgebra (ZMod y) d 0`, where `z * zbar = 0`.
  let φ : QuadraticAlgebra ℤ d 0 →+* QuadraticAlgebra (ZMod y) (d : ZMod y) 0 :=
    { toFun := fun x ↦ ⟨(x.re : ZMod y), (x.im : ZMod y)⟩
      map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
      map_mul' := fun x₁ x₂ ↦ by ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
      map_zero' := by ext <;> simp
      map_add' := fun x₁ x₂ ↦ by ext <;> simp }
  let z : QuadraticAlgebra (ZMod y) (d : ZMod y) 0 := φ ⟨a, b⟩
  let w : QuadraticAlgebra (ZMod y) (d : ZMod y) 0 := ⟨(a : ZMod y), -(b : ZMod y)⟩
  have hzw : z * w = 0 := by
    have h0 : ((a ^ 2 - d * b ^ 2 : ℤ) : ZMod y) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hnorm
    ext
    · simp only [z, w, φ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.re_zero]
      push_cast at h0
      linear_combination h0
    · simp only [z, w, φ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        QuadraticAlgebra.im_mul, QuadraticAlgebra.im_zero]
      ring
  have hsum : z + w = algebraMap (ZMod y) (QuadraticAlgebra (ZMod y) (d : ZMod y) 0)
      ((2 : ZMod y) * (a : ZMod y)) := by
    ext
    · change (a : ZMod y) + (a : ZMod y) = (2 : ZMod y) * (a : ZMod y); ring
    · change (b : ZMod y) + -(b : ZMod y) = 0; ring
  have hw_conj : ∀ k : ℕ, (w ^ k).re = (z ^ k).re ∧ (w ^ k).im = -(z ^ k).im := by
    intro k
    induction k with
    | zero => simp [QuadraticAlgebra.im_one]
    | succ k ih =>
      rw [pow_succ, pow_succ]
      constructor
      · simp only [QuadraticAlgebra.re_mul, ih.1, ih.2, z, w, φ, RingHom.coe_mk,
          MonoidHom.coe_mk, OneHom.coe_mk]; ring
      · simp only [QuadraticAlgebra.im_mul, ih.1, ih.2, z, w, φ, RingHom.coe_mk,
          MonoidHom.coe_mk, OneHom.coe_mk]; ring
  have hpow : z ^ q + w ^ q = (z + w) ^ q := by
    obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
    exact pow_add_pow_eq_add_pow_of_mul_eq_zero hzw k
  have h2z : (2 : ZMod y) * (z ^ q).re = (2 : ZMod y) * ((2 : ZMod y) ^ (q - 1) * (a : ZMod y) ^ q) := by
    have hre := congrArg QuadraticAlgebra.re hpow
    rw [QuadraticAlgebra.re_add, (hw_conj q).1, hsum,
      ← map_pow (algebraMap (ZMod y) (QuadraticAlgebra (ZMod y) (d : ZMod y) 0))] at hre
    change (z ^ q).re + (z ^ q).re = ((2 : ZMod y) * (a : ZMod y)) ^ q at hre
    rw [mul_pow, show (2 : ZMod y) ^ q = 2 * (2 : ZMod y) ^ (q - 1) by
        rw [← pow_succ', Nat.sub_add_cancel hq]] at hre
    linear_combination hre
  -- Cancel `2` in `ZMod y` since `y` is odd (`Nat.Coprime 2 y`).
  have h2unit : IsUnit (2 : ZMod y) := by
    rw [show (2 : ZMod y) = ((2 : ℕ) : ZMod y) from rfl, ZMod.isUnit_iff_coprime]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦ by
      have := Nat.odd_iff.mp hy_odd; omega)
  have hmod : (((2 ^ (q - 1) * a ^ q - ((⟨a, b⟩ : QuadraticAlgebra ℤ d 0) ^ q).re : ℤ)) : ZMod y) = 0 := by
    have heq : (z ^ q).re = (2 : ZMod y) ^ (q - 1) * (a : ZMod y) ^ q :=
      h2unit.mul_left_cancel h2z
    have hz_re : (z ^ q).re = (((⟨a, b⟩ : QuadraticAlgebra ℤ d 0) ^ q).re : ZMod y) := by
      have hmap : z ^ q = φ (⟨a, b⟩ ^ q) := (map_pow φ _ q).symm
      rw [hmap]; rfl
    rw [hz_re] at heq
    push_cast
    exact sub_eq_zero.mpr heq.symm
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod

/-- In a Dedekind domain, if `I * J = L ^ n` with `I ⊔ J = ⊤` and `I ≠ 0`, `J ≠ 0`, then
`I = 𝔞 ^ n` for some nonzero ideal `𝔞`. -/
theorem exists_pow_eq_of_mul_eq_pow_of_coprime {R : Type*} [CommRing R] [IsDedekindDomain R]
    {I J L : Ideal R} {n : ℕ} (hn : 0 < n) (hI : I ≠ 0) (hJ : J ≠ 0) (hcop : I ⊔ J = ⊤)
    (hmul : I * J = L ^ n) : ∃ 𝔞 : Ideal R, 𝔞 ≠ 0 ∧ 𝔞 ^ n = I := by
  classical
  have hL : L ≠ 0 := by
    intro h0; rw [h0, zero_pow hn.ne'] at hmul
    exact mul_ne_zero hI hJ hmul
  -- At every height-one prime `v`, `n ∣ count v I`.
  let c : IsDedekindDomain.HeightOneSpectrum R → ℕ :=
    fun v ↦ (Associates.mk v.asIdeal).count (Associates.mk I).factors
  have hdvd_c : ∀ v : IsDedekindDomain.HeightOneSpectrum R, n ∣ c v := by
    intro v
    have hIJ_eq : (Associates.mk v.asIdeal).count (Associates.mk (I * J)).factors =
        (Associates.mk v.asIdeal).count (Associates.mk I).factors +
        (Associates.mk v.asIdeal).count (Associates.mk J).factors := by
      rw [← Associates.mk_mul_mk, Associates.count_mul (Associates.mk_ne_zero.mpr hI)
        (Associates.mk_ne_zero.mpr hJ) v.associates_irreducible]
    have hL_eq : (Associates.mk v.asIdeal).count (Associates.mk (L ^ n)).factors =
        n * (Associates.mk v.asIdeal).count (Associates.mk L).factors := by
      rw [Associates.mk_pow, Associates.count_pow (Associates.mk_ne_zero.mpr hL)
        v.associates_irreducible]
    by_cases hvI : v.asIdeal ∣ I
    · have hvJ : ¬ v.asIdeal ∣ J := by
        intro hvJ
        have htop : (⊤ : Ideal R) ≤ v.asIdeal := by
          rw [← hcop]
          exact sup_le (Ideal.dvd_iff_le.mp hvI) (Ideal.dvd_iff_le.mp hvJ)
        exact v.isMaximal.ne_top (top_le_iff.mp htop)
      have hcJ : (Associates.mk v.asIdeal).count (Associates.mk J).factors = 0 := by
        by_contra hne
        exact hvJ ((Associates.count_ne_zero_iff_dvd hJ v.prime.irreducible).mp hne)
      rw [hmul, hL_eq, hcJ, add_zero] at hIJ_eq
      exact ⟨_, hIJ_eq.symm⟩
    · have hcI : c v = 0 := by
        by_contra hne
        exact hvI ((Associates.count_ne_zero_iff_dvd hI v.prime.irreducible).mp hne)
      rw [hcI]
      exact dvd_zero n
  let 𝔞 : Ideal R := ∏ᶠ v : IsDedekindDomain.HeightOneSpectrum R, v.asIdeal ^ (c v / n)
  have hsupp : Function.HasFiniteMulSupport fun v : IsDedekindDomain.HeightOneSpectrum R ↦
      v.asIdeal ^ (c v / n) :=
    Ideal.hasFiniteMulSupport_asIdeal_pow_of_le_count hI (fun v ↦ c v / n)
      (fun v ↦ Nat.div_le_self _ _)
  have h𝔞0 : 𝔞 ≠ 0 :=
    finprod_ne_zero fun v ↦ pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact v.ne_bot)
  refine ⟨𝔞, h𝔞0, ?_⟩
  have hpow : 𝔞 ^ n = ∏ᶠ v : IsDedekindDomain.HeightOneSpectrum R, v.asIdeal ^ c v := by
    have h1 : (∏ᶠ v : IsDedekindDomain.HeightOneSpectrum R, v.asIdeal ^ (c v / n)) ^ n =
        ∏ᶠ v : IsDedekindDomain.HeightOneSpectrum R, (v.asIdeal ^ (c v / n)) ^ n :=
      finprod_pow hsupp n
    rw [h1]
    refine finprod_congr fun v ↦ ?_
    rw [← pow_mul, Nat.div_mul_cancel (hdvd_c v)]
  rw [hpow]
  simpa [IsDedekindDomain.HeightOneSpectrum.maxPowDividing, c] using
    Ideal.finprod_heightOneSpectrum_factorization hI

/-- **Key divisibility step (Nagell)**: for `n ≥ 2`, `y % 8 = 1`, `2 ^ (2 * n) + 2 < y`,
`y ^ n - 4 = s ^ 2 * m` with `m` squarefree, `n` divides the class number of `ℚ(√(-m))`. -/
theorem dvd_classNumber_of_nagell {n y s m : ℕ} (hn : 2 ≤ n) (hy8 : y % 8 = 1)
    (hy_gt : 2 ^ (2 * n) + 2 < y) (hM : y ^ n - 4 = s ^ 2 * m) (hm_sf : Squarefree m) :
    have hd : (-(m : ℤ)) < 0 := by
      have hy_ge : 5 ≤ y := by have := Nat.one_le_two_pow (n := 2 * n); omega
      have hpow : 5 ≤ y ^ n := le_trans hy_ge (by
        calc y = y ^ 1 := (pow_one y).symm
          _ ≤ y ^ n := Nat.pow_le_pow_right (by omega) (by omega))
      have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h0 ↦ by rw [h0, mul_zero] at hM; omega)
      omega
    letI := fact_not_isSquare hd
    n ∣ classNumber (QuadraticAlgebra ℚ (((-(m : ℤ)) : ℤ) : ℚ) 0) := by
  have hy_ge : 5 ≤ y := by have := Nat.one_le_two_pow (n := 2 * n); omega
  have hy_pow_ge : 5 ≤ y ^ n := le_trans hy_ge (by
    calc y = y ^ 1 := (pow_one y).symm
      _ ≤ y ^ n := Nat.pow_le_pow_right (by omega) (by omega))
  -- Arithmetic mod 8: `y ^ n % 8 = 1`, so `s ^ 2 * m % 8 = 5`, so `s` is odd and `m % 8 = 5`.
  have hyn_mod8 : y ^ n % 8 = 1 := by
    have : y ^ n ≡ 1 ^ n [MOD 8] := (show y ≡ 1 [MOD 8] from hy8).pow n
    simpa [Nat.ModEq] using this
  have hM_mod8 : (s ^ 2 * m) % 8 = 5 := by omega
  have hs_odd : Odd s := by
    by_contra hnot
    have hev : Even s := Nat.not_odd_iff_even.mp hnot
    obtain ⟨k, rfl⟩ := hev
    have h4 : (4 : ℕ) ∣ (k + k) ^ 2 * m := ⟨k ^ 2 * m, by ring⟩
    omega
  have hs2_mod8 : s ^ 2 % 8 = 1 := by
    obtain ⟨k, rfl⟩ := hs_odd
    have h2 : 2 ∣ k * (k + 1) := by
      rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (t + t + 1), by ring⟩
      · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
    obtain ⟨t, ht⟩ := h2
    have hsq : (2 * k + 1) ^ 2 = 8 * t + 1 := by linarith
    omega
  have hm_mod8 : m % 8 = 5 := by
    have h1 : (s ^ 2 * m) % 8 = (s ^ 2 % 8 * (m % 8)) % 8 := Nat.mul_mod _ _ _
    rw [hM_mod8, hs2_mod8, one_mul, Nat.mod_mod] at h1
    exact h1.symm
  have hm_ge5 : 5 ≤ m := by omega
  set d : ℤ := -(m : ℤ)
  have hd : d < 0 := by omega
  have hsf : Squarefree d := (Int.squarefree_natCast.mpr hm_sf).neg
  have hd4 : d % 4 ≠ 1 := by omega
  have : Fact (¬ IsSquare d) := fact_not_isSquare hd
  have : Fact (¬ IsSquare (d : ℚ)) := ⟨fun ⟨r, hr⟩ ↦ by
    have hdq : (d : ℚ) < 0 := by exact_mod_cast hd
    nlinarith [mul_self_nonneg r]⟩
  set K := QuadraticAlgebra ℚ (d : ℚ) 0
  have hK2 : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have : IsTotallyComplex K := QuadraticAlgebra.isTotallyComplex_iff.mpr (by exact_mod_cast hd)
  have hdiscr : NumberField.discr K = 4 * d :=
    QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one hsf hd4
  let e : 𝓞 K ≃ₐ[ℤ] QuadraticAlgebra ℤ d 0 := QuadraticAlgebra.ringOfIntegersEquiv hsf hd4
  have hnorm_e : ∀ z : QuadraticAlgebra ℤ d 0, Algebra.norm ℤ (e.symm z) = z.re ^ 2 - d * z.im ^ 2 :=
    fun z ↦ by rw [QuadraticAlgebra.norm_ringOfIntegersEquiv_symm]
  let α : 𝓞 K := e.symm ⟨2, (s : ℤ)⟩
  let αbar : 𝓞 K := e.symm ⟨2, -(s : ℤ)⟩
  have hM_int : (4 : ℤ) - d * (s : ℤ) ^ 2 = (y : ℤ) ^ n := by
    have h1 : ((y ^ n - 4 : ℕ) : ℤ) = (s : ℤ) ^ 2 * (m : ℤ) := by exact_mod_cast hM
    rw [Nat.cast_sub (by omega : 4 ≤ y ^ n)] at h1
    push_cast at h1
    simp only [d]; linarith
  have hmul : α * αbar = (y : 𝓞 K) ^ n := by
    apply e.injective
    rw [map_mul, map_pow, map_natCast, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
      ← Nat.cast_pow]
    ext
    · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_natCast]
      push_cast
      linear_combination hM_int
    · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_natCast]
      ring
  have hα0 : α ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hmul
    have hy0 : ((y : 𝓞 K) ^ n : 𝓞 K) ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega))
    exact hy0 hmul.symm
  have hαbar0 : αbar ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmul
    have hy0 : ((y : 𝓞 K) ^ n : 𝓞 K) ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega))
    exact hy0 hmul.symm
  have hcop_ideals : Ideal.span {α} ⊔ Ideal.span {αbar} = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have h4_mem : (4 : 𝓞 K) ∈ Ideal.span {α} ⊔ Ideal.span {αbar} := by
      have hsum : α + αbar = (4 : 𝓞 K) := by
        apply e.injective
        rw [map_add, show (4 : 𝓞 K) = algebraMap ℤ (𝓞 K) 4 from rfl, AlgEquiv.commutes,
          AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
        ext
        · change (2 : ℤ) + 2 = 4; norm_num
        · change (s : ℤ) + -(s : ℤ) = 0; ring
      rw [← hsum]
      exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self α))
        (Ideal.mem_sup_right (Ideal.mem_span_singleton_self αbar))
    have hyn_mem : (y : 𝓞 K) ^ n ∈ Ideal.span {α} ⊔ Ideal.span {αbar} := by
      rw [← hmul]
      exact Ideal.mem_sup_left (Ideal.mul_mem_right αbar _ (Ideal.mem_span_singleton_self α))
    have hcop_nat : Nat.Coprime 4 (y ^ n) := by
      have h2y : Nat.Coprime 2 y := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      rw [show (4 : ℕ) = 2 ^ 2 by decide]
      exact (h2y.pow_left 2).pow_right n
    have hbez := Nat.gcd_eq_gcd_ab 4 (y ^ n)
    rw [hcop_nat] at hbez
    have hbezO : (1 : 𝓞 K) = (4 : 𝓞 K) * (Nat.gcdA 4 (y ^ n) : 𝓞 K) +
        (y : 𝓞 K) ^ n * (Nat.gcdB 4 (y ^ n) : 𝓞 K) := by
      have := congrArg (Int.cast (R := 𝓞 K)) hbez
      simpa using this
    rw [hbezO]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h4_mem) (Ideal.mul_mem_right _ _ hyn_mem)
  have hspan_mul : Ideal.span {α} * Ideal.span {αbar} = Ideal.span {(y : 𝓞 K)} ^ n := by
    rw [Ideal.span_singleton_mul_span_singleton, hmul, Ideal.span_singleton_pow]
  obtain ⟨𝔞, h𝔞0, h𝔞_pow⟩ := exists_pow_eq_of_mul_eq_pow_of_coprime (by omega : 0 < n)
    (by rw [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hα0)
    (by rw [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hαbar0)
    hcop_ideals hspan_mul
  let c : ClassGroup (𝓞 K) := ClassGroup.mk0 ⟨𝔞, mem_nonZeroDivisors_of_ne_zero h𝔞0⟩
  have hcn : c ^ n = 1 := by
    have hα_nzd : Ideal.span {α} ∈ (Ideal (𝓞 K))⁰ :=
      mem_nonZeroDivisors_of_ne_zero
        (by rw [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hα0)
    rw [← map_pow, show (⟨𝔞, mem_nonZeroDivisors_of_ne_zero h𝔞0⟩ : (Ideal (𝓞 K))⁰) ^ n =
      ⟨Ideal.span {α}, hα_nzd⟩ from Subtype.ext (by simp [h𝔞_pow])]
    exact (ClassGroup.mk0_eq_one_iff hα_nzd).mpr ⟨α, rfl⟩
  have hord_dvd : orderOf c ∣ n := orderOf_dvd_of_pow_eq_one hcn
  have hord_eq : orderOf c = n := by
    by_contra hne
    have hpos : 0 < orderOf c := Nat.pos_of_ne_zero (fun h0 ↦ by
      rw [h0, zero_dvd_iff] at hord_dvd; omega)
    have hlt : orderOf c < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hord_dvd) hne
    have hq_gt : 1 < n / orderOf c := by
      have hm := Nat.mul_div_cancel' hord_dvd
      nlinarith
    let q : ℕ := (n / orderOf c).minFac
    have hq_prime : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd_quot : q ∣ n / orderOf c := Nat.minFac_dvd _
    have hq_dvd_n : q ∣ n := hq_dvd_quot.trans (Nat.div_dvd_of_dvd hord_dvd)
    have hord_dvd_nq : orderOf c ∣ n / q := by
      obtain ⟨t, ht⟩ := hq_dvd_quot
      refine ⟨t, ?_⟩
      have hmul_n : orderOf c * (q * t) = n := by rw [← ht, Nat.mul_div_cancel' hord_dvd]
      exact (Nat.eq_div_of_mul_eq_right hq_prime.ne_zero (by linarith)).symm
    have hcnq : c ^ (n / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd_nq
    have hprin : ∃ β : 𝓞 K, 𝔞 ^ (n / q) = Ideal.span {β} := by
      have hnq_nzd : 𝔞 ^ (n / q) ∈ (Ideal (𝓞 K))⁰ :=
        mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ h𝔞0)
      have h1 : ClassGroup.mk0 (⟨𝔞 ^ (n / q), hnq_nzd⟩ : (Ideal (𝓞 K))⁰) = 1 := by
        simpa [c, ← map_pow] using hcnq
      obtain ⟨β, hβ⟩ := (ClassGroup.mk0_eq_one_iff hnq_nzd).mp h1
      exact ⟨β, hβ⟩
    obtain ⟨β, hβ⟩ := hprin
    have hα_eq_span : Ideal.span {α} = Ideal.span {β ^ q} := by
      rw [← h𝔞_pow, ← Ideal.span_singleton_pow, ← hβ, ← pow_mul, Nat.div_mul_cancel hq_dvd_n]
    obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hα_eq_span.symm
    have hu_pm : (u : 𝓞 K) = 1 ∨ (u : 𝓞 K) = -1 := by
      have h := TauCeti.NumberField.Units.eq_one_or_neg_one_of_isTotallyComplex hK2
        (by rw [hdiscr]; omega) (by rw [hdiscr]; omega) u
      rcases h with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    have hα_pm : α = β ^ q ∨ α = -(β ^ q) := by
      rcases hu_pm with h1 | hm1
      · left; rw [← hu, h1, mul_one]
      · right; rw [← hu, hm1, mul_neg_one]
    rcases hq_prime.eq_two_or_odd with hq2 | hq_odd_mod
    · rw [hq2] at hα_pm
      set a := (e β).re
      set b := (e β).im
      have hβ2 : e (β ^ 2) = ⟨a ^ 2 + d * b ^ 2, 2 * a * b⟩ := by
        rw [map_pow]
        ext <;> simp [sq, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, a, b] <;> ring
      have h2s : (2 : ℤ) ∣ (s : ℤ) := by
        rcases hα_pm with h | h
        · have him := congrArg (fun x ↦ (e x).im) h
          rw [hβ2] at him
          simp only [α, AlgEquiv.apply_symm_apply] at him
          exact ⟨a * b, by linarith⟩
        · have him := congrArg (fun x ↦ (e x).im) h
          rw [map_neg, hβ2] at him
          simp only [α, AlgEquiv.apply_symm_apply, QuadraticAlgebra.im_neg] at him
          exact ⟨-(a * b), by linarith⟩
      have h2sN : 2 ∣ s := Int.natCast_dvd_natCast.mp h2s
      obtain ⟨k, hk⟩ := h2sN
      have := Nat.odd_iff.mp hs_odd
      omega
    · -- `q` is an odd prime (`q ≥ 3`). Absorb `-1` into `β`.
      have hq_odd : Odd q := Nat.odd_iff.mpr hq_odd_mod
      have hq_ge3 : 3 ≤ q := by have := hq_prime.two_le; omega
      have hq_le_n : q ≤ n := Nat.le_of_dvd (by omega) hq_dvd_n
      have hexists_β' : ∃ β' : 𝓞 K, α = β' ^ q := by
        rcases hα_pm with h | h
        · exact ⟨β, h⟩
        · refine ⟨-β, ?_⟩
          rw [hq_odd.neg_pow, ← h]
      obtain ⟨β', hβ'⟩ := hexists_β'
      set a := (e β').re
      set b := (e β').im
      have heβ' : (⟨2, (s : ℤ)⟩ : QuadraticAlgebra ℤ d 0) = ⟨a, b⟩ ^ q := by
        have h1 := congrArg e hβ'
        simpa [α, a, b] using h1
      -- 1. `a ∣ 2` by `dvd_re_pow_odd`.
      have ha_dvd_2 : a ∣ 2 := by
        have hre := congrArg QuadraticAlgebra.re heβ'
        simpa only [← hre] using dvd_re_pow_odd d a b hq_odd
      -- 2. `a ^ 2 - d * b ^ 2 = y ^ (n / q)`, so `(y : ℤ) ∣ a ^ 2 - d * b ^ 2`.
      have hnorm_β' : a ^ 2 - d * b ^ 2 = (y : ℤ) ^ (n / q) := by
        have hNα : Algebra.norm ℤ α = (y : ℤ) ^ n := by
          rw [hnorm_e]; exact hM_int
        have hNpow : (Algebra.norm ℤ β') ^ q = ((y : ℤ) ^ (n / q)) ^ q := by
          rw [← map_pow, ← hβ', hNα, ← pow_mul, Nat.div_mul_cancel hq_dvd_n]
        have hNβ' : Algebra.norm ℤ β' = a ^ 2 - d * b ^ 2 := by
          have := hnorm_e (e β')
          rwa [AlgEquiv.symm_apply_apply] at this
        have hnn1 : 0 ≤ a ^ 2 - d * b ^ 2 := by nlinarith [sq_nonneg a, sq_nonneg b]
        have hnn2 : 0 ≤ (y : ℤ) ^ (n / q) := by positivity
        rw [hNβ'] at hNpow
        have hpow_abs : (a ^ 2 - d * b ^ 2).natAbs ^ q = ((y : ℤ) ^ (n / q)).natAbs ^ q := by
          rw [← Int.natAbs_pow, ← Int.natAbs_pow, hNpow]
        have habs_eq : (a ^ 2 - d * b ^ 2).natAbs = ((y : ℤ) ^ (n / q)).natAbs :=
          Nat.pow_left_injective hq_prime.ne_zero hpow_abs
        omega
      have hy_dvd_norm : (y : ℤ) ∣ a ^ 2 - d * b ^ 2 := by
        rw [hnorm_β']
        have hnq_pos : 1 ≤ n / q := Nat.div_pos hq_le_n hq_prime.pos
        exact dvd_pow_self (y : ℤ) (by omega)
      -- 3. `(y : ℤ) ∣ 2 ^ (q - 1) * a ^ q - 2`.
      have hy_dvd_diff : (y : ℤ) ∣ 2 ^ (q - 1) * a ^ q - 2 := by
        have h1 := dvd_re_pow_sub_two_pow d a b (Nat.odd_iff.mpr (by omega)) hq_prime.pos hy_dvd_norm
        have hre : ((⟨a, b⟩ : QuadraticAlgebra ℤ d 0) ^ q).re = 2 :=
          (congrArg QuadraticAlgebra.re heβ').symm
        rwa [hre] at h1
      -- 4. Contradict `2 ^ (2 * n) + 2 < y` using `|a| ∈ {1, 2}` and `3 ≤ q ≤ n`.
      have ha_abs : a = 1 ∨ a = -1 ∨ a = 2 ∨ a = -2 := by
        have hnat : a.natAbs ∣ 2 := by
          have := Int.natAbs_dvd_natAbs.mpr ha_dvd_2
          simpa using this
        rcases (Nat.prime_two.eq_one_or_self_of_dvd a.natAbs hnat) with h1 | h2
        · rcases Int.natAbs_eq a with h | h <;> rw [h1] at h <;> [left; (right; left)] <;> omega
        · rcases Int.natAbs_eq a with h | h <;> rw [h2] at h <;> [right; right]
          · right; left; omega
          · right; right; omega
      have hdiff_ne : 2 ^ (q - 1) * a ^ q - 2 ≠ 0 := by
        have h4 : (4 : ℤ) ≤ 2 ^ (q - 1) := by
          calc (4 : ℤ) = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (q - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        rcases ha_abs with ha1 | ha1 | ha1 | ha1 <;> rw [ha1]
        · simp only [one_pow, mul_one]; omega
        · rw [hq_odd.neg_pow, one_pow]; linarith
        · have h8 : (8 : ℤ) ≤ 2 ^ q := by
            calc (8 : ℤ) = 2 ^ 3 := by norm_num
              _ ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) hq_ge3
          nlinarith
        · rw [hq_odd.neg_pow]
          have h8 : (8 : ℤ) ≤ 2 ^ q := by
            calc (8 : ℤ) = 2 ^ 3 := by norm_num
              _ ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) hq_ge3
          nlinarith
      have hdiff_lt : (2 ^ (q - 1) * a ^ q - 2).natAbs < y := by
        have hpow_le : 2 ^ (2 * q - 1) ≤ 2 ^ (2 * n) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have hbound_int : |2 ^ (q - 1) * a ^ q - 2| ≤ ((2 ^ (2 * q - 1) + 2 : ℕ) : ℤ) := by
          push_cast
          have h2q : (2 : ℤ) ^ (q - 1) * (2 : ℤ) ^ q = (2 : ℤ) ^ (2 * q - 1) := by
            rw [← pow_add]; congr 1; omega
          have hq1_le : (2 : ℤ) ^ (q - 1) ≤ (2 : ℤ) ^ (2 * q - 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hnn1 : (0 : ℤ) ≤ 2 ^ (q - 1) := by positivity
          have hnn2 : (0 : ℤ) ≤ 2 ^ (2 * q - 1) := by positivity
          rw [abs_le]
          rcases ha_abs with ha1 | ha1 | ha1 | ha1 <;> rw [ha1]
          · simp only [one_pow, mul_one]; constructor <;> linarith
          · rw [hq_odd.neg_pow, one_pow, mul_neg_one]; constructor <;> linarith
          · rw [h2q]; constructor <;> linarith
          · rw [hq_odd.neg_pow, mul_neg, h2q]; constructor <;> linarith
        have hbound : (2 ^ (q - 1) * a ^ q - 2).natAbs ≤ 2 ^ (2 * q - 1) + 2 := by
          exact_mod_cast (by rwa [← Int.natCast_natAbs] at hbound_int :
            ((2 ^ (q - 1) * a ^ q - 2).natAbs : ℤ) ≤ ((2 ^ (2 * q - 1) + 2 : ℕ) : ℤ))
        omega
      have hle_y : y ≤ (2 ^ (q - 1) * a ^ q - 2).natAbs := by
        have hnat_dvd : y ∣ (2 ^ (q - 1) * a ^ q - 2).natAbs := by
          have := Int.natAbs_dvd_natAbs.mpr hy_dvd_diff
          simpa using this
        exact Nat.le_of_dvd (Int.natAbs_pos.mpr hdiff_ne) hnat_dvd
      omega
  change n ∣ classNumber K
  rw [← hord_eq, classNumber]
  exact orderOf_dvd_card

end GeneralNagell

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

/-- **`X60`** — Marcus, Exercise 8.27 (p. 175): for every integer `n ≥ 1`, there are infinitely
many squarefree integers `d < 0` such that `n` divides the class number of the imaginary
quadratic field `ℚ(√d)`. -/
theorem X60 (n : ℕ) (hn : 1 ≤ n) :
    Set.Infinite {d : ℤ | ∃ hd : d < 0, Squarefree d ∧
      letI := fact_not_isSquare hd
      n ∣ classNumber (QuadraticAlgebra ℚ (d : ℚ) 0)} := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · -- `n = 1`: every `d = -p` for prime `p` works.
    simpa using X60.two_pow 0
  · refine Set.infinite_of_not_bddBelow fun ⟨B, hB⟩ ↦ ?_
    obtain ⟨p, y, hp, hpB, hy8, hy_gt, hp_y, hp2_y⟩ := exists_prime_and_y (by omega : 2 ≤ n) B.natAbs
    have hy_ge : 5 ≤ y := by have := Nat.one_le_two_pow (n := 2 * n); omega
    have hM_pos : 0 < y ^ n - 4 := by
      have : 5 ≤ y ^ n := le_trans hy_ge (by
        calc y = y ^ 1 := (pow_one y).symm
          _ ≤ y ^ n := Nat.pow_le_pow_right (by omega) (by omega))
      omega
    obtain ⟨s, m, hM, hm_sf⟩ := exists_sq_mul_squarefree (y ^ n - 4) hM_pos
    have hm_pos : 0 < m := by nlinarith
    have hd : (-(m : ℤ)) < 0 := by omega
    have hsf : Squarefree (-(m : ℤ)) := (Int.squarefree_natCast.mpr hm_sf).neg
    have hdvd := dvd_classNumber_of_nagell (by omega : 2 ≤ n) hy8 hy_gt hM hm_sf
    have hmem : (-(m : ℤ)) ∈ {d : ℤ | ∃ hd : d < 0, Squarefree d ∧
        letI := fact_not_isSquare hd
        n ∣ classNumber (QuadraticAlgebra ℚ (d : ℚ) 0)} := ⟨hd, hsf, hdvd⟩
    have hB_le : B ≤ -(m : ℤ) := hB hmem
    -- Since `p ∣ s ^ 2 * m` and `¬ p ^ 2 ∣ s ^ 2 * m`, we have `p ∣ m`, so `m ≥ p > B.natAbs`.
    have hpm : p ∣ m := by
      rw [hM] at hp_y hp2_y
      rcases hp.dvd_mul.mp hp_y with hps2 | hpm
      · exfalso
        have hps : p ∣ s := hp.dvd_of_dvd_pow hps2
        exact hp2_y (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hps 2) m)
      · exact hpm
    have hpm_le : p ≤ m := Nat.le_of_dvd hm_pos hpm
    omega

end Marcus
