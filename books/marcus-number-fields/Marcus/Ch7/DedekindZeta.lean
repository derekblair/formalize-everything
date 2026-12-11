import Mathlib
import TauCeti.NumberTheory.NumberField.DedekindZeta
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.IdealZetaSum
import TauCeti.NumberTheory.ArithmeticDirichletSeries.ResidueDegree

/-!
# Marcus, Chapter 7: the Dedekind zeta function

* `Marcus.C7.D1`: the Dedekind zeta function as the sum of `‖I‖^{-s}` over nonzero ideals, and as
  the Dirichlet series `∑ j_n n^{-s}` with `j_n` the number of ideals of norm `n`.
* `Marcus.T42.a`, `Marcus.T42.b`, `Marcus.T42.c`: absolute convergence, the continuation of
  `ζ_K(s) - hκ/(s-1)` to `Re s > 1 - 1/n`, and `lim_{s→1⁺} (s-1) ζ_K(s) = hκ`.
* `Marcus.C7.L1`: for `a_n ∈ [0,1)`, the product `∏ (1 - a_n)⁻¹` converges iff `∑ a_n` does.
* `Marcus.C7.L2`: the Euler product of `ζ_K`.
* `Marcus.T43.a`, `Marcus.T43.b`, `Marcus.T43.c`: the prime-ideal sum compared with the sum over
  primes of residue degree one and with `log (1/(s-1))`.

Marcus's constant `κ = 2^r (2π)^s reg / (w √|disc|)` is written out explicitly, with `r` the
number of real embeddings and `2s` the number of non-real embeddings of `K` into `ℂ`.
-/

open Filter Asymptotics NumberField NumberField.InfinitePlace NumberField.Units
  IsDedekindDomain
open scoped Topology Real nonZeroDivisors

namespace Marcus

namespace Aux.ch7

variable (K : Type*) [Field K] [NumberField K]

/-- Nonzero ideals of `𝓞 K` are exactly the non-zero-divisors of the ideal semiring. -/
def nonzeroIdealEquiv : {I : Ideal (𝓞 K) // I ≠ ⊥} ≃ (Ideal (𝓞 K))⁰ :=
  Equiv.subtypeEquivRight fun I ↦ by
    rw [mem_nonZeroDivisors_iff_ne_zero, Submodule.zero_eq_bot]

theorem idealTerm_one_comp_nonzeroIdealEquiv (s : ℂ) :
    TauCeti.idealTerm K 1 s ∘ nonzeroIdealEquiv K =
      fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ (Ideal.absNorm I.1 : ℂ) ^ (-s) := by
  funext I
  simp [TauCeti.idealTerm_def, nonzeroIdealEquiv, Complex.cpow_neg]

/-- The sum over nonzero ideals of `‖I‖^{-s}` converges to `ζ_K(s)` for `Re s > 1`. -/
theorem hasSum_absNorm_cpow_neg {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ (Ideal.absNorm I.1 : ℂ) ^ (-s))
      (dedekindZeta K s) := by
  have hsum := (TauCeti.summable_idealTerm_one_iff (K := K)).mpr hs
  have h1 : HasSum (TauCeti.idealTerm K 1 s) (dedekindZeta K s) := by
    rw [TauCeti.dedekindZeta_eq_LSeries_normCoeff_one, TauCeti.LSeries_normCoeff K hsum]
    exact hsum.hasSum
  rw [← idealTerm_one_comp_nonzeroIdealEquiv]
  exact (Equiv.hasSum_iff _).mpr h1

/-- Marcus's `hκ`, with `r` and `t` the numbers of real and of pairs of non-real embeddings, is
Mathlib's residue `dedekindZeta_residue K`. -/
theorem classNumber_mul_kappa_eq (r t : ℕ)
    (hr : Nat.card {φ : K →+* ℂ // ComplexEmbedding.IsReal φ} = r)
    (ht : Nat.card {φ : K →+* ℂ // ¬ ComplexEmbedding.IsReal φ} = 2 * t) :
    (classNumber K : ℝ) * (2 ^ r * (2 * π) ^ t * regulator K /
        ((torsionOrder K : ℝ) * Real.sqrt |(discr K : ℝ)|)) = dedekindZeta_residue K := by
  classical
  have hr' : r = nrRealPlaces K := by
    rw [← hr, Nat.card_eq_fintype_card, ← card_real_embeddings]
  have ht' : t = nrComplexPlaces K := by
    have := card_complex_embeddings (K := K)
    rw [← Nat.card_eq_fintype_card, ht] at this
    omega
  subst hr' ht'
  rw [dedekindZeta_residue_def]
  ring

end Aux.ch7

open Aux.ch7

variable (K : Type*) [Field K] [NumberField K]

/-- **`C7.D1`** — Marcus, Chapter 7, definition of the Dedekind zeta function (p. 129).
For `Re s > 1`, Mathlib's `dedekindZeta K s` is the sum of `‖I‖^{-s}` over the nonzero ideals `I`
of `𝓞 K`, and also the sum `∑_{n ≥ 1} j_n n^{-s}` with `j_n` the number of ideals of norm `n`. -/
theorem C7.D1 {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ (Ideal.absNorm I.1 : ℂ) ^ (-s))
        (dedekindZeta K s) ∧
      HasSum (fun n : ℕ ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n + 1} : ℂ) *
        ((n + 1 : ℕ) : ℂ) ^ (-s)) (dedekindZeta K s) := by
  refine ⟨hasSum_absNorm_cpow_neg K hs, ?_⟩
  have hL : LSeriesHasSum (fun n ↦ (TauCeti.dedekindZetaCoeff K n : ℂ)) s (dedekindZeta K s) := by
    rw [TauCeti.dedekindZeta_eq_LSeries_dedekindZetaCoeff]
    exact ((TauCeti.LSeriesSummable_dedekindZetaCoeff_iff K).mpr hs).LSeriesHasSum
  have h2 := (hasSum_nat_add_iff' 1).mpr hL
  simp only [Finset.range_one, Finset.sum_singleton, LSeries.term_zero, sub_zero] at h2
  convert h2 using 1
  funext n
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), Complex.cpow_neg, div_eq_mul_inv]
  rfl

/-- **`T42`** (part a) — Marcus, Theorem 42 (p. 130).
The series `∑_{I ≠ 0} ‖I‖^{-s}` defining `ζ_K(s)` converges absolutely for every complex `s` with
`Re s > 1` (in particular for real `s > 1`), and its sum is `ζ_K(s)`. -/
theorem T42.a {s : ℂ} (hs : 1 < s.re) :
    Summable (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ ‖(Ideal.absNorm I.1 : ℂ) ^ (-s)‖) ∧
      HasSum (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ (Ideal.absNorm I.1 : ℂ) ^ (-s))
        (dedekindZeta K s) :=
  ⟨summable_norm_iff.mpr (hasSum_absNorm_cpow_neg K hs).summable, hasSum_absNorm_cpow_neg K hs⟩

/-- **`T42`** (part b) — Marcus, Theorem 42 (p. 130).
With `r` real embeddings, `2t` non-real embeddings and `n = [K : ℚ]`, the function
`ζ_K(s) - hκ/(s-1)` on `Re s > 1`, `κ = 2^r (2π)^t reg / (w √|disc|)`, agrees there with a function
holomorphic on the half-plane `Re s > 1 - 1/n` (so continuous for real `s > 1 - 1/n`). -/
theorem T42.b (r t : ℕ) (hr : Nat.card {φ : K →+* ℂ // ComplexEmbedding.IsReal φ} = r)
    (ht : Nat.card {φ : K →+* ℂ // ¬ ComplexEmbedding.IsReal φ} = 2 * t) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re} ∧
      ∀ s : ℂ, 1 < s.re → G s = dedekindZeta K s -
        ((classNumber K : ℝ) * (2 ^ r * (2 * π) ^ t * regulator K /
          ((torsionOrder K : ℝ) * Real.sqrt |(discr K : ℝ)|)) : ℝ) / (s - 1) := by
  rw [classNumber_mul_kappa_eq K r t hr ht]
  exact TauCeti.exists_differentiableOn_eq_dedekindZeta_sub K

/-- **`T42`** (part c) — Marcus, Theorem 42 (p. 130).
As real `s → 1⁺`, `(s - 1) ζ_K(s) → hκ`, with `κ = 2^r (2π)^t reg / (w √|disc|)` as in part b. -/
theorem T42.c (r t : ℕ) (hr : Nat.card {φ : K →+* ℂ // ComplexEmbedding.IsReal φ} = r)
    (ht : Nat.card {φ : K →+* ℂ // ¬ ComplexEmbedding.IsReal φ} = 2 * t) :
    Tendsto (fun s : ℝ ↦ ((s : ℂ) - 1) * dedekindZeta K s) (𝓝[>] 1)
      (𝓝 (((classNumber K : ℝ) * (2 ^ r * (2 * π) ^ t * regulator K /
          ((torsionOrder K : ℝ) * Real.sqrt |(discr K : ℝ)|)) : ℝ) : ℂ)) := by
  rw [classNumber_mul_kappa_eq K r t hr ht]
  exact tendsto_sub_one_mul_dedekindZeta_nhdsGT K

namespace Aux.ch7

/-- `1 + a ≤ (1 - a)⁻¹` for `0 ≤ a < 1`. -/
theorem one_add_le_inv_one_sub {a : ℝ} (h1 : a < 1) : 1 + a ≤ (1 - a)⁻¹ := by
  have hpos : 0 < 1 - a := by linarith
  rw [inv_eq_one_div, le_div_iff₀ hpos]
  nlinarith [sq_nonneg a]

/-- `(1 - a)⁻¹ ≤ exp (2a)` for `0 ≤ a ≤ 1/2`. -/
theorem inv_one_sub_le_exp {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 2) :
    (1 - a)⁻¹ ≤ Real.exp (2 * a) := by
  have hpos : 0 < 1 - a := by linarith
  calc (1 - a)⁻¹ ≤ 2 * a + 1 := by
        rw [inv_eq_one_div, div_le_iff₀ hpos]
        nlinarith
    _ ≤ Real.exp (2 * a) := Real.add_one_le_exp _

end Aux.ch7

/-- **`C7.L1`** — Marcus, Chapter 7, Lemma 1 (p. 131).
For a sequence `a n ∈ [0, 1)`, the partial products of `∏ (1 - a n)⁻¹` converge if and only if the
partial sums of `∑ a n` converge. (Marcus's extra hypothesis `a n → 0` is not needed.) -/
theorem C7.L1 (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n ∧ a n < 1) :
    (∃ P : ℝ, Tendsto (fun N ↦ ∏ n ∈ Finset.range N, (1 - a n)⁻¹) atTop (𝓝 P)) ↔
      ∃ S : ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, a n) atTop (𝓝 S) := by
  set p : ℕ → ℝ := fun N ↦ ∏ n ∈ Finset.range N, (1 - a n)⁻¹ with hp
  have hfac : ∀ n, 1 ≤ (1 - a n)⁻¹ := fun n ↦
    (one_le_inv₀ (by linarith [(ha n).2])).mpr (by linarith [(ha n).1])
  have hp_succ : ∀ N, p (N + 1) = p N * (1 - a N)⁻¹ := fun N ↦ Finset.prod_range_succ _ _
  have hp_ge : ∀ N, 1 ≤ p N := by
    intro N
    induction N with
    | zero => simp [hp]
    | succ N ih => rw [hp_succ]; nlinarith [hfac N]
  have hmono : Monotone p := monotone_nat_of_le_succ fun N ↦ by
    rw [hp_succ]; nlinarith [hfac N, hp_ge N]
  have hsum_nonneg : ∀ n, 0 ≤ a n := fun n ↦ (ha n).1
  constructor
  · rintro ⟨P, hP⟩
    have hle : ∀ N, 1 + ∑ n ∈ Finset.range N, a n ≤ p N := by
      intro N
      induction N with
      | zero => simp [hp]
      | succ N ih =>
        rw [Finset.sum_range_succ, hp_succ]
        have h1 := one_add_le_inv_one_sub (ha N).2
        nlinarith [hp_ge N, (ha N).1]
    have hbound : ∀ N, ∑ n ∈ Finset.range N, a n ≤ P - 1 := fun N ↦ by
      linarith [hle N, hmono.ge_of_tendsto hP N]
    have hs : Summable a := summable_of_sum_range_le hsum_nonneg hbound
    exact ⟨_, hs.hasSum.tendsto_sum_nat⟩
  · rintro ⟨S, hS⟩
    have hmono_s : Monotone fun N ↦ ∑ n ∈ Finset.range N, a n :=
      monotone_nat_of_le_succ fun N ↦ by rw [Finset.sum_range_succ]; linarith [(ha N).1]
    have hs : Summable a := summable_of_sum_range_le hsum_nonneg fun N ↦ hmono_s.ge_of_tendsto hS N
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      (hs.tendsto_atTop_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    have htsum : 0 ≤ ∑' n, a n := tsum_nonneg hsum_nonneg
    have hbig : ∀ N, N₀ ≤ N →
        p N ≤ p N₀ * Real.exp (2 * ∑ n ∈ Finset.Ico N₀ N, a n) := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base => simp
      | succ N hN ih =>
        rw [hp_succ, Finset.sum_Ico_succ_top hN, mul_add, Real.exp_add, ← mul_assoc]
        have h1 := inv_one_sub_le_exp (ha N).1 (hN₀ N hN)
        have h2 : 0 ≤ (1 - a N)⁻¹ := by linarith [hfac N]
        calc p N * (1 - a N)⁻¹ ≤ (p N₀ * Real.exp (2 * ∑ n ∈ Finset.Ico N₀ N, a n)) *
            (1 - a N)⁻¹ := mul_le_mul_of_nonneg_right ih h2
          _ ≤ (p N₀ * Real.exp (2 * ∑ n ∈ Finset.Ico N₀ N, a n)) * Real.exp (2 * a N) :=
            mul_le_mul_of_nonneg_left h1 (by positivity [hp_ge N₀])
    have hbdd : BddAbove (Set.range p) := by
      refine ⟨p N₀ * Real.exp (2 * ∑' n, a n), ?_⟩
      rintro _ ⟨N, rfl⟩
      rcases le_total N N₀ with hN | hN
      · calc p N ≤ p N₀ := hmono hN
          _ = p N₀ * 1 := (mul_one _).symm
          _ ≤ p N₀ * Real.exp (2 * ∑' n, a n) :=
            mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity))
              (by linarith [hp_ge N₀])
      · calc p N ≤ p N₀ * Real.exp (2 * ∑ n ∈ Finset.Ico N₀ N, a n) := hbig N hN
          _ ≤ p N₀ * Real.exp (2 * ∑' n, a n) := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith [hp_ge N₀])
            exact Real.exp_le_exp.mpr (by
              have := hs.sum_le_tsum (Finset.Ico N₀ N) (fun i _ ↦ hsum_nonneg i)
              linarith)
    exact ⟨_, tendsto_atTop_ciSup hmono hbdd⟩

/-- **`C7.L2`** — Marcus, Chapter 7, Lemma 2 (p. 132).
For `Re s > 1` (in particular real `s > 1`), `ζ_K(s)` is the convergent (unconditional) product
of `(1 - ‖P‖^{-s})⁻¹` over the nonzero prime ideals `P` of `𝓞 K`. -/
theorem C7.L2 {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun P : HeightOneSpectrum (𝓞 K) ↦ (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))⁻¹)
      (dedekindZeta K s) :=
  TauCeti.dedekindZeta_eulerProduct_hasProd hs

namespace Aux.ch7

/-- The primes of residue degree one over `ℚ` are the complement of `higherDegreePrimes`. -/
theorem setOf_inertiaDeg_eq_one_eq_compl :
    {P : HeightOneSpectrum (𝓞 K) | P.asIdeal.inertiaDeg ℤ = 1} =
      (TauCeti.higherDegreePrimes K)ᶜ := by
  ext P
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, TauCeti.mem_higherDegreePrimes, not_lt]
  have := Ideal.inertiaDeg_pos P.asIdeal ℤ
  omega

/-- The difference between the full prime sum and the residue-degree-one sum (written with the
rational prime `p = ‖P ∩ ℤ‖`) is the sum over primes of residue degree `> 1`. -/
theorem tsum_sub_tsum_inertiaDeg_eq_one {s : ℝ} (hs : 1 < s) :
    (∑' P : HeightOneSpectrum (𝓞 K), (Ideal.absNorm P.asIdeal : ℝ) ^ (-s)) -
        ∑' P : {P : HeightOneSpectrum (𝓞 K) // P.asIdeal.inertiaDeg ℤ = 1},
          (Ideal.absNorm (Ideal.under ℤ P.1.asIdeal) : ℝ) ^ (-s) =
      (TauCeti.higherDegreePrimes K).primeIdealZetaSum s := by
  have hsum := TauCeti.summable_absNorm_rpow_primes_of_one_lt (K := K) hs
  have hA : (∑' P : {P : HeightOneSpectrum (𝓞 K) // P.asIdeal.inertiaDeg ℤ = 1},
        (Ideal.absNorm (Ideal.under ℤ P.1.asIdeal) : ℝ) ^ (-s)) =
      ∑' P : {P : HeightOneSpectrum (𝓞 K) | P.asIdeal.inertiaDeg ℤ = 1},
        (Ideal.absNorm P.1.asIdeal : ℝ) ^ (-s) := by
    refine tsum_congr fun P ↦ ?_
    rw [TauCeti.absNorm_eq_rationalPrimeBelow_pow, P.2, pow_one]
    rfl
  rw [hA, ← hsum.tsum_subtype_add_tsum_subtype_compl
    {P : HeightOneSpectrum (𝓞 K) | P.asIdeal.inertiaDeg ℤ = 1}, add_sub_cancel_left,
    setOf_inertiaDeg_eq_one_eq_compl, compl_compl, NumberField.Set.primeIdealZetaSum_def]

end Aux.ch7

/-- **`T43`** (first estimate) — Marcus, Theorem 43 (p. 132).
As real `s → 1⁺`, `∑_P ‖P‖^{-s}` over all nonzero primes `P` of `𝓞 K` differs by a bounded amount
from `∑ p^{-s}` over the primes `P` with residue degree `f(P|p) = 1`, `p = ‖P ∩ ℤ‖`. -/
theorem T43.a :
    (fun s : ℝ ↦ (∑' P : HeightOneSpectrum (𝓞 K), (Ideal.absNorm P.asIdeal : ℝ) ^ (-s)) -
        ∑' P : {P : HeightOneSpectrum (𝓞 K) // P.asIdeal.inertiaDeg ℤ = 1},
          (Ideal.absNorm (Ideal.under ℤ P.1.asIdeal) : ℝ) ^ (-s)) =O[𝓝[>] 1]
      fun _ ↦ (1 : ℝ) := by
  refine IsBigO.of_bound (2 * Module.finrank ℚ K) ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  rw [tsum_sub_tsum_inertiaDeg_eq_one K hs, norm_one, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (NumberField.Set.primeIdealZetaSum_nonneg _ _)]
  exact TauCeti.primeIdealZetaSum_higherDegreePrimes_le hs.le

/-- **`T43`** (second estimate) — Marcus, Theorem 43 (p. 132).
As real `s → 1⁺`, `∑_P ‖P‖^{-s}` over all nonzero primes of `𝓞 K` is `log (1/(s-1)) + O(1)`. -/
theorem T43.b :
    (fun s : ℝ ↦ (∑' P : HeightOneSpectrum (𝓞 K), (Ideal.absNorm P.asIdeal : ℝ) ^ (-s)) -
        Real.log (1 / (s - 1))) =O[𝓝[>] 1] fun _ ↦ (1 : ℝ) := by
  have e : ∀ s : ℝ, (∑' P : HeightOneSpectrum (𝓞 K), (Ideal.absNorm P.asIdeal : ℝ) ^ (-s)) =
      (Set.univ : Set (HeightOneSpectrum (𝓞 K))).primeIdealZetaSum s := fun s ↦ by
    rw [NumberField.Set.primeIdealZetaSum_def]
    exact ((Equiv.Set.univ _).tsum_eq
      (fun P : HeightOneSpectrum (𝓞 K) ↦ (Ideal.absNorm P.asIdeal : ℝ) ^ (-s))).symm
  simp_rw [e]
  exact TauCeti.primeIdealZetaSum_univ_sub_log_one_div_sub_one_isBigO

/-- **`T43`** (the two estimates combined) — Marcus, Theorem 43 (p. 132).
As real `s → 1⁺`, `∑ p^{-s}` over the primes `P` of residue degree one (`p = ‖P ∩ ℤ‖`) is
`log (1/(s-1)) + O(1)`. -/
theorem T43.c :
    (fun s : ℝ ↦ (∑' P : {P : HeightOneSpectrum (𝓞 K) // P.asIdeal.inertiaDeg ℤ = 1},
          (Ideal.absNorm (Ideal.under ℤ P.1.asIdeal) : ℝ) ^ (-s)) -
        Real.log (1 / (s - 1))) =O[𝓝[>] 1] fun _ ↦ (1 : ℝ) := by
  refine ((T43.b K).sub (T43.a K)).congr_left fun s ↦ ?_
  ring

end Marcus
