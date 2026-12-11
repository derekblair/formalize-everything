import Mathlib
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.Splitting
import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.NumberTheory.NumberField.Quadratic.Splitting
import TauCeti.NumberTheory.RamificationInertia.Tower

/-!
# Primes of the form `x² + n y²` (Marcus, Chapter 8, Exercises 8.19–8.21)

For squarefree `n > 0` with `n ≢ 3 (mod 4)` the ring of integers of `K = ℚ(√-n)` is `ℤ[√-n]`
(TauCeti's model `QuadraticAlgebra ℚ (-n) 0` and `QuadraticAlgebra.ringOfIntegersEquiv`). An odd
prime `p ∤ n` is `x² + n y²` exactly when `p` splits completely in the Hilbert class field
`H = H(K)`, read (as in `Marcus.T26.C`) as "there are `[H : ℚ]` primes of `𝓞 H` above `p`".

The proof counts the primes of `H` above `p` fibrewise over the primes of `K` above `p`: there are
at most two of the latter and at most `[H : K]` primes in each fibre, so the count is
`[H : ℚ] = 2 [H : K]` exactly when `p` splits in `K` and both primes above it split completely in
`H/K`, which by TauCeti's splitting criterion (`Marcus.C8.F1`, part 4) means they are principal.
A principal prime `(x + y√-n)` of norm `p` gives `p = x² + n y²`, and conversely. No Galois
property of `H/ℚ` is used.
-/

open NumberField TauCeti.ClassFieldTheory

namespace Marcus

namespace Aux.ch8_x58

open Ideal

/-- Primes over `p` in a tower `R → S → T` are counted fibrewise over the primes of `S`. -/
theorem ncard_primesOver_eq_sum {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    (p : Ideal R) (hS : (p.primesOver S).Finite) (hT : (p.primesOver T).Finite) :
    (p.primesOver T).ncard = ∑ P ∈ hS.toFinset, (P.primesOver T).ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card _ hT,
    Finset.card_eq_sum_card_fiberwise (f := fun Q : Ideal T ↦ Q.under S) (t := hS.toFinset)]
  · refine Finset.sum_congr rfl fun P hP ↦ ?_
    rw [Set.Finite.mem_toFinset] at hP
    obtain ⟨hPp, hPl⟩ := hP
    rw [← Set.ncard_coe_finset]
    congr 1
    ext Q
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hQ, -⟩, rfl⟩
      exact ⟨hQ, ⟨rfl⟩⟩
    · rintro ⟨hQ, hQl⟩
      have : Q.LiesOver p := LiesOver.trans Q P p
      exact ⟨⟨hQ, this⟩, hQl.over.symm⟩
  · intro Q hQ
    simp only [Finset.mem_coe, Set.Finite.mem_toFinset] at hQ ⊢
    obtain ⟨hQp, hQl⟩ := hQ
    refine ⟨IsPrime.under S Q, ⟨?_⟩⟩
    rw [under_under]
    exact hQl.over

/-- A sum of at most two terms, each at most `d > 0`, equals `2d` iff there are exactly two
terms and each equals `d`. -/
theorem sum_eq_two_mul_iff {ι : Type*} (s : Finset ι) (f : ι → ℕ) (d : ℕ) (hd : 0 < d)
    (hs : s.card ≤ 2) (hf : ∀ i ∈ s, f i ≤ d) :
    ∑ i ∈ s, f i = 2 * d ↔ s.card = 2 ∧ ∀ i ∈ s, f i = d := by
  constructor
  · intro h
    have hle : ∑ i ∈ s, f i ≤ s.card * d := by
      simpa using Finset.sum_le_sum hf
    have h2 : s.card = 2 := by
      by_contra hne
      have : s.card ≤ 1 := by omega
      have : s.card * d ≤ d := by nlinarith
      omega
    refine ⟨h2, fun i hi ↦ le_antisymm (hf i hi) ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    have : ∑ j ∈ s, f j < ∑ j ∈ s, d :=
      Finset.sum_lt_sum hf ⟨i, hi, hlt⟩
    simp [h2] at this
    omega
  · rintro ⟨h2, h⟩
    rw [Finset.sum_congr rfl h, Finset.sum_const, h2, smul_eq_mul]


section Quadratic

open Ideal QuadraticAlgebra

/-- The model `ℚ(√-n) = QuadraticAlgebra ℚ (-n) 0`. -/
abbrev Kq (n : ℕ) : Type := QuadraticAlgebra ℚ (((-(n : ℤ)) : ℤ) : ℚ) 0

variable {n : ℕ} [NeZero n]

/-- The rational primes of `ℚ(√-n)` above `p`, as a finite set. -/
theorem primesOver_finite (p : ℕ) :
    ((span {(p : ℤ)}).primesOver (𝓞 (Kq n))).Finite :=
  Algebra.QuasiFinite.finite_primesOver _

variable (hsf : Squarefree (-(n : ℤ))) (hd4 : (-(n : ℤ)) % 4 ≠ 1)

include hsf hd4 in
/-- The norm form of `ℤ[√-n]`: `N(x + y√-n) = x² + n y²`. -/
theorem norm_symm (z : QuadraticAlgebra ℤ (-(n : ℤ)) 0) :
    Algebra.norm ℤ ((ringOfIntegersEquiv hsf hd4).symm z) = z.re ^ 2 + n * z.im ^ 2 := by
  rw [norm_ringOfIntegersEquiv_symm]
  ring

/-- Elements of a prime over `p`: it contains `p`, is nonzero and maximal. -/
theorem natCast_mem_of_mem_primesOver {p : ℕ} [hp : Fact p.Prime]
    {Q : Ideal (𝓞 (Kq n))}
    (hQ : Q ∈ (span {(p : ℤ)}).primesOver (𝓞 (Kq n))) :
    (p : 𝓞 (Kq n)) ∈ Q ∧ Q ≠ ⊥ ∧ Q.IsMaximal := by
  obtain ⟨hQp, hQl⟩ := hQ
  have hmem : (p : ℤ) ∈ Q.under ℤ := hQl.over ▸ mem_span_singleton_self _
  have hpQ : (p : 𝓞 (Kq n)) ∈ Q := by
    have := mem_comap.mp hmem
    rwa [eq_intCast, Int.cast_natCast] at this
  have hbot : Q ≠ ⊥ := by
    rintro rfl
    have : (p : 𝓞 (Kq n)) = 0 := mem_bot.mp hpQ
    exact hp.out.ne_zero (by exact_mod_cast this)
  exact ⟨hpQ, hbot, hQp.isMaximal hbot⟩

include hsf hd4 in
/-- If `p` splits in `ℚ(√-n)` into two principal primes, then `p = x² + n y²`. -/
theorem rep_of_split (p : ℕ) [hp : Fact p.Prime]
    (hT : ((span {(p : ℤ)}).primesOver (𝓞 (Kq n))).ncard
      = 2)
    (hprin : ∀ P ∈ (span {(p : ℤ)}).primesOver (𝓞 (Kq n)),
      ∃ α, P = span {α}) :
    ∃ x y : ℤ, (p : ℤ) = x ^ 2 + n * y ^ 2 := by
  obtain ⟨P, P', hne, hPP⟩ := Set.ncard_eq_two.mp hT
  have hP : P ∈ (span {(p : ℤ)}).primesOver (𝓞 (Kq n)) :=
    hPP ▸ Set.mem_insert _ _
  have hP' : P' ∈ (span {(p : ℤ)}).primesOver
      (𝓞 (Kq n)) := by rw [hPP]; exact Set.mem_insert_of_mem _ rfl
  obtain ⟨hpP, hPb, hPm⟩ := natCast_mem_of_mem_primesOver hP
  obtain ⟨hpP', hPb', hPm'⟩ := natCast_mem_of_mem_primesOver hP'
  have hcop : IsCoprime P P' := isCoprime_iff_sup_eq.mpr (IsMaximal.coprime_of_ne hPm hPm' hne)
  have hdvd : P * P' ∣ span {(p : 𝓞 (Kq n))} :=
    hcop.mul_dvd (dvd_iff_le.mpr ((span_singleton_le_iff_mem _).mpr hpP))
      (dvd_iff_le.mpr ((span_singleton_le_iff_mem _).mpr hpP'))
  have hnp : absNorm (span {(p : 𝓞 (Kq n))}) = p ^ 2 := by
    rw [absNorm_span_singleton]
    have : (p : 𝓞 (Kq n)) =
        algebraMap ℤ _ (p : ℤ) := by rw [eq_intCast, Int.cast_natCast]
    rw [this, Algebra.norm_algebraMap, RingOfIntegers.rank, QuadraticAlgebra.finrank_eq_two]
    simp
  have habs := map_dvd absNorm hdvd
  rw [map_mul, hnp] at habs
  have h1 : absNorm P ≠ 1 := fun h ↦ hPm.ne_top (absNorm_eq_one_iff.mp h)
  have h1' : absNorm P' ≠ 1 := fun h ↦ hPm'.ne_top (absNorm_eq_one_iff.mp h)
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp.out).mp (dvd_of_mul_right_dvd habs)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp.out).mp (dvd_of_mul_left_dvd habs)
  rw [hi, hj, ← pow_add, Nat.pow_dvd_pow_iff_le_right hp.out.one_lt] at habs
  have hi0 : i ≠ 0 := by rintro rfl; exact h1 (by rw [hi, pow_zero])
  have hj0 : j ≠ 0 := by rintro rfl; exact h1' (by rw [hj, pow_zero])
  have hNP : absNorm P = p := by rw [hi, show i = 1 by omega, pow_one]
  obtain ⟨α, rfl⟩ := hprin P hP
  set z := ringOfIntegersEquiv hsf hd4 α with hz
  have hα : α = (ringOfIntegersEquiv hsf hd4).symm z := by rw [hz, AlgEquiv.symm_apply_apply]
  rw [absNorm_span_singleton, hα, norm_symm hsf hd4] at hNP
  refine ⟨z.re, z.im, ?_⟩
  have hnn : 0 ≤ z.re ^ 2 + n * z.im ^ 2 := by positivity
  rw [← hNP, Int.natCast_natAbs, abs_of_nonneg hnn]

/-- An element of norm `p` dividing `p` generates a prime of `ℚ(√-n)` above `p`. -/
theorem span_mem_primesOver {p : ℕ} [hp : Fact p.Prime] {γ : 𝓞 (Kq n)}
    (hN : Algebra.norm ℤ γ = p) (hpγ : (p : 𝓞 (Kq n)) ∈ span {γ}) :
    span {γ} ∈ (span {(p : ℤ)}).primesOver (𝓞 (Kq n)) := by
  have habs : absNorm (span {γ}) = p := by
    rw [absNorm_span_singleton, hN, Int.natAbs_natCast]
  have hprime : (span {γ}).IsPrime :=
    isPrime_of_irreducible_absNorm (habs ▸ hp.out.prime.irreducible)
  refine ⟨hprime, ⟨?_⟩⟩
  have hmax : (span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp.out).irreducible
  refine hmax.eq_of_le (IsPrime.under ℤ (span {γ})).ne_top ?_
  rw [span_singleton_le_iff_mem, mem_comap, eq_intCast, Int.cast_natCast]
  exact hpγ

include hsf hd4 in
/-- If `p = x² + n y²` with `p` an odd prime not dividing `n`, then `p` splits in `ℚ(√-n)` into
two principal primes. -/
theorem split_of_rep (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hpn : ¬ (p : ℤ) ∣ n)
    (hrep : ∃ x y : ℤ, (p : ℤ) = x ^ 2 + n * y ^ 2) :
    ((span {(p : ℤ)}).primesOver (𝓞 (Kq n))).ncard = 2 ∧
      ∀ P ∈ (span {(p : ℤ)}).primesOver (𝓞 (Kq n)), ∃ α, P = span {α} := by
  obtain ⟨x, y, hxy⟩ := hrep
  set e := ringOfIntegersEquiv hsf hd4
  let α : 𝓞 (Kq n) := e.symm ⟨x, y⟩
  let β : 𝓞 (Kq n) := e.symm ⟨x, -y⟩
  have hα : Algebra.norm ℤ α = p := by rw [norm_symm hsf hd4, hxy]
  have hβ : Algebra.norm ℤ β = p := by rw [norm_symm hsf hd4, hxy]; ring
  have hαβ : α * β = (p : 𝓞 (Kq n)) := by
    apply e.injective
    rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, map_natCast]
    ext
    · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_natCast]
      rw [show ((p : ℕ) : ℤ) = x ^ 2 + n * y ^ 2 from hxy]
      ring
    · simp
      ring
  have hpα : (p : 𝓞 (Kq n)) ∈ span {α} := by
    rw [← hαβ]; exact mul_mem_right _ _ (mem_span_singleton_self _)
  have hpβ : (p : 𝓞 (Kq n)) ∈ span {β} := by
    rw [← hαβ]; exact mul_mem_left _ _ (mem_span_singleton_self _)
  have hPα := span_mem_primesOver hα hpα
  have hPβ := span_mem_primesOver hβ hpβ
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hp4 : ¬ (p : ℤ) ∣ 4 := by
    intro h
    have : (p : ℤ) ∣ 2 := hpZ.dvd_of_dvd_pow (n := 2) (by norm_num [h])
    have := Int.le_of_dvd (by norm_num) this
    have := hp.out.two_le
    omega
  have hne : span {α} ≠ span {β} := by
    intro heq
    have hdβ : α ∣ β := mem_span_singleton.mp (heq ▸ mem_span_singleton_self β)
    have hsum : α + β = e.symm ⟨2 * x, 0⟩ := by
      apply e.injective
      rw [map_add]
      simp only [α, β, AlgEquiv.apply_symm_apply]
      ext <;> simp
      ring
    have hdif : α - β = e.symm ⟨0, 2 * y⟩ := by
      apply e.injective
      rw [map_sub]
      simp only [α, β, AlgEquiv.apply_symm_apply]
      ext <;> simp
      ring
    have h1 := map_dvd (Algebra.norm ℤ) (dvd_add (dvd_refl α) hdβ)
    have h2 := map_dvd (Algebra.norm ℤ) (dvd_sub (dvd_refl α) hdβ)
    rw [hα, hsum, norm_symm hsf hd4] at h1
    rw [hα, hdif, norm_symm hsf hd4] at h2
    have hx : (p : ℤ) ∣ x := by
      have : (p : ℤ) ∣ 4 * x ^ 2 := by convert h1 using 1; ring
      rcases hpZ.dvd_or_dvd this with h | h
      · exact absurd h hp4
      · exact hpZ.dvd_of_dvd_pow h
    have hy : (p : ℤ) ∣ y := by
      have : (p : ℤ) ∣ 4 * n * y ^ 2 := by convert h2 using 1; ring
      rcases hpZ.dvd_or_dvd this with h | h
      · rcases hpZ.dvd_or_dvd h with h | h
        · exact absurd h hp4
        · exact absurd h hpn
      · exact hpZ.dvd_of_dvd_pow h
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    have hp1 : (p : ℤ) * 1 = p * (p * (a ^ 2 + n * b ^ 2)) := by rw [mul_one]; nth_rw 1 [hxy]; ring
    have := mul_left_cancel₀ hpZ.ne_zero hp1
    have hu : IsUnit (p : ℤ) := isUnit_of_dvd_one ⟨_, this⟩
    exact hpZ.not_isUnit hu
  have hfin := primesOver_finite (n := n) p
  have hle : ((span {(p : ℤ)}).primesOver (𝓞 (Kq n))).ncard ≤ 2 := by
    have h2 : Module.finrank ℚ (Kq n) = 2 :=
      QuadraticAlgebra.finrank_eq_two (((-(n : ℤ)) : ℤ) : ℚ) 0
    rcases NumberField.ncard_primesOver_eq_one_or_eq_two (K := Kq n) h2 p with h | h <;> omega
  have hsub : ({span {α}, span {β}} : Set (Ideal (𝓞 (Kq n)))) ⊆
      (span {(p : ℤ)}).primesOver (𝓞 (Kq n)) := by
    rintro Q (rfl | rfl)
    exacts [hPα, hPβ]
  have heq := Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_pair hne]; exact hle) hfin
  refine ⟨by rw [← heq, Set.ncard_pair hne], fun P hP ↦ ?_⟩
  rw [← heq] at hP
  rcases hP with rfl | rfl
  exacts [⟨α, rfl⟩, ⟨β, rfl⟩]

end Quadratic

end Aux.ch8_x58

open Aux.ch8_x58 in
/-- **`X58`** — Marcus, Exercises 8.19–8.21 (p. 174): primes of the form `x² + n y²`.
For squarefree `n > 0` with `n ≢ 3 (mod 4)` and an odd prime `p ∤ n`, `p = x² + n y²` for some
integers `x, y` exactly when `p` splits completely in the Hilbert class field `H` of `ℚ(√-n)`, i.e.
there are `[H : ℚ]` primes of `𝓞 H` above `p`. -/
theorem X58 (n : ℕ) [NeZero n] (hsf : Squarefree n) (h3 : n % 4 ≠ 3) (p : ℕ) [hp : Fact p.Prime]
    (hp2 : p ≠ 2) (hpn : ¬ p ∣ n) :
    (∃ x y : ℤ, (p : ℤ) = x ^ 2 + n * y ^ 2) ↔
      ((Ideal.span {(p : ℤ)}).primesOver
          (𝓞 (hilbertClassField (QuadraticAlgebra ℚ (((-(n : ℤ)) : ℤ) : ℚ) 0)))).ncard =
        Module.finrank ℚ (hilbertClassField (QuadraticAlgebra ℚ (((-(n : ℤ)) : ℤ) : ℚ) 0)) := by
  have hsf' : Squarefree (-(n : ℤ)) := (Int.squarefree_natCast.mpr hsf).neg
  have hd4 : (-(n : ℤ)) % 4 ≠ 1 := by omega
  have hpn' : ¬ (p : ℤ) ∣ n := by exact_mod_cast hpn
  show _ ↔ ((Ideal.span {(p : ℤ)}).primesOver (𝓞 (hilbertClassField (Kq n)))).ncard =
    Module.finrank ℚ (hilbertClassField (Kq n))
  -- `d = [H : K]` for the Hilbert class field `H` of `K = ℚ(√-n)`.
  have hd : 0 < Module.finrank (Kq n) (hilbertClassField (Kq n)) := Module.finrank_pos
  have hfin : Module.finrank ℚ (hilbertClassField (Kq n)) =
      2 * Module.finrank (Kq n) (hilbertClassField (Kq n)) := by
    rw [← Module.finrank_mul_finrank ℚ (Kq n) (hilbertClassField (Kq n)),
      show Module.finrank ℚ (Kq n) = 2 from
        QuadraticAlgebra.finrank_eq_two (((-(n : ℤ)) : ℤ) : ℚ) 0]
  have hS := primesOver_finite (n := n) p
  have hT : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 (hilbertClassField (Kq n)))).Finite :=
    Algebra.QuasiFinite.finite_primesOver _
  have hcard : hS.toFinset.card ≤ 2 := by
    rw [← Set.ncard_eq_toFinset_card _ hS]
    rcases NumberField.ncard_primesOver_eq_one_or_eq_two (K := Kq n)
      (QuadraticAlgebra.finrank_eq_two (((-(n : ℤ)) : ℤ) : ℚ) 0) p with h | h <;> omega
  have hle : ∀ P ∈ hS.toFinset, (P.primesOver (𝓞 (hilbertClassField (Kq n)))).ncard ≤
      Module.finrank (Kq n) (hilbertClassField (Kq n)) := fun P _ ↦ by
    simpa only [IsFractionRing.finrank_eq (𝓞 (Kq n)) (Kq n) (𝓞 (hilbertClassField (Kq n)))
      (hilbertClassField (Kq n))] using
      TauCeti.RamificationInertia.ncard_primesOver_le_finrank
        (S := 𝓞 (hilbertClassField (Kq n))) P
  -- Count the primes of `H` over `p` fibrewise over the (one or two) primes of `K` over `p`.
  rw [ncard_primesOver_eq_sum _ hS hT, hfin, sum_eq_two_mul_iff _ _ _ hd hcard hle,
    ← Set.ncard_eq_toFinset_card _ hS]
  have hiff : (∀ P ∈ hS.toFinset, (P.primesOver (𝓞 (hilbertClassField (Kq n)))).ncard =
        Module.finrank (Kq n) (hilbertClassField (Kq n))) ↔
      ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 (Kq n)), ∃ α, P = Ideal.span {α} := by
    refine forall_congr' fun P ↦ ?_
    rw [Set.Finite.mem_toFinset]
    refine ⟨fun h hP ↦ ?_, fun h hP ↦ ?_⟩
    · have : P.IsPrime := hP.1
      exact (ncard_primesOver_hilbertClassField_eq_finrank_iff (Kq n) P
        (natCast_mem_of_mem_primesOver hP).2.1).mp (h hP)
    · have : P.IsPrime := hP.1
      exact (ncard_primesOver_hilbertClassField_eq_finrank_iff (Kq n) P
        (natCast_mem_of_mem_primesOver hP).2.1).mpr (h hP)
  rw [hiff]
  exact ⟨split_of_rep hsf' hd4 p hp2 hpn', fun h ↦ rep_of_split hsf' hd4 p h.1 h.2⟩

end Marcus
