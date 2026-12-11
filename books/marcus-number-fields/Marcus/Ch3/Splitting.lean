import Mathlib
import TauCeti.NumberTheory.NumberField.Quadratic.PrimeDecomposition
import TauCeti.NumberTheory.NumberField.Cyclotomic.Splitting
import TauCeti.Data.Nat.Totient
import TauCeti.RingTheory.DedekindDomain.KummerDedekind

/-!
# Marcus, Chapter 3: splitting of primes (Theorems 25–27)

* Theorem 25: the decomposition of a rational prime in a quadratic field `ℚ(√d)`. The field is
  TauCeti's model `QuadraticAlgebra ℚ d 0` (`ℚ ⊕ ℚ ω`, `ω² = d`), and `√d ∈ 𝓞 K` is any
  algebraic integer `s` with `s = ω` in `K`.
* Theorem 26 and its corollary: the decomposition of a rational prime in a cyclotomic field.
* Theorem 27: the Kummer–Dedekind factorization theorem.

Conventions (CONVENTIONS.md, G1–G7): number rings are `𝓞 K`; the primes above a rational prime
`p` are indexed by `IsDedekindDomain.primesOverFinset (span {p}) (𝓞 K)`, the finite set of prime
factors of `p 𝓞 K`, which is the set `Ideal.primesOver` of all primes of `𝓞 K` over `p`.
-/

open NumberField Polynomial

namespace Marcus

/-! ### Theorem 25: quadratic fields -/

section Quadratic

open QuadraticAlgebra

namespace Aux.ch3b

variable {d : ℤ} [Fact (¬ IsSquare d)]

/-- Two ideals `(p, x)` and `(p, y)` agree when each second generator lies in the other ideal. -/
theorem span_pair_eq_span_pair {S : Type*} [CommRing S] {p x y : S}
    (hx : x ∈ Ideal.span {p, y}) (hy : y ∈ Ideal.span {p, x}) :
    Ideal.span {p, x} = Ideal.span {p, y} := by
  apply le_antisymm <;> rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  · exact ⟨Ideal.subset_span (Set.mem_insert _ _), hx⟩
  · exact ⟨Ideal.subset_span (Set.mem_insert _ _), hy⟩

/-- `(p, x) = (p, -x)`. -/
theorem span_pair_neg {S : Type*} [CommRing S] (p x : S) :
    Ideal.span {p, -x} = Ideal.span {p, x} :=
  span_pair_eq_span_pair (Ideal.mem_span_pair.mpr ⟨0, -1, by ring⟩)
    (Ideal.mem_span_pair.mpr ⟨0, -1, by ring⟩)

/-- If `x y ∈ (p)` and `a p + b (x + y) = 1`, then `(p, x) (p, y) = (p)`. -/
theorem span_pair_mul_span_pair_eq {S : Type*} [CommRing S] {p x y a b t : S}
    (hxy : x * y = p * t) (h1 : a * p + b * (x + y) = 1) :
    Ideal.span {p, x} * Ideal.span {p, y} = Ideal.span {p} := by
  apply le_antisymm
  · rw [Ideal.mul_le]
    intro r hr r' hr'
    obtain ⟨α, β, rfl⟩ := Ideal.mem_span_pair.mp hr
    obtain ⟨γ, δ, rfl⟩ := Ideal.mem_span_pair.mp hr'
    refine Ideal.mem_span_singleton'.mpr ⟨α * γ * p + α * δ * y + β * γ * x + β * δ * t, ?_⟩
    linear_combination (-(β * δ)) * hxy
  · rw [Ideal.span_singleton_le_iff_mem]
    have hp : p ∈ Ideal.span {p, x} := Ideal.subset_span (Set.mem_insert _ _)
    have hx : x ∈ Ideal.span {p, x} := Ideal.subset_span (by simp)
    have hp' : p ∈ Ideal.span {p, y} := Ideal.subset_span (Set.mem_insert _ _)
    have hy : y ∈ Ideal.span {p, y} := Ideal.subset_span (by simp)
    have hmem : a * (p * p) + b * (x * p) + b * (p * y) ∈
        Ideal.span {p, x} * Ideal.span {p, y} :=
      Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hp hp'))
        (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hx hp')))
        (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hp hy))
    have : a * (p * p) + b * (x * p) + b * (p * y) = p := by linear_combination p * h1
    rwa [this] at hmem

/-- If `(p, x) = (p, y)` and `a p + b (x + y) = 1`, then `(p, x)` is the unit ideal. -/
theorem span_pair_eq_top_of_eq {S : Type*} [CommRing S] {p x y a b : S}
    (h1 : a * p + b * (x + y) = 1) (h : Ideal.span {p, x} = Ideal.span {p, y}) :
    Ideal.span {p, x} = ⊤ := by
  rw [Ideal.eq_top_iff_one, ← h1]
  have hp : p ∈ Ideal.span {p, x} := Ideal.subset_span (Set.mem_insert _ _)
  have hx : x ∈ Ideal.span {p, x} := Ideal.subset_span (by simp)
  have hy : y ∈ Ideal.span {p, x} := h ▸ Ideal.subset_span (by simp)
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hp) (Ideal.mul_mem_left _ _ (Ideal.add_mem _ hx hy))

/-- With `2 η = 1 + s` and `P = 2m + 1`: `(P, c + s) = (P, η - (1 - c)(m + 1))`. -/
theorem span_pair_add_eq_span_pair_sub {S : Type*} [CommRing S] (P s η : S) (c m : ℤ)
    (hP : P = 2 * (m : S) + 1) (h2 : 2 * η = 1 + s) :
    Ideal.span {P, (c : S) + s} =
      Ideal.span {P, η - (((1 - c) * (m + 1) : ℤ) : S)} := by
  apply span_pair_eq_span_pair
  · exact Ideal.mem_span_pair.mpr ⟨((1 - c : ℤ) : S), 2, by
      push_cast; linear_combination h2 + (1 - c : S) * hP⟩
  · refine Ideal.mem_span_pair.mpr
      ⟨η - (((1 - c) * (m + 1) : ℤ) : S) + (m : S) * (1 - c), -(m : S), ?_⟩
    push_cast
    linear_combination (m : S) * h2 + (η - (1 - c) * (m + 1) + m * (1 - c)) * hP

omit [Fact (¬ IsSquare d)] in
/-- For odd `p = 2m + 1` with `c² ≡ d (mod p)` and `d ≡ 1 (mod 4)`, the integer
`r = (1 - c)(m + 1)` is a root of `X² - X - (d - 1)/4` modulo `p`. -/
theorem dvd_sq_sub_sub_of_mod_four_eq_one {p m c : ℤ} (hpm : p = 2 * m + 1)
    (hc : p ∣ c ^ 2 - d) (hd4 : d % 4 = 1) :
    p ∣ ((1 - c) * (m + 1)) ^ 2 - (1 - c) * (m + 1) - (d - 1) / 4 := by
  obtain ⟨t, ht⟩ := hc
  have hq : d = 4 * ((d - 1) / 4) + 1 := by omega
  have h4 : p ∣ (((1 - c) * (m + 1)) ^ 2 - (1 - c) * (m + 1) - (d - 1) / 4) * 4 :=
    ⟨(1 - c) ^ 2 * p - 2 * c * (1 - c) + t, by
      rw [hpm] at ht ⊢; linear_combination ht + hq⟩
  have hcop : IsCoprime p 4 := ⟨p, -(m ^ 2 + m), by rw [hpm]; ring⟩
  exact hcop.dvd_of_dvd_mul_right h4

/-- The ring of integers of the model `ℚ(√d)` is free of rank two over `ℤ`. -/
theorem finrank_int_ringOfIntegers :
    Module.finrank ℤ (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) = 2 := by
  rw [RingOfIntegers.rank, QuadraticAlgebra.finrank_eq_two]

/-- In `𝓞 ℚ(√d)`, an ideal whose square is `(p)` for a prime `p` is maximal. -/
theorem isMaximal_of_sq_eq_span_natCast {p : ℕ} (hp : p.Prime)
    {J : Ideal (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))}
    (hJ : J ^ 2 = Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))}) : J.IsMaximal := by
  have h := congrArg Ideal.absNorm hJ
  rw [map_pow, Ideal.absNorm_span_natCast, finrank_int_ringOfIntegers] at h
  have hJp : Ideal.absNorm J = p := Nat.pow_left_injective two_ne_zero h
  have hprime : J.IsPrime := Ideal.isPrime_of_irreducible_absNorm (hJp ▸ hp)
  have hJ0 : J ≠ ⊥ := by
    rintro rfl
    rw [Ideal.absNorm_bot] at hJp
    exact hp.ne_zero hJp.symm
  exact hprime.isMaximal hJ0

/-- The element `s ∈ 𝓞 K` with `s = ω` in `K` is TauCeti's `integralSqrt`. -/
theorem eq_integralSqrt {s : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)}
    (hs : (s : QuadraticAlgebra ℚ (d : ℚ) 0) = ω) :
    s = integralSqrt (omega_sq_eq_algebraMap_int (d := d)) :=
  RingOfIntegers.coe_injective (by rw [algebraMap_integralSqrt]; exact hs)

/-- TauCeti's `halfGen` is `(1 + ω) / 2` in `K`. -/
theorem algebraMap_halfGen (hd4 : d % 4 = 1) :
    algebraMap (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) (QuadraticAlgebra ℚ (d : ℚ) 0)
      (halfGen (minpoly_integralSqrt_omega (d := d)) hd4) = (1 + ω) / 2 := by
  rw [← RingOfIntegers.coe_eq_algebraMap, coe_halfGen, RingOfIntegers.coe_eq_algebraMap,
    algebraMap_integralSqrt]

end Aux.ch3b

variable (m : ℤ) [Fact (¬ IsSquare m)]

/-- **`T25.a`** — Marcus, Theorem 25 (p. 51); cases (a)(1) and (b)(1) with `m ≡ 2 (mod 4)`.
In `K = ℚ(√m)` (`m` squarefree, not a square), for every prime `p ∣ m` (including `p = 2`):
`p 𝓞 K = (p, √m)²`, and `(p, √m)` is a maximal ideal. -/
theorem T25.a (hsf : Squarefree m) (s : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0))
    (hs : (s : QuadraticAlgebra ℚ (m : ℚ) 0) = ω) (p : ℕ) [hp : Fact p.Prime]
    (hpd : (p : ℤ) ∣ m) :
    Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0))} =
        Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0)), s} ^ 2 ∧
      (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0)), s}).IsMaximal := by
  have hsq : Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0)), s} ^ 2 =
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0))} := by
    rw [Aux.ch3b.eq_integralSqrt hs]
    refine span_natCast_integralSqrt_sq_eq_span_natCast (fun h2 => ?_) hpd
    have hu := hsf (p : ℤ) (by rw [← sq]; exact h2)
    rw [Int.isUnit_iff] at hu
    have := hp.out.one_lt
    omega
  exact ⟨hsq.symm, Aux.ch3b.isMaximal_of_sq_eq_span_natCast hp.out hsq⟩

/-- **`T25.b`** — Marcus, Theorem 25 (p. 51); case (b)(1) with `m ≡ 3 (mod 4)`.
If `m ≡ 3 (mod 4)`, then `2 𝓞 K = (2, 1 + √m)²` and `(2, 1 + √m)` is a maximal ideal. -/
theorem T25.b (hsf : Squarefree m) (s : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0))
    (hs : (s : QuadraticAlgebra ℚ (m : ℚ) 0) = ω) (hd : m % 4 = 3) :
    Ideal.span {(2 : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0))} =
        Ideal.span {(2 : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0)), 1 + s} ^ 2 ∧
      (Ideal.span {(2 : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0)), 1 + s}).IsMaximal := by
  have hsq : Ideal.span {(2 : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0)), 1 + s} ^ 2 =
      Ideal.span {(2 : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0))} := by
    rw [← span_two_integralSqrt_sub_one_sq_eq_span_two hsf hd, Aux.ch3b.eq_integralSqrt hs]
    congr 1
    exact Aux.ch3b.span_pair_eq_span_pair (Ideal.mem_span_pair.mpr ⟨1, 1, by ring⟩)
      (Ideal.mem_span_pair.mpr ⟨-1, 1, by ring⟩)
  refine ⟨hsq.symm, Aux.ch3b.isMaximal_of_sq_eq_span_natCast Nat.prime_two ?_⟩
  rw [hsq]
  norm_num

/-- **`T25.c`** — Marcus, Theorem 25 (p. 51); case (b)(2).
If `m ≡ 1 (mod 8)`, then `2 𝓞 K = (2, (1 + √m)/2) (2, (1 - √m)/2)`, a product of two distinct
maximal ideals. -/
theorem T25.c (hsf : Squarefree m) (t t' : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0))
    (ht : (t : QuadraticAlgebra ℚ (m : ℚ) 0) = (1 + ω) / 2)
    (ht' : (t' : QuadraticAlgebra ℚ (m : ℚ) 0) = (1 - ω) / 2) (hd : m % 8 = 1) :
    Ideal.span {(2 : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0))} =
        Ideal.span {(2 : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0)), t} *
          Ideal.span {(2 : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0)), t'} ∧
      (Ideal.span {(2 : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0)), t}).IsMaximal ∧
      (Ideal.span {(2 : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0)), t'}).IsMaximal ∧
      Ideal.span {(2 : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0)), t} ≠
        Ideal.span {(2 : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0)), t'} := by
  have hd4 : m % 4 = 1 := by omega
  obtain ⟨η, hη⟩ : ∃ η, η = halfGen (minpoly_integralSqrt_omega (d := m)) hd4 := ⟨_, rfl⟩
  have hηK := Aux.ch3b.algebraMap_halfGen hd4
  rw [← hη] at hηK
  have htη : t = η := RingOfIntegers.coe_injective (by rw [hηK]; exact ht)
  have ht'η : t' = 1 - η := RingOfIntegers.coe_injective (by
    rw [map_sub, map_one, hηK]
    refine ht'.trans ?_
    ring)
  have hr0 : ((2 : ℕ) : ℤ) ∣ 0 ^ 2 - 0 - (m - 1) / 4 := by
    push_cast
    exact ⟨-((m - 1) / 8), by omega⟩
  have hr1 : ((2 : ℕ) : ℤ) ∣ 1 ^ 2 - 1 - (m - 1) / 4 := by
    push_cast
    exact ⟨-((m - 1) / 8), by omega⟩
  have hmax1 := isMaximal_span_natCast_halfGen_sub hsf hd4 hr0
  have hmax2 := isMaximal_span_natCast_halfGen_sub hsf hd4 hr1
  have hprod := span_natCast_halfGen_sub_mul_span_natCast_halfGen_sub hsf hd4 hr0
  rw [← hη] at hmax1 hmax2 hprod
  have e2 : ((2 : ℕ) : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0)) = 2 := by norm_num
  have e10 : (((1 - 0 : ℤ)) : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0)) = 1 := by norm_num
  rw [e2, Int.cast_zero, sub_zero] at hmax1
  rw [e2, Int.cast_one] at hmax2
  rw [e2, Int.cast_zero, sub_zero, e10] at hprod
  have hJ2 : Ideal.span {(2 : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0)), t'} =
      Ideal.span {(2 : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0)), η - 1} := by
    rw [ht'η, ← Aux.ch3b.span_pair_neg, neg_sub]
  rw [htη, hJ2]
  refine ⟨hprod.symm, hmax1, hmax2, fun h => hmax1.ne_top ?_⟩
  refine Aux.ch3b.span_pair_eq_top_of_eq (a := η) (b := -1) ?_ h
  ring

/-- **`T25.d`** — Marcus, Theorem 25 (p. 51); case (b)(3).
If `m ≡ 5 (mod 8)`, then `2 𝓞 K` is a prime ideal. -/
theorem T25.d (hsf : Squarefree m) (hd : m % 8 = 5) :
    (Ideal.span {(2 : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0))}).IsPrime := by
  have hd4 : m % 4 = 1 := by omega
  have h := (isMaximal_span_natCast_iff_of_mod_four_eq_one (p := 2) hsf hd4).mpr fun r hr => by
    obtain ⟨k, hk⟩ := Int.even_mul_pred_self r
    have hk' : r ^ 2 - r = k + k := by rw [← hk]; ring
    push_cast at hr
    omega
  simpa using h.isPrime

/-- **`T25.e`** — Marcus, Theorem 25 (p. 51); case (a)(2).
For an odd prime `p ∤ m` with `m ≡ c² (mod p)` (so `(m/p) = 1`):
`p 𝓞 K = (p, c + √m) (p, c - √m)`, a product of two distinct maximal ideals. -/
theorem T25.e (hsf : Squarefree m) (s : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0))
    (hs : (s : QuadraticAlgebra ℚ (m : ℚ) 0) = ω) (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    (hpd : ¬ (p : ℤ) ∣ m) (c : ℤ) (hc : (p : ℤ) ∣ c ^ 2 - m) :
    Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0))} =
        Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0)), c + s} *
          Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0)), c - s} ∧
      (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0)), c + s}).IsMaximal ∧
      (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0)), c - s}).IsMaximal ∧
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0)), c + s} ≠
        Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0)), c - s} := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hs' := Aux.ch3b.eq_integralSqrt hs
  have hs2 : s ^ 2 = (m : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0)) := by
    rw [hs', integralSqrt_sq, algebraMap_int_eq, eq_intCast]
  -- `p` is coprime to `2c`
  have hndvd : ¬ (p : ℤ) ∣ 2 * c := by
    intro h
    rcases hpZ.dvd_or_dvd h with h2 | hcd
    · have h2' : p ∣ 2 := by exact_mod_cast h2
      have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h2'
      subst this
      exact (Nat.not_even_iff_odd.mpr hodd) even_two
    · exact hpd (by simpa using dvd_sub (dvd_pow hcd two_ne_zero) hc)
  obtain ⟨a, b, hab⟩ := (Irreducible.coprime_iff_not_dvd hpZ.irreducible).mpr hndvd
  have h1 : (a : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0)) * p + b * ((c + s) + (c - s)) = 1 := by
    have := congrArg (Int.cast : ℤ → 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0)) hab
    push_cast at this
    linear_combination this
  obtain ⟨t, ht⟩ := hc
  have hxy : ((c : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0)) + s) * (c - s) = p * t := by
    have := congrArg (Int.cast : ℤ → 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0)) ht
    push_cast at this
    linear_combination this - hs2
  have hc' : (p : ℤ) ∣ c ^ 2 - m := ⟨t, ht⟩
  -- maximality of both factors
  have hmax : (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0)), c + s}).IsMaximal ∧
      (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0)), c - s}).IsMaximal := by
    by_cases hd4 : m % 4 = 1
    · obtain ⟨k, hk⟩ := hodd
      obtain ⟨η, hη⟩ : ∃ η, η = halfGen (minpoly_integralSqrt_omega (d := m)) hd4 := ⟨_, rfl⟩
      have hηK := Aux.ch3b.algebraMap_halfGen hd4
      rw [← hη] at hηK
      have hsK : algebraMap (𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0)) (QuadraticAlgebra ℚ (m : ℚ) 0) s =
          ω := hs
      have h2η : 2 * η = 1 + s := RingOfIntegers.coe_injective (by
        rw [map_mul, map_add, map_one, map_ofNat, hηK, hsK]; ring)
      have hP : (p : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0)) = 2 * (k : ℤ) + 1 := by
        rw [hk]; push_cast; ring
      have hpm : (p : ℤ) = 2 * (k : ℤ) + 1 := by rw [hk]; push_cast; ring
      have hneg : (c : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0)) - s = -(((-c : ℤ) : 𝓞 _) + s) := by
        push_cast; ring
      rw [hneg, Aux.ch3b.span_pair_neg,
        Aux.ch3b.span_pair_add_eq_span_pair_sub _ s η c k hP h2η,
        Aux.ch3b.span_pair_add_eq_span_pair_sub _ s η (-c) k hP h2η]
      subst hη
      exact ⟨isMaximal_span_natCast_halfGen_sub hsf hd4
          (Aux.ch3b.dvd_sq_sub_sub_of_mod_four_eq_one hpm hc' hd4),
        isMaximal_span_natCast_halfGen_sub hsf hd4
          (Aux.ch3b.dvd_sq_sub_sub_of_mod_four_eq_one hpm (by simpa using hc') hd4)⟩
    · have e1 : (c : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0)) + s =
          integralSqrt (omega_sq_eq_algebraMap_int (d := m)) - ((-c : ℤ) : 𝓞 _) := by
        rw [← hs']; push_cast; ring
      have e2 : (c : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0)) - s =
          -(integralSqrt (omega_sq_eq_algebraMap_int (d := m)) - ((c : ℤ) : 𝓞 _)) := by
        rw [← hs']; ring
      rw [e1, e2, Aux.ch3b.span_pair_neg]
      exact ⟨isMaximal_span_natCast_integralSqrt_sub hsf hd4 (by simpa using hc'),
        isMaximal_span_natCast_integralSqrt_sub hsf hd4 hc'⟩
  exact ⟨(Aux.ch3b.span_pair_mul_span_pair_eq hxy h1).symm, hmax.1, hmax.2,
    fun h => hmax.1.ne_top (Aux.ch3b.span_pair_eq_top_of_eq h1 h)⟩

/-- **`T25.f`** — Marcus, Theorem 25 (p. 51); case (a)(3).
For an odd prime `p` such that `m` is not a square modulo `p` (so `(m/p) = -1`), `p 𝓞 K` is a
prime ideal. -/
theorem T25.f (hsf : Squarefree m) (p : ℕ) [hp : Fact p.Prime] (_hodd : Odd p)
    (hns : ∀ n : ℤ, ¬ (p : ℤ) ∣ n ^ 2 - m) :
    (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (m : ℚ) 0))}).IsPrime := by
  by_cases hd4 : m % 4 = 1
  · refine ((isMaximal_span_natCast_iff_of_mod_four_eq_one hsf hd4).mpr fun r hr => ?_).isPrime
    obtain ⟨q, hq⟩ : ∃ q, m = 4 * q + 1 := ⟨(m - 1) / 4, by omega⟩
    have hq' : (m - 1) / 4 = q := by omega
    rw [hq'] at hr
    apply hns (2 * r - 1)
    rw [hq]
    have : (2 * r - 1) ^ 2 - (4 * q + 1) = (r ^ 2 - r - q) * 4 := by ring
    rw [this]
    exact Dvd.dvd.mul_right hr 4
  · exact ((isMaximal_span_natCast_iff_of_mod_four_ne_one hsf hd4).mpr hns).isPrime

end Quadratic

/-! ### Theorem 26: cyclotomic fields -/

section Cyclotomic

variable (m : ℕ) (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]

/-- **`T26`** — Marcus, Theorem 26 (p. 53).
In the `m`-th cyclotomic field `K`, write `m = p ^ k * n` with `p ∤ n`. Then
`p 𝓞 K = (Q₁ ⋯ Q_r) ^ φ(p ^ k)`, the `Q_i` being the distinct primes of `𝓞 K` over `p`; each
has `e = φ(p ^ k)` and `f` = the order of `p` modulo `n`, and `r = φ(n) / f`. -/
theorem T26 (p : ℕ) [hp : Fact p.Prime] (k n : ℕ) (hmn : m = p ^ k * n) (hpn : ¬ p ∣ n) :
    Ideal.span {(p : 𝓞 K)} =
        (∏ Q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K), Q) ^
          (p ^ k).totient ∧
      (∀ Q : Ideal (𝓞 K), Q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K) ↔
        (Q.IsPrime ∧ Q ≠ ⊥) ∧ Q.LiesOver (Ideal.span {(p : ℤ)})) ∧
      (∀ Q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K),
        Q.ramificationIdx ℤ = (p ^ k).totient ∧ Q.inertiaDeg ℤ = orderOf (p : ZMod n)) ∧
      (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)).card =
        n.totient / orderOf (p : ZMod n) := by
  have hp0 : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hp.out.ne_zero
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {m} ℚ K
  have hmem : ∀ Q : Ideal (𝓞 K),
      Q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K) ↔
        Q ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K) :=
    fun Q => IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 K)
  refine ⟨TauCeti.NumberField.span_natCast_eq_prod_primesOverFinset_pow hmn hpn,
    fun Q => ?_, fun Q hQ => ?_, ?_⟩
  · rw [hmem]
    constructor
    · rintro ⟨hQ, hQo⟩
      exact ⟨⟨hQ, Ideal.ne_bot_of_mem_primesOver hp0 ⟨hQ, hQo⟩⟩, hQo⟩
    · rintro ⟨⟨hQ, -⟩, hQo⟩
      exact ⟨hQ, hQo⟩
  · obtain ⟨hQ, hQo⟩ := (hmem Q).mp hQ
    refine ⟨?_, ?_⟩
    · rw [← Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(p : ℤ)}) Q Gal(K/ℚ)]
      exact TauCeti.NumberField.ramificationIdxIn_eq_totient hmn hpn
    · rw [← Ideal.inertiaDegIn_eq_inertiaDeg (Ideal.span {(p : ℤ)}) Q Gal(K/ℚ)]
      exact TauCeti.NumberField.inertiaDegIn_eq_orderOf hmn hpn
  · have h := TauCeti.NumberField.ncard_primesOver_mul_orderOf_eq_totient_of_eq_pow_mul
      (K := K) hmn hpn
    rw [← IsDedekindDomain.coe_primesOverFinset hp0 (𝓞 K), Set.ncard_coe_finset] at h
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hpn (dvd_zero p)
    have hf : orderOf (p : ZMod n) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h
      exact (Nat.totient_pos.2 (Nat.pos_of_ne_zero hn0)).ne' h.symm
    exact (Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hf) h.symm).symm

/-- **`T26.C.a`** — Marcus, Corollary to Theorem 26 (p. 54); the splitting clause.
`p` splits completely in the `m`-th cyclotomic field (it has `[K : ℚ]` primes
above it) iff `p ≡ 1 (mod m)`; the single exception is `p = m = 2`, where `K = ℚ`. -/
theorem T26.C.a [NeZero m] (p : ℕ) [hp : Fact p.Prime] :
    (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)).ncard = Module.finrank ℚ K ↔
      (p : ZMod m) = 1 ∨ (p = 2 ∧ m = 2) := by
  rw [IsCyclotomicExtension.Rat.finrank m K]
  by_cases h4 : m % 4 = 2
  · rw [TauCeti.NumberField.ncard_primesOver_eq_totient_iff_of_mod_four_eq_two h4]
    have hm2 : m = 2 * (m / 2) := by omega
    have hcop : Nat.Coprime 2 (m / 2) := by
      rw [Nat.coprime_two_left]
      exact Nat.odd_iff.mpr (by omega)
    have hz : ∀ c : ℕ, (p : ZMod c) = 1 ↔ p ≡ 1 [MOD c] := fun c => by
      rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    rw [hz, hz]
    constructor
    · intro h
      by_cases hp2 : p = 2
      · subst hp2
        right
        refine ⟨rfl, ?_⟩
        have h1 : m / 2 ∣ 2 - 1 := (Nat.modEq_iff_dvd' (by norm_num)).mp h.symm
        have : m / 2 = 1 := Nat.dvd_one.mp h1
        omega
      · left
        have h2 : p ≡ 1 [MOD 2] := Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
        rw [hm2]
        exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h2, h⟩
    · rintro (h | ⟨-, hm⟩)
      · rw [hm2] at h
        exact Nat.ModEq.of_mul_left 2 h
      · have : m / 2 = 1 := by omega
        rw [this]
        exact Nat.modEq_one
  · rw [TauCeti.NumberField.ncard_primesOver_eq_totient_iff h4]
    constructor
    · exact Or.inl
    · rintro (h | ⟨-, rfl⟩)
      · exact h
      · exact absurd rfl h4

/-- **`T26.C.b`** — Marcus, Corollary to Theorem 26 (p. 54); the ramification clause.
`p` ramifies in the `m`-th cyclotomic field iff `p ∣ m`, except when `p = 2`
and `m ≡ 2 (mod 4)` (then `2` is unramified). -/
theorem T26.C.b [NeZero m] (p : ℕ) [hp : Fact p.Prime] :
    (∃ Q : Ideal (𝓞 K), Q.IsPrime ∧ Q.LiesOver (Ideal.span {(p : ℤ)}) ∧
        1 < Q.ramificationIdx ℤ) ↔
      p ∣ m ∧ ¬ (p = 2 ∧ m % 4 = 2) := by
  obtain ⟨k, n, hpn, hmn⟩ := Nat.exists_eq_pow_mul_and_not_dvd (NeZero.ne m) p hp.out.ne_one
  obtain ⟨-, hmemF, he, -⟩ := T26 m K p k n hmn hpn
  have hp0 : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hp.out.ne_zero
  have heQ : ∀ Q : Ideal (𝓞 K), Q.IsPrime → Q.LiesOver (Ideal.span {(p : ℤ)}) →
      Q.ramificationIdx ℤ = (p ^ k).totient := fun Q hQ hQo =>
    (he Q ((hmemF Q).mpr ⟨⟨hQ, Ideal.ne_bot_of_mem_primesOver hp0 ⟨hQ, hQo⟩⟩, hQo⟩)).1
  have hTot := TauCeti.Nat.totient_prime_pow_eq_one_iff (k := k) hp.out
  have hpos : 0 < (p ^ k).totient := Nat.totient_pos.2 (pow_pos hp.out.pos k)
  have hpm : p ∣ m ↔ k ≠ 0 := by
    constructor
    · rintro hd rfl
      rw [pow_zero, one_mul] at hmn
      exact hpn (hmn ▸ hd)
    · intro hk
      rw [hmn]
      exact Dvd.dvd.mul_right (dvd_pow_self p hk) n
  have h24 : (p = 2 ∧ m % 4 = 2) ↔ (p = 2 ∧ k = 1) := by
    constructor
    · rintro ⟨rfl, h⟩
      refine ⟨rfl, ?_⟩
      have hn2 : n % 2 = 1 := Nat.two_dvd_ne_zero.mp hpn
      rcases k with _ | _ | k
      · rw [pow_zero, one_mul] at hmn
        omega
      · rfl
      · have : m = 4 * (2 ^ k * n) := by rw [hmn]; ring
        omega
    · rintro ⟨rfl, rfl⟩
      refine ⟨rfl, ?_⟩
      have hn2 : n % 2 = 1 := Nat.two_dvd_ne_zero.mp hpn
      rw [hmn, pow_one]
      omega
  rw [hpm, h24]
  constructor
  · rintro ⟨Q, hQ, hQo, hlt⟩
    rw [heQ Q hQ hQo] at hlt
    refine ⟨fun hk => ?_, fun h => ?_⟩
    · rw [hk, pow_zero, Nat.totient_one] at hlt
      exact lt_irrefl 1 hlt
    · rw [hTot.mpr (Or.inr h)] at hlt
      exact lt_irrefl 1 hlt
  · rintro ⟨hk, hne⟩
    obtain ⟨Q, hQm, hQo⟩ :=
      Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) (Ideal.span {(p : ℤ)})
    refine ⟨Q, hQm.isPrime, hQo, ?_⟩
    rw [heQ Q hQm.isPrime hQo]
    have : (p ^ k).totient ≠ 1 := fun h => (hTot.mp h).elim hk hne
    omega

end Cyclotomic

/-! ### Theorem 27: the Kummer–Dedekind theorem -/

section KummerDedekind

attribute [local instance] Ideal.Quotient.field

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- **`T27.a`** — Marcus, Theorem 27 (p. 55); `P` prime to the conductor.
Let `α ∈ 𝓞 L` with minimal polynomial `g` over `K` (coefficients in `𝓞 K`), and let `P`
be a nonzero prime of `𝓞 K` with `P 𝓞 L + 𝔣 = 𝓞 L`, `𝔣` the conductor of `(𝓞 K)[α]`. If
`ḡ = ∏ ḡ_i ^ {e_i}` with distinct monic irreducible `ḡ_i` over `𝓞 K / P` and monic lifts `g_i`,
then the `Q_i = P 𝓞 L + (g_i(α))` are distinct primes over `P`, `f(Q_i|P) = deg g_i`, and
`P 𝓞 L = ∏ Q_i ^ {e_i}`. -/
theorem T27.a (α : 𝓞 L) (g : (𝓞 K)[X]) (hg : g.map (algebraMap (𝓞 K) K) = minpoly K (α : L))
    (P : Ideal (𝓞 K)) [hPm : P.IsMaximal] (hP0 : P ≠ ⊥)
    (hcond : P.map (algebraMap (𝓞 K) (𝓞 L)) ⊔ conductor (𝓞 K) α = ⊤)
    {ι : Type*} [Fintype ι] (G : ι → (𝓞 K)[X]) (e : ι → ℕ) (hGm : ∀ i, (G i).Monic)
    (hGirr : ∀ i, Irreducible ((G i).map (Ideal.Quotient.mk P)))
    (hGinj : Function.Injective fun i => (G i).map (Ideal.Quotient.mk P))
    (he : ∀ i, 0 < e i)
    (hfac : g.map (Ideal.Quotient.mk P) = ∏ i, (G i).map (Ideal.Quotient.mk P) ^ e i) :
    (∀ i, (P.map (algebraMap (𝓞 K) (𝓞 L)) ⊔ Ideal.span {aeval α (G i)}).IsPrime ∧
        P.map (algebraMap (𝓞 K) (𝓞 L)) ⊔ Ideal.span {aeval α (G i)} ≠ ⊥ ∧
        (P.map (algebraMap (𝓞 K) (𝓞 L)) ⊔ Ideal.span {aeval α (G i)}).LiesOver P ∧
        (P.map (algebraMap (𝓞 K) (𝓞 L)) ⊔ Ideal.span {aeval α (G i)}).inertiaDeg (𝓞 K) =
          (G i).natDegree) ∧
      Function.Injective
        (fun i => P.map (algebraMap (𝓞 K) (𝓞 L)) ⊔ Ideal.span {aeval α (G i)}) ∧
      P.map (algebraMap (𝓞 K) (𝓞 L)) =
        ∏ i, (P.map (algebraMap (𝓞 K) (𝓞 L)) ⊔ Ideal.span {aeval α (G i)}) ^ e i := by
  classical
  have hint : IsIntegral (𝓞 K) α := Algebra.IsIntegral.isIntegral α
  -- Marcus's `g` is the minimal polynomial of `α` over `𝓞 K`.
  have hgmin : g = minpoly (𝓞 K) α := by
    apply Polynomial.map_injective (algebraMap (𝓞 K) K) (IsFractionRing.injective (𝓞 K) K)
    rw [hg, ← minpoly.isIntegrallyClosed_eq_field_fractions K L hint]
  subst hgmin
  -- The conductor hypothesis in the form `𝔣 ∩ 𝓞 K + P = 𝓞 K`.
  have hx : (conductor (𝓞 K) α).comap (algebraMap (𝓞 K) (𝓞 L)) ⊔ P = ⊤ := by
    by_contra hne
    have hle : (conductor (𝓞 K) α).comap (algebraMap (𝓞 K) (𝓞 L)) ≤ P :=
      le_sup_left.trans (hPm.eq_of_le hne le_sup_right).ge
    obtain ⟨Q, hQge, hQprime, hQunder⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral P (conductor (𝓞 K) α) hle
    have hPS : P.map (algebraMap (𝓞 K) (𝓞 L)) ≤ Q := by
      rw [Ideal.map_le_iff_le_comap]
      exact hQunder.ge
    have htop : P.map (algebraMap (𝓞 K) (𝓞 L)) ⊔ conductor (𝓞 K) α ≤ Q := sup_le hPS hQge
    rw [hcond, top_le_iff] at htop
    exact hQprime.ne_top htop
  set gbar : ι → (𝓞 K ⧸ P)[X] := fun i => (G i).map (Ideal.Quotient.mk P) with hgbar
  have hgbar_monic : ∀ i, (gbar i).Monic := fun i => (hGm i).map _
  have hgbar_prime : ∀ i, Prime (gbar i) := fun i => (hGirr i).prime
  have hmin0 : (minpoly (𝓞 K) α).map (Ideal.Quotient.mk P) ≠ 0 :=
    ((minpoly.monic hint).map _).ne_zero
  have hnf_monic : ∀ d ∈ UniqueFactorizationMonoid.normalizedFactors
      ((minpoly (𝓞 K) α).map (Ideal.Quotient.mk P)), d.Monic := by
    intro d hd
    rw [← UniqueFactorizationMonoid.normalize_normalized_factor d hd]
    exact Polynomial.monic_normalize
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor d hd).ne_zero
  -- The normalized factors of `ḡ` are exactly the `ḡ_i`.
  have hnf_eq : ∀ d ∈ UniqueFactorizationMonoid.normalizedFactors
      ((minpoly (𝓞 K) α).map (Ideal.Quotient.mk P)), ∃ i, gbar i = d := by
    intro d hd
    have hdirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor d hd
    have hddvd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hd
    rw [hfac] at hddvd
    obtain ⟨i, -, hi⟩ := (hdirr.prime.dvd_finsetProd_iff _).mp hddvd
    have hassoc := hdirr.associated_of_dvd (hGirr i) (hdirr.prime.dvd_of_dvd_pow hi)
    exact ⟨i, Polynomial.eq_of_monic_of_associated (hgbar_monic i) (hnf_monic d hd)
      hassoc.symm⟩
  have hmem_i : ∀ i, gbar i ∈ UniqueFactorizationMonoid.normalizedFactors
      ((minpoly (𝓞 K) α).map (Ideal.Quotient.mk P)) := by
    intro i
    have hdvd : gbar i ∣ (minpoly (𝓞 K) α).map (Ideal.Quotient.mk P) := by
      rw [hfac]
      exact (dvd_pow_self _ (he i).ne').trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    obtain ⟨q, hq, hassoc⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hmin0 (hGirr i) hdvd
    rwa [Polynomial.eq_of_monic_of_associated (hgbar_monic i) (hnf_monic q hq) hassoc]
  have hmult : ∀ i, multiplicity (gbar i) ((minpoly (𝓞 K) α).map (Ideal.Quotient.mk P)) =
      e i := by
    intro i
    apply multiplicity_eq_of_emultiplicity_eq_some
    rw [emultiplicity_eq_coe]
    have hsplit : (minpoly (𝓞 K) α).map (Ideal.Quotient.mk P) =
        gbar i ^ e i * ∏ j ∈ Finset.univ.erase i, gbar j ^ e j := by
      rw [hfac]
      exact (Finset.mul_prod_erase Finset.univ (fun j => gbar j ^ e j) (Finset.mem_univ i)).symm
    refine ⟨hsplit ▸ dvd_mul_right _ _, fun hdvd => ?_⟩
    rw [hsplit, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (hgbar_prime i).ne_zero)] at hdvd
    obtain ⟨j, hj, hij⟩ := ((hgbar_prime i).dvd_finsetProd_iff _).mp hdvd
    have hassoc := (hGirr i).associated_of_dvd (hGirr j) ((hgbar_prime i).dvd_of_dvd_pow hij)
    exact Finset.ne_of_mem_erase hj
      (hGinj (Polynomial.eq_of_monic_of_associated (hgbar_monic i) (hgbar_monic j) hassoc)).symm
  -- The Kummer–Dedekind bijection.
  set E := TauCeti.KummerDedekind.primesOverEquivNormalizedFactorsMinPolyMk
    (S := 𝓞 L) hPm hP0 hx hint with hE
  have hQ : ∀ i, ((E.symm ⟨gbar i, hmem_i i⟩ : P.primesOver (𝓞 L)) : Ideal (𝓞 L)) =
      P.map (algebraMap (𝓞 K) (𝓞 L)) ⊔ Ideal.span {aeval α (G i)} := by
    intro i
    rw [TauCeti.KummerDedekind.primesOverEquivNormalizedFactorsMinPolyMk_symm_apply_coe hPm hP0
      hx hint (hmem_i i), Ideal.span_union, Ideal.span_eq]
  refine ⟨fun i => ?_, fun i j hij => ?_, ?_⟩
  · have hmemQ := (E.symm ⟨gbar i, hmem_i i⟩).2
    rw [← hQ i]
    refine ⟨hmemQ.1, Ideal.ne_bot_of_mem_primesOver hP0 hmemQ, hmemQ.2, ?_⟩
    rw [TauCeti.KummerDedekind.inertiaDeg_primesOverEquivNormalizedFactorsMinPolyMk_symm_apply
      hPm hP0 hx hint (hmem_i i)]
    exact (hGm i).natDegree_map _
  · simp only at hij
    rw [← hQ i, ← hQ j] at hij
    have h := E.symm.injective (Subtype.ext hij)
    exact hGinj (congrArg Subtype.val h)
  · have hP0' : P ≠ 0 := hP0
    refine (Ideal.map_algebraMap_eq_finsetProd_pow (R := 𝓞 L) hP0').trans ?_
    have himage : (P.primesOver (𝓞 L)).toFinset =
        Finset.univ.image fun i => ((E.symm ⟨gbar i, hmem_i i⟩ : P.primesOver (𝓞 L)) :
          Ideal (𝓞 L)) := by
      ext Q
      rw [Set.mem_toFinset, Finset.mem_image]
      constructor
      · intro hQmem
        obtain ⟨i, hi⟩ := hnf_eq _ (E ⟨Q, hQmem⟩).2
        refine ⟨i, Finset.mem_univ i, ?_⟩
        have : (⟨gbar i, hmem_i i⟩ : {d | d ∈ UniqueFactorizationMonoid.normalizedFactors
            ((minpoly (𝓞 K) α).map (Ideal.Quotient.mk P))}) = E ⟨Q, hQmem⟩ := Subtype.ext hi
        rw [this, Equiv.symm_apply_apply]
      · rintro ⟨i, -, rfl⟩
        exact (E.symm ⟨gbar i, hmem_i i⟩).2
    have hinj : Set.InjOn (fun i => ((E.symm ⟨gbar i, hmem_i i⟩ : P.primesOver (𝓞 L)) :
        Ideal (𝓞 L))) (Finset.univ : Finset ι) := by
      intro i _ j _ hij
      have h := E.symm.injective (Subtype.ext hij)
      exact hGinj (congrArg Subtype.val h)
    rw [himage, Finset.prod_image hinj]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [TauCeti.KummerDedekind.ramificationIdx_primesOverEquivNormalizedFactorsMinPolyMk_symm_apply
      hPm hP0 hx hint (hmem_i i), hmult i, hQ i]

/-- **`T27.b`** — Marcus, Theorem 27 (p. 55); the index hypothesis.
If `P` lies over the rational prime `p` and `p ∤ |𝓞 L / (𝓞 K)[α]|` (the case `R = ℤ`,
`p ∤ (S : ℤ[α])` for general `R`), the conclusions of `T27.a` hold. -/
theorem T27.b (α : 𝓞 L) (g : (𝓞 K)[X]) (hg : g.map (algebraMap (𝓞 K) K) = minpoly K (α : L))
    (P : Ideal (𝓞 K)) [P.IsMaximal] (p : ℕ) (hp : p.Prime)
    (hPp : P.LiesOver (Ideal.span {(p : ℤ)}))
    (hidx : ¬ p ∣ Nat.card (𝓞 L ⧸ Subalgebra.toSubmodule (Algebra.adjoin (𝓞 K) {α})))
    {ι : Type*} [Fintype ι] (G : ι → (𝓞 K)[X]) (e : ι → ℕ) (hGm : ∀ i, (G i).Monic)
    (hGirr : ∀ i, Irreducible ((G i).map (Ideal.Quotient.mk P)))
    (hGinj : Function.Injective fun i => (G i).map (Ideal.Quotient.mk P))
    (he : ∀ i, 0 < e i)
    (hfac : g.map (Ideal.Quotient.mk P) = ∏ i, (G i).map (Ideal.Quotient.mk P) ^ e i) :
    (∀ i, (P.map (algebraMap (𝓞 K) (𝓞 L)) ⊔ Ideal.span {aeval α (G i)}).IsPrime ∧
        P.map (algebraMap (𝓞 K) (𝓞 L)) ⊔ Ideal.span {aeval α (G i)} ≠ ⊥ ∧
        (P.map (algebraMap (𝓞 K) (𝓞 L)) ⊔ Ideal.span {aeval α (G i)}).LiesOver P ∧
        (P.map (algebraMap (𝓞 K) (𝓞 L)) ⊔ Ideal.span {aeval α (G i)}).inertiaDeg (𝓞 K) =
          (G i).natDegree) ∧
      Function.Injective
        (fun i => P.map (algebraMap (𝓞 K) (𝓞 L)) ⊔ Ideal.span {aeval α (G i)}) ∧
      P.map (algebraMap (𝓞 K) (𝓞 L)) =
        ∏ i, (P.map (algebraMap (𝓞 K) (𝓞 L)) ⊔ Ideal.span {aeval α (G i)}) ^ e i := by
  have hpP : ((p : ℤ) : 𝓞 K) ∈ P := by
    have hmem : (p : ℤ) ∈ P.under ℤ := hPp.over ▸ Ideal.mem_span_singleton_self _
    exact hmem
  have hP0 : P ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hpP
    exact hp.ne_zero (by exact_mod_cast hpP)
  have hNc : ((Nat.card (𝓞 L ⧸ Subalgebra.toSubmodule (Algebra.adjoin (𝓞 K) {α})) : ℕ) :
      𝓞 L) ∈ conductor (𝓞 K) α := by
    rw [mem_conductor_iff]
    intro b
    have h0 : Submodule.mkQ (Subalgebra.toSubmodule (Algebra.adjoin (𝓞 K) {α}))
        (Nat.card (𝓞 L ⧸ Subalgebra.toSubmodule (Algebra.adjoin (𝓞 K) {α})) • b) = 0 := by
      rw [map_nsmul]
      exact card_nsmul_eq_zero'
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Subalgebra.mem_toSubmodule,
      nsmul_eq_mul] at h0
    exact h0
  have hcop : IsCoprime
      ((Nat.card (𝓞 L ⧸ Subalgebra.toSubmodule (Algebra.adjoin (𝓞 K) {α})) : ℕ) : ℤ)
      (p : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hidx).symm
  obtain ⟨a, b, hab⟩ := hcop
  have hcond : P.map (algebraMap (𝓞 K) (𝓞 L)) ⊔ conductor (𝓞 K) α = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have h1 := congrArg (algebraMap ℤ (𝓞 L)) hab
    rw [map_one, map_add, map_mul, map_mul, map_natCast, map_natCast] at h1
    rw [← h1]
    refine Ideal.add_mem _ (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ hNc))
      (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ ?_))
    have := Ideal.mem_map_of_mem (algebraMap (𝓞 K) (𝓞 L)) hpP
    simpa using this
  exact T27.a K L α g hg P hP0 hcond G e hGm hGirr hGinj he hfac

end KummerDedekind

end Marcus
