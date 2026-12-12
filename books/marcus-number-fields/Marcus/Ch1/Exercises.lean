import Mathlib
import Marcus.Ch1.Basic
import Marcus.Ch1.CyclotomicThirteen
import Marcus.Ch1.CyclotomicNineteen
import Marcus.Ch1.CyclotomicSeventeen

/-!
# Marcus, Chapter 1 — flagged exercises `X1`–`X4`, `X6`

* `X1` (Ex. 1.1–1.5): primitive Pythagorean triples.
* `X2` (Ex. 1.7–1.8): `ℤ[i]` is Euclidean (hence a PID and a UFD); Fermat's two-squares
  theorem for primes and for arbitrary positive integers.
* `X3` (Ex. 1.11–1.14): `ℤ[ω₃]` is a PID, its units are `±1, ±ω₃, ±ω₃²`, and the first case
  of Fermat's Last Theorem for `p = 3`.
* `X4` (Ex. 1.15): `x⁴ + y⁴ = z²` has no solution in positive integers; Fermat's Last Theorem
  for `n = 4`.
* `X6` (Ex. 1.29): `ℤ[ω₂₃]` is not a UFD (factorizations into irreducibles exist but are not
  unique), and 23 is the smallest such prime: `ℤ[ω_p]` is a UFD for `p = 2, 3, 5, 7, 11, 13, 17, 19`.

`ℤ[i]` is Mathlib's `GaussianInt` (`ℤ√-1`), which `GaussianInt.toComplex` embeds in `ℂ` as the
subring `ℤ[i]`. Cyclotomic rings follow convention G3: a primitive root `ζ` in a cyclotomic
field `K`, with `ℤ[ζ] = Algebra.adjoin ℤ {ζ}` as in `Marcus.C1.D1`.
-/

namespace Marcus

open NumberField Polynomial

/-! ### `X1` — primitive Pythagorean triples -/

/-- **`X1` (a)** — Marcus, Ex. 1.1–1.5 (pp. 4–5): primitivity.
For `x² + y² = z²`, the condition `gcd(x, y) = 1` is the same as saying that `x, y, z` have
no common factor other than a unit. -/
theorem X1.a {x y z : ℤ} (h : x ^ 2 + y ^ 2 = z ^ 2) :
    Int.gcd x y = 1 ↔ ∀ d : ℤ, d ∣ x → d ∣ y → d ∣ z → IsUnit d := by
  constructor
  · intro hg d hx hy _
    have : d ∣ (Int.gcd x y : ℤ) := Int.dvd_coe_gcd hx hy
    rw [hg, Nat.cast_one] at this
    exact isUnit_of_dvd_one this
  · intro H
    set g : ℤ := (Int.gcd x y : ℤ) with hg
    have hgx : g ∣ x := Int.gcd_dvd_left x y
    have hgy : g ∣ y := Int.gcd_dvd_right x y
    have hgz : g ∣ z := by
      have : g ^ 2 ∣ z ^ 2 := by
        rw [← h]
        exact dvd_add (pow_dvd_pow_of_dvd hgx 2) (pow_dvd_pow_of_dvd hgy 2)
      exact (Int.pow_dvd_pow_iff two_ne_zero).mp this
    have hu := H g hgx hgy hgz
    rcases Int.isUnit_iff.mp hu with h1 | h1
    · have h1' : ((Int.gcd x y : ℕ) : ℤ) = 1 := h1
      exact_mod_cast h1'
    · have : (0 : ℤ) ≤ g := Int.natCast_nonneg _
      omega

/-- **`X1` (b)** — Marcus, Ex. 1.1–1.5 (pp. 4–5): in a primitive Pythagorean triple exactly one
of `x`, `y` is even (so the normalisation "`y` even" in `X1` loses no triple). -/
theorem X1.b {x y z : ℤ} (h : x ^ 2 + y ^ 2 = z ^ 2) (hg : Int.gcd x y = 1) :
    (Even x ∧ Odd y) ∨ (Odd x ∧ Even y) := by
  have ht : PythagoreanTriple x y z := by
    unfold PythagoreanTriple; linear_combination h
  rcases ht.even_odd_of_coprime hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨Int.even_iff.mpr h1, Int.odd_iff.mpr h2⟩
  · exact Or.inr ⟨Int.odd_iff.mpr h1, Int.even_iff.mpr h2⟩

/-- **`X1`** — Marcus, Ex. 1.1–1.5 (pp. 4–5): classification of primitive Pythagorean triples.
For positive integers `x, y, z` with `y` even: `x² + y² = z²` with `gcd(x, y) = 1` holds exactly
when `x = u² - v²`, `y = 2uv`, `z = u² + v²` for coprime integers `u > v > 0` of opposite
parity. -/
theorem X1 {x y z : ℤ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hye : Even y) :
    (x ^ 2 + y ^ 2 = z ^ 2 ∧ Int.gcd x y = 1) ↔
      ∃ u v : ℤ, 0 < v ∧ v < u ∧ Int.gcd u v = 1 ∧ Odd (u + v) ∧
        x = u ^ 2 - v ^ 2 ∧ y = 2 * u * v ∧ z = u ^ 2 + v ^ 2 := by
  constructor
  · rintro ⟨h, hg⟩
    have ht : PythagoreanTriple x y z := by
      unfold PythagoreanTriple; linear_combination h
    have hxodd : x % 2 = 1 := by
      rcases X1.b h hg with ⟨-, hyo⟩ | ⟨hxo, -⟩
      · exact absurd hye (Int.not_even_iff_odd.mpr hyo)
      · exact Int.odd_iff.mp hxo
    obtain ⟨m, n, rfl, rfl, rfl, hmn, hpar, hm⟩ := ht.coprime_classification' hg hxodd hz
    have hmpos : 0 < m := by
      rcases hm.lt_or_eq with hm | hm
      · exact hm
      · subst hm; simp at hy
    have hnpos : 0 < n := by
      by_contra hn
      have hn' : n ≤ 0 := not_lt.mp hn
      nlinarith
    have hnm : n < m := by nlinarith
    refine ⟨m, n, hnpos, hnm, hmn, ?_, rfl, rfl, rfl⟩
    rw [Int.odd_iff]
    omega
  · rintro ⟨u, v, -, -, huv, hpar, rfl, rfl, rfl⟩
    have hpar' : u % 2 = 0 ∧ v % 2 = 1 ∨ u % 2 = 1 ∧ v % 2 = 0 := by
      rw [Int.odd_iff] at hpar
      omega
    have := (PythagoreanTriple.coprime_classification (x := u ^ 2 - v ^ 2) (y := 2 * u * v)
      (z := u ^ 2 + v ^ 2)).mpr ⟨u, v, Or.inl ⟨rfl, rfl⟩, Or.inl rfl, huv, hpar'⟩
    refine ⟨?_, this.2⟩
    ring

/-! ### `X2` — `ℤ[i]` and sums of two squares -/

/-- **`X2` (a)** — Marcus, Ex. 1.7 (p. 5): `ℤ[i]` is Euclidean for the norm
`N(a + bi) = a² + b²`: for `α, β ∈ ℤ[i]` with `β ≠ 0` there are `γ, ρ ∈ ℤ[i]` with
`α = βγ + ρ` and `N(ρ) < N(β)`. -/
theorem X2.a (α β : GaussianInt) (hβ : β ≠ 0) :
    ∃ γ ρ : GaussianInt, α = β * γ + ρ ∧ ρ.re ^ 2 + ρ.im ^ 2 < β.re ^ 2 + β.im ^ 2 := by
  refine ⟨α / β, α % β, (EuclideanDomain.div_add_mod α β).symm, ?_⟩
  have := GaussianInt.norm_mod_lt α hβ
  simp only [Zsqrtd.norm_def] at this
  nlinarith [this]

/-- **`X2` (b)** — Marcus, Ex. 1.7 (p. 5): consequently `ℤ[i]` is a principal ideal domain and a
unique factorization domain. -/
theorem X2.b : IsPrincipalIdealRing GaussianInt ∧ UniqueFactorizationMonoid GaussianInt :=
  ⟨inferInstance, inferInstance⟩

/-- **`X2` (c)** — Marcus, Ex. 1.8 (p. 5): an odd prime `p` is a sum of two squares exactly when
`p ≡ 1 (mod 4)`. -/
theorem X2.c {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (∃ a b : ℕ, a ^ 2 + b ^ 2 = p) ↔ p % 4 = 1 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  constructor
  · rintro ⟨a, b, hab⟩
    have h4 : ∀ a b : ZMod 4, a ^ 2 + b ^ 2 ≠ 3 := by decide
    have hne : p % 4 ≠ 3 := by
      intro h3
      apply h4 a b
      have hc : ((a ^ 2 + b ^ 2 : ℕ) : ZMod 4) = ((p : ℕ) : ZMod 4) := by rw [hab]
      push_cast at hc
      rw [hc, ← ZMod.natCast_mod p 4, h3]
      rfl
    omega
  · intro h1
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
    exact ⟨a, b, hab⟩

/-- **`X2` (d)** — Marcus, Ex. 1.8 (p. 5): a positive integer `n` is a sum of two squares exactly
when every prime `q ≡ 3 (mod 4)` occurs in `n` to an even power. -/
theorem X2.d {n : ℕ} (_hn : 0 < n) :
    (∃ a b : ℕ, n = a ^ 2 + b ^ 2) ↔
      ∀ q : ℕ, q.Prime → q % 4 = 3 → Even (n.factorization q) := by
  rw [Nat.eq_sq_add_sq_iff]
  constructor
  · intro H q hq hq3
    by_cases hqn : q ∣ n
    · have hmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, _hn.ne'⟩
      have := H q hmem hq3
      rwa [Nat.factorization_def n hq, ← Nat.padicValNat_def]
    · rw [Nat.factorization_eq_zero_of_not_dvd hqn]
      exact Even.zero
  · intro H q hq hq3
    have hqp := Nat.prime_of_mem_primeFactors hq
    have := H q hqp hq3
    rwa [Nat.factorization_def n hqp, ← Nat.padicValNat_def] at this

/-- **`X2`** — Marcus, Ex. 1.7–1.8 (p. 5), bundled: parts `X2.a`–`X2.d`. -/
theorem X2 :
    (∀ α β : GaussianInt, β ≠ 0 →
      ∃ γ ρ : GaussianInt, α = β * γ + ρ ∧ ρ.re ^ 2 + ρ.im ^ 2 < β.re ^ 2 + β.im ^ 2) ∧
    (IsPrincipalIdealRing GaussianInt ∧ UniqueFactorizationMonoid GaussianInt) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → ((∃ a b : ℕ, a ^ 2 + b ^ 2 = p) ↔ p % 4 = 1)) ∧
    (∀ n : ℕ, 0 < n → ((∃ a b : ℕ, n = a ^ 2 + b ^ 2) ↔
      ∀ q : ℕ, q.Prime → q % 4 = 3 → Even (n.factorization q))) :=
  ⟨X2.a, X2.b, fun _ hp hp2 => X2.c hp hp2, fun _ hn => X2.d hn⟩

/-! ### `X3` — `ℤ[ω₃]` -/

section X3

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K] {ζ : K}

/-- **`X3` (a)** — Marcus, Ex. 1.14 (p. 6): `ℤ[ω₃]` is a principal ideal domain. -/
theorem X3.a (hζ : IsPrimitiveRoot ζ 3) :
    IsPrincipalIdealRing (Algebra.adjoin ℤ ({ζ} : Set K)) := by
  have := IsCyclotomicExtension.Rat.three_pid K
  exact IsPrincipalIdealRing.of_surjective hζ.adjoinEquivRingOfIntegers.symm
    hζ.adjoinEquivRingOfIntegers.symm.surjective

/-- **`X3` (b)** — Marcus, Ex. 1.13 (p. 6): the units of `ℤ[ω₃]` are exactly
`±1, ±ω₃, ±ω₃²`. -/
theorem X3.b (hζ : IsPrimitiveRoot ζ 3) (x : Algebra.adjoin ℤ ({ζ} : Set K)) :
    IsUnit x ↔ (x : K) ∈ ({1, -1, ζ, -ζ, ζ ^ 2, -ζ ^ 2} : Set K) := by
  have := IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton hζ
  set e := hζ.adjoinEquivRingOfIntegers
  have he : ∀ y, algebraMap (𝓞 K) K (e y) = (y : K) := fun y =>
    IsIntegralClosure.algebraMap_equiv ℤ (Algebra.adjoin ℤ ({ζ} : Set K)) K (𝓞 K) y
  constructor
  · intro hx
    have hu : IsUnit (e x) := hx.map e
    have hmem := IsCyclotomicExtension.Rat.Three.Units.mem hζ hu.unit
    have hcoe : algebraMap (𝓞 K) K (hu.unit : 𝓞 K) = (x : K) := by rw [IsUnit.unit_spec, he]
    have hη : algebraMap (𝓞 K) K
        ((hζ.toInteger_isPrimitiveRoot.isUnit (by decide)).unit : 𝓞 K) = ζ := rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h <;>
      · rw [← hcoe, h]
        simp only [Units.val_neg, Units.val_pow_eq_pow_val, Units.val_one, map_neg, map_pow,
          map_one, hη]
        simp
  · intro hx
    have h6 : (x : K) ^ 6 = 1 := by
      have h3 : ζ ^ 3 = 1 := hζ.pow_eq_one
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with h | h | h | h | h | h <;> rw [h] <;>
        first
        | linear_combination (ζ ^ 3 + 1) * h3
        | linear_combination (ζ ^ 9 + ζ ^ 6 + ζ ^ 3 + 1) * h3
        | norm_num
    have : x ^ 6 = 1 := Subtype.ext (by simpa using h6)
    exact IsUnit.of_pow_eq_one this (by norm_num)

/-- **`X3` (c)** — Marcus, Ex. 1.11–1.12 (p. 6): first case of Fermat's Last Theorem for
`p = 3`: if `3 ∤ xyz` then `x³ + y³ ≠ z³`. -/
theorem X3.c (x y z : ℤ) (h : ¬ (3 : ℤ) ∣ x * y * z) : x ^ 3 + y ^ 3 ≠ z ^ 3 := by
  have hx : x ≠ 0 := by rintro rfl; simp at h
  have hy : y ≠ 0 := by rintro rfl; simp at h
  have hz : z ≠ 0 := by rintro rfl; simp at h
  exact fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree x y z hx hy hz

/-- **`X3`** — Marcus, Ex. 1.11–1.14 (p. 6), bundled: for a primitive cube root of unity `ζ`
in a cubic cyclotomic field, `ℤ[ζ]` is a PID, its units are `±1, ±ζ, ±ζ²`, and
`3 ∤ xyz → x³ + y³ ≠ z³`. -/
theorem X3 (hζ : IsPrimitiveRoot ζ 3) :
    IsPrincipalIdealRing (Algebra.adjoin ℤ ({ζ} : Set K)) ∧
    (∀ x : Algebra.adjoin ℤ ({ζ} : Set K),
      IsUnit x ↔ (x : K) ∈ ({1, -1, ζ, -ζ, ζ ^ 2, -ζ ^ 2} : Set K)) ∧
    (∀ x y z : ℤ, ¬ (3 : ℤ) ∣ x * y * z → x ^ 3 + y ^ 3 ≠ z ^ 3) :=
  ⟨X3.a hζ, X3.b hζ, X3.c⟩

end X3

/-! ### `X4` — Fermat's Last Theorem for `n = 4` -/

/-- **`X4`** — Marcus, Ex. 1.15 (p. 6): `x⁴ + y⁴ = z²` has no solution in positive integers,
and hence (taking `z = w²`) `x⁴ + y⁴ = w⁴` has none either. -/
theorem X4 :
    (∀ x y z : ℤ, 0 < x → 0 < y → 0 < z → x ^ 4 + y ^ 4 ≠ z ^ 2) ∧
    (∀ x y w : ℕ, 0 < x → 0 < y → 0 < w → x ^ 4 + y ^ 4 ≠ w ^ 4) :=
  ⟨fun _ _ _ hx hy _ => not_fermat_42 hx.ne' hy.ne',
    fun x y w hx hy hw => fermatLastTheoremFour x y w hx.ne' hy.ne' hw.ne'⟩

/-! ### `X6` — `ℤ[ω₂₃]` is not a UFD

The helper declarations below are private. `theta1`/`theta2` are the two Gauss periods of
length 11 for the 23rd roots of unity (sums over the squares and the non-squares mod 23). -/

section X6

/-- The Gauss period over the squares modulo `23`. -/
private def theta1 {R : Type*} [CommRing R] (z : R) : R :=
  z + z ^ 2 + z ^ 3 + z ^ 4 + z ^ 6 + z ^ 8 + z ^ 9 + z ^ 12 + z ^ 13 + z ^ 16 + z ^ 18

/-- The Gauss period over the non-squares modulo `23`. -/
private def theta2 {R : Type*} [CommRing R] (z : R) : R :=
  z ^ 5 + z ^ 7 + z ^ 10 + z ^ 11 + z ^ 14 + z ^ 15 + z ^ 17 + z ^ 19 + z ^ 20 + z ^ 21 + z ^ 22

/-- The two periods add up to `-1`. -/
private lemma theta_add {R : Type*} [CommRing R] {ζ : R}
    (hΦ : ∑ i ∈ Finset.range 23, ζ ^ i = 0) : theta1 ζ + theta2 ζ = -1 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hΦ
  unfold theta1 theta2
  linear_combination hΦ

/-- The two periods multiply to `6`. -/
private lemma theta_mul {R : Type*} [CommRing R] {ζ : R} (hz : ζ ^ 23 = 1)
    (hΦ : ∑ i ∈ Finset.range 23, ζ ^ i = 0) : theta1 ζ * theta2 ζ = 6 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hΦ
  unfold theta1 theta2
  linear_combination (11 + 5 * ζ + 5 * ζ ^ 2 + 5 * ζ ^ 3 + 5 * ζ ^ 4 + 5 * ζ ^ 5 + 4 * ζ ^ 6 +
    4 * ζ ^ 7 + 3 * ζ ^ 8 + 3 * ζ ^ 9 + 4 * ζ ^ 10 + 2 * ζ ^ 11 + 3 * ζ ^ 12 + ζ ^ 13 +
    2 * ζ ^ 14 + 2 * ζ ^ 15 + ζ ^ 16 + ζ ^ 17) * hz + 5 * hΦ

private lemma pow_mod_23 {R : Type*} [CommRing R] {ζ : R} (hz : ζ ^ 23 = 1) (n : ℕ) :
    ζ ^ n = ζ ^ (n % 23) :=
  pow_eq_pow_mod n hz

/-- A ring map sending `ζ` to `ζ⁻¹ = ζ ^ 22` swaps the two periods. -/
private lemma theta_conj {R F : Type*} [CommRing R] [FunLike F R R] [RingHomClass F R R]
    {ζ : R} (hz : ζ ^ 23 = 1) (f : F) (hf : f ζ = ζ ^ 22) :
    f (theta1 ζ) = theta2 ζ ∧ f (theta2 ζ) = theta1 ζ := by
  unfold theta1 theta2
  simp only [map_add, map_pow, hf, ← pow_mul]
  simp only [pow_mod_23 hz (22 * _)]
  norm_num
  constructor <;> ring

section Coord

variable {K : Type*} [Field K] [CharZero K] {ζ : K}

/-- Elements of `ℤ[ζ]` are integer combinations of `ζ, ζ², …, ζ²²`. -/
private lemma coord_exists (hζ : IsPrimitiveRoot ζ 23) {γ : K}
    (hγ : γ ∈ Algebra.adjoin ℤ ({ζ} : Set K)) :
    ∃ d : ℕ → ℤ, γ = ∑ i ∈ Finset.range 22, (d i : K) * ζ ^ (i + 1) := by
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  have hz : ζ ^ 23 = 1 := hζ.pow_eq_one
  have hmem : ζ ^ 22 * γ ∈ Algebra.adjoin ℤ ({ζ} : Set K) :=
    Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton ℤ ζ) _) hγ
  obtain ⟨a, ha, -⟩ := C1.D1.c hζ _ hmem
  let d : ℕ → ℤ := fun i => if h : i < 23 - 1 then a ⟨i, h⟩ else 0
  refine ⟨d, ?_⟩
  have h1 : ∑ k : Fin (23 - 1), (a k : K) * ζ ^ (k : ℕ) =
      ∑ i ∈ Finset.range (23 - 1), (d i : K) * ζ ^ i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => (d i : K) * ζ ^ i)]
    exact Finset.sum_congr rfl fun k _ => by simp [d, k.isLt]
  calc γ = ζ * (ζ ^ 22 * γ) := by rw [← mul_assoc, ← pow_succ', hz, one_mul]
    _ = ζ * ∑ i ∈ Finset.range (23 - 1), (d i : K) * ζ ^ i := by rw [ha, h1]
    _ = ∑ i ∈ Finset.range 22, (d i : K) * ζ ^ (i + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring

/-- `ζ, ζ², …, ζ²²` are linearly independent over `ℤ`. -/
private lemma coord_unique (hζ : IsPrimitiveRoot ζ 23) (e : ℕ → ℤ)
    (he : ∑ i ∈ Finset.range 22, (e i : K) * ζ ^ (i + 1) = 0) : ∀ i < 22, e i = 0 := by
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  have hz : ζ ^ 23 = 1 := hζ.pow_eq_one
  have h0 : ∑ i ∈ Finset.range 22, (e i : K) * ζ ^ i = 0 := by
    have : ζ ^ 22 * ∑ i ∈ Finset.range 22, (e i : K) * ζ ^ (i + 1) =
        ∑ i ∈ Finset.range 22, (e i : K) * ζ ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      calc ζ ^ 22 * ((e i : K) * ζ ^ (i + 1)) = (e i : K) * ζ ^ i * ζ ^ 23 := by ring
        _ = (e i : K) * ζ ^ i := by rw [hz, mul_one]
    rw [← this, he, mul_zero]
  obtain ⟨a0, -, huniq⟩ := C1.D1.c hζ 0 (Subalgebra.zero_mem _)
  have h1 := huniq (fun k => e k) (by
    show (0 : K) = ∑ k : Fin (23 - 1), ((e k : ℤ) : K) * ζ ^ (k : ℕ)
    rw [Fin.sum_univ_eq_sum_range (fun i => (e i : K) * ζ ^ i) (23 - 1)]
    exact h0.symm)
  have h2 := huniq (fun _ => 0) (by simp)
  intro i hi
  have := congrFun (h1.trans h2.symm) ⟨i, hi⟩
  simpa using this

/-- An element of `ℤ[ζ]` fixed by `ζ ↦ ζ²` is an integer combination of the two periods. -/
private lemma coord_fixed {F : Type*} [FunLike F K K] [RingHomClass F K K]
    (hζ : IsPrimitiveRoot ζ 23) (g : F) (hg : g ζ = ζ ^ 2) {γ : K}
    (hγ : γ ∈ Algebra.adjoin ℤ ({ζ} : Set K)) (hfix : g γ = γ) :
    ∃ x y : ℤ, γ = x * theta1 ζ + y * theta2 ζ := by
  have hz : ζ ^ 23 = 1 := hζ.pow_eq_one
  obtain ⟨d, hd⟩ := coord_exists hζ hγ
  have hgγ : g γ = ∑ i ∈ Finset.range 22, (d i : K) * ζ ^ (2 * (i + 1)) := by
    rw [hd, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_intCast, map_pow, hg, ← pow_mul]
  have key : ∑ i ∈ Finset.range 22,
      ((d ((12 * (i + 1)) % 23 - 1) - d i : ℤ) : K) * ζ ^ (i + 1) = 0 := by
    have h := hfix
    rw [hgγ] at h
    conv at h => rhs; rw [hd]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h ⊢
    push_cast
    norm_num at h ⊢
    linear_combination h - ((d 11 : K) * ζ ^ 1 + (d 12 : K) * ζ ^ 3 + (d 13 : K) * ζ ^ 5 +
      (d 14 : K) * ζ ^ 7 + (d 15 : K) * ζ ^ 9 + (d 16 : K) * ζ ^ 11 + (d 17 : K) * ζ ^ 13 +
      (d 18 : K) * ζ ^ 15 + (d 19 : K) * ζ ^ 17 + (d 20 : K) * ζ ^ 19 + (d 21 : K) * ζ ^ 21) * hz
  have E := coord_unique hζ _ key
  have e0 := E 0 (by norm_num)
  have e1 := E 1 (by norm_num)
  have e2 := E 2 (by norm_num)
  have e3 := E 3 (by norm_num)
  have e4 := E 4 (by norm_num)
  have e5 := E 5 (by norm_num)
  have e6 := E 6 (by norm_num)
  have e7 := E 7 (by norm_num)
  have e8 := E 8 (by norm_num)
  have e9 := E 9 (by norm_num)
  have e10 := E 10 (by norm_num)
  have e11 := E 11 (by norm_num)
  have e12 := E 12 (by norm_num)
  have e13 := E 13 (by norm_num)
  have e14 := E 14 (by norm_num)
  have e15 := E 15 (by norm_num)
  have e16 := E 16 (by norm_num)
  have e17 := E 17 (by norm_num)
  have e18 := E 18 (by norm_num)
  have e19 := E 19 (by norm_num)
  have e20 := E 20 (by norm_num)
  have e21 := E 21 (by norm_num)
  norm_num at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21
  refine ⟨d 0, d 4, ?_⟩
  rw [hd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have q1 : d 1 = d 0 := by omega
  have q2 : d 2 = d 0 := by omega
  have q3 : d 3 = d 0 := by omega
  have q5 : d 5 = d 0 := by omega
  have q6 : d 6 = d 4 := by omega
  have q7 : d 7 = d 0 := by omega
  have q8 : d 8 = d 0 := by omega
  have q9 : d 9 = d 4 := by omega
  have q10 : d 10 = d 4 := by omega
  have q11 : d 11 = d 0 := by omega
  have q12 : d 12 = d 0 := by omega
  have q13 : d 13 = d 4 := by omega
  have q14 : d 14 = d 4 := by omega
  have q15 : d 15 = d 0 := by omega
  have q16 : d 16 = d 4 := by omega
  have q17 : d 17 = d 0 := by omega
  have q18 : d 18 = d 4 := by omega
  have q19 : d 19 = d 4 := by omega
  have q20 : d 20 = d 4 := by omega
  have q21 : d 21 = d 4 := by omega
  rw [q1, q2, q3, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21]
  unfold theta1 theta2
  ring

end Coord

private lemma theta1_map {R S F : Type*} [CommRing R] [CommRing S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (z : R) : f (theta1 z) = theta1 (f z) := by
  simp only [theta1, map_add, map_pow]

private lemma theta2_map {R S F : Type*} [CommRing R] [CommRing S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (z : R) : f (theta2 z) = theta2 (f z) := by
  simp only [theta2, map_add, map_pow]

/-- The only solutions of `S² + 23 D² = 8192` in naturals. -/
private lemma search_8192 :
    ∀ S ≤ 91, ∀ D ≤ 18, S * S + 23 * (D * D) = 8192 → (S = 90 ∧ D = 2) ∨ (S = 48 ∧ D = 16) := by
  decide

/-- `6x² - 11xy + 6y² = 2¹¹` forces `x` and `y` to be even. -/
private lemma even_of_form {x y : ℤ} (h : 6 * x ^ 2 - 11 * x * y + 6 * y ^ 2 = 2048) :
    2 ∣ x ∧ 2 ∣ y := by
  have hSD : (x + y).natAbs * (x + y).natAbs + 23 * ((x - y).natAbs * (x - y).natAbs) = 8192 := by
    have : ((x + y).natAbs : ℤ) * (x + y).natAbs + 23 * (((x - y).natAbs : ℤ) * (x - y).natAbs)
        = 8192 := by
      rw [Int.natAbs_mul_self', Int.natAbs_mul_self']
      linear_combination 4 * h
    exact_mod_cast this
  have hS : (x + y).natAbs ≤ 91 := by nlinarith
  have hD : (x - y).natAbs ≤ 18 := by nlinarith
  rcases Int.natAbs_eq (x + y) with h1 | h1 <;> rcases Int.natAbs_eq (x - y) with h2 | h2 <;>
    rcases search_8192 _ hS _ hD hSD with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rw [h3] at h1 <;> rw [h4] at h2 <;> omega

section Main

open IsCyclotomicExtension.Rat Ideal
open scoped Pointwise

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {23} ℚ K]

private lemma coprime_two_23 : Nat.Coprime 2 23 := by norm_num

/-- The Frobenius element at `2`, acting as `ζ ↦ ζ ^ 2`. -/
private noncomputable def frob2 : Gal(K/ℚ) :=
  (galEquivZMod 23 K).symm (ZMod.unitOfCoprime 2 coprime_two_23)

/-- Complex conjugation, acting as `ζ ↦ ζ ^ 22`. -/
private noncomputable def conj23 : Gal(K/ℚ) := (galEquivZMod 23 K).symm (-1)

private lemma galEquivZMod_frob :
    galEquivZMod 23 K (frob2 K) = ZMod.unitOfCoprime 2 coprime_two_23 := by
  simp [frob2]

private lemma frob_apply {x : K} (hx : x ^ 23 = 1) : frob2 K x = x ^ 2 := by
  rw [galEquivZMod_apply_of_pow_eq 23 K _ hx, galEquivZMod_frob]
  rfl

private lemma conj_apply {x : K} (hx : x ^ 23 = 1) : conj23 K x = x ^ 22 := by
  rw [galEquivZMod_apply_of_pow_eq 23 K _ hx]
  simp only [conj23, MulEquiv.apply_symm_apply]
  rfl

private lemma frob_pow_eleven : frob2 K ^ 11 = 1 := by
  apply (galEquivZMod 23 K).injective
  rw [map_pow, galEquivZMod_frob, map_one]
  ext
  rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one]
  decide

/-- `Gal(K/ℚ)` is `{σʲ} ∪ {c σʲ}` for `j < 11`, with `σ = frob2 K`, `c = conj23 K`. -/
private lemma prod_gal {M : Type*} [CommMonoid M] (f : Gal(K/ℚ) → M) :
    ∏ τ, f τ = ∏ j ∈ Finset.range 11, (f (frob2 K ^ j) * f (conj23 K * frob2 K ^ j)) := by
  classical
  let e : Fin 11 ⊕ Fin 11 → Gal(K/ℚ) :=
    Sum.elim (fun j => frob2 K ^ (j : ℕ)) (fun j => conj23 K * frob2 K ^ (j : ℕ))
  let g : Fin 11 ⊕ Fin 11 → ZMod 23 :=
    Sum.elim (fun j => (2 : ZMod 23) ^ (j : ℕ)) (fun j => -(2 : ZMod 23) ^ (j : ℕ))
  have hval : ∀ a, ((galEquivZMod 23 K (e a) : (ZMod 23)ˣ) : ZMod 23) = g a := by
    rintro (j | j)
    · simp only [e, g, Sum.elim_inl, map_pow, galEquivZMod_frob, Units.val_pow_eq_pow_val,
        ZMod.coe_unitOfCoprime, Nat.cast_ofNat]
    · simp only [e, g, Sum.elim_inr, map_mul, map_pow, galEquivZMod_frob, conj23,
        MulEquiv.apply_symm_apply, Units.val_pow_eq_pow_val, Units.val_neg,
        ZMod.coe_unitOfCoprime, Nat.cast_ofNat, neg_one_mul]
  have hg : ∀ a b, g a = g b → a = b := by decide
  have hinj : Function.Injective e := fun a b hab => hg a b (by rw [← hval, ← hval, hab])
  have hcard : Fintype.card (Fin 11 ⊕ Fin 11) = Fintype.card Gal(K/ℚ) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_congr (galEquivZMod 23 K).toEquiv,
      ZMod.card_units_eq_totient, Nat.totient_prime (by norm_num)]
  have hbij : Function.Bijective e := (Fintype.bijective_iff_injective_and_card e).mpr ⟨hinj, hcard⟩
  rw [← hbij.prod_comp, Fintype.prod_sum_type, Finset.prod_mul_distrib,
    ← Fin.prod_univ_eq_prod_range (fun j => f (frob2 K ^ j)),
    ← Fin.prod_univ_eq_prod_range (fun j => f (conj23 K * frob2 K ^ j))]
  rfl

/-- `N(x) = γ · c(γ)` where `γ` is the product of the `σ`-conjugates of `x`. -/
private lemma norm_eq_mul (x : K) :
    algebraMap ℚ K (Algebra.norm ℚ x) =
      (∏ j ∈ Finset.range 11, (frob2 K ^ j) x) *
        conj23 K (∏ j ∈ Finset.range 11, (frob2 K ^ j) x) := by
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {23} ℚ K
  rw [Algebra.norm_eq_prod_automorphisms, prod_gal K (fun τ => τ x), Finset.prod_mul_distrib,
    map_prod]
  rfl

/-- The ring of integers of the 23rd cyclotomic field is not a UFD. Sketch: otherwise a prime
`P = (π)` above `2` (residue degree 11) is principal; the product `γ` of the 11 conjugates of
`π` under the decomposition group of `P` is fixed by `ζ ↦ ζ²`, hence `γ = xθ₁ + yθ₂` in the
Gauss periods, so `N(π) = 6x² - 11xy + 6y² = 2¹¹`; this forces `2 ∣ γ ~ π¹¹`, hence `(2) = P²`,
contradicting that `2` is unramified. -/
private theorem not_ufd_ringOfIntegers : ¬ UniqueFactorizationMonoid (𝓞 K) := by
  intro hufd
  have : IsPrincipalIdealRing (𝓞 K) :=
    IsPrincipalIdealRing.of_isDedekindDomain_of_uniqueFactorizationMonoid (𝓞 K)
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  have hζ := IsCyclotomicExtension.zeta_spec 23 ℚ K
  set ζ := IsCyclotomicExtension.zeta 23 ℚ K with hζdef
  have hz : ζ ^ 23 = 1 := hζ.pow_eq_one
  have hΦ : ∑ i ∈ Finset.range 23, ζ ^ i = 0 := hζ.geom_sum_eq_zero (by norm_num)
  -- a prime `P` of `𝓞 K` above `2`
  have : (Ideal.span {((2 : ℕ) : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).mpr (by norm_num)
  obtain ⟨⟨P, hP⟩⟩ : Nonempty ((Ideal.span {((2 : ℕ) : ℤ)}).primesOver (𝓞 K)) := inferInstance
  have : P.IsPrime := hP.1
  have : P.LiesOver (Ideal.span {((2 : ℕ) : ℤ)}) := hP.2
  have hPne : P ≠ ⊥ :=
    Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {((2 : ℕ) : ℤ)}) (by simp) P
  have : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hPne
  have hf : P.inertiaDeg ℤ = 11 := by
    rw [inertiaDeg_eq_of_not_dvd (m := 23) 2 K P (by norm_num), orderOf_eq_iff (by norm_num)]
    decide
  have hNP : absNorm P = 2 ^ 11 := by rw [← Ideal.pow_inertiaDeg 2 P, hf]
  -- `P = (π)` since `𝓞 K` is a PID
  set π := Submodule.IsPrincipal.generator P
  have hPπ : P = Ideal.span {π} := (Ideal.span_singleton_generator P).symm
  -- the Frobenius at `2` fixes `P`, so it maps `π` to an associate
  have hstab : frob2 K • P = P := by
    have h := galEquivZMod_stabilizer 23 K 2 P coprime_two_23
    have hmem : ZMod.unitOfCoprime 2 coprime_two_23 ∈
        (galEquivZMod 23 K).mapSubgroup (MulAction.stabilizer Gal(K/ℚ) P) := by
      rw [h]; exact Subgroup.mem_zpowers _
    rw [MulEquiv.mapSubgroup_apply] at hmem
    obtain ⟨τ, hτ, hτe⟩ := Subgroup.mem_map.mp hmem
    have hτσ : τ = frob2 K := by rw [frob2, ← hτe]; simp
    rw [← hτσ]
    exact hτ
  have hassoc1 : Associated (frob2 K • π) π := by
    rw [← Ideal.span_singleton_eq_span_singleton]
    have h := hstab
    rw [hPπ, Ideal.pointwise_smul_def, Ideal.map_span, Set.image_singleton] at h
    exact h
  have hassoc : ∀ j : ℕ, Associated ((frob2 K ^ j) • π) π := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_smul]
      exact (ih.map (MulSemiringAction.toRingHom Gal(K/ℚ) (𝓞 K) (frob2 K))).trans hassoc1
  -- the product `γ` of the Frobenius conjugates of `π`
  set γ : 𝓞 K := ∏ j ∈ Finset.range 11, (frob2 K ^ j) • π with hγ
  have hγπ : Associated γ (π ^ 11) := by
    have := Associated.prod (Finset.range 11) (fun j => (frob2 K ^ j) • π) (fun _ => π)
      (fun j _ => hassoc j)
    simpa using this
  have hγK : (γ : K) = ∏ j ∈ Finset.range 11, (frob2 K ^ j) (π : K) := by
    change algebraMap (𝓞 K) K γ = _
    rw [hγ, map_prod]
    rfl
  have hfix : frob2 K (γ : K) = (γ : K) := by
    rw [hγK, map_prod]
    have hs : ∀ j : ℕ, frob2 K ((frob2 K ^ j) (π : K)) = (frob2 K ^ (j + 1)) (π : K) := fun j => by
      rw [pow_succ', AlgEquiv.mul_apply]
    simp_rw [hs]
    rw [Finset.prod_range_succ, Finset.prod_range_succ' (fun j => (frob2 K ^ j) (π : K)),
      frob_pow_eleven, pow_zero]
  have hγmem : (γ : K) ∈ Algebra.adjoin ℤ ({ζ} : Set K) :=
    (C1.D1.d hζ _).mpr (RingOfIntegers.isIntegral_coe γ)
  obtain ⟨x, y, hxy⟩ := coord_fixed hζ (frob2 K) (frob_apply K hz) hγmem hfix
  have hconj := theta_conj hz (conj23 K) (conj_apply K hz)
  have hcγ : conj23 K (γ : K) = x * theta2 ζ + y * theta1 ζ := by
    rw [hxy, map_add, map_mul, map_mul, map_intCast, map_intCast, hconj.1, hconj.2]
  have hN : algebraMap ℚ K (Algebra.norm ℚ (π : K)) =
      ((6 * x ^ 2 - 11 * x * y + 6 * y ^ 2 : ℤ) : K) := by
    rw [norm_eq_mul K (π : K), ← hγK, hcγ, hxy]
    push_cast
    linear_combination (x ^ 2 + y ^ 2 - 2 * x * y) * theta_mul hz hΦ +
      x * y * (theta1 ζ + theta2 ζ - 1) * theta_add hΦ
  have hNZ : Algebra.norm ℤ π = 6 * x ^ 2 - 11 * x * y + 6 * y ^ 2 := by
    have h2 : Algebra.norm ℚ (π : K) = ((6 * x ^ 2 - 11 * x * y + 6 * y ^ 2 : ℤ) : ℚ) := by
      apply (algebraMap ℚ K).injective
      rw [hN, map_intCast]
    exact_mod_cast (Algebra.coe_norm_int π).trans h2
  have habs : (Algebra.norm ℤ π).natAbs = 2 ^ 11 := by
    rw [← Ideal.absNorm_span_singleton, ← hPπ, hNP]
  rw [hNZ] at habs
  have hQ : 6 * x ^ 2 - 11 * x * y + 6 * y ^ 2 = 2048 := by
    have hnn : 0 ≤ 6 * x ^ 2 - 11 * x * y + 6 * y ^ 2 := by
      nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]
    have := Int.natAbs_of_nonneg hnn
    rw [habs] at this
    omega
  -- hence `2 ∣ γ`
  obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩⟩ := even_of_form hQ
  set z : 𝓞 K := hζ.toInteger
  have hzK : algebraMap (𝓞 K) K z = ζ := rfl
  have h2γ : γ = 2 * (x' * theta1 z + y' * theta2 z) := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    rw [map_mul, map_add, map_mul, map_mul, map_intCast, map_intCast, theta1_map, theta2_map,
      map_ofNat, hzK]
    change (γ : K) = _
    rw [hxy]
    push_cast
    ring
  have hπ0 : π ≠ 0 := by
    intro h0
    apply hPne
    rw [hPπ, h0, Ideal.span_singleton_eq_bot]
  have hπprime : Prime π := (Ideal.span_singleton_prime hπ0).mp (hPπ ▸ inferInstance)
  have hdvd : (2 : 𝓞 K) ∣ π ^ 11 := (Dvd.intro _ h2γ.symm).trans hγπ.dvd
  obtain ⟨i, -, hassoc2⟩ := (dvd_prime_pow hπprime 11).mp hdvd
  have hspan : Ideal.span {(2 : 𝓞 K)} = P ^ i := by
    rw [Ideal.span_singleton_eq_span_singleton.mpr hassoc2, ← Ideal.span_singleton_pow, ← hPπ]
  have hN2 : absNorm (Ideal.span {(2 : 𝓞 K)}) = 2 ^ 22 := by
    rw [Ideal.absNorm_span_singleton]
    have h2 : (2 : 𝓞 K) = algebraMap ℤ (𝓞 K) 2 := by simp
    rw [h2, Algebra.norm_algebraMap, RingOfIntegers.rank, IsCyclotomicExtension.Rat.finrank 23 K,
      Nat.totient_prime (by norm_num)]
    rfl
  have hi2 : i = 2 := by
    have h := congrArg absNorm hspan
    rw [hN2, map_pow, hNP, ← pow_mul] at h
    have := Nat.pow_right_injective (le_refl 2) h
    omega
  subst hi2
  have hmap : Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {((2 : ℕ) : ℤ)}) = P ^ 2 := by
    rw [Ideal.map_span, Set.image_singleton, ← hspan]
    simp
  have hram := ramificationIdx_eq_of_not_dvd (m := 23) 2 K P (by norm_num)
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ P
    (by rw [hmap]; exact pow_ne_zero _ hPne), hmap,
    multiplicity_pow_self_of_prime (Ideal.prime_of_isPrime hPne inferInstance)] at hram
  exact absurd hram (by norm_num)
end Main

universe u

/-- `2` has order `3` modulo `7`. -/
private lemma orderOf_two_zmod7 : orderOf ((2 : ℕ) : ZMod 7) = 3 := by
  rw [orderOf_eq_iff (by norm_num)]
  decide

/-- `3` has order `6` modulo `7`. -/
private lemma orderOf_three_zmod7 : orderOf ((3 : ℕ) : ZMod 7) = 6 := by
  rw [orderOf_eq_iff (by norm_num)]
  decide

open RingOfIntegers in
/-- The ring of integers of the 7th cyclotomic field is a PID: its Minkowski bound is below `5`,
and every prime ideal above `2` or `3` has norm `2³` or `3⁶`. -/
private theorem seven_pid (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {7} ℚ K] :
    IsPrincipalIdealRing (𝓞 K) := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {7} ℚ K
  have hMK : ⌊(4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K *
      (((Module.finrank ℚ K).factorial : ℝ) / (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K *
        √|(discr K : ℝ)|)⌋₊ ≤ 4 := by
    rw [IsCyclotomicExtension.Rat.discr_prime 7 K, IsCyclotomicExtension.Rat.finrank 7 K,
      IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 7,
      Nat.totient_prime (by norm_num)]
    norm_num
    have hπ : 3 < Real.pi := Real.pi_gt_three
    have hs : √(16807 : ℝ) < 130 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have h43 : 4 / Real.pi < 4 / 3 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hπ
    have hbound : (4 / Real.pi) ^ 3 * (5 / 324 * √16807) < 5 := by
      calc (4 / Real.pi) ^ 3 * (5 / 324 * √16807) ≤ (4 / 3) ^ 3 * (5 / 324 * √16807) := by
            gcongr
        _ < (4 / 3) ^ 3 * (5 / 324 * 130) := by gcongr
        _ < 5 := by norm_num
    have : ⌊(4 / Real.pi) ^ 3 * (5 / 324 * √(16807 : ℝ))⌋₊ < 5 :=
      (Nat.floor_lt (by positivity)).mpr (by exact_mod_cast hbound)
    omega
  refine isPrincipalIdealRing_of_isPrincipal_of_lt_or_isPrincipal_of_mem_primesOver_of_mem_Icc
    (fun p hp hpp => ?_)
  have hp4 : p ≤ 4 := (Finset.mem_Icc.mp hp).2.trans hMK
  have : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hpp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hpp)
  obtain ⟨⟨P, hP⟩⟩ : Nonempty ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) := inferInstance
  have : P.IsPrime := hP.1
  have : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
  have : Fact p.Prime := ⟨hpp⟩
  have h2 := hpp.two_le
  refine ⟨P, hP, Or.inl (lt_of_le_of_lt hMK ?_)⟩
  interval_cases p
  · rw [IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd (m := 7) 2 K P (by norm_num),
      orderOf_two_zmod7]
    norm_num
  · rw [IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd (m := 7) 3 K P (by norm_num),
      orderOf_three_zmod7]
    norm_num
  · exact absurd hpp (by norm_num)

/-- **`X6` (a)** — Marcus, Ex. 1.29 (p. 8): for a primitive 23rd root of unity `ζ` in a 23rd
cyclotomic field, every nonzero nonunit of `ℤ[ζ]` factors into irreducibles, but `ℤ[ζ]` is not a
unique factorization domain, i.e. such factorizations are not unique. -/
theorem X6.a {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {23} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ 23) :
    WfDvdMonoid (Algebra.adjoin ℤ ({ζ} : Set K)) ∧
      ¬ UniqueFactorizationMonoid (Algebra.adjoin ℤ ({ζ} : Set K)) := by
  refine ⟨?_, ?_⟩
  · have : IsNoetherianRing (Algebra.adjoin ℤ ({ζ} : Set K)) :=
      isNoetherianRing_of_ringEquiv (𝓞 K) hζ.adjoinEquivRingOfIntegers.symm.toRingEquiv
    infer_instance
  · rw [MulEquiv.uniqueFactorizationMonoid_iff
      hζ.adjoinEquivRingOfIntegers.toRingEquiv.toMulEquiv]
    exact not_ufd_ringOfIntegers K

/-- **`X6` (b)** — Marcus, Ex. 1.29 (p. 8), the primes below `23`: for a primitive `p`-th
root of unity `ζ` in a `p`-th cyclotomic field with `p = 2, 3, 5, 7, 11, 13, 17, 19`, `ℤ[ζ]`
is a UFD. -/
theorem X6.b {p : ℕ} (hp : p ∈ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ)) {K : Type*} [Field K]
    [NumberField K] [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    UniqueFactorizationMonoid (Algebra.adjoin ℤ ({ζ} : Set K)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- `ζ = -1`, so `ℤ[ζ] = ℤ`
    have hbot : Algebra.adjoin ℤ ({ζ} : Set K) = ⊥ := by
      refine le_bot_iff.mp (Algebra.adjoin_le ?_)
      rw [Set.singleton_subset_iff, hζ.eq_neg_one_of_two_right]
      exact neg_mem (one_mem _)
    exact (MulEquiv.uniqueFactorizationMonoid_iff ((Subalgebra.equivOfEq _ _ hbot).trans
      (Algebra.botEquivOfInjective (algebraMap ℤ K).injective_int)).toRingEquiv.toMulEquiv).mpr
      inferInstance
  · have := IsCyclotomicExtension.Rat.three_pid K
    exact (MulEquiv.uniqueFactorizationMonoid_iff
      hζ.adjoinEquivRingOfIntegers.toRingEquiv.toMulEquiv).mpr inferInstance
  · have := IsCyclotomicExtension.Rat.five_pid K
    exact (MulEquiv.uniqueFactorizationMonoid_iff
      hζ.adjoinEquivRingOfIntegers.toRingEquiv.toMulEquiv).mpr inferInstance
  · have := seven_pid K
    exact (MulEquiv.uniqueFactorizationMonoid_iff
      hζ.adjoinEquivRingOfIntegers.toRingEquiv.toMulEquiv).mpr inferInstance
  · have := Aux.ch1.eleven_pid K
    exact (MulEquiv.uniqueFactorizationMonoid_iff
      hζ.adjoinEquivRingOfIntegers.toRingEquiv.toMulEquiv).mpr inferInstance
  · have := Aux.ch1.thirteen_pid K
    exact (MulEquiv.uniqueFactorizationMonoid_iff
      hζ.adjoinEquivRingOfIntegers.toRingEquiv.toMulEquiv).mpr inferInstance
  · have := Aux.ch1.seventeen_pid K
    exact (MulEquiv.uniqueFactorizationMonoid_iff
      hζ.adjoinEquivRingOfIntegers.toRingEquiv.toMulEquiv).mpr inferInstance
  · have := Aux.ch1.nineteen_pid K
    exact (MulEquiv.uniqueFactorizationMonoid_iff
      hζ.adjoinEquivRingOfIntegers.toRingEquiv.toMulEquiv).mpr inferInstance

/-- **`X6`** — Marcus, Ex. 1.29 (p. 8), bundled: `ℤ[ω₂₃]` has factorizations into
irreducibles that are not unique, while `ℤ[ω_p]` is a UFD for every prime `p < 23`; so `23`
is the smallest prime for which `ℤ[ω_p]` is not a UFD. -/
theorem X6 :
    (∀ (K : Type u) [Field K] [NumberField K] [IsCyclotomicExtension {23} ℚ K] (ζ : K),
      IsPrimitiveRoot ζ 23 → WfDvdMonoid (Algebra.adjoin ℤ ({ζ} : Set K)) ∧
        ¬ UniqueFactorizationMonoid (Algebra.adjoin ℤ ({ζ} : Set K))) ∧
    (∀ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ), ∀ (K : Type u) [Field K] [NumberField K]
      [IsCyclotomicExtension {p} ℚ K] (ζ : K), IsPrimitiveRoot ζ p →
        UniqueFactorizationMonoid (Algebra.adjoin ℤ ({ζ} : Set K))) :=
  ⟨fun _ _ _ _ _ hζ => X6.a hζ, fun _ hp _ _ _ _ _ hζ => X6.b hp hζ⟩

end X6

end Marcus
