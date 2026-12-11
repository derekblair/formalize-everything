import Mathlib
import Marcus.Hard.PureCubic.ClassNumber

/-!
# Integral bases and discriminants of pure cubic fields (Marcus, Chapter 2, Exercise 41)

Dedekind's classification for `K = ℚ(α)`, `α³ = m = hk²` with `h, k` squarefree, coprime and
`hk > 1` (`X15`).

* `Marcus.X15.disc`: `disc K = -3h²k²` if `m ≡ ±1 (mod 9)`, and `-27h²k²` otherwise.
* `Marcus.X15.basis`: `1, α, α²/k` is an integral basis if `m ≢ ±1 (mod 9)`, and
  `1, α, (k² ± k²α + α²)/(3k)` is one if `m ≡ ±1 (mod 9)`.

Method: both `α` and `α' = α²/k` (with `α'³ = h²k`) are integral primitive elements. Dedekind's
criterion (TauCeti) shows that the index of `ℤ[α]` is prime to `h`, that of `ℤ[α']` is prime to
`k`, and that `3` divides the index of `ℤ[α]` iff `9 ∣ m³ - m`; the two index formulas
`-27m² = i² disc K`, `-27(h²k)² = j² disc K` then force `i = ck`, `j = ch` with `c ∈ {1, 3}`.
For the bases, `ck · 𝓞 K ⊆ ℤ[α]` and `ch · 𝓞 K ⊆ ℤ[α']` pin down the coefficients; in the
`±1` case the remaining denominators `3` are removed with the norm form.
-/

open Polynomial NumberField Module
open Marcus.Aux.hard_purecubic

namespace Marcus

namespace Aux.hard_purecubic_int

/-- `h k²` is not a cube when `h, k` are squarefree, coprime and `h k > 1`. -/
theorem not_cube {h k : ℕ} (hh : Squarefree h) (hk : Squarefree k) (hhk : h.Coprime k)
    (h1 : 1 < h * k) (r : ℕ) : r ^ 3 ≠ h * k ^ 2 := by
  intro hr
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show h * k ≠ 1 by omega)
  have hpr : p ∣ r := hp.dvd_of_dvd_pow (n := 3) (by
    rw [hr]; exact (hpd.trans (Nat.mul_dvd_mul_left h (Dvd.intro_left _ (sq k).symm))))
  have hp3 : p ^ 3 ∣ h * k ^ 2 := hr ▸ pow_dvd_pow_of_dvd hpr 3
  rcases (Nat.Prime.dvd_mul hp).1 hpd with hph | hpk
  · have hpk : ¬ p ∣ k := fun hpk => hp.not_dvd_one (hhk ▸ Nat.dvd_gcd hph hpk)
    have hcop : (p ^ 3).Coprime (k ^ 2) :=
      Nat.Coprime.pow _ _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpk)
    have h3 : p ^ 3 ∣ h := hcop.dvd_of_dvd_mul_right hp3
    have : p * p ∣ h := by
      simpa [sq] using (pow_dvd_pow p (by norm_num : 2 ≤ 3)).trans h3
    exact hp.one_lt.ne' (Nat.isUnit_iff.1 (hh p this))
  · have hph : ¬ p ∣ h := fun hph => hp.not_dvd_one (hhk ▸ Nat.dvd_gcd hph hpk)
    have hcop : (p ^ 3).Coprime h :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hph)
    have h3 : p ^ 3 ∣ k ^ 2 := hcop.dvd_of_dvd_mul_left hp3
    obtain ⟨k', rfl⟩ := hpk
    have hk' : ¬ p ∣ k' := fun hk' => by
      obtain ⟨k'', rfl⟩ := hk'
      exact hp.one_lt.ne' (Nat.isUnit_iff.1 (hk p ⟨k'', by ring⟩))
    have : p ∣ k' ^ 2 := by
      have : p ^ 2 * p ∣ p ^ 2 * k' ^ 2 := by
        rw [← pow_succ, ← mul_pow]; exact h3
      exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos 2) this
    exact hk' (hp.dvd_of_dvd_pow this)

/-- The arithmetic core of Dedekind's discriminant computation: from the two index formulas
`disc(x³ - hk²) = i² D` and `disc(x³ - h²k) = j² D`, with `i` prime to `h` and `j` prime to `k`
and all other prime divisors of `i`, `j` equal to `3` or dividing `k`, resp. `h`. -/
theorem disc_arith {h k i j : ℕ} {D : ℤ} (hh0 : 0 < h) (hk0 : 0 < k) (hhk : h.Coprime k)
    (E1 : -27 * ((h : ℤ) * k ^ 2) ^ 2 = (i : ℤ) ^ 2 * D)
    (E2 : -27 * ((h : ℤ) ^ 2 * k) ^ 2 = (j : ℤ) ^ 2 * D)
    (Ci : i.Coprime h) (P1 : ∀ q, q.Prime → q ∣ i → q = 3 ∨ q ∣ k)
    (P2 : ∀ q, q.Prime → q ∣ j → q = 3 ∨ q ∣ h) :
    ∃ a : ℕ, i = k * a ∧ j = h * a ∧ (∀ q, q.Prime → q ∣ a → q = 3) ∧
      -27 * (h : ℤ) ^ 2 * k ^ 2 = (a : ℤ) ^ 2 * D := by
  have hD : D ≠ 0 := by
    rintro rfl
    have : (h : ℤ) ≠ 0 := by exact_mod_cast hh0.ne'
    have : (k : ℤ) ≠ 0 := by exact_mod_cast hk0.ne'
    simp_all
  have hsq : ((k * j : ℕ) : ℤ) ^ 2 = ((h * i : ℕ) : ℤ) ^ 2 := by
    apply mul_right_cancel₀ hD
    push_cast
    linear_combination (h : ℤ) ^ 2 * E1 - (k : ℤ) ^ 2 * E2
  have hkj : k * j = h * i := by
    have := (sq_eq_sq₀ (by positivity) (by positivity)).1 hsq
    exact_mod_cast this
  have hki : k ∣ i := hhk.symm.dvd_of_dvd_mul_left ⟨j, by rw [hkj]⟩
  obtain ⟨a, rfl⟩ := hki
  have hj : j = h * a := by
    apply Nat.eq_of_mul_eq_mul_left hk0
    rw [hkj]; ring
  subst hj
  refine ⟨a, rfl, rfl, fun q hq hqa => ?_, ?_⟩
  · rcases P1 q hq (dvd_mul_of_dvd_right hqa k) with h3 | hqk
    · exact h3
    rcases P2 q hq (dvd_mul_of_dvd_right hqa h) with h3 | hqh
    · exact h3
    exact absurd (hhk ▸ Nat.dvd_gcd hqh hqk) hq.not_dvd_one
  · have hk2 : ((k : ℤ)) ^ 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hk2
    push_cast at E1
    linear_combination E1

/-- Case `m ≢ ±1 (mod 9)`: the factor `a` is `1`. -/
theorem disc_arith_one {h k i j : ℕ} {D : ℤ} (hh0 : 0 < h) (hk0 : 0 < k) (hhk : h.Coprime k)
    (E1 : -27 * ((h : ℤ) * k ^ 2) ^ 2 = (i : ℤ) ^ 2 * D)
    (E2 : -27 * ((h : ℤ) ^ 2 * k) ^ 2 = (j : ℤ) ^ 2 * D)
    (Ci : i.Coprime h) (P1 : ∀ q, q.Prime → q ∣ i → q = 3 ∨ q ∣ k)
    (P2 : ∀ q, q.Prime → q ∣ j → q = 3 ∨ q ∣ h) (h3 : ¬ 3 ∣ i ∨ ¬ 3 ∣ j) :
    i = k ∧ j = h ∧ D = -27 * (h : ℤ) ^ 2 * k ^ 2 := by
  obtain ⟨a, rfl, rfl, ha, hD⟩ := disc_arith hh0 hk0 hhk E1 E2 Ci P1 P2
  have ha1 : a = 1 := by
    by_contra hne
    obtain ⟨q, hq, hqa⟩ := Nat.exists_prime_and_dvd hne
    have := ha q hq hqa
    subst this
    rcases h3 with h3 | h3 <;> exact h3 (dvd_mul_of_dvd_right hqa _)
  subst ha1
  refine ⟨by simp, by simp, ?_⟩
  linear_combination -hD

/-- Case `m ≡ ±1 (mod 9)`: `3 ∣ i` and `3 ∤ hk` force the factor `a` to be `3`. -/
theorem disc_arith_three {h k i j : ℕ} {D : ℤ} (hh0 : 0 < h) (hk0 : 0 < k) (hhk : h.Coprime k)
    (E1 : -27 * ((h : ℤ) * k ^ 2) ^ 2 = (i : ℤ) ^ 2 * D)
    (E2 : -27 * ((h : ℤ) ^ 2 * k) ^ 2 = (j : ℤ) ^ 2 * D)
    (Ci : i.Coprime h) (P1 : ∀ q, q.Prime → q ∣ i → q = 3 ∨ q ∣ k)
    (P2 : ∀ q, q.Prime → q ∣ j → q = 3 ∨ q ∣ h) (h3 : 3 ∣ i) (h3hk : ¬ 3 ∣ h * k) :
    i = 3 * k ∧ j = 3 * h ∧ D = -3 * (h : ℤ) ^ 2 * k ^ 2 := by
  obtain ⟨a, rfl, rfl, ha, hD⟩ := disc_arith hh0 hk0 hhk E1 E2 Ci P1 P2
  have h3k : ¬ 3 ∣ k := fun h' => h3hk (dvd_mul_of_dvd_right h' h)
  have h3a : 3 ∣ a := (Nat.Prime.dvd_mul Nat.prime_three).1 h3 |>.resolve_left h3k
  obtain ⟨b, rfl⟩ := h3a
  have hb : ¬ 3 ∣ b := by
    rintro ⟨c, rfl⟩
    have h81 : (81 : ℤ) ∣ 27 * (h : ℤ) ^ 2 * k ^ 2 := ⟨-(c : ℤ) ^ 2 * D, by
      push_cast at hD; linear_combination -hD⟩
    have h3' : (3 : ℤ) ∣ ((h * k : ℕ) : ℤ) ^ 2 := by
      obtain ⟨e, he⟩ := h81
      exact ⟨e, by push_cast; linarith⟩
    exact h3hk (Int.natCast_dvd_natCast.1 (Int.prime_three.dvd_of_dvd_pow h3'))
  have hb1 : b = 1 := by
    by_contra hne
    obtain ⟨q, hq, hqb⟩ := Nat.exists_prime_and_dvd hne
    have := ha q hq (dvd_mul_of_dvd_right hqb 3)
    subst this
    exact hb hqb
  subst hb1
  refine ⟨by ring, by ring, ?_⟩
  push_cast at hD
  linarith

section Field

variable {K : Type*} [Field K] [NumberField K]

/-- `X³ - hk²` is irreducible over `ℚ`. -/
theorem irreducible_X_pow_three_sub_hk {h k : ℕ} (hh : Squarefree h) (hk : Squarefree k)
    (hhk : h.Coprime k) (h1 : 1 < h * k) :
    Irreducible (X ^ 3 - C (((h * k ^ 2 : ℕ) : ℤ) : ℚ) : ℚ[X]) := by
  have := Monic.irreducible_map_of_natDegree_eq_three (K := ℚ)
    (g := (X ^ 3 - C ((h * k ^ 2 : ℕ) : ℤ) : ℤ[X])) (by monicity!) (by compute_degree!)
    fun r hr => by
      rw [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hr
      have h' : r.natAbs ^ 3 = h * k ^ 2 := by
        have := congrArg Int.natAbs hr
        rwa [Int.natAbs_pow, Int.natAbs_natCast] at this
      exact not_cube hh hk hhk h1 _ h'
  simpa using this

/-- The common setup for a root `α` of an irreducible `X³ - m` generating `K`. -/
theorem setup' {m : ℤ} (hirr : Irreducible (X ^ 3 - C (m : ℚ) : ℚ[X])) {α : K}
    (hα : α ^ 3 = m) (hgen : Algebra.adjoin ℚ {α} = ⊤) :
    ∃ θ : 𝓞 K, (θ : K) = α ∧ θ ^ 3 = (m : 𝓞 K) ∧ minpoly ℤ θ = X ^ 3 - C m ∧
      (minpoly ℚ α).natDegree = 3 ∧ Module.finrank ℚ K = 3 := by
  have hint : IsIntegral ℤ α :=
    ⟨X ^ 3 - C m, by monicity!, by rw [eval₂_sub, eval₂_X_pow, eval₂_C, hα]; simp⟩
  let θ : 𝓞 K := ⟨α, hint⟩
  have hminQ : minpoly ℚ α = X ^ 3 - C (m : ℚ) :=
    (minpoly.eq_of_irreducible_of_monic hirr (by simp [hα]) (by monicity!)).symm
  have hdeg : (minpoly ℚ α).natDegree = 3 := by rw [hminQ]; compute_degree!
  have hminZ : minpoly ℤ θ = X ^ 3 - C m := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _)
    rw [← RingOfIntegers.minpoly_coe]
    change map (algebraMap ℤ ℚ) (minpoly ℤ α) = _
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, hminQ]
    simp [Polynomial.map_sub]
  refine ⟨θ, rfl, ?_, hminZ, hdeg, ?_⟩
  · apply RingOfIntegers.ext
    change (algebraMap (𝓞 K) K) (θ ^ 3) = _
    rw [map_pow]
    have h1 : ((m : 𝓞 K) : K) = (m : K) := map_intCast (algebraMap (𝓞 K) K) m
    rw [h1]
    exact hα
  · rw [(PowerBasis.ofAdjoinEqTop' (Algebra.IsIntegral.isIntegral (R := ℚ) α) hgen).finrank,
      PowerBasis.ofAdjoinEqTop'_dim, hdeg]

theorem three_dvd_cube_sub (m : ℤ) : (3 : ℤ) ∣ m ^ 3 - m := by
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd (m ^ 3 - m) 3).1 (by
    push_cast
    generalize (m : ZMod 3) = y
    revert y
    decide)
  exact_mod_cast this

open TauCeti.NumberField in
/-- Dedekind's criterion at `3` for `X³ - m ≡ (X - m)³ (mod 3)`: `3` divides the index of `ℤ[θ]`
exactly when `9 ∣ m³ - m`. -/
theorem three_dvd_index_iff (t : IntegralPrimitiveElement K) {m : ℤ}
    (hmin : minpoly ℤ t.1 = X ^ 3 - C m) : 3 ∣ t.index ↔ (9 : ℤ) ∣ m ^ 3 - m := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨T, hT⟩ := three_dvd_cube_sub m
  have hH : C ((3 : ℕ) : ℤ) * (C m * X ^ 2 - C (m ^ 2) * X + C T) =
      minpoly ℤ t.1 - ∏ _i : Unit, (X - C m) ^ 3 := by
    rw [hmin]
    simp only [Finset.univ_unique, Finset.prod_singleton]
    have : C T * 3 = C m ^ 3 - C m := by
      rw [← C_pow, ← C_sub, hT, C_mul, mul_comm, map_ofNat C 3]
    rw [show (C ((3 : ℕ) : ℤ) : ℤ[X]) = 3 from map_ofNat C 3, C_pow]
    linear_combination this
  have hΦ : ∀ _i : Unit, (X - C m).map (Int.castRingHom (ZMod 3)) = X - C (m : ZMod 3) := by
    intro _; simp
  have hirr : Irreducible (X - C (m : ZMod 3)) := irreducible_X_sub_C _
  have hdvd : (X - C (m : ZMod 3)) ∣ (C m * X ^ 2 - C (m ^ 2) * X + C T).map
      (Int.castRingHom (ZMod 3)) ↔ (9 : ℤ) ∣ m ^ 3 - m := by
    rw [dvd_iff_isRoot]
    simp only [IsRoot, eval_map, eval₂_add, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow]
    simp only [eq_intCast]
    push_cast
    rw [show (m : ZMod 3) * (m : ZMod 3) ^ 2 - (m : ZMod 3) ^ 2 * (m : ZMod 3) + (T : ZMod 3) =
      (T : ZMod 3) by ring, ZMod.intCast_zmod_eq_zero_iff_dvd, hT]
    constructor
    · rintro ⟨c, rfl⟩; exact ⟨c, by push_cast; ring⟩
    · rintro ⟨c, hc⟩; exact ⟨c, by push_cast; linarith⟩
  constructor
  · intro h3
    by_contra hn
    exact t.not_dvd_index_of_forall_eq_one_or_not_dvd_map (ι := Unit)
      (φ := fun _ => X - C (m : ZMod 3)) (e := fun _ => 3) (Φ := fun _ => X - C m)
      (fun _ => hirr) (fun _ => monic_X_sub_C _) (fun a b _ => rfl) (fun _ => by norm_num) hΦ
      hH (fun _ => Or.inr (fun hd => hn (hdvd.1 hd))) h3
  · intro h9
    exact t.dvd_index_of_ne_one_of_dvd_map (ι := Unit) (φ := fun _ => X - C (m : ZMod 3))
      (e := fun _ => 3) (Φ := fun _ => X - C m) () hirr hΦ hH (by norm_num) (by norm_num)
      (hdvd.2 h9)

theorem nine_dvd_iff (m : ℕ) (h3 : ¬ 3 ∣ m) :
    (9 : ℤ) ∣ (m : ℤ) ^ 3 - m ↔ m % 9 = 1 ∨ m % 9 = 8 := by
  rw [show (9 : ℤ) = ((9 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [← ZMod.natCast_mod m 9]
  have h3' : ¬ 3 ∣ m % 9 := fun h => h3 ((Nat.dvd_mod_iff (by norm_num)).1 h)
  have : m % 9 < 9 := Nat.mod_lt _ (by norm_num)
  generalize m % 9 = r at h3' this ⊢
  interval_cases r <;> simp_all <;> decide

theorem not_three_dvd_of_mod_nine {m : ℕ} (hm : m % 9 = 1 ∨ m % 9 = 8) : ¬ 3 ∣ m := by
  intro h
  have := (Nat.dvd_mod_iff (show 3 ∣ 9 by norm_num)).2 h
  rcases hm with hm | hm <;> rw [hm] at this <;> norm_num at this

/-- The second generator `α² / k` (a root of `x³ = h²k`) of a pure cubic field. -/
theorem second_root {h k : ℕ} (hh0 : 0 < h) (hk0 : 0 < k) {α : K} (hα : α ^ 3 = h * k ^ 2)
    (hgen : Algebra.adjoin ℚ {α} = ⊤) :
    (α ^ 2 / k) ^ 3 = (h : K) ^ 2 * k ∧ (α ^ 2 / k) ^ 2 = h * α ∧
      Algebra.adjoin ℚ {α ^ 2 / k} = ⊤ := by
  have hk : (k : K) ≠ 0 := by exact_mod_cast hk0.ne'
  have e1 : (α ^ 2 / k) ^ 3 = (h : K) ^ 2 * k := by
    field_simp
    linear_combination (α ^ 3 + h * k ^ 2) * hα
  have e2 : (α ^ 2 / k) ^ 2 = h * α := by
    field_simp
    linear_combination α * hα
  refine ⟨e1, e2, ?_⟩
  have hh : (h : K) ≠ 0 := by exact_mod_cast hh0.ne'
  rw [eq_top_iff, ← hgen, Algebra.adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe]
  have : α = algebraMap ℚ K (1 / h) * (α ^ 2 / k) ^ 2 := by
    rw [e2, map_div₀, map_one, map_natCast]
    field_simp
  have hmem : algebraMap ℚ K (1 / h) * (α ^ 2 / k) ^ 2 ∈ Algebra.adjoin ℚ {α ^ 2 / (k : K)} :=
    Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton ℚ _) _)
  rwa [← this] at hmem

open TauCeti.NumberField in
/-- The index of `ℤ[θ]`, `θ³ = hk²`, is prime to `h`, and its prime divisors are `3` or divide
`k`. -/
theorem index_facts (t : IntegralPrimitiveElement K) {h k : ℕ} (hh : Squarefree h)
    (hhk : h.Coprime k) (hmin : minpoly ℤ t.1 = X ^ 3 - C ((h * k ^ 2 : ℕ) : ℤ)) :
    t.index.Coprime h ∧ ∀ q, q.Prime → q ∣ t.index → q = 3 ∨ q ∣ k := by
  have Ci : t.index.Coprime h := by
    refine Nat.coprime_of_dvd fun q hq hqi hqh => ?_
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨h', rfl⟩ := hqh
    refine not_dvd_index_of_eq_mul (p := q) (u := (h' * k ^ 2 : ℕ)) t hmin (by push_cast; ring)
      ?_ hqi
    intro hu
    have hu' : q ∣ h' * k ^ 2 := by exact_mod_cast hu
    rcases (Nat.Prime.dvd_mul hq).1 hu' with hh' | hk'
    · obtain ⟨c, rfl⟩ := hh'
      exact hq.one_lt.ne' (Nat.isUnit_iff.1 (hh q ⟨c, by ring⟩))
    · have hqk := hq.dvd_of_dvd_pow hk'
      exact hq.not_dvd_one (hhk ▸ Nat.dvd_gcd (dvd_mul_right q h') hqk)
  refine ⟨Ci, fun q hq hqi => ?_⟩
  by_contra hne
  rw [not_or] at hne
  have hqh : ¬ q ∣ h := fun hqh => hq.not_dvd_one (Ci ▸ Nat.dvd_gcd hqi hqh)
  refine t.not_dvd_index_of_not_dvd_discr_minpoly (p := q) ?_ hqi
  rw [hmin, discr_X_pow_three_sub]
  intro hq'
  have h27 : q ∣ 27 * (h * k ^ 2) ^ 2 := by
    have := Int.natAbs_dvd_natAbs.mpr hq'
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  rcases (Nat.Prime.dvd_mul hq).1 h27 with h3 | hm
  · have : q ∣ 3 := hq.dvd_of_dvd_pow (n := 3) (by norm_num; exact h3)
    exact hne.1 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 this)
  · rcases (Nat.Prime.dvd_mul hq).1 (hq.dvd_of_dvd_pow hm) with hqh' | hqk
    · exact hqh hqh'
    · exact hne.2 (hq.dvd_of_dvd_pow hqk)

end Field

end Aux.hard_purecubic_int

namespace Aux.hard_purecubic_int

open Aux.hard_purecubic TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K]

theorem index_mul_mem (t : IntegralPrimitiveElement K) (z : 𝓞 K) :
    (t.index : 𝓞 K) * z ∈ Algebra.adjoin ℤ {t.1} := by
  have := (t.nsmul_mkQ_eq_zero_iff t.index z).1 (by rw [t.index_def]; exact card_nsmul_eq_zero')
  exact this

/-- The core of Dedekind's computation: with `c = 1` if `m ≢ ±1 (mod 9)` and `c = 3` otherwise,
`c² disc K = -27h²k²`, and `ck · 𝓞 K ⊆ ℤ[α]`, `ch · 𝓞 K ⊆ ℤ[α²/k]`. -/
theorem core {h k : ℕ} (hh : Squarefree h) (hk : Squarefree k) (hhk : h.Coprime k)
    (h1 : 1 < h * k) {α : K} (hα : α ^ 3 = h * k ^ 2) (hgen : Algebra.adjoin ℚ {α} = ⊤) :
    ∃ θ θ' : 𝓞 K, (θ : K) = α ∧ (θ' : K) = α ^ 2 / k ∧ (minpoly ℚ α).natDegree = 3 ∧
      ∃ c : ℕ, (c = 1 ∧ ¬ (h * k ^ 2 % 9 = 1 ∨ h * k ^ 2 % 9 = 8) ∨
          c = 3 ∧ (h * k ^ 2 % 9 = 1 ∨ h * k ^ 2 % 9 = 8)) ∧
        (c : ℤ) ^ 2 * discr K = -27 * (h : ℤ) ^ 2 * k ^ 2 ∧
        ∀ z : 𝓞 K, ((c * k : ℕ) : 𝓞 K) * z ∈ Algebra.adjoin ℤ {θ} ∧
          ((c * h : ℕ) : 𝓞 K) * z ∈ Algebra.adjoin ℤ {θ'} := by
  have hh0 : 0 < h := Nat.pos_of_ne_zero (by rintro rfl; simp at h1)
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at h1)
  obtain ⟨e1, -, hgen'⟩ := second_root hh0 hk0 hα hgen
  obtain ⟨θ, hθα, -, hmin, hdeg, -⟩ := setup' (m := ((h * k ^ 2 : ℕ) : ℤ))
    (irreducible_X_pow_three_sub_hk hh hk hhk h1) (by push_cast; exact hα) hgen
  obtain ⟨θ', hθ'α, -, hmin', -, -⟩ := setup' (m := ((k * h ^ 2 : ℕ) : ℤ))
    (irreducible_X_pow_three_sub_hk hk hh hhk.symm (by rwa [mul_comm])) (by push_cast; rw [e1]; ring)
    hgen'
  let t : IntegralPrimitiveElement K := ⟨θ, hθα ▸ hgen⟩
  let t' : IntegralPrimitiveElement K := ⟨θ', hθ'α ▸ hgen'⟩
  obtain ⟨Ci, P1⟩ := index_facts t hh hhk hmin
  obtain ⟨Cj, P2⟩ := index_facts t' hk hhk.symm hmin'
  have E1 : -27 * ((h : ℤ) * k ^ 2) ^ 2 = (t.index : ℤ) ^ 2 * discr K := by
    have hd := t.discr_minpoly_eq_index_sq_mul_discr
    rw [show t.1 = θ from rfl, hmin, discr_X_pow_three_sub] at hd
    push_cast at hd
    exact hd
  have E2 : -27 * ((h : ℤ) ^ 2 * k) ^ 2 = (t'.index : ℤ) ^ 2 * discr K := by
    have hd := t'.discr_minpoly_eq_index_sq_mul_discr
    rw [show t'.1 = θ' from rfl, hmin', discr_X_pow_three_sub] at hd
    push_cast at hd
    linear_combination hd
  have h3i := three_dvd_index_iff t hmin
  refine ⟨θ, θ', hθα, hθ'α, hdeg, ?_⟩
  by_cases hm9 : h * k ^ 2 % 9 = 1 ∨ h * k ^ 2 % 9 = 8
  · have h3m := not_three_dvd_of_mod_nine hm9
    have h9 := (nine_dvd_iff _ h3m).2 hm9
    push_cast at h3i h9
    have h3hk : ¬ 3 ∣ h * k := fun h' => h3m (h'.trans ⟨k, by ring⟩)
    obtain ⟨hi, hj, hD⟩ := disc_arith_three hh0 hk0 hhk E1 E2 Ci P1 P2 (h3i.2 h9) h3hk
    refine ⟨3, Or.inr ⟨rfl, hm9⟩, by rw [hD]; ring, fun z => ⟨?_, ?_⟩⟩
    · rw [← hi]; exact index_mul_mem t z
    · rw [← hj]; exact index_mul_mem t' z
  · have h3 : ¬ 3 ∣ t.index ∨ ¬ 3 ∣ t'.index := by
      by_cases h3h : 3 ∣ h
      · exact Or.inl fun h3 => Nat.prime_three.not_dvd_one (Ci ▸ Nat.dvd_gcd h3 h3h)
      by_cases h3k : 3 ∣ k
      · exact Or.inr fun h3 => Nat.prime_three.not_dvd_one (Cj ▸ Nat.dvd_gcd h3 h3k)
      have h3m : ¬ 3 ∣ h * k ^ 2 := by
        intro h'
        rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h' with h'' | h''
        · exact h3h h''
        · exact h3k (Nat.prime_three.dvd_of_dvd_pow h'')
      have hn9 := mt (nine_dvd_iff _ h3m).1 hm9
      push_cast at h3i hn9
      exact Or.inl fun h3 => hn9 (h3i.1 h3)
    obtain ⟨hi, hj, hD⟩ := disc_arith_one hh0 hk0 hhk E1 E2 Ci P1 P2 h3
    refine ⟨1, Or.inl ⟨rfl, hm9⟩, by rw [hD]; ring, fun z => ⟨?_, ?_⟩⟩
    · rw [one_mul, ← hi]; exact index_mul_mem t z
    · rw [one_mul, ← hj]; exact index_mul_mem t' z

/-- Coefficients with respect to `1, α, α²` are unique when `α` has degree `3`. -/
theorem coeff_unique {α : K} (hdeg : (minpoly ℚ α).natDegree = 3) {r0 r1 r2 s0 s1 s2 : ℚ}
    (h : (r0 : K) + r1 * α + r2 * α ^ 2 = s0 + s1 * α + s2 * α ^ 2) :
    r0 = s0 ∧ r1 = s1 ∧ r2 = s2 := by
  set p : ℚ[X] := C (r0 - s0) + C (r1 - s1) * X + C (r2 - s2) * X ^ 2 with hp
  have hroot : aeval α p = 0 := by
    simp only [hp, map_add, map_mul, map_pow, aeval_C, aeval_X, eq_ratCast]
    push_cast
    linear_combination h
  have hp0 : p = 0 := by
    by_contra hne
    have h1 := minpoly.degree_le_of_ne_zero ℚ α hne hroot
    have h2 : p.degree ≤ 2 := by rw [hp]; compute_degree
    have h3 : (minpoly ℚ α).degree = 3 := by
      rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero
        (Algebra.IsIntegral.isIntegral (R := ℚ) α)), hdeg]; rfl
    have := h1.trans h2
    rw [h3] at this
    exact absurd this (by decide)
  have c0 := congrArg (coeff · 0) hp0
  have c1 := congrArg (coeff · 1) hp0
  have c2 := congrArg (coeff · 2) hp0
  simp only [hp, coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow, coeff_zero] at c0 c1 c2
  norm_num at c0 c1 c2
  refine ⟨by linarith, by linarith, by linarith⟩

omit [NumberField K] in
/-- Elements of `ℤ[θ]`, `θ³ = m`, are `a + bθ + cθ²` with integers `a, b, c`. -/
theorem adjoin_coeffs {θ : 𝓞 K} {m : ℤ} (hθ : θ ^ 3 = (m : 𝓞 K)) {x : 𝓞 K}
    (hx : x ∈ Algebra.adjoin ℤ {θ}) : ∃ a b c : ℤ, x = a + b * θ + c * θ ^ 2 := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    exact ⟨0, 1, 0, by rw [hx]; push_cast; ring⟩
  | algebraMap r => exact ⟨r, 0, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, c, rfl⟩ := hx
    obtain ⟨a', b', c', rfl⟩ := hy
    exact ⟨a + a', b + b', c + c', by push_cast; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, c, rfl⟩ := hx
    obtain ⟨a', b', c', rfl⟩ := hy
    refine ⟨a * a' + m * (b * c' + c * b'), a * b' + b * a' + m * c * c',
      a * c' + b * b' + c * a', ?_⟩
    push_cast
    linear_combination (b * c' + c * b' + c * c' * θ) * hθ

/-- A `ℤ`-basis `1, θ, v` of `𝓞 K` from a spanning statement, when `v = e₀ + e₁α + dα²` with
`d ≠ 0` and `α` of degree `3`. -/
theorem exists_basis {α : K} (hdeg : (minpoly ℚ α).natDegree = 3) {θ v : 𝓞 K}
    (hθ : (θ : K) = α) {e0 e1 d : ℚ} (hd : d ≠ 0) (hv : (v : K) = e0 + e1 * α + d * α ^ 2)
    (hspan : ∀ z : 𝓞 K, ∃ a b c : ℤ, (z : K) = a + b * α + c * (v : K)) :
    ∃ B : Basis (Fin 3) ℤ (𝓞 K), (B 0 : K) = 1 ∧ (B 1 : K) = α ∧ (B 2 : K) = v := by
  let w : Fin 3 → 𝓞 K := ![1, θ, v]
  have hli : LinearIndependent ℤ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hK := congrArg (algebraMap (𝓞 K) K) hg
    simp only [Fin.sum_univ_three, w, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, map_add, zsmul_eq_mul] at hK
    change (g 0 : K) * 1 + g 1 * (θ : K) + g 2 * (v : K) = 0 at hK
    rw [hθ, hv] at hK
    obtain ⟨h0, h1, h2⟩ := coeff_unique (r0 := g 0 + g 2 * e0) (r1 := g 1 + g 2 * e1)
      (r2 := g 2 * d) (s0 := 0) (s1 := 0) (s2 := 0) hdeg (by push_cast; linear_combination hK)
    have g2 : (g 2 : ℚ) = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact h
      · exact absurd h hd
    have g2' : g 2 = 0 := by exact_mod_cast g2
    rw [g2, zero_mul, add_zero] at h0 h1
    intro i
    fin_cases i
    · exact_mod_cast h0
    · exact_mod_cast h1
    · exact g2'
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range w) := by
    intro z _
    obtain ⟨a, b, c, hz⟩ := hspan z
    have : z = a • w 0 + b • w 1 + c • w 2 := by
      apply RingOfIntegers.ext
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, zsmul_eq_mul]
      have hc : ∀ n : ℤ, ((n : 𝓞 K) : K) = n := fun n => map_intCast (algebraMap (𝓞 K) K) n
      rw [hz]
      simp only [← hθ]
      push_cast
      simp only [hc]
      ring
    rw [this]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  refine ⟨Basis.mk hli hsp, ?_, ?_, ?_⟩ <;> simp [w, hθ]

/-- Dedekind's extra integer `β = (k² ± k²α + α²)/(3k)` when `m = hk² ≡ ±1 (mod 9)`. -/
theorem beta_isIntegral {h k : ℕ} {α : K} (hα : α ^ 3 = h * k ^ 2) (hk0 : 0 < k)
    (hk3 : ¬ 3 ∣ k) {s : ℤ} (hs : s = 1 ∨ s = -1) (hmod : ((h * k ^ 2 : ℕ) : ℤ) ≡ s [ZMOD 9]) :
    IsIntegral ℤ (((k : K) ^ 2 + s * k ^ 2 * α + α ^ 2) / (3 * k)) := by
  have hk3' : ¬ (3 : ℤ) ∣ k := fun h' => hk3 (Int.natCast_dvd_natCast.1 h')
  obtain ⟨y, hy⟩ : ∃ y : ℤ, (k : ℤ) ^ 2 = 1 + 3 * y := by
    have : ((k : ℤ) : ZMod 3) ≠ 0 := by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h3 : (((k : ℤ) ^ 2 - 1 : ℤ) : ZMod 3) = 0 := by
      push_cast at this ⊢
      generalize (k : ZMod 3) = z at this ⊢
      revert z
      decide
    obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 h3
    exact ⟨y, by push_cast at hy; linarith⟩
  obtain ⟨j, hj⟩ : ∃ j : ℤ, (h : ℤ) * k ^ 2 = s + 9 * j := by
    obtain ⟨j, hj⟩ := hmod.symm.dvd
    exact ⟨j, by push_cast at hj; linarith⟩
  set Q : ℤ := (k : ℤ) ^ 2 + s * h * k ^ 4 + (h : ℤ) ^ 2 - 3 * s * h * k ^ 2 with hQ
  have hQx : Q * ((k : ℤ) ^ 2) ^ 2 = ((k : ℤ) ^ 2) ^ 3 + s * ((h : ℤ) * k ^ 2) * ((k : ℤ) ^ 2) ^ 3 +
      ((h : ℤ) * k ^ 2) ^ 2 - 3 * s * ((h : ℤ) * k ^ 2) * ((k : ℤ) ^ 2) ^ 2 := by
    rw [hQ]; ring
  rw [hj, hy] at hQx
  have h27 : (27 : ℤ) ∣ Q * ((k : ℤ) ^ 2) ^ 2 := by
    rw [hy, hQx]
    rcases hs with rfl | rfl
    · exact ⟨3 * j ^ 2 - 3 * y * j + y ^ 2 + 2 * y ^ 3 + 9 * y ^ 3 * j, by ring⟩
    · exact ⟨3 * j ^ 2 + 3 * y * j + y ^ 2 + 2 * y ^ 3 - 9 * y ^ 3 * j, by ring⟩
  have hcop : IsCoprime (27 : ℤ) (((k : ℤ) ^ 2) ^ 2) := by
    have : IsCoprime (3 : ℤ) k := (Int.prime_three.coprime_iff_not_dvd).2 hk3'
    have := (this.pow (m := 3) (n := 4))
    simpa [← pow_mul] using this
  obtain ⟨Q0, hQ0⟩ := hcop.dvd_of_dvd_mul_right h27
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  set c1 : ℤ := y - 3 * s * j
  have hc1 : 3 * c1 = (k : ℤ) ^ 2 - s * h * k ^ 2 := by
    simp only [c1]; linear_combination -hy + s * hj + hs2
  refine ⟨X ^ 3 - C (k : ℤ) * X ^ 2 + C c1 * X - C (k * Q0), by monicity!, ?_⟩
  simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_X, eval₂_C]
  simp only [eq_intCast]
  have hkK : (k : K) ≠ 0 := by exact_mod_cast hk0.ne'
  have hc1K : (c1 : K) = ((k : K) ^ 2 - s * h * k ^ 2) / 3 := by
    rw [eq_div_iff (by norm_num)]
    exact_mod_cast (by linear_combination hc1 : (c1 : ℤ) * 3 = (k : ℤ) ^ 2 - s * h * k ^ 2)
  have hQK : ((k * Q0 : ℤ) : K) = k * ((k : K) ^ 2 + s * h * k ^ 4 + (h : K) ^ 2 -
      3 * s * h * k ^ 2) / 27 := by
    rw [eq_div_iff (by norm_num)]
    have : (Q : ℤ) = 27 * Q0 := hQ0
    rw [hQ] at this
    push_cast
    exact_mod_cast (by linear_combination -(k : ℤ) * this :
      (k : ℤ) * Q0 * 27 = k * ((k : ℤ) ^ 2 + s * h * k ^ 4 + (h : ℤ) ^ 2 - 3 * s * h * k ^ 2))
  rw [hc1K, hQK]
  set t : K := (k : K) ^ 2 + s * k ^ 2 * α + α ^ 2 with ht
  have key : t ^ 3 - 3 * k ^ 2 * t ^ 2 + 3 * k ^ 2 * ((k : K) ^ 2 - s * h * k ^ 2) * t -
      k ^ 4 * ((k : K) ^ 2 + s * h * k ^ 4 + (h : K) ^ 2 - 3 * s * h * k ^ 2) = 0 := by
    rw [ht]
    rcases hs with rfl | rfl
    · push_cast
      linear_combination (k ^ 6 + h * k ^ 2 + 3 * α * k ^ 4 + 3 * α ^ 2 * k ^ 2 + α ^ 3 : K) * hα
    · push_cast
      linear_combination (-k ^ 6 + h * k ^ 2 + 3 * α * k ^ 4 - 3 * α ^ 2 * k ^ 2 + α ^ 3 : K) * hα
  have hsplit : (t / (3 * k)) ^ 3 - (k : K) * (t / (3 * k)) ^ 2 +
      ((k : K) ^ 2 - s * h * k ^ 2) / 3 * (t / (3 * k)) -
      k * ((k : K) ^ 2 + s * h * k ^ 4 + (h : K) ^ 2 - 3 * s * h * k ^ 2) / 27 =
      (t ^ 3 - 3 * k ^ 2 * t ^ 2 + 3 * k ^ 2 * ((k : K) ^ 2 - s * h * k ^ 2) * t -
        k ^ 4 * ((k : K) ^ 2 + s * h * k ^ 4 + (h : K) ^ 2 - 3 * s * h * k ^ 2)) /
        (27 * k ^ 3) := by
    field_simp
    ring
  push_cast at hsplit ⊢
  rw [hsplit, key, zero_div]

end Aux.hard_purecubic_int

open Aux.hard_purecubic_int in
/-- **`X15`** — Marcus, Chapter 2, Exercise 41 (pp. 35–36), the discriminant.
Let `m = hk²` with `h, k` squarefree, coprime and `m > 1` (so `m` is cubefree and not a cube),
and let `K` be generated by a root of `x³ = m`. Then `disc K = -3h²k²` if `m ≡ ±1 (mod 9)` and
`disc K = -27h²k²` otherwise. -/
theorem X15.disc {K : Type*} [Field K] [NumberField K] {h k : ℕ} (hh : Squarefree h)
    (hk : Squarefree k) (hhk : h.Coprime k) (h1 : 1 < h * k) {α : K} (hα : α ^ 3 = h * k ^ 2)
    (hgen : Algebra.adjoin ℚ {α} = ⊤) :
    discr K = if h * k ^ 2 % 9 = 1 ∨ h * k ^ 2 % 9 = 8 then -3 * (h : ℤ) ^ 2 * k ^ 2
      else -27 * (h : ℤ) ^ 2 * k ^ 2 := by
  obtain ⟨-, -, -, -, -, c, hc, hD, -⟩ := core hh hk hhk h1 hα hgen
  rcases hc with ⟨rfl, hm⟩ | ⟨rfl, hm⟩
  · simp only [hm, ↓reduceIte]; push_cast at hD; linarith
  · simp only [hm, ↓reduceIte]; push_cast at hD; linarith

open Aux.hard_purecubic_int Aux.hard_purecubic in
/-- **`X15`** — Marcus, Chapter 2, Exercise 41 (pp. 35–36), the integral bases.
For `m = hk²` as in `X15.disc` and `K` generated by a root `α` of `x³ = m`:
if `m ≢ ±1 (mod 9)`, then `1, α, α²/k` is a `ℤ`-basis of `𝓞 K`; if `m ≡ s (mod 9)` with
`s = ±1`, then `1, α, (k² + s k² α + α²)/(3k)` is a `ℤ`-basis of `𝓞 K`. -/
theorem X15.basis {K : Type*} [Field K] [NumberField K] {h k : ℕ} (hh : Squarefree h)
    (hk : Squarefree k) (hhk : h.Coprime k) (h1 : 1 < h * k) {α : K} (hα : α ^ 3 = h * k ^ 2)
    (hgen : Algebra.adjoin ℚ {α} = ⊤) :
    (¬ (h * k ^ 2 % 9 = 1 ∨ h * k ^ 2 % 9 = 8) →
      ∃ B : Basis (Fin 3) ℤ (𝓞 K), (B 0 : K) = 1 ∧ (B 1 : K) = α ∧ (B 2 : K) = α ^ 2 / k) ∧
    (∀ s : ℤ, (s = 1 ∨ s = -1) → ((h * k ^ 2 : ℕ) : ℤ) ≡ s [ZMOD 9] →
      ∃ B : Basis (Fin 3) ℤ (𝓞 K), (B 0 : K) = 1 ∧ (B 1 : K) = α ∧
        (B 2 : K) = ((k : K) ^ 2 + s * k ^ 2 * α + α ^ 2) / (3 * k)) := by
  have hh0 : 0 < h := Nat.pos_of_ne_zero (by rintro rfl; simp at h1)
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at h1)
  have hkK : (k : K) ≠ 0 := by exact_mod_cast hk0.ne'
  have hhK : (h : K) ≠ 0 := by exact_mod_cast hh0.ne'
  obtain ⟨e1, e2, -⟩ := second_root hh0 hk0 hα hgen
  obtain ⟨θ, θ', hθα, hθ'α, hdeg, c, hc, -, hmem⟩ := core hh hk hhk h1 hα hgen
  have hθ3 : θ ^ 3 = (((h * k ^ 2 : ℕ) : ℤ) : 𝓞 K) := by
    apply RingOfIntegers.ext
    simp only [map_pow, map_intCast]
    simp only [hθα, hα]; push_cast; ring
  have hθ'3 : θ' ^ 3 = (((k * h ^ 2 : ℕ) : ℤ) : 𝓞 K) := by
    apply RingOfIntegers.ext
    simp only [map_pow, map_intCast]
    simp only [hθ'α, e1]; push_cast; ring
  have hcK : ∀ n : ℤ, ((n : 𝓞 K) : K) = n := fun n => map_intCast (algebraMap (𝓞 K) K) n
  have hkh : IsCoprime (k : ℤ) (h : ℤ) := Nat.isCoprime_iff_coprime.2 hhk.symm
  -- From `c k z ∈ ℤ[α]` and `c h z ∈ ℤ[α²/k]`: `c k z = k a₀ + k b₀ α + c₂ α²`.
  have hdecomp : ∀ z : 𝓞 K, ∃ a₀ b₀ c₂ : ℤ,
      (c : K) * k * z = k * a₀ + k * b₀ * α + c₂ * α ^ 2 := by
    intro z
    obtain ⟨a, b, c₂, hz1⟩ := adjoin_coeffs hθ3 (hmem z).1
    obtain ⟨a', b', c', hz2⟩ := adjoin_coeffs hθ'3 (hmem z).2
    have hz1K := congrArg (algebraMap (𝓞 K) K) hz1
    have hz2K := congrArg (algebraMap (𝓞 K) K) hz2
    simp only [map_mul, map_add, map_pow, map_natCast, map_intCast] at hz1K hz2K
    simp only [← RingOfIntegers.coe_eq_algebraMap] at hz1K hz2K
    rw [hθα] at hz1K
    rw [hθ'α, e2] at hz2K
    push_cast at hz1K hz2K
    have hcmp : ((h * a : ℤ) : ℚ) + ((h * b : ℤ) : ℚ) * α + ((h * c₂ : ℤ) : ℚ) * α ^ 2 =
        (((k * a' : ℤ) : ℚ) : K) + ((k * h * c' : ℤ) : ℚ) * α + ((b' : ℤ) : ℚ) * α ^ 2 := by
      have hy : (k : K) * (α ^ 2 / k) = α ^ 2 := by field_simp
      push_cast
      linear_combination -(h : K) * hz1K + (k : K) * hz2K + (b' : K) * hy
    obtain ⟨ea, eb, -⟩ := coeff_unique hdeg hcmp
    have ea' : (h : ℤ) * a = k * a' := by exact_mod_cast ea
    have eb' : (h : ℤ) * b = k * h * c' := by exact_mod_cast eb
    obtain ⟨a₀, rfl⟩ : (k : ℤ) ∣ a := hkh.dvd_of_dvd_mul_left ⟨a', by rw [← ea']⟩
    have hb : b = k * c' := by
      have hh0' : (h : ℤ) ≠ 0 := by exact_mod_cast hh0.ne'
      apply mul_left_cancel₀ hh0'
      linear_combination eb'
    refine ⟨a₀, c', c₂, ?_⟩
    rw [hz1K, hb]
    push_cast
    ring
  refine ⟨fun hm => ?_, fun s hs hmod => ?_⟩
  · rcases hc with ⟨rfl, -⟩ | ⟨-, hm'⟩
    swap; · exact absurd hm' hm
    suffices hsp : ∀ z : 𝓞 K, ∃ a b c : ℤ, (z : K) = a + b * α + c * (θ' : K) by
      obtain ⟨B, e0, e1, e2⟩ := exists_basis hdeg hθα (e0 := 0) (e1 := 0) (d := 1 / k)
        (by positivity) (by rw [hθ'α]; push_cast; ring) hsp
      exact ⟨B, e0, e1, e2.trans hθ'α⟩
    intro z
    obtain ⟨a₀, b₀, c₂, hz⟩ := hdecomp z
    refine ⟨a₀, b₀, c₂, ?_⟩
    rw [hθ'α]
    push_cast at hz
    field_simp
    linear_combination hz
  · have hm9 : h * k ^ 2 % 9 = 1 ∨ h * k ^ 2 % 9 = 8 := by
      unfold Int.ModEq at hmod
      rcases hs with rfl | rfl <;> omega
    rcases hc with ⟨-, hm'⟩ | ⟨rfl, -⟩
    · exact absurd hm9 hm'
    have h3m := not_three_dvd_of_mod_nine hm9
    have hk3 : ¬ 3 ∣ k := fun h' => h3m (h'.trans ⟨h * k, by ring⟩)
    set β : K := ((k : K) ^ 2 + s * k ^ 2 * α + α ^ 2) / (3 * k) with hβ
    let v : 𝓞 K := ⟨β, beta_isIntegral hα hk0 hk3 hs hmod⟩
    have hv : (v : K) = β := rfl
    refine exists_basis hdeg hθα (v := v) (e0 := k / 3) (e1 := s * k / 3) (d := 1 / (3 * k))
      (by positivity) (by rw [hv, hβ]; push_cast; field_simp) fun z => ?_
    obtain ⟨a₀, b₀, c₂, hz⟩ := hdecomp z
    push_cast at hz
    -- `u = z - c₂ β = A/3 + (B/3) α`.
    set A : ℤ := a₀ - c₂ * k
    set B : ℤ := b₀ - c₂ * s * k
    set u : 𝓞 K := z - c₂ * v
    have hu : (u : K) = ((A / 3 : ℚ) : K) + ((B / 3 : ℚ) : K) * α + ((0 : ℚ) : K) * α ^ 2 := by
      simp only [u, A, B, map_sub, map_mul, hcK]
      simp only [← RingOfIntegers.coe_eq_algebraMap, hv, hβ]
      push_cast
      field_simp
      linear_combination hz
    have hu1 : ((u + 1 : 𝓞 K) : K) =
        (((A + 3) / 3 : ℚ) : K) + ((B / 3 : ℚ) : K) * α + ((0 : ℚ) : K) * α ^ 2 := by
      rw [RingOfIntegers.coe_eq_algebraMap, map_add, map_one, ← RingOfIntegers.coe_eq_algebraMap, hu]
      push_cast; ring
    have hx : α ^ 3 = (((h * k ^ 2 : ℕ) : ℚ) : K) := by rw [hα]; push_cast; ring
    have n1 := norm_eq hx hdeg hgen (A / 3) (B / 3) 0
    have n2 := norm_eq hx hdeg hgen ((A + 3) / 3) (B / 3) 0
    rw [← hu, ← Algebra.coe_norm_int] at n1
    rw [← hu1, ← Algebra.coe_norm_int] at n2
    have N1 : 27 * Algebra.norm ℤ u = A ^ 3 + (h * k ^ 2 : ℕ) * B ^ 3 := by
      have : ((27 * Algebra.norm ℤ u : ℤ) : ℚ) = ((A ^ 3 + (h * k ^ 2 : ℕ) * B ^ 3 : ℤ) : ℚ) := by
        push_cast; rw [n1]; push_cast; ring
      exact_mod_cast this
    have N2 : 27 * Algebra.norm ℤ (u + 1) = (A + 3) ^ 3 + (h * k ^ 2 : ℕ) * B ^ 3 := by
      have : ((27 * Algebra.norm ℤ (u + 1) : ℤ) : ℚ) =
          (((A + 3) ^ 3 + (h * k ^ 2 : ℕ) * B ^ 3 : ℤ) : ℚ) := by
        push_cast; rw [n2]; push_cast; ring
      exact_mod_cast this
    have h3A : (3 : ℤ) ∣ A := by
      apply Int.prime_three.dvd_of_dvd_pow (n := 2)
      exact ⟨Algebra.norm ℤ (u + 1) - Algebra.norm ℤ u - A - 1,
        mul_left_cancel₀ (by norm_num : (9 : ℤ) ≠ 0) (by linear_combination N1 - N2)⟩
    obtain ⟨A₁, hA₁⟩ := h3A
    have h3B : (3 : ℤ) ∣ B := by
      have h27 : (3 : ℤ) ∣ ((h * k ^ 2 : ℕ) : ℤ) * B ^ 3 :=
        ⟨9 * (Algebra.norm ℤ u - A₁ ^ 3), by rw [hA₁] at N1; linear_combination -N1⟩
      rcases Int.prime_three.dvd_or_dvd h27 with h' | h'
      · exact absurd (Int.natCast_dvd_natCast.1 h') h3m
      · exact Int.prime_three.dvd_of_dvd_pow h'
    obtain ⟨B₁, hB₁⟩ := h3B
    refine ⟨A₁, B₁, c₂, ?_⟩
    have : (z : K) = u + c₂ * v := by simp [u]
    rw [this, hu, hv]
    push_cast
    rw [show (A : K) = 3 * A₁ by exact_mod_cast hA₁, show (B : K) = 3 * B₁ by exact_mod_cast hB₁]
    ring

end Marcus
