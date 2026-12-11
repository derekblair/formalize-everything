/-
Marcus, *Number Fields*, Chapter 2: rings of integers of cyclotomic fields
(Theorem 10 with its two lemmas, and Corollary 2 to Theorem 12).

Representation (CONVENTIONS G3). Marcus's `ω = e^{2πi/m}` is a primitive `m`-th root of unity
`ζ` in an abstract field `K` with `[IsCyclotomicExtension {m} ℚ K]`, so `K = ℚ[ζ]`.
`𝔸 ∩ ℚ[ω]` is the set of `x : K` with `IsIntegral ℤ x`, and `ℤ[ω]` is `Algebra.adjoin ℤ {ζ}`.
`disc(ℤ[ω])` is `NumberField.discr K`, the discriminant of the ring of integers, which the first
part of each statement identifies with `ℤ[ζ]`.
-/
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.RingTheory.Trace.Basic

open Module NumberField Polynomial

namespace Marcus

namespace Aux.ch2b

variable {K : Type*} [Field K]

/-- An integral closure statement for `ℤ[ζ]`, restated elementwise. -/
theorem isIntegral_iff_mem_adjoin_of_isIntegralClosure {ζ : K}
    (h : IsIntegralClosure (Algebra.adjoin ℤ ({ζ} : Set K)) ℤ K) (x : K) :
    IsIntegral ℤ x ↔ x ∈ Algebra.adjoin ℤ ({ζ} : Set K) := by
  rw [IsIntegralClosure.isIntegral_iff (A := Algebra.adjoin ℤ ({ζ} : Set K))]
  constructor
  · rintro ⟨y, rfl⟩
    exact y.2
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

/-- `N(1 - ζ) = p` for a primitive `p^r`-th root of unity, `r ≥ 1`. -/
theorem norm_one_sub_zeta [NumberField K] {p : ℕ} [hp : Fact p.Prime] {r : ℕ} (hr : 1 ≤ r)
    [IsCyclotomicExtension {p ^ r} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ r)) :
    Algebra.norm ℚ (1 - ζ) = p := by
  have hpos : 0 < p ^ r := pow_pos hp.out.pos r
  have : NeZero (p ^ r) := ⟨hpos.ne'⟩
  have hn : finrank ℚ K = (p ^ r).totient := IsCyclotomicExtension.Rat.finrank (p ^ r) K
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rcases (show 2 < p ^ (k + 1) ∨ p ^ (k + 1) = 2 by
      have h2 : 2 ≤ p ^ (k + 1) :=
        le_trans hp.out.two_le (Nat.le_self_pow (Nat.succ_ne_zero k) p)
      omega) with h | h
  · have h1 := hζ.sub_one_norm_eq_eval_cyclotomic h (cyclotomic.irreducible_rat hpos)
    rw [eval_one_cyclotomic_prime_pow] at h1
    have h2 : (1 : K) - ζ = algebraMap ℚ K (-1) * (ζ - 1) := by simp
    rw [h2, map_mul, Algebra.norm_algebraMap, h1, hn, (Nat.totient_even h).neg_one_pow, one_mul]
    simp
  · have hp2 : p = 2 := by
      refine (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp ?_
      rw [← h]
      exact dvd_pow_self p (Nat.succ_ne_zero k)
    subst hp2
    have hk : k = 0 := by
      by_contra hk
      have : 2 ^ 2 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    subst hk
    have hζ' : ζ = -1 := by
      simpa using hζ.eq_neg_one_of_two_right
    have h2 : (1 : K) - ζ = algebraMap ℚ K 2 := by
      rw [hζ']; norm_num
    rw [h2, Algebra.norm_algebraMap, hn]
    norm_num

/-- A unit of `𝓞 K` is a unit of `ℤ[ζ]` once `ℤ[ζ]` is known to contain every algebraic
integer of `K`. -/
theorem exists_unit_adjoin_of_unit {ζ : K}
    (hint : ∀ x : K, IsIntegral ℤ x ↔ x ∈ Algebra.adjoin ℤ ({ζ} : Set K)) (u : (𝓞 K)ˣ) :
    ∃ u' : (Algebra.adjoin ℤ ({ζ} : Set K))ˣ,
      ((u' : Algebra.adjoin ℤ ({ζ} : Set K)) : K) = ((u : 𝓞 K) : K) := by
  refine ⟨⟨⟨((u : 𝓞 K) : K), (hint _).mp (RingOfIntegers.isIntegral_coe _)⟩,
    ⟨(((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K), (hint _).mp (RingOfIntegers.isIntegral_coe _)⟩,
    ?_, ?_⟩, rfl⟩
  · apply Subtype.ext
    simp
  · apply Subtype.ext
    simp

end Aux.ch2b

open Aux.ch2b

/-- **`T10`** — Marcus, Theorem 10 (pp. 22–23).
Let `p` be prime, `r ≥ 1` and `ζ` a primitive `p^r`-th root of unity generating `K`. Then the
algebraic integers of `K = ℚ[ζ]` are exactly the elements of `ℤ[ζ]`, and the discriminant of this
ring is `± p^(p^(r-1)·(p r - r - 1))`. -/
theorem T10 {p : ℕ} [Fact p.Prime] {r : ℕ} (_hr : 1 ≤ r) {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {p ^ r} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ r)) :
    (∀ x : K, IsIntegral ℤ x ↔ x ∈ Algebra.adjoin ℤ ({ζ} : Set K)) ∧
      (NumberField.discr K = (p : ℤ) ^ (p ^ (r - 1) * (p * r - r - 1)) ∨
        NumberField.discr K = -(p : ℤ) ^ (p ^ (r - 1) * (p * r - r - 1))) := by
  refine ⟨isIntegral_iff_mem_adjoin_of_isIntegralClosure
    (IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton_of_prime_pow hζ), ?_⟩
  have h := IsCyclotomicExtension.Rat.discr_prime_pow p r K
  have hexp : (p - 1) * r - 1 = p * r - r - 1 := by
    rw [Nat.sub_mul, one_mul]
  rw [hexp] at h
  rcases neg_one_pow_eq_or ℤ ((p ^ r).totient / 2) with hs | hs
  · left
    rw [h, hs, one_mul]
  · right
    rw [h, hs, neg_one_mul]

/-- **`T10.L1`** — Marcus, Theorem 10, Lemma 1 (p. 22).
For a primitive `p^r`-th root of unity `ζ` (`r ≥ 1`) generating `K`: `N(1 - ζ) = p`, and
`(1 - ζ)^φ(p^r)` and `p` are associates in the ring `ℤ[ζ]`, i.e. they differ by a unit of
`ℤ[ζ]`. -/
theorem T10.L1 {p : ℕ} [hp : Fact p.Prime] {r : ℕ} (hr : 1 ≤ r) {K : Type*} [Field K]
    [NumberField K] [IsCyclotomicExtension {p ^ r} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (p ^ r)) :
    Algebra.norm ℚ (1 - ζ) = p ∧
      ∃ u : (Algebra.adjoin ℤ ({ζ} : Set K))ˣ,
        (1 - ζ) ^ (p ^ r).totient = ((u : Algebra.adjoin ℤ ({ζ} : Set K)) : K) * p := by
  refine ⟨norm_one_sub_zeta hr hζ, ?_⟩
  have hint := isIntegral_iff_mem_adjoin_of_isIntegralClosure
    (IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton_of_prime_pow hζ)
  have : NeZero (p ^ r) := ⟨(pow_pos hp.out.pos r).ne'⟩
  have hn : finrank ℚ K = (p ^ r).totient := IsCyclotomicExtension.Rat.finrank (p ^ r) K
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  -- the ideal `(p)` of `𝓞 K` is the `φ(p^r)`-th power of `(ζ - 1)`
  have hI := IsCyclotomicExtension.Rat.map_eq_span_zeta_sub_one_pow p k hζ
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow,
    Ideal.span_singleton_eq_span_singleton, hn] at hI
  obtain ⟨v, hv⟩ := hI
  obtain ⟨u, hu⟩ := exists_unit_adjoin_of_unit hint ((-1) ^ (p ^ (k + 1)).totient * v)
  refine ⟨u, ?_⟩
  rw [hu]
  have h2 := congrArg (fun z : 𝓞 K => (z : K)) hv
  simp only [eq_intCast, Int.cast_natCast] at h2
  push_cast at h2 ⊢
  change ((p : ℕ) : K) * (((v : (𝓞 K)ˣ) : 𝓞 K) : K) = (ζ - 1) ^ (p ^ (k + 1)).totient at h2
  rw [show (1 : K) - ζ = -(ζ - 1) by ring, neg_pow, ← h2]
  ring

/-- **`T10.L2`** — Marcus, Theorem 10, Lemma 2 (p. 22).
For a primitive `p^r`-th root of unity `ζ` (`r ≥ 1`) generating `K` and any algebraic integer
`α ∈ K`, the trace `T(α(1 - ζ))` is a rational integer divisible by `p`. -/
theorem T10.L2 {p : ℕ} [hp : Fact p.Prime] {r : ℕ} (hr : 1 ≤ r) {K : Type*} [Field K]
    [NumberField K] [IsCyclotomicExtension {p ^ r} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (p ^ r)) {α : K} (hα : IsIntegral ℤ α) :
    ∃ t : ℤ, Algebra.trace ℚ K (α * (1 - ζ)) = t ∧ (p : ℤ) ∣ t := by
  have : NeZero (p ^ r) := ⟨(pow_pos hp.out.pos r).ne'⟩
  have hζint : IsIntegral ℤ ζ := hζ.isIntegral (NeZero.pos _)
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.isIntegral_trace (L := ℚ) (hα.mul (isIntegral_one.sub hζint)))
  refine ⟨t, ht.symm.trans (eq_intCast _ t), ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [← IsCyclotomicExtension.Rat.zeta_sub_one_dvd_intCast_iff p k hζ]
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p ^ (k + 1)} ℚ K
  -- every conjugate of `1 - ζ` is a multiple of `1 - ζ` by an algebraic integer
  have hconj : ∀ σ : K ≃ₐ[ℚ] K, ∃ β : K, IsIntegral ℤ β ∧ σ (α * (1 - ζ)) = (ζ - 1) * β := by
    intro σ
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one (ξ := σ ζ) (by
      rw [← map_pow, hζ.pow_eq_one, map_one])
    refine ⟨-(σ α * ∑ j ∈ Finset.range i, ζ ^ j), ?_, ?_⟩
    · refine ((map_isIntegral_int σ hα).mul
        (IsIntegral.sum _ fun j _ => hζint.pow j)).neg
    · rw [map_mul, map_sub, map_one, ← hi]
      have := geom_sum_mul ζ i
      linear_combination (σ α) * this
  choose β hβint hβ using hconj
  have hsum := trace_eq_sum_automorphisms (K := ℚ) (α * (1 - ζ))
  rw [← ht, ← IsScalarTower.algebraMap_apply ℤ ℚ K] at hsum
  simp only [hβ] at hsum
  rw [← Finset.mul_sum] at hsum
  refine ⟨⟨∑ σ, β σ, IsIntegral.sum _ fun σ _ => hβint σ⟩, ?_⟩
  apply RingOfIntegers.ext
  simp only [RingOfIntegers.coe_eq_algebraMap, map_intCast]
  rw [← eq_intCast (algebraMap ℤ K), hsum]
  rfl

/-- **`T12.C2`** — Marcus, Corollary 2 to Theorem 12 (p. 26).
For any `m > 0` and a primitive `m`-th root of unity `ζ` generating `K`, the algebraic integers of
`K = ℚ[ζ]` are exactly the elements of `ℤ[ζ]`, and the discriminant of this ring is
`± m^φ(m) / ∏_{p ∣ m} p^(φ(m)/(p-1))` (the division is exact). -/
theorem T12.C2 {m : ℕ} [NeZero m] {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ m) :
    (∀ x : K, IsIntegral ℤ x ↔ x ∈ Algebra.adjoin ℤ ({ζ} : Set K)) ∧
      (∏ p ∈ m.primeFactors, (p : ℤ) ^ (m.totient / (p - 1))) ∣ (m : ℤ) ^ m.totient ∧
      (NumberField.discr K =
          (m : ℤ) ^ m.totient / ∏ p ∈ m.primeFactors, (p : ℤ) ^ (m.totient / (p - 1)) ∨
        NumberField.discr K =
          -((m : ℤ) ^ m.totient / ∏ p ∈ m.primeFactors, (p : ℤ) ^ (m.totient / (p - 1)))) := by
  refine ⟨isIntegral_iff_mem_adjoin_of_isIntegralClosure
    (IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton hζ), ?_, ?_⟩
  · have := Nat.prod_primeFactors_pow_totient_ediv_dvd (NeZero.pos m)
    exact_mod_cast this
  · have h := IsCyclotomicExtension.Rat.discr m K
    rcases neg_one_pow_eq_or ℤ (m.totient / 2) with hs | hs
    · left
      rw [h, hs, one_mul, Nat.cast_prod]
      simp only [Nat.cast_pow]
    · right
      rw [h, hs, neg_one_mul, Nat.cast_prod]
      simp only [Nat.cast_pow]

namespace Aux.ch2b

variable {K : Type*} [Field K]

/-- Every element of `ℤ[ζ]` is `a + bζ` with `a, b ∈ ℤ[ζ + ζ⁻¹]` (as `ζ² = (ζ + ζ⁻¹)ζ - 1`). -/
theorem exists_add_mul_of_mem_adjoin {ζ : K} (hζ0 : ζ ≠ 0) {x : K}
    (hx : x ∈ Algebra.adjoin ℤ ({ζ} : Set K)) :
    ∃ a ∈ Algebra.adjoin ℤ ({ζ + ζ⁻¹} : Set K), ∃ b ∈ Algebra.adjoin ℤ ({ζ + ζ⁻¹} : Set K),
      x = a + b * ζ := by
  have hθ : ζ + ζ⁻¹ ∈ Algebra.adjoin ℤ ({ζ + ζ⁻¹} : Set K) := Algebra.subset_adjoin rfl
  have hsq : ζ * ζ = (ζ + ζ⁻¹) * ζ - 1 := by
    rw [add_mul, inv_mul_cancel₀ hζ0]
    ring
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rw [Set.mem_singleton_iff] at hy
    exact ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, by rw [hy]; ring⟩
  | algebraMap r =>
    exact ⟨algebraMap ℤ K r, Subalgebra.algebraMap_mem _ r, 0, Subalgebra.zero_mem _, by ring⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hy
    obtain ⟨c, hc, d, hd, rfl⟩ := hz
    exact ⟨a + c, Subalgebra.add_mem _ ha hc, b + d, Subalgebra.add_mem _ hb hd, by ring⟩
  | mul y z _ _ hy hz =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hy
    obtain ⟨c, hc, d, hd, rfl⟩ := hz
    refine ⟨a * c - b * d, Subalgebra.sub_mem _ (Subalgebra.mul_mem _ ha hc)
      (Subalgebra.mul_mem _ hb hd), a * d + b * c + b * d * (ζ + ζ⁻¹),
      Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.mul_mem _ ha hd)
        (Subalgebra.mul_mem _ hb hc)) (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hb hd) hθ), ?_⟩
    linear_combination (b * d) * hsq

/-- The elements of `ℤ[s]` lie in `ℚ[s]`. -/
theorem mem_adjoin_rat_of_mem_adjoin_int [CharZero K] {s : Set K} {x : K}
    (hx : x ∈ Algebra.adjoin ℤ s) : x ∈ Algebra.adjoin ℚ s := by
  have : Algebra.adjoin ℤ s ≤ (Algebra.adjoin ℚ s).restrictScalars ℤ :=
    Algebra.adjoin_le (Algebra.subset_adjoin (R := ℚ))
  exact this hx

/-- For a primitive `m`-th root of unity `ζ` generating `K`, some `ℚ`-algebra map `K → K` sends
`ζ` to `ζ⁻¹`; it fixes `ℚ[ζ + ζ⁻¹]` pointwise. -/
theorem exists_algHom_zeta_inv [NumberField K] {m : ℕ} [NeZero m]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ m) :
    ∃ σ : K →ₐ[ℚ] K, σ ζ = ζ⁻¹ ∧ ∀ y ∈ Algebra.adjoin ℚ ({ζ + ζ⁻¹} : Set K), σ y = y := by
  have hroot : aeval ζ⁻¹ (minpoly ℚ (hζ.powerBasis ℚ).gen) = 0 := by
    rw [IsPrimitiveRoot.powerBasis_gen, ← cyclotomic_eq_minpoly_rat hζ (NeZero.pos m), aeval_def,
      eval₂_eq_eval_map, map_cyclotomic]
    exact hζ.inv.isRoot_cyclotomic (NeZero.pos m)
  have hσ : (hζ.powerBasis ℚ).lift ζ⁻¹ hroot ζ = ζ⁻¹ := by
    have := (hζ.powerBasis ℚ).lift_gen ζ⁻¹ hroot
    rwa [IsPrimitiveRoot.powerBasis_gen] at this
  refine ⟨(hζ.powerBasis ℚ).lift ζ⁻¹ hroot, hσ, fun y hy => ?_⟩
  have hle : Algebra.adjoin ℚ ({ζ + ζ⁻¹} : Set K) ≤
      AlgHom.equalizer ((hζ.powerBasis ℚ).lift ζ⁻¹ hroot) (AlgHom.id ℚ K) := by
    rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe, AlgHom.mem_equalizer,
      map_add, map_inv₀, hσ, inv_inv, AlgHom.id_apply]
    exact add_comm _ _
  exact (AlgHom.mem_equalizer _ _ y).mp (hle hy)

end Aux.ch2b

/-- **`X14`** — Marcus, Exercise 2.35 (p. 34).
For a primitive `m`-th root of unity `ζ` generating `K`, an element of `ℚ[ζ + ζ⁻¹]` is an
algebraic integer iff it lies in `ℤ[ζ + ζ⁻¹]`; that is, `𝔸 ∩ ℚ[ζ + ζ⁻¹] = ℤ[ζ + ζ⁻¹]`. -/
theorem X14 {m : ℕ} [NeZero m] {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ m) (x : K) :
    (x ∈ Algebra.adjoin ℚ ({ζ + ζ⁻¹} : Set K) ∧ IsIntegral ℤ x) ↔
      x ∈ Algebra.adjoin ℤ ({ζ + ζ⁻¹} : Set K) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (NeZero.ne m)
  constructor
  · rintro ⟨hxQ, hxi⟩
    have hxZ : x ∈ Algebra.adjoin ℤ ({ζ} : Set K) :=
      (isIntegral_iff_mem_adjoin_of_isIntegralClosure
        (IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton hζ) x).mp hxi
    obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_mul_of_mem_adjoin hζ0 hxZ
    by_cases hb0 : b = 0
    · rw [hb0, zero_mul, add_zero]
      exact ha
    · obtain ⟨σ, hσζ, hσ⟩ := exists_algHom_zeta_inv hζ
      have h1 := hσ _ hxQ
      rw [map_add, map_mul, hσ a (mem_adjoin_rat_of_mem_adjoin_int ha),
        hσ b (mem_adjoin_rat_of_mem_adjoin_int hb), hσζ] at h1
      have h2 : ζ⁻¹ = ζ := mul_left_cancel₀ hb0 (add_left_cancel h1)
      have h3 : ζ * ζ = 1 := by
        calc ζ * ζ = ζ * ζ⁻¹ := by rw [h2]
          _ = 1 := mul_inv_cancel₀ hζ0
      have hζZ : ζ ∈ Algebra.adjoin ℤ ({ζ + ζ⁻¹} : Set K) := by
        rcases mul_self_eq_one_iff.mp h3 with h | h
        · rw [h]
          exact Subalgebra.one_mem _
        · rw [h]
          exact Subalgebra.neg_mem _ (Subalgebra.one_mem _)
      exact Subalgebra.add_mem _ ha (Subalgebra.mul_mem _ hb hζZ)
  · intro hx
    refine ⟨mem_adjoin_rat_of_mem_adjoin_int hx, ?_⟩
    have hθ : IsIntegral ℤ (ζ + ζ⁻¹) :=
      (hζ.isIntegral (NeZero.pos m)).add (hζ.inv.isIntegral (NeZero.pos m))
    exact adjoin_le_integralClosure hθ hx

end Marcus
