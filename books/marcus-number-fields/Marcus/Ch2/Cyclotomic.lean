import Mathlib

/-!
# Marcus, *Number Fields*, Chapter 2 — cyclotomic fields

Definition [2.D4], Theorem 3 and its Corollaries 1–2 (Marcus, pp. 13–14).

Convention G3: Marcus's `ω = e^{2πi/m}` is represented by a primitive `m`-th root of unity `ζ`
(`IsPrimitiveRoot ζ m`) in a field of characteristic `0`, and `ℚ[ω]` by `ℚ⟮ζ⟯` or by any field `K`
with `[IsCyclotomicExtension {m} ℚ K]`. `C2.D4` checks that `e^{2πi/m} ∈ ℂ` is such a `ζ` and that
`ℚ[e^{2πi/m}] ⊂ ℂ` is such a `K`.
-/

open Polynomial

namespace Marcus

/-- **`C2.D4`** — Marcus, Definition [2.D4] (p. 13).
For `m > 0`, `ω = e^{2πi/m}` is a primitive `m`-th root of unity in `ℂ`; the ring `ℚ[ω]` is the
field `ℚ(ω)`; it is an `m`-th cyclotomic extension of `ℚ`, `ℚ`-isomorphic to Mathlib's
`CyclotomicField m ℚ`; and Euler's `φ(m)` is the order of `(ℤ/mℤ)ˣ`. -/
theorem C2.D4 (m : ℕ) (hm : 0 < m) :
    IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / m)) m ∧
      Algebra.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / m)} =
        (IntermediateField.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / m)}).toSubalgebra ∧
      IsCyclotomicExtension {m} ℚ
        (IntermediateField.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / m)}) ∧
      Nonempty (IntermediateField.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / m)} ≃ₐ[ℚ]
        CyclotomicField m ℚ) ∧
      Nat.totient m = Nat.card (ZMod m)ˣ := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero ((m : ℕ) : ℚ) := ⟨by exact_mod_cast hm.ne'⟩
  -- Restate with the ambient `Algebra ℚ` instance (defeq to `CyclotomicField.algebra`).
  have : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  have hω := Complex.isPrimitiveRoot_exp m hm.ne'
  have hint : IsIntegral ℚ (Complex.exp (2 * Real.pi * Complex.I / m)) :=
    (hω.isIntegral hm).tower_top
  have hcyc : IsCyclotomicExtension {m} ℚ
      (IntermediateField.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / m)}) :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin m ℚ ℂ _ hω).mpr rfl
  refine ⟨hω, (IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic).symm,
    hcyc, ⟨IsCyclotomicExtension.algEquiv {m} ℚ _ (CyclotomicField m ℚ)⟩, ?_⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

/-- **`T3`** — Marcus, Theorem 3 (p. 13).
Let `ζ` be a primitive `m`-th root of unity, `m ≥ 1` (G3: e.g. `ω = e^{2πi/m}`). Every `ζ ^ k` with
`gcd(k, m) = 1` is a conjugate of `ζ` over `ℚ` (it has the same minimal polynomial over `ℚ`);
equivalently, `Φ_m` is irreducible over `ℚ`, and it is the minimal polynomial of `ζ`. -/
theorem T3 {L : Type*} [Field L] [CharZero L] {m : ℕ} (hm : 0 < m) {ζ : L}
    (hζ : IsPrimitiveRoot ζ m) :
    (∀ k : ℕ, k.Coprime m → minpoly ℚ (ζ ^ k) = minpoly ℚ ζ) ∧
      Irreducible (cyclotomic m ℚ) ∧ minpoly ℚ ζ = cyclotomic m ℚ := by
  have hint : IsIntegral ℤ ζ := hζ.isIntegral hm
  refine ⟨fun k hk => ?_, cyclotomic.irreducible_rat hm, (cyclotomic_eq_minpoly_rat hζ hm).symm⟩
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (hint.pow k),
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, hζ.minpoly_eq_pow_coprime hk]

/-- **`T3.C1`** — Marcus, Theorem 3, Corollary 1 (p. 13).
For a primitive `m`-th root of unity `ζ` (`m ≥ 1`), `[ℚ(ζ) : ℚ] = φ(m)`. -/
theorem T3.C1 {L : Type*} [Field L] [CharZero L] {m : ℕ} (hm : 0 < m) {ζ : L}
    (hζ : IsPrimitiveRoot ζ m) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ {ζ}) = m.totient := by
  have hint : IsIntegral ℚ ζ := (hζ.isIntegral hm).tower_top
  rw [IntermediateField.adjoin.finrank hint, ← cyclotomic_eq_minpoly_rat hζ hm,
    natDegree_cyclotomic]

/-- **`T3.C2`** — Marcus, Theorem 3, Corollary 2 (p. 14).
Let `K` be an `m`-th cyclotomic field over `ℚ` (G3: `ℚ[ω]`) and `ζ ∈ K` a primitive `m`-th root
of unity. Then `K/ℚ` is Galois (in particular normal), and there is a group isomorphism
`Gal(K/ℚ) ≃* (ℤ/mℤ)ˣ` sending `σ` to the class `k` with `σ ζ = ζ ^ k`. -/
theorem T3.C2 (m : ℕ) [NeZero m] (K : Type*) [Field K] [CharZero K]
    [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ m) :
    IsGalois ℚ K ∧ Normal ℚ K ∧
      ∃ e : (K ≃ₐ[ℚ] K) ≃* (ZMod m)ˣ, ∀ σ : K ≃ₐ[ℚ] K, σ ζ = ζ ^ ((e σ : ZMod m)).val := by
  have : NumberField K := IsCyclotomicExtension.numberField {m} ℚ K
  have hG : IsGalois ℚ K := IsCyclotomicExtension.isGalois {m} ℚ K
  refine ⟨hG, inferInstance, IsCyclotomicExtension.Rat.galEquivZMod m K, fun σ => ?_⟩
  exact IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq m K σ hζ.pow_eq_one

end Marcus
