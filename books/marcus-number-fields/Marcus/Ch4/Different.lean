import Mathlib
import TauCeti.NumberTheory.NumberField.Discriminant.Ramification

/-!
# Marcus, Chapter 4 — ramification, the different and the discriminant

Theorem 34 (a rational prime ramifies iff it divides the discriminant) and Exercise 4.17
(primes dividing the relative different and the relative discriminant).

Marcus's `diff(S|R)` is Mathlib's `differentIdeal (𝓞 K) (𝓞 L)`. Marcus's relative discriminant
`disc(S|R)` is represented by TauCeti's `relDiscr (𝓞 K) (𝓞 L)`, the relative norm
`N^L_K(diff(S|R))` (Marcus, Exercise 3.39, identifies the two).
-/

open NumberField

namespace Marcus

/-- **`T34`** — Marcus, Theorem 34 (p. 79), together with Theorem 24.
A rational prime `p` divides `disc(𝓞 K)` iff `p` ramifies in `𝓞 K`, i.e. some prime of `𝓞 K`
above `p` has ramification index `> 1`. -/
theorem T34 (K : Type*) [Field K] [NumberField K] (p : ℕ) [hp : Fact p.Prime] :
    (p : ℤ) ∣ NumberField.discr K ↔
      ∃ P : Ideal (𝓞 K), P.IsPrime ∧ P.LiesOver (Ideal.span {(p : ℤ)}) ∧
        1 < P.ramificationIdx ℤ := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hspan : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.out.ne_zero
  rw [← not_iff_not, NumberField.not_dvd_discr_iff_forall_liesOver K (𝓞 K) hp', not_exists]
  refine forall_congr' fun P => ?_
  constructor
  · rintro h ⟨hPp, hPo, he⟩
    have hP : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hspan P
    have := h (hPp.isMaximal hP) hPo
    rw [← Ideal.ramificationIdx_eq_one_iff] at this
    omega
  · intro h hPm hPo
    rw [← Ideal.ramificationIdx_eq_one_iff]
    have hpos := Ideal.ramificationIdx_pos ℤ P
    by_contra hne
    exact h ⟨hPm.isPrime, hPo, by omega⟩

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

attribute [local instance] FractionRing.liftAlgebra in
/-- **`X29`** — Marcus, Exercise 4.17 (p. 83), different part.
A nonzero prime `Q` of `𝓞 L` divides the relative different `diff(𝓞 L | 𝓞 K)` iff its
ramification index over the prime of `𝓞 K` below it is `> 1`. -/
theorem X29.a (Q : Ideal (𝓞 L)) [Q.IsPrime] :
    Q ∣ differentIdeal (𝓞 K) (𝓞 L) ↔ 1 < Q.ramificationIdx (𝓞 K) := by
  rw [dvd_differentIdeal_iff, ← Ideal.ramificationIdx_eq_one_iff]
  have hpos := Ideal.ramificationIdx_pos (𝓞 K) Q
  omega

/-- **`X29`** — Marcus, Exercise 4.17 (p. 83), discriminant part.
A prime `P` of `𝓞 K` ramifies in `𝓞 L` (some prime above it has ramification index `> 1`) iff
`P` divides the relative discriminant `disc(𝓞 L | 𝓞 K) = N^L_K(diff(𝓞 L | 𝓞 K))`. -/
theorem X29.b (P : Ideal (𝓞 K)) [P.IsPrime] :
    (∃ Q ∈ P.primesOver (𝓞 L), 1 < Q.ramificationIdx (𝓞 K)) ↔
      P ∣ TauCeti.relDiscr (𝓞 K) (𝓞 L) := by
  rw [TauCeti.NumberField.dvd_relDiscr_iff_exists_one_lt_ramificationIdx]
  exact ⟨fun ⟨Q, hQ, he⟩ => ⟨⟨Q, hQ⟩, he⟩, fun ⟨Q, he⟩ => ⟨Q.1, Q.2, he⟩⟩

end Marcus
