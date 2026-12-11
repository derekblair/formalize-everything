import Mathlib

/-!
# Marcus, *Number Fields*, Chapter 3 — definitions

Correspondence theorems identifying Mathlib's objects with Marcus's Chapter 3 definitions:
Dedekind domains (3.D1), divisibility of ideals (3.D2), the inverse `I⁻¹` (3.D3), the ideal norm
(3.D6), the Legendre symbol (3.D8) and the complementary module and different (3.D10).

Definitions 3.D4 and 3.D5 are in `Marcus/Ch3/IdealFactorization.lean` and
`Marcus/Ch3/Degree.lean`, 3.D7 in `Marcus/Ch3/Degree.lean`, and 3.D9 in
`Marcus/Ch3/IdealNorm.lean`.

Statements are paraphrased; no proofs or exposition from the book are reproduced.
-/

open NumberField
open scoped nonZeroDivisors

namespace Marcus

/-- **`C3.D1`** — Marcus, Definition 3.D1 (p. 39).
A commutative ring `R` with fraction field `K` is a Dedekind domain (Mathlib's
`IsDedekindDomain`) iff it is an integral domain that is Noetherian (every ideal finitely
generated), integrally closed in `K`, and in which every nonzero prime ideal is maximal. -/
theorem C3.D1 (R : Type*) [CommRing R] (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] :
    IsDedekindDomain R ↔
      IsDomain R ∧ (∀ I : Ideal R, I.FG) ∧
        (∀ x : K, IsIntegral R x → x ∈ Set.range (algebraMap R K)) ∧
        ∀ P : Ideal R, P ≠ ⊥ → P.IsPrime → P.IsMaximal := by
  rw [isDedekindDomain_iff R K, isNoetherianRing_iff_ideal_fg]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun x hx => h4 hx, fun P hP0 hP => h3.maximalOfPrime hP0 hP⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, ⟨fun hP0 hP => h4 _ hP0 hP⟩, fun hx => h3 _ hx⟩

/-- **`C3.D2`** — Marcus, Definition 3.D2 (p. 40).
For ideals `I, J`, "`I` divides `J`" means `J = I A` for some ideal `A`; this is Mathlib's
divisibility `I ∣ J` in the monoid of ideals. -/
theorem C3.D2 {R : Type*} [CommRing R] (I J : Ideal R) : I ∣ J ↔ ∃ A : Ideal R, J = I * A :=
  Iff.rfl

/-- **`C3.D3`** — Marcus, Definition 3.D3 (p. 41).
For a nonzero ideal `I` of a Dedekind domain `R` with fraction field `K`, Mathlib's inverse of
`I` as a fractional ideal is `{α ∈ K : α I ⊆ R}`. -/
theorem C3.D3 {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] {I : Ideal R} (hI : I ≠ ⊥) (α : K) :
    α ∈ (I : FractionalIdeal R⁰ K)⁻¹ ↔
      ∀ x ∈ I, α * algebraMap R K x ∈ Set.range (algebraMap R K) := by
  rw [FractionalIdeal.mem_inv_iff (FractionalIdeal.coeIdeal_ne_zero.mpr hI)]
  constructor
  · intro h x hx
    exact (FractionalIdeal.mem_one_iff _).mp
      (h _ ((FractionalIdeal.mem_coeIdeal _).mpr ⟨x, hx, rfl⟩))
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy
    exact (FractionalIdeal.mem_one_iff _).mpr (h x hx)

/-- **`C3.D6`** — Marcus, Definition 3.D6 (p. 47).
Mathlib's absolute norm `Ideal.absNorm I` of an ideal `I` of `𝓞 K` is `|𝓞 K ⧸ I|`, equal to the
index `(𝓞 K : I)`; for `I ≠ 0` the quotient is finite and the norm is nonzero. -/
theorem C3.D6 (K : Type*) [Field K] [NumberField K] (I : Ideal (𝓞 K)) :
    Ideal.absNorm I = Nat.card (𝓞 K ⧸ I) ∧ Ideal.absNorm I = I.toAddSubgroup.index ∧
      (I ≠ ⊥ → Finite (𝓞 K ⧸ I) ∧ Ideal.absNorm I ≠ 0) := by
  refine ⟨Ideal.absNorm_eq_natCard I, Ideal.absNorm_eq_index I, fun hI => ?_⟩
  have h0 : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)
  exact ⟨(Ideal.absNorm_ne_zero_iff I).mp h0, h0⟩

/-- **`C3.D8`** — Marcus, Definition 3.D8 (p. 51).
Mathlib's Legendre symbol `legendreSym p d` is `0` if `p ∣ d`, `1` if `d` is a nonzero square
mod `p`, and `-1` otherwise (stated for every prime `p`; Marcus uses odd `p`). -/
theorem C3.D8 (p : ℕ) [Fact p.Prime] (d : ℤ) :
    legendreSym p d = if (p : ℤ) ∣ d then 0 else if IsSquare (d : ZMod p) then 1 else -1 := by
  have h0 : (p : ℤ) ∣ d ↔ (d : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).symm
  split_ifs with hd hsq
  · exact (legendreSym.eq_zero_iff (p := p) d).mpr (h0.mp hd)
  · exact (legendreSym.eq_one_iff (p := p) (h0.not.mp hd)).mpr hsq
  · exact (legendreSym.eq_neg_one_iff (p := p)).mpr hsq

/-- The complementary module and the different for a general Dedekind extension `B / A` with
fraction fields `L / K`; specialised in `C3.D10` below. -/
private theorem different_aux (A K L B : Type*) [CommRing A] [Field K] [CommRing B] [Field L]
    [Algebra A K] [Algebra B L] [Algebra A B] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [IsScalarTower A B L] [IsDomain A] [IsFractionRing A K]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsIntegralClosure B A L]
    [IsFractionRing B L] [IsIntegrallyClosed A] [IsDedekindDomain B]
    [Module.IsTorsionFree A B] :
    (∀ α : L, α ∈ FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L) ↔
        ∀ s : B, Algebra.trace K L (α * algebraMap B L s) ∈ Set.range (algebraMap A K)) ∧
      (1 : FractionalIdeal B⁰ L) ≤ FractionalIdeal.dual A K 1 ∧
      ((differentIdeal A B : FractionalIdeal B⁰ L) =
        (FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L))⁻¹) ∧
      ∀ β : L, β ∈ (differentIdeal A B : FractionalIdeal B⁰ L) ↔
        ∀ α ∈ FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L),
          β * α ∈ Set.range (algebraMap B L) := by
  have h1 : (1 : FractionalIdeal B⁰ L) ≠ 0 := one_ne_zero
  have hd : FractionalIdeal.dual A K (1 : FractionalIdeal B⁰ L) ≠ 0 :=
    FractionalIdeal.dual_ne_zero A K h1
  refine ⟨fun α => ?_, FractionalIdeal.one_le_dual_one A K,
    coeIdeal_differentIdeal A K L B, fun β => ?_⟩
  · rw [FractionalIdeal.mem_dual h1]
    constructor
    · intro h s
      have := h (algebraMap B L s) ((FractionalIdeal.mem_one_iff _).mpr ⟨s, rfl⟩)
      rwa [Algebra.traceForm_apply, RingHom.mem_range] at this
    · intro h a ha
      obtain ⟨s, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp ha
      rw [Algebra.traceForm_apply, RingHom.mem_range]
      exact h s
  · rw [coeIdeal_differentIdeal A K L B, FractionalIdeal.mem_inv_iff hd]
    exact forall₂_congr fun α _ => FractionalIdeal.mem_one_iff _

/-- **`C3.D10`** — Marcus, Definition 3.D10 (p. 64).
For number fields `K ⊆ L`, Mathlib's dual `S* = dual (𝓞 K) K 1` is `{α ∈ L : T(α S) ⊆ R}`, it
contains `S = 𝓞 L`, and Mathlib's `differentIdeal (𝓞 K) (𝓞 L)` is `(S*)⁻¹ = {β ∈ L : β S* ⊆ S}`
(an integral ideal of `S`). The second block is the absolute case `ℤ ⊆ 𝓞 L` (with `ℚ ⊆ L`). -/
theorem C3.D10 (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L] :
    ((∀ α : L, α ∈ FractionalIdeal.dual (𝓞 K) K (1 : FractionalIdeal (𝓞 L)⁰ L) ↔
        ∀ s : 𝓞 L, Algebra.trace K L (α * algebraMap (𝓞 L) L s) ∈
          Set.range (algebraMap (𝓞 K) K)) ∧
      (1 : FractionalIdeal (𝓞 L)⁰ L) ≤ FractionalIdeal.dual (𝓞 K) K 1 ∧
      ((differentIdeal (𝓞 K) (𝓞 L) : FractionalIdeal (𝓞 L)⁰ L) =
        (FractionalIdeal.dual (𝓞 K) K (1 : FractionalIdeal (𝓞 L)⁰ L))⁻¹) ∧
      ∀ β : L, β ∈ (differentIdeal (𝓞 K) (𝓞 L) : FractionalIdeal (𝓞 L)⁰ L) ↔
        ∀ α ∈ FractionalIdeal.dual (𝓞 K) K (1 : FractionalIdeal (𝓞 L)⁰ L),
          β * α ∈ Set.range (algebraMap (𝓞 L) L)) ∧
    ((∀ α : L, α ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 L)⁰ L) ↔
        ∀ s : 𝓞 L, Algebra.trace ℚ L (α * algebraMap (𝓞 L) L s) ∈
          Set.range (algebraMap ℤ ℚ)) ∧
      (1 : FractionalIdeal (𝓞 L)⁰ L) ≤ FractionalIdeal.dual ℤ ℚ 1 ∧
      ((differentIdeal ℤ (𝓞 L) : FractionalIdeal (𝓞 L)⁰ L) =
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 L)⁰ L))⁻¹) ∧
      ∀ β : L, β ∈ (differentIdeal ℤ (𝓞 L) : FractionalIdeal (𝓞 L)⁰ L) ↔
        ∀ α ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 L)⁰ L),
          β * α ∈ Set.range (algebraMap (𝓞 L) L)) :=
  ⟨different_aux (𝓞 K) K L (𝓞 L), different_aux ℤ ℚ L (𝓞 L)⟩

end Marcus
