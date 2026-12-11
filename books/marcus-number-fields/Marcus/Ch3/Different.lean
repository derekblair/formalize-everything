import Mathlib
import TauCeti.RingTheory.DedekindDomain.Different
import TauCeti.RingTheory.DedekindDomain.Different.Basic
import TauCeti.RingTheory.DedekindDomain.Discriminant.Valuation
import TauCeti.NumberTheory.NumberField.Discriminant.Relative

/-!
# Marcus, Chapter 3: ramification, the discriminant and the different

Theorem 24 with its three corollaries, and the flagged exercises on the discriminant exponent
(Ex. 3.20–3.21), the different (Ex. 3.33–3.38) and its norm (Ex. 3.39).

Conventions (CONVENTIONS.md, G1–G7): a number field is `[Field K] [NumberField K]`, its number
ring is `𝓞 K`; a rational prime `p` *ramifies* in `𝓞 K` when some prime `Q` of `𝓞 K` lying over
`p ℤ` has ramification index `e(Q|p) > 1`. The different `diff(S|R)` is Mathlib's
`differentIdeal (𝓞 K) (𝓞 L)`; it is identified with Marcus's `(S*)⁻¹` in `Marcus.X24.b`.
-/

open NumberField Polynomial
open scoped nonZeroDivisors

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

namespace Marcus

namespace Aux.ch3b

/-- `Q ^ (e(Q|P) - 1)` divides the different, in the generality of Dedekind extensions. -/
theorem pow_ramificationIdx_sub_one_dvd_differentIdeal {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [IsDedekindDomain A] [IsDedekindDomain B] [Module.IsTorsionFree A B]
    [Module.Finite A B] [Algebra.IsSeparable (FractionRing A) (FractionRing B)]
    (Q : Ideal B) [Q.IsPrime] :
    Q ^ (Q.ramificationIdx A - 1) ∣ differentIdeal A B :=
  pow_dvd_of_le_multiplicity (TauCeti.ramificationIdx_sub_one_le_multiplicity_differentIdeal A Q)

end Aux.ch3b

section Absolute

variable (K : Type*) [Field K] [NumberField K]

/-- **`T24`** — Marcus, Theorem 24 (p. 50).
If a rational prime `p` ramifies in `𝓞 K`, i.e. some prime `Q` of `𝓞 K` over `p` has
`e(Q|p) > 1`, then `p` divides the discriminant of `K`. -/
theorem T24 (p : ℕ) (hp : p.Prime)
    (hram : ∃ Q : Ideal (𝓞 K), Q.IsPrime ∧ Q.LiesOver (Ideal.span {(p : ℤ)}) ∧
      1 < Q.ramificationIdx ℤ) :
    (p : ℤ) ∣ discr K := by
  by_contra h
  obtain ⟨Q, hQ, hQp, he⟩ := hram
  have hp0 : Ideal.span {(p : ℤ)} ≠ ⊥ := by simp [hp.ne_zero]
  have hQ0 : Q ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hp0 ⟨hQ, hQp⟩
  have hQm : Q.IsMaximal := hQ.isMaximal hQ0
  have hur := (not_dvd_discr_iff_forall_liesOver K (𝓞 K) (Nat.prime_iff_prime_int.mp hp)).mp h
    Q hQm hQp
  have : Q.ramificationIdx ℤ = 1 := Ideal.ramificationIdx_eq_one_of_isUnramifiedAt (R := ℤ)
  omega

/-- **`T24.C1`** — Marcus, Theorem 24, Corollary 1 (p. 51).
The set of rational primes that ramify in `𝓞 K` is finite. -/
theorem T24.C1 :
    {p : ℕ | p.Prime ∧ ∃ Q : Ideal (𝓞 K), Q.IsPrime ∧ Q.LiesOver (Ideal.span {(p : ℤ)}) ∧
      1 < Q.ramificationIdx ℤ}.Finite := by
  refine (Nat.divisors (discr K).natAbs).finite_toSet.subset fun p ⟨hp, hram⟩ => ?_
  rw [Finset.mem_coe, Nat.mem_divisors]
  exact ⟨Int.natCast_dvd.mp (T24 K p hp hram), Int.natAbs_ne_zero.mpr (discr_ne_zero K)⟩

/-- **`T24.C3`** — Marcus, Theorem 24, Corollary 3 (p. 51).
Let `α ∈ 𝓞 K` generate `K` over `ℚ` and let `f ∈ ℤ[X]` vanish at `α`. Every rational prime `p`
ramifying in `𝓞 K` divides `N(f'(α))`; for the minimal polynomial `f` of `α`,
`N(f'(α)) = ± disc(1, α, …, α^(n-1))`. -/
theorem T24.C3 (α : 𝓞 K) (hα : Algebra.adjoin ℚ {(α : K)} = ⊤) :
    (∀ f : ℤ[X], aeval α f = 0 → ∀ (p : ℕ), p.Prime →
      (∃ Q : Ideal (𝓞 K), Q.IsPrime ∧ Q.LiesOver (Ideal.span {(p : ℤ)}) ∧
        1 < Q.ramificationIdx ℤ) →
      (p : ℤ) ∣ Algebra.norm ℤ (aeval α (derivative f))) ∧
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      Algebra.discr ℚ (fun i : Fin (Module.finrank ℚ K) => (α : K) ^ (i : ℕ)) =
        ε * (Algebra.norm ℤ (aeval α (derivative (minpoly ℤ α))) : ℚ) := by
  refine ⟨fun f hf p hp ⟨Q, hQ, hQp, he⟩ => ?_, ?_⟩
  · have hp0 : Ideal.span {(p : ℤ)} ≠ ⊥ := by simp [hp.ne_zero]
    -- `f = g h` with `g` the minimal polynomial, so `f'(α) = g'(α) h(α)`
    obtain ⟨h, hgh⟩ := minpoly.isIntegrallyClosed_dvd (RingOfIntegers.isIntegral α) hf
    have hfα : aeval α (derivative f) =
        aeval α (derivative (minpoly ℤ α)) * aeval α h := by
      rw [hgh, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
    have hQ0 : Q ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hp0 ⟨hQ, hQp⟩
    -- `Q` divides the different, which contains `f'(α)`
    have hdvd : Q ∣ differentIdeal ℤ (𝓞 K) :=
      (dvd_pow_self Q (by omega)).trans
        (Aux.ch3b.pow_ramificationIdx_sub_one_dvd_differentIdeal (A := ℤ) Q)
    have hmem : aeval α (derivative f) ∈ Q := by
      rw [hfα]
      exact Ideal.mul_mem_right _ _
        (Ideal.le_of_dvd hdvd (aeval_derivative_mem_differentIdeal ℤ ℚ K α hα))
    have hnorm := Ideal.absNorm_dvd_norm_of_mem hmem
    rw [← Ideal.natAbs_pow_inertiaDeg (p : ℤ) Q] at hnorm
    have hf : Q.inertiaDeg ℤ ≠ 0 := (Ideal.inertiaDeg_pos (q := Q) (R := ℤ)).ne'
    refine dvd_trans ?_ hnorm
    rw [Int.natAbs_natCast, Nat.cast_pow]
    exact dvd_pow_self _ hf
  · have hint : IsIntegral ℚ (α : K) := Algebra.IsIntegral.isIntegral _
    let pb := PowerBasis.ofAdjoinEqTop hint hα
    have hgen : pb.gen = (α : K) := PowerBasis.ofAdjoinEqTop_gen hint hα
    have hdim : Module.finrank ℚ K = pb.dim := pb.finrank
    refine ⟨(-1) ^ (Module.finrank ℚ K * (Module.finrank ℚ K - 1) / 2), neg_one_pow_eq_or ℤ _, ?_⟩
    have h1 : (fun i : Fin (Module.finrank ℚ K) => (α : K) ^ (i : ℕ)) =
        pb.basis ∘ ⇑(finCongr hdim).symm.symm := by
      ext i; simp [hgen]
    have key : aeval (α : K) (derivative (minpoly ℤ α)) =
        ((aeval α (derivative (minpoly ℤ α)) : 𝓞 K) : K) :=
      aeval_algebraMap_apply K α _
    rw [h1, Algebra.discr_reindex, Algebra.discr_powerBasis_eq_norm, hgen,
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (RingOfIntegers.isIntegral_coe α),
      RingOfIntegers.minpoly_coe, derivative_map, aeval_map_algebraMap, key,
      ← Algebra.coe_norm_int]
    push_cast
    rfl

/-- **`X19`** — Marcus, Ex. 3.20–3.21 (pp. 59–60).
For a rational prime `p` with `p 𝓞 K = ∏ Qᵢ ^ eᵢ`, the power `p ^ Σ (eᵢ - 1) fᵢ` divides
`disc(𝓞 K)`; when `p ∤ eᵢ` for every `i` (tame ramification) it is the exact power of `p`. -/
theorem X19 (p : ℕ) [hp : Fact p.Prime] :
    (p : ℤ) ^ (∑ Q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K),
        (Q.ramificationIdx ℤ - 1) * Q.inertiaDeg ℤ) ∣ discr K ∧
    ((∀ Q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K),
        ¬ p ∣ Q.ramificationIdx ℤ) →
      ¬ (p : ℤ) ^ (∑ Q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K),
        (Q.ramificationIdx ℤ - 1) * Q.inertiaDeg ℤ + 1) ∣ discr K) := by
  classical
  set p' : Ideal ℤ := Ideal.span {(p : ℤ)} with hp'
  have hpmax : p'.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp.out).irreducible
  have hp0 : p' ≠ ⊥ := by simp [p', hp.out.ne_zero]
  have hD : differentIdeal ℤ (𝓞 K) ≠ ⊥ := differentIdeal_ne_bot
  have hmult := TauCeti.multiplicity_relDiscr (𝓞 K) p' hp0 hD
  rw [TauCeti.NumberField.relDiscr_int_ringOfIntegers] at hmult
  have hset : (p'.primesOver (𝓞 K)).toFinset = IsDedekindDomain.primesOverFinset p' (𝓞 K) := by
    ext Q
    rw [Set.mem_toFinset, IsDedekindDomain.mem_primesOverFinset_iff hp0]
  rw [hset] at hmult
  have key : ∀ n : ℕ, (p : ℤ) ^ n ∣ discr K ↔ p' ^ n ∣ Ideal.span {discr K} := fun n => by
    rw [hp', Ideal.span_singleton_pow, Ideal.span_singleton_dvd_span_singleton_iff_dvd]
  have hle : ∑ Q ∈ IsDedekindDomain.primesOverFinset p' (𝓞 K),
      (Q.ramificationIdx ℤ - 1) * Q.inertiaDeg ℤ ≤ multiplicity p' (Ideal.span {discr K}) := by
    rw [hmult]
    refine Finset.sum_le_sum fun Q hQ => ?_
    have : Q.IsPrime := ((IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 K)).mp hQ).1
    rw [mul_comm]
    exact Nat.mul_le_mul_left _
      (TauCeti.ramificationIdx_sub_one_le_multiplicity_differentIdeal ℤ Q)
  refine ⟨(key _).mpr (pow_dvd_of_le_multiplicity hle), fun htame => ?_⟩
  rw [key]
  have hfin : FiniteMultiplicity p' (Ideal.span {discr K}) :=
    FiniteMultiplicity.of_not_isUnit (mt Ideal.isUnit_iff.mp hpmax.ne_top)
      (by simpa using discr_ne_zero K)
  refine hfin.not_pow_dvd_of_multiplicity_lt ?_
  have heq : multiplicity p' (Ideal.span {discr K}) =
      ∑ Q ∈ IsDedekindDomain.primesOverFinset p' (𝓞 K),
        (Q.ramificationIdx ℤ - 1) * Q.inertiaDeg ℤ := by
    rw [hmult]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    obtain ⟨hQp, hQo⟩ := (IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 K)).mp hQ
    have hQ0 : Q ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hp0 ⟨hQp, hQo⟩
    have : Q.IsMaximal := hQp.isMaximal hQ0
    rw [mul_comm, (TauCeti.multiplicity_differentIdeal_eq_ramificationIdx_sub_one_iff ℤ hp0
      Q).mpr ⟨inferInstance, ?_⟩]
    intro h0
    rw [← map_natCast (Ideal.Quotient.mk p'), Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton] at h0
    exact htame Q hQ (Int.natCast_dvd_natCast.mp h0)
  omega

/-- **`X25.a`** — Marcus, Ex. 3.39 (pp. 66–67); the clause `‖diff(R)‖ = |disc(R)|`.
The absolute norm of the absolute different `diff(𝓞 K | ℤ)` is `|disc(𝓞 K)|`. -/
theorem X25.a : Ideal.absNorm (differentIdeal ℤ (𝓞 K)) = (discr K).natAbs :=
  absNorm_differentIdeal K (𝓞 K)

/-- **`X25.b`** — Marcus, Ex. 3.39 (pp. 66–67); `N(diff(S|R)) = disc(S|R)` over `ℚ`.
The ideal norm down to `ℤ` of `diff(𝓞 K | ℤ)` is the ideal `disc(𝓞 K) ℤ`. -/
theorem X25.b : Ideal.relNorm ℤ (differentIdeal ℤ (𝓞 K)) = Ideal.span {discr K} :=
  by rw [← TauCeti.relDiscr_def]; exact TauCeti.NumberField.relDiscr_int_ringOfIntegers K

end Absolute

section Relative

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- **`T24.C2`** — Marcus, Theorem 24, Corollary 2 (p. 51).
For number fields `K ⊆ L`, only finitely many primes `P` of `𝓞 K` ramify in `𝓞 L`, i.e. have a
prime `Q` of `𝓞 L` above them with `e(Q|P) > 1`. -/
theorem T24.C2 :
    {P : Ideal (𝓞 K) | P.IsPrime ∧ ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ Q.LiesOver P ∧
      1 < Q.ramificationIdx (𝓞 K)}.Finite := by
  have hD : differentIdeal (𝓞 K) (𝓞 L) ≠ ⊥ := differentIdeal_ne_bot
  have hfin := Ideal.finite_factors (I := differentIdeal (𝓞 K) (𝓞 L)) hD
  refine ((hfin.image fun v => v.asIdeal.under (𝓞 K)).union (Set.finite_singleton ⊥)).subset ?_
  rintro P ⟨hP, Q, hQ, hQP, he⟩
  by_cases hP0 : P = ⊥
  · exact Or.inr hP0
  left
  have hQ0 : Q ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hP0 ⟨hQ, hQP⟩
  refine ⟨⟨Q, hQ, hQ0⟩, ?_, hQP.over.symm⟩
  exact (dvd_pow_self Q (by omega)).trans
    (Aux.ch3b.pow_ramificationIdx_sub_one_dvd_differentIdeal (A := 𝓞 K) Q)

/-- **`X24.a`** — Marcus, Ex. 3.33–3.38 (pp. 63–66); dual bases (Ex. 3.33–3.34).
Every `K`-basis `(αᵢ)` of `L` has a dual `K`-basis `(βⱼ)` with `T(αᵢ βⱼ) = δᵢⱼ`, and the dual
`A* = {x ∈ L : T(x A) ⊆ 𝓞 K}` of `A = ⊕ (𝓞 K) αᵢ` is `⊕ (𝓞 K) βᵢ`. -/
theorem X24.a {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K L) :
    ∃ β : Module.Basis ι K L, (∀ i j, Algebra.trace K L (b i * β j) = if i = j then 1 else 0) ∧
      ∀ x : L, (∀ a ∈ Submodule.span (𝓞 K) (Set.range b),
          Algebra.trace K L (x * a) ∈ (algebraMap (𝓞 K) K).range) ↔
        x ∈ Submodule.span (𝓞 K) (Set.range β) := by
  refine ⟨(Algebra.traceForm K L).dualBasis (traceForm_nondegenerate K L) b, fun i j => ?_,
    fun x => ?_⟩
  · exact LinearMap.BilinForm.apply_dualBasis_right (traceForm_nondegenerate K L)
      (Algebra.traceForm_isSymm K) b i j
  · rw [← LinearMap.BilinForm.dualSubmodule_span_of_basis (R := 𝓞 K) _
      (traceForm_nondegenerate K L) b, LinearMap.BilinForm.mem_dualSubmodule]
    simp only [Algebra.traceForm_apply, Submodule.mem_one, RingHom.mem_range]

/-- **`X24.b`** — Marcus, Ex. 3.33–3.38 (pp. 63–66); `S*` and `diff(S|R) = (S*)⁻¹` (Ex. 3.35).
`S* = {x ∈ L : T(x S) ⊆ 𝓞 K}` (for `S = 𝓞 L`) is the fractional ideal `FractionalIdeal.dual`,
and `{x ∈ L : x S* ⊆ S}` (Marcus's `diff S = (S*)⁻¹`) is the integral ideal `differentIdeal`. -/
theorem X24.b :
    (∀ x : L, x ∈ FractionalIdeal.dual (𝓞 K) K (1 : FractionalIdeal (𝓞 L)⁰ L) ↔
        ∀ s : 𝓞 L, Algebra.trace K L (x * s) ∈ (algebraMap (𝓞 K) K).range) ∧
    (∀ x : L, (∃ d ∈ differentIdeal (𝓞 K) (𝓞 L), algebraMap (𝓞 L) L d = x) ↔
        ∀ y : L, (∀ s : 𝓞 L, Algebra.trace K L (y * s) ∈ (algebraMap (𝓞 K) K).range) →
          IsIntegral ℤ (x * y)) := by
  have hdual : ∀ x : L, x ∈ FractionalIdeal.dual (𝓞 K) K (1 : FractionalIdeal (𝓞 L)⁰ L) ↔
      ∀ s : 𝓞 L, Algebra.trace K L (x * s) ∈ (algebraMap (𝓞 K) K).range := fun x => by
    rw [FractionalIdeal.mem_dual one_ne_zero]
    simp only [FractionalIdeal.mem_one_iff, forall_exists_index, forall_apply_eq_imp_iff,
      Algebra.traceForm_apply]
  refine ⟨hdual, fun x => ?_⟩
  rw [← FractionalIdeal.mem_coeIdeal, coeIdeal_differentIdeal (𝓞 K) K,
    FractionalIdeal.mem_inv_iff (FractionalIdeal.dual_ne_zero (𝓞 K) K one_ne_zero)]
  simp only [hdual, FractionalIdeal.mem_one_iff]
  refine forall_congr' fun y => imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨s, hs⟩
    rw [← hs]
    exact s.isIntegral_coe
  · intro h
    exact ⟨⟨x * y, h⟩, rfl⟩

/-- **`X24.c`** — Marcus, Ex. 3.33–3.38 (pp. 63–66); the monogenic formula (Ex. 3.35(f)–(g)).
Let `α ∈ 𝓞 L` with `L = K[α]` and `f` the minimal polynomial of `α` over `K`. Then
`(R[α])* = f'(α)⁻¹ R[α]`, `{x ∈ L : x (R[α])* ⊆ S} = f'(α) S`, and `f'(α) ∈ diff(S|R)`,
where `R = 𝓞 K`, `S = 𝓞 L` and `A* = {x ∈ L : T(x A) ⊆ R}`. -/
theorem X24.c (α : 𝓞 L) (hα : Algebra.adjoin K {(α : L)} = ⊤) :
    (∀ x : L, (∀ y ∈ Algebra.adjoin (𝓞 K) {(α : L)},
        Algebra.trace K L (x * y) ∈ (algebraMap (𝓞 K) K).range) ↔
      ∃ z ∈ Algebra.adjoin (𝓞 K) {(α : L)},
        x = (aeval (α : L) (derivative (minpoly K (α : L))))⁻¹ * z) ∧
    (∀ x : L, (∀ y : L, (∀ z ∈ Algebra.adjoin (𝓞 K) {(α : L)},
        Algebra.trace K L (y * z) ∈ (algebraMap (𝓞 K) K).range) → IsIntegral ℤ (x * y)) ↔
      ∃ s : 𝓞 L, x = aeval (α : L) (derivative (minpoly K (α : L))) * s) ∧
    ∃ d ∈ differentIdeal (𝓞 K) (𝓞 L),
      algebraMap (𝓞 L) L d = aeval (α : L) (derivative (minpoly K (α : L))) := by
  have hAx : IsIntegral (𝓞 K) (α : L) :=
    (IsIntegralClosure.isIntegral (𝓞 K) L α).algebraMap
  set D : L := aeval (α : L) (derivative (minpoly K (α : L))) with hD
  have hD0 : D ≠ 0 :=
    (Algebra.IsSeparable.isSeparable K (α : L)).aeval_derivative_ne_zero (minpoly.aeval _ _)
  -- the dual of `R[α]`
  have he : ∀ x : L, (∀ y ∈ Algebra.adjoin (𝓞 K) {(α : L)},
      Algebra.trace K L (x * y) ∈ (algebraMap (𝓞 K) K).range) ↔
      ∃ z ∈ Algebra.adjoin (𝓞 K) {(α : L)}, x = D⁻¹ * z := fun x => by
    have h := congrArg (x ∈ ·) (traceForm_dualSubmodule_adjoin (𝓞 K) K hα hAx)
    simp only [eq_iff_iff, LinearMap.BilinForm.mem_dualSubmodule, Algebra.traceForm_apply,
      Submodule.mem_one, Subalgebra.mem_toSubmodule, Submodule.mem_smul_pointwise_iff_exists,
      smul_eq_mul] at h
    simp only [RingHom.mem_range]
    rw [h]
    exact exists_congr fun z => and_congr_right fun _ => eq_comm
  -- integrality of `R[α]`
  have hint : ∀ z ∈ Algebra.adjoin (𝓞 K) {(α : L)}, IsIntegral ℤ z := fun z hz =>
    isIntegral_trans (R := ℤ) (A := 𝓞 K) z (adjoin_le_integralClosure hAx hz)
  refine ⟨he, fun x => ⟨fun h => ?_, ?_⟩, ?_⟩
  · -- forward: test against `f'(α)⁻¹ ∈ (R[α])*`
    have hmem : D⁻¹ * 1 = D⁻¹ := mul_one _
    have := h D⁻¹ ((he _).mpr ⟨1, Subalgebra.one_mem _, hmem.symm⟩)
    refine ⟨⟨x * D⁻¹, (mem_integralClosure_iff ℤ L).mpr this⟩, ?_⟩
    change x = D * (x * D⁻¹)
    field_simp
  · -- backward
    rintro ⟨s, rfl⟩ y hy
    obtain ⟨z, hz, rfl⟩ := (he y).mp hy
    have : D * s * (D⁻¹ * z) = s * z := by field_simp
    rw [this]
    exact s.isIntegral_coe.mul (hint z hz)
  · -- `f'(α)` lies in the different
    refine ⟨aeval α (derivative (minpoly (𝓞 K) α)),
      aeval_derivative_mem_differentIdeal (𝓞 K) K L α hα, ?_⟩
    rw [hD, minpoly.isIntegrallyClosed_eq_field_fractions K L
      (IsIntegralClosure.isIntegral (𝓞 K) L α), derivative_map, aeval_map_algebraMap,
      aeval_algebraMap_apply]

/-- **`X24.d`** — Marcus, Ex. 3.33–3.38 (pp. 63–66); `diff(R[α]) = (f'(α))` (Ex. 3.35(f)–(g)).
If `L = K[α]` and `𝓞 L = (𝓞 K)[α]`, then `diff(𝓞 L | 𝓞 K)` is the principal ideal `(f'(α))`,
with `f` the minimal polynomial of `α` over `𝓞 K`. -/
theorem X24.d (α : 𝓞 L) (hα : Algebra.adjoin K {(α : L)} = ⊤)
    (hS : Algebra.adjoin (𝓞 K) {α} = ⊤) :
    differentIdeal (𝓞 K) (𝓞 L) = Ideal.span {aeval α (derivative (minpoly (𝓞 K) α))} := by
  rw [← conductor_mul_differentIdeal (𝓞 K) K L α hα, conductor_eq_top_of_adjoin_eq_top hS,
    Ideal.top_mul]

/-- **`X24.e`** — Marcus, Ex. 3.33–3.38 (pp. 63–66); `Q ^ (e - 1) ∣ diff(S|R)` (Ex. 3.37).
If `Q` is a prime of `𝓞 L` over the prime `P` of `𝓞 K` and `e = e(Q|P)`, then
`Q ^ (e - 1)` divides `diff(𝓞 L | 𝓞 K)`. -/
theorem X24.e (P : Ideal (𝓞 K)) (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver P] :
    Q ^ (Q.ramificationIdx (𝓞 K) - 1) ∣ differentIdeal (𝓞 K) (𝓞 L) :=
  Aux.ch3b.pow_ramificationIdx_sub_one_dvd_differentIdeal Q

/-- **`X24.f`** — Marcus, Ex. 3.33–3.38 (pp. 63–66); the tower law (Ex. 3.38).
For number fields `M ⊆ K ⊆ L` the different is multiplicative in the tower:
`diff(𝓞 L | 𝓞 M) = diff(𝓞 L | 𝓞 K) · (diff(𝓞 K | 𝓞 M) 𝓞 L)`. -/
theorem X24.f (M : Type*) [Field M] [NumberField M] [Algebra M K] [Algebra M L]
    [IsScalarTower M K L] :
    differentIdeal (𝓞 M) (𝓞 L) =
      differentIdeal (𝓞 K) (𝓞 L) * (differentIdeal (𝓞 M) (𝓞 K)).map (algebraMap (𝓞 K) (𝓞 L)) :=
  differentIdeal_eq_differentIdeal_mul_differentIdeal (𝓞 M) (𝓞 K) (𝓞 L)

/-- **`X25.c`** — Marcus, Ex. 3.39 (pp. 66–67); the discriminant tower formula (Ex. 3.39(e)).
For number fields `K ⊆ L`: `|disc 𝓞 L| = |disc 𝓞 K| ^ [L:K] · ‖diff(𝓞 L | 𝓞 K)‖`; in
particular `disc(𝓞 K) ^ [L:K]` divides `disc(𝓞 L)`. -/
theorem X25.c :
    (discr L).natAbs =
        (discr K).natAbs ^ Module.finrank K L * Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) ∧
      discr K ^ Module.finrank K L ∣ discr L := by
  have h := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L)
  refine ⟨by rw [h, mul_comm], ?_⟩
  rw [← Int.natAbs_dvd_natAbs, h, Int.natAbs_pow]
  exact Dvd.intro_left _ rfl

end Relative

end Marcus
