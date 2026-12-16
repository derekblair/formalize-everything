module

public import Mathlib.Algebra.Module.SpanRankOperations
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Ideal.IsPrimary
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.RegularLocalRing.Polynomial

/-!
# Exercise 11.1: nonsingular points of a hypersurface

A point `P` of `f = 0` is nonsingular when some `∂f/∂xᵢ` is nonzero at `P`. Let `A = k[x]/(f)`
and let `𝔪` be the maximal ideal of `A` at `P`. Then `P` is nonsingular iff `A_𝔪` is a regular
local ring.

Let `M` be the ideal of `P` in `k[x]`. Then `A_𝔪 = k[x]_M/(f)`, and `k[x]_M` is a regular local
ring. Dividing a regular local ring by a non-zero-divisor `x` of its maximal ideal lowers the
dimension by one. It lowers the minimal number of generators of the maximal ideal by one exactly
when `x ∉ 𝔪²`. So `A_𝔪` is regular iff `f ∉ M²`. The Taylor expansion of `f` at `P` shows that
`f ∉ M²` iff some `∂f/∂xᵢ(P) ≠ 0`.

The book takes `k` algebraically closed and `f` irreducible. Neither is needed here: it suffices
that `f ≠ 0` and that `𝔪` is the ideal of a point with coordinates in `k`.
-/

@[expose] public section

namespace AtiyahMacdonald.Chapter10

open IsLocalRing
open scoped nonZeroDivisors

section Quotient

theorem exists_nat_eq_of_le {x : WithBot ℕ∞} {a : ℕ} (h0 : 0 ≤ x) (h1 : x ≤ a) :
    ∃ d : ℕ, x = d := by
  induction x using WithBot.recBotCoe with
  | bot => exact absurd h0 (by simp)
  | coe y =>
    induction y using ENat.recTopCoe with
    | top =>
      have : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((a : ℕ∞) : WithBot ℕ∞) := h1
      exact absurd (top_le_iff.mp (WithBot.coe_le_coe.mp this)) (ENat.natCast_ne_top a)
    | coe d => exact ⟨d, rfl⟩

variable {R S : Type*} [CommRing R] [CommRing S] [IsRegularLocalRing R] [IsLocalRing S]

/-- A quotient of a regular local ring by a non-zero-divisor `x` of the maximal ideal is regular
iff `x ∉ 𝔪²`. -/
theorem quotientRegular (φ : R →+* S) (surj : Function.Surjective φ) {x : R}
    (hker : RingHom.ker φ = Ideal.span {x}) (hx : x ∈ maximalIdeal R) (reg : x ∈ R⁰) :
    IsRegularLocalRing S ↔ x ∉ maximalIdeal R ^ 2 := by
  let := φ.toAlgebra
  have hsurj : Function.Surjective (algebraMap R S) := surj
  have hk : RingHom.ker (algebraMap R S) = Ideal.span {x} := hker
  have : IsNoetherianRing S := isNoetherianRing_of_surjective R S φ surj
  have : IsLocalHom (algebraMap R S) := IsLocalHom.of_surjective _ surj
  have hdim : ringKrullDim S + 1 = ringKrullDim R := by
    rw [← ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective surj), hker]
    exact ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors reg hx
  have himage : (Submodule.comap (maximalIdeal R).subtype (RingHom.ker (algebraMap R S))).map
      (toCotangentSpace R) = Submodule.span (ResidueField R) {toCotangentSpace R ⟨x, hx⟩} := by
    apply le_antisymm
    · rintro _ ⟨y, hy, rfl⟩
      have hy' : (y : R) ∈ Ideal.span {x} := hk ▸ hy
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hy'
      have : y = r • (⟨x, hx⟩ : maximalIdeal R) := Subtype.ext (by simp [hr])
      rw [this, map_smulₛₗ]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      change x ∈ RingHom.ker (algebraMap R S)
      rw [hk]
      exact Ideal.mem_span_singleton_self x
  have hspan := spanFinrank_maximalIdeal_add_finrank_eq_of_surjective (R := R) (S := S) hsurj
  rw [himage] at hspan
  have hR := (isRegularLocalRing_iff R).mp ‹_›
  obtain ⟨d, hd⟩ := exists_nat_eq_of_le (ringKrullDim_nonneg_of_nontrivial (R := S))
    (ringKrullDim_le_spanFinrank_maximalIdeal S)
  rw [hd, ← hR] at hdim
  have hd1 : d + 1 = (maximalIdeal R).spanFinrank := by exact_mod_cast hdim
  rw [isRegularLocalRing_iff, hd]
  have hzero : toCotangentSpace R ⟨x, hx⟩ = 0 ↔ x ∈ maximalIdeal R ^ 2 := by
    rw [toCotangentSpace_eq_toCotangent, Ideal.toCotangent_eq_zero]
  by_cases h : x ∈ maximalIdeal R ^ 2
  · rw [hzero.mpr h, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot, add_zero] at hspan
    simp only [h, not_true_eq_false, iff_false]
    intro he
    have : (maximalIdeal S).spanFinrank = d := by exact_mod_cast he
    omega
  · rw [finrank_span_singleton (mt hzero.mp h)] at hspan
    simp only [h, not_false_eq_true, iff_true]
    exact_mod_cast (by omega : (maximalIdeal S).spanFinrank = d)

end Quotient

section Taylor

open MvPolynomial

variable {k : Type*} [Field k] {n : ℕ} (P : Fin n → k)

/-- The linear term `∑ ∂g/∂xᵢ(P) (xᵢ - Pᵢ)` of the Taylor expansion of `g` at `P`. -/
noncomputable def linearTerm (g : MvPolynomial (Fin n) k) : MvPolynomial (Fin n) k :=
  ∑ i, C (eval P (pderiv i g)) * (X i - C (P i))

theorem X_sub_mem (i : Fin n) : X i - C (P i) ∈ RingHom.ker (eval P) := by
  simp [RingHom.mem_ker]

theorem linearTerm_mem (g : MvPolynomial (Fin n) k) : linearTerm P g ∈ RingHom.ker (eval P) :=
  Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (X_sub_mem P i)

theorem linearTerm_mul_X (p : MvPolynomial (Fin n) k) (j : Fin n) :
    linearTerm P (p * X j) = C (P j) * linearTerm P p + C (eval P p) * (X j - C (P j)) := by
  have hsplit (i : Fin n) : C (eval P (pderiv i (p * X j))) * (X i - C (P i)) =
      C (P j) * (C (eval P (pderiv i p)) * (X i - C (P i))) +
        if j = i then C (eval P p) * (X j - C (P j)) else 0 := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    split_ifs with h
    · subst h
      rw [pderiv_X_self]
      simp only [mul_one, map_add, map_mul, eval_X]
      ring
    · rw [pderiv_X_of_ne h]
      simp only [mul_zero, zero_add, map_mul, eval_X]
      ring
  simp only [linearTerm, hsplit, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/-- Taylor's formula to first order: `g - g(P) - ∑ ∂g/∂xᵢ(P) (xᵢ - Pᵢ) ∈ M²`. -/
theorem taylorRemainder (g : MvPolynomial (Fin n) k) :
    g - C (eval P g) - linearTerm P g ∈ RingHom.ker (eval P) ^ 2 := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [linearTerm]
  | add p q hp hq =>
    convert add_mem hp hq using 1
    simp only [linearTerm, map_add, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X p j hp =>
    have key : p * X j - C (eval P (p * X j)) - linearTerm P (p * X j) =
        (p - C (eval P p) - linearTerm P p) * X j + linearTerm P p * (X j - C (P j)) := by
      rw [linearTerm_mul_X, map_mul, eval_X, map_mul]
      ring
    rw [key]
    refine add_mem (Ideal.mul_mem_right _ _ hp) ?_
    rw [pow_two]
    exact Ideal.mul_mem_mul (linearTerm_mem P p) (X_sub_mem P j)

theorem eval_pderiv_eq_zero {g : MvPolynomial (Fin n) k} (hg : g ∈ RingHom.ker (eval P) ^ 2)
    (i : Fin n) : eval P (pderiv i g) = 0 := by
  rw [pow_two] at hg
  refine Submodule.mul_induction_on hg (fun a ha b hb ↦ ?_) (fun a b ha hb ↦ ?_)
  · rw [RingHom.mem_ker] at ha hb
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, ha, hb,
      zero_mul, zero_mul, add_zero]
  · rw [map_add, map_add, ha, hb, add_zero]

/-- For `f(P) = 0`, `f ∈ M²` iff every `∂f/∂xᵢ` vanishes at `P`. -/
theorem mem_sq_iff {f : MvPolynomial (Fin n) k} (hf : f ∈ RingHom.ker (eval P)) :
    f ∈ RingHom.ker (eval P) ^ 2 ↔ ∀ i, eval P (pderiv i f) = 0 := by
  refine ⟨fun h i ↦ eval_pderiv_eq_zero P h i, fun h ↦ ?_⟩
  have := taylorRemainder P f
  rwa [RingHom.mem_ker.mp hf, map_zero, sub_zero,
    show linearTerm P f = 0 by simp [linearTerm, h], sub_zero] at this

end Taylor

section Hypersurface

open MvPolynomial

variable {k : Type*} [Field k] {n : ℕ}

theorem pointIdeal_isMaximal (P : Fin n → k) :
    (RingHom.ker (eval P : MvPolynomial (Fin n) k →+* k)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun a ↦ ⟨C a, eval_C a⟩

/-- **Exercise 11.1.** Let `𝔪` be the maximal ideal of `A = k[x₁, …, xₙ]/(f)` at a point `P` of
`f = 0`. Then `A_𝔪` is a regular local ring iff some `∂f/∂xᵢ` is nonzero at `P`. Here `𝔪` is
given by its preimage in `k[x]`, the ideal of polynomials vanishing at `P`. -/
theorem nonsingularRegular {f : MvPolynomial (Fin n) k} (hf : f ≠ 0) (P : Fin n → k)
    (m : Ideal (MvPolynomial (Fin n) k ⧸ Ideal.span {f})) [m.IsPrime]
    (hm : m.comap (Ideal.Quotient.mk _) = RingHom.ker (eval P)) :
    (∃ i, eval P (pderiv i f) ≠ 0) ↔ IsRegularLocalRing (Localization.AtPrime m) := by
  set M := RingHom.ker (eval P : MvPolynomial (Fin n) k →+* k)
  have : M.IsMaximal := pointIdeal_isMaximal P
  set π := Ideal.Quotient.mk (Ideal.span {f})
  have hfM : f ∈ M := by
    rw [← hm, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)]
    exact zero_mem _
  have hprime (s : MvPolynomial (Fin n) k) : s ∈ M.primeCompl ↔ π s ∈ m.primeCompl := by
    change s ∉ M ↔ π s ∉ m
    rw [← hm, Ideal.mem_comap]
  have : IsRegularLocalRing (Localization.AtPrime M) := isRegularRing_iff.mp inferInstance M
  let φ := Localization.localRingHom M m π hm.symm
  have surj : Function.Surjective φ := by
    intro z
    obtain ⟨⟨a, t⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (t : MvPolynomial (Fin n) k ⧸ Ideal.span {f})
    have hsM : s ∈ M.primeCompl := (hprime s).mpr (hs ▸ t.2)
    refine ⟨IsLocalization.mk' (Localization.AtPrime M) r ⟨s, hsM⟩, ?_⟩
    rw [Localization.localRingHom_mk']
    congr 1
    exact Subtype.ext hs
  have hker : RingHom.ker φ = Ideal.span {algebraMap _ (Localization.AtPrime M) f} := by
    apply le_antisymm
    · intro z hz
      obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective M.primeCompl z
      rw [RingHom.mem_ker, Localization.localRingHom_mk', IsLocalization.mk'_eq_zero_iff] at hz
      obtain ⟨⟨t, ht⟩, htr⟩ := hz
      obtain ⟨t', rfl⟩ := Ideal.Quotient.mk_surjective t
      have ht'M : t' ∈ M.primeCompl := (hprime t').mpr ht
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at htr
      obtain ⟨c, hc⟩ := htr
      rw [Ideal.mem_span_singleton']
      refine ⟨IsLocalization.mk' (Localization.AtPrime M) c (⟨t', ht'M⟩ * s), ?_⟩
      rw [mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_iff_eq,
        Submonoid.coe_mul]
      congr 1
      linear_combination (s : MvPolynomial (Fin n) k) * hc
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      change φ (algebraMap _ _ f) = 0
      rw [Localization.localRingHom_to_map,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f), map_zero]
  have hfm : algebraMap _ (Localization.AtPrime M) f ∈ maximalIdeal (Localization.AtPrime M) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hfM
  have hreg : algebraMap _ (Localization.AtPrime M) f ∈ (Localization.AtPrime M)⁰ :=
    mem_nonZeroDivisors_of_ne_zero fun h ↦ hf <|
      IsLocalization.injective (Localization.AtPrime M) M.primeCompl_le_nonZeroDivisors
        (h.trans (map_zero _).symm)
  have hsq : algebraMap _ (Localization.AtPrime M) f ∈ maximalIdeal (Localization.AtPrime M) ^ 2 ↔
      f ∈ M ^ 2 := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
    refine ⟨fun h ↦ ?_, Ideal.mem_map_of_mem _⟩
    obtain ⟨⟨a, s⟩, hs⟩ := (IsLocalization.mem_map_algebraMap_iff M.primeCompl _).mp h
    rw [← map_mul, IsLocalization.eq_iff_exists M.primeCompl] at hs
    obtain ⟨c, hc⟩ := hs
    have hrad : (M ^ 2).radical = M := by
      rw [Ideal.radical_pow _ two_ne_zero, Ideal.IsPrime.radical inferInstance]
    have hprim : (M ^ 2).IsPrimary :=
      Ideal.isPrimary_of_isMaximal_radical (by rw [hrad]; infer_instance)
    have hmem : f * (c * s) ∈ M ^ 2 := by
      have : (c : MvPolynomial (Fin n) k) * (f * s) ∈ M ^ 2 := hc ▸ Ideal.mul_mem_left _ _ a.2
      convert this using 1
      ring
    refine ((Ideal.isPrimary_iff.mp hprim).2 hmem).resolve_right fun h' ↦ ?_
    rw [hrad] at h'
    exact M.primeCompl.mul_mem c.2 s.2 h'
  rw [quotientRegular φ surj hker hfm hreg, hsq, mem_sq_iff P hfM]
  exact not_forall.symm

end Hypersurface

end AtiyahMacdonald.Chapter10
