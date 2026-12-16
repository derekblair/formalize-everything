module

public import AtiyahMacdonald.Chapter03Exercises
public import AtiyahMacdonald.CompletionsIdeals
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Exercise 10.8: convergent and formal power series

`A` is the local ring of the origin in `ℂⁿ`, the rational functions `f/g` with `g(0) ≠ 0`.
`B` is the ring of power series in `z₁, …, zₙ` that converge in some neighbourhood of the
origin, and `C = ℂ⟦z₁, …, zₙ⟧`, so that `A ⊂ B ⊂ C`. The exercise asks to show that `B` is a
local ring whose completion is `C`, and that `B` is flat over `A` if it is Noetherian.

* `Origin n` is `A`, the localization of `ℂ[z]` at the polynomials with `g(0) ≠ 0`.
* `series n` is `B`, a subalgebra of `C`. A series converges at `z` when the family
  `f_α z^α` over all multi-indices is summable, which in `ℂ` means absolutely.
* `weight r f = ∑ ‖f_α‖ r^{|α|}`, valued in `[0, ∞]`, is finite for some `r > 0` exactly when
  `f` converges near `0` (`converges_iff`). It is submultiplicative. The geometric series
  bounds the weight of `(1 - g)⁻¹` for `g` without constant term. So every series with
  nonzero constant term is a unit of `B`, and `B` is local.
* A convergent series of order `≥ k + 1` is `∑ zᵢ gᵢ` with each `gᵢ` convergent of order
  `≥ k` (`eq_sum_X_mul_quot`). Hence `𝔪_Bᵏ` consists of the convergent series of order `≥ k`.
* `completionEquiv` builds the completion of any ring with these two properties from
  total-degree truncations. So `B̂ ≅ C` as `B`-algebras.
* `C` is the completion of `ℂ[z]` at the origin. So it is flat over `ℂ[z]`, and hence over
  the localization `A`. If `B` is Noetherian, `C = B̂` is faithfully flat over `B` by 10.7.
  Descent (3.17) then makes `B` flat over `A`.
-/

@[expose] public section

noncomputable section

namespace AtiyahMacdonald.Completions.Convergent

open MvPowerSeries Finsupp
open scoped ENNReal NNReal Topology

/-! ### Order

`above k` is the ideal of series of order at least `k`: every term has total degree
at least `k`. -/

section Order

variable {σ K : Type*} [CommRing K]

/-- The series whose coefficients vanish below total degree `k`. -/
def above (k : ℕ) : Ideal (MvPowerSeries σ K) where
  carrier := {f | ∀ α : σ →₀ ℕ, α.degree < k → coeff α f = 0}
  add_mem' {f g} hf hg α h := by rw [map_add, hf α h, hg α h, add_zero]
  zero_mem' α _ := map_zero _
  smul_mem' c f hf α h := by
    classical
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have e : x.1.degree + x.2.degree = α.degree := by
      rw [← map_add, Finset.mem_antidiagonal.mp hx]
    rw [hf x.2 (by omega), mul_zero]

theorem mem_above {k : ℕ} {f : MvPowerSeries σ K} :
    f ∈ above k ↔ ∀ α : σ →₀ ℕ, α.degree < k → coeff α f = 0 := Iff.rfl

theorem mul_mem_above {a b : ℕ} {f g : MvPowerSeries σ K} (hf : f ∈ above a)
    (hg : g ∈ above b) : f * g ∈ above (a + b) := by
  classical
  intro α h
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have e : x.1.degree + x.2.degree = α.degree := by
    rw [← map_add, Finset.mem_antidiagonal.mp hx]
  by_cases h1 : x.1.degree < a
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

theorem mem_above_one {f : MvPowerSeries σ K} : f ∈ above 1 ↔ constantCoeff f = 0 := by
  refine ⟨fun h => ?_, fun h α hα => ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply]
    exact h 0 (by simp)
  · rw [Nat.lt_one_iff, degree_eq_zero_iff] at hα
    rw [hα, coeff_zero_eq_constantCoeff_apply, h]

theorem pow_mem_above {f : MvPowerSeries σ K} (hf : f ∈ above 1) (k : ℕ) :
    f ^ k ∈ above k := by
  induction k with
  | zero => intro α hα; simp at hα
  | succ k ih => rw [pow_succ]; exact mul_mem_above ih hf

/-- If `I` maps into the series without constant term, then `I ^ k` maps into `above k`. -/
theorem pow_le_comap_above {R : Type*} [CommRing R] (φ : R →+* MvPowerSeries σ K)
    {I : Ideal R} (h : I ≤ (above 1).comap φ) (k : ℕ) : I ^ k ≤ (above k).comap φ := by
  induction k with
  | zero => intro x _ α hα; simp at hα
  | succ k ih =>
    rw [pow_succ]
    refine Ideal.mul_le.mpr fun x hx y hy => ?_
    rw [Ideal.mem_comap, map_mul]
    exact mul_mem_above (ih hx) (h hy)

theorem coe_mem_above {k : ℕ} {p : MvPolynomial σ K} :
    (p : MvPowerSeries σ K) ∈ above k ↔ p ∈ MvPolynomial.idealOfVars σ K ^ k := by
  rw [MvPolynomial.mem_pow_idealOfVars_iff']
  simp only [mem_above, MvPolynomial.coeff_coe]

theorem truncTotal_sub_mem_above [Finite σ] (k : ℕ) (f : MvPowerSeries σ K) :
    (truncTotal k f : MvPowerSeries σ K) - f ∈ above k := by
  intro α h
  rw [map_sub, MvPolynomial.coeff_coe, coeff_truncTotal _ h, sub_self]

end Order

/-! ### The completion from truncations

Let `R` be a ring with maps `K[σ] → R → K⟦σ⟧` whose composite is the inclusion of the
polynomials. Suppose `Iᵏ` consists of the elements of `R` of order at least `k`. Then the
truncations below total degree `k` identify the `I`-adic completion of `R` with `K⟦σ⟧`. -/

section Criterion

variable {σ K R : Type*} [Finite σ] [CommRing K] [CommRing R] [Algebra R (MvPowerSeries σ K)]
  (I : Ideal R) (ψ : MvPolynomial σ K →+* R)
  (hψ : ∀ p, algebraMap R (MvPowerSeries σ K) (ψ p) = p)
  (hI : ∀ k r, r ∈ I ^ k ↔ algebraMap R (MvPowerSeries σ K) r ∈ above k)

omit [Finite σ] in
include hψ hI in
theorem le_comap_pow (k : ℕ) : MvPolynomial.idealOfVars σ K ^ k ≤ (I ^ k).comap ψ := by
  intro p hp
  rwa [Ideal.mem_comap, hI, hψ, coe_mem_above]

/-- Truncation below total degree `k`, read in `R ⧸ I ^ k`. -/
def level (k : ℕ) : MvPowerSeries σ K →+* R ⧸ I ^ k :=
  (Ideal.quotientMap (I ^ k) ψ (le_comap_pow I ψ hψ hI k)).comp
    (truncTotalAlgHom σ K k).toRingHom

theorem level_apply (k : ℕ) (f : MvPowerSeries σ K) :
    level I ψ hψ hI k f = Ideal.Quotient.mk (I ^ k) (ψ (truncTotal k f)) := by
  simp [level, Ideal.quotientMap_mk]

theorem level_compat {m k : ℕ} (hle : m ≤ k) :
    (Ideal.Quotient.factorPow I hle).comp (level I ψ hψ hI k) = level I ψ hψ hI m := by
  ext f
  rw [RingHom.comp_apply, level_apply, level_apply, Ideal.Quotient.factor_mk,
    Ideal.Quotient.eq, ← map_sub, hI, hψ, coe_mem_above]
  exact truncTotal_sub_truncTotal_mem_pow_idealOfVars hle le_rfl f

/-- The map from series to the completion, through truncations. -/
def toCompletion : MvPowerSeries σ K →+* AdicCompletion I R :=
  AdicCompletion.liftRingHom I (level I ψ hψ hI) (level_compat I ψ hψ hI)

theorem evalₐ_toCompletion (k : ℕ) (f : MvPowerSeries σ K) :
    AdicCompletion.evalₐ I k (toCompletion I ψ hψ hI f) =
      Ideal.Quotient.mk (I ^ k) (ψ (truncTotal k f)) := by
  rw [toCompletion, AdicCompletion.evalₐ_liftRingHom, level_apply]

theorem toCompletion_injective : Function.Injective (toCompletion I ψ hψ hI) := by
  refine (injective_iff_map_eq_zero _).mpr fun f hf => MvPowerSeries.ext fun α => ?_
  have h := congrArg (AdicCompletion.evalₐ I (α.degree + 1)) hf
  rw [evalₐ_toCompletion, map_zero, Ideal.Quotient.eq_zero_iff_mem, hI, hψ] at h
  have := h α (Nat.lt_succ_self _)
  rwa [MvPolynomial.coeff_coe, coeff_truncTotal _ (Nat.lt_succ_self _), ← map_zero (coeff α)]
    at this

theorem toCompletion_surjective : Function.Surjective (toCompletion I ψ hψ hI) := by
  intro x
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective I R x
  have compat {m k : ℕ} (hle : m ≤ k) : s.val k - s.val m ∈ I ^ m := by
    have := SModEq.sub_mem.mp (s.property hle)
    rw [smul_eq_mul, Ideal.mul_top] at this
    rw [← neg_sub]
    exact neg_mem this
  let f : MvPowerSeries σ K := fun α => coeff α (algebraMap R _ (s.val (α.degree + 1)))
  refine ⟨f, AdicCompletion.ext_evalₐ fun k => ?_⟩
  rw [evalₐ_toCompletion, AdicCompletion.evalₐ_mk, Ideal.Quotient.eq, hI, map_sub, hψ]
  intro α hα
  rw [map_sub, MvPolynomial.coeff_coe, coeff_truncTotal _ hα, sub_eq_zero]
  have := (hI _ _).mp (compat (Nat.succ_le_of_lt hα)) α (Nat.lt_succ_self _)
  rw [map_sub, map_sub, sub_eq_zero] at this
  exact this.symm

theorem toCompletion_bijective : Function.Bijective (toCompletion I ψ hψ hI) :=
  ⟨toCompletion_injective I ψ hψ hI, toCompletion_surjective I ψ hψ hI⟩

/-- The completion of `R` is the formal power series ring, compatibly with `R → K⟦σ⟧`. -/
def completionEquiv : AdicCompletion I R ≃ₐ[R] MvPowerSeries σ K :=
  AlgEquiv.ofRingEquiv (f := (RingEquiv.ofBijective (toCompletion I ψ hψ hI)
    (toCompletion_bijective I ψ hψ hI)).symm) fun r => by
    rw [RingEquiv.symm_apply_eq]
    refine AdicCompletion.ext_evalₐ fun k => ?_
    rw [RingEquiv.ofBijective_apply, evalₐ_toCompletion, AlgHom.commutes,
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.mk_eq_mk_iff_sub_mem, hI, map_sub, hψ]
    rw [← neg_sub, neg_mem_iff]
    exact truncTotal_sub_mem_above k _

end Criterion

/-! ### The weight of a power series -/

section Weight

variable {σ : Type*}

/-- The weighted norm `∑ ‖f_α‖ r^{|α|}` of a power series, in `[0, ∞]`. -/
def weight (r : ℝ≥0) (f : MvPowerSeries σ ℂ) : ℝ≥0∞ :=
  ∑' α : σ →₀ ℕ, ((‖coeff α f‖₊ * r ^ α.degree : ℝ≥0) : ℝ≥0∞)

theorem weight_add_le (r : ℝ≥0) (f g : MvPowerSeries σ ℂ) :
    weight r (f + g) ≤ weight r f + weight r g := by
  rw [weight, weight, weight, ← tsum_add]
  refine tsum_le_tsum fun α => ?_
  rw [← ENNReal.coe_add, ENNReal.coe_le_coe, ← add_mul, map_add]
  gcongr
  exact nnnorm_add_le _ _

theorem weight_mul_le (r : ℝ≥0) (f g : MvPowerSeries σ ℂ) :
    weight r (f * g) ≤ weight r f * weight r g := by
  classical
  set F : (σ →₀ ℕ) → ℝ≥0∞ := fun β => ((‖coeff β f‖₊ * r ^ β.degree : ℝ≥0) : ℝ≥0∞)
  set G : (σ →₀ ℕ) → ℝ≥0∞ := fun γ => ((‖coeff γ g‖₊ * r ^ γ.degree : ℝ≥0) : ℝ≥0∞)
  have key : weight r f * weight r g =
      ∑' α, ∑ x ∈ Finset.antidiagonal α, F x.1 * G x.2 := by
    rw [weight, weight, ← ENNReal.tsum_mul_right]
    simp_rw [← ENNReal.tsum_mul_left]
    rw [← tsum_prod, ← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq,
      tsum_sigma']
    exact tsum_congr fun α => Finset.tsum_subtype (Finset.antidiagonal α) (fun x => F x.1 * G x.2)
  rw [key, weight]
  refine tsum_le_tsum fun α => ?_
  rw [coeff_mul]
  calc ((‖∑ x ∈ Finset.antidiagonal α, coeff x.1 f * coeff x.2 g‖₊ * r ^ α.degree : ℝ≥0)
        : ℝ≥0∞)
      ≤ ((∑ x ∈ Finset.antidiagonal α,
          ‖coeff x.1 f‖₊ * r ^ x.1.degree * (‖coeff x.2 g‖₊ * r ^ x.2.degree) : ℝ≥0)
          : ℝ≥0∞) := by
        rw [ENNReal.coe_le_coe]
        calc ‖∑ x ∈ Finset.antidiagonal α, coeff x.1 f * coeff x.2 g‖₊ * r ^ α.degree
            ≤ (∑ x ∈ Finset.antidiagonal α, ‖coeff x.1 f‖₊ * ‖coeff x.2 g‖₊) * r ^ α.degree := by
              gcongr
              exact (nnnorm_sum_le _ _).trans
                (Finset.sum_le_sum fun x _ => nnnorm_mul_le _ _)
          _ = ∑ x ∈ Finset.antidiagonal α,
                ‖coeff x.1 f‖₊ * r ^ x.1.degree * (‖coeff x.2 g‖₊ * r ^ x.2.degree) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun x hx => ?_
              rw [← Finset.mem_antidiagonal.mp hx, map_add, pow_add]
              ring
    _ = ∑ x ∈ Finset.antidiagonal α, F x.1 * G x.2 := by
        rw [ENNReal.ofNNReal_finsetSum]
        simp only [F, G, ENNReal.coe_mul]

theorem weight_one (r : ℝ≥0) : weight r (1 : MvPowerSeries σ ℂ) = 1 := by
  classical
  rw [weight, tsum_eq_single 0 fun α hα => by simp [coeff_one, hα]]
  simp

theorem weight_pow_le (r : ℝ≥0) (f : MvPowerSeries σ ℂ) (k : ℕ) :
    weight r (f ^ k) ≤ weight r f ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, weight_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (weight_mul_le r _ f).trans (mul_le_mul_left ih _)

theorem weight_coe_lt_top (r : ℝ≥0) (p : MvPolynomial σ ℂ) :
    weight r (p : MvPowerSeries σ ℂ) < ⊤ := by
  classical
  rw [weight, tsum_eq_sum (s := p.support) fun α hα => by
    rw [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.mp hα]
    simp]
  exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.coe_lt_top

theorem weight_mono {r s : ℝ≥0} (h : r ≤ s) (f : MvPowerSeries σ ℂ) :
    weight r f ≤ weight s f :=
  tsum_le_tsum fun α => ENNReal.coe_le_coe.mpr (by gcongr)

/-- Without constant term, shrinking the radius by `t ≤ 1` shrinks the weight by `t`. -/
theorem weight_mul_radius_le {t : ℝ≥0} (ht : t ≤ 1) (r : ℝ≥0) {f : MvPowerSeries σ ℂ}
    (hf : constantCoeff f = 0) : weight (t * r) f ≤ t * weight r f := by
  rw [weight, weight, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun α => ?_
  rw [← ENNReal.coe_mul, ENNReal.coe_le_coe]
  by_cases hα : α = 0
  · simp [hα, coeff_zero_eq_constantCoeff_apply, hf]
  · have hd : α.degree ≠ 0 := by rwa [Ne, degree_eq_zero_iff]
    calc ‖coeff α f‖₊ * (t * r) ^ α.degree = t ^ α.degree * (‖coeff α f‖₊ * r ^ α.degree) := by
          ring
      _ ≤ t * (‖coeff α f‖₊ * r ^ α.degree) := by
          gcongr
          exact pow_le_of_le_one zero_le ht hd

/-- The inverse of `1 - g` is the geometric series in `g`, so its weight is at most
`(1 - weight r g)⁻¹`. -/
theorem weight_inv_le (r : ℝ≥0) {g : MvPowerSeries σ ℂ} (hg : constantCoeff g = 0) :
    weight r (1 - g)⁻¹ ≤ (1 - weight r g)⁻¹ := by
  set h := (1 - g)⁻¹
  have hh : h * (1 - g) = 1 := MvPowerSeries.inv_mul_cancel _ (by simp [hg])
  have coeff_h (α : σ →₀ ℕ) :
      coeff α h = ∑ j ∈ Finset.range (α.degree + 1), coeff α (g ^ j) := by
    set m := α.degree + 1
    have e : h - ∑ j ∈ Finset.range m, g ^ j = h * g ^ m := by
      calc h - ∑ j ∈ Finset.range m, g ^ j
          = h - h * (1 - g) * ∑ j ∈ Finset.range m, g ^ j := by rw [hh, one_mul]
        _ = h * g ^ m := by rw [mul_assoc, mul_neg_geom_sum]; ring
    have hm := (above m).mul_mem_left h (pow_mem_above (mem_above_one.mpr hg) m)
    rw [← e] at hm
    have := hm α (Nat.lt_succ_self _)
    rwa [map_sub, map_sum, sub_eq_zero] at this
  calc weight r h = ∑' α, ((‖coeff α h‖₊ * r ^ α.degree : ℝ≥0) : ℝ≥0∞) := rfl
    _ ≤ ∑' α, ∑' j, ((‖coeff α (g ^ j)‖₊ * r ^ α.degree : ℝ≥0) : ℝ≥0∞) := by
      refine tsum_le_tsum fun α => ?_
      rw [coeff_h α]
      refine le_trans ?_ (sum_le_tsum (Finset.range (α.degree + 1)))
      rw [← ENNReal.ofNNReal_finsetSum, ENNReal.coe_le_coe, ← Finset.sum_mul]
      gcongr
      exact nnnorm_sum_le _ _
    _ = ∑' j, weight r (g ^ j) := tsum_comm
    _ ≤ ∑' j, weight r g ^ j := tsum_le_tsum fun j => weight_pow_le r g j
    _ = (1 - weight r g)⁻¹ := ENNReal.tsum_geometric _

end Weight

/-! ### The ring `B` of convergent power series -/

section Series

variable {n : ℕ}

/-- The series converges at every point of some neighbourhood of the origin of `ℂⁿ`. -/
def Converges (f : MvPowerSeries (Fin n) ℂ) : Prop :=
  ∃ U ∈ 𝓝 (0 : Fin n → ℂ), ∀ z ∈ U,
    Summable fun α : Fin n →₀ ℕ => coeff α f * ∏ i, z i ^ α i

/-- A series converges near `0` exactly when its weight is finite for some radius. -/
theorem converges_iff {f : MvPowerSeries (Fin n) ℂ} :
    Converges f ↔ ∃ r : ℝ≥0, 0 < r ∧ weight r f < ⊤ := by
  constructor
  · rintro ⟨U, hU, h⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    let r : ℝ≥0 := ⟨ε / 2, by positivity⟩
    have hr : (r : ℝ) = ε / 2 := rfl
    have hnorm : ‖((r : ℝ) : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, NNReal.abs_eq]
    have hz : (fun _ : Fin n => ((r : ℝ) : ℂ)) ∈ U := by
      refine hball (mem_ball_zero_iff.mpr (lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg
        (by positivity)).mpr fun i => ?_) (half_lt_self hε)))
      rw [hnorm, hr]
    have hs := summable_norm_iff.mpr (h _ hz)
    refine ⟨r, NNReal.coe_pos.mp (by rw [hr]; positivity), ?_⟩
    rw [weight, lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
    refine hs.congr fun α => ?_
    rw [norm_mul, norm_prod, NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm, degree_eq_sum,
      ← Finset.prod_pow_eq_pow_sum]
    simp only [norm_pow, hnorm]
  · rintro ⟨r, hr, hf⟩
    refine ⟨Metric.ball 0 r, Metric.ball_mem_nhds 0 hr, fun z hz => ?_⟩
    have hs : Summable fun α : Fin n →₀ ℕ => ((‖coeff α f‖₊ * r ^ α.degree : ℝ≥0) : ℝ) :=
      NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hf.ne)
    refine Summable.of_norm_bounded hs fun α => ?_
    rw [norm_mul, norm_prod, NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm, degree_eq_sum,
      ← Finset.prod_pow_eq_pow_sum]
    gcongr with i
    rw [norm_pow]
    gcongr
    exact (norm_le_pi_norm z i).trans (mem_ball_zero_iff.mp hz).le

theorem converges_coe (p : MvPolynomial (Fin n) ℂ) : Converges (p : MvPowerSeries (Fin n) ℂ) :=
  converges_iff.mpr ⟨1, one_pos, weight_coe_lt_top 1 p⟩

variable (n) in
/-- `B`, the power series in `z₁, …, zₙ` converging in some neighbourhood of the origin. -/
def series : Subalgebra ℂ (MvPowerSeries (Fin n) ℂ) where
  carrier := {f | Converges f}
  mul_mem' {f g} hf hg := by
    obtain ⟨r, hr, hf⟩ := converges_iff.mp hf
    obtain ⟨s, hs, hg⟩ := converges_iff.mp hg
    refine converges_iff.mpr ⟨min r s, lt_min hr hs, (weight_mul_le _ f g).trans_lt ?_⟩
    exact ENNReal.mul_lt_top ((weight_mono (min_le_left r s) f).trans_lt hf)
      ((weight_mono (min_le_right r s) g).trans_lt hg)
  add_mem' {f g} hf hg := by
    obtain ⟨r, hr, hf⟩ := converges_iff.mp hf
    obtain ⟨s, hs, hg⟩ := converges_iff.mp hg
    refine converges_iff.mpr ⟨min r s, lt_min hr hs, (weight_add_le _ f g).trans_lt ?_⟩
    exact ENNReal.add_lt_top.mpr ⟨(weight_mono (min_le_left r s) f).trans_lt hf,
      (weight_mono (min_le_right r s) g).trans_lt hg⟩
  algebraMap_mem' c := by
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      ← MvPolynomial.coe_C]
    exact converges_coe _

theorem mem_series {f : MvPowerSeries (Fin n) ℂ} :
    f ∈ series n ↔ ∃ r : ℝ≥0, 0 < r ∧ weight r f < ⊤ :=
  converges_iff

theorem coe_mem (p : MvPolynomial (Fin n) ℂ) : (p : MvPowerSeries (Fin n) ℂ) ∈ series n :=
  converges_coe p

/-- If `g` has no constant term and converges, so does `(1 - g)⁻¹`. -/
theorem one_sub_inv_mem {g : MvPowerSeries (Fin n) ℂ} (hg : g ∈ series n)
    (h0 : constantCoeff g = 0) : (1 - g)⁻¹ ∈ series n := by
  obtain ⟨R, hR, hgR⟩ := mem_series.mp hg
  obtain ⟨t, ht, htW⟩ := ENNReal.exists_nnreal_pos_mul_lt hgR.ne one_ne_zero
  have hlt : weight (min t 1 * R) g < 1 :=
    (weight_mul_radius_le (min_le_right t 1) R h0).trans_lt (lt_of_le_of_lt
      (mul_le_mul_left (ENNReal.coe_le_coe.mpr (min_le_left t 1)) _) htW)
  refine mem_series.mpr ⟨min t 1 * R, mul_pos (lt_min ht one_pos) hR, ?_⟩
  exact (weight_inv_le _ h0).trans_lt (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hlt))

/-- The units of `B` are the series with nonzero constant term. -/
theorem isUnit_iff {f : series n} :
    IsUnit f ↔ constantCoeff (f : MvPowerSeries (Fin n) ℂ) ≠ 0 := by
  constructor
  · intro h
    exact (MvPowerSeries.isUnit_iff_constantCoeff.mp (h.map (series n).val)).ne_zero
  · intro h
    set c := constantCoeff (f : MvPowerSeries (Fin n) ℂ)
    set g := 1 - C c⁻¹ * (f : MvPowerSeries (Fin n) ℂ)
    have hC : C c⁻¹ ∈ series n := by rw [← MvPolynomial.coe_C]; exact coe_mem _
    have hg : g ∈ series n := sub_mem (one_mem _) (mul_mem hC f.2)
    have h0 : constantCoeff g = 0 := by simp [g, c, h]
    have e : 1 - g = C c⁻¹ * (f : MvPowerSeries (Fin n) ℂ) := by simp [g]
    refine IsUnit.of_mul_eq_one (a := f) ⟨C c⁻¹ * (1 - g)⁻¹, mul_mem hC (one_sub_inv_mem hg h0)⟩
      (Subtype.ext ?_)
    change (f : MvPowerSeries (Fin n) ℂ) * (C c⁻¹ * (1 - g)⁻¹) = 1
    rw [← mul_assoc, mul_comm _ (C c⁻¹), ← e]
    exact MvPowerSeries.mul_inv_cancel _ (by simp [h0])

/-- `B` is a local ring. -/
instance : IsLocalRing (series n) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f => by
    by_cases h : constantCoeff (f : MvPowerSeries (Fin n) ℂ) = 0
    · right
      rw [isUnit_iff]
      simp [h]
    · exact Or.inl (isUnit_iff.mpr h)

/-- The maximal ideal of `B` consists of the series vanishing at the origin. -/
theorem mem_maximalIdeal {f : series n} :
    f ∈ IsLocalRing.maximalIdeal (series n) ↔
      constantCoeff (f : MvPowerSeries (Fin n) ℂ) = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff, not_not]

end Series

/-! ### Powers of the maximal ideal and the completion of `B` -/

section Division

variable {n : ℕ}

theorem above_anti {a b : ℕ} (h : a ≤ b) : (above b : Ideal (MvPowerSeries (Fin n) ℂ)) ≤ above a :=
  fun _ hf α hα => hf α (lt_of_lt_of_le hα h)

open Classical in
/-- The terms `f_α z^α` whose first variable is `zᵢ` (`αᵢ ≥ 1` and `αⱼ = 0` for `j < i`),
divided by `zᵢ`. -/
def quot (f : MvPowerSeries (Fin n) ℂ) (i : Fin n) : MvPowerSeries (Fin n) ℂ :=
  fun β => if ∀ j < i, β j = 0 then coeff (β + single i 1) f else 0

open Classical in
theorem coeff_quot (f : MvPowerSeries (Fin n) ℂ) (i : Fin n) (β : Fin n →₀ ℕ) :
    coeff β (quot f i) = if ∀ j < i, β j = 0 then coeff (β + single i 1) f else 0 :=
  rfl

theorem quot_mem_above {k : ℕ} {f : MvPowerSeries (Fin n) ℂ} (hf : f ∈ above (k + 1))
    (i : Fin n) : quot f i ∈ above k := by
  intro β hβ
  rw [coeff_quot]
  split_ifs
  · exact hf _ (by rw [map_add, degree_single]; omega)
  · rfl

theorem weight_quot_le (r : ℝ≥0) (f : MvPowerSeries (Fin n) ℂ) (i : Fin n) :
    weight r (quot f i) * r ≤ weight r f := by
  rw [weight, ← ENNReal.tsum_mul_right]
  refine le_trans ?_ (tsum_comp_le_tsum_of_injective (add_left_injective (single i 1))
    fun α => ((‖coeff α f‖₊ * r ^ α.degree : ℝ≥0) : ℝ≥0∞))
  refine tsum_le_tsum fun β => ?_
  rw [← ENNReal.coe_mul, ENNReal.coe_le_coe, coeff_quot]
  split_ifs
  · rw [map_add, degree_single, pow_succ, mul_assoc]
  · simp

/-- A series without constant term is `∑ zᵢ · quot f i`. -/
theorem eq_sum_X_mul_quot {f : MvPowerSeries (Fin n) ℂ} (hf : constantCoeff f = 0) :
    f = ∑ i, X i * quot f i := by
  classical
  ext α
  rw [map_sum]
  simp_rw [X_def, coeff_monomial_mul, one_mul, coeff_quot]
  by_cases hα : α = 0
  · subst hα
    rw [coeff_zero_eq_constantCoeff_apply, hf]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [ite_eq_right_iff]
    intro h
    simpa using h i
  · have hs : α.support.Nonempty := Finsupp.support_nonempty_iff.mpr hα
    have hmin := Finset.min'_mem α.support hs
    rw [Finset.sum_eq_single (α.support.min' hs)]
    · have h1 : single (α.support.min' hs) 1 ≤ α := by
        rw [Finsupp.single_le_iff]
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmin)
      have h2 : ∀ j < α.support.min' hs,
          ((α - single (α.support.min' hs) 1 : Fin n →₀ ℕ) j) = 0 := by
        intro j hj
        rw [Finsupp.tsub_apply, Finsupp.single_apply, ite_eq_right hj.ne', Nat.sub_zero]
        by_contra hne
        have hle : α.support.min' hs ≤ j :=
          Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hne)
        exact absurd hle (not_le.mpr hj)
      rw [ite_eq_left h1, ite_eq_left h2, tsub_add_cancel_of_le h1]
    · intro i _ hi
      split_ifs with h1 h2
      · exfalso
        have hle : α.support.min' hs ≤ i := Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr
          (Nat.one_le_iff_ne_zero.mp (Finsupp.single_le_iff.mp h1)))
        have := h2 _ (lt_of_le_of_ne hle (Ne.symm hi))
        rw [Finsupp.tsub_apply, Finsupp.single_apply, ite_eq_right hi, Nat.sub_zero] at this
        exact Finsupp.mem_support_iff.mp hmin this
      · rfl
      · rfl
    · intro h
      exact absurd (Finset.mem_univ _) h

theorem quot_mem {f : MvPowerSeries (Fin n) ℂ} (hf : f ∈ series n) (i : Fin n) :
    quot f i ∈ series n := by
  obtain ⟨r, hr, hw⟩ := mem_series.mp hf
  refine mem_series.mpr ⟨r, hr, lt_top_iff_ne_top.mpr fun htop => ?_⟩
  have h := weight_quot_le r f i
  rw [htop, ENNReal.top_mul (ENNReal.coe_ne_zero.mpr hr.ne')] at h
  exact hw.ne (top_le_iff.mp h)

theorem X_mem (i : Fin n) : (X i : MvPowerSeries (Fin n) ℂ) ∈ series n := by
  rw [← MvPolynomial.coe_X]
  exact coe_mem _

/-- `𝔪_Bᵏ` consists of the convergent series without terms of total degree `< k`. -/
theorem mem_maximalIdeal_pow {k : ℕ} {f : series n} :
    f ∈ IsLocalRing.maximalIdeal (series n) ^ k ↔
      (f : MvPowerSeries (Fin n) ℂ) ∈ above k := by
  constructor
  · intro h
    exact pow_le_comap_above (series n).val.toRingHom
      (fun x hx => mem_above_one.mpr (mem_maximalIdeal.mp hx)) k h
  · induction k generalizing f with
    | zero => intro _; simp
    | succ k ih =>
      intro hf
      have hf0 : constantCoeff (f : MvPowerSeries (Fin n) ℂ) = 0 :=
        mem_above_one.mp (above_anti (Nat.le_add_left 1 k) hf)
      have e : f = ∑ i, (⟨X i, X_mem i⟩ : series n) * ⟨quot f i, quot_mem f.2 i⟩ :=
        Subtype.ext (by simpa using eq_sum_X_mul_quot hf0)
      rw [e, pow_succ']
      refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul ?_ (ih (quot_mem_above hf i))
      exact mem_maximalIdeal.mpr (by simp)

variable (n) in
/-- Polynomials converge everywhere. -/
def polynomial : MvPolynomial (Fin n) ℂ →+* series n :=
  MvPolynomial.coeToMvPowerSeries.ringHom.codRestrict (series n) coe_mem

variable (n) in
/-- The completion of `B` for its maximal ideal is `ℂ⟦z₁, …, zₙ⟧`. -/
def completion :
    AdicCompletion (IsLocalRing.maximalIdeal (series n)) (series n) ≃ₐ[series n]
      MvPowerSeries (Fin n) ℂ :=
  completionEquiv _ (polynomial n) (fun _ => rfl) fun _ _ => mem_maximalIdeal_pow

end Division

/-! ### The local ring of the origin and flatness -/

section Origin

variable {n : ℕ}

instance : (MvPolynomial.idealOfVars (Fin n) ℂ).IsPrime :=
  MvPolynomial.isPrime_idealOfVars (Fin n) ℂ

variable (n) in
/-- `A`, the local ring of the origin in `ℂⁿ`: the quotients `f/g` of polynomials with
`g(0) ≠ 0` (`mem_idealOfVars`). -/
abbrev Origin := Localization.AtPrime (MvPolynomial.idealOfVars (Fin n) ℂ)

theorem constantCoeff_coe (p : MvPolynomial (Fin n) ℂ) :
    constantCoeff (p : MvPowerSeries (Fin n) ℂ) = MvPolynomial.constantCoeff p := by
  rw [← coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
    MvPolynomial.constantCoeff_eq]

/-- The polynomials that are not inverted in `A` are those vanishing at the origin. -/
theorem mem_idealOfVars {p : MvPolynomial (Fin n) ℂ} :
    p ∈ MvPolynomial.idealOfVars (Fin n) ℂ ↔ MvPolynomial.constantCoeff p = 0 := by
  rw [← pow_one (MvPolynomial.idealOfVars (Fin n) ℂ), ← coe_mem_above, mem_above_one,
    constantCoeff_coe]

theorem polynomial_isUnit (y : (MvPolynomial.idealOfVars (Fin n) ℂ).primeCompl) :
    IsUnit (polynomial n y) := by
  rw [isUnit_iff]
  change constantCoeff ((y : MvPolynomial (Fin n) ℂ) : MvPowerSeries (Fin n) ℂ) ≠ 0
  rw [constantCoeff_coe]
  exact fun h => y.2 (mem_idealOfVars.mpr h)

instance : Algebra (Origin n) (series n) :=
  (IsLocalization.lift (M := (MvPolynomial.idealOfVars (Fin n) ℂ).primeCompl) (S := Origin n)
    polynomial_isUnit).toAlgebra

theorem algebraMap_origin (p : MvPolynomial (Fin n) ℂ) :
    algebraMap (Origin n) (series n) (algebraMap _ (Origin n) p) = polynomial n p :=
  IsLocalization.lift_eq _ _

/-- `A ⊂ B`. -/
theorem algebraMap_injective : Function.Injective (algebraMap (Origin n) (series n)) := by
  refine (IsLocalization.lift_injective_iff _).mpr fun x y => ?_
  rw [(IsLocalization.injective (Origin n)
    (Ideal.primeCompl_le_nonZeroDivisors (MvPolynomial.idealOfVars (Fin n) ℂ))).eq_iff]
  exact ⟨fun h => h ▸ rfl, fun h => MvPolynomial.coe_injective _ _ (congrArg Subtype.val h)⟩

/-- `C` is flat over the polynomial ring: it is the completion at the origin. -/
theorem flat_polynomial : Module.Flat (MvPolynomial (Fin n) ℂ) (MvPowerSeries (Fin n) ℂ) :=
  Module.Flat.of_linearEquiv (MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) ℂ).toLinearEquiv

/-- If `B` is Noetherian, it is flat over `A`. -/
theorem flat [IsNoetherianRing (series n)] : Module.Flat (Origin n) (series n) := by
  let _ : Algebra (Origin n) (MvPowerSeries (Fin n) ℂ) :=
    ((algebraMap (series n) _).comp (algebraMap (Origin n) (series n))).toAlgebra
  have _ : IsScalarTower (Origin n) (series n) (MvPowerSeries (Fin n) ℂ) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower (MvPolynomial (Fin n) ℂ) (Origin n) (MvPowerSeries (Fin n) ℂ) :=
    IsScalarTower.of_algebraMap_eq fun p => by
      change _ = ((algebraMap (Origin n) (series n) (algebraMap _ (Origin n) p) : series n) :
        MvPowerSeries (Fin n) ℂ)
      rw [algebraMap_origin, MvPowerSeries.algebraMap_apply', Algebra.algebraMap_self,
        MvPowerSeries.map_id, RingHom.id_apply]
      rfl
  have _ := flat_polynomial (n := n)
  have _ : Module.Flat (Origin n) (MvPowerSeries (Fin n) ℂ) :=
    (Module.flat_iff_of_isLocalization (Origin n)
      (MvPolynomial.idealOfVars (Fin n) ℂ).primeCompl _).mpr inferInstance
  have _ : Module.FaithfullyFlat (series n)
      (AdicCompletion (IsLocalRing.maximalIdeal (series n)) (series n)) :=
    (exercise10_7 _).mpr (by
      rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top])
  have _ : Module.FaithfullyFlat (series n) (MvPowerSeries (Fin n) ℂ) :=
    Module.FaithfullyFlat.of_linearEquiv _ _ (completion n).symm.toLinearEquiv
  exact Chapter03.exercise17 (Origin n) (series n) (MvPowerSeries (Fin n) ℂ)

end Origin

/-- **Exercise 10.8.** `A ⊂ B ⊂ C` for the local ring `A` of the origin in `ℂⁿ`, the ring `B`
of convergent power series and the formal power series ring `C`. `B` is a local ring, its
completion is `C`, and if `B` is Noetherian then `B` is flat over `A`. -/
theorem exercise10_8 (n : ℕ) :
    IsLocalRing (series n) ∧
      Nonempty (AdicCompletion (IsLocalRing.maximalIdeal (series n)) (series n) ≃ₐ[series n]
        MvPowerSeries (Fin n) ℂ) ∧
      Function.Injective (algebraMap (Origin n) (series n)) ∧
      (IsNoetherianRing (series n) → Module.Flat (Origin n) (series n)) :=
  ⟨inferInstance, ⟨completion n⟩, algebraMap_injective, fun _ => flat⟩

end AtiyahMacdonald.Completions.Convergent
