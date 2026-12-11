import Marcus.Ch6.Defs
import TauCeti.NumberTheory.NumberField.Global.RayClass.Count.TrivialModulus
import TauCeti.NumberTheory.NumberField.Global.RayClass.Count.Asymptotic
import TauCeti.NumberTheory.NumberField.Global.RayClass.MainTerm

/-!
# Marcus, Chapter 6 — counting ideals (`T39`, `T39.C`, `T40`, `T41`, `C6.L1` – `C6.L3`)

* `T39`, `T39.C`: `i_C(t)/t → κ` and `i(t)/t → hκ` (Mathlib's `NumberField.Ideal` limits);
* `T40`, `T41`: `i_C(t) = κ t + O(t^{1-1/n})` and `i(t) = hκ t + O(t^{1-1/n})` (TauCeti's
  ray-class and ideal-counting asymptotics, at the trivial modulus); TauCeti's error exponent is
  exactly the dossier's `1 - 1/n`;
* `C6.L1`: `D₁` is bounded, Jordan measurable, of volume `2^r π^s reg` (and, as an extra result,
  a group lemma on coset representatives);
* `C6.L2`: lattice points in `t^{1/n} D₁` (and, as an extra result, the same count for a bounded
  set with Lipschitz-parametrizable boundary in any finite-dimensional real normed space);
* `C6.L3`: the cells meeting the boundary of `t^{1/n} D₁` have total volume `O(t^{1-1/n})`.
-/

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.mixedEmbedding
open TauCeti.GlobalNumberFields
open Module Filter Topology MeasureTheory Bornology Asymptotics
open scoped nonZeroDivisors Real Pointwise

namespace Marcus

namespace Aux.ch6

variable (K : Type*) [Field K] [NumberField K]

theorem oneEquivClassGroup_idealClass (I : integralIdealsPrimeTo (Modulus.one K)) :
    oneEquivClassGroup (idealClass (Modulus.one K) I) =
      ClassGroup.mk0 (integralIdealsPrimeToOneEquiv I) := by
  rw [idealClass_apply, oneEquivClassGroup_rayClassMk, ← ClassGroup.mk_mk0 K]
  congr 1

theorem classIdealCount_eq (C : ClassGroup (𝓞 K)) (t : ℝ) :
    classIdealCount K C t =
      rayClassIdealCountingFunction (Modulus.one K) (oneEquivClassGroup.symm C) t := by
  rw [classIdealCount, rayClassIdealCountingFunction]
  symm
  refine Nat.card_congr (Equiv.subtypeEquiv integralIdealsPrimeToOneEquiv fun I ↦ ?_)
  rw [MulEquiv.eq_symm_apply, oneEquivClassGroup_idealClass,
    integralIdealsPrimeToOneEquiv_apply_coe, and_comm]

theorem kappa_eq_residue_div : kappa K = dedekindZeta_residue K / classNumber K := by
  have h := (C6.D3 K).2.2
  have hh : (classNumber K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (classNumber_ne_zero K)
  rw [← h, mul_div_cancel_left₀ _ hh]

theorem kappa_eq_two_pow_add : kappa K = 2 ^ (numRealEmbeddings K + numComplexPairs K) *
    π ^ numComplexPairs K * regulator K / (numRootsOfUnity K * Real.sqrt |(discr K : ℝ)|) := by
  rw [kappa, pow_add, mul_pow]
  ring

/-- If `f(t) - κ t = O(t^{1-1/n})` then `f(t)/t → κ`. -/
theorem tendsto_div_of_isBigO {f : ℝ → ℝ} {κ : ℝ}
    (h : (fun t ↦ f t - κ * t) =O[atTop] fun t ↦ t ^ (1 - (finrank ℚ K : ℝ)⁻¹)) :
    Tendsto (fun t ↦ f t / t) atTop (𝓝 κ) := by
  have hn : (0 : ℝ) < (finrank ℚ K : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr finrank_pos)
  have h1 : (fun t ↦ (f t - κ * t) * t⁻¹) =O[atTop] fun t ↦ t ^ (-(finrank ℚ K : ℝ)⁻¹) := by
    refine (h.mul (isBigO_refl (fun t : ℝ ↦ t⁻¹) atTop)).congr'
      (Eventually.of_forall fun _ ↦ rfl) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← Real.rpow_neg_one t, ← Real.rpow_add ht]
    congr 1
    ring
  have h2 := h1.trans_tendsto (tendsto_rpow_neg_atTop hn)
  have h3 : Tendsto (fun t ↦ (f t - κ * t) * t⁻¹ + κ) atTop (𝓝 κ) := by
    simpa using h2.add_const κ
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  field_simp
  ring

/-- `D` is a set of coset representatives for `S`: every coset `g S` contains exactly one point
of `D`. -/
def IsCosetReps {G : Type*} [CommGroup G] (S : Subgroup G) (D : Set G) : Prop :=
  ∀ g : G, ∃! d : G, d ∈ D ∧ g * d⁻¹ ∈ S

end Aux.ch6

open Aux.ch6

variable (K : Type*) [Field K] [NumberField K]

/-- **`T39`** — Marcus, Theorem 39 (p. 112), limit form.
For every ideal class `C`, `i_C(t)/t → 2^r (2π)^s reg(K) / (w √|disc|)` as `t → ∞`. -/
theorem T39 (C : ClassGroup (𝓞 K)) :
    Tendsto (fun t : ℝ ↦ (classIdealCount K C t : ℝ) / t) atTop
      (𝓝 (2 ^ numRealEmbeddings K * (2 * π) ^ numComplexPairs K * regulator K /
        (numRootsOfUnity K * Real.sqrt |(discr K : ℝ)|))) := by
  change Tendsto _ atTop (𝓝 (kappa K))
  rw [(C6.D3 K).1]
  exact NumberField.Ideal.tendsto_norm_le_and_mk_eq_div_atTop K C

/-- **`T40`** — Marcus, Theorem 40 (p. 121).
For every ideal class `C`, `i_C(t) = κ t + O(t^{1-1/n})` with `κ = 2^r (2π)^s reg / (w √|disc|)`
and `n = [K : ℚ]`. -/
theorem T40 (C : ClassGroup (𝓞 K)) :
    (fun t : ℝ ↦ (classIdealCount K C t : ℝ) -
      2 ^ numRealEmbeddings K * (2 * π) ^ numComplexPairs K * regulator K /
        (numRootsOfUnity K * Real.sqrt |(discr K : ℝ)|) * t) =O[atTop]
      fun t ↦ t ^ (1 - (finrank ℚ K : ℝ)⁻¹) := by
  change (fun t : ℝ ↦ (classIdealCount K C t : ℝ) - kappa K * t) =O[atTop] _
  have h := isBigO_rayClassIdealCountingFunction_sub (Modulus.one K) (oneEquivClassGroup.symm C)
  rw [rayClassIdealMainTerm_one] at h
  convert h using 3 with t
  · rw [classIdealCount_eq]
  · rw [kappa_eq_residue_div, classNumber, Nat.card_eq_fintype_card]

/-- **`T39.a`** — Marcus, Theorem 39 (p. 112); extra result: an `O`-form implying the limit.
There is one constant `κ`, the same for every ideal class `C`, with
`i_C(t) = κ t + O(t^{1-1/n})`. -/
theorem T39.a : ∃ κ : ℝ, ∀ C : ClassGroup (𝓞 K),
    (fun t : ℝ ↦ (classIdealCount K C t : ℝ) - κ * t) =O[atTop]
      fun t ↦ t ^ (1 - (finrank ℚ K : ℝ)⁻¹) :=
  ⟨kappa K, T40 K⟩

/-- **`T40.a`** — Marcus, Theorem 40 (p. 121); extra result: the estimate determines `κ`.
Any `κ'` with `i_C(t) = κ' t + O(t^{1-1/n})` for some class `C` equals
`2^{r+s} π^s reg(R) / (w √|disc R|)`, which is `κ` written differently. -/
theorem T40.a (C : ClassGroup (𝓞 K)) (κ' : ℝ)
    (h : (fun t : ℝ ↦ (classIdealCount K C t : ℝ) - κ' * t) =O[atTop]
      fun t ↦ t ^ (1 - (finrank ℚ K : ℝ)⁻¹)) :
    κ' = 2 ^ (numRealEmbeddings K + numComplexPairs K) * π ^ numComplexPairs K * regulator K /
      (numRootsOfUnity K * Real.sqrt |(discr K : ℝ)|) := by
  rw [← kappa_eq_two_pow_add]
  exact tendsto_nhds_unique (tendsto_div_of_isBigO K h) (T39 K C)

/-- **`T39.C`** — Marcus, Corollary to Theorem 39 (p. 112), limit form.
`i(t)/t → h κ = 2^r (2π)^s h reg(K) / (w √|disc|)`. -/
theorem T39.C :
    Tendsto (fun t : ℝ ↦ (idealCount K t : ℝ) / t) atTop
      (𝓝 (2 ^ numRealEmbeddings K * (2 * π) ^ numComplexPairs K * classNumber K *
        regulator K / (numRootsOfUnity K * Real.sqrt |(discr K : ℝ)|))) := by
  have h := NumberField.Ideal.tendsto_norm_le_div_atTop₀ K
  rw [numRealEmbeddings_eq, numComplexPairs_eq, numRootsOfUnity_eq_torsionOrder]
  have e : (2 ^ nrRealPlaces K * (2 * π) ^ nrComplexPlaces K * classNumber K * regulator K /
      (torsionOrder K * Real.sqrt |(discr K : ℝ)|) : ℝ) =
      2 ^ nrRealPlaces K * (2 * π) ^ nrComplexPlaces K * regulator K * classNumber K /
      (torsionOrder K * Real.sqrt |(discr K : ℝ)|) := by ring
  rw [e]
  exact h

/-- **`T41`** — Marcus, Theorem 41 (p. 121).
`i(t) = h κ t + O(t^{1-1/n})` with `h` the class number and `κ` as in `T40`. -/
theorem T41 :
    (fun t : ℝ ↦ (idealCount K t : ℝ) - classNumber K *
      (2 ^ numRealEmbeddings K * (2 * π) ^ numComplexPairs K * regulator K /
        (numRootsOfUnity K * Real.sqrt |(discr K : ℝ)|)) * t) =O[atTop]
      fun t ↦ t ^ (1 - (finrank ℚ K : ℝ)⁻¹) := by
  change (fun t : ℝ ↦ (idealCount K t : ℝ) - classNumber K * kappa K * t) =O[atTop] _
  have h := TauCeti.isBigO_card_idealsLE_sub K
  rw [← (C6.D3 K).2.2] at h
  convert h using 3 with t
  rw [idealCount_eq_card_idealsLE]

open scoped Classical in
/-- **`C6.L1`** — Marcus, Lemma 1 (p. 116), the volume of `D₁`.
`D₁ = {x ∈ D : 0 < |N(x)| ≤ 1}` is bounded and Jordan measurable (measurable with null
boundary), and `vol(D₁) = 2^r π^s reg(K)`. -/
theorem C6.L1 :
    fundamentalCone.normLeOne K =
        {x | x ∈ fundamentalCone K ∧ 0 < |specialNorm K x| ∧ |specialNorm K x| ≤ 1} ∧
      IsBounded (fundamentalCone.normLeOne K) ∧
      MeasurableSet (fundamentalCone.normLeOne K) ∧
      volume (frontier (fundamentalCone.normLeOne K)) = 0 ∧
      volume (fundamentalCone.normLeOne K) =
        ENNReal.ofReal (2 ^ numRealEmbeddings K * π ^ numComplexPairs K * regulator K) := by
  refine ⟨?_, fundamentalCone.isBounded_normLeOne K, fundamentalCone.measurableSet_normLeOne K,
    fundamentalCone.volume_frontier_normLeOne K, ?_⟩
  · ext x
    rw [fundamentalCone.mem_normLeOne]
    show _ ↔ x ∈ fundamentalCone K ∧ 0 < |specialNorm K x| ∧ |specialNorm K x| ≤ 1
    rw [abs_specialNorm]
    constructor
    · rintro ⟨hx, h1⟩
      exact ⟨hx, lt_of_le_of_ne (mixedEmbedding.norm_nonneg x) (Ne.symm hx.2), h1⟩
    · rintro ⟨hx, -, h1⟩
      exact ⟨hx, h1⟩
  · rw [fundamentalCone.volume_normLeOne, numRealEmbeddings_eq, numComplexPairs_eq,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_pow Real.pi_pos.le,
      ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat]

/-- **`C6.L1.a`** — Marcus, Lemma 1 (p. 116); extra result: a group lemma on coset representatives.
If `f : G → G'` is a homomorphism of abelian groups carrying the subgroup `S` bijectively onto
`S'`, and `D'` is a set of coset representatives for `S'` in `G'`, then `f⁻¹(D')` is a set of
coset representatives for `S` in `G`. -/
theorem C6.L1.a {G G' : Type*} [CommGroup G] [CommGroup G'] (f : G →* G') (S : Subgroup G)
    (S' : Subgroup G') (hmap : S.map f = S') (hinj : Set.InjOn f S) (D' : Set G')
    (hD' : IsCosetReps S' D') : IsCosetReps S (f ⁻¹' D') := by
  intro g
  obtain ⟨d', ⟨hd'D, hd'S⟩, huniq⟩ := hD' (f g)
  rw [← hmap] at hd'S
  obtain ⟨s, hs, hfs⟩ := hd'S
  replace hs : s ∈ S := hs
  refine ⟨s⁻¹ * g, ⟨?_, ?_⟩, ?_⟩
  · show f (s⁻¹ * g) ∈ D'
    rw [map_mul, map_inv, hfs]
    convert hd'D using 1
    group
  · convert hs using 1
    group
  · rintro d ⟨hdD, hdS⟩
    have hfd : f d = d' := huniq (f d) ⟨hdD, by
      rw [← hmap, ← map_inv, ← map_mul]; exact ⟨_, hdS, rfl⟩⟩
    have hsd : g * d⁻¹ = s := by
      apply hinj hdS hs
      rw [hfs, map_mul, map_inv, hfd]
    rw [← hsd]
    group

open scoped Classical in
/-- **`C6.L2`** — Marcus, Lemma 2 (p. 119), for `D₁`.
For every full lattice `L` in `ℝ^r × ℂ^s` of covolume `V`,
`|L ∩ t^{1/n} D₁| = (vol(D₁)/V) t + O(t^{1-1/n})`. -/
theorem C6.L2 (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L] [IsZLattice ℝ L] :
    (fun t : ℝ ↦ (((t ^ (finrank ℚ K : ℝ)⁻¹) • fundamentalCone.normLeOne K ∩
        (L : Set (mixedSpace K))).ncard : ℝ) -
      (volume (fundamentalCone.normLeOne K)).toReal / ZLattice.covolume L * t) =O[atTop]
      fun t ↦ t ^ (1 - (finrank ℚ K : ℝ)⁻¹) := by
  classical
  have hfr := fundamentalCone.isLipschitzParametrizable_frontier_normLeOne K
  have h := TauCeti.isBigO_ncard_smul_inter_sub (E := mixedSpace K) (L := L)
    (μ := (volume : Measure (mixedSpace K))) (fundamentalCone.isBounded_normLeOne K) hfr
  have hn : (0 : ℝ) < (finrank ℚ K : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr finrank_pos)
  have hN : finrank ℝ (mixedSpace K) = finrank ℚ K := mixedEmbedding.finrank K
  have hcomp := h.comp_tendsto (tendsto_rpow_atTop hn)
  refine (hcomp.congr' ?_ ?_)
  · filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [Function.comp_apply, measureReal_def, hN]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr finrank_pos.ne'), Real.rpow_one]
  · filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [Function.comp_apply, hN]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, Nat.cast_sub finrank_pos, Nat.cast_one,
      inv_mul_eq_div, sub_div, div_self (Nat.cast_ne_zero.mpr finrank_pos.ne'), one_div]

/-- **`C6.L2.a`** — Marcus, Lemma 2 (p. 119); extra result: the general lattice-point count.
For a full lattice `Λ` in a real normed space of dimension `n`, a Haar measure `μ`, and a bounded
`B` whose boundary is `(n-1)`-Lipschitz parametrizable (Euclidean cubes, `C6.D6.a`),
`|Λ ∩ a B| = μ(B)/covol(Λ) · aⁿ + O(a^{n-1})`. -/
theorem C6.L2.a {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (μ : Measure E) [μ.IsAddHaarMeasure] {B : Set E} (hB : IsBounded B)
    (hfr : EuclideanLipschitzParametrizable (finrank ℝ E - 1) (frontier B)) :
    (fun a : ℝ ↦ ((a • B ∩ (L : Set E)).ncard : ℝ) -
        (μ B).toReal / ZLattice.covolume L μ * a ^ finrank ℝ E) =O[atTop]
      fun a ↦ a ^ (finrank ℝ E - 1) := by
  have h := TauCeti.isBigO_ncard_smul_inter_sub (L := L) (μ := μ) hB
    (euclideanLipschitzParametrizable_iff.mp hfr)
  simpa only [measureReal_def] using h

open scoped Classical in
/-- **`C6.L3`** — Marcus, Lemma 3 (p. 122); the volume clause.
For every discrete subgroup `L` of `ℝ^r × ℂ^s` and every bounded cell `F`, the union of the cells
`ℓ + F` (`ℓ ∈ L`) meeting the boundary of `t^{1/n} D₁` has volume `O(t^{1-1/n})`. -/
theorem C6.L3 (L : AddSubgroup (mixedSpace K)) [DiscreteTopology L] {F : Set (mixedSpace K)}
    (hF : IsBounded F) :
    (fun t : ℝ ↦ (volume (thickenedBoundary (L : Set (mixedSpace K)) F
        ((t ^ (finrank ℚ K : ℝ)⁻¹) • fundamentalCone.normLeOne K))).toReal) =O[atTop]
      fun t ↦ t ^ (1 - (finrank ℚ K : ℝ)⁻¹) := by
  classical
  set D := fundamentalCone.normLeOne K
  have hN : finrank ℝ (mixedSpace K) = finrank ℚ K := mixedEmbedding.finrank K
  have hn0 : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  have hfr := fundamentalCone.isLipschitzParametrizable_frontier_normLeOne K
  obtain ⟨A, hA0, hA⟩ := TauCeti.IsLipschitzParametrizable.exists_ncard_smul_add_inter_le hfr L
    (B := -F) (IsBounded.neg (E := mixedSpace K) hF)
  have hFfin : volume F < ⊤ := IsBounded.measure_lt_top (α := mixedSpace K) hF
  have hDb : IsBounded (frontier D) :=
    (IsBounded.closure (α := mixedSpace K) (fundamentalCone.isBounded_normLeOne K)).subset
      frontier_subset_closure
  refine IsBigO.of_bound (A * (volume F).toReal) ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  set c := t ^ (finrank ℚ K : ℝ)⁻¹ with hc
  have hc1 : 1 ≤ c := Real.one_le_rpow ht (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hc0 : c ≠ 0 := (zero_lt_one.trans_le hc1).ne'
  have hfront : frontier (c • D) = c • frontier D := by
    simp only [frontier, closure_smul₀' hc0, interior_smul₀ hc0, Set.smul_set_sdiff₀ hc0]
  have hfin : ((frontier (c • D) + -F) ∩ (L : Set (mixedSpace K))).Finite := by
    rw [hfront]
    refine Metric.finite_isBounded_inter_isClosed ?_ ?_ L.isClosed_of_discreteTopology
    · exact DiscreteTopology.isDiscrete (s := ((L : Set (mixedSpace K))))
    · exact IsBounded.add (E := mixedSpace K) (IsBounded.smul₀ (E := mixedSpace K) hDb c)
        (IsBounded.neg (E := mixedSpace K) hF)
  have hvol := measure_thickenedBoundary_le (volume : Measure (mixedSpace K)) hfin
  have hcard : (hfin.toFinset.card : ℝ) ≤ A * c ^ (finrank ℝ (mixedSpace K) - 1) := by
    rw [← Set.ncard_eq_toFinset_card _ hfin, hfront]
    exact hA c hc1
  have hpow : c ^ (finrank ℝ (mixedSpace K) - 1) = t ^ (1 - (finrank ℚ K : ℝ)⁻¹) := by
    rw [hN, hc, ← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans ht),
      Nat.cast_sub finrank_pos, Nat.cast_one, inv_mul_eq_div, sub_div, div_self hn0, one_div]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
    abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans ht) _), ← hpow]
  calc (volume (thickenedBoundary (L : Set (mixedSpace K)) F (c • D))).toReal
      ≤ (hfin.toFinset.card * volume F).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hFfin.ne) hvol
    _ = hfin.toFinset.card * (volume F).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    _ ≤ A * c ^ (finrank ℝ (mixedSpace K) - 1) * (volume F).toReal :=
        mul_le_mul_of_nonneg_right hcard ENNReal.toReal_nonneg
    _ = A * (volume F).toReal * c ^ (finrank ℝ (mixedSpace K) - 1) := by ring

open scoped Classical in
/-- **`C6.L3.a`** — Marcus, Lemma 3 (p. 122); a Lipschitz bound on `∂D₁`.
`∂D₁` is `(n-1)`-Lipschitz parametrizable (Euclidean cubes, `C6.D6.a`). -/
theorem C6.L3.a :
    EuclideanLipschitzParametrizable (finrank ℝ (mixedSpace K) - 1)
      (frontier (fundamentalCone.normLeOne K)) :=
  euclideanLipschitzParametrizable_iff.mpr
    (fundamentalCone.isLipschitzParametrizable_frontier_normLeOne K)

end Marcus
