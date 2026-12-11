import Mathlib
import TauCeti.NumberTheory.NumberField.DedekindZeta
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.NormLeOneLipschitz
import TauCeti.NumberTheory.GeometryOfNumbers.LatticePointCount

/-!
# Marcus, Chapter 6 — definitions (`C6.D1` … `C6.D7`)

The definitions `C6.D1`–`C6.D7` of the dossier for Chapter 6 (*The Distribution of Ideals in a
Number Ring*), each with a correspondence theorem tying it to Mathlib/TauCeti:

* `C6.D1` the counting functions `i_C(t)` and `i(t)`;
* `C6.D2` the regulator `reg(R)` (Mathlib's `NumberField.Units.regulator`);
* `C6.D3` the constant `κ = 2^r (2π)^s reg / (w √|disc|)`;
* `C6.D4` the extended logarithm on `(ℝ*)^r × (ℂ*)^s` and the norm `N(x)` on the mixed space;
* `C6.D5` the fundamental domain `D` for the unit action and `D₁` (Mathlib's `fundamentalCone`
  and `normLeOne`);
* `C6.D6` the coordinate bound on `D₁` (and, as an extra result, two equivalent forms of
  Lipschitz parametrizability);
* `C6.D7` the union of lattice cells meeting the boundary of a set.

The dossier's `ℝⁿ = ℝ^r × ℂ^s` is Mathlib's `mixedSpace K =
({w // IsReal w} → ℝ) × ({w // IsComplex w} → ℂ)` with its Lebesgue measure.
-/

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.mixedEmbedding
open NumberField.Units.dirichletUnitTheorem
open Module Filter Topology MeasureTheory Bornology
open scoped nonZeroDivisors Real Pointwise

namespace Marcus

namespace Aux.ch6

variable (K : Type*) [Field K] [NumberField K]

/-! ### Counting functions -/

/-- The count `i_C(t)` of `C6.D1`: the number of nonzero ideals of `𝓞 K` in the class `C` with
norm `≤ t`. -/
noncomputable def classIdealCount (C : ClassGroup (𝓞 K)) (t : ℝ) : ℕ :=
  Nat.card {I : (Ideal (𝓞 K))⁰ //
    (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ t ∧ ClassGroup.mk0 I = C}

/-- The count `i(t)` of `C6.D1`: the number of nonzero ideals of `𝓞 K` with norm `≤ t`. -/
noncomputable def idealCount (t : ℝ) : ℕ :=
  Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ t}

theorem idealCount_eq_card_idealsLE (t : ℝ) :
    idealCount K t = (TauCeti.idealsLE K t).card :=
  TauCeti.Nat.card_coe_normLE _ t

theorem finite_setOf_absNorm_le (t : ℝ) :
    {I : (Ideal (𝓞 K))⁰ | (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ t}.Finite := by
  convert (TauCeti.idealsLE K t).finite_toSet using 1
  ext I
  simp

open scoped Classical in
theorem classIdealCount_eq_card_filter (C : ClassGroup (𝓞 K)) (t : ℝ) :
    classIdealCount K C t =
      ((TauCeti.idealsLE K t).filter (fun I ↦ ClassGroup.mk0 I = C)).card := by
  rw [classIdealCount, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun I ↦ by simp)

/-! ### Signature, roots of unity and `κ` -/

/-- `r`: the number of embeddings of `K` into `ℂ` with real image. -/
noncomputable def numRealEmbeddings : ℕ := Nat.card {φ : K →+* ℂ // ComplexEmbedding.IsReal φ}

/-- `s`: half the number of non-real embeddings of `K` into `ℂ`. -/
noncomputable def numComplexPairs : ℕ :=
  Nat.card {φ : K →+* ℂ // ¬ ComplexEmbedding.IsReal φ} / 2

/-- `w = |W_K|` (`C6.D3`): the number of roots of unity in `K`. -/
noncomputable def numRootsOfUnity : ℕ := Nat.card {x : K // ∃ n : ℕ, 0 < n ∧ x ^ n = 1}

/-- The constant `κ = 2^r (2π)^s reg(R) / (w √|disc R|)` of `C6.D3`. -/
noncomputable def kappa : ℝ :=
  2 ^ numRealEmbeddings K * (2 * π) ^ numComplexPairs K * regulator K /
    (numRootsOfUnity K * Real.sqrt |(discr K : ℝ)|)

theorem numRealEmbeddings_eq : numRealEmbeddings K = nrRealPlaces K := by
  classical
  rw [numRealEmbeddings, Nat.card_eq_fintype_card, ← card_real_embeddings]

theorem numComplexPairs_eq : numComplexPairs K = nrComplexPlaces K := by
  classical
  rw [numComplexPairs, Nat.card_eq_fintype_card, card_complex_embeddings,
    Nat.mul_div_cancel_left _ two_pos]

omit [NumberField K] in
theorem numRootsOfUnity_eq_torsionOrder : numRootsOfUnity K = torsionOrder K := by
  rw [numRootsOfUnity, torsionOrder]
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun u ↦ ⟨((u : (𝓞 K)ˣ) : K), ?_⟩) ⟨fun u v h ↦ ?_, ?_⟩)
  · obtain ⟨n, hn, hu⟩ := isOfFinOrder_iff_pow_eq_one.mp ((CommGroup.mem_torsion _).mp u.2)
    exact ⟨n, hn, by rw [← coe_pow, hu, coe_one]⟩
  · have h' := Subtype.ext_iff.mp h
    exact Subtype.ext (coe_injective K h')
  · rintro ⟨x, n, hn, hx⟩
    have hint : IsIntegral ℤ x :=
      ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 hn.ne', by simp [hx]⟩
    obtain ⟨y, rfl⟩ : ∃ y : 𝓞 K, (y : K) = x :=
      ⟨⟨x, (mem_integralClosure_iff ℤ K).mpr hint⟩, rfl⟩
    have hy : y ^ n = 1 := RingOfIntegers.ext (by
      simpa only [RingOfIntegers.coe_eq_algebraMap, map_pow, map_one] using hx)
    have hu : Units.ofPowEqOne y n hy hn.ne' ∈ torsion K := (CommGroup.mem_torsion _).mpr
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Units.ext (by simp)⟩)
    exact ⟨⟨_, hu⟩, rfl⟩

/-! ### Fundamental systems of units and the logarithmic matrix -/

/-- A fundamental system of units: every unit is uniquely a root of unity times a product of
integer powers of the `u i`. -/
def IsFundamentalSystem (u : Fin (rank K) → (𝓞 K)ˣ) : Prop :=
  ∀ x : (𝓞 K)ˣ, ∃! ζk : torsion K × (Fin (rank K) → ℤ), x = ζk.1 * ∏ i, u i ^ ζk.2 i

theorem isFundamentalSystem_fundSystem : IsFundamentalSystem K (fundSystem K) :=
  exist_unique_eq_mul_prod K

/-- The `(r+s-1) × (r+s-1)` minor of the logarithmic matrix of the units `u`: rows indexed by the
units (through `e`), columns by the infinite places other than the omitted place `w'`; the entry
at `(u_i, w)` is `mult w · log w(u_i)` (that is, `log |σ u|` or `2 log |τ u|`). -/
noncomputable def logMinor (u : Fin (rank K) → (𝓞 K)ˣ) (w' : InfinitePlace K)
    (e : {w // w ≠ w'} ≃ Fin (rank K)) : Matrix {w // w ≠ w'} {w // w ≠ w'} ℝ :=
  Matrix.of fun i w ↦ (mult w.val : ℝ) * Real.log (w.val (u (e i) : K))

open scoped Classical in
/-- The `(r+s) × (r+s)` matrix with the log vectors of the units `u` in all rows but one and
`(mult w)_w = (1, …, 1, 2, …, 2)` in the remaining row (the row of `w'`); used in the extra
result `C6.D2.b`. -/
noncomputable def logMatrix (u : Fin (rank K) → (𝓞 K)ˣ) (w' : InfinitePlace K)
    (e : {w // w ≠ w'} ≃ Fin (rank K)) : Matrix (InfinitePlace K) (InfinitePlace K) ℝ :=
  Matrix.of fun i w ↦
    if h : i = w' then (mult w : ℝ) else (mult w : ℝ) * Real.log (w (u (e ⟨i, h⟩) : K))

theorem closure_sup_torsion_eq_top {u : Fin (rank K) → (𝓞 K)ˣ}
    (hu : ∀ x : (𝓞 K)ˣ, ∃ ζ ∈ torsion K, ∃ k : Fin (rank K) → ℤ, x = ζ * ∏ i, u i ^ k i) :
    Subgroup.closure (Set.range u) ⊔ torsion K = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  obtain ⟨ζ, hζ, k, rfl⟩ := hu x
  refine mul_comm ζ _ ▸ Subgroup.mul_mem _ ?_ (Subgroup.mem_sup_right hζ)
  refine Subgroup.mem_sup_left (Subgroup.prod_mem _ fun i _ ↦ ?_)
  exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self i)) _

theorem regOfFamily_eq_regulator {u : Fin (rank K) → (𝓞 K)ˣ}
    (hu : ∀ x : (𝓞 K)ˣ, ∃ ζ ∈ torsion K, ∃ k : Fin (rank K) → ℤ, x = ζ * ∏ i, u i ^ k i) :
    regOfFamily u = regulator K := by
  have h := regOfFamily_div_regulator u
  rw [closure_sup_torsion_eq_top K hu, Subgroup.index_top, Nat.cast_one,
    div_eq_one_iff_eq (regulator_ne_zero K)] at h
  exact h

theorem IsFundamentalSystem.exists {u : Fin (rank K) → (𝓞 K)ˣ} (hu : IsFundamentalSystem K u) :
    ∀ x : (𝓞 K)ˣ, ∃ ζ ∈ torsion K, ∃ k : Fin (rank K) → ℤ, x = ζ * ∏ i, u i ^ k i := by
  intro x
  obtain ⟨⟨ζ, k⟩, h, -⟩ := hu x
  exact ⟨ζ, ζ.2, k, h⟩

end Aux.ch6

open Aux.ch6

variable (K : Type*) [Field K] [NumberField K]

/-- **`C6.D1`** — Marcus, Definition [6.D1] (p. 111).
`i(t)` counts finitely many ideals and equals `∑_C i_C(t)`, the sum of the class counts. -/
theorem C6.D1 (t : ℝ) :
    {I : (Ideal (𝓞 K))⁰ | (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ t}.Finite ∧
      idealCount K t = ∑ C : ClassGroup (𝓞 K), classIdealCount K C t := by
  classical
  refine ⟨finite_setOf_absNorm_le K t, ?_⟩
  rw [idealCount_eq_card_idealsLE, Finset.card_eq_sum_card_fiberwise
    (f := fun I ↦ ClassGroup.mk0 I) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [classIdealCount_eq_card_filter]

open scoped Classical in
/-- **`C6.D2`** — Marcus, Definition [6.D2] (p. 112).
For any fundamental system of units `u`, any omitted place `w'` and any indexing `e`,
`reg(K)` (Mathlib's `regulator K`) is the absolute value of the determinant of the log minor. -/
theorem C6.D2 (u : Fin (rank K) → (𝓞 K)ˣ) (hu : IsFundamentalSystem K u)
    (w' : InfinitePlace K) (e : {w // w ≠ w'} ≃ Fin (rank K)) :
    regulator K = |(logMinor K u w' e).det| := by
  rw [← regOfFamily_eq_regulator K hu.exists, regOfFamily_eq_det u w' e]
  rfl

/-- **`C6.D2.a`** — Marcus, Definition [6.D2] (p. 112); the degenerate case.
When `r + s - 1 = 0` the regulator is `1`. -/
theorem C6.D2.a (h : rank K = 0) : regulator K = 1 := by
  classical
  have hcard : Fintype.card {w : InfinitePlace K // w ≠ dirichletUnitTheorem.w₀} = 0 := by
    rw [Fintype.card_congr (equivFinRank K).symm, Fintype.card_fin, h]
  rw [regulator_eq_det', Matrix.det_eq_one_of_card_eq_zero hcard, abs_one]

open scoped Classical in
/-- **`C6.D2.b`** — Marcus, Definition [6.D2] (p. 112); extra result: an equivalent normalisation.
`reg(K) = |det M| / n`, where `M` has the log vectors of a fundamental system in all rows but one
and `(1, …, 1, 2, …, 2)` in the remaining row. -/
theorem C6.D2.b (u : Fin (rank K) → (𝓞 K)ˣ) (hu : IsFundamentalSystem K u)
    (w' : InfinitePlace K) (e : {w // w ≠ w'} ≃ Fin (rank K)) :
    regulator K = |(logMatrix K u w' e).det| / finrank ℚ K := by
  have h := finrank_mul_regOfFamily_eq_det u w' e
  rw [regOfFamily_eq_regulator K hu.exists] at h
  have hn : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  rw [eq_div_iff hn, mul_comm, h]
  rfl

/-- **`C6.D3`** — Marcus, Definition [6.D3] (p. 112).
`κ` (with `r`, `s` counted by embeddings and `w` the number of roots of unity in `K`) equals
Mathlib's expression in `nrRealPlaces`, `nrComplexPlaces`, `torsionOrder`, and `h κ` is
the residue `dedekindZeta_residue K`. -/
theorem C6.D3 :
    kappa K = 2 ^ nrRealPlaces K * (2 * π) ^ nrComplexPlaces K * regulator K /
        (torsionOrder K * Real.sqrt |(discr K : ℝ)|) ∧
      numRootsOfUnity K = Nat.card (torsion K) ∧
      (classNumber K : ℝ) * kappa K = dedekindZeta_residue K := by
  have hk : kappa K = 2 ^ nrRealPlaces K * (2 * π) ^ nrComplexPlaces K * regulator K /
      (torsionOrder K * Real.sqrt |(discr K : ℝ)|) := by
    rw [kappa, numRealEmbeddings_eq, numComplexPairs_eq, numRootsOfUnity_eq_torsionOrder]
  refine ⟨hk, numRootsOfUnity_eq_torsionOrder K, ?_⟩
  rw [hk, dedekindZeta_residue_def]
  ring

namespace Aux.ch6

/-! ### The extended logarithm and the norm on the mixed space -/

/-- The extended logarithm `Log : (ℝ*)^r × (ℂ*)^s → ℝ^{r+s}` of `C6.D4`: its component at the
place `w` is `log |x_w|` at a real place and `2 log |z_w|` at a complex place. -/
noncomputable def extLog (x : mixedSpace K) : InfinitePlace K → ℝ :=
  fun w ↦ (mult w : ℝ) * Real.log (normAtPlace w x)

open scoped Classical in
/-- The norm `N(x) = x₁ ⋯ x_r |z₁|² ⋯ |z_s|²` on `ℝ^r × ℂ^s` (`C6.D4`). -/
noncomputable def specialNorm (x : mixedSpace K) : ℝ :=
  (∏ w, x.1 w) * ∏ w, ‖x.2 w‖ ^ 2

theorem abs_specialNorm (x : mixedSpace K) : |specialNorm K x| = mixedEmbedding.norm x := by
  classical
  rw [mixedEmbedding.norm_apply, prod_eq_prod_mul_prod, specialNorm, abs_mul, Finset.abs_prod,
    abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [mult_isReal, pow_one, normAtPlace_apply_of_isReal w.2, Real.norm_eq_abs]
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [mult_isComplex, normAtPlace_apply_of_isComplex w.2]

theorem abs_specialNorm_mixedEmbedding (a : 𝓞 K) :
    |specialNorm K (mixedEmbedding K (a : K))| = Ideal.absNorm (Ideal.span {a}) := by
  rw [abs_specialNorm, norm_eq_norm, Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int,
    Nat.cast_natAbs]
  push_cast
  rfl

omit [NumberField K] in
theorem extLog_mul {x y : mixedSpace K} (hx : ∀ w, normAtPlace w x ≠ 0)
    (hy : ∀ w, normAtPlace w y ≠ 0) : extLog K (x * y) = extLog K x + extLog K y := by
  funext w
  rw [Pi.add_apply, extLog, extLog, extLog, map_mul, Real.log_mul (hx w) (hy w), mul_add]

theorem sum_extLog {x : mixedSpace K} (hx : ∀ w, normAtPlace w x ≠ 0) :
    ∑ w, extLog K x w = Real.log (mixedEmbedding.norm x) := by
  rw [mixedEmbedding.norm_apply, Real.log_prod (fun w _ ↦ pow_ne_zero _ (hx w))]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Real.log_pow, extLog]

omit [NumberField K] in
theorem extLog_unit (u : (𝓞 K)ˣ) (w : InfinitePlace K) :
    extLog K (mixedEmbedding K (u : K)) w = mult w * Real.log (w u) := by
  rw [extLog, normAtPlace_apply]

theorem sum_extLog_unit (u : (𝓞 K)ˣ) : ∑ w, extLog K (mixedEmbedding K (u : K)) w = 0 := by
  simp_rw [extLog_unit]
  exact sum_mult_mul_log u

/-! ### The fundamental domain `D` -/

/-- The domain `D` of `C6.D5` built from a family of units `u` (a fundamental domain for the unit
action when `u` is a fundamental system): the points of `(ℝ*)^r × (ℂ*)^s` whose extended
logarithm lies in `F ⊕ ℝ v`, where `F` is the half-open parallelotope
`{∑ aᵢ Log uᵢ : 0 ≤ aᵢ < 1}` and `v = (1, …, 1, 2, …, 2)`. -/
def logDomain (u : Fin (rank K) → (𝓞 K)ˣ) : Set (mixedSpace K) :=
  {x | (∀ w, normAtPlace w x ≠ 0) ∧ ∃ a : Fin (rank K) → ℝ, (∀ i, a i ∈ Set.Ico (0 : ℝ) 1) ∧
    ∃ c : ℝ, extLog K x = (∑ i, a i • extLog K (mixedEmbedding K (u i : K))) +
      c • fun w ↦ (mult w : ℝ)}

private theorem eq_of_sum_eq_of_forall_ne {f g : InfinitePlace K → ℝ}
    (hs : ∑ w, f w = ∑ w, g w)
    (h : ∀ w, w ≠ dirichletUnitTheorem.w₀ → f w = g w) : f = g := by
  classical
  funext w
  by_cases hw : w = dirichletUnitTheorem.w₀
  · subst hw
    rw [Fintype.sum_eq_add_sum_subtype_ne f dirichletUnitTheorem.w₀,
      Fintype.sum_eq_add_sum_subtype_ne g dirichletUnitTheorem.w₀] at hs
    have : ∑ i : {w // w ≠ dirichletUnitTheorem.w₀}, f i =
        ∑ i : {w // w ≠ dirichletUnitTheorem.w₀}, g i :=
      Finset.sum_congr rfl fun i _ ↦ h i.1 i.2
    linarith
  · exact h w hw

private theorem sum_combination (u : Fin (rank K) → (𝓞 K)ˣ) (a : Fin (rank K) → ℝ) (c : ℝ) :
    ∑ w, (((∑ i, a i • extLog K (mixedEmbedding K (u i : K))) + c • fun w ↦ (mult w : ℝ) :
      InfinitePlace K → ℝ) w) = c * finrank ℚ K := by
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum, ← Nat.cast_sum, sum_mult_eq]
  simp [← Finset.mul_sum, sum_extLog_unit]

theorem logDomain_fundSystem : logDomain K (fundSystem K) = fundamentalCone K := by
  classical
  set B := (basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K) with hB
  have hBw : ∀ i (w : {w : InfinitePlace K // w ≠ dirichletUnitTheorem.w₀}),
      B i w = extLog K (mixedEmbedding K (fundSystem K i : K)) w := by
    intro i w
    rw [hB, Basis.ofZLatticeBasis_apply, ← logEmbedding_fundSystem, logEmbedding_component,
      extLog_unit]
  have hn : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  have hlog : ∀ x : mixedSpace K, ∀ w : {w : InfinitePlace K // w ≠ dirichletUnitTheorem.w₀},
      extLog K x w =
        logMap x w + mult w.val * (Real.log (mixedEmbedding.norm x) / finrank ℚ K) := by
    intro x w
    rw [logMap_apply, extLog]
    ring
  ext x
  constructor
  · rintro ⟨hx0, a, ha, c, hc⟩
    have hN : mixedEmbedding.norm x ≠ 0 := mixedEmbedding.norm_ne_zero_iff.mpr hx0
    have hc' : c = Real.log (mixedEmbedding.norm x) / finrank ℚ K := by
      have h1 := sum_extLog K hx0
      rw [hc, sum_combination] at h1
      field_simp
      linarith
    have hlogMap : logMap x = ∑ i, a i • B i := by
      funext w
      have := hlog x w
      rw [hc, ← hc'] at this
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      simp_rw [hBw]
      linarith
    refine ⟨?_, hN⟩
    rw [Set.mem_preimage, ZSpan.mem_fundamentalDomain, hlogMap, Basis.repr_sum_self]
    exact ha
  · rintro ⟨hx, hN⟩
    have hN' : mixedEmbedding.norm x ≠ 0 := hN
    have hx0 := mixedEmbedding.norm_ne_zero_iff.mp hN'
    refine ⟨hx0, fun i ↦ B.repr (logMap x) i,
      (ZSpan.mem_fundamentalDomain B).mp hx, Real.log (mixedEmbedding.norm x) / finrank ℚ K, ?_⟩
    refine eq_of_sum_eq_of_forall_ne K ?_ fun w hw ↦ ?_
    · rw [sum_extLog K hx0, sum_combination]
      field_simp
    · have h1 := hlog x ⟨w, hw⟩
      have h2 := congrFun (B.sum_repr (logMap x)) ⟨w, hw⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [hBw] at h2
      rw [h1, ← h2]
      ring

end Aux.ch6

/-- **`C6.D4`** — Marcus, Definition [6.D4] (p. 113).
The norm `N` on `ℝ^r × ℂ^s` has `|N(x)| = ∏_w ‖x‖_w^{mult w}` (Mathlib's
`mixedEmbedding.norm`) and `|N(α)| = ‖(α)‖` on algebraic integers; the extended logarithm is
multiplicative on `(ℝ*)^r × (ℂ*)^s`, sums to `log |N(x)|`, and on units gives
`mult w · log w(u)`. -/
theorem C6.D4 :
    (∀ x : mixedSpace K, |specialNorm K x| = mixedEmbedding.norm x) ∧
    (∀ a : 𝓞 K, |specialNorm K (mixedEmbedding K (a : K))| = Ideal.absNorm (Ideal.span {a})) ∧
    (∀ x y : mixedSpace K, (∀ w, normAtPlace w x ≠ 0) → (∀ w, normAtPlace w y ≠ 0) →
      extLog K (x * y) = extLog K x + extLog K y) ∧
    (∀ x : mixedSpace K, (∀ w, normAtPlace w x ≠ 0) →
      ∑ w, extLog K x w = Real.log |specialNorm K x|) ∧
    (∀ (u : (𝓞 K)ˣ) (w : InfinitePlace K),
      extLog K (mixedEmbedding K (u : K)) w = mult w * Real.log (w u)) :=
  ⟨abs_specialNorm K, abs_specialNorm_mixedEmbedding K, fun _ _ ↦ extLog_mul K,
    fun x hx ↦ by rw [sum_extLog K hx, abs_specialNorm], extLog_unit K⟩

/-- **`C6.D5`** — Marcus, Definition [6.D5] (p. 114).
The domain `D = {x ∈ (ℝ*)^r × (ℂ*)^s : Log x ∈ F ⊕ ℝ(1,…,1,2,…,2)}`, built from Mathlib's
fundamental system of units, is Mathlib's `fundamentalCone K`, and
`D₁ = {x ∈ D : |N(x)| ≤ 1}` is Mathlib's `normLeOne K`. -/
theorem C6.D5 :
    logDomain K (fundSystem K) = fundamentalCone K ∧
      fundamentalCone.normLeOne K = {x | x ∈ logDomain K (fundSystem K) ∧
        |specialNorm K x| ≤ 1} := by
  refine ⟨logDomain_fundSystem K, ?_⟩
  ext x
  rw [fundamentalCone.mem_normLeOne]
  show _ ↔ x ∈ logDomain K (fundSystem K) ∧ |specialNorm K x| ≤ 1
  rw [logDomain_fundSystem, abs_specialNorm]

/-- **`C6.D5.a`** — Marcus, Definition [6.D5] (p. 114); the fundamental-domain property.
Every point of nonzero norm has a unit multiple in `D`; for `x ∈ D` the unit multiples `u • x`
lying in `D` are exactly those with `u` a root of unity; and (extra result) `D` is stable under
nonzero real scalars. -/
theorem C6.D5.a :
    (∀ x : mixedSpace K, mixedEmbedding.norm x ≠ 0 → ∃ u : (𝓞 K)ˣ, u • x ∈ fundamentalCone K) ∧
    (∀ x ∈ fundamentalCone K, ∀ u : (𝓞 K)ˣ, u • x ∈ fundamentalCone K ↔ u ∈ torsion K) ∧
    (∀ x ∈ fundamentalCone K, ∀ c : ℝ, c ≠ 0 → c • x ∈ fundamentalCone K) :=
  ⟨fun _ hx ↦ fundamentalCone.exists_unit_smul_mem hx,
    fun _ hx u ↦ fundamentalCone.unit_smul_mem_iff_mem_torsion hx u,
    fun _ hx _ hc ↦ fundamentalCone.smul_mem_of_mem hx hc⟩

namespace Aux.ch6

/-! ### Lipschitz parametrizability and the cells meeting a boundary -/

/-- The closed unit cube `[0,1]^d` in Euclidean space `ℝ^d`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ j, WithLp.ofLp y j ∈ Set.Icc (0 : ℝ) 1}

/-- `d`-Lipschitz parametrizability with Euclidean cubes: `S` is covered by the images of finitely
many maps `[0,1]^d → E` that are Lipschitz for the Euclidean metric on the cube. -/
def EuclideanLipschitzParametrizable {E : Type*} [PseudoMetricSpace E] (d : ℕ) (S : Set E) :
    Prop :=
  ∃ (k : ℕ) (f : Fin k → EuclideanSpace ℝ (Fin d) → E),
    (∀ i, ∃ C : NNReal, LipschitzOnWith C (f i) (unitCube d)) ∧ S ⊆ ⋃ i, f i '' unitCube d

theorem mem_unitCube_iff {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    y ∈ unitCube d ↔ WithLp.ofLp y ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
  simp only [unitCube, Set.mem_ofPred_eq, Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply,
    forall_and]

theorem lipschitzWith_toLp (d : ℕ) :
    LipschitzWith ((Fintype.card (Fin d) : NNReal) ^ (1 / (2 : ENNReal)).toReal)
      (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) := by
  intro a b
  have h := PiLp.antilipschitzWith_ofLp 2 (fun _ : Fin d ↦ ℝ) (WithLp.toLp 2 a) (WithLp.toLp 2 b)
  simpa only [WithLp.ofLp_toLp] using h

theorem euclideanLipschitzParametrizable_iff {E : Type*} [PseudoMetricSpace E] {d : ℕ}
    {S : Set E} :
    EuclideanLipschitzParametrizable d S ↔ TauCeti.IsLipschitzParametrizable d S := by
  constructor
  · rintro ⟨k, f, hf, hS⟩
    choose C hC using hf
    set κ := (Fintype.card (Fin d) : NNReal) ^ (1 / (2 : ENNReal)).toReal
    refine ⟨k, (∑ i, C i) * κ, fun i y ↦ f i (WithLp.toLp 2 y), fun i ↦ ?_, ?_⟩
    · have h := (hC i).comp (lipschitzWith_toLp d).lipschitzOnWith
        (s := Set.Icc (0 : Fin d → ℝ) 1) fun y hy ↦ by
          rwa [mem_unitCube_iff, WithLp.ofLp_toLp]
      refine h.weaken (mul_le_mul_left ?_ κ)
      exact Finset.single_le_sum (f := C) (fun _ _ ↦ bot_le) (Finset.mem_univ i)
    · intro x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hS hx)
      obtain ⟨y, hy, rfl⟩ := hi
      exact Set.mem_iUnion.mpr ⟨i, WithLp.ofLp y, (mem_unitCube_iff y).mp hy, by simp⟩
  · rintro ⟨k, C, f, hf, hS⟩
    refine ⟨k, fun i y ↦ f i (WithLp.ofLp y), fun i ↦ ⟨C * 1, ?_⟩, ?_⟩
    · exact (hf i).comp (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin d ↦ ℝ)).lipschitzOnWith
        fun y hy ↦ (mem_unitCube_iff y).mp hy
    · intro x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hS hx)
      obtain ⟨y, hy, rfl⟩ := hi
      refine Set.mem_iUnion.mpr ⟨i, WithLp.toLp 2 y, ?_, rfl⟩
      rwa [mem_unitCube_iff, WithLp.ofLp_toLp]

/-- The union of the lattice cells `ℓ + F` (`ℓ ∈ L`) that meet the boundary of `X`. -/
def thickenedBoundary {E : Type*} [AddCommGroup E] [TopologicalSpace E] (L F X : Set E) :
    Set E :=
  ⋃ ℓ ∈ {ℓ | ℓ ∈ L ∧ ((ℓ +ᵥ F) ∩ frontier X).Nonempty}, ℓ +ᵥ F

theorem setOf_cell_meets_frontier {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    (L F X : Set E) :
    {ℓ | ℓ ∈ L ∧ ((ℓ +ᵥ F) ∩ frontier X).Nonempty} = (frontier X + -F) ∩ L := by
  ext ℓ
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_add, Set.mem_neg]
  constructor
  · rintro ⟨hℓ, y, hyF, hyX⟩
    obtain ⟨f, hf, rfl⟩ := Set.mem_vadd_set.mp hyF
    exact ⟨⟨ℓ +ᵥ f, hyX, -f, by simpa using hf, by simp [vadd_eq_add]⟩, hℓ⟩
  · rintro ⟨⟨y, hy, z, hz, rfl⟩, hℓ⟩
    refine ⟨hℓ, y, Set.mem_vadd_set.mpr ⟨-z, hz, ?_⟩, hy⟩
    simp [vadd_eq_add]

theorem measure_thickenedBoundary_le {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddLeftInvariant] {L F X : Set E}
    (hfin : ((frontier X + -F) ∩ L).Finite) :
    μ (thickenedBoundary L F X) ≤ hfin.toFinset.card * μ F := by
  have hset : thickenedBoundary L F X = ⋃ ℓ ∈ hfin.toFinset, ℓ +ᵥ F := by
    rw [thickenedBoundary, setOf_cell_meets_frontier L F X]
    ext y
    simp only [Set.mem_iUnion, Set.Finite.mem_toFinset, exists_prop]
  rw [hset]
  refine (measure_biUnion_finset_le _ _).trans ?_
  simp only [measure_vadd, Finset.sum_const, nsmul_eq_mul, le_refl]

end Aux.ch6

/-- **`C6.D6`** — Marcus, Definition [6.D6] (p. 119).
The coordinates of the points of `D₁` are bounded: there is `m` with `‖x_w‖ ≤ e^{m/n}` at every
place for every `x ∈ D₁` (so `D₁` is bounded). -/
theorem C6.D6 :
    IsBounded (fundamentalCone.normLeOne K) ∧ ∃ m : ℝ, ∀ x ∈ fundamentalCone.normLeOne K,
      ∀ w : InfinitePlace K, normAtPlace w x ≤ Real.exp (m / finrank ℚ K) := by
  classical
  refine ⟨fundamentalCone.isBounded_normLeOne K, ?_⟩
  obtain ⟨C, hC⟩ :=
    IsBounded.exists_norm_le (E := mixedSpace K) (fundamentalCone.isBounded_normLeOne K)
  have hn : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  refine ⟨finrank ℚ K * Real.log (max C 1), fun x hx w ↦ ?_⟩
  rw [mul_div_cancel_left₀ _ hn, Real.exp_log (lt_of_lt_of_le one_pos (le_max_right C 1))]
  calc normAtPlace w x ≤ ‖x‖ := by
        rw [norm_eq_sup'_normAtPlace]
        exact Finset.le_sup' (fun w ↦ normAtPlace w x) (Finset.mem_univ w)
    _ ≤ C := hC x hx
    _ ≤ max C 1 := le_max_left C 1

/-- **`C6.D6.a`** — Marcus, Definition [6.D6] (p. 119); extra result on Lipschitz boundaries.
`d`-Lipschitz parametrizability with Euclidean cubes agrees with TauCeti's
`IsLipschitzParametrizable`, which uses the sup metric on `Fin d → ℝ`; it is the boundary
condition of `C6.L2.a` and `C6.L3.a`. -/
theorem C6.D6.a {E : Type*} [PseudoMetricSpace E] (d : ℕ) (S : Set E) :
    EuclideanLipschitzParametrizable d S ↔ TauCeti.IsLipschitzParametrizable d S :=
  euclideanLipschitzParametrizable_iff

/-- **`C6.D7`** — Marcus, Definition [6.D7] (p. 122).
The lattice cells `ℓ + F` meeting `∂X` are indexed by `(∂X - F) ∩ L`, and when there are finitely
many of them their union has measure at most their number times `μ(F)`. -/
theorem C6.D7 {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddLeftInvariant] (L F X : Set E) :
    {ℓ | ℓ ∈ L ∧ ((ℓ +ᵥ F) ∩ frontier X).Nonempty} = (frontier X + -F) ∩ L ∧
      ∀ hfin : ((frontier X + -F) ∩ L).Finite,
        μ (thickenedBoundary L F X) ≤ hfin.toFinset.card * μ F :=
  ⟨setOf_cell_meets_frontier L F X, fun hfin ↦ measure_thickenedBoundary_le μ hfin⟩

end Marcus
