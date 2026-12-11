import Mathlib
import Marcus.Ch5.Defs

/-!
# Marcus, Chapter 5 — lattices (`C5.L1`, `C5.L2`)

* `C5.L1`: an additive subgroup of `ℝⁿ` is a lattice (of some dimension `m`) iff it meets every
  bounded set in a finite set;
* `C5.L2`: the image of a nonzero ideal `I` under the canonical embedding `K → ℝⁿ` (node `C5.D2`)
  is an `n`-dimensional lattice of covolume `2^{-s} ‖I‖ √|d_K|`.  The covolume is transported from
  Mathlib's `mixedEmbedding.covolume_idealLattice` along the coordinate map of
  `mixedEmbedding.stdBasis`, which we show is volume preserving.
-/

open NumberField NumberField.InfinitePlace Module MeasureTheory
open scoped nonZeroDivisors

namespace Marcus

/-- **`C5.L1`** — Marcus, Chapter 5, Lemma 1 (p. 93).
An additive subgroup `L ⊆ ℝⁿ` is an `m`-dimensional lattice for some `m` (spanned over `ℤ` by `m`
vectors that are linearly independent over `ℝ`) iff every bounded subset of `ℝⁿ` contains only
finitely many points of `L`. -/
theorem C5.L1 {n : ℕ} (L : AddSubgroup (Fin n → ℝ)) :
    (∃ m : ℕ, C5.D3.IsLattice L.toIntSubmodule m) ↔
      ∀ B : Set (Fin n → ℝ), Bornology.IsBounded B → (B ∩ (L : Set (Fin n → ℝ))).Finite := by
  constructor
  · rintro ⟨m, v, hv, hL⟩ B hB
    have hs := hv.linearIndepOn_id
    let b := Basis.extend hs
    have hfin : Finite (hs.extend (Set.subset_univ _)) := Module.Finite.finite_basis b
    have hsub : (L : Set (Fin n → ℝ)) ⊆ Submodule.span ℤ (Set.range b) := by
      intro x hx
      have hx' : x ∈ L.toIntSubmodule := hx
      rw [hL] at hx'
      refine Submodule.span_mono ?_ hx'
      rw [Basis.coe_extend, Subtype.range_coe]
      exact hs.subset_extend _
    exact (ZSpan.setFinite_inter b hB).subset (Set.inter_subset_inter_right _ hsub)
  · intro h
    have hdisc : DiscreteTopology L := by
      rw [discreteTopology_iff_isOpen_singleton_zero]
      set S : Set (Fin n → ℝ) := (Metric.ball (0 : Fin n → ℝ) 1 ∩ (L : Set (Fin n → ℝ))) \ {0}
        with hS_def
      have hS : S.Finite := (h _ Metric.isBounded_ball).sdiff
      have hU : IsOpen (Metric.ball (0 : Fin n → ℝ) 1 \ S) := Metric.isOpen_ball.sdiff hS.isClosed
      have heq : ({0} : Set L) = Subtype.val ⁻¹' (Metric.ball (0 : Fin n → ℝ) 1 \ S) := by
        ext ⟨x, hx⟩
        simp only [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_sdiff, hS_def,
          Set.mem_inter_iff, SetLike.mem_coe, not_and, not_not]
        constructor
        · intro h0
          have hx0 : x = 0 := congrArg Subtype.val h0
          subst hx0
          exact ⟨Metric.mem_ball_self one_pos, fun _ => rfl⟩
        · rintro ⟨h1, h2⟩
          exact Subtype.ext (h2 ⟨h1, hx⟩)
      rw [heq]
      exact hU.preimage continuous_subtype_val
    let L' := L.toIntSubmodule
    have hdisc' : DiscreteTopology L' := hdisc
    let b := Module.finBasis ℤ L'
    let v : Fin (finrank ℤ L') → (Fin n → ℝ) := fun i => (b i : Fin n → ℝ)
    have hspan : Submodule.span ℤ (Set.range v) = L' := by
      have := congrArg (Submodule.map L'.subtype) b.span_eq
      rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp] at this
      exact this
    refine ⟨finrank ℤ L', v, ?_, hspan.symm⟩
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
    have hd : DiscreteTopology (Submodule.span ℤ (Set.range v)) := by
      rw [hspan]; exact hdisc'
    rw [Real.finrank_eq_int_finrank_of_discrete hd, Set.finrank, hspan]

namespace Aux.ch5

/-- A full `ℤ`-lattice in a finite-dimensional real normed space `E` is a lattice of dimension
`dim E` in Marcus's sense. -/
theorem isLattice_of_isZLattice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    C5.D3.IsLattice L (finrank ℝ E) := by
  let b := (Module.finBasis ℤ L).reindex (finCongr (ZLattice.rank ℝ L))
  refine ⟨fun i => (b i : E), ?_, ?_⟩
  · have := (b.ofZLatticeBasis ℝ L).linearIndependent
    convert this using 1
    ext i
    simp [Module.Basis.ofZLatticeBasis_apply]
  · refine (b.ofZLatticeBasis_span ℝ L).symm.trans ?_
    congr 2
    funext i
    exact Module.Basis.ofZLatticeBasis_apply ℝ L b i

variable (K : Type*) [Field K] [NumberField K]

open scoped Classical in
/-- The coordinate isomorphism `ℝ^{index} → ℝ^r × ℂ^s` of `mixedEmbedding.stdBasis` preserves
volume. -/
theorem measurePreserving_stdBasis_equivFun_symm :
    MeasurePreserving
      ((mixedEmbedding.stdBasis K).equivFun.symm.toContinuousLinearEquiv) volume volume where
  measurable :=
    ((mixedEmbedding.stdBasis K).equivFun.symm.toContinuousLinearEquiv).continuous.measurable
  map_eq := by
    have hmap : (Pi.basisFun ℝ (mixedEmbedding.index K)).map
        ((mixedEmbedding.stdBasis K).equivFun.symm.toContinuousLinearEquiv).toLinearEquiv =
        mixedEmbedding.stdBasis K := by
      refine Basis.eq_of_apply_eq fun i => ?_
      simp [Basis.equivFun_symm_apply, Pi.single_apply]
    rw [← addHaarMeasure_eq_volume_pi, ← Basis.parallelepiped_basisFun, ← Basis.addHaar_def,
      Basis.map_addHaar, hmap, Basis.addHaar_eq_iff, Basis.coe_parallelepiped,
      ← measure_congr
        (ZSpan.fundamentalDomain_ae_parallelepiped (mixedEmbedding.stdBasis K) volume),
      mixedEmbedding.volume_fundamentalDomain_stdBasis K]

/-- The discriminant of any `ℤ`-basis of a nonzero ideal `I` of `𝓞 K` is `‖I‖² · d_K`. -/
theorem discr_basis_ideal (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (bI : Basis ι ℤ I) :
    Algebra.discr ℤ (fun i => (bI i : 𝓞 K)) = (Ideal.absNorm I : ℤ) ^ 2 * discr K := by
  let b₀ := RingOfIntegers.basis K
  let e : Free.ChooseBasisIndex ℤ (𝓞 K) ≃ ι := (Ideal.selfBasis b₀ I hI).indexEquiv bI
  let b := b₀.reindex e
  have hv : (fun i => (bI i : 𝓞 K)) =
      Matrix.vecMul b ((b.toMatrix (fun i => (bI i : 𝓞 K))).map (algebraMap ℤ (𝓞 K))) := by
    funext j
    rw [← b.sum_toMatrix_smul_self (fun i => (bI i : 𝓞 K)) j]
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, zsmul_eq_mul, algebraMap_int_eq,
      eq_intCast]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hv, Algebra.discr_of_matrix_vecMul, NumberField.discr_eq_discr K b, ← Basis.det_apply]
  have h := Ideal.natAbs_det_basis_change b I bI
  rw [← h, Int.natCast_natAbs, sq_abs]
  rfl

end Aux.ch5

variable (K : Type*) [Field K] [NumberField K]

open scoped Classical in
/-- **`C5.L2`** — Marcus, Chapter 5, Lemma 2 (p. 94).
Under the canonical embedding `σ : K → ℝⁿ` (`C5.D2.embed`), a nonzero ideal `I` of `𝓞 K` maps to
an `n`-dimensional lattice whose covolume is `2^{-s} √|disc(I)|` (with `disc(I)` the discriminant
of any `ℤ`-basis of `I`), and this equals `2^{-s} ‖I‖ √|d_K|`. -/
theorem C5.L2 (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    C5.D3.IsLattice (I.toAddSubgroup.map
      ((C5.D2.embed K).comp (algebraMap (𝓞 K) K).toAddMonoidHom)).toIntSubmodule (finrank ℚ K) ∧
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (bI : Basis ι ℤ I),
      ZLattice.covolume (I.toAddSubgroup.map
        ((C5.D2.embed K).comp (algebraMap (𝓞 K) K).toAddMonoidHom)).toIntSubmodule =
        (2 : ℝ)⁻¹ ^ nrComplexPlaces K * √|(Algebra.discr ℤ (fun i => (bI i : 𝓞 K)) : ℝ)|) ∧
    ZLattice.covolume (I.toAddSubgroup.map
      ((C5.D2.embed K).comp (algebraMap (𝓞 K) K).toAddMonoidHom)).toIntSubmodule =
      (2 : ℝ)⁻¹ ^ nrComplexPlaces K * Ideal.absNorm I * √|(discr K : ℝ)| := by
  have hI' : I ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero hI
  let J : (FractionalIdeal (𝓞 K)⁰ K)ˣ := FractionalIdeal.mk0 K ⟨I, hI'⟩
  let e := (mixedEmbedding.stdBasis K).equivFun.symm.toContinuousLinearEquiv
  have heq : (I.toAddSubgroup.map
      ((C5.D2.embed K).comp (algebraMap (𝓞 K) K).toAddMonoidHom)).toIntSubmodule =
      ZLattice.comap ℝ (mixedEmbedding.idealLattice K J) e.toLinearMap := by
    ext y
    rw [← SetLike.mem_coe, AddSubgroup.coe_toIntSubmodule, SetLike.mem_coe, AddSubgroup.mem_map,
      ← SetLike.mem_coe, ZLattice.coe_comap, Set.mem_preimage, SetLike.mem_coe,
      mixedEmbedding.mem_idealLattice]
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨algebraMap (𝓞 K) K a, ?_, ?_⟩
      · simp only [J, FractionalIdeal.coe_mk0, SetLike.mem_coe, FractionalIdeal.mem_coeIdeal]
        exact ⟨a, ha, rfl⟩
      · simp [e, C5.D2.embed]
    · rintro ⟨x, hx, hxy⟩
      simp only [J, FractionalIdeal.coe_mk0, SetLike.mem_coe,
        FractionalIdeal.mem_coeIdeal] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      refine ⟨a, ha, ?_⟩
      have h2 : (mixedEmbedding.stdBasis K).equivFun (mixedEmbedding K (algebraMap (𝓞 K) K a)) =
          y := by
        rw [hxy]
        exact LinearEquiv.apply_symm_apply _ y
      simpa [C5.D2.embed] using h2
  have hcov : ZLattice.covolume (I.toAddSubgroup.map
      ((C5.D2.embed K).comp (algebraMap (𝓞 K) K).toAddMonoidHom)).toIntSubmodule =
      (2 : ℝ)⁻¹ ^ nrComplexPlaces K * Ideal.absNorm I * √|(discr K : ℝ)| := by
    rw [heq, ZLattice.covolume_comap _ _ _ (Aux.ch5.measurePreserving_stdBasis_equivFun_symm K),
      mixedEmbedding.covolume_idealLattice, FractionalIdeal.coe_mk0,
      FractionalIdeal.coeIdeal_absNorm]
    push_cast
    ring
  refine ⟨?_, fun bI => ?_, hcov⟩
  · rw [heq]
    have := Aux.ch5.isLattice_of_isZLattice
      (ZLattice.comap ℝ (mixedEmbedding.idealLattice K J) e.toLinearMap)
    rwa [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, (C5.D2 K).1] at this
  · rw [hcov, Aux.ch5.discr_basis_ideal K I hI bI]
    push_cast
    rw [abs_mul, abs_pow, Nat.abs_cast, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (Nat.cast_nonneg _), mul_assoc]

end Marcus
