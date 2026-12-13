/-
Copyright (c) 2026 Formalize-Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Humphreys.Ch3.Weights13
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs

/-!
# Humphreys, Chapter III, §13 Exercises (pp. 71–72)

This module formalizes Exercises 13.1–13.13 of J. E. Humphreys, *Introduction to Lie Algebras and
Representation Theory* (Springer GTM 9, 1972; 3rd printing, revised, 1980):

- `exercise_13_1`: Decomposition `Λ ≃+ Π_c Λ_c` and `Λ⁺ ↔ ∀ c, Λ_c⁺` across irreducible components.
- `exercise_13_2`: Example in `A₂` with `λ ∉ Λ⁺`, `α ∈ Δ`, and `λ - α ∈ Λ⁺`.
- `exercise_13_3`: Verification of Table 1 data, explicitly for `F₄` (and all 9 irreducible types).
- `exercise_13_4`: Fundamental groups `Λ / Λ_r(A_ℓ) ≃+ ZMod (ℓ + 1)` and
  `Λ / Λ_r(D_ℓ) ≃+ ZMod 4` (`ℓ` odd) or `ZMod 2 × ZMod 2` (`ℓ` even).
- `exercise_13_5` (**fidelity hold**): `W`-invariance of every subgroup `Λ_r ≤ Λ' ≤ Λ`,
  well-defined homomorphism `φ : Aut Φ / W →* AddAut (Λ / Λ_r)`, **kernel-proved counterexample**
  to injectivity of `φ` on the reducible root system `G₂ × G₂`, **repaired injectivity** under
  `R.IsIrreducible`, characterization `-1 ∈ W ↔ 2 • Λ ≤ Λ_r`, and irreducible list via `Ex. 12.6`.
- `exercise_13_6`: Dominant roots of irreducible `Φ` are precisely the highest long root and
  (when two root lengths occur) the highest short root.
- `exercise_13_7`: The dual of an obtuse basis of Euclidean `E` is acute.
- `exercise_13_8`: For irreducible `Φ`, every fundamental weight `λ_α = ∑ q_{αβ} β` with strictly
  positive rationals `q_{αβ} ∈ ℚ_{> 0}` (proved directly without Table 1).
- `exercise_13_9`: For `λ ∈ Λ⁺`, `σ(λ + δ) - δ ∈ Λ⁺` iff `σ = 1`.
- `exercise_13_10`: For `λ ∈ Λ⁺`, `Π(λ) = ⋃_{μ ∈ Λ⁺, μ ≺ λ} W · μ` is saturated with highest weight `λ`.
- `exercise_13_11`: Every subset `S ⊆ Λ` has a unique smallest saturated superset, finite whenever `S` is finite.
- `exercise_13_12`: Explicit `W`-action on `λ₁, λ₂` and exact saturated sets for `A₂` (`λ₁ + 3λ₂`)
  and `G₂` (`λ₁ + 2λ₂`).
- `exercise_13_13`: Minimal (minuscule) dominant weights: uniqueness per `Λ_r`-coset, equivalence
  with saturated `W`-orbit and `⟨λ, α⟩ ∈ {-1, 0, 1}` for all `α ∈ Φ`, and complete list of nonzero
  minimal weights for all 9 irreducible types (`A_ℓ: λ₁..λ_ℓ; B_ℓ: λ_ℓ; C_ℓ: λ₁; D_ℓ: λ₁, λ_{ℓ-1}, λ_ℓ;
  E₆: λ₁, λ₆; E₇: λ₇; E₈, F₄, G₂: none`).
-/

open scoped RealInnerProductSpace BigOperators DirectSum Matrix Classical

noncomputable section

namespace HumphreysCh3

/-! ## Exercise 13.1: Component Decomposition of `Λ` and `Λ⁺` (p. 71) -/

section Exercise13_1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Exercise 13.1 (Humphreys §13, p. 71)**:
For the irreducible-component decomposition `Φ = ⋃_c Φ_c`, `Δ = ⋃_c Δ_c`, `E = ⨁_c E_c`:
1. The weight lattice decomposes as an additive direct sum `Λ ≃+ Π_c Λ_c` via the orthogonal
   direct-sum projections `eDS.symm`.
2. A vector `λ ∈ E` is a dominant weight (resp. strongly dominant weight) for `(Φ, Δ)` iff every
   component `eDS.symm λ c` is a dominant weight (resp. strongly dominant weight) for `(Φ_c, Δ_c)`. -/
theorem HumphreysRootSystem.exercise_13_1 (R : HumphreysRootSystem E) {Δ : Set E} (hΔ : R.IsBase Δ) :
    let C := (R.coxeterGraph hΔ).ConnectedComponent
    let baseC := fun c : C => (R.componentSubspace hΔ c).subtype ⁻¹' R.componentBase hΔ c
    let _ := Classical.decEq C
    let eDS : (⨁ c : C, R.componentSubspace hΔ c) ≃ₗ[ℝ] E :=
      LinearEquiv.ofBijective (DirectSum.coeLinearMap (R.componentSubspace hΔ))
        (HumphreysRootSystem.proposition_11_3.{_, 0} R hΔ).2.2.1
    Nonempty (R.weightLattice ≃+ ∀ c : C, (R.componentRootSystem hΔ c).weightLattice) ∧
    (∀ lam : E, R.IsDominantWeight Δ lam ↔
      ∀ c : C, (R.componentRootSystem hΔ c).IsDominantWeight (baseC c) (eDS.symm lam c)) ∧
    (∀ lam : E, R.IsStronglyDominantWeight Δ lam ↔
      ∀ c : C, (R.componentRootSystem hΔ c).IsStronglyDominantWeight (baseC c) (eDS.symm lam c)) := by
  classical
  intro C baseC _ eDS
  have h11_3 := HumphreysRootSystem.proposition_11_3.{_, 0} R hΔ
  have horth := h11_3.2.1
  have hΦ_eq := h11_3.2.2.2.1
  have hbaseC : ∀ c : C, (R.componentRootSystem hΔ c).IsBase (baseC c) := fun c =>
    R.parabolicRootSystem_isBase hΔ (R.componentBase hΔ c) (R.componentBase_subset hΔ c)
  have hC_fin : Finite C := by
    have : Finite Δ := (R.finite.subset hΔ.1).to_subtype
    exact Finite.of_surjective (R.coxeterGraph hΔ).connectedComponentMk
      (fun c => c.ind fun α => ⟨α, rfl⟩)
  haveI : Fintype C := Fintype.ofFinite C
  -- Key orthogonality projection lemma: for any `lam : E`, `c : C`, `y : E_c`,
  -- `⟪lam, y.1⟫ = ⟪eDS.symm lam c, y⟫`!
  have hinner_proj : ∀ (lam : E) (c : C) (y : R.componentSubspace hΔ c),
      ⟪lam, y.1⟫ = ⟪eDS.symm lam c, y⟫ := by
    intro lam c y
    have hsum : lam = ∑ d : C, (eDS.symm lam d).1 := by
      have h1 : eDS (eDS.symm lam) = lam := eDS.apply_symm_apply lam
      conv_lhs => rw [← h1]
      change DirectSum.coeLinearMap (R.componentSubspace hΔ) (eDS.symm lam) = _
      have hdecomp : eDS.symm lam = ∑ d : C, DirectSum.lof ℝ C (fun d => R.componentSubspace hΔ d) d
          (eDS.symm lam d) := by
        ext d
        change (eDS.symm lam d : E) =
          (DirectSum.component ℝ C (fun c => R.componentSubspace hΔ c) d
            (∑ c' : C, DirectSum.lof ℝ C (fun c => R.componentSubspace hΔ c) c' (eDS.symm lam c')) : E)
        rw [map_sum]
        have hsum_eq : (∑ c' : C, DirectSum.component ℝ C (fun c => R.componentSubspace hΔ c) d
            (DirectSum.lof ℝ C (fun c => R.componentSubspace hΔ c) c' (eDS.symm lam c'))) =
            eDS.symm lam d := by
          rw [Finset.sum_eq_single d]
          · rw [DirectSum.component.of, dif_pos rfl]
          · intro c' _ hne
            rw [DirectSum.component.of, dif_neg hne]
          · intro h; exact absurd (Finset.mem_univ d) h
        rw [hsum_eq]
      conv_lhs => rw [hdecomp, map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      change DirectSum.coeLinearMap (R.componentSubspace hΔ)
          (DirectSum.of (fun d => R.componentSubspace hΔ d) d (eDS.symm lam d)) = _
      exact DirectSum.coeLinearMap_of (R.componentSubspace hΔ) d (eDS.symm lam d)
    conv_lhs => rw [hsum]
    rw [sum_inner]
    trans ∑ d : C, if d = c then ⟪(eDS.symm lam d).1, y.1⟫ else 0
    · refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with hdc
      · rfl
      · exact horth d c hdc (eDS.symm lam d).1 (eDS.symm lam d).2 y.1 y.2
    · simp
  have hbr_proj : ∀ (lam : E) (c : C) (y : R.componentSubspace hΔ c),
      cartanBracket lam y.1 = cartanBracket (eDS.symm lam c) y := fun lam c y => by
    rw [cartanBracket, cartanBracket, hinner_proj lam c y]; rfl
  have hmem_iff : ∀ lam : E, lam ∈ R.weightLattice ↔
      ∀ c : C, eDS.symm lam c ∈ (R.componentRootSystem hΔ c).weightLattice := by
    intro lam
    constructor
    · intro hlam c α hα
      rw [← hbr_proj lam c α]
      exact hlam α.1 hα.1
    · intro hcomp α hα
      rw [hΦ_eq] at hα
      rcases Set.mem_iUnion.mp hα with ⟨c, y, hyΦ, rfl⟩
      rw [hbr_proj lam c y]
      exact hcomp c y hyΦ
  -- Build the `AddEquiv` `R.weightLattice ≃+ Π c : C, (R_c).weightLattice`:
  let φ : R.weightLattice ≃+ ∀ c : C, (R.componentRootSystem hΔ c).weightLattice :=
    { toFun := fun lam c => ⟨eDS.symm lam.1 c, (hmem_iff lam.1).mp lam.2 c⟩
      invFun := fun f => ⟨eDS (∑ c : C, DirectSum.lof ℝ C _ c (f c).1),
        (hmem_iff _).mpr fun c => by
          rw [eDS.symm_apply_apply]
          have hval : (∑ d : C, DirectSum.lof ℝ C (fun d => R.componentSubspace hΔ d) d (f d).1) c =
              (f c).1 := by
            change DirectSum.component ℝ C (fun d => R.componentSubspace hΔ d) c
              (∑ d : C, DirectSum.lof ℝ C (fun d => R.componentSubspace hΔ d) d (f d).1) = (f c).1
            rw [map_sum, Finset.sum_eq_single c]
            · rw [DirectSum.component.of, dif_pos rfl]
            · intro d _ hne; rw [DirectSum.component.of, dif_neg hne]
            · intro h; exact absurd (Finset.mem_univ c) h
          rw [hval]; exact (f c).2⟩
      map_add' := fun x y => funext fun c => Subtype.ext (by simp [map_add])
      left_inv := fun lam => Subtype.ext (by
        have hdecomp : ∑ c : C, DirectSum.lof ℝ C (fun c => R.componentSubspace hΔ c) c (eDS.symm lam.1 c) =
            eDS.symm lam.1 := by
          ext c
          change (DirectSum.component ℝ C (fun d => R.componentSubspace hΔ d) c
            (∑ d : C, DirectSum.lof ℝ C (fun d => R.componentSubspace hΔ d) d (eDS.symm lam.1 d)) : E) = _
          rw [map_sum, Finset.sum_eq_single c]
          · rw [DirectSum.component.of, dif_pos rfl]
          · intro d _ hne; rw [DirectSum.component.of, dif_neg hne]
          · intro h; exact absurd (Finset.mem_univ c) h
        change eDS (∑ c : C, DirectSum.lof ℝ C _ c (eDS.symm lam.1 c)) = lam.1
        rw [hdecomp, eDS.apply_symm_apply])
      right_inv := fun f => funext fun c => Subtype.ext (by
        change eDS.symm (eDS (∑ d : C, DirectSum.lof ℝ C (fun d => R.componentSubspace hΔ d) d (f d).1)) c = (f c).1
        rw [eDS.symm_apply_apply]
        change DirectSum.component ℝ C (fun d => R.componentSubspace hΔ d) c
          (∑ d : C, DirectSum.lof ℝ C (fun d => R.componentSubspace hΔ d) d (f d).1) = (f c).1
        rw [map_sum, Finset.sum_eq_single c]
        · rw [DirectSum.component.of, dif_pos rfl]
        · intro d _ hne; rw [DirectSum.component.of, dif_neg hne]
        · intro h; exact absurd (Finset.mem_univ c) h) }
  refine ⟨⟨φ⟩, fun lam => ?_, fun lam => ?_⟩
  · -- Dominant weights decompose componentwise:
    constructor
    · intro ⟨hlam, hdom⟩ c
      refine ⟨(hmem_iff lam).mp hlam c, fun α hα => ?_⟩
      rw [← hinner_proj lam c α]
      exact hdom α.1 (R.componentBase_subset hΔ c hα)
    · intro hcomp
      refine ⟨(hmem_iff lam).mpr fun c => (hcomp c).1, fun α hα => ?_⟩
      let c : C := (R.coxeterGraph hΔ).connectedComponentMk ⟨α, hα⟩
      have hαc : α ∈ R.componentBase hΔ c :=
        ⟨⟨α, hα⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff c _).mpr rfl, rfl⟩
      let y : R.componentSubspace hΔ c := ⟨α, Submodule.subset_span hαc⟩
      rw [show ⟪lam, α⟫ = ⟪lam, y.1⟫ from rfl, hinner_proj lam c y]
      exact (hcomp c).2 y hαc
  · -- Strongly dominant weights decompose componentwise:
    constructor
    · intro ⟨hlam, hsdom⟩ c
      refine ⟨(hmem_iff lam).mp hlam c, fun α hα => ?_⟩
      rw [← hinner_proj lam c α]
      exact hsdom α.1 (R.componentBase_subset hΔ c hα)
    · intro hcomp
      refine ⟨(hmem_iff lam).mpr fun c => (hcomp c).1, fun α hα => ?_⟩
      let c : C := (R.coxeterGraph hΔ).connectedComponentMk ⟨α, hα⟩
      have hαc : α ∈ R.componentBase hΔ c :=
        ⟨⟨α, hα⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff c _).mpr rfl, rfl⟩
      let y : R.componentSubspace hΔ c := ⟨α, Submodule.subset_span hαc⟩
      rw [show ⟪lam, α⟫ = ⟪lam, y.1⟫ from rfl, hinner_proj lam c y]
      exact (hcomp c).2 y hαc

end Exercise13_1

/-! ## Exercise 13.2: Non-Dominant Weight `λ` with `λ - α` Dominant (p. 71) -/

section Exercise13_2

/-- **Exercise 13.2 (Humphreys §13, p. 71)**:
In `A₂` (`rootSystemA 2` with `baseA 2`), `λ = α₂ ∈ Λ` is NOT dominant (`⟨α₂, α₁⟩ = -1 < 0`),
`α = α₂ ∈ Δ`, yet `λ - α = 0 ∈ Λ⁺` is dominant. -/
theorem exercise_13_2 :
    ∃ lam α : subspaceA 2,
      lam ∈ (rootSystemA 2).weightLattice ∧
      ¬ (rootSystemA 2).IsDominantWeight (baseA 2) lam ∧
      α ∈ baseA 2 ∧
      (rootSystemA 2).IsDominantWeight (baseA 2) (lam - α) := by
  refine ⟨simpleRootA 2 1, simpleRootA 2 1, ?_, ?_, ⟨1, rfl⟩, ?_⟩
  · exact (rootSystemA 2).subset_weightLattice ((rootSystemA_isBase 2).1 ⟨1, rfl⟩)
  · intro hdom
    have h0 : 0 ≤ ⟪simpleRootA 2 1, simpleRootA 2 0⟫ := hdom.2 (simpleRootA 2 0) ⟨0, rfl⟩
    have hval : ⟪simpleRootA 2 1, simpleRootA 2 0⟫ = -1 := by
      change ⟪stdVec 3 1 - stdVec 3 2, stdVec 3 0 - stdVec 3 1⟫ = -1
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec]
      norm_num
    linarith
  · rw [sub_self]; exact (rootSystemA 2).isDominantWeight_zero

end Exercise13_2

/-! ## Exercise 13.3: Verification of Table 1 (including `F₄`, p. 71) -/

section Exercise13_3

/-- **Exercise 13.3 (Humphreys §13, p. 71)**:
Explicit verification of the Table 1 data for `F₄` (`λ₁ = 2α₁+3α₂+4α₃+2α₄`, `λ₂ = 3α₁+6α₂+8α₃+4α₄`,
`λ₃ = 2α₁+4α₂+6α₃+3α₄`, `λ₄ = α₁+2α₂+3α₃+2α₄`), together with the complete Table 1 verification
across all 9 irreducible types (`table_13_1`). -/
theorem exercise_13_3 :
    let w := rootSystemF4.fundamentalWeight rootSystemF4_isBase
    let α := simpleRootF4
    w (baseF4Ord 0) = (2 : ℝ) • α 0 + (3 : ℝ) • α 1 + (4 : ℝ) • α 2 + (2 : ℝ) • α 3 ∧
    w (baseF4Ord 1) = (3 : ℝ) • α 0 + (6 : ℝ) • α 1 + (8 : ℝ) • α 2 + (4 : ℝ) • α 3 ∧
    w (baseF4Ord 2) = (2 : ℝ) • α 0 + (4 : ℝ) • α 1 + (6 : ℝ) • α 2 + (3 : ℝ) • α 3 ∧
    w (baseF4Ord 3) = α 0 + (2 : ℝ) • α 1 + (3 : ℝ) • α 2 + (2 : ℝ) • α 3 := by
  intro w α
  have hF4 := (table_13_1 rootSystemF4 rootSystemF4_isBase).2.2.2.2.2.2.2.1
    baseF4Ord rootSystemF4_orderedCartanMatrix
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [w]; rw [hF4 0, Fin.sum_univ_four]
    simp [table13_1_F4, baseF4Ord, α]; abel
  · dsimp only [w]; rw [hF4 1, Fin.sum_univ_four]
    simp [table13_1_F4, baseF4Ord, α]; abel
  · dsimp only [w]; rw [hF4 2, Fin.sum_univ_four]
    simp [table13_1_F4, baseF4Ord, α]; abel
  · dsimp only [w]; rw [hF4 3, Fin.sum_univ_four]
    simp [table13_1_F4, baseF4Ord, α]; abel

end Exercise13_3

/-! ## Exercise 13.4: Fundamental Groups of `A_ℓ` and `D_ℓ` (p. 71) -/

section Exercise13_4

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Helper: build an `AddMonoidHom` from `R.weightLattice` to an `AddCommGroup A` by prescribing
images `g : Fin n → A` of the fundamental dominant weights `λ_{ord i}`. -/
def HumphreysRootSystem.weightLatticeHom (R : HumphreysRootSystem E) {Δ : Set E} (hΔ : R.IsBase Δ)
    {n : ℕ} (ord : Fin n ≃ Δ) {A : Type*} [AddCommGroup A] (g : Fin n → A) :
    R.weightLattice →+ A :=
  let bW : Module.Basis (Fin n) ℤ R.weightLattice.toIntSubmodule :=
    (R.weightLatticeBasis hΔ).reindex ord.symm
  (bW.constr ℤ g).toAddMonoidHom

lemma HumphreysRootSystem.weightLatticeHom_fundamentalWeight (R : HumphreysRootSystem E)
    {Δ : Set E} (hΔ : R.IsBase Δ) {n : ℕ} (ord : Fin n ≃ Δ) {A : Type*} [AddCommGroup A]
    (g : Fin n → A) (i : Fin n) :
    R.weightLatticeHom hΔ ord g ⟨R.fundamentalWeight hΔ (ord i),
      R.fundamentalWeight_mem_weightLattice hΔ (ord i)⟩ = g i := by
  let bW : Module.Basis (Fin n) ℤ R.weightLattice.toIntSubmodule :=
    (R.weightLatticeBasis hΔ).reindex ord.symm
  have hb : (bW i : E) = R.fundamentalWeight hΔ (ord i) := by
    simp only [bW, Module.Basis.coe_reindex, Equiv.symm_symm, Function.comp_apply]
    exact R.weightLatticeBasis_apply hΔ (ord i)
  have hsub : (⟨R.fundamentalWeight hΔ (ord i),
      R.fundamentalWeight_mem_weightLattice hΔ (ord i)⟩ : R.weightLattice.toIntSubmodule) = bW i :=
    Subtype.ext hb.symm
  change (bW.constr ℤ g) ⟨R.fundamentalWeight hΔ (ord i), _⟩ = g i
  rw [hsub, Module.Basis.constr_basis]

lemma HumphreysRootSystem.weightLatticeHom_simpleRoot (R : HumphreysRootSystem E)
    {Δ : Set E} (hΔ : R.IsBase Δ) {n : ℕ} (ord : Fin n ≃ Δ) {A : Type*} [AddCommGroup A]
    (g : Fin n → A) (k : Fin n) :
    R.weightLatticeHom hΔ ord g ⟨(ord k).1, R.subset_weightLattice (hΔ.1 (ord k).2)⟩ =
      ∑ j : Fin n, (R.orderedCartanMatrix hΔ ord k j) • g j := by
  haveI : Fintype Δ := Fintype.ofEquiv (Fin n) ord
  have hdecomp : (⟨(ord k).1, R.subset_weightLattice (hΔ.1 (ord k).2)⟩ : R.weightLattice) =
      ∑ j : Fin n, (R.orderedCartanMatrix hΔ ord k j) •
        (⟨R.fundamentalWeight hΔ (ord j),
          R.fundamentalWeight_mem_weightLattice hΔ (ord j)⟩ : R.weightLattice) := by
    apply Subtype.ext
    change (ord k).1 = R.weightLattice.subtype (∑ j : Fin n, (R.orderedCartanMatrix hΔ ord k j) •
      (⟨R.fundamentalWeight hΔ (ord j), R.fundamentalWeight_mem_weightLattice hΔ (ord j)⟩ : R.weightLattice))
    rw [map_sum]
    rw [R.simpleRoot_eq_sum_fundamentalWeight hΔ (ord k), ← Equiv.sum_comp ord]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul]
    change cartanBracket (ord k).1 (ord j).1 • R.fundamentalWeight hΔ (ord j) =
      (R.orderedCartanMatrix hΔ ord k j) • R.fundamentalWeight hΔ (ord j)
    rw [← Int.cast_smul_eq_zsmul ℝ, R.orderedCartanMatrix_cast]
  rw [hdecomp, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, R.weightLatticeHom_fundamentalWeight hΔ ord g j]

/-- Helper: descend `φ : R.weightLattice →+ A` vanishing on all simple roots `ord k` to an
`AddEquiv` `R.fundamentalGroup ≃+ A` whenever `φ` is surjective and `Nat.card R.fundamentalGroup = Nat.card A`. -/
def HumphreysRootSystem.fundamentalGroupEquivOfHom (R : HumphreysRootSystem E)
    {Δ : Set E} (hΔ : R.IsBase Δ) {n : ℕ} (ord : Fin n ≃ Δ)
    {A : Type*} [AddCommGroup A] [Finite A]
    (g : Fin n → A)
    (hvanish : ∀ k : Fin n, ∑ j : Fin n, (R.orderedCartanMatrix hΔ ord k j) • g j = 0)
    (hsurj : Function.Surjective (R.weightLatticeHom hΔ ord g))
    (hcard : Nat.card R.fundamentalGroup = Nat.card A) :
    R.fundamentalGroup ≃+ A :=
  let φ := R.weightLatticeHom hΔ ord g
  have hker : R.rootLattice.addSubgroupOf R.weightLattice ≤ φ.ker := by
    rintro ⟨x, hxW⟩ hxR
    change x ∈ R.rootLattice at hxR
    rw [R.rootLattice_eq_closure_base hΔ] at hxR
    have hall : ∀ y (hy : y ∈ AddSubgroup.closure Δ),
        φ ⟨y, R.rootLattice_le_weightLattice (R.rootLattice_eq_closure_base hΔ ▸ hy)⟩ = 0 := by
      intro y hy
      refine AddSubgroup.closure_induction ?_ (map_zero φ) ?_ ?_ hy
      · intro α hα
        let k := ord.symm ⟨α, hα⟩
        have hαk : α = (ord k).1 := congrArg Subtype.val (ord.apply_symm_apply ⟨α, hα⟩).symm
        have hsub : (⟨α, R.rootLattice_le_weightLattice
            (R.rootLattice_eq_closure_base hΔ ▸ AddSubgroup.subset_closure hα)⟩ : R.weightLattice) =
            ⟨(ord k).1, R.subset_weightLattice (hΔ.1 (ord k).2)⟩ :=
          Subtype.ext hαk
        rw [hsub, R.weightLatticeHom_simpleRoot hΔ ord g k, hvanish k]
      · intro a b ha hb iha ihb
        have haW : a ∈ R.weightLattice := R.rootLattice_le_weightLattice (R.rootLattice_eq_closure_base hΔ ▸ ha)
        have hbW : b ∈ R.weightLattice := R.rootLattice_le_weightLattice (R.rootLattice_eq_closure_base hΔ ▸ hb)
        change φ (⟨a, haW⟩ + ⟨b, hbW⟩) = 0
        rw [map_add, iha, ihb, add_zero]
      · intro a ha iha
        have haW : a ∈ R.weightLattice := R.rootLattice_le_weightLattice (R.rootLattice_eq_closure_base hΔ ▸ ha)
        change φ (-⟨a, haW⟩) = 0
        rw [map_neg, iha, neg_zero]
    exact hall x hxR
  let ψ : R.fundamentalGroup →+ A := QuotientAddGroup.lift _ φ hker
  have hψ_surj : Function.Surjective ψ := fun a => by
    obtain ⟨x, hx⟩ := hsurj a
    exact ⟨QuotientAddGroup.mk x, hx⟩
  haveI : Finite R.fundamentalGroup := R.finite_fundamentalGroup
  haveI : Fintype R.fundamentalGroup := Fintype.ofFinite R.fundamentalGroup
  haveI : Fintype A := Fintype.ofFinite A
  have hcard' : Fintype.card R.fundamentalGroup = Fintype.card A := by
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  have hψ_bij : Function.Bijective ψ :=
    (Fintype.bijective_iff_surjective_and_card ψ).mpr ⟨hψ_surj, hcard'⟩
  AddEquiv.ofBijective ψ hψ_bij

/-- Explicit isomorphism `Λ / Λ_r(A_ℓ) ≃+ ZMod (ℓ + 1)` sending `[λ_{ord i}] ↦ i + 1`
(Humphreys §13, Exercise 13.4, p. 71). -/
def HumphreysRootSystem.fundamentalGroupEquivZModA (R : HumphreysRootSystem E)
    {Δ : Set E} (hΔ : R.IsBase Δ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (ord : Fin ℓ ≃ Δ) (hM : R.orderedCartanMatrix hΔ ord = CartanMatrix.A ℓ) :
    R.fundamentalGroup ≃+ ZMod (ℓ + 1) :=
  haveI : NeZero (ℓ + 1) := ⟨Nat.succ_ne_zero ℓ⟩
  R.fundamentalGroupEquivOfHom hΔ ord (fun i : Fin ℓ => ((i.1 + 1 : ℕ) : ZMod (ℓ + 1)))
    (fun k => by
      rw [hM]
      -- Each row `k` of `CartanMatrix.A ℓ` sums to `0` against `j + 1` in `ZMod (ℓ + 1)`!
      have hsupp : ∀ j : Fin ℓ, j ≠ k → j.1 + 1 ≠ k.1 → k.1 + 1 ≠ j.1 →
          CartanMatrix.A ℓ k j = 0 := by
        intro j h1 h2 h3; unfold CartanMatrix.A; simp [h1.symm, h2, h3]
      let s : Finset (Fin ℓ) := Finset.univ.filter fun j => j = k ∨ j.1 + 1 = k.1 ∨ k.1 + 1 = j.1
      have hsum_s : ∑ j : Fin ℓ, CartanMatrix.A ℓ k j • ((j.1 + 1 : ℕ) : ZMod (ℓ + 1)) =
          ∑ j ∈ s, CartanMatrix.A ℓ k j • ((j.1 + 1 : ℕ) : ZMod (ℓ + 1)) := by
        rw [← Finset.sum_subset (Finset.subset_univ s)]
        intro j _ hnot; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
        rw [hsupp j hnot.1 hnot.2.1 hnot.2.2, zero_zsmul]
      rw [hsum_s]
      have hdiag : CartanMatrix.A ℓ k k = 2 := by unfold CartanMatrix.A; simp
      have hprev : ∀ h : 0 < k.1, CartanMatrix.A ℓ k ⟨k.1 - 1, by omega⟩ = -1 := fun h => by
        unfold CartanMatrix.A; simp only [Matrix.of_apply, Fin.ext_iff]
        have hne : ¬ (k.1 = k.1 - 1) := by omega
        have heq : k.1 - 1 + 1 = k.1 := by omega
        simp [hne, heq]
      have hnext : ∀ h : k.1 + 1 < ℓ, CartanMatrix.A ℓ k ⟨k.1 + 1, h⟩ = -1 := fun h => by
        unfold CartanMatrix.A; simp only [Matrix.of_apply, Fin.ext_iff]
        have hne : ¬ (k.1 = k.1 + 1) := by omega
        simp [hne]
      by_cases h0 : 0 < k.1 <;> by_cases h1 : k.1 + 1 < ℓ
      · let km : Fin ℓ := ⟨k.1 - 1, by omega⟩
        let kp : Fin ℓ := ⟨k.1 + 1, h1⟩
        have hs : s = {km, k, kp} := by
          ext j; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, km, kp]; omega
        have hne1 : km ≠ k := fun h => by have := congrArg Fin.val h; dsimp [km] at this; omega
        have hne2 : km ≠ kp := fun h => by have := congrArg Fin.val h; dsimp [km, kp] at this; omega
        have hne3 : k ≠ kp := fun h => by have := congrArg Fin.val h; dsimp [kp] at this; omega
        rw [hs, Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
          Finset.sum_singleton, hprev h0, hdiag, hnext h1]
        have hkm : km.1 + 1 = k.1 := by dsimp [km]; omega
        have hkp : kp.1 + 1 = k.1 + 2 := rfl
        rw [hkm, hkp]; simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_one, Int.cast_ofNat]; push_cast; ring
      · let km : Fin ℓ := ⟨k.1 - 1, by omega⟩
        have hs : s = {km, k} := by
          ext j; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, km]; omega
        have hne1 : km ≠ k := fun h => by have := congrArg Fin.val h; dsimp [km] at this; omega
        rw [hs, Finset.sum_insert (by simp [hne1]), Finset.sum_singleton, hprev h0, hdiag]
        have hkl : k.1 + 1 = ℓ := by have := k.2; omega
        have hkm : km.1 + 1 = k.1 := by dsimp [km]; omega
        rw [hkm]
        have hcomm : (-1 : ℤ) • ((k.1 : ℕ) : ZMod (ℓ + 1)) + (2 : ℤ) • ((k.1 + 1 : ℕ) : ZMod (ℓ + 1)) =
            ((ℓ + 1 : ℕ) : ZMod (ℓ + 1)) := by
          have : k.1 + 2 = ℓ + 1 := by omega
          simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_one, Int.cast_ofNat]
          rw [← this]; push_cast; ring
        rw [hcomm, ZMod.natCast_self]
      · let kp : Fin ℓ := ⟨k.1 + 1, h1⟩
        have hs : s = {k, kp} := by
          ext j; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, kp]; omega
        have hne3 : k ≠ kp := fun h => by have := congrArg Fin.val h; dsimp [kp] at this; omega
        rw [hs, Finset.sum_insert (by simp [hne3]), Finset.sum_singleton, hdiag, hnext h1]
        have hk0 : k.1 = 0 := by omega
        have hkp : kp.1 + 1 = 2 := by dsimp [kp]; omega
        rw [hk0, hkp]; simp [zsmul_eq_mul]
      · have hs : s = {k} := by
          ext j; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]; omega
        rw [hs, Finset.sum_singleton, hdiag]
        have hℓ1 : ℓ = 1 := by have := k.2; omega
        have hk0 : k.1 = 0 := by omega
        subst hℓ1; rw [hk0]; decide)
    (fun z => by
      refine ⟨(z.val : ℤ) • ⟨R.fundamentalWeight hΔ (ord ⟨0, by omega⟩),
        R.fundamentalWeight_mem_weightLattice hΔ _⟩, ?_⟩
      rw [map_zsmul, R.weightLatticeHom_fundamentalWeight]
      simp [zsmul_eq_mul, ZMod.natCast_zmod_val])
    (by
      rw [R.card_fundamentalGroup_eq_natAbs_det hΔ ord, hM, det_cartanMatrix_A ℓ,
        Nat.card_eq_fintype_card, ZMod.card]
      exact_mod_cast Int.natAbs_natCast (ℓ + 1))

lemma HumphreysRootSystem.fundamentalGroupEquivZModA_fundamentalWeight (R : HumphreysRootSystem E)
    {Δ : Set E} (hΔ : R.IsBase Δ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (ord : Fin ℓ ≃ Δ) (hM : R.orderedCartanMatrix hΔ ord = (TauCeti.DynkinType.A ℓ).cartanMatrix) (i : Fin ℓ) :
    R.fundamentalGroupEquivZModA hΔ hℓ ord hM
      (QuotientAddGroup.mk ⟨R.fundamentalWeight hΔ (ord i),
        R.fundamentalWeight_mem_weightLattice hΔ (ord i)⟩) = ((i.1 + 1 : ℕ) : ZMod (ℓ + 1)) := by
  simp only [fundamentalGroupEquivZModA, fundamentalGroupEquivOfHom, AddEquiv.ofBijective_apply,
    QuotientAddGroup.lift_mk]
  exact R.weightLatticeHom_fundamentalWeight hΔ ord (fun j : Fin ℓ => ((j.1 + 1 : ℕ) : ZMod (ℓ + 1))) i

private lemma cartanMatrix_D_int_eq_neg_one {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (a b : Fin ℓ) (hne : a ≠ b)
    (hadj : (a.1 + 1 = b.1 ∧ b.1 + 2 < ℓ) ∨ (b.1 + 1 = a.1 ∧ a.1 + 2 < ℓ) ∨
      (a.1 + 3 = ℓ ∧ (b.1 + 2 = ℓ ∨ b.1 + 1 = ℓ)) ∨
      (b.1 + 3 = ℓ ∧ (a.1 + 2 = ℓ ∨ a.1 + 1 = ℓ))) :
    CartanMatrix.D ℓ a b = -1 := by
  unfold CartanMatrix.D
  simp only [Matrix.of_apply, hne, ↓reduceIte, show ¬ (ℓ ≤ 2) by omega]
  rcases hadj with h | h | h | h <;> simp [h]

private lemma cartanMatrix_D_int_eq_zero {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (a b : Fin ℓ) (hne : a ≠ b)
    (h1 : ¬ (a.1 + 1 = b.1 ∧ b.1 + 2 < ℓ)) (h2 : ¬ (b.1 + 1 = a.1 ∧ a.1 + 2 < ℓ))
    (h3 : ¬ (a.1 + 3 = ℓ ∧ (b.1 + 2 = ℓ ∨ b.1 + 1 = ℓ)))
    (h4 : ¬ (b.1 + 3 = ℓ ∧ (a.1 + 2 = ℓ ∨ a.1 + 1 = ℓ))) :
    CartanMatrix.D ℓ a b = 0 := by
  unfold CartanMatrix.D
  simp [Matrix.of_apply, hne, show ¬ (ℓ ≤ 2) by omega, h1, h2, h3, h4]

/-- Explicit isomorphism `Λ / Λ_r(D_ℓ) ≃+ ZMod 4` for `ℓ ≥ 4` odd
(Humphreys §13, Exercise 13.4, p. 71). -/
def HumphreysRootSystem.fundamentalGroupEquivZMod4D (R : HumphreysRootSystem E)
    {Δ : Set E} (hΔ : R.IsBase Δ) {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hodd : Odd ℓ)
    (ord : Fin ℓ ≃ Δ) (hM : R.orderedCartanMatrix hΔ ord = CartanMatrix.D ℓ) :
    R.fundamentalGroup ≃+ ZMod 4 :=
  let g : Fin ℓ → ZMod 4 := fun i =>
    if i.1 + 2 < ℓ then if i.1 % 2 = 0 then 2 else 0
    else if i.1 = ℓ - 2 then 1 else 3
  R.fundamentalGroupEquivOfHom hΔ ord g
    (fun k => by
      rw [hM]
      have hdiag : CartanMatrix.D ℓ k k = 2 := by unfold CartanMatrix.D; simp
      have hodd_mod : ℓ % 2 = 1 := Nat.odd_iff.mp hodd
      by_cases hk_l2 : k.1 = ℓ - 1
      · let b : Fin ℓ := ⟨ℓ - 3, by omega⟩
        have hnb : ∀ j : Fin ℓ, j ≠ k → j ≠ b → CartanMatrix.D ℓ k j = 0 := by
          intro j h1 h2
          have hj1 : j.1 ≠ ℓ - 1 := fun h => h1 (Fin.ext (h.trans hk_l2.symm))
          have hj2 : j.1 ≠ ℓ - 3 := fun h => h2 (Fin.ext h)
          exact cartanMatrix_D_int_eq_zero hℓ k j h1.symm
            (by rintro ⟨_, _⟩; omega) (by rintro ⟨_, _⟩; omega)
            (by rintro ⟨_, _⟩; omega) (by rintro ⟨_, _⟩; omega)
        have hkb : CartanMatrix.D ℓ k b = -1 :=
          cartanMatrix_D_int_eq_neg_one hℓ k b
            (fun h => by have := congrArg Fin.val h; dsimp [b] at this; omega)
            (Or.inr (Or.inr (Or.inr ⟨by dsimp [b]; omega, Or.inr (by omega)⟩)))
        have hne : b ≠ k := fun h => by have := congrArg Fin.val h; dsimp [b] at this; omega
        have hsub : ∑ j : Fin ℓ, CartanMatrix.D ℓ k j • g j =
            ∑ j ∈ ({b, k} : Finset (Fin ℓ)), CartanMatrix.D ℓ k j • g j := by
          rw [← Finset.sum_subset (Finset.subset_univ _)]
          intro j _ hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          rw [hnb j hnot.2 hnot.1, zero_zsmul]
        rw [hsub, Finset.sum_pair hne, hkb, hdiag]
        have hgb : g b = 2 := by
          simp only [g, b, show ℓ - 3 + 2 < ℓ by omega, show (ℓ - 3) % 2 = 0 by omega, ↓reduceIte]
        have hgk : g k = 3 := by
          simp only [g, show ¬ k.1 + 2 < ℓ by omega, show ¬ k.1 = ℓ - 2 by omega, ↓reduceIte]
        rw [hgb, hgk]; decide
      · by_cases hk_l1 : k.1 = ℓ - 2
        · let b : Fin ℓ := ⟨ℓ - 3, by omega⟩
          have hnb : ∀ j : Fin ℓ, j ≠ k → j ≠ b → CartanMatrix.D ℓ k j = 0 := by
            intro j h1 h2
            have hj1 : j.1 ≠ ℓ - 2 := fun h => h1 (Fin.ext (h.trans hk_l1.symm))
            have hj2 : j.1 ≠ ℓ - 3 := fun h => h2 (Fin.ext h)
            exact cartanMatrix_D_int_eq_zero hℓ k j h1.symm
              (by rintro ⟨_, _⟩; omega) (by rintro ⟨_, _⟩; omega)
              (by rintro ⟨_, _⟩; omega) (by rintro ⟨_, _⟩; omega)
          have hkb : CartanMatrix.D ℓ k b = -1 :=
            cartanMatrix_D_int_eq_neg_one hℓ k b
              (fun h => by have := congrArg Fin.val h; dsimp [b] at this; omega)
              (Or.inr (Or.inr (Or.inr ⟨by dsimp [b]; omega, Or.inl (by omega)⟩)))
          have hne : b ≠ k := fun h => by have := congrArg Fin.val h; dsimp [b] at this; omega
          have hsub : ∑ j : Fin ℓ, CartanMatrix.D ℓ k j • g j =
              ∑ j ∈ ({b, k} : Finset (Fin ℓ)), CartanMatrix.D ℓ k j • g j := by
            rw [← Finset.sum_subset (Finset.subset_univ _)]
            intro j _ hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            rw [hnb j hnot.2 hnot.1, zero_zsmul]
          rw [hsub, Finset.sum_pair hne, hkb, hdiag]
          have hgb : g b = 2 := by
            simp only [g, b, show ℓ - 3 + 2 < ℓ by omega, show (ℓ - 3) % 2 = 0 by omega, ↓reduceIte]
          have hgk : g k = 1 := by
            simp only [g, show ¬ k.1 + 2 < ℓ by omega, ↓reduceIte]; rw [if_pos hk_l1]
          rw [hgb, hgk]; decide
        · by_cases hk_br : k.1 = ℓ - 3
          · let km : Fin ℓ := ⟨ℓ - 4, by omega⟩
            let l1 : Fin ℓ := ⟨ℓ - 2, by omega⟩
            let l2 : Fin ℓ := ⟨ℓ - 1, by omega⟩
            have hnb : ∀ j : Fin ℓ, j ≠ km → j ≠ k → j ≠ l1 → j ≠ l2 → CartanMatrix.D ℓ k j = 0 := by
              intro j h1 h2 h3 h4
              have hj1 : j.1 ≠ ℓ - 4 := fun h => h1 (Fin.ext h)
              have hj2 : j.1 ≠ ℓ - 3 := fun h => h2 (Fin.ext (h.trans hk_br.symm))
              have hj3 : j.1 ≠ ℓ - 2 := fun h => h3 (Fin.ext h)
              have hj4 : j.1 ≠ ℓ - 1 := fun h => h4 (Fin.ext h)
              exact cartanMatrix_D_int_eq_zero hℓ k j h2.symm
                (by rintro ⟨_, _⟩; omega) (by rintro ⟨_, _⟩; omega)
                (by rintro ⟨_, h⟩; rcases h with _ | _ <;> omega) (by rintro ⟨_, _⟩; omega)
            have hkm : CartanMatrix.D ℓ k km = -1 :=
              cartanMatrix_D_int_eq_neg_one hℓ k km
                (fun h => by have := congrArg Fin.val h; dsimp [km] at this; omega)
                (Or.inr (Or.inl ⟨by dsimp [km]; omega, by omega⟩))
            have hl1 : CartanMatrix.D ℓ k l1 = -1 :=
              cartanMatrix_D_int_eq_neg_one hℓ k l1
                (fun h => by have := congrArg Fin.val h; dsimp [l1] at this; omega)
                (Or.inr (Or.inr (Or.inl ⟨by omega, Or.inl (by dsimp [l1]; omega)⟩)))
            have hl2 : CartanMatrix.D ℓ k l2 = -1 :=
              cartanMatrix_D_int_eq_neg_one hℓ k l2
                (fun h => by have := congrArg Fin.val h; dsimp [l2] at this; omega)
                (Or.inr (Or.inr (Or.inl ⟨by omega, Or.inr (by dsimp [l2]; omega)⟩)))
            have hsub : ∑ j : Fin ℓ, CartanMatrix.D ℓ k j • g j =
                ∑ j ∈ ({km, k, l1, l2} : Finset (Fin ℓ)), CartanMatrix.D ℓ k j • g j := by
              rw [← Finset.sum_subset (Finset.subset_univ _)]
              intro j _ hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
              rw [hnb j hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2, zero_zsmul]
            have hne_km_k : km ≠ k := fun h => by have := congrArg Fin.val h; dsimp [km] at this; omega
            have hne_km_l1 : km ≠ l1 := fun h => by have := congrArg Fin.val h; dsimp [km, l1] at this; omega
            have hne_km_l2 : km ≠ l2 := fun h => by have := congrArg Fin.val h; dsimp [km, l2] at this; omega
            have hne_k_l1 : k ≠ l1 := fun h => by have := congrArg Fin.val h; dsimp [l1] at this; omega
            have hne_k_l2 : k ≠ l2 := fun h => by have := congrArg Fin.val h; dsimp [l2] at this; omega
            have hne_l1_l2 : l1 ≠ l2 := fun h => by have := congrArg Fin.val h; dsimp [l1, l2] at this; omega
            rw [hsub, Finset.sum_insert (by simp [hne_km_k, hne_km_l1, hne_km_l2]),
              Finset.sum_insert (by simp [hne_k_l1, hne_k_l2]),
              Finset.sum_insert (by simp [hne_l1_l2]), Finset.sum_singleton, hkm, hdiag, hl1, hl2]
            have hgm : g km = 0 := by
              simp only [g, km, show ℓ - 4 + 2 < ℓ by omega, show ¬ (ℓ - 4) % 2 = 0 by omega, ↓reduceIte]
            have hgk : g k = 2 := by
              simp only [g, show k.1 + 2 < ℓ by omega, show k.1 % 2 = 0 by omega, ↓reduceIte]
            have hgl1 : g l1 = 1 := by
              simp only [g, l1, show ¬ (ℓ - 2) + 2 < ℓ by omega, ↓reduceIte]
            have hgl2 : g l2 = 3 := by
              simp only [g, l2, show ¬ (ℓ - 1) + 2 < ℓ by omega, show ¬ (ℓ - 1 = ℓ - 2) by omega, ↓reduceIte]
            rw [hgm, hgk, hgl1, hgl2]; decide
          · -- `k < ℓ - 3`: tridiagonal path node!
            have hk3 : k.1 + 3 < ℓ := by have := k.2; omega
            have hnb : ∀ j : Fin ℓ, j ≠ k → j.1 + 1 ≠ k.1 → k.1 + 1 ≠ j.1 → CartanMatrix.D ℓ k j = 0 := by
              intro j h1 h2 h3
              exact cartanMatrix_D_int_eq_zero hℓ k j h1.symm
                (by rintro ⟨_, _⟩; omega) (by rintro ⟨_, _⟩; omega)
                (by rintro ⟨_, _⟩; omega) (by rintro ⟨_, h⟩; rcases h with _ | _ <;> omega)
            let s : Finset (Fin ℓ) := Finset.univ.filter fun j => j = k ∨ j.1 + 1 = k.1 ∨ k.1 + 1 = j.1
            have hsum_s : ∑ j : Fin ℓ, CartanMatrix.D ℓ k j • g j =
                ∑ j ∈ s, CartanMatrix.D ℓ k j • g j := by
              rw [← Finset.sum_subset (Finset.subset_univ s)]
              intro j _ hnot; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
              rw [hnb j hnot.1 hnot.2.1 hnot.2.2, zero_zsmul]
            rw [hsum_s]
            have hnext : CartanMatrix.D ℓ k ⟨k.1 + 1, by omega⟩ = -1 :=
              cartanMatrix_D_int_eq_neg_one hℓ k ⟨k.1 + 1, by omega⟩
                (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                (Or.inl ⟨rfl, by dsimp; omega⟩)
            by_cases h0 : 0 < k.1
            · let km : Fin ℓ := ⟨k.1 - 1, by omega⟩
              let kp : Fin ℓ := ⟨k.1 + 1, by omega⟩
              have hprev : CartanMatrix.D ℓ k km = -1 :=
                cartanMatrix_D_int_eq_neg_one hℓ k km
                  (fun h => by have := congrArg Fin.val h; dsimp [km] at this; omega)
                  (Or.inr (Or.inl ⟨by dsimp [km]; omega, by omega⟩))
              have hs : s = {km, k, kp} := by
                ext j; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton, Fin.ext_iff, km, kp]; omega
              have hne1 : km ≠ k := fun h => by have := congrArg Fin.val h; dsimp [km] at this; omega
              have hne2 : km ≠ kp := fun h => by have := congrArg Fin.val h; dsimp [km, kp] at this; omega
              have hne3 : k ≠ kp := fun h => by have := congrArg Fin.val h; dsimp [kp] at this; omega
              rw [hs, Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
                Finset.sum_singleton, hprev, hdiag, hnext]
              by_cases hpar : k.1 % 2 = 0
              · have hgm : g km = 0 := by simp only [g, km, show k.1 - 1 + 2 < ℓ by omega,
                  show ¬ (k.1 - 1) % 2 = 0 by omega, ↓reduceIte]
                have hgk : g k = 2 := by simp only [g, show k.1 + 2 < ℓ by omega, hpar, ↓reduceIte]
                have hgp : g kp = 0 := by simp only [g, kp, show k.1 + 1 + 2 < ℓ by omega,
                  show ¬ (k.1 + 1) % 2 = 0 by omega, ↓reduceIte]
                rw [hgm, hgk, hgp]; decide
              · have hgm : g km = 2 := by simp only [g, km, show k.1 - 1 + 2 < ℓ by omega,
                  show (k.1 - 1) % 2 = 0 by omega, ↓reduceIte]
                have hgk : g k = 0 := by simp only [g, show k.1 + 2 < ℓ by omega, hpar, ↓reduceIte]
                have hgp : g kp = 2 := by simp only [g, kp, show k.1 + 1 + 2 < ℓ by omega,
                  show (k.1 + 1) % 2 = 0 by omega, ↓reduceIte]
                rw [hgm, hgk, hgp]; decide
            · let kp : Fin ℓ := ⟨k.1 + 1, by omega⟩
              have hs : s = {k, kp} := by
                ext j; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton, Fin.ext_iff, kp]; omega
              have hne3 : k ≠ kp := fun h => by have := congrArg Fin.val h; dsimp [kp] at this; omega
              rw [hs, Finset.sum_insert (by simp [hne3]), Finset.sum_singleton, hdiag, hnext]
              have hk0 : k.1 = 0 := by omega
              have hgk : g k = 2 := by simp only [g, show k.1 + 2 < ℓ by omega, show k.1 % 2 = 0 by omega, ↓reduceIte]
              have hgp : g kp = 0 := by simp only [g, kp, show k.1 + 1 + 2 < ℓ by omega,
                show ¬ (k.1 + 1) % 2 = 0 by omega, ↓reduceIte]
              rw [hgk, hgp]; decide)
    (fun z => by
      refine ⟨(z.val : ℤ) • ⟨R.fundamentalWeight hΔ (ord ⟨ℓ - 2, by omega⟩),
        R.fundamentalWeight_mem_weightLattice hΔ _⟩, ?_⟩
      rw [map_zsmul, R.weightLatticeHom_fundamentalWeight]
      have hg : g ⟨ℓ - 2, by omega⟩ = 1 := by
        simp only [g, show ¬ (ℓ - 2) + 2 < ℓ by omega, ↓reduceIte]
      rw [hg]; simp [zsmul_eq_mul, ZMod.natCast_zmod_val])
    (by
      rw [R.card_fundamentalGroup_eq_natAbs_det hΔ ord, hM, det_cartanMatrix_D ℓ (by omega),
        Nat.card_eq_fintype_card, ZMod.card]; decide)

lemma HumphreysRootSystem.fundamentalGroupEquivZMod4D_fundamentalWeight (R : HumphreysRootSystem E)
    {Δ : Set E} (hΔ : R.IsBase Δ) {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hodd : Odd ℓ)
    (ord : Fin ℓ ≃ Δ) (hM : R.orderedCartanMatrix hΔ ord = (TauCeti.DynkinType.D ℓ).cartanMatrix) (i : Fin ℓ) :
    R.fundamentalGroupEquivZMod4D hΔ hℓ hodd ord hM
      (QuotientAddGroup.mk ⟨R.fundamentalWeight hΔ (ord i),
        R.fundamentalWeight_mem_weightLattice hΔ (ord i)⟩) =
      (if i.1 + 2 < ℓ then if i.1 % 2 = 0 then 2 else 0
       else if i.1 = ℓ - 2 then 1 else 3) := by
  simp only [fundamentalGroupEquivZMod4D, fundamentalGroupEquivOfHom, AddEquiv.ofBijective_apply,
    QuotientAddGroup.lift_mk]
  exact R.weightLatticeHom_fundamentalWeight hΔ ord
    (fun j : Fin ℓ => (if j.1 + 2 < ℓ then if j.1 % 2 = 0 then (2 : ZMod 4) else 0
      else if j.1 = ℓ - 2 then 1 else 3)) i

/-- Explicit isomorphism `Λ / Λ_r(D_ℓ) ≃+ ZMod 2 × ZMod 2` for `ℓ ≥ 4` even
(Humphreys §13, Exercise 13.4, p. 71). -/
def HumphreysRootSystem.fundamentalGroupEquivKleinD (R : HumphreysRootSystem E)
    {Δ : Set E} (hΔ : R.IsBase Δ) {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (heven : Even ℓ)
    (ord : Fin ℓ ≃ Δ) (hM : R.orderedCartanMatrix hΔ ord = CartanMatrix.D ℓ) :
    R.fundamentalGroup ≃+ ZMod 2 × ZMod 2 :=
  let g : Fin ℓ → ZMod 2 × ZMod 2 := fun i =>
    if i.1 + 2 < ℓ then if i.1 % 2 = 0 then (1, 1) else (0, 0)
    else if i.1 = ℓ - 2 then (1, 0) else (0, 1)
  R.fundamentalGroupEquivOfHom hΔ ord g
    (fun k => by
      rw [hM]
      have hdiag : CartanMatrix.D ℓ k k = 2 := by unfold CartanMatrix.D; simp
      have hev_mod : ℓ % 2 = 0 := Nat.even_iff.mp heven
      by_cases hk_l2 : k.1 = ℓ - 1
      · let b : Fin ℓ := ⟨ℓ - 3, by omega⟩
        have hnb : ∀ j : Fin ℓ, j ≠ k → j ≠ b → CartanMatrix.D ℓ k j = 0 := by
          intro j h1 h2
          have hj1 : j.1 ≠ ℓ - 1 := fun h => h1 (Fin.ext (h.trans hk_l2.symm))
          have hj2 : j.1 ≠ ℓ - 3 := fun h => h2 (Fin.ext h)
          exact cartanMatrix_D_int_eq_zero hℓ k j h1.symm
            (by rintro ⟨_, _⟩; omega) (by rintro ⟨_, _⟩; omega)
            (by rintro ⟨_, _⟩; omega) (by rintro ⟨_, _⟩; omega)
        have hkb : CartanMatrix.D ℓ k b = -1 :=
          cartanMatrix_D_int_eq_neg_one hℓ k b
            (fun h => by have := congrArg Fin.val h; dsimp [b] at this; omega)
            (Or.inr (Or.inr (Or.inr ⟨by dsimp [b]; omega, Or.inr (by omega)⟩)))
        have hne : b ≠ k := fun h => by have := congrArg Fin.val h; dsimp [b] at this; omega
        have hsub : ∑ j : Fin ℓ, CartanMatrix.D ℓ k j • g j =
            ∑ j ∈ ({b, k} : Finset (Fin ℓ)), CartanMatrix.D ℓ k j • g j := by
          rw [← Finset.sum_subset (Finset.subset_univ _)]
          intro j _ hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          rw [hnb j hnot.2 hnot.1, zero_zsmul]
        rw [hsub, Finset.sum_pair hne, hkb, hdiag]
        have hgb : g b = (0, 0) := by
          simp only [g, b, show ℓ - 3 + 2 < ℓ by omega, show ¬ (ℓ - 3) % 2 = 0 by omega, ↓reduceIte]
        have hgk : g k = (0, 1) := by
          simp only [g, show ¬ k.1 + 2 < ℓ by omega, show ¬ k.1 = ℓ - 2 by omega, ↓reduceIte]
        rw [hgb, hgk]; decide
      · by_cases hk_l1 : k.1 = ℓ - 2
        · let b : Fin ℓ := ⟨ℓ - 3, by omega⟩
          have hnb : ∀ j : Fin ℓ, j ≠ k → j ≠ b → CartanMatrix.D ℓ k j = 0 := by
            intro j h1 h2
            have hj1 : j.1 ≠ ℓ - 2 := fun h => h1 (Fin.ext (h.trans hk_l1.symm))
            have hj2 : j.1 ≠ ℓ - 3 := fun h => h2 (Fin.ext h)
            exact cartanMatrix_D_int_eq_zero hℓ k j h1.symm
              (by rintro ⟨_, _⟩; omega) (by rintro ⟨_, _⟩; omega)
              (by rintro ⟨_, _⟩; omega) (by rintro ⟨_, _⟩; omega)
          have hkb : CartanMatrix.D ℓ k b = -1 :=
            cartanMatrix_D_int_eq_neg_one hℓ k b
              (fun h => by have := congrArg Fin.val h; dsimp [b] at this; omega)
              (Or.inr (Or.inr (Or.inr ⟨by dsimp [b]; omega, Or.inl (by omega)⟩)))
          have hne : b ≠ k := fun h => by have := congrArg Fin.val h; dsimp [b] at this; omega
          have hsub : ∑ j : Fin ℓ, CartanMatrix.D ℓ k j • g j =
              ∑ j ∈ ({b, k} : Finset (Fin ℓ)), CartanMatrix.D ℓ k j • g j := by
            rw [← Finset.sum_subset (Finset.subset_univ _)]
            intro j _ hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            rw [hnb j hnot.2 hnot.1, zero_zsmul]
          rw [hsub, Finset.sum_pair hne, hkb, hdiag]
          have hgb : g b = (0, 0) := by
            simp only [g, b, show ℓ - 3 + 2 < ℓ by omega, show ¬ (ℓ - 3) % 2 = 0 by omega, ↓reduceIte]
          have hgk : g k = (1, 0) := by
            simp only [g, show ¬ k.1 + 2 < ℓ by omega, ↓reduceIte]; rw [if_pos hk_l1]
          rw [hgb, hgk]; decide
        · by_cases hk_br : k.1 = ℓ - 3
          · let km : Fin ℓ := ⟨ℓ - 4, by omega⟩
            let l1 : Fin ℓ := ⟨ℓ - 2, by omega⟩
            let l2 : Fin ℓ := ⟨ℓ - 1, by omega⟩
            have hnb : ∀ j : Fin ℓ, j ≠ km → j ≠ k → j ≠ l1 → j ≠ l2 → CartanMatrix.D ℓ k j = 0 := by
              intro j h1 h2 h3 h4
              have hj1 : j.1 ≠ ℓ - 4 := fun h => h1 (Fin.ext h)
              have hj2 : j.1 ≠ ℓ - 3 := fun h => h2 (Fin.ext (h.trans hk_br.symm))
              have hj3 : j.1 ≠ ℓ - 2 := fun h => h3 (Fin.ext h)
              have hj4 : j.1 ≠ ℓ - 1 := fun h => h4 (Fin.ext h)
              exact cartanMatrix_D_int_eq_zero hℓ k j h2.symm
                (by rintro ⟨_, _⟩; omega) (by rintro ⟨_, _⟩; omega)
                (by rintro ⟨_, h⟩; rcases h with _ | _ <;> omega) (by rintro ⟨_, _⟩; omega)
            have hkm : CartanMatrix.D ℓ k km = -1 :=
              cartanMatrix_D_int_eq_neg_one hℓ k km
                (fun h => by have := congrArg Fin.val h; dsimp [km] at this; omega)
                (Or.inr (Or.inl ⟨by dsimp [km]; omega, by omega⟩))
            have hl1 : CartanMatrix.D ℓ k l1 = -1 :=
              cartanMatrix_D_int_eq_neg_one hℓ k l1
                (fun h => by have := congrArg Fin.val h; dsimp [l1] at this; omega)
                (Or.inr (Or.inr (Or.inl ⟨by omega, Or.inl (by dsimp [l1]; omega)⟩)))
            have hl2 : CartanMatrix.D ℓ k l2 = -1 :=
              cartanMatrix_D_int_eq_neg_one hℓ k l2
                (fun h => by have := congrArg Fin.val h; dsimp [l2] at this; omega)
                (Or.inr (Or.inr (Or.inl ⟨by omega, Or.inr (by dsimp [l2]; omega)⟩)))
            have hsub : ∑ j : Fin ℓ, CartanMatrix.D ℓ k j • g j =
                ∑ j ∈ ({km, k, l1, l2} : Finset (Fin ℓ)), CartanMatrix.D ℓ k j • g j := by
              rw [← Finset.sum_subset (Finset.subset_univ _)]
              intro j _ hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
              rw [hnb j hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2, zero_zsmul]
            have hne_km_k : km ≠ k := fun h => by have := congrArg Fin.val h; dsimp [km] at this; omega
            have hne_km_l1 : km ≠ l1 := fun h => by have := congrArg Fin.val h; dsimp [km, l1] at this; omega
            have hne_km_l2 : km ≠ l2 := fun h => by have := congrArg Fin.val h; dsimp [km, l2] at this; omega
            have hne_k_l1 : k ≠ l1 := fun h => by have := congrArg Fin.val h; dsimp [l1] at this; omega
            have hne_k_l2 : k ≠ l2 := fun h => by have := congrArg Fin.val h; dsimp [l2] at this; omega
            have hne_l1_l2 : l1 ≠ l2 := fun h => by have := congrArg Fin.val h; dsimp [l1, l2] at this; omega
            rw [hsub, Finset.sum_insert (by simp [hne_km_k, hne_km_l1, hne_km_l2]),
              Finset.sum_insert (by simp [hne_k_l1, hne_k_l2]),
              Finset.sum_insert (by simp [hne_l1_l2]), Finset.sum_singleton, hkm, hdiag, hl1, hl2]
            have hgm : g km = (1, 1) := by
              simp only [g, km, show ℓ - 4 + 2 < ℓ by omega, show (ℓ - 4) % 2 = 0 by omega, ↓reduceIte]
            have hgk : g k = (0, 0) := by
              simp only [g, show k.1 + 2 < ℓ by omega, show ¬ k.1 % 2 = 0 by omega, ↓reduceIte]
            have hgl1 : g l1 = (1, 0) := by
              simp only [g, l1, show ¬ (ℓ - 2) + 2 < ℓ by omega, ↓reduceIte]
            have hgl2 : g l2 = (0, 1) := by
              simp only [g, l2, show ¬ (ℓ - 1) + 2 < ℓ by omega, show ¬ (ℓ - 1 = ℓ - 2) by omega, ↓reduceIte]
            rw [hgm, hgk, hgl1, hgl2]; decide
          · have hk3 : k.1 + 3 < ℓ := by have := k.2; omega
            have hnb : ∀ j : Fin ℓ, j ≠ k → j.1 + 1 ≠ k.1 → k.1 + 1 ≠ j.1 → CartanMatrix.D ℓ k j = 0 := by
              intro j h1 h2 h3
              exact cartanMatrix_D_int_eq_zero hℓ k j h1.symm
                (by rintro ⟨_, _⟩; omega) (by rintro ⟨_, _⟩; omega)
                (by rintro ⟨_, _⟩; omega) (by rintro ⟨_, h⟩; rcases h with _ | _ <;> omega)
            let s : Finset (Fin ℓ) := Finset.univ.filter fun j => j = k ∨ j.1 + 1 = k.1 ∨ k.1 + 1 = j.1
            have hsum_s : ∑ j : Fin ℓ, CartanMatrix.D ℓ k j • g j =
                ∑ j ∈ s, CartanMatrix.D ℓ k j • g j := by
              rw [← Finset.sum_subset (Finset.subset_univ s)]
              intro j _ hnot; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
              rw [hnb j hnot.1 hnot.2.1 hnot.2.2, zero_zsmul]
            rw [hsum_s]
            have hnext : CartanMatrix.D ℓ k ⟨k.1 + 1, by omega⟩ = -1 :=
              cartanMatrix_D_int_eq_neg_one hℓ k ⟨k.1 + 1, by omega⟩
                (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                (Or.inl ⟨rfl, by dsimp; omega⟩)
            by_cases h0 : 0 < k.1
            · let km : Fin ℓ := ⟨k.1 - 1, by omega⟩
              let kp : Fin ℓ := ⟨k.1 + 1, by omega⟩
              have hprev : CartanMatrix.D ℓ k km = -1 :=
                cartanMatrix_D_int_eq_neg_one hℓ k km
                  (fun h => by have := congrArg Fin.val h; dsimp [km] at this; omega)
                  (Or.inr (Or.inl ⟨by dsimp [km]; omega, by omega⟩))
              have hs : s = {km, k, kp} := by
                ext j; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton, Fin.ext_iff, km, kp]; omega
              have hne1 : km ≠ k := fun h => by have := congrArg Fin.val h; dsimp [km] at this; omega
              have hne2 : km ≠ kp := fun h => by have := congrArg Fin.val h; dsimp [km, kp] at this; omega
              have hne3 : k ≠ kp := fun h => by have := congrArg Fin.val h; dsimp [kp] at this; omega
              rw [hs, Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
                Finset.sum_singleton, hprev, hdiag, hnext]
              by_cases hpar : k.1 % 2 = 0
              · have hgm : g km = (0, 0) := by simp only [g, km, show k.1 - 1 + 2 < ℓ by omega,
                  show ¬ (k.1 - 1) % 2 = 0 by omega, ↓reduceIte]
                have hgk : g k = (1, 1) := by simp only [g, show k.1 + 2 < ℓ by omega, hpar, ↓reduceIte]
                have hgp : g kp = (0, 0) := by simp only [g, kp, show k.1 + 1 + 2 < ℓ by omega,
                  show ¬ (k.1 + 1) % 2 = 0 by omega, ↓reduceIte]
                rw [hgm, hgk, hgp]; decide
              · have hgm : g km = (1, 1) := by simp only [g, km, show k.1 - 1 + 2 < ℓ by omega,
                  show (k.1 - 1) % 2 = 0 by omega, ↓reduceIte]
                have hgk : g k = (0, 0) := by simp only [g, show k.1 + 2 < ℓ by omega, hpar, ↓reduceIte]
                have hgp : g kp = (1, 1) := by simp only [g, kp, show k.1 + 1 + 2 < ℓ by omega,
                  show (k.1 + 1) % 2 = 0 by omega, ↓reduceIte]
                rw [hgm, hgk, hgp]; decide
            · let kp : Fin ℓ := ⟨k.1 + 1, by omega⟩
              have hs : s = {k, kp} := by
                ext j; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton, Fin.ext_iff, kp]; omega
              have hne3 : k ≠ kp := fun h => by have := congrArg Fin.val h; dsimp [kp] at this; omega
              rw [hs, Finset.sum_insert (by simp [hne3]), Finset.sum_singleton, hdiag, hnext]
              have hk0 : k.1 = 0 := by omega
              have hgk : g k = (1, 1) := by simp only [g, show k.1 + 2 < ℓ by omega, show k.1 % 2 = 0 by omega, ↓reduceIte]
              have hgp : g kp = (0, 0) := by simp only [g, kp, show k.1 + 1 + 2 < ℓ by omega,
                show ¬ (k.1 + 1) % 2 = 0 by omega, ↓reduceIte]
              rw [hgk, hgp]; decide)
    (fun ⟨a, b⟩ => by
      let w1 : R.weightLattice := ⟨R.fundamentalWeight hΔ (ord ⟨ℓ - 2, by omega⟩),
        R.fundamentalWeight_mem_weightLattice hΔ _⟩
      let w2 : R.weightLattice := ⟨R.fundamentalWeight hΔ (ord ⟨ℓ - 1, by omega⟩),
        R.fundamentalWeight_mem_weightLattice hΔ _⟩
      refine ⟨(a.val : ℤ) • w1 + (b.val : ℤ) • w2, ?_⟩
      rw [map_add, map_zsmul, map_zsmul, R.weightLatticeHom_fundamentalWeight,
        R.weightLatticeHom_fundamentalWeight]
      have hg1 : g ⟨ℓ - 2, by omega⟩ = (1, 0) := by
        simp only [g, show ¬ (ℓ - 2) + 2 < ℓ by omega, ↓reduceIte]
      have hg2 : g ⟨ℓ - 1, by omega⟩ = (0, 1) := by
        simp only [g, show ¬ (ℓ - 1) + 2 < ℓ by omega, show ¬ (ℓ - 1 = ℓ - 2) by omega, ↓reduceIte]
      rw [hg1, hg2]
      ext <;> simp [zsmul_eq_mul, ZMod.natCast_zmod_val])
    (by
      rw [R.card_fundamentalGroup_eq_natAbs_det hΔ ord, hM, det_cartanMatrix_D ℓ (by omega),
        Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]; decide)

lemma HumphreysRootSystem.fundamentalGroupEquivKleinD_fundamentalWeight (R : HumphreysRootSystem E)
    {Δ : Set E} (hΔ : R.IsBase Δ) {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (heven : Even ℓ)
    (ord : Fin ℓ ≃ Δ) (hM : R.orderedCartanMatrix hΔ ord = (TauCeti.DynkinType.D ℓ).cartanMatrix) (i : Fin ℓ) :
    R.fundamentalGroupEquivKleinD hΔ hℓ heven ord hM
      (QuotientAddGroup.mk ⟨R.fundamentalWeight hΔ (ord i),
        R.fundamentalWeight_mem_weightLattice hΔ (ord i)⟩) =
      (if i.1 + 2 < ℓ then if i.1 % 2 = 0 then (1, 1) else (0, 0)
       else if i.1 = ℓ - 2 then (1, 0) else (0, 1)) := by
  simp only [fundamentalGroupEquivKleinD, fundamentalGroupEquivOfHom, AddEquiv.ofBijective_apply,
    QuotientAddGroup.lift_mk]
  exact R.weightLatticeHom_fundamentalWeight hΔ ord
    (fun j : Fin ℓ => (if j.1 + 2 < ℓ then if j.1 % 2 = 0 then ((1 : ZMod 2), (1 : ZMod 2)) else (0, 0)
      else if j.1 = ℓ - 2 then (1, 0) else (0, 1))) i

/-- **Exercise 13.4 (Humphreys §13, p. 71)**:
For any irreducible root system `R`:
- if `R` has type `A_ℓ` (`ℓ ≥ 1`), then `Λ / Λ_r ≃+ ZMod (ℓ + 1)`;
- if `R` has type `D_ℓ` (`ℓ ≥ 4`), then `Λ / Λ_r ≃+ ZMod 4` when `ℓ` is odd and
  `Λ / Λ_r ≃+ ZMod 2 × ZMod 2` when `ℓ` is even. -/
theorem exercise_13_4 (R : HumphreysRootSystem E) (hirr : R.IsIrreducible) :
    (∀ ℓ : ℕ, R.dynkinType hirr = TauCeti.DynkinType.A ℓ →
      Nonempty (R.fundamentalGroup ≃+ ZMod (ℓ + 1))) ∧
    (∀ ℓ : ℕ, R.dynkinType hirr = TauCeti.DynkinType.D ℓ →
      (Odd ℓ → Nonempty (R.fundamentalGroup ≃+ ZMod 4)) ∧
      (Even ℓ → Nonempty (R.fundamentalGroup ≃+ ZMod 2 × ZMod 2))) := by
  obtain ⟨Δ, hΔ⟩ := R.theorem_10_1
  have hv := R.dynkinType_valid hirr
  refine ⟨fun ℓ ht => ?_, fun ℓ ht => ?_⟩
  · rw [ht] at hv; dsimp only [TauCeti.DynkinType.Valid] at hv
    obtain ⟨ord, hord⟩ := (R.dynkinType_eq_iff hirr hΔ (show (TauCeti.DynkinType.A ℓ).Valid from hv)).mp ht
    exact ⟨R.fundamentalGroupEquivZModA hΔ hv ord hord⟩
  · rw [ht] at hv; dsimp only [TauCeti.DynkinType.Valid] at hv
    obtain ⟨ord, hord⟩ := (R.dynkinType_eq_iff hirr hΔ (show (TauCeti.DynkinType.D ℓ).Valid from hv)).mp ht
    exact ⟨fun hodd => ⟨R.fundamentalGroupEquivZMod4D hΔ hv hodd ord hord⟩,
      fun heven => ⟨R.fundamentalGroupEquivKleinD hΔ hv heven ord hord⟩⟩

end Exercise13_4

/-! ## Exercise 13.5 (Fidelity Hold): `Aut Φ / W → Aut(Λ / Λ_r)` and `-1 ∈ W ↔ 2Λ ≤ Λ_r` (p. 71) -/

section Exercise13_5

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Exercise 13.5, Part 1 (holds literally for all `Φ`)**:
Every additive subgroup `Λ'` with `Λ_r ≤ Λ' ≤ Λ` is `W`-invariant. -/
theorem HumphreysRootSystem.exercise_13_5_weyl_invariant (R : HumphreysRootSystem E)
    (Λ' : AddSubgroup E) (hlo : R.rootLattice ≤ Λ') (hhi : Λ' ≤ R.weightLattice)
    (w : R.weylGroup) {x : E} (hx : x ∈ Λ') :
    w.1 x ∈ Λ' := by
  have hsub : w.1 x - x ∈ R.rootLattice :=
    R.weylGroup_sub_mem_rootLattice_of_mem_weightLattice (hhi hx) w
  have : w.1 x = (w.1 x - x) + x := by abel
  rw [this]
  exact Λ'.add_mem (hlo hsub) hx

/-- Induced action of `Aut Φ` on the fundamental group `Λ / Λ_r`
(`R.autGroup →* Multiplicative (AddAut R.fundamentalGroup)`). -/
def HumphreysRootSystem.autToFundamentalGroupAut (R : HumphreysRootSystem E) :
    R.autGroup →* Multiplicative (AddAut R.fundamentalGroup) where
  toFun g :=
    let fW : R.weightLattice →+ R.weightLattice :=
      { toFun := fun x => ⟨g.1 x.1, R.autGroup_mapsTo_weightLattice x.2⟩
        map_zero' := Subtype.ext (map_zero g.1)
        map_add' := fun x y => Subtype.ext (map_add g.1 x.1 y.1) }
    let fWinv : R.weightLattice →+ R.weightLattice :=
      { toFun := fun x => ⟨g.1⁻¹ x.1, R.autGroup_mapsTo_weightLattice (g := g⁻¹) x.2⟩
        map_zero' := Subtype.ext (map_zero g.1⁻¹)
        map_add' := fun x y => Subtype.ext (map_add g.1⁻¹ x.1 y.1) }
    let fQ : R.fundamentalGroup →+ R.fundamentalGroup :=
      QuotientAddGroup.map _ _ fW (by
        rintro ⟨x, hxW⟩ hxR
        change g.1 x ∈ R.rootLattice
        exact R.autGroup_mapsTo_rootLattice hxR)
    let fQinv : R.fundamentalGroup →+ R.fundamentalGroup :=
      QuotientAddGroup.map _ _ fWinv (by
        rintro ⟨x, hxW⟩ hxR
        change g.1⁻¹ x ∈ R.rootLattice
        exact R.autGroup_mapsTo_rootLattice (g := g⁻¹) hxR)
    Multiplicative.ofAdd
      { toFun := fQ
        invFun := fQinv
        map_add' := fQ.map_add
        left_inv := fun q => QuotientAddGroup.induction_on q fun x => by
          change QuotientAddGroup.mk ⟨g.1⁻¹ (g.1 x.1), _⟩ = QuotientAddGroup.mk x
          congr 1; exact Subtype.ext (g.1.symm_apply_apply x.1)
        right_inv := fun q => QuotientAddGroup.induction_on q fun x => by
          change QuotientAddGroup.mk ⟨g.1 (g.1⁻¹ x.1), _⟩ = QuotientAddGroup.mk x
          congr 1; exact Subtype.ext (g.1.apply_symm_apply x.1) }
  map_one' := by
    apply Multiplicative.toAdd.injective
    ext q; refine QuotientAddGroup.induction_on q fun x => ?_; rfl
  map_mul' g₁ g₂ := by
    apply Multiplicative.toAdd.injective
    ext q; refine QuotientAddGroup.induction_on q fun x => ?_; rfl

instance HumphreysRootSystem.weylGroup_subgroupOf_autGroup_normal (R : HumphreysRootSystem E) :
    (R.weylGroup.subgroupOf R.autGroup).Normal := (exercise_9_6 R).2

/-- The canonical homomorphism `φ : Aut Φ / W →* Multiplicative (AddAut (Λ / Λ_r))` of
Exercise 13.5 (p. 71), well-defined for EVERY root system `Φ` (since `W` acts trivially on `Λ / Λ_r`). -/
def HumphreysRootSystem.autQuotToFundamentalGroupAut (R : HumphreysRootSystem E) :
    (R.autGroup ⧸ R.weylGroup.subgroupOf R.autGroup) →* Multiplicative (AddAut R.fundamentalGroup) :=
  QuotientGroup.lift (R.weylGroup.subgroupOf R.autGroup) R.autToFundamentalGroupAut fun w hw => by
    apply Multiplicative.toAdd.injective
    ext q
    refine QuotientAddGroup.induction_on q fun x => ?_
    change QuotientAddGroup.mk ⟨w.1 x.1, _⟩ = QuotientAddGroup.mk x
    rw [QuotientAddGroup.eq]
    change -(w.1 x.1) + x.1 ∈ R.rootLattice
    have hsub := R.rootLattice.neg_mem (R.weylGroup_sub_mem_rootLattice_of_mem_weightLattice x.2 ⟨w.1, hw⟩)
    rwa [show -(w.1 x.1 - x.1) = -(w.1 x.1) + x.1 by abel] at hsub

/-! ### Fidelity Hold Counterexample to `Ex. 13.5`: `φ` fails to be injective on reducible `G₂ × G₂` -/

private def inl2 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun v := WithLp.toLp 2 ![v 0, v 1, 0, 0]
  map_add' u v := by ext k; fin_cases k <;> simp
  map_smul' r v := by ext k; fin_cases k <;> simp

private def inr2 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun v := WithLp.toLp 2 ![0, 0, v 0, v 1]
  map_add' u v := by ext k; fin_cases k <;> simp
  map_smul' r v := by ext k; fin_cases k <;> simp

private def projL2 : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![v 0, v 1]
  map_add' u v := by ext k; fin_cases k <;> simp
  map_smul' r v := by ext k; fin_cases k <;> simp

private def projR2 : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![v 2, v 3]
  map_add' u v := by ext k; fin_cases k <;> simp
  map_smul' r v := by ext k; fin_cases k <;> simp

private lemma inner_inl2 (u v : EuclideanSpace ℝ (Fin 2)) : ⟪inl2 u, inl2 v⟫ = ⟪u, v⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_two, inl2, LinearMap.coe_mk,
    AddHom.coe_mk, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    RCLike.inner_apply, conj_trivial]; ring

private lemma inner_inr2 (u v : EuclideanSpace ℝ (Fin 2)) : ⟪inr2 u, inr2 v⟫ = ⟪u, v⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_two, inr2, LinearMap.coe_mk,
    AddHom.coe_mk, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    RCLike.inner_apply, conj_trivial]; ring

private lemma inner_inl2_inr2 (u v : EuclideanSpace ℝ (Fin 2)) : ⟪inl2 u, inr2 v⟫ = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_four, inl2, inr2, LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    RCLike.inner_apply, conj_trivial]; ring

private lemma inner_projL2 (x : EuclideanSpace ℝ (Fin 4)) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, inl2 v⟫ = ⟪projL2 x, v⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_two, inl2, projL2, LinearMap.coe_mk,
    AddHom.coe_mk, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    RCLike.inner_apply, conj_trivial]; ring

private lemma inner_projR2 (x : EuclideanSpace ℝ (Fin 4)) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, inr2 v⟫ = ⟪projR2 x, v⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_two, inr2, projR2, LinearMap.coe_mk,
    AddHom.coe_mk, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    RCLike.inner_apply, conj_trivial]; ring

private lemma inl2_add_inr2_proj (x : EuclideanSpace ℝ (Fin 4)) :
    inl2 (projL2 x) + inr2 (projR2 x) = x := by
  ext k; fin_cases k <;> simp [inl2, inr2, projL2, projR2]

private lemma inl2_injective : Function.Injective inl2 := fun u v h => by
  ext k; fin_cases k
  · have := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 0) h; simpa [inl2] using this
  · have := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 1) h; simpa [inl2] using this

private lemma inr2_injective : Function.Injective inr2 := fun u v h => by
  ext k; fin_cases k
  · have := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 2) h; simpa [inr2] using this
  · have := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 3) h; simpa [inr2] using this

/-- The reducible root system `G₂ × G₂` in `ℝ⁴`, used as the kernel-proved counterexample to the
unqualified injectivity claim in Exercise 13.5 (p. 71). -/
def rootSystemG2xG2 : HumphreysRootSystem (EuclideanSpace ℝ (Fin 4)) where
  Φ := (inl2 '' rootSystemG2.Φ) ∪ (inr2 '' rootSystemG2.Φ)
  finite := (rootSystemG2.finite.image inl2).union (rootSystemG2.finite.image inr2)
  span_eq_top := by
    rw [eq_top_iff]; intro x _
    have hL : inl2 (projL2 x) ∈ Submodule.span ℝ ((inl2 '' rootSystemG2.Φ) ∪ (inr2 '' rootSystemG2.Φ)) := by
      have hx : projL2 x ∈ Submodule.span ℝ rootSystemG2.Φ := by rw [rootSystemG2.span_eq_top]; trivial
      have h1 : inl2 (projL2 x) ∈ (Submodule.span ℝ rootSystemG2.Φ).map inl2 := ⟨projL2 x, hx, rfl⟩
      rw [Submodule.map_span] at h1
      exact Submodule.span_mono Set.subset_union_left h1
    have hR : inr2 (projR2 x) ∈ Submodule.span ℝ ((inl2 '' rootSystemG2.Φ) ∪ (inr2 '' rootSystemG2.Φ)) := by
      have hx : projR2 x ∈ Submodule.span ℝ rootSystemG2.Φ := by rw [rootSystemG2.span_eq_top]; trivial
      have h1 : inr2 (projR2 x) ∈ (Submodule.span ℝ rootSystemG2.Φ).map inr2 := ⟨projR2 x, hx, rfl⟩
      rw [Submodule.map_span] at h1
      exact Submodule.span_mono Set.subset_union_right h1
    rw [← inl2_add_inr2_proj x]
    exact Submodule.add_mem _ hL hR
  zero_notMem := by
    rintro (⟨α, hα, h0⟩ | ⟨α, hα, h0⟩)
    · exact rootSystemG2.zero_notMem ((inl2_injective (h0.trans (map_zero inl2).symm)) ▸ hα)
    · exact rootSystemG2.zero_notMem ((inr2_injective (h0.trans (map_zero inr2).symm)) ▸ hα)
  reflection_mapsTo := by
    rintro _ (⟨α, hα, rfl⟩ | ⟨α, hα, rfl⟩) _ (⟨β, hβ, rfl⟩ | ⟨β, hβ, rfl⟩)
    · left; refine ⟨reflection α β, rootSystemG2.reflection_mapsTo α hα β hβ, ?_⟩
      rw [reflection_apply, reflection_apply, cartanBracket, cartanBracket, inner_inl2, inner_inl2,
        map_sub, map_smul]
    · right; refine ⟨β, hβ, ?_⟩
      rw [reflection_apply, cartanBracket, real_inner_comm, inner_inl2_inr2]; simp
    · left; refine ⟨β, hβ, ?_⟩
      rw [reflection_apply, cartanBracket, inner_inl2_inr2]; simp
    · right; refine ⟨reflection α β, rootSystemG2.reflection_mapsTo α hα β hβ, ?_⟩
      rw [reflection_apply, reflection_apply, cartanBracket, cartanBracket, inner_inr2, inner_inr2,
        map_sub, map_smul]
  pairing_int := by
    rintro _ (⟨α, hα, rfl⟩ | ⟨α, hα, rfl⟩) _ (⟨β, hβ, rfl⟩ | ⟨β, hβ, rfl⟩)
    · rw [cartanBracket, inner_inl2, inner_inl2]; exact rootSystemG2.pairing_int α hα β hβ
    · exact ⟨0, by rw [cartanBracket, real_inner_comm, inner_inl2_inr2]; simp⟩
    · exact ⟨0, by rw [cartanBracket, inner_inl2_inr2]; simp⟩
    · rw [cartanBracket, inner_inr2, inner_inr2]; exact rootSystemG2.pairing_int α hα β hβ
  reduced := by
    rintro _ (⟨α, hα, rfl⟩ | ⟨α, hα, rfl⟩) c (⟨β, hβ, hcb⟩ | ⟨β, hβ, hcb⟩)
    · rw [← map_smul] at hcb
      exact rootSystemG2.reduced α hα c ((inl2_injective hcb) ▸ hβ)
    · exfalso
      have h0 : ⟪c • inl2 α, inr2 β⟫ = 0 := by rw [real_inner_smul_left, inner_inl2_inr2, mul_zero]
      rw [← hcb, inner_inr2] at h0
      exact rootSystemG2.ne_zero hβ (inner_self_eq_zero.mp h0)
    · exfalso
      have h0 : ⟪c • inr2 α, inl2 β⟫ = 0 := by rw [real_inner_smul_left, real_inner_comm, inner_inl2_inr2, mul_zero]
      rw [← hcb, inner_inl2] at h0
      exact rootSystemG2.ne_zero hβ (inner_self_eq_zero.mp h0)
    · rw [← map_smul] at hcb
      exact rootSystemG2.reduced α hα c ((inr2_injective hcb) ▸ hβ)

/-- **Exercise 13.5 Counterexample (Fidelity Hold, Humphreys §13, p. 71)**:
The printed unqualified claim *"Prove that `φ : Aut Φ / W → Aut(Λ / Λ_r)` is injective"* is **false**
for reducible root systems: on `Φ = G₂ × G₂` (`rootSystemG2xG2`), `Λ = Λ_r` (`|Λ / Λ_r| = 1`, so
`Aut(Λ / Λ_r)` is trivial), while the factor swap `(x₀, x₁, x₂, x₃) ↦ (x₂, x₃, x₀, x₁)` lies in
`Aut Φ \ W`, producing a nontrivial element of `ker φ`. -/
theorem exercise_13_5_counterexample :
    Nat.card rootSystemG2xG2.fundamentalGroup = 1 ∧
    ¬ Function.Injective rootSystemG2xG2.autQuotToFundamentalGroupAut := by
  -- Step 1: `rootSystemG2.rootLattice = rootSystemG2.weightLattice` (since `|Λ/Λ_r(G₂)| = 1`):
  have hG2_card : Nat.card rootSystemG2.fundamentalGroup = 1 := by
    rw [rootSystemG2.card_fundamentalGroup_of_isIrreducible rootSystemG2_isIrreducible,
      rootSystemG2_dynkinType]
  have hG2_eq : ∀ v ∈ rootSystemG2.weightLattice, v ∈ rootSystemG2.rootLattice := by
    intro v hv
    haveI : Finite rootSystemG2.fundamentalGroup := rootSystemG2.finite_fundamentalGroup
    haveI : Subsingleton rootSystemG2.fundamentalGroup :=
      Finite.card_le_one_iff_subsingleton.mp (by rw [hG2_card])
    have hq : (QuotientAddGroup.mk ⟨v, hv⟩ : rootSystemG2.fundamentalGroup) = 0 := Subsingleton.elim _ _
    exact (QuotientAddGroup.eq_zero_iff (⟨v, hv⟩ : rootSystemG2.weightLattice)).mp hq
  -- Step 2: Therefore `rootSystemG2xG2.weightLattice = rootSystemG2xG2.rootLattice`!
  have hprod_eq : ∀ lam ∈ rootSystemG2xG2.weightLattice, lam ∈ rootSystemG2xG2.rootLattice := by
    intro lam hlam
    have hL : projL2 lam ∈ rootSystemG2.weightLattice := fun α hα => by
      have := hlam (inl2 α) (Or.inl ⟨α, hα, rfl⟩)
      rwa [cartanBracket, inner_projL2, inner_inl2] at this
    have hR : projR2 lam ∈ rootSystemG2.weightLattice := fun α hα => by
      have := hlam (inr2 α) (Or.inr ⟨α, hα, rfl⟩)
      rwa [cartanBracket, inner_projR2, inner_inr2] at this
    have hL_r : inl2 (projL2 lam) ∈ rootSystemG2xG2.rootLattice :=
      AddSubgroup.closure_induction
        (fun α hα => AddSubgroup.subset_closure (Or.inl ⟨α, hα, rfl⟩))
        (by rw [map_zero]; exact AddSubgroup.zero_mem _)
        (fun _ _ _ _ ha hb => by rw [map_add]; exact AddSubgroup.add_mem _ ha hb)
        (fun _ _ ha => by rw [map_neg]; exact AddSubgroup.neg_mem _ ha) (hG2_eq _ hL)
    have hR_r : inr2 (projR2 lam) ∈ rootSystemG2xG2.rootLattice :=
      AddSubgroup.closure_induction
        (fun α hα => AddSubgroup.subset_closure (Or.inr ⟨α, hα, rfl⟩))
        (by rw [map_zero]; exact AddSubgroup.zero_mem _)
        (fun _ _ _ _ ha hb => by rw [map_add]; exact AddSubgroup.add_mem _ ha hb)
        (fun _ _ ha => by rw [map_neg]; exact AddSubgroup.neg_mem _ ha) (hG2_eq _ hR)
    rw [← inl2_add_inr2_proj lam]
    exact AddSubgroup.add_mem _ hL_r hR_r
  haveI hsub_fg : Subsingleton rootSystemG2xG2.fundamentalGroup :=
    ⟨fun a b => QuotientAddGroup.induction_on a fun x => QuotientAddGroup.induction_on b fun y => by
      rw [QuotientAddGroup.eq]
      change -x.1 + y.1 ∈ rootSystemG2xG2.rootLattice
      exact hprod_eq _ (rootSystemG2xG2.weightLattice.add_mem (rootSystemG2xG2.weightLattice.neg_mem x.2) y.2)⟩
  have hcard1 : Nat.card rootSystemG2xG2.fundamentalGroup = 1 := Nat.card_unique
  refine ⟨hcard1, fun hinj => ?_⟩
  -- Step 3: Factor swap `swap ∈ Aut(G₂ × G₂) \ W(G₂ × G₂)`!
  let swap : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    { toFun := fun v => WithLp.toLp 2 ![v 2, v 3, v 0, v 1]
      invFun := fun v => WithLp.toLp 2 ![v 2, v 3, v 0, v 1]
      map_add' := fun u v => by ext k; fin_cases k <;> simp
      map_smul' := fun r v => by ext k; fin_cases k <;> simp
      left_inv := fun v => by ext k; fin_cases k <;> simp
      right_inv := fun v => by ext k; fin_cases k <;> simp }
  have hswap_aut : swap ∈ rootSystemG2xG2.autGroup := by
    rintro _ (⟨α, hα, rfl⟩ | ⟨α, hα, rfl⟩)
    · right; refine ⟨α, hα, ?_⟩; ext k; fin_cases k <;> simp [swap, inl2, inr2]
    · left; refine ⟨α, hα, ?_⟩; ext k; fin_cases k <;> simp [swap, inl2, inr2]
  have hswap_not_W : swap ∉ rootSystemG2xG2.weylGroup := by
    intro hW
    -- Every `w ∈ W(G₂ × G₂)` preserves `{v | v 2 = 0 ∧ v 3 = 0}`!
    have hpres : ∀ w ∈ rootSystemG2xG2.weylGroup,
        ∀ v : EuclideanSpace ℝ (Fin 4), v 2 = 0 → v 3 = 0 → w v 2 = 0 ∧ w v 3 = 0 := by
      intro w hw
      rw [HumphreysRootSystem.weylGroup] at hw
      induction hw using Subgroup.closure_induction with
      | mem s hs =>
        rcases hs with ⟨_, (⟨α, _, rfl⟩ | ⟨α, _, rfl⟩), rfl⟩
        · intro v hv2 hv3
          simp only [reflectionEquiv_apply, reflection_apply, PiLp.sub_apply, PiLp.smul_apply,
            smul_eq_mul, inl2, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hv2, hv3]
          simp
        · intro v hv2 hv3
          have h0 : ⟪v, inr2 α⟫ = 0 := by
            rw [inner_projR2]; simp [projR2, hv2, hv3]
            rw [show !₂[(0 : ℝ), 0] = 0 by ext k; fin_cases k <;> rfl, inner_zero_left]
          simp only [reflectionEquiv_apply, reflection_apply, cartanBracket, h0, mul_zero, zero_div,
            zero_smul, sub_zero, hv2, hv3, and_self]
      | one => intro v h2 h3; exact ⟨h2, h3⟩
      | mul a b _ _ iha ihb => intro v h2 h3; exact iha _ (ihb v h2 h3).1 (ihb v h2 h3).2
      | inv a ha _ =>
        have hboth : ∀ g ∈ Subgroup.closure {s : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] _ |
            ∃ α ∈ rootSystemG2xG2.Φ, s = reflectionEquiv α},
            (∀ v, v 2 = 0 → v 3 = 0 → g v 2 = 0 ∧ g v 3 = 0) ∧
            (∀ v, v 2 = 0 → v 3 = 0 → g⁻¹ v 2 = 0 ∧ g⁻¹ v 3 = 0) := by
          intro g hg
          induction hg using Subgroup.closure_induction with
          | mem s hs =>
            rcases hs with ⟨α, hα, rfl⟩
            have hinv : (reflectionEquiv α)⁻¹ = reflectionEquiv α := by
              apply LinearEquiv.ext; intro x
              change (reflectionEquiv α).symm x = reflection α x
              apply (reflectionEquiv α).injective
              rw [(reflectionEquiv α).apply_symm_apply]
              exact (reflection_involutive α x).symm
            have hstep : ∀ v : EuclideanSpace ℝ (Fin 4), v 2 = 0 → v 3 = 0 →
                reflectionEquiv α v 2 = 0 ∧ reflectionEquiv α v 3 = 0 := by
              rcases hα with ⟨β, _, rfl⟩ | ⟨β, _, rfl⟩
              · intro v hv2 hv3
                simp [reflectionEquiv_apply, reflection_apply, inl2, hv2, hv3]
              · intro v hv2 hv3
                have h0 : ⟪v, inr2 β⟫ = 0 := by
                  rw [inner_projR2]; simp [projR2, hv2, hv3]
                  rw [show !₂[(0 : ℝ), 0] = 0 by ext k; fin_cases k <;> rfl, inner_zero_left]
                simp [reflectionEquiv_apply, reflection_apply, cartanBracket, h0, hv2, hv3]
            exact ⟨hstep, by rw [hinv]; exact hstep⟩
          | one => exact ⟨fun v h2 h3 => ⟨h2, h3⟩, fun v h2 h3 => ⟨h2, h3⟩⟩
          | mul x y _ _ ihx ihy =>
            exact ⟨fun v h2 h3 => ihx.1 _ (ihy.1 v h2 h3).1 (ihy.1 v h2 h3).2,
              fun v h2 h3 => by rw [mul_inv_rev]; exact ihy.2 _ (ihx.2 v h2 h3).1 (ihx.2 v h2 h3).2⟩
          | inv x _ ihx => exact ⟨ihx.2, by simpa using ihx.1⟩
        exact (hboth a ha).2
    have hbad := (hpres swap hW (WithLp.toLp 2 ![1, 0, 0, 0]) (by simp) (by simp)).1
    simp [swap] at hbad
  -- Since `fundamentalGroup` is subsingleton, `AddAut fundamentalGroup` is subsingleton!
  have h1 : rootSystemG2xG2.autQuotToFundamentalGroupAut
      (QuotientGroup.mk ⟨swap, hswap_aut⟩) =
      rootSystemG2xG2.autQuotToFundamentalGroupAut 1 := by
    apply Multiplicative.toAdd.injective
    ext q; exact Subsingleton.elim _ _
  have hq : (QuotientGroup.mk ⟨swap, hswap_aut⟩ :
      rootSystemG2xG2.autGroup ⧸ rootSystemG2xG2.weylGroup.subgroupOf rootSystemG2xG2.autGroup) = 1 :=
    hinj h1
  exact hswap_not_W ((QuotientGroup.eq_one_iff (⟨swap, hswap_aut⟩ : rootSystemG2xG2.autGroup)).mp hq)

/-- Helper: a diagram automorphism `γ ∈ Γ` permutes fundamental weights by `diagramAutCoxeterEquiv`. -/
lemma HumphreysRootSystem.diagramAut_fundamentalWeight (R : HumphreysRootSystem E)
    {Δ : Set E} (hΔ : R.IsBase Δ) (γ : R.diagramAutGroup hΔ) (α : Δ) :
    γ.1 (R.fundamentalWeight hΔ α) = R.fundamentalWeight hΔ (R.diagramAutCoxeterEquiv hΔ γ α) := by
  refine R.fundamentalWeight_unique hΔ fun β => ?_
  have hlin : ∀ v : E, cartanBracket (γ.1 v) β.1 = cartanBracket v (γ.1⁻¹ β.1) := by
    have hΦ : ∀ x ∈ R.Φ, cartanBracket (γ.1 x) β.1 = cartanBracket x (γ.1⁻¹ β.1) := fun x hx => by
      have h1 := (R.lemma_9_2 γ.1 γ.2.1).2 (γ.1⁻¹ β.1) (R.autGroup.inv_mem γ.2.1 β.1 (hΔ.1 β.2)) x hx
      rwa [show γ.1 (γ.1⁻¹ β.1) = β.1 from γ.1.apply_symm_apply β.1] at h1
    let f₁ : E →ₗ[ℝ] ℝ :=
      { toFun := fun v => cartanBracket (γ.1 v) β.1
        map_add' := fun u v => by rw [map_add, cartanBracket_add_left]
        map_smul' := fun r v => by rw [map_smul, cartanBracket_smul_left]; rfl }
    let f₂ : E →ₗ[ℝ] ℝ :=
      { toFun := fun v => cartanBracket v (γ.1⁻¹ β.1)
        map_add' := fun u v => cartanBracket_add_left u v _
        map_smul' := fun r v => by rw [cartanBracket_smul_left]; rfl }
    have heq : f₁ = f₂ := LinearMap.ext_on (s := R.Φ) R.span_eq_top hΦ
    exact fun v => congrArg (fun f : E →ₗ[ℝ] ℝ => f v) heq
  rw [hlin, show γ.1⁻¹ β.1 = ((R.diagramAutCoxeterEquiv hΔ γ).symm β).1 from rfl,
    R.cartanBracket_fundamentalWeight hΔ α ((R.diagramAutCoxeterEquiv hΔ γ).symm β)]
  by_cases h : R.diagramAutCoxeterEquiv hΔ γ α = β
  · have h' : α = (R.diagramAutCoxeterEquiv hΔ γ).symm β := by rw [← h, Equiv.symm_apply_apply]
    simp [h, h']
  · have h' : α ≠ (R.diagramAutCoxeterEquiv hΔ γ).symm β := fun he =>
      h (by rw [he, Equiv.apply_symm_apply])
    simp [h, h']

/-- **Exercise 13.5 Repaired (with explicit irreducibility guard, Humphreys §13, p. 71)**:
When `Φ` is **irreducible**, the homomorphism `φ : Aut Φ / W →* AddAut (Λ / Λ_r)` IS injective. -/
theorem HumphreysRootSystem.exercise_13_5_injective_repaired (R : HumphreysRootSystem E)
    (hirr : R.IsIrreducible) :
    Function.Injective R.autQuotToFundamentalGroupAut := by
  obtain ⟨Δ, hΔ⟩ := R.theorem_10_1
  have hv := R.dynkinType_valid hirr
  obtain ⟨ord, hord⟩ := (R.dynkinType_eq_iff hirr hΔ hv).mp rfl
  -- Reduce injectivity on `Aut Φ / W` to injectivity of `γ ↦ autToFundamentalGroupAut γ` on `Γ`:
  rw [injective_iff_map_eq_one]
  intro q hq
  refine QuotientGroup.induction_on q (fun g => ?_) hq
  intro hg
  -- Factor `g = w * γ` with `w ∈ W` and `γ ∈ Γ` via Theorem 10.3(b):
  have hbase_g : R.IsBase ((g.1 : E → E) '' Δ) := R.isBase_image_autGroup hΔ g.2
  obtain ⟨w₀, hw₀⟩ := (R.theorem_10_3 hΔ).2.1 _ hbase_g
  let w : E ≃ₗ[ℝ] E := w₀.1⁻¹
  have hw : w ∈ R.weylGroup := R.weylGroup.inv_mem w₀.2
  let γ : E ≃ₗ[ℝ] E := w₀.1 * g.1
  have hγ : γ ∈ R.diagramAutGroup hΔ :=
    ⟨R.autGroup.mul_mem (R.weylGroup_le_autGroup w₀.2) g.2, by
      change ((w₀.1 : E → E) ∘ (g.1 : E → E)) '' Δ = Δ
      rw [Set.image_comp, hw₀]⟩
  have hgw : g.1 = w * γ := by simp [w, γ]
  have hq_eq : (QuotientGroup.mk g : R.autGroup ⧸ R.weylGroup.subgroupOf R.autGroup) =
      QuotientGroup.mk ⟨γ, hγ.1⟩ := by
    rw [QuotientGroup.eq]
    have hconj : (g⁻¹ * ⟨γ, hγ.1⟩ : R.autGroup) =
        g⁻¹ * ⟨w₀.1, R.weylGroup_le_autGroup w₀.2⟩ * g := by
      apply Subtype.ext; change g.1⁻¹ * (w₀.1 * g.1) = g.1⁻¹ * w₀.1 * g.1; rw [mul_assoc]
    rw [hconj]
    exact R.weylGroup_subgroupOf_autGroup_normal.conj_mem' _ w₀.2 g
  rw [hq_eq] at hg ⊢
  suffices hγ1 : γ = 1 by
    rw [QuotientGroup.eq_one_iff]; change γ ∈ R.weylGroup; rw [hγ1]; exact R.weylGroup.one_mem
  -- Suppose `γ ∈ Γ` acts trivially on `Λ / Λ_r`: i.e., `∀ α : Δ, γ λ_α - λ_α ∈ Λ_r`!
  have htriv : ∀ α : Δ,
      (QuotientAddGroup.mk ⟨R.fundamentalWeight hΔ (R.diagramAutCoxeterEquiv hΔ ⟨γ, hγ⟩ α),
        R.fundamentalWeight_mem_weightLattice hΔ _⟩ : R.fundamentalGroup) =
      QuotientAddGroup.mk ⟨R.fundamentalWeight hΔ α, R.fundamentalWeight_mem_weightLattice hΔ α⟩ := by
    intro α
    have happ := AddEquiv.congr_fun (congrArg Multiplicative.toAdd hg)
      (QuotientAddGroup.mk ⟨R.fundamentalWeight hΔ α, R.fundamentalWeight_mem_weightLattice hΔ α⟩)
    change (QuotientAddGroup.mk ⟨γ (R.fundamentalWeight hΔ α),
        R.autGroup_mapsTo_weightLattice (g := ⟨γ, hγ.1⟩) (R.fundamentalWeight_mem_weightLattice hΔ α)⟩ : R.fundamentalGroup) =
      QuotientAddGroup.mk ⟨R.fundamentalWeight hΔ α, R.fundamentalWeight_mem_weightLattice hΔ α⟩ at happ
    rw [← happ]; congr 1; apply Subtype.ext
    exact (R.diagramAut_fundamentalWeight hΔ ⟨γ, hγ⟩ α).symm
  -- Let `σ ∈ (R.dynkinType hirr).diagramSymmetry` be the permutation of `Fin (R.dynkinType hirr).rank`
  -- corresponding to `γ` via `ord`!
  let σ : Equiv.Perm (Fin (R.dynkinType hirr).rank) :=
    (ord.trans (R.diagramAutCoxeterEquiv hΔ ⟨γ, hγ⟩)).trans ord.symm
  have hσ_apply : ∀ i : Fin (R.dynkinType hirr).rank,
      R.diagramAutCoxeterEquiv hΔ ⟨γ, hγ⟩ (ord i) = ord (σ i) := fun i => by
    simp [σ]
  have hσ_mem : σ ∈ (R.dynkinType hirr).diagramSymmetry := by
    rw [TauCeti.DynkinType.mem_diagramSymmetry_iff]
    intro i j
    have h1 := (R.lemma_9_2 γ hγ.1).2 (ord j).1 (hΔ.1 (ord j).2) (ord i).1 (hΔ.1 (ord i).2)
    have h2 : γ (ord i).1 = (ord (σ i)).1 := congrArg Subtype.val (hσ_apply i)
    have h3 : γ (ord j).1 = (ord (σ j)).1 := congrArg Subtype.val (hσ_apply j)
    rw [h2, h3] at h1
    apply Int.cast_injective (α := ℝ)
    have hCi := congrFun₂ hord i j
    have hCσ := congrFun₂ hord (σ i) (σ j)
    rw [← hCi, ← hCσ, R.orderedCartanMatrix_cast, R.orderedCartanMatrix_cast]
    exact h1
  have htriv_σ : ∀ i : Fin (R.dynkinType hirr).rank,
      (QuotientAddGroup.mk ⟨R.fundamentalWeight hΔ (ord (σ i)),
        R.fundamentalWeight_mem_weightLattice hΔ _⟩ : R.fundamentalGroup) =
      QuotientAddGroup.mk ⟨R.fundamentalWeight hΔ (ord i),
        R.fundamentalWeight_mem_weightLattice hΔ _⟩ := fun i => by
    have h := htriv (ord i)
    rw [← hσ_apply i]; exact h
  -- If `σ = 1`, then `γ` fixes every element of the basis `Δ`, hence `γ = 1`!
  suffices hσ1 : σ = 1 by
    apply LinearEquiv.toLinearMap_injective
    refine LinearMap.ext_on (s := Δ) (by rw [hΔ.2.2.1]) fun α hα => ?_
    let i := ord.symm ⟨α, hα⟩
    have hαi : (ord i).1 = α := congrArg Subtype.val (ord.apply_symm_apply ⟨α, hα⟩)
    rw [← hαi]
    have h2 : γ (ord i).1 = (ord (σ i)).1 := congrArg Subtype.val (hσ_apply i)
    change γ (ord i).1 = (ord i).1
    rw [h2, hσ1]; rfl
  -- Now eliminate every nontrivial `σ ∈ (R.dynkinType hirr).diagramSymmetry` across all 9 types!
  generalize ht : R.dynkinType hirr = t at hv ord hord σ hσ_apply hσ_mem htriv_σ
  cases t with
  | A ℓ =>
    dsimp only [TauCeti.DynkinType.Valid, TauCeti.DynkinType.rank] at hv ord hord σ hσ_apply hσ_mem htriv_σ
    by_cases h1 : ℓ = 1
    · subst h1; exact (Subgroup.mem_bot.mp (diagramSymmetry_A_one ▸ hσ_mem))
    · have hℓ2 : 2 ≤ ℓ := by omega
      rcases (diagramSymmetry_A_ge_two hℓ2).1 σ |>.mp hσ_mem with h1σ | hrev
      · exact h1σ
      · exfalso
        have heq0 := congrArg (R.fundamentalGroupEquivZModA hΔ hv ord hord) (htriv_σ ⟨0, by omega⟩)
        have heq : (((σ ⟨0, by omega⟩).1 + 1 : ℕ) : ZMod (ℓ + 1)) =
            (((⟨0, by omega⟩ : Fin ℓ).1 + 1 : ℕ) : ZMod (ℓ + 1)) :=
          (R.fundamentalGroupEquivZModA_fundamentalWeight hΔ hv ord hord (σ ⟨0, by omega⟩)).symm.trans
            (heq0.trans (R.fundamentalGroupEquivZModA_fundamentalWeight hΔ hv ord hord ⟨0, by omega⟩))
        rw [hrev] at heq
        have h0 : (TauCeti.graphPermA ℓ ⟨0, by omega⟩).1 = ℓ - 1 := by
          simp [TauCeti.graphPermA]
        rw [h0, show ℓ - 1 + 1 = ℓ by omega] at heq
        haveI : NeZero (ℓ + 1) := ⟨Nat.succ_ne_zero ℓ⟩
        have hval := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt (by omega : ℓ < ℓ + 1),
          ZMod.val_natCast_of_lt (by omega : 1 < ℓ + 1)] at hval
        omega
  | B ℓ =>
    dsimp only [TauCeti.DynkinType.Valid] at hv
    exact Subgroup.mem_bot.mp (diagramSymmetry_B_eq_bot hv ▸ hσ_mem)
  | C ℓ =>
    dsimp only [TauCeti.DynkinType.Valid] at hv
    exact Subgroup.mem_bot.mp (diagramSymmetry_C_eq_bot hv ▸ hσ_mem)
  | D ℓ =>
    dsimp only [TauCeti.DynkinType.Valid, TauCeti.DynkinType.rank] at hv ord hord σ hσ_apply hσ_mem htriv_σ
    by_cases h4 : ℓ = 4
    · subst h4
      -- For `D₄`, `σ` fixes the center `1` and permutes `{0, 2, 3}`, whose fundamental weights map to
      -- `(1, 1), (1, 0), (0, 1)` in `ZMod 2 × ZMod 2` — pairwise distinct!
      have hev : Even (4 : ℕ) := ⟨2, rfl⟩
      have hfix023 : ∀ i : Fin 4, i = 0 ∨ i = 2 ∨ i = 3 → σ i = i := by
        intro i hi
        have heq0 := congrArg (R.fundamentalGroupEquivKleinD hΔ hv hev ord hord) (htriv_σ i)
        have heq :=
          (R.fundamentalGroupEquivKleinD_fundamentalWeight hΔ hv hev ord hord (σ i)).symm.trans
            (heq0.trans (R.fundamentalGroupEquivKleinD_fundamentalWeight hΔ hv hev ord hord i))
        rcases hi with rfl | rfl | rfl <;> (generalize hσi : σ _ = j at heq; fin_cases j <;> simp_all)
      have hfix1 : σ 1 = 1 := by
        generalize hσ1 : σ 1 = j
        fin_cases j
        · exact absurd (σ.injective (hσ1.trans (hfix023 0 (Or.inl rfl)).symm)) (by decide)
        · rfl
        · exact absurd (σ.injective (hσ1.trans (hfix023 2 (Or.inr (Or.inl rfl))).symm)) (by decide)
        · exact absurd (σ.injective (hσ1.trans (hfix023 3 (Or.inr (Or.inr rfl))).symm)) (by decide)
      ext i; fin_cases i
      · exact congrArg Fin.val (hfix023 0 (Or.inl rfl))
      · exact congrArg Fin.val hfix1
      · exact congrArg Fin.val (hfix023 2 (Or.inr (Or.inl rfl)))
      · exact congrArg Fin.val (hfix023 3 (Or.inr (Or.inr rfl)))
    · have hℓ5 : 5 ≤ ℓ := by omega
      rcases (diagramSymmetry_D_gt_four hℓ5).1 σ |>.mp hσ_mem with h1σ | hfork
      · exact h1σ
      · exfalso
        have hswap : σ ⟨ℓ - 2, by omega⟩ = ⟨ℓ - 1, by omega⟩ := by
          rw [hfork]; exact TauCeti.graphPermD_apply_left ℓ (by omega)
        rcases Nat.even_or_odd ℓ with hev | hodd
        · have heq0 := congrArg (R.fundamentalGroupEquivKleinD hΔ hv hev ord hord) (htriv_σ ⟨ℓ - 2, by omega⟩)
          have heq :=
            (R.fundamentalGroupEquivKleinD_fundamentalWeight hΔ hv hev ord hord (σ ⟨ℓ - 2, by omega⟩)).symm.trans
              (heq0.trans (R.fundamentalGroupEquivKleinD_fundamentalWeight hΔ hv hev ord hord ⟨ℓ - 2, by omega⟩))
          rw [hswap] at heq
          simp only [show ¬ (ℓ - 1) + 2 < ℓ by omega, show ¬ (ℓ - 2) + 2 < ℓ by omega,
            show ¬ (ℓ - 1 = ℓ - 2) by omega, ↓reduceIte] at heq
          exact absurd (congrArg Prod.fst heq) (by decide)
        · have heq0 := congrArg (R.fundamentalGroupEquivZMod4D hΔ hv hodd ord hord) (htriv_σ ⟨ℓ - 2, by omega⟩)
          have heq :=
            (R.fundamentalGroupEquivZMod4D_fundamentalWeight hΔ hv hodd ord hord (σ ⟨ℓ - 2, by omega⟩)).symm.trans
              (heq0.trans (R.fundamentalGroupEquivZMod4D_fundamentalWeight hΔ hv hodd ord hord ⟨ℓ - 2, by omega⟩))
          rw [hswap] at heq
          simp only [show ¬ (ℓ - 1) + 2 < ℓ by omega, show ¬ (ℓ - 2) + 2 < ℓ by omega,
            show ¬ (ℓ - 1 = ℓ - 2) by omega, ↓reduceIte] at heq
          exact absurd heq (by decide)
  | E6 =>
    dsimp only [TauCeti.DynkinType.rank] at ord hord σ hσ_apply hσ_mem htriv_σ
    rcases diagramSymmetry_E6_equiv.1 σ |>.mp hσ_mem with h1σ | he6
    · exact h1σ
    · exfalso
      -- `σ 0 = 5`, so `λ_5 - λ_0 ∈ Λ_r`, contradicting that its `α_0`-coordinate is `-2/3 ∉ ℤ`!
      have h05 : σ 0 = 5 := by rw [he6]; decide
      have hmem : R.fundamentalWeight hΔ (ord 5) - R.fundamentalWeight hΔ (ord 0) ∈ R.rootLattice := by
        have hq := htriv_σ 0
        rw [QuotientAddGroup.eq] at hq
        change -(R.fundamentalWeight hΔ (ord (σ 0))) + R.fundamentalWeight hΔ (ord 0) ∈ R.rootLattice at hq
        rw [h05] at hq
        have hneg := R.rootLattice.neg_mem hq
        rwa [show -(-(R.fundamentalWeight hΔ (ord 5)) + R.fundamentalWeight hΔ (ord 0)) =
          R.fundamentalWeight hΔ (ord 5) - R.fundamentalWeight hΔ (ord 0) by abel] at hneg
      have hE6 := (table_13_1 R hΔ).2.2.2.2.1 ord hord
      have hdiff : R.fundamentalWeight hΔ (ord 5) - R.fundamentalWeight hΔ (ord 0) =
          ∑ j : Fin 6, (((table13_1_E6 5 j - table13_1_E6 0 j : ℤ) : ℝ) / 3) • (ord j).1 := by
        rw [hE6 5, hE6 0, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, smul_smul, ← sub_smul]; congr 1; push_cast; ring
      -- Any element of `R.rootLattice` has integer `baseBasis`-coordinates!
      have hint : ∀ x ∈ R.rootLattice, ∃ m : ℤ, (R.baseBasis hΔ).repr x (ord 0) = m := by
        intro x hx
        rw [R.rootLattice_eq_closure_base hΔ] at hx
        refine AddSubgroup.closure_induction ?_ ⟨0, by simp⟩
          (fun a b _ _ ⟨ma, hma⟩ ⟨mb, hmb⟩ => ⟨ma + mb, by rw [map_add, Finsupp.add_apply, hma, hmb]; push_cast; rfl⟩)
          (fun a _ ⟨ma, hma⟩ => ⟨-ma, by rw [map_neg, Finsupp.neg_apply, hma]; push_cast; rfl⟩) hx
        intro α hα
        rw [show α = R.baseBasis hΔ ⟨α, hα⟩ from (R.baseBasis_apply hΔ ⟨α, hα⟩).symm,
          Module.Basis.repr_self, Finsupp.single_apply]
        split_ifs
        · exact ⟨1, by simp⟩
        · exact ⟨0, by simp⟩
      obtain ⟨m, hm⟩ := hint _ hmem
      rw [hdiff, map_sum] at hm
      have heval : (∑ j : Fin 6, (R.baseBasis hΔ).repr
          ((((table13_1_E6 5 j - table13_1_E6 0 j : ℤ) : ℝ) / 3) • (ord j).1)) (ord 0) = -2 / 3 := by
        rw [Finset.sum_apply']
        trans ∑ j : Fin 6, if j = 0 then (((table13_1_E6 5 j - table13_1_E6 0 j : ℤ) : ℝ) / 3) else 0
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul,
            show (ord j).1 = R.baseBasis hΔ (ord j) from (R.baseBasis_apply hΔ (ord j)).symm,
            Module.Basis.repr_self, Finsupp.single_apply]
          by_cases hj : j = 0
          · subst hj; simp
          · have hne : ord j ≠ ord 0 := fun h => hj (ord.injective h)
            simp [hj, hne]
        · simp [table13_1_E6]; norm_num
      rw [heval] at hm
      have hmZ : (3 : ℤ) * m = -2 := by
        have : (3 : ℝ) * (m : ℝ) = -2 := by linarith
        exact_mod_cast this
      omega
  | E7 => exact Subgroup.mem_bot.mp (diagramSymmetry_E7_eq_bot ▸ hσ_mem)
  | E8 => exact Subgroup.mem_bot.mp (diagramSymmetry_E8_eq_bot ▸ hσ_mem)
  | F4 => exact Subgroup.mem_bot.mp (diagramSymmetry_F4_eq_bot ▸ hσ_mem)
  | G2 => exact Subgroup.mem_bot.mp (diagramSymmetry_G2_eq_bot ▸ hσ_mem)

/-- **Exercise 13.5, Parts 3–4 (Humphreys §13, p. 71)**:
For every irreducible root system `Φ`:
1. `-1 ∈ W` if and only if `2 • Λ ≤ Λ_r` (`∀ λ ∈ Λ, 2 • λ ∈ Λ_r`) — deduced directly from
   `exercise_13_5_injective_repaired`!
2. `-1 ∈ W` for precisely the types `A₁, B_ℓ, C_ℓ, D_ℓ (ℓ even), E₇, E₈, F₄, G₂` (cf. Exercise 12.6). -/
theorem HumphreysRootSystem.exercise_13_5_neg_one_iff (R : HumphreysRootSystem E)
    (hirr : R.IsIrreducible) :
    (negEquiv E ∈ R.weylGroup ↔ ∀ lam ∈ R.weightLattice, (2 : ℤ) • lam ∈ R.rootLattice) ∧
    (negEquiv E ∈ R.weylGroup ↔
      match R.dynkinType hirr with
      | TauCeti.DynkinType.A 1 => True
      | TauCeti.DynkinType.A _ => False
      | TauCeti.DynkinType.B _ => True
      | TauCeti.DynkinType.C _ => True
      | TauCeti.DynkinType.D ℓ => Even ℓ
      | TauCeti.DynkinType.E6 => False
      | TauCeti.DynkinType.E7 => True
      | TauCeti.DynkinType.E8 => True
      | TauCeti.DynkinType.F4 => True
      | TauCeti.DynkinType.G2 => True) := by
  refine ⟨?_, (exercise_12_6 R).2 hirr⟩
  have hneg_aut : negEquiv E ∈ R.autGroup := R.neg_one_mem_autGroup
  have hiff_quot : negEquiv E ∈ R.weylGroup ↔
      (QuotientGroup.mk ⟨negEquiv E, hneg_aut⟩ :
        R.autGroup ⧸ R.weylGroup.subgroupOf R.autGroup) = 1 :=
    (QuotientGroup.eq_one_iff (N := R.weylGroup.subgroupOf R.autGroup) ⟨negEquiv E, hneg_aut⟩).symm
  rw [hiff_quot]
  have hinj := R.exercise_13_5_injective_repaired hirr
  have hiff_phi : (QuotientGroup.mk ⟨negEquiv E, hneg_aut⟩ :
      R.autGroup ⧸ R.weylGroup.subgroupOf R.autGroup) = 1 ↔
      R.autQuotToFundamentalGroupAut (QuotientGroup.mk ⟨negEquiv E, hneg_aut⟩) = 1 :=
    ⟨fun h => by rw [h, map_one], fun h => hinj (h.trans (map_one _).symm)⟩
  rw [hiff_phi]
  constructor
  · intro h1 lam hlam
    have happ := AddEquiv.congr_fun (congrArg Multiplicative.toAdd h1) (QuotientAddGroup.mk ⟨lam, hlam⟩)
    change (QuotientAddGroup.mk ⟨-lam, R.weightLattice.neg_mem hlam⟩ : R.fundamentalGroup) =
      QuotientAddGroup.mk ⟨lam, hlam⟩ at happ
    rw [QuotientAddGroup.eq] at happ
    change -(-lam) + lam ∈ R.rootLattice at happ
    rwa [neg_neg, ← two_zsmul] at happ
  · intro h2
    apply Multiplicative.toAdd.injective
    ext q
    refine QuotientAddGroup.induction_on q fun ⟨lam, hlam⟩ => ?_
    change (QuotientAddGroup.mk ⟨-lam, R.weightLattice.neg_mem hlam⟩ : R.fundamentalGroup) =
      QuotientAddGroup.mk ⟨lam, hlam⟩
    rw [QuotientAddGroup.eq]
    change -(-lam) + lam ∈ R.rootLattice
    rw [neg_neg, ← two_zsmul]
    exact h2 lam hlam

end Exercise13_5

/-! ## Exercise 13.6: Dominant Roots of Irreducible `Φ` (p. 72) -/

section Exercise13_6

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Exercise 13.6 (Humphreys §13, p. 72)**:
When `Φ` is irreducible with base `Δ`, the roots in `Φ` which are dominant weights are precisely:
- the unique highest (long) root `β` of Lemma 10.4A, when all roots have the same length;
- `{β_L, β_S}` (the unique highest long root and unique highest short root of Exercise 10.11),
  when two root lengths occur. -/
theorem HumphreysRootSystem.exercise_13_6 (R : HumphreysRootSystem E) (hirr : R.IsIrreducible)
    {Δ : Set E} (hΔ : R.IsBase Δ) :
    -- 1. Single length case: the unique dominant root is the highest root `β` of Lemma 10.4A
    ((∀ α ∈ R.Φ, ∀ γ ∈ R.Φ, ‖α‖ = ‖γ‖) →
      ∃! β : E, β ∈ R.Φ ∧ R.IsDominantWeight Δ β ∧ ∀ γ ∈ R.Φ, R.rootOrder Δ γ β) ∧
    -- 2. Two lengths case: the dominant roots are precisely `{β_L, β_S}` (highest long & short)
    ((∃ α ∈ R.Φ, ∃ γ ∈ R.Φ, ‖α‖ ≠ ‖γ‖) →
      ∃ βL βS : E, βL ≠ βS ∧
        (βL ∈ R.Φ ∧ (∀ γ ∈ R.Φ, ‖γ‖ ≤ ‖βL‖) ∧ ∀ γ ∈ R.Φ, R.rootOrder Δ γ βL) ∧
        (βS ∈ R.Φ ∧ (∀ γ ∈ R.Φ, ‖βS‖ ≤ ‖γ‖) ∧
          ∀ γ ∈ R.Φ, ‖γ‖ = ‖βS‖ → R.rootOrder Δ γ βS) ∧
        {α : E | α ∈ R.Φ ∧ R.IsDominantWeight Δ α} = {βL, βS}) := by
  have : Finite Δ := (R.finite.subset hΔ.1).to_subtype
  haveI : Fintype Δ := Fintype.ofFinite Δ
  have h10_4A := R.lemma_10_4A hirr hΔ
  obtain ⟨βL, ⟨hβLΦ, hβL_max, _, hβL_dom, _, _⟩, hβL_uniq⟩ := h10_4A
  have hβL_long : ∀ γ ∈ R.Φ, ‖γ‖ ≤ ‖βL‖ := R.lemma_10_4D hirr hΔ hβLΦ hβL_max
  constructor
  · intro hsame
    refine ⟨βL, ⟨hβLΦ, ⟨R.subset_weightLattice hβLΦ, hβL_dom⟩, hβL_max⟩, ?_⟩
    rintro α ⟨hαΦ, hαdom, _⟩
    obtain ⟨_, _, huniq⟩ := R.existsUnique_dominant_root_of_norm hirr hΔ hβLΦ
    exact (huniq α ⟨hαΦ, hsame α hαΦ βL hβLΦ, hαdom.2⟩).trans
      (huniq βL ⟨hβLΦ, rfl, hβL_dom⟩).symm
  · rintro ⟨a, ha, b, hb, hab⟩
    -- Pick a short root `s` with `‖s‖ < ‖βL‖`:
    have hex_short : ∃ s ∈ R.Φ, ‖s‖ < ‖βL‖ := by
      by_cases h1 : ‖a‖ = ‖βL‖
      · exact ⟨b, hb, lt_of_le_of_ne (hβL_long b hb) (fun h => hab (h1.trans h.symm))⟩
      · exact ⟨a, ha, lt_of_le_of_ne (hβL_long a ha) h1⟩
    obtain ⟨s, hsΦ, hs_lt⟩ := hex_short
    obtain ⟨βS, ⟨hβSΦ, hβS_norm, hβS_dom⟩, hβS_uniq⟩ := R.existsUnique_dominant_root_of_norm hirr hΔ hsΦ
    -- Every root in `Φ` has norm either `‖βS‖` or `‖βL‖` (since `|(‖·‖ '' Φ)| ≤ 2`, Lemma 10.4C)!
    have htwo : ∀ γ ∈ R.Φ, ‖γ‖ = ‖βS‖ ∨ ‖γ‖ = ‖βL‖ := by
      have hcard := (R.lemma_10_4C hirr).1
      have hsub : ({‖βS‖, ‖βL‖} : Set ℝ) ⊆ (fun α => ‖α‖) '' R.Φ := by
        rintro _ (rfl | rfl); exact ⟨βS, hβSΦ, rfl⟩; exact ⟨βL, hβLΦ, rfl⟩
      have hne_norm : ‖βS‖ ≠ ‖βL‖ := by rw [hβS_norm]; exact hs_lt.ne
      have hcard2 : ({‖βS‖, ‖βL‖} : Set ℝ).ncard = 2 := Set.ncard_pair hne_norm
      have heq : ({‖βS‖, ‖βL‖} : Set ℝ) = (fun α => ‖α‖) '' R.Φ :=
        Set.eq_of_subset_of_ncard_le hsub (by rw [hcard2]; exact hcard) (R.finite.image _)
      intro γ hγ
      have : ‖γ‖ ∈ ({‖βS‖, ‖βL‖} : Set ℝ) := heq ▸ ⟨γ, hγ, rfl⟩
      exact this
    have hβS_short : ∀ γ ∈ R.Φ, ‖βS‖ ≤ ‖γ‖ := fun γ hγ => by
      rcases htwo γ hγ with h | h
      · exact h.ge
      · rw [h, hβS_norm]; exact hs_lt.le
    have hβS_max : ∀ γ ∈ R.Φ, ‖γ‖ = ‖βS‖ → R.rootOrder Δ γ βS := fun γ hγ hgn =>
      R.dominant_root_ge_of_norm_eq hirr hΔ hβSΦ hβS_dom hγ hgn
    have hne : βL ≠ βS := fun h => by rw [h, hβS_norm] at hs_lt; exact lt_irrefl _ hs_lt
    refine ⟨βL, βS, hne, ⟨hβLΦ, hβL_long, hβL_max⟩, ⟨hβSΦ, hβS_short, hβS_max⟩, ?_⟩
    ext α
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hαΦ, hαdom⟩
      rcases htwo α hαΦ with h | h
      · right; exact hβS_uniq α ⟨hαΦ, h.trans hβS_norm, hαdom.2⟩
      · left
        obtain ⟨_, _, hL_uniq⟩ := R.existsUnique_dominant_root_of_norm hirr hΔ hβLΦ
        exact (hL_uniq α ⟨hαΦ, h, hαdom.2⟩).trans (hL_uniq βL ⟨hβLΦ, rfl, hβL_dom⟩).symm
    · rintro (rfl | rfl)
      · exact ⟨hβLΦ, R.subset_weightLattice hβLΦ, hβL_dom⟩
      · exact ⟨hβSΦ, R.subset_weightLattice hβSΦ, hβS_dom⟩

end Exercise13_6

/-! ## Exercise 13.7: Obtuse Basis Implies Acute Dual Basis (p. 72) -/

section Exercise13_7

/-- **Exercise 13.7 (Humphreys §13, p. 72)**:
If `ε : Fin ℓ → E` is an *obtuse* basis of a Euclidean space `E` (`(ε_i, ε_j) ≤ 0` for `i ≠ j`),
then its dual basis `ε* : Fin ℓ → E` (`(ε*_i, ε_j) = δ_{ij}`) is *acute* (`(ε*_i, ε*_j) ≥ 0` for
all `i, j`, in particular for `i ≠ j`). -/
theorem exercise_13_7 :
    ∀ (ℓ : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (b : Module.Basis (Fin ℓ) ℝ E) (bDual : Fin ℓ → E),
      (∀ i j : Fin ℓ, i ≠ j → ⟪b i, b j⟫ ≤ 0) →
      (∀ i j : Fin ℓ, ⟪bDual i, b j⟫ = if i = j then 1 else 0) →
      ∀ i j : Fin ℓ, 0 ≤ ⟪bDual i, bDual j⟫ := by
  intro ℓ
  induction ℓ with
  | zero => intro _ _ _ _ _ _ _ _ i; exact Fin.elim0 i
  | succ m ih =>
    intro E _ _ _ b bDual hobt hdual i j
    by_cases hij : i = j
    · subst hij; exact real_inner_self_nonneg
    · -- Now `i ≠ j`, so `m + 1 ≥ 2`. Split `m = 1` (base case `ℓ = 2`) vs `m ≥ 2` (`ℓ ≥ 3`)!
      by_cases hm1 : m = 1
      · -- Base case `ℓ = 2`: direct 2×2 Gram matrix inversion!
        subst hm1
        have hb0_ne : b 0 ≠ 0 := b.ne_zero 0
        have hb1_ne : b 1 ≠ 0 := b.ne_zero 1
        have hli : ¬ ∃ c : ℝ, b 0 = c • b 1 := by
          rintro ⟨c, hc⟩
          have h0 : (1 : ℝ) • b 0 + (-c) • b 1 = 0 := by rw [hc]; module
          have h := Fintype.linearIndependent_iff.mp b.linearIndependent ![1, -c]
            (by simpa [Fin.sum_univ_two] using h0) 0
          norm_num at h
        have hD_pos : 0 < ⟪b 0, b 0⟫ * ⟪b 1, b 1⟫ - ⟪b 0, b 1⟫ ^ 2 := by
          have hnz : b 0 - (⟪b 0, b 1⟫ / ⟪b 1, b 1⟫) • b 1 ≠ 0 := fun h =>
            hli ⟨_, sub_eq_zero.mp h⟩
          have hpos := real_inner_self_pos.mpr hnz
          have hb1p : 0 < ⟪b 1, b 1⟫ := real_inner_self_pos.mpr hb1_ne
          rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
            real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
            real_inner_comm (b 0) (b 1)] at hpos
          have hmul := mul_pos hb1p hpos
          have hb10 : ⟪b 1, b 1⟫ ≠ 0 := hb1p.ne'
          have hsimp : ⟪b 1, b 1⟫ * (⟪b 0, b 0⟫ - ⟪b 0, b 1⟫ / ⟪b 1, b 1⟫ * ⟪b 0, b 1⟫ -
              (⟪b 0, b 1⟫ / ⟪b 1, b 1⟫ * ⟪b 0, b 1⟫ -
                ⟪b 0, b 1⟫ / ⟪b 1, b 1⟫ * (⟪b 0, b 1⟫ / ⟪b 1, b 1⟫ * ⟪b 1, b 1⟫))) =
              ⟪b 0, b 0⟫ * ⟪b 1, b 1⟫ - ⟪b 0, b 1⟫ ^ 2 := by field_simp [hb10]; ring
          linarith
        -- Expand `bDual 0 = c0 • b 0 + c1 • b 1`, then `⟪bDual 0, bDual 1⟫ = c1 = -⟪b 0, b 1⟫ / D ≥ 0`!
        let c0 := b.repr (bDual 0) 0
        let c1 := b.repr (bDual 0) 1
        have hdecomp : bDual 0 = c0 • b 0 + c1 • b 1 := by
          have := (b.sum_repr (bDual 0)).symm
          rwa [Fin.sum_univ_two] at this
        have heq0 : c0 * ⟪b 0, b 0⟫ + c1 * ⟪b 1, b 0⟫ = 1 := by
          have := hdual 0 0; rw [if_pos rfl, hdecomp, inner_add_left, real_inner_smul_left,
            real_inner_smul_left] at this; exact this
        have heq1 : c0 * ⟪b 0, b 1⟫ + c1 * ⟪b 1, b 1⟫ = 0 := by
          have := hdual 0 1; rw [if_neg (by decide : (0 : Fin 2) ≠ 1), hdecomp, inner_add_left,
            real_inner_smul_left, real_inner_smul_left] at this; exact this
        rw [real_inner_comm (b 0) (b 1)] at heq0
        have hc1_eq : c1 * (⟪b 0, b 0⟫ * ⟪b 1, b 1⟫ - ⟪b 0, b 1⟫ ^ 2) = -⟪b 0, b 1⟫ := by
          calc c1 * (⟪b 0, b 0⟫ * ⟪b 1, b 1⟫ - ⟪b 0, b 1⟫ ^ 2)
              = ⟪b 0, b 0⟫ * (c0 * ⟪b 0, b 1⟫ + c1 * ⟪b 1, b 1⟫) -
                ⟪b 0, b 1⟫ * (c0 * ⟪b 0, b 0⟫ + c1 * ⟪b 0, b 1⟫) := by ring
            _ = ⟪b 0, b 0⟫ * 0 - ⟪b 0, b 1⟫ * 1 := by rw [heq1, heq0]
            _ = -⟪b 0, b 1⟫ := by ring
        have hinner01 : ⟪bDual 0, bDual 1⟫ = c1 := by
          rw [hdecomp, inner_add_left, real_inner_smul_left, real_inner_smul_left,
            real_inner_comm (bDual 1) (b 0), real_inner_comm (bDual 1) (b 1),
            hdual 1 0, hdual 1 1]
          simp
        have hnn01 : 0 ≤ ⟪bDual 0, bDual 1⟫ := by
          rw [hinner01]
          have hle : ⟪b 0, b 1⟫ ≤ 0 := hobt 0 1 (by decide)
          nlinarith
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact hnn01
        · rw [real_inner_comm]; exact hnn01
        · exact absurd rfl hij
      · -- Inductive step `m ≥ 2` (`ℓ = m + 1 ≥ 3`): pick `k ∉ {i, j}` and orthogonally project onto `{b k}ᗮ`!
        have hm2 : 2 ≤ m := by have := i.2; have := j.2; have : i.1 ≠ j.1 := fun h => hij (Fin.ext h); omega
        -- Pick `k : Fin (m + 1)` distinct from `i` and `j`:
        have hex_k : ∃ k : Fin (m + 1), k ≠ i ∧ k ≠ j := by
          have hcard : ({i, j} : Finset (Fin (m + 1))).card ≤ 2 := Finset.card_le_two
          have hlt : ({i, j} : Finset (Fin (m + 1))).card < (Finset.univ : Finset (Fin (m + 1))).card := by
            rw [Finset.card_univ, Fintype.card_fin]; omega
          obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          exact ⟨k, hk.1, hk.2⟩
        obtain ⟨k, hki, hkj⟩ := hex_k
        let E' : Submodule ℝ E := (Submodule.span ℝ {b k})ᗮ
        have hbk_pos : 0 < ⟪b k, b k⟫ := real_inner_self_pos.mpr (b.ne_zero k)
        let π : E →ₗ[ℝ] E' :=
          { toFun := fun x => ⟨x - (⟪x, b k⟫ / ⟪b k, b k⟫) • b k, by
              rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
              rw [inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hbk_pos.ne', sub_self]⟩
            map_add' := fun x y => Subtype.ext (by
              simp only [Submodule.coe_add, inner_add_left, add_div, add_smul]; abel)
            map_smul' := fun r x => Subtype.ext (by
              simp only [RingHom.id_apply, SetLike.val_smul, real_inner_smul_left, mul_div_assoc,
                smul_sub, smul_smul]) }
        -- Reindex `{a : Fin (m + 1) | a ≠ k}` by `k.succAbove : Fin m ↪ Fin (m + 1)`!
        let f : Fin m → E' := fun a => π (b (k.succAbove a))
        have hf_li : LinearIndependent ℝ f := by
          rw [Fintype.linearIndependent_iff]
          intro c hc a
          have hval : (∑ t : Fin m, c t • (f t).1) = 0 := by
            have := congrArg Subtype.val hc; simpa using this
          have hsum_eq : ∑ x : Fin (m + 1),
              (if x = k then -(∑ t : Fin m, c t * (⟪b (k.succAbove t), b k⟫ / ⟪b k, b k⟫))
               else ∑ t : Fin m, if k.succAbove t = x then c t else 0) • b x = 0 := by
            simp_rw [ite_smul]
            rw [Finset.sum_ite, Finset.filter_eq' _ k, if_pos (Finset.mem_univ k), Finset.sum_singleton]
            have hrest : ∑ x ∈ Finset.univ.filter (fun x : Fin (m + 1) => x ≠ k),
                (∑ t : Fin m, if k.succAbove t = x then c t else 0) • b x =
                ∑ t : Fin m, c t • b (k.succAbove t) := by
              trans ∑ t : Fin m, ∑ x ∈ Finset.univ.filter (fun x : Fin (m + 1) => x ≠ k),
                  (if k.succAbove t = x then c t else 0) • b x
              · simp_rw [Finset.sum_smul]; rw [Finset.sum_comm]
              · refine Finset.sum_congr rfl fun t _ => ?_
                rw [Finset.sum_eq_single (k.succAbove t)]
                · simp
                · intro x _ hne; simp [hne.symm]
                · intro hnot
                  exfalso; apply hnot
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succAbove_ne k t⟩
            rw [hrest]
            calc -(∑ t : Fin m, c t * (⟪b (k.succAbove t), b k⟫ / ⟪b k, b k⟫)) • b k +
                  ∑ t : Fin m, c t • b (k.succAbove t)
                = ∑ t : Fin m, c t • (b (k.succAbove t) - (⟪b (k.succAbove t), b k⟫ / ⟪b k, b k⟫) • b k) := by
                  simp_rw [smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul]; module
              _ = ∑ t : Fin m, c t • (f t).1 := rfl
              _ = 0 := hval
          have hcoeff := Fintype.linearIndependent_iff.mp b.linearIndependent _ hsum_eq (k.succAbove a)
          rw [if_neg (Fin.succAbove_ne k a)] at hcoeff
          have hsingle : (∑ t : Fin m, if k.succAbove t = k.succAbove a then c t else 0) = c a := by
            rw [Finset.sum_eq_single a]
            · simp
            · intro t _ hta; rw [if_neg (fun h => hta (Fin.succAbove_right_injective h))]
            · intro h; exact absurd (Finset.mem_univ a) h
          rwa [hsingle] at hcoeff
        have hf_span : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
          intro y _
          have hy_orth : ⟪y.1, b k⟫ = 0 :=
            (Submodule.mem_orthogonal_singleton_iff_inner_left).mp y.2
          have hy_eq : π y.1 = y := Subtype.ext (by simp [π, hy_orth])
          rw [← hy_eq, ← b.sum_repr y.1, map_sum]
          refine Submodule.sum_mem _ fun x _ => ?_
          rw [map_smul]
          by_cases hxk : x = k
          · rw [hxk]
            have hπk : π (b k) = 0 := Subtype.ext (by
              change b k - (⟪b k, b k⟫ / ⟪b k, b k⟫) • b k = 0
              rw [div_self hbk_pos.ne', one_smul, sub_self])
            rw [hπk, smul_zero]; exact Submodule.zero_mem _
          · obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hxk
            rw [← ha]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
        let b' : Module.Basis (Fin m) ℝ E' := Module.Basis.mk hf_li hf_span
        have hb'_apply : ∀ a : Fin m, b' a = f a := fun a => congrFun (Module.Basis.coe_mk hf_li hf_span) a
        let bDual' : Fin m → E' := fun a =>
          ⟨bDual (k.succAbove a),
            (Submodule.mem_orthogonal_singleton_iff_inner_left).mpr (by
              rw [hdual, if_neg (Fin.succAbove_ne k a)])⟩
        have hobt' : ∀ a₁ a₂ : Fin m, a₁ ≠ a₂ → ⟪b' a₁, b' a₂⟫ ≤ 0 := by
          intro a₁ a₂ hne
          rw [hb'_apply a₁, hb'_apply a₂]
          change ⟪(π (b (k.succAbove a₁))).1, (π (b (k.succAbove a₂))).1⟫ ≤ 0
          simp only [π, LinearMap.coe_mk, AddHom.coe_mk]
          have hcalc : ⟪b (k.succAbove a₁) - (⟪b (k.succAbove a₁), b k⟫ / ⟪b k, b k⟫) • b k,
              b (k.succAbove a₂) - (⟪b (k.succAbove a₂), b k⟫ / ⟪b k, b k⟫) • b k⟫ =
              ⟪b (k.succAbove a₁), b (k.succAbove a₂)⟫ -
                ⟪b (k.succAbove a₁), b k⟫ * ⟪b (k.succAbove a₂), b k⟫ / ⟪b k, b k⟫ := by
            rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
              real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
              real_inner_comm (b (k.succAbove a₂)) (b k)]
            have hbk0 : ⟪b k, b k⟫ ≠ 0 := hbk_pos.ne'
            field_simp [hbk0]; ring
          rw [hcalc]
          have h12 : ⟪b (k.succAbove a₁), b (k.succAbove a₂)⟫ ≤ 0 :=
            hobt _ _ (fun h => hne (Fin.succAbove_right_injective h))
          have h1k : ⟪b (k.succAbove a₁), b k⟫ ≤ 0 := hobt _ _ (Fin.succAbove_ne k a₁)
          have h2k : ⟪b (k.succAbove a₂), b k⟫ ≤ 0 := hobt _ _ (Fin.succAbove_ne k a₂)
          have hprod : 0 ≤ ⟪b (k.succAbove a₁), b k⟫ * ⟪b (k.succAbove a₂), b k⟫ / ⟪b k, b k⟫ :=
            div_nonneg (mul_nonneg_of_nonpos_of_nonpos h1k h2k) hbk_pos.le
          linarith
        have hdual' : ∀ a₁ a₂ : Fin m, ⟪bDual' a₁, b' a₂⟫ = if a₁ = a₂ then 1 else 0 := by
          intro a₁ a₂
          rw [hb'_apply a₂]
          change ⟪bDual (k.succAbove a₁), (π (b (k.succAbove a₂))).1⟫ = _
          simp only [π, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_right, real_inner_smul_right,
            hdual (k.succAbove a₁) k, if_neg (Fin.succAbove_ne k a₁), mul_zero, sub_zero,
            hdual (k.succAbove a₁) (k.succAbove a₂)]
          by_cases h : a₁ = a₂
          · subst h; simp
          · simp [h, fun he => h (Fin.succAbove_right_injective he)]
        obtain ⟨ai, hai⟩ := Fin.exists_succAbove_eq hki.symm
        obtain ⟨aj, haj⟩ := Fin.exists_succAbove_eq hkj.symm
        have hres := ih b' bDual' hobt' hdual' ai aj
        change 0 ≤ ⟪bDual (k.succAbove ai), bDual (k.succAbove aj)⟫ at hres
        rwa [hai, haj] at hres

end Exercise13_7

/-! ## Exercise 13.8: Fundamental Weights as Positive Rational Combinations of Simple Roots (p. 72) -/

section Exercise13_8

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Helper (valid for ALL `Φ`, reducible or irreducible): every fundamental dominant weight `λ_α`
has nonnegative rational simple-root coordinates `q_{αβ} ≥ 0` (by `Ex. 13.7` + Lagrange's theorem
on the finite group `Λ / Λ_r`). -/
lemma HumphreysRootSystem.fundamentalWeight_nonneg_rat_coords (R : HumphreysRootSystem E)
    {Δ : Set E} (hΔ : R.IsBase Δ) [Fintype Δ] (α : Δ) :
    ∀ β : Δ, 0 ≤ (R.baseBasis hΔ).repr (R.fundamentalWeight hΔ α) β ∧
      ∃ q : ℚ, (R.baseBasis hΔ).repr (R.fundamentalWeight hΔ α) β = (q : ℝ) := by
  let ord : Fin (Fintype.card Δ) ≃ Δ := (Fintype.equivFin Δ).symm
  let bCor : Module.Basis (Fin (Fintype.card Δ)) ℝ E := (R.corootBasis hΔ).reindex ord.symm
  have hbCor_apply : ∀ i : Fin (Fintype.card Δ), bCor i = corootVec (ord i).1 := fun i => by
    simp only [bCor, Module.Basis.coe_reindex, Equiv.symm_symm, Function.comp_apply]
    exact R.corootBasis_apply hΔ (ord i)
  have hobt : ∀ i j : Fin (Fintype.card Δ), i ≠ j → ⟪bCor i, bCor j⟫ ≤ 0 := by
    intro i j hij
    have hne : (ord i).1 ≠ (ord j).1 := fun h => hij (ord.injective (Subtype.ext h))
    have hinner : ⟪(ord i).1, (ord j).1⟫ ≤ 0 := (R.lemma_10_1 hΔ (ord i).2 (ord j).2 hne).1
    rw [hbCor_apply i, hbCor_apply j, corootVec, corootVec, real_inner_smul_left, real_inner_smul_right]
    have hp1 : 0 < 2 / ⟪(ord i).1, (ord i).1⟫ :=
      div_pos two_pos (real_inner_self_pos.mpr (R.ne_zero (hΔ.1 (ord i).2)))
    have hp2 : 0 < 2 / ⟪(ord j).1, (ord j).1⟫ :=
      div_pos two_pos (real_inner_self_pos.mpr (R.ne_zero (hΔ.1 (ord j).2)))
    exact mul_nonpos_of_nonneg_of_nonpos hp1.le (mul_nonpos_of_nonneg_of_nonpos hp2.le hinner)
  have hdual : ∀ i j : Fin (Fintype.card Δ),
      ⟪R.fundamentalWeight hΔ (ord i), bCor j⟫ = if i = j then 1 else 0 := by
    intro i j
    rw [hbCor_apply j, R.inner_fundamentalWeight_corootVec hΔ (ord i) (ord j)]
    by_cases h : i = j
    · subst h; simp
    · simp [h, fun he => h (ord.injective he)]
  have hacute := exercise_13_7 (Fintype.card Δ) bCor (fun i => R.fundamentalWeight hΔ (ord i)) hobt hdual
  -- Take inner product of `λ_α = ∑ γ, c_γ • γ` with `λ_β` to identify `c_β = 2 ⟪λ_α, λ_β⟫ / ⟪β, β⟫ ≥ 0`!
  intro β
  have hcoord : (R.baseBasis hΔ).repr (R.fundamentalWeight hΔ α) β =
      2 * ⟪R.fundamentalWeight hΔ α, R.fundamentalWeight hΔ β⟫ / ⟪β.1, β.1⟫ := by
    have hdecomp : R.fundamentalWeight hΔ α =
        ∑ γ : Δ, ((R.baseBasis hΔ).repr (R.fundamentalWeight hΔ α) γ) • γ.1 := by
      simpa [R.baseBasis_apply hΔ] using ((R.baseBasis hΔ).sum_repr (R.fundamentalWeight hΔ α)).symm
    have h1 : ⟪R.fundamentalWeight hΔ α, R.fundamentalWeight hΔ β⟫ =
        ((R.baseBasis hΔ).repr (R.fundamentalWeight hΔ α) β) * (⟪β.1, β.1⟫ / 2) := by
      conv_lhs => rw [hdecomp]
      rw [sum_inner]
      trans ∑ γ : Δ, if γ = β then ((R.baseBasis hΔ).repr (R.fundamentalWeight hΔ α) γ) * (⟪β.1, β.1⟫ / 2) else 0
      · refine Finset.sum_congr rfl fun γ _ => ?_
        rw [real_inner_smul_left, real_inner_comm, R.inner_fundamentalWeight_simple hΔ β γ]
        by_cases h : γ = β
        · subst h; simp
        · simp [h, Ne.symm h]
      · simp
    have hβpos : ⟪β.1, β.1⟫ ≠ 0 := (real_inner_self_pos.mpr (R.ne_zero (hΔ.1 β.2))).ne'
    rw [h1]; field_simp [hβpos]
  have hnn : 0 ≤ (R.baseBasis hΔ).repr (R.fundamentalWeight hΔ α) β := by
    rw [hcoord]
    have hinner_nn : 0 ≤ ⟪R.fundamentalWeight hΔ α, R.fundamentalWeight hΔ β⟫ := by
      have := hacute (ord.symm α) (ord.symm β)
      rwa [ord.apply_symm_apply, ord.apply_symm_apply] at this
    exact div_nonneg (by linarith) (real_inner_self_pos.mpr (R.ne_zero (hΔ.1 β.2))).le
  -- Rationality via Lagrange's theorem on the finite group `Λ / Λ_r`: `d • λ_α ∈ Λ_r`!
  have hrat : ∃ q : ℚ, (R.baseBasis hΔ).repr (R.fundamentalWeight hΔ α) β = (q : ℝ) := by
    haveI : Finite R.fundamentalGroup := R.finite_fundamentalGroup
    haveI : Fintype R.fundamentalGroup := Fintype.ofFinite R.fundamentalGroup
    let d : ℕ := Fintype.card R.fundamentalGroup
    have hd_pos : 0 < d := Fintype.card_pos
    have hd_mem : d • R.fundamentalWeight hΔ α ∈ R.rootLattice := by
      have hq : d • (QuotientAddGroup.mk ⟨R.fundamentalWeight hΔ α,
          R.fundamentalWeight_mem_weightLattice hΔ α⟩ : R.fundamentalGroup) = 0 :=
        card_nsmul_eq_zero
      rw [← QuotientAddGroup.mk_nsmul] at hq
      exact (QuotientAddGroup.eq_zero_iff (d • (⟨R.fundamentalWeight hΔ α,
        R.fundamentalWeight_mem_weightLattice hΔ α⟩ : R.weightLattice))).mp hq
    -- Every element of `R.rootLattice` has integer `baseBasis`-coordinates!
    have hint : ∀ x ∈ R.rootLattice, ∃ m : ℤ, (R.baseBasis hΔ).repr x β = m := by
      intro x hx
      rw [R.rootLattice_eq_closure_base hΔ] at hx
      refine AddSubgroup.closure_induction ?_ ⟨0, by simp⟩
        (fun a b _ _ ⟨ma, hma⟩ ⟨mb, hmb⟩ => ⟨ma + mb, by rw [map_add, Finsupp.add_apply, hma, hmb]; push_cast; rfl⟩)
        (fun a _ ⟨ma, hma⟩ => ⟨-ma, by rw [map_neg, Finsupp.neg_apply, hma]; push_cast; rfl⟩) hx
      intro γ hγ
      rw [show γ = R.baseBasis hΔ ⟨γ, hγ⟩ from (R.baseBasis_apply hΔ ⟨γ, hγ⟩).symm,
        Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
    obtain ⟨m, hm⟩ := hint _ hd_mem
    rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul, Finsupp.smul_apply, smul_eq_mul] at hm
    refine ⟨(m : ℚ) / (d : ℚ), ?_⟩
    push_cast
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    exact (eq_div_iff hdR).mpr (by linarith)
  exact ⟨hnn, hrat⟩

/-- **Exercise 13.8 (Humphreys §13, p. 72)**:
If `Φ` is irreducible with base `Δ`, then every fundamental dominant weight `λ_α` (`α ∈ Δ`)
expands as `λ_α = ∑_{β ∈ Δ} q_{αβ} • β` where every coefficient `q_{αβ}` is a **strictly positive
rational number** (proved directly from Exercise 13.7 and connectedness, without using Table 1). -/
theorem HumphreysRootSystem.exercise_13_8 (R : HumphreysRootSystem E) (hirr : R.IsIrreducible)
    {Δ : Set E} (hΔ : R.IsBase Δ) [Fintype Δ] (α : Δ) :
    ∃ q : Δ → ℚ, (∀ β : Δ, 0 < q β) ∧ R.fundamentalWeight hΔ α = ∑ β : Δ, (q β : ℝ) • β.1 := by
  have hnn_rat := R.fundamentalWeight_nonneg_rat_coords hΔ α
  choose q hq using fun β : Δ => (hnn_rat β).2
  have hexp : R.fundamentalWeight hΔ α = ∑ β : Δ, (q β : ℝ) • β.1 := by
    have := ((R.baseBasis hΔ).sum_repr (R.fundamentalWeight hΔ α)).symm
    simpa [R.baseBasis_apply hΔ, hq] using this
  have hq_nn : ∀ β : Δ, 0 ≤ q β := fun β => by
    have : (0 : ℝ) ≤ (q β : ℝ) := hq β ▸ (hnn_rat β).1
    exact_mod_cast this
  -- `q α > 0` from `⟪λ_α, λ_α⟫ > 0`:
  have hq_self : 0 < q α := by
    have hw_ne : R.fundamentalWeight hΔ α ≠ 0 := by
      intro h0
      have := R.cartanBracket_fundamentalWeight hΔ α α
      rw [h0, cartanBracket, inner_zero_left, mul_zero, zero_div, if_pos rfl] at this
      norm_num at this
    have hpos : 0 < ⟪R.fundamentalWeight hΔ α, R.fundamentalWeight hΔ α⟫ :=
      real_inner_self_pos.mpr hw_ne
    have hinner : ⟪R.fundamentalWeight hΔ α, R.fundamentalWeight hΔ α⟫ =
        (q α : ℝ) * (⟪α.1, α.1⟫ / 2) := by
      conv_lhs => lhs; rw [hexp]
      rw [sum_inner]
      trans ∑ β : Δ, if β = α then (q β : ℝ) * (⟪α.1, α.1⟫ / 2) else 0
      · refine Finset.sum_congr rfl fun β _ => ?_
        rw [real_inner_smul_left, real_inner_comm, R.inner_fundamentalWeight_simple hΔ α β]
        by_cases h : β = α
        · subst h; simp
        · simp [h, Ne.symm h]
      · simp
    have hαpos : 0 < ⟪α.1, α.1⟫ := real_inner_self_pos.mpr (R.ne_zero (hΔ.1 α.2))
    have hqR : (0 : ℝ) < (q α : ℝ) := by nlinarith
    exact_mod_cast hqR
  -- Propagation step: `q β > 0 ∧ Adj β γ → q γ > 0`:
  have hstep : ∀ {β γ : Δ}, 0 < q β → (R.coxeterGraph hΔ).Adj β γ → 0 < q γ := by
    intro β γ hqβ hadj
    have hne : β ≠ γ := hadj.1
    have hlt : ⟪β.1, γ.1⟫ < 0 :=
      lt_of_le_of_ne (R.lemma_10_1 hΔ β.2 γ.2 (fun h => hne (Subtype.ext h))).1 hadj.2
    have hdom : 0 ≤ ⟪R.fundamentalWeight hΔ α, γ.1⟫ := (R.fundamentalWeight_isDominantWeight hΔ α).2 γ.1 γ.2
    rw [hexp, sum_inner, ← Finset.add_sum_erase _ _ (Finset.mem_univ γ)] at hdom
    have hrest_neg : ∑ δ ∈ Finset.univ.erase γ, ⟪(q δ : ℝ) • δ.1, γ.1⟫ < 0 := by
      have hterm_np : ∀ δ ∈ Finset.univ.erase γ, ⟪(q δ : ℝ) • δ.1, γ.1⟫ ≤ 0 := fun δ hδ => by
        rw [real_inner_smul_left]
        have hne' : δ.1 ≠ γ.1 := fun h => Finset.ne_of_mem_erase hδ (Subtype.ext h)
        exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hq_nn δ) (R.lemma_10_1 hΔ δ.2 γ.2 hne').1
      have hβ_mem : β ∈ Finset.univ.erase γ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ β⟩
      have hβ_neg : ⟪(q β : ℝ) • β.1, γ.1⟫ < 0 := by
        rw [real_inner_smul_left]
        exact mul_neg_of_pos_of_neg (by exact_mod_cast hqβ) hlt
      calc ∑ δ ∈ Finset.univ.erase γ, ⟪(q δ : ℝ) • δ.1, γ.1⟫
          = ⟪(q β : ℝ) • β.1, γ.1⟫ +
              ∑ δ ∈ (Finset.univ.erase γ).erase β, ⟪(q δ : ℝ) • δ.1, γ.1⟫ :=
            (Finset.add_sum_erase _ _ hβ_mem).symm
        _ ≤ ⟪(q β : ℝ) • β.1, γ.1⟫ + 0 :=
            add_le_add le_rfl (Finset.sum_nonpos fun δ hδ => hterm_np δ (Finset.mem_of_mem_erase hδ))
        _ < 0 := by linarith
    rw [real_inner_smul_left] at hdom
    have hγpos : 0 < ⟪γ.1, γ.1⟫ := real_inner_self_pos.mpr (R.ne_zero (hΔ.1 γ.2))
    have hqγR : (0 : ℝ) < (q γ : ℝ) := by nlinarith
    exact_mod_cast hqγR
  -- Propagate along a walk from `α` to any `β` in the connected Coxeter graph!
  have hconn := (R.isIrreducible_iff_coxeterGraph_connected hΔ).mp hirr
  refine ⟨q, fun β => ?_, hexp⟩
  obtain ⟨w⟩ := hconn.preconnected α β
  have hwalk : ∀ {u v : Δ}, (R.coxeterGraph hΔ).Walk u v → 0 < q u → 0 < q v := by
    intro u v p
    induction p with
    | nil => exact id
    | cons hadj _ ih => intro hu; exact ih (hstep hu hadj)
  exact hwalk w hq_self

end Exercise13_8

/-! ## Exercise 13.9: Shifted Weyl Action `σ(λ + δ) - δ` (p. 72) -/

section Exercise13_9

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Exercise 13.9 (Humphreys §13, p. 72)**:
If `λ ∈ Λ⁺` is dominant and `σ ∈ W`, then `σ(λ + δ) - δ ∈ Λ⁺` if and only if `σ = 1`. -/
theorem HumphreysRootSystem.exercise_13_9 (R : HumphreysRootSystem E) {Δ : Set E} (hΔ : R.IsBase Δ)
    {lam : E} (hlam : R.IsDominantWeight Δ lam) (σ : R.weylGroup) :
    R.IsDominantWeight Δ (σ.1 (lam + R.weylVector Δ) - R.weylVector Δ) ↔ σ = 1 := by
  have : Finite Δ := (R.finite.subset hΔ.1).to_subtype
  haveI : Fintype Δ := Fintype.ofFinite Δ
  constructor
  · intro hdom
    by_contra hne
    -- Since `σ⁻¹ ≠ 1`, there exists `α ∈ Δ` with `σ⁻¹ α ∈ Φ⁻`!
    have hex_neg : ∃ α ∈ Δ, σ⁻¹.1 α ∈ R.negRoots Δ := by
      by_contra hnone
      push Not at hnone
      have hpos : ∀ α ∈ Δ, σ⁻¹.1 α ∈ R.posRoots Δ := fun α hα => by
        have hΦ : σ⁻¹.1 α ∈ R.Φ := R.weylGroup_mapsTo σ⁻¹.2 α (hΔ.1 hα)
        have hun : σ⁻¹.1 α ∈ R.posRoots Δ ∪ R.negRoots Δ := by
          rw [R.posRoots_union_negRoots hΔ]; exact hΦ
        rcases hun with h | h
        · exact h
        · exact absurd h (hnone α hα)
      -- Then `σ⁻¹` maps `Φ⁺` into `Φ⁺`, hence preserves `Δ`, so `σ⁻¹ = 1`!
      have hΔ_img : (σ⁻¹.1 : E → E) '' Δ = Δ := by
        have hpos_maps : ∀ β ∈ R.posRoots Δ, σ⁻¹.1 β ∈ R.posRoots Δ := fun β hβ =>
          ⟨R.weylGroup_mapsTo σ⁻¹.2 β hβ.1, AddSubmonoid.closure_induction
            (fun α hα => (hpos α hα).2) (by rw [map_zero]; exact AddSubmonoid.zero_mem _)
            (fun _ _ _ _ ha hb => by rw [map_add]; exact AddSubmonoid.add_mem _ ha hb) hβ.2⟩
        -- Since `σ⁻¹` is a bijection on `R.Φ`, `σ⁻¹` fixes `Φ⁺`, so `σ⁻¹(Δ) = Δ`!
        have hbase_inv : R.IsBase ((σ⁻¹.1 : E → E) '' Δ) :=
          R.isBase_image_autGroup hΔ (R.weylGroup_le_autGroup σ⁻¹.2)
        have hpos_sub : R.posRoots ((σ⁻¹.1 : E → E) '' Δ) ⊆ R.posRoots Δ := by
          intro β hβ
          refine ⟨hβ.1, AddSubmonoid.closure_induction ?_ (AddSubmonoid.zero_mem _)
            (fun _ _ _ _ ha hb => AddSubmonoid.add_mem _ ha hb) hβ.2⟩
          rintro _ ⟨α, hα, rfl⟩; exact (hpos α hα).2
        have hΔ_sub : (σ⁻¹.1 : E → E) '' Δ ⊆ Δ := by
          rintro _ ⟨α, hα, rfl⟩
          by_contra hnot
          obtain ⟨β, hβ, hdiff⟩ := R.lemma_10_2A hΔ (hpos α hα) hnot
          -- `σ⁻¹ α - β ∈ Φ⁺`, so `α - σ β ∈ Φ⁺`! Wait: `σ` maps `Φ⁺` to `Φ⁺` too!
          have hcard_pos : (R.posRoots Δ).Finite := R.finite.subset (R.posRoots_subset_roots Δ)
          have hbij : (σ⁻¹.1 : E → E) '' R.posRoots Δ = R.posRoots Δ :=
            Set.eq_of_subset_of_ncard_le (by rintro _ ⟨x, hx, rfl⟩; exact hpos_maps x hx)
              (by rw [Set.ncard_image_of_injective _ σ⁻¹.1.injective]) hcard_pos
          have hσ_pos : ∀ x ∈ R.posRoots Δ, σ.1 x ∈ R.posRoots Δ := fun x hx => by
            rw [← hbij] at hx; rcases hx with ⟨y, hy, hyx⟩
            have : σ.1 x = y := by rw [← hyx]; exact σ.1.apply_symm_apply y
            rwa [this]
          have h1 : σ.1 (σ⁻¹.1 α - β) ∈ R.posRoots Δ := hσ_pos _ hdiff
          have h2 : σ.1 β ∈ R.posRoots Δ := hσ_pos _ (R.subset_posRoots hΔ hβ)
          have h3 : α = σ.1 (σ⁻¹.1 α - β) + σ.1 β := by
            rw [map_sub]; change α = σ.1 (σ.1.symm α) - σ.1 β + σ.1 β; rw [σ.1.apply_symm_apply]; abel
          -- `α` is indecomposable in `Φ⁺` (cannot be a sum of two positive roots)!
          haveI : Fintype Δ := (R.finite.subset hΔ.1).fintype
          let ht : E → ℝ := fun x => ∑ γ : Δ, (R.baseBasis hΔ).repr x γ
          have hht_add : ∀ x y : E, ht (x + y) = ht x + ht y := fun x y => by
            simp only [ht, map_add, Finsupp.add_apply, Finset.sum_add_distrib]
          have hht_simple : ∀ γ (hγ : γ ∈ Δ), ht γ = 1 := fun γ hγ => by
            have hbasis : (R.baseBasis hΔ) ⟨γ, hγ⟩ = γ := R.baseBasis_apply hΔ ⟨γ, hγ⟩
            dsimp only [ht]
            rw [← hbasis, Module.Basis.repr_self]
            simp [Finsupp.single_apply]
          have hht_cl : ∀ x ∈ AddSubmonoid.closure Δ, x ≠ 0 → (1 : ℝ) ≤ ht x := by
            intro x hx
            refine AddSubmonoid.closure_induction ?_ (fun h => absurd rfl h) ?_ hx
            · intro γ hγ _; rw [hht_simple γ hγ]
            · intro a b ha hb iha ihb hab
              by_cases ha0 : a = 0
              · subst ha0; rw [zero_add] at hab ⊢; exact ihb hab
              · by_cases hb0 : b = 0
                · subst hb0; rw [add_zero] at hab ⊢; exact iha hab
                · rw [hht_add]; linarith [iha ha0, ihb hb0]
          have hht3 := congrArg ht h3
          rw [hht_simple α hα, hht_add] at hht3
          have hht1 : (1 : ℝ) ≤ ht (σ.1 (σ⁻¹.1 α - β)) := hht_cl _ h1.2 (R.ne_zero h1.1)
          have hht2 : (1 : ℝ) ≤ ht (σ.1 β) := hht_cl _ h2.2 (R.ne_zero h2.1)
          linarith
        exact Set.eq_of_subset_of_ncard_le hΔ_sub
          (by rw [Set.ncard_image_of_injective _ σ⁻¹.1.injective]) (R.finite.subset hΔ.1)
      have hinv1 : σ⁻¹ = 1 := (R.theorem_10_3 hΔ).2.2.2.2 σ⁻¹ hΔ_img
      exact hne (inv_eq_one.mp hinv1)
    obtain ⟨α, hα, hneg⟩ := hex_neg
    have hδ := R.lemma_13_3A hΔ
    have hlsdom : R.IsStronglyDominantWeight Δ (lam + R.weylVector Δ) :=
      R.isStronglyDominantWeight_add_dominant hδ.2 hlam |> fun h => by rwa [add_comm] at h
    have hpos_neg : -(σ⁻¹.1 α) ∈ R.posRoots Δ := ⟨R.neg_mem hneg.1, hneg.2⟩
    have hinner_pos : 0 < ⟪lam + R.weylVector Δ, -(σ⁻¹.1 α)⟫ := by
      -- Every positive root is a nonzero sum of simple roots, and `λ + δ` is strongly dominant!
      have hne0 : -(σ⁻¹.1 α) ≠ 0 := R.ne_zero hpos_neg.1
      have hcl : ∀ x ∈ AddSubmonoid.closure Δ, x ≠ 0 → 0 < ⟪lam + R.weylVector Δ, x⟫ := by
        intro x hx
        refine AddSubmonoid.closure_induction ?_ (fun h => absurd rfl h) ?_ hx
        · intro β hβ _; exact hlsdom.2 β hβ
        · intro a b ha hb iha ihb hab
          have hnn : ∀ y ∈ AddSubmonoid.closure Δ, 0 ≤ ⟪lam + R.weylVector Δ, y⟫ := fun y hy =>
            AddSubmonoid.closure_induction (fun β hβ => (hlsdom.2 β hβ).le) (by simp)
              (fun _ _ _ _ h1 h2 => by rw [inner_add_right]; exact add_nonneg h1 h2) hy
          rw [inner_add_right]
          by_cases ha0 : a = 0
          · subst ha0; rw [zero_add] at hab; simp [ihb hab]
          · linarith [iha ha0, hnn b hb]
      exact hcl _ hpos_neg.2 hne0
    have hbr_neg : cartanBracket (σ.1 (lam + R.weylVector Δ) - R.weylVector Δ) α < 0 := by
      rw [cartanBracket_sub_left, (R.corollary_10_2B hΔ hα).2]
      have h1 : cartanBracket (σ.1 (lam + R.weylVector Δ)) α =
          cartanBracket (lam + R.weylVector Δ) (σ⁻¹.1 α) := by
        rw [cartanBracket, cartanBracket, ← R.weylGroup_inner σ.2 (lam + R.weylVector Δ) (σ⁻¹.1 α),
          ← R.weylGroup_inner σ.2 (σ⁻¹.1 α) (σ⁻¹.1 α)]
        have : σ.1 (σ⁻¹.1 α) = α := σ.1.apply_symm_apply α
        rw [this]
      rw [h1, cartanBracket]
      have hαpos : 0 < ⟪σ⁻¹.1 α, σ⁻¹.1 α⟫ := real_inner_self_pos.mpr (R.ne_zero hneg.1)
      have hnum : ⟪lam + R.weylVector Δ, σ⁻¹.1 α⟫ < 0 := by
        rw [inner_neg_right] at hinner_pos; linarith
      have hdiv : 2 * ⟪lam + R.weylVector Δ, σ⁻¹.1 α⟫ / ⟪σ⁻¹.1 α, σ⁻¹.1 α⟫ < 0 :=
        div_neg_of_neg_of_pos (by linarith) hαpos
      linarith
    have hnn := ((R.isDominantWeight_iff_cartanBracket hΔ).mp hdom).2 α hα
    linarith
  · rintro rfl
    simpa using hlam

end Exercise13_9

/-! ## Exercise 13.10: Convexity and Saturation of `Π(λ)` (p. 72) -/

section Exercise13_10

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The candidate saturated set `Π(λ) = ⋃_{μ ∈ Λ⁺, μ ≺ λ} W · μ` for `λ ∈ Λ⁺` (Humphreys §13.4, p. 71). -/
def HumphreysRootSystem.saturatedSetOf (R : HumphreysRootSystem E) (Δ : Set E) (lam : E) : Set E :=
  {v : E | ∃ mu, R.IsDominantWeight Δ mu ∧ R.rootOrder Δ mu lam ∧ ∃ σ : R.weylGroup, σ.1 mu = v}

/-- **Exercise 13.10 (Humphreys §13, p. 72)**:
If `λ ∈ Λ⁺`, then `Π(λ) = {w μ | μ ∈ Λ⁺, μ ≺ λ, w ∈ W}` is saturated with highest weight `λ`. -/
theorem HumphreysRootSystem.exercise_13_10 (R : HumphreysRootSystem E) {Δ : Set E} (hΔ : R.IsBase Δ)
    {lam : E} (hlam : R.IsDominantWeight Δ lam) :
    R.IsSaturated (R.saturatedSetOf Δ lam) ∧ R.HasHighestWeight Δ (R.saturatedSetOf Δ lam) lam := by
  have : Finite Δ := (R.finite.subset hΔ.1).to_subtype
  haveI : Fintype Δ := Fintype.ofFinite Δ
  have hW_inv : ∀ w : R.weylGroup, ∀ v ∈ R.saturatedSetOf Δ lam, w.1 v ∈ R.saturatedSetOf Δ lam := by
    rintro w _ ⟨mu, hmu, hord, σ, rfl⟩
    exact ⟨mu, hmu, hord, w * σ, rfl⟩
  have hsub_Λ : R.saturatedSetOf Δ lam ⊆ R.weightLattice := by
    rintro _ ⟨mu, hmu, _, σ, rfl⟩
    exact R.weylGroup_mapsTo_weightLattice hmu.1
  have hord_all : ∀ v ∈ R.saturatedSetOf Δ lam, R.rootOrder Δ v lam := by
    rintro _ ⟨mu, hmu, hord, σ, rfl⟩
    have h1 := (R.lemma_13_2A hΔ).2.1 mu hmu σ
    rw [rootOrder, R.closure_posRoots_eq_closure hΔ] at hord h1 ⊢
    rw [show lam - σ.1 mu = (lam - mu) + (mu - σ.1 mu) by abel]
    exact AddSubmonoid.add_mem _ hord h1
  have hsat : R.IsSaturated (R.saturatedSetOf Δ lam) := by
    refine ⟨hsub_Λ, fun ν hν α hα i hi => ?_⟩
    obtain ⟨k, hk⟩ := hsub_Λ hν α hα
    by_cases hi0 : i = 0
    · simpa [hi0] using hν
    by_cases hik : i = k
    · have hrefl : ν - (i : ℝ) • α = reflection α ν := by
        rw [reflection_apply, hk, hik]
      rw [hrefl]
      exact hW_inv ⟨reflectionEquiv α, R.reflectionEquiv_mem_weylGroup hα⟩ ν hν
    -- Strict interior `0 < t = i / k < 1`: express `ν - i α = (1 - t) ν + t (σ_α ν)`!
    have ht_bounds : 0 < (i : ℝ) / (k : ℝ) ∧ (i : ℝ) / (k : ℝ) < 1 := by
      rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hik_le : i ≤ k := by rw [hk] at h2; exact_mod_cast h2
        have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (show (0 : ℤ) < i by omega)
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show (0 : ℤ) < k by omega)
        exact ⟨div_pos hi_pos hk_pos, (div_lt_one hk_pos).mpr (by exact_mod_cast (show i < k by omega))⟩
      · have hki_le : k ≤ i := by rw [hk] at h1; exact_mod_cast h1
        have hi_neg : (i : ℝ) < 0 := by exact_mod_cast (show i < 0 by omega)
        have hk_neg : (k : ℝ) < 0 := by exact_mod_cast (show k < 0 by omega)
        exact ⟨div_pos_of_neg_of_neg hi_neg hk_neg,
          (div_lt_one_of_neg hk_neg).mpr (by exact_mod_cast (show k < i by omega))⟩
    let t : ℝ := (i : ℝ) / (k : ℝ)
    have hk0 : (k : ℝ) ≠ 0 := by rintro h; rw [h, div_zero] at ht_bounds; linarith
    have hconv : ν - (i : ℝ) • α = (1 - t) • ν + t • reflection α ν := by
      rw [reflection_apply, hk]
      have htk : t * (k : ℝ) = (i : ℝ) := div_mul_cancel₀ _ hk0
      rw [smul_sub, smul_smul, htk, sub_smul, one_smul]; abel
    have hνi_mem : ν - (i : ℝ) • α ∈ R.weightLattice := by
      have hiα : (i : ℝ) • α ∈ R.weightLattice := by
        rw [Int.cast_smul_eq_zsmul ℝ]
        exact AddSubgroup.zsmul_mem _ (R.subset_weightLattice hα) i
      exact R.weightLattice.sub_mem (hsub_Λ hν) hiα
    obtain ⟨mu', ⟨hmu'_dom, w, hw⟩, _⟩ := (R.lemma_13_2A hΔ).1 (ν - (i : ℝ) • α) hνi_mem
    refine ⟨mu', hmu'_dom, ?_, w⁻¹, by change w.1.symm mu' = _; rw [← hw, w.1.symm_apply_apply]⟩
    -- Prove `lam - mu' ∈ AddSubmonoid.closure Δ`:
    -- (a) `lam - mu' ∈ R.rootLattice = AddSubgroup.closure Δ`!
    have hdiff_r : lam - mu' ∈ R.rootLattice := by
      have h1 : lam - ν ∈ R.rootLattice := by
        have h := hord_all ν hν
        rw [rootOrder, R.closure_posRoots_eq_closure hΔ] at h
        rw [R.rootLattice_eq_closure_base hΔ]
        exact AddSubmonoid.closure_induction (motive := fun x _ => x ∈ AddSubgroup.closure Δ)
          (fun x hx => AddSubgroup.subset_closure hx) (AddSubgroup.zero_mem _)
          (fun _ _ _ _ ha hb => AddSubgroup.add_mem _ ha hb) h
      have h2 : (i : ℝ) • α ∈ R.rootLattice := by
        rw [Int.cast_smul_eq_zsmul ℝ]
        exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure hα) i
      have h3 : (ν - (i : ℝ) • α) - mu' ∈ R.rootLattice := by
        rw [← hw]
        have := R.weylGroup_sub_mem_rootLattice_of_mem_weightLattice hνi_mem w
        have hneg := R.rootLattice.neg_mem this
        rwa [show -(w.1 (ν - (i : ℝ) • α) - (ν - (i : ℝ) • α)) =
          (ν - (i : ℝ) • α) - w.1 (ν - (i : ℝ) • α) by abel] at hneg
      rw [show lam - mu' = (lam - ν) + (i : ℝ) • α + ((ν - (i : ℝ) • α) - mu') by abel]
      exact R.rootLattice.add_mem (R.rootLattice.add_mem h1 h2) h3
    -- (b) `lam - mu' = (1 - t) • (lam - w ν) + t • (lam - w (σ_α ν))` has nonnegative `Δ`-coordinates!
    have hcl_nn : ∀ x ∈ AddSubmonoid.closure Δ, ∀ β : Δ, 0 ≤ (R.baseBasis hΔ).repr x β := by
      intro x hx β
      refine AddSubmonoid.closure_induction ?_ (by simp)
        (fun _ _ _ _ ha hb => by rw [map_add, Finsupp.add_apply]; exact add_nonneg ha hb) hx
      intro γ hγ
      rw [show γ = R.baseBasis hΔ ⟨γ, hγ⟩ from (R.baseBasis_apply hΔ ⟨γ, hγ⟩).symm,
        Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs <;> norm_num
    have hwν_ord : lam - w.1 ν ∈ AddSubmonoid.closure Δ := by
      have h := hord_all (w.1 ν) (hW_inv w ν hν)
      rwa [rootOrder, R.closure_posRoots_eq_closure hΔ] at h
    have hwσ_ord : lam - w.1 (reflection α ν) ∈ AddSubmonoid.closure Δ := by
      have h := hord_all (w.1 (reflection α ν))
        (hW_inv w _ (hW_inv ⟨reflectionEquiv α, R.reflectionEquiv_mem_weylGroup hα⟩ ν hν))
      rwa [rootOrder, R.closure_posRoots_eq_closure hΔ] at h
    have hcomb_diff : lam - mu' = (1 - t) • (lam - w.1 ν) + t • (lam - w.1 (reflection α ν)) := by
      rw [← hw, hconv, map_add, map_smul, map_smul]; module
    -- Combine integer `Δ`-coordinates (from `hdiff_r`) with nonnegativity (from `hcomb_diff`)!
    have hint : ∀ x ∈ R.rootLattice, ∀ β : Δ, ∃ m : ℤ, (R.baseBasis hΔ).repr x β = m := by
      intro x hx β
      rw [R.rootLattice_eq_closure_base hΔ] at hx
      refine AddSubgroup.closure_induction ?_ ⟨0, by simp⟩
        (fun a b _ _ ⟨ma, hma⟩ ⟨mb, hmb⟩ => ⟨ma + mb, by rw [map_add, Finsupp.add_apply, hma, hmb]; push_cast; rfl⟩)
        (fun a _ ⟨ma, hma⟩ => ⟨-ma, by rw [map_neg, Finsupp.neg_apply, hma]; push_cast; rfl⟩) hx
      intro γ hγ
      rw [show γ = R.baseBasis hΔ ⟨γ, hγ⟩ from (R.baseBasis_apply hΔ ⟨γ, hγ⟩).symm,
        Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
    rw [rootOrder, R.closure_posRoots_eq_closure hΔ]
    have hdecomp : lam - mu' = ∑ β : Δ, ((R.baseBasis hΔ).repr (lam - mu') β) • β.1 := by
      simpa [R.baseBasis_apply hΔ] using ((R.baseBasis hΔ).sum_repr (lam - mu')).symm
    rw [hdecomp]
    refine AddSubmonoid.sum_mem _ fun β _ => ?_
    obtain ⟨m, hm⟩ := hint _ hdiff_r β
    have hnn : 0 ≤ (R.baseBasis hΔ).repr (lam - mu') β := by
      rw [hcomb_diff, map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
      exact add_nonneg (mul_nonneg (by linarith) (hcl_nn _ hwν_ord β))
        (mul_nonneg ht_bounds.1.le (hcl_nn _ hwσ_ord β))
    have hm0 : (0 : ℤ) ≤ m := by rw [hm] at hnn; exact_mod_cast hnn
    rw [hm, show (m : ℝ) = ((m.toNat : ℕ) : ℝ) by exact_mod_cast (Int.toNat_of_nonneg hm0).symm,
      Nat.cast_smul_eq_nsmul ℝ]
    exact (AddSubmonoid.closure Δ).nsmul_mem (AddSubmonoid.subset_closure β.2) m.toNat
  refine ⟨hsat, hlam, ⟨lam, hlam, by rw [rootOrder, sub_self]; exact AddSubmonoid.zero_mem _, 1, rfl⟩,
    hord_all⟩

end Exercise13_10

/-! ## Exercise 13.11: Smallest Saturated Superset (p. 72) -/

section Exercise13_11

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Exercise 13.11 (Humphreys §13, p. 72)**:
Every subset `S ⊆ Λ` is contained in a unique smallest saturated set `Π_min`, and `Π_min` is finite
whenever `S` is finite. -/
theorem HumphreysRootSystem.exercise_13_11 (R : HumphreysRootSystem E) {S : Set E}
    (hS : S ⊆ R.weightLattice) :
    (∃! T : Set E, R.IsSaturated T ∧ S ⊆ T ∧ ∀ T', R.IsSaturated T' → S ⊆ T' → T ⊆ T') ∧
    (S.Finite → ∀ T : Set E, (R.IsSaturated T ∧ S ⊆ T ∧ ∀ T', R.IsSaturated T' → S ⊆ T' → T ⊆ T') →
      T.Finite) := by
  let Tmin : Set E := ⋂₀ {T : Set E | R.IsSaturated T ∧ S ⊆ T}
  have hΛ_sat : R.IsSaturated (R.weightLattice : Set E) := by
    refine ⟨Set.Subset.rfl, fun lam hlam α hα i _ => ?_⟩
    have hiα : (i : ℝ) • α ∈ R.weightLattice := by
      rw [Int.cast_smul_eq_zsmul ℝ]; exact AddSubgroup.zsmul_mem _ (R.subset_weightLattice hα) i
    exact R.weightLattice.sub_mem hlam hiα
  have hmin_sat : R.IsSaturated Tmin := by
    refine ⟨fun x hx => hx R.weightLattice ⟨hΛ_sat, hS⟩, fun lam hlam α hα i hi => ?_⟩
    intro T hT
    exact hT.1.2 lam (hlam T hT) α hα i hi
  have hmin_sub : S ⊆ Tmin := fun s hs T hT => hT.2 hs
  have hmin_least : ∀ T', R.IsSaturated T' → S ⊆ T' → Tmin ⊆ T' := fun T' h1 h2 x hx => hx T' ⟨h1, h2⟩
  refine ⟨⟨Tmin, ⟨hmin_sat, hmin_sub, hmin_least⟩, fun T ⟨h1, h2, h3⟩ =>
    Set.Subset.antisymm (h3 Tmin hmin_sat hmin_sub) (hmin_least T h1 h2)⟩, ?_⟩
  intro hS_fin T ⟨_, _, hleast⟩
  obtain ⟨Δ, hΔ⟩ := R.theorem_10_1
  -- For each `s ∈ S`, let `dom s ∈ Λ⁺` be its unique dominant `W`-conjugate (`Lemma 13.2A`).
  have hdom : ∀ s ∈ S, ∃ mu, R.IsDominantWeight Δ mu ∧ s ∈ R.saturatedSetOf Δ mu := fun s hs => by
    obtain ⟨mu, ⟨hmu, σ, hσ⟩, _⟩ := (R.lemma_13_2A hΔ).1 s (hS hs)
    exact ⟨mu, hmu, mu, hmu, by rw [rootOrder, sub_self]; exact AddSubmonoid.zero_mem _,
      σ⁻¹, by change σ.1.symm mu = s; rw [← hσ, σ.1.symm_apply_apply]⟩
  choose dom hdom_w hdom_mem using hdom
  let U : Set E := ⋃ s : S, R.saturatedSetOf Δ (dom s.1 s.2)
  have hU_sat : R.IsSaturated U := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨s, hxs⟩
      exact (R.exercise_13_10 hΔ (hdom_w s.1 s.2)).1.1 hxs
    · intro lam hlam α hα i hi
      rcases Set.mem_iUnion.mp hlam with ⟨s, hls⟩
      exact Set.mem_iUnion.mpr ⟨s, (R.exercise_13_10 hΔ (hdom_w s.1 s.2)).1.2 lam hls α hα i hi⟩
  have hS_U : S ⊆ U := fun s hs => Set.mem_iUnion.mpr ⟨⟨s, hs⟩, hdom_mem s hs⟩
  haveI : Finite S := hS_fin.to_subtype
  have hU_fin : U.Finite := Set.finite_iUnion fun s : S =>
    R.lemma_13_4A hΔ (R.exercise_13_10 hΔ (hdom_w s.1 s.2)).1 (R.exercise_13_10 hΔ (hdom_w s.1 s.2)).2
  exact hU_fin.subset (hleast U hU_sat hS_U)

end Exercise13_11

/-! ## Exercise 13.12: Explicit `W`-Actions and Saturated Sets for `A₂` and `G₂` (p. 72) -/

section Exercise13_12

private lemma exercise_13_12_A2 :
    let R := rootSystemA 2
    let hΔ := rootSystemA_isBase 2
    let α₀ := (baseAOrd 2 0).1
    let α₁ := (baseAOrd 2 1).1
    let w₀ := R.fundamentalWeight hΔ (baseAOrd 2 0)
    let w₁ := R.fundamentalWeight hΔ (baseAOrd 2 1)
    let s₀ := reflection α₀
    let s₁ := reflection α₁
    (s₀ w₀ = -w₀ + w₁ ∧ s₀ w₁ = w₁) ∧
    (s₁ w₀ = w₀ ∧ s₁ w₁ = w₀ - w₁) ∧
    (s₀ (s₁ w₀) = -w₀ + w₁ ∧ s₀ (s₁ w₁) = -w₀) ∧
    (s₁ (s₀ w₀) = -w₁ ∧ s₁ (s₀ w₁) = w₀ - w₁) ∧
    (s₀ (s₁ (s₀ w₀)) = -w₁ ∧ s₀ (s₁ (s₀ w₁)) = -w₀) ∧
    {mu : subspaceA 2 | R.IsDominantWeight (baseA 2) mu ∧
        R.rootOrder (baseA 2) mu (w₀ + (3 : ℝ) • w₁)} =
      {w₀ + (3 : ℝ) • w₁, (2 : ℝ) • w₀ + w₁, (2 : ℝ) • w₁, w₀} := by
    intro R hΔ α₀ α₁ w₀ w₁ s₀ s₁
    haveI : Fintype (baseA 2) := Fintype.ofEquiv (Fin 2) (baseAOrd 2)
    have hα₀ : α₀ = (2 : ℝ) • w₀ - w₁ := by
      have h := R.simpleRoot_eq_sum_fundamentalWeight hΔ (baseAOrd 2 0)
      rw [← Equiv.sum_comp (baseAOrd 2), Fin.sum_univ_two] at h
      have hc00 : cartanBracket α₀ α₀ = 2 := by
        rw [← R.orderedCartanMatrix_cast hΔ (baseAOrd 2) 0 0, rootSystemA_orderedCartanMatrix]
        norm_cast
      have hc01 : cartanBracket α₀ α₁ = -1 := by
        rw [← R.orderedCartanMatrix_cast hΔ (baseAOrd 2) 0 1, rootSystemA_orderedCartanMatrix]
        norm_cast
      change α₀ = cartanBracket α₀ α₀ • w₀ + cartanBracket α₀ α₁ • w₁ at h
      rw [hc00, hc01] at h; rw [h]; module
    have hα₁ : α₁ = -w₀ + (2 : ℝ) • w₁ := by
      have h := R.simpleRoot_eq_sum_fundamentalWeight hΔ (baseAOrd 2 1)
      rw [← Equiv.sum_comp (baseAOrd 2), Fin.sum_univ_two] at h
      have hc10 : cartanBracket α₁ α₀ = -1 := by
        rw [← R.orderedCartanMatrix_cast hΔ (baseAOrd 2) 1 0, rootSystemA_orderedCartanMatrix]
        norm_cast
      have hc11 : cartanBracket α₁ α₁ = 2 := by
        rw [← R.orderedCartanMatrix_cast hΔ (baseAOrd 2) 1 1, rootSystemA_orderedCartanMatrix]
        norm_cast
      change α₁ = cartanBracket α₁ α₀ • w₀ + cartanBracket α₁ α₁ • w₁ at h
      rw [hc10, hc11] at h; rw [h]; module
    have hs0_0 : s₀ w₀ = -w₀ + w₁ := by
      rw [show s₀ w₀ = reflection (baseAOrd 2 0).1 (R.fundamentalWeight hΔ (baseAOrd 2 0)) from rfl,
        R.reflection_fundamentalWeight, if_pos rfl, one_smul]
      change w₀ - α₀ = _; rw [hα₀]; module
    have hs0_1 : s₀ w₁ = w₁ := by
      rw [show s₀ w₁ = reflection (baseAOrd 2 0).1 (R.fundamentalWeight hΔ (baseAOrd 2 1)) from rfl,
        R.reflection_fundamentalWeight,
        if_neg (show baseAOrd 2 1 ≠ baseAOrd 2 0 from fun h => absurd ((baseAOrd 2).injective h) (by decide)),
        zero_smul, sub_zero]
    have hs1_0 : s₁ w₀ = w₀ := by
      rw [show s₁ w₀ = reflection (baseAOrd 2 1).1 (R.fundamentalWeight hΔ (baseAOrd 2 0)) from rfl,
        R.reflection_fundamentalWeight,
        if_neg (show baseAOrd 2 0 ≠ baseAOrd 2 1 from fun h => absurd ((baseAOrd 2).injective h) (by decide)),
        zero_smul, sub_zero]
    have hs1_1 : s₁ w₁ = w₀ - w₁ := by
      rw [show s₁ w₁ = reflection (baseAOrd 2 1).1 (R.fundamentalWeight hΔ (baseAOrd 2 1)) from rfl,
        R.reflection_fundamentalWeight, if_pos rfl, one_smul]
      change w₁ - α₁ = _; rw [hα₁]; module
    have hs0_lin : ∀ a b : ℝ, s₀ (a • w₀ + b • w₁) = (-a) • w₀ + (a + b) • w₁ := fun a b => by
      change reflectionEquiv α₀ (a • w₀ + b • w₁) = _
      rw [map_add, map_smul, map_smul]; change a • s₀ w₀ + b • s₀ w₁ = _
      rw [hs0_0, hs0_1]; module
    have hs1_lin : ∀ a b : ℝ, s₁ (a • w₀ + b • w₁) = (a + b) • w₀ + (-b) • w₁ := fun a b => by
      change reflectionEquiv α₁ (a • w₀ + b • w₁) = _
      rw [map_add, map_smul, map_smul]; change a • s₁ w₀ + b • s₁ w₁ = _
      rw [hs1_0, hs1_1]; module
    refine ⟨⟨hs0_0, hs0_1⟩, ⟨hs1_0, hs1_1⟩,
      ⟨by rw [hs1_0, hs0_0], by rw [hs1_1, show w₀ - w₁ = (1 : ℝ) • w₀ + (-1 : ℝ) • w₁ by module, hs0_lin]; module⟩,
      ⟨by rw [hs0_0, show -w₀ + w₁ = (-1 : ℝ) • w₀ + (1 : ℝ) • w₁ by module, hs1_lin]; module, by rw [hs0_1, hs1_1]⟩,
      ⟨by rw [hs0_0, show -w₀ + w₁ = (-1 : ℝ) • w₀ + (1 : ℝ) • w₁ by module, hs1_lin]; simp [hs0_1],
       by rw [hs0_1, hs1_1, show w₀ - w₁ = (1 : ℝ) • w₀ + (-1 : ℝ) • w₁ by module, hs0_lin]; module⟩, ?_⟩
    -- Exact dominant weights `μ ∈ Λ⁺` with `μ ≺ w₀ + 3 w₁`!
    have htab := (table_13_1 R hΔ).1 2 (by omega) (baseAOrd 2) (rootSystemA_orderedCartanMatrix 2)
    have hw₀_α : w₀ = (2 / 3 : ℝ) • α₀ + (1 / 3 : ℝ) • α₁ := by
      dsimp only [w₀]; rw [htab 0, Fin.sum_univ_two]; simp [table13_1_A_coeff, α₀, α₁]; module
    have hw₁_α : w₁ = (1 / 3 : ℝ) • α₀ + (2 / 3 : ℝ) • α₁ := by
      dsimp only [w₁]; rw [htab 1, Fin.sum_univ_two]; simp [table13_1_A_coeff, α₀, α₁]; module
    have hbase_cl : ∀ m n : ℕ, (m : ℝ) • α₀ + (n : ℝ) • α₁ ∈ AddSubmonoid.closure (baseA 2) := fun m n => by
      rw [Nat.cast_smul_eq_nsmul ℝ, Nat.cast_smul_eq_nsmul ℝ]
      exact AddSubmonoid.add_mem _ ((AddSubmonoid.closure (baseA 2)).nsmul_mem (AddSubmonoid.subset_closure (baseAOrd 2 0).2) m)
        ((AddSubmonoid.closure (baseA 2)).nsmul_mem (AddSubmonoid.subset_closure (baseAOrd 2 1).2) n)
    have hcl_iff : ∀ x y : ℝ, x • α₀ + y • α₁ ∈ AddSubmonoid.closure (baseA 2) ↔
        ∃ m n : ℕ, x = m ∧ y = n := by
      intro x y
      constructor
      · intro h
        have hex : ∀ v ∈ AddSubmonoid.closure (baseA 2), ∃ m n : ℕ, v = (m : ℝ) • α₀ + (n : ℝ) • α₁ := by
          intro v hv
          refine AddSubmonoid.closure_induction ?_ ⟨0, 0, by simp⟩ ?_ hv
          · rintro _ ⟨i, rfl⟩
            fin_cases i
            · exact ⟨1, 0, by simp only [Nat.cast_one, one_smul, Nat.cast_zero, zero_smul, add_zero]; rfl⟩
            · exact ⟨0, 1, by simp only [Nat.cast_zero, zero_smul, Nat.cast_one, one_smul, zero_add]; rfl⟩
          · rintro _ _ _ _ ⟨m₁, n₁, rfl⟩ ⟨m₂, n₂, rfl⟩
            exact ⟨m₁ + m₂, n₁ + n₂, by push_cast; module⟩
        obtain ⟨m, n, hmn⟩ := hex _ h
        have hli := hΔ.2.1.comp (baseAOrd 2) (baseAOrd 2).injective
        have hdiff : (x - m) • (baseAOrd 2 0).1 + (y - n) • (baseAOrd 2 1).1 = 0 := by
          change (x - m) • α₀ + (y - n) • α₁ = 0
          rw [sub_smul, sub_smul, show x • α₀ - (m : ℝ) • α₀ + (y • α₁ - (n : ℝ) • α₁) =
            (x • α₀ + y • α₁) - ((m : ℝ) • α₀ + (n : ℝ) • α₁) by abel, hmn, sub_self]
        have h0 := Fintype.linearIndependent_iff.mp hli ![x - m, y - n] (by simpa [Fin.sum_univ_two] using hdiff)
        have h00 : x - (m : ℝ) = 0 := h0 0
        have h01 : y - (n : ℝ) = 0 := h0 1
        exact ⟨m, n, by linarith, by linarith⟩
      · rintro ⟨m, n, rfl, rfl⟩; exact hbase_cl m n
    ext mu
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hdom, hord⟩
      obtain ⟨a, ha⟩ := (R.isDominantWeight_iff_nat hΔ).mp hdom α₀ (baseAOrd 2 0).2
      obtain ⟨b, hb⟩ := (R.isDominantWeight_iff_nat hΔ).mp hdom α₁ (baseAOrd 2 1).2
      have hmu_eq : mu = (a : ℝ) • w₀ + (b : ℝ) • w₁ := by
        rw [R.eq_sum_fundamentalWeight hΔ mu, ← Equiv.sum_comp (baseAOrd 2), Fin.sum_univ_two]
        dsimp only [α₀, α₁] at ha hb
        rw [ha, hb]
      rw [HumphreysRootSystem.rootOrder, R.closure_posRoots_eq_closure hΔ, hmu_eq] at hord
      have hdiff : (w₀ + (3 : ℝ) • w₁) - ((a : ℝ) • w₀ + (b : ℝ) • w₁) =
          ((5 - 2 * (a : ℝ) - (b : ℝ)) / 3) • α₀ + ((7 - (a : ℝ) - 2 * (b : ℝ)) / 3) • α₁ := by
        rw [hw₀_α, hw₁_α]; module
      rw [hdiff, hcl_iff] at hord
      obtain ⟨m, n, hm, hn⟩ := hord
      have hmN : 3 * m + 2 * a + b = 5 := by
        have : 3 * (m : ℝ) + 2 * (a : ℝ) + (b : ℝ) = 5 := by linarith
        exact_mod_cast this
      have hnN : 3 * n + a + 2 * b = 7 := by
        have : 3 * (n : ℝ) + (a : ℝ) + 2 * (b : ℝ) = 7 := by linarith
        exact_mod_cast this
      have hcases : (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 0) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; rw [hmu_eq]; norm_num
      · right; left; rw [hmu_eq]; norm_num
      · right; right; left; rw [hmu_eq]; norm_num
      · right; right; right; rw [hmu_eq]; norm_num
    · have hdom_comb : ∀ a b : ℕ, R.IsDominantWeight (baseA 2) ((a : ℝ) • w₀ + (b : ℝ) • w₁) := fun a b => by
        have h1 : ∀ n : ℕ, ∀ w, R.IsDominantWeight (baseA 2) w → R.IsDominantWeight (baseA 2) ((n : ℝ) • w) := by
          intro n w hw; induction n with
          | zero => simpa using R.isDominantWeight_zero
          | succ k ih => rw [Nat.cast_succ, add_smul, one_smul]; exact R.isDominantWeight_add ih hw
        exact R.isDominantWeight_add (h1 a w₀ (R.fundamentalWeight_isDominantWeight hΔ _))
          (h1 b w₁ (R.fundamentalWeight_isDominantWeight hΔ _))
      rintro (rfl | rfl | rfl | rfl)
      · refine ⟨by simpa using hdom_comb 1 3, ?_⟩
        rw [HumphreysRootSystem.rootOrder, sub_self]; exact AddSubmonoid.zero_mem _
      · refine ⟨by simpa using hdom_comb 2 1, ?_⟩
        rw [HumphreysRootSystem.rootOrder, R.closure_posRoots_eq_closure hΔ,
          show (w₀ + (3 : ℝ) • w₁) - ((2 : ℝ) • w₀ + w₁) = (0 : ℕ) • α₀ + (1 : ℕ) • α₁ by
            rw [hα₁]; norm_num; module]
        simpa [Nat.cast_smul_eq_nsmul] using hbase_cl 0 1
      · refine ⟨by simpa using hdom_comb 0 2, ?_⟩
        rw [HumphreysRootSystem.rootOrder, R.closure_posRoots_eq_closure hΔ,
          show (w₀ + (3 : ℝ) • w₁) - (2 : ℝ) • w₁ = (1 : ℝ) • α₀ + (1 : ℝ) • α₁ by
            rw [hα₀, hα₁]; module]
        exact hbase_cl 1 1
      · refine ⟨by simpa using hdom_comb 1 0, ?_⟩
        rw [HumphreysRootSystem.rootOrder, R.closure_posRoots_eq_closure hΔ,
          show (w₀ + (3 : ℝ) • w₁) - w₀ = (1 : ℝ) • α₀ + (2 : ℝ) • α₁ by
            rw [hα₀, hα₁]; module]
        exact hbase_cl 1 2

private lemma exercise_13_12_G2 :
    let R := rootSystemG2_R3
    let hΔ := rootSystemG2_R3_isBase
    let α₀ := (baseG2_R3Ord 0).1
    let α₁ := (baseG2_R3Ord 1).1
    let w₀ := R.fundamentalWeight hΔ (baseG2_R3Ord 0)
    let w₁ := R.fundamentalWeight hΔ (baseG2_R3Ord 1)
    let s₀ := reflection α₀
    let s₁ := reflection α₁
    (s₁ w₀ = w₀ ∧ s₀ w₀ = -w₀ + w₁ ∧ s₁ (s₀ w₀) = (2 : ℝ) • w₀ - w₁ ∧
      s₀ (s₁ (s₀ w₀)) = (-2 : ℝ) • w₀ + w₁ ∧ s₁ (s₀ (s₁ (s₀ w₀))) = w₀ - w₁ ∧
      s₀ (s₁ (s₀ (s₁ (s₀ w₀)))) = -w₀) ∧
    (s₀ w₁ = w₁ ∧ s₁ w₁ = (3 : ℝ) • w₀ - w₁ ∧ s₀ (s₁ w₁) = (-3 : ℝ) • w₀ + (2 : ℝ) • w₁ ∧
      s₁ (s₀ (s₁ w₁)) = (3 : ℝ) • w₀ - (2 : ℝ) • w₁ ∧ s₀ (s₁ (s₀ (s₁ w₁))) = (-3 : ℝ) • w₀ + w₁ ∧
      s₁ (s₀ (s₁ (s₀ (s₁ w₁)))) = -w₁) ∧
    {mu : subspaceA 2 | R.IsDominantWeight baseG2_R3 mu ∧
        R.rootOrder baseG2_R3 mu (w₀ + (2 : ℝ) • w₁)} =
      {w₀ + (2 : ℝ) • w₁, (2 : ℝ) • w₁, (2 : ℝ) • w₀ + w₁, w₀ + w₁, w₁,
       (4 : ℝ) • w₀, (3 : ℝ) • w₀, (2 : ℝ) • w₀, w₀, 0} := by
    intro R hΔ α₀ α₁ w₀ w₁ s₀ s₁
    haveI : Fintype baseG2_R3 := Fintype.ofEquiv (Fin 2) baseG2_R3Ord
    have hα₀ : α₀ = (2 : ℝ) • w₀ - w₁ := by
      have h := R.simpleRoot_eq_sum_fundamentalWeight hΔ (baseG2_R3Ord 0)
      rw [← Equiv.sum_comp baseG2_R3Ord, Fin.sum_univ_two] at h
      have hc00 : cartanBracket α₀ α₀ = 2 := by
        rw [← R.orderedCartanMatrix_cast hΔ baseG2_R3Ord 0 0, rootSystemG2_R3_orderedCartanMatrix]
        norm_cast
      have hc01 : cartanBracket α₀ α₁ = -1 := by
        rw [← R.orderedCartanMatrix_cast hΔ baseG2_R3Ord 0 1, rootSystemG2_R3_orderedCartanMatrix]
        norm_cast
      change α₀ = cartanBracket α₀ α₀ • w₀ + cartanBracket α₀ α₁ • w₁ at h
      rw [hc00, hc01] at h; rw [h]; module
    have hα₁ : α₁ = (-3 : ℝ) • w₀ + (2 : ℝ) • w₁ := by
      have h := R.simpleRoot_eq_sum_fundamentalWeight hΔ (baseG2_R3Ord 1)
      rw [← Equiv.sum_comp baseG2_R3Ord, Fin.sum_univ_two] at h
      have hc10 : cartanBracket α₁ α₀ = -3 := by
        rw [← R.orderedCartanMatrix_cast hΔ baseG2_R3Ord 1 0, rootSystemG2_R3_orderedCartanMatrix]
        norm_cast
      have hc11 : cartanBracket α₁ α₁ = 2 := by
        rw [← R.orderedCartanMatrix_cast hΔ baseG2_R3Ord 1 1, rootSystemG2_R3_orderedCartanMatrix]
        norm_cast
      change α₁ = cartanBracket α₁ α₀ • w₀ + cartanBracket α₁ α₁ • w₁ at h
      rw [hc10, hc11] at h; rw [h]
    have hs0_0 : s₀ w₀ = -w₀ + w₁ := by
      rw [show s₀ w₀ = reflection (baseG2_R3Ord 0).1 (R.fundamentalWeight hΔ (baseG2_R3Ord 0)) from rfl,
        R.reflection_fundamentalWeight, if_pos rfl, one_smul]
      change w₀ - α₀ = _; rw [hα₀]; module
    have hs0_1 : s₀ w₁ = w₁ := by
      rw [show s₀ w₁ = reflection (baseG2_R3Ord 0).1 (R.fundamentalWeight hΔ (baseG2_R3Ord 1)) from rfl,
        R.reflection_fundamentalWeight,
        if_neg (show baseG2_R3Ord 1 ≠ baseG2_R3Ord 0 from fun h => absurd (baseG2_R3Ord.injective h) (by decide)),
        zero_smul, sub_zero]
    have hs1_0 : s₁ w₀ = w₀ := by
      rw [show s₁ w₀ = reflection (baseG2_R3Ord 1).1 (R.fundamentalWeight hΔ (baseG2_R3Ord 0)) from rfl,
        R.reflection_fundamentalWeight,
        if_neg (show baseG2_R3Ord 0 ≠ baseG2_R3Ord 1 from fun h => absurd (baseG2_R3Ord.injective h) (by decide)),
        zero_smul, sub_zero]
    have hs1_1 : s₁ w₁ = (3 : ℝ) • w₀ - w₁ := by
      rw [show s₁ w₁ = reflection (baseG2_R3Ord 1).1 (R.fundamentalWeight hΔ (baseG2_R3Ord 1)) from rfl,
        R.reflection_fundamentalWeight, if_pos rfl, one_smul]
      change w₁ - α₁ = _; rw [hα₁]; module
    have hs0_lin : ∀ a b : ℝ, s₀ (a • w₀ + b • w₁) = (-a) • w₀ + (a + b) • w₁ := fun a b => by
      change reflectionEquiv α₀ (a • w₀ + b • w₁) = _
      rw [map_add, map_smul, map_smul]; change a • s₀ w₀ + b • s₀ w₁ = _
      rw [hs0_0, hs0_1]; module
    have hs1_lin : ∀ a b : ℝ, s₁ (a • w₀ + b • w₁) = (a + 3 * b) • w₀ + (-b) • w₁ := fun a b => by
      change reflectionEquiv α₁ (a • w₀ + b • w₁) = _
      rw [map_add, map_smul, map_smul]; change a • s₁ w₀ + b • s₁ w₁ = _
      rw [hs1_0, hs1_1]; module
    have hL0_2 : s₁ (s₀ w₀) = (2 : ℝ) • w₀ - w₁ := by
      rw [hs0_0, show -w₀ + w₁ = (-1 : ℝ) • w₀ + (1 : ℝ) • w₁ by module, hs1_lin]; module
    have hL0_3 : s₀ (s₁ (s₀ w₀)) = (-2 : ℝ) • w₀ + w₁ := by
      rw [hL0_2, show (2 : ℝ) • w₀ - w₁ = (2 : ℝ) • w₀ + (-1 : ℝ) • w₁ by module, hs0_lin]; module
    have hL0_4 : s₁ (s₀ (s₁ (s₀ w₀))) = w₀ - w₁ := by
      rw [hL0_3, show (-2 : ℝ) • w₀ + w₁ = (-2 : ℝ) • w₀ + (1 : ℝ) • w₁ by module, hs1_lin]; module
    have hL0_5 : s₀ (s₁ (s₀ (s₁ (s₀ w₀)))) = -w₀ := by
      rw [hL0_4, show w₀ - w₁ = (1 : ℝ) • w₀ + (-1 : ℝ) • w₁ by module, hs0_lin]; module
    have hL1_2 : s₀ (s₁ w₁) = (-3 : ℝ) • w₀ + (2 : ℝ) • w₁ := by
      rw [hs1_1, show (3 : ℝ) • w₀ - w₁ = (3 : ℝ) • w₀ + (-1 : ℝ) • w₁ by module, hs0_lin]; module
    have hL1_3 : s₁ (s₀ (s₁ w₁)) = (3 : ℝ) • w₀ - (2 : ℝ) • w₁ := by
      rw [hL1_2, hs1_lin]; module
    have hL1_4 : s₀ (s₁ (s₀ (s₁ w₁))) = (-3 : ℝ) • w₀ + w₁ := by
      rw [hL1_3, show (3 : ℝ) • w₀ - (2 : ℝ) • w₁ = (3 : ℝ) • w₀ + (-2 : ℝ) • w₁ by module, hs0_lin]; module
    have hL1_5 : s₁ (s₀ (s₁ (s₀ (s₁ w₁)))) = -w₁ := by
      rw [hL1_4, show (-3 : ℝ) • w₀ + w₁ = (-3 : ℝ) • w₀ + (1 : ℝ) • w₁ by module, hs1_lin]; module
    refine ⟨⟨hs1_0, hs0_0, hL0_2, hL0_3, hL0_4, hL0_5⟩,
      ⟨hs0_1, hs1_1, hL1_2, hL1_3, hL1_4, hL1_5⟩, ?_⟩
    have htab := (table_13_1 R hΔ).2.2.2.2.2.2.2.2 baseG2_R3Ord rootSystemG2_R3_orderedCartanMatrix
    have hw₀_α : w₀ = (2 : ℝ) • α₀ + α₁ := by
      dsimp only [w₀]; rw [htab 0, Fin.sum_univ_two]; simp [table13_1_G2, α₀, α₁]
    have hw₁_α : w₁ = (3 : ℝ) • α₀ + (2 : ℝ) • α₁ := by
      dsimp only [w₁]; rw [htab 1, Fin.sum_univ_two]; simp [table13_1_G2, α₀, α₁]
    have hbase_cl : ∀ m n : ℕ, (m : ℝ) • α₀ + (n : ℝ) • α₁ ∈ AddSubmonoid.closure baseG2_R3 := fun m n => by
      rw [Nat.cast_smul_eq_nsmul ℝ, Nat.cast_smul_eq_nsmul ℝ]
      exact AddSubmonoid.add_mem _ ((AddSubmonoid.closure baseG2_R3).nsmul_mem (AddSubmonoid.subset_closure (baseG2_R3Ord 0).2) m)
        ((AddSubmonoid.closure baseG2_R3).nsmul_mem (AddSubmonoid.subset_closure (baseG2_R3Ord 1).2) n)
    have hcl_iff : ∀ x y : ℝ, x • α₀ + y • α₁ ∈ AddSubmonoid.closure baseG2_R3 ↔
        ∃ m n : ℕ, x = m ∧ y = n := by
      intro x y
      constructor
      · intro h
        have hex : ∀ v ∈ AddSubmonoid.closure baseG2_R3, ∃ m n : ℕ, v = (m : ℝ) • α₀ + (n : ℝ) • α₁ := by
          intro v hv
          refine AddSubmonoid.closure_induction ?_ ⟨0, 0, by simp⟩ ?_ hv
          · rintro _ ⟨i, rfl⟩
            fin_cases i
            · exact ⟨1, 0, by simp only [Nat.cast_one, one_smul, Nat.cast_zero, zero_smul, add_zero]; rfl⟩
            · exact ⟨0, 1, by simp only [Nat.cast_zero, zero_smul, Nat.cast_one, one_smul, zero_add]; rfl⟩
          · rintro _ _ _ _ ⟨m₁, n₁, rfl⟩ ⟨m₂, n₂, rfl⟩
            exact ⟨m₁ + m₂, n₁ + n₂, by push_cast; module⟩
        obtain ⟨m, n, hmn⟩ := hex _ h
        have hli := hΔ.2.1.comp baseG2_R3Ord baseG2_R3Ord.injective
        have hdiff : (x - m) • (baseG2_R3Ord 0).1 + (y - n) • (baseG2_R3Ord 1).1 = 0 := by
          change (x - m) • α₀ + (y - n) • α₁ = 0
          rw [sub_smul, sub_smul, show x • α₀ - (m : ℝ) • α₀ + (y • α₁ - (n : ℝ) • α₁) =
            (x • α₀ + y • α₁) - ((m : ℝ) • α₀ + (n : ℝ) • α₁) by abel, hmn, sub_self]
        have h0 := Fintype.linearIndependent_iff.mp hli ![x - m, y - n] (by simpa [Fin.sum_univ_two] using hdiff)
        have h00 : x - (m : ℝ) = 0 := h0 0
        have h01 : y - (n : ℝ) = 0 := h0 1
        exact ⟨m, n, by linarith, by linarith⟩
      · rintro ⟨m, n, rfl, rfl⟩; exact hbase_cl m n
    ext mu
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hdom, hord⟩
      obtain ⟨a, ha⟩ := (R.isDominantWeight_iff_nat hΔ).mp hdom α₀ (baseG2_R3Ord 0).2
      obtain ⟨b, hb⟩ := (R.isDominantWeight_iff_nat hΔ).mp hdom α₁ (baseG2_R3Ord 1).2
      have hmu_eq : mu = (a : ℝ) • w₀ + (b : ℝ) • w₁ := by
        rw [R.eq_sum_fundamentalWeight hΔ mu, ← Equiv.sum_comp baseG2_R3Ord, Fin.sum_univ_two]
        dsimp only [α₀, α₁] at ha hb
        rw [ha, hb]
      rw [HumphreysRootSystem.rootOrder, R.closure_posRoots_eq_closure hΔ, hmu_eq] at hord
      have hdiff : (w₀ + (2 : ℝ) • w₁) - ((a : ℝ) • w₀ + (b : ℝ) • w₁) =
          (8 - 2 * (a : ℝ) - 3 * (b : ℝ)) • α₀ + (5 - (a : ℝ) - 2 * (b : ℝ)) • α₁ := by
        rw [hw₀_α, hw₁_α]; module
      rw [hdiff, hcl_iff] at hord
      obtain ⟨m, n, hm, hn⟩ := hord
      have hmN : m + 2 * a + 3 * b = 8 := by
        have : (m : ℝ) + 2 * (a : ℝ) + 3 * (b : ℝ) = 8 := by linarith
        exact_mod_cast this
      have hnN : n + a + 2 * b = 5 := by
        have : (n : ℝ) + (a : ℝ) + 2 * (b : ℝ) = 5 := by linarith
        exact_mod_cast this
      have hcases : (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 1) ∨
          (a = 0 ∧ b = 1) ∨ (a = 4 ∧ b = 0) ∨ (a = 3 ∧ b = 0) ∨ (a = 2 ∧ b = 0) ∨
          (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 0) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; rw [hmu_eq]; norm_num
      · right; left; rw [hmu_eq]; norm_num
      · right; right; left; rw [hmu_eq]; norm_num
      · right; right; right; left; rw [hmu_eq]; norm_num
      · right; right; right; right; left; rw [hmu_eq]; norm_num
      · right; right; right; right; right; left; rw [hmu_eq]; norm_num
      · right; right; right; right; right; right; left; rw [hmu_eq]; norm_num
      · right; right; right; right; right; right; right; left; rw [hmu_eq]; norm_num
      · right; right; right; right; right; right; right; right; left; rw [hmu_eq]; norm_num
      · right; right; right; right; right; right; right; right; right; rw [hmu_eq]; norm_num
    · have hdom_comb : ∀ a b : ℕ, R.IsDominantWeight baseG2_R3 ((a : ℝ) • w₀ + (b : ℝ) • w₁) := fun a b => by
        have h1 : ∀ n : ℕ, ∀ w, R.IsDominantWeight baseG2_R3 w → R.IsDominantWeight baseG2_R3 ((n : ℝ) • w) := by
          intro n w hw; induction n with
          | zero => simpa using R.isDominantWeight_zero
          | succ k ih => rw [Nat.cast_succ, add_smul, one_smul]; exact R.isDominantWeight_add ih hw
        exact R.isDominantWeight_add (h1 a w₀ (R.fundamentalWeight_isDominantWeight hΔ _))
          (h1 b w₁ (R.fundamentalWeight_isDominantWeight hΔ _))
      have hmem_pair : ∀ a b : ℕ, 2 * a + 3 * b ≤ 8 → a + 2 * b ≤ 5 →
          R.IsDominantWeight baseG2_R3 ((a : ℝ) • w₀ + (b : ℝ) • w₁) ∧
          R.rootOrder baseG2_R3 ((a : ℝ) • w₀ + (b : ℝ) • w₁) (w₀ + (2 : ℝ) • w₁) := by
        intro a b h1 h2
        refine ⟨hdom_comb a b, ?_⟩
        rw [HumphreysRootSystem.rootOrder, R.closure_posRoots_eq_closure hΔ,
          show (w₀ + (2 : ℝ) • w₁) - ((a : ℝ) • w₀ + (b : ℝ) • w₁) =
            ((8 - 2 * a - 3 * b : ℕ) : ℝ) • α₀ + ((5 - a - 2 * b : ℕ) : ℝ) • α₁ by
          rw [hw₀_α, hw₁_α, Nat.cast_sub (by omega : 3 * b ≤ 8 - 2 * a), Nat.cast_sub (by omega : 2 * a ≤ 8),
            Nat.cast_sub (by omega : 2 * b ≤ 5 - a), Nat.cast_sub (by omega : a ≤ 5)]
          push_cast; module]
        exact hbase_cl _ _
      rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · have h := hmem_pair 1 2 (by omega) (by omega)
        rwa [show ((1 : ℕ) : ℝ) • w₀ + ((2 : ℕ) : ℝ) • w₁ = w₀ + (2 : ℝ) • w₁ by
            simp only [Nat.cast_one, one_smul, Nat.cast_ofNat]] at h
      · have h := hmem_pair 0 2 (by omega) (by omega)
        rwa [show ((0 : ℕ) : ℝ) • w₀ + ((2 : ℕ) : ℝ) • w₁ = (2 : ℝ) • w₁ by
            simp only [Nat.cast_zero, zero_smul, zero_add, Nat.cast_ofNat]] at h
      · have h := hmem_pair 2 1 (by omega) (by omega)
        rwa [show ((2 : ℕ) : ℝ) • w₀ + ((1 : ℕ) : ℝ) • w₁ = (2 : ℝ) • w₀ + w₁ by
            simp only [Nat.cast_ofNat, Nat.cast_one, one_smul]] at h
      · have h := hmem_pair 1 1 (by omega) (by omega)
        rwa [show ((1 : ℕ) : ℝ) • w₀ + ((1 : ℕ) : ℝ) • w₁ = w₀ + w₁ by
            simp only [Nat.cast_one, one_smul]] at h
      · have h := hmem_pair 0 1 (by omega) (by omega)
        rwa [show ((0 : ℕ) : ℝ) • w₀ + ((1 : ℕ) : ℝ) • w₁ = w₁ by
            simp only [Nat.cast_zero, zero_smul, zero_add, Nat.cast_one, one_smul]] at h
      · have h := hmem_pair 4 0 (by omega) (by omega)
        rwa [show ((4 : ℕ) : ℝ) • w₀ + ((0 : ℕ) : ℝ) • w₁ = (4 : ℝ) • w₀ by
            simp only [Nat.cast_ofNat, Nat.cast_zero, zero_smul, add_zero]] at h
      · have h := hmem_pair 3 0 (by omega) (by omega)
        rwa [show ((3 : ℕ) : ℝ) • w₀ + ((0 : ℕ) : ℝ) • w₁ = (3 : ℝ) • w₀ by
            simp only [Nat.cast_ofNat, Nat.cast_zero, zero_smul, add_zero]] at h
      · have h := hmem_pair 2 0 (by omega) (by omega)
        rwa [show ((2 : ℕ) : ℝ) • w₀ + ((0 : ℕ) : ℝ) • w₁ = (2 : ℝ) • w₀ by
            simp only [Nat.cast_ofNat, Nat.cast_zero, zero_smul, add_zero]] at h
      · have h := hmem_pair 1 0 (by omega) (by omega)
        rwa [show ((1 : ℕ) : ℝ) • w₀ + ((0 : ℕ) : ℝ) • w₁ = w₀ by
            simp only [Nat.cast_one, one_smul, Nat.cast_zero, zero_smul, add_zero]] at h
      · have h := hmem_pair 0 0 (by omega) (by omega)
        rwa [show ((0 : ℕ) : ℝ) • w₀ + ((0 : ℕ) : ℝ) • w₁ = (0 : subspaceA 2) by
            simp only [Nat.cast_zero, zero_smul, add_zero]] at h

/-- **Exercise 13.12 (Humphreys §13, p. 72)**:
1. For `A₂` (`rootSystemA 2` with `baseA 2`, fundamental weights `λ₀, λ₁`, simple reflections `s₀, s₁`):
   - Explicit action of all 6 Weyl group elements `{1, s₀, s₁, s₀s₁, s₁s₀, s₀s₁s₀}` on `λ₀` and `λ₁`;
   - Exact dominant weights `μ ∈ Λ⁺` with `μ ≺ λ₀ + 3 λ₁`:
     `{λ₀ + 3 λ₁, 2 λ₀ + λ₁, 2 λ₁, λ₀}` (4 dominant weights; saturated set = union of their `W`-orbits).
2. For `G₂` (`rootSystemG2_R3` with `baseG2_R3`, fundamental weights `λ₀, λ₁`, simple reflections `s₀, s₁`):
   - Explicit action of all 12 Weyl group elements on `λ₀` and `λ₁` (`W · λ₀` has 6 weights, `W · λ₁` has 6 weights);
   - Exact dominant weights `μ ∈ Λ⁺` with `μ ≺ λ₀ + 2 λ₁`:
     `{λ₀ + 2 λ₁, 2 λ₁, 2 λ₀ + λ₁, λ₀ + λ₁, λ₁, 4 λ₀, 3 λ₀, 2 λ₀, λ₀, 0}` (10 dominant weights;
     saturated set = union of their `W`-orbits). -/
theorem exercise_13_12 :
    (let R := rootSystemA 2
     let hΔ := rootSystemA_isBase 2
     let α₀ := (baseAOrd 2 0).1
     let α₁ := (baseAOrd 2 1).1
     let w₀ := R.fundamentalWeight hΔ (baseAOrd 2 0)
     let w₁ := R.fundamentalWeight hΔ (baseAOrd 2 1)
     let s₀ := reflection α₀
     let s₁ := reflection α₁
     (s₀ w₀ = -w₀ + w₁ ∧ s₀ w₁ = w₁) ∧
     (s₁ w₀ = w₀ ∧ s₁ w₁ = w₀ - w₁) ∧
     (s₀ (s₁ w₀) = -w₀ + w₁ ∧ s₀ (s₁ w₁) = -w₀) ∧
     (s₁ (s₀ w₀) = -w₁ ∧ s₁ (s₀ w₁) = w₀ - w₁) ∧
     (s₀ (s₁ (s₀ w₀)) = -w₁ ∧ s₀ (s₁ (s₀ w₁)) = -w₀) ∧
     {mu : subspaceA 2 | R.IsDominantWeight (baseA 2) mu ∧
         R.rootOrder (baseA 2) mu (w₀ + (3 : ℝ) • w₁)} =
       {w₀ + (3 : ℝ) • w₁, (2 : ℝ) • w₀ + w₁, (2 : ℝ) • w₁, w₀}) ∧
    (let R := rootSystemG2_R3
     let hΔ := rootSystemG2_R3_isBase
     let α₀ := (baseG2_R3Ord 0).1
     let α₁ := (baseG2_R3Ord 1).1
     let w₀ := R.fundamentalWeight hΔ (baseG2_R3Ord 0)
     let w₁ := R.fundamentalWeight hΔ (baseG2_R3Ord 1)
     let s₀ := reflection α₀
     let s₁ := reflection α₁
     (s₁ w₀ = w₀ ∧ s₀ w₀ = -w₀ + w₁ ∧ s₁ (s₀ w₀) = (2 : ℝ) • w₀ - w₁ ∧
       s₀ (s₁ (s₀ w₀)) = (-2 : ℝ) • w₀ + w₁ ∧ s₁ (s₀ (s₁ (s₀ w₀))) = w₀ - w₁ ∧
       s₀ (s₁ (s₀ (s₁ (s₀ w₀)))) = -w₀) ∧
     (s₀ w₁ = w₁ ∧ s₁ w₁ = (3 : ℝ) • w₀ - w₁ ∧ s₀ (s₁ w₁) = (-3 : ℝ) • w₀ + (2 : ℝ) • w₁ ∧
       s₁ (s₀ (s₁ w₁)) = (3 : ℝ) • w₀ - (2 : ℝ) • w₁ ∧ s₀ (s₁ (s₀ (s₁ w₁))) = (-3 : ℝ) • w₀ + w₁ ∧
       s₁ (s₀ (s₁ (s₀ (s₁ w₁)))) = -w₁) ∧
     {mu : subspaceA 2 | R.IsDominantWeight baseG2_R3 mu ∧
         R.rootOrder baseG2_R3 mu (w₀ + (2 : ℝ) • w₁)} =
       {w₀ + (2 : ℝ) • w₁, (2 : ℝ) • w₁, (2 : ℝ) • w₀ + w₁, w₀ + w₁, w₁,
        (4 : ℝ) • w₀, (3 : ℝ) • w₀, (2 : ℝ) • w₀, w₀, 0}) :=
  ⟨exercise_13_12_A2, exercise_13_12_G2⟩

end Exercise13_12

/-! ## Exercise 13.13: Minimal (Minuscule) Dominant Weights (p. 72) -/

section Exercise13_13

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A dominant weight `λ ∈ Λ⁺` is **minimal** (minuscule) if `μ ∈ Λ⁺, μ ≺ λ ⟹ μ = λ`
(Humphreys §13, Exercise 13.13, p. 72). -/
def HumphreysRootSystem.IsMinimalWeight (R : HumphreysRootSystem E) (Δ : Set E) (lam : E) : Prop :=
  R.IsDominantWeight Δ lam ∧ ∀ mu, R.IsDominantWeight Δ mu → R.rootOrder Δ mu lam → mu = lam

/-- **Exercise 13.13, Part 1 (Humphreys §13, p. 72)**:
Equivalence of the three characterizations of minimal (minuscule) weights for `λ ∈ Λ⁺`:
1. `λ` is minimal (`μ ∈ Λ⁺, μ ≺ λ ⟹ μ = λ`);
2. The `W`-orbit `W · λ` is saturated (with highest weight `λ`);
3. `⟨λ, α⟩ ∈ {-1, 0, 1}` for all `α ∈ Φ`. -/
theorem HumphreysRootSystem.exercise_13_13_equiv (R : HumphreysRootSystem E)
    {Δ : Set E} (hΔ : R.IsBase Δ) {lam : E} (hlam : R.IsDominantWeight Δ lam) :
    (R.IsMinimalWeight Δ lam ↔
      R.IsSaturated (Set.range fun σ : R.weylGroup => σ.1 lam) ∧
        R.HasHighestWeight Δ (Set.range fun σ : R.weylGroup => σ.1 lam) lam) ∧
    (R.IsMinimalWeight Δ lam ↔
      ∀ α ∈ R.Φ, cartanBracket lam α = -1 ∨ cartanBracket lam α = 0 ∨ cartanBracket lam α = 1) := by
  let orb : Set E := Set.range fun σ : R.weylGroup => σ.1 lam
  -- (1) → (2):
  have h12 : R.IsMinimalWeight Δ lam → R.IsSaturated orb ∧ R.HasHighestWeight Δ orb lam := by
    intro hmin
    have hsat := R.exercise_13_10 hΔ hlam
    have heq : R.saturatedSetOf Δ lam = orb := by
      ext v; constructor
      · rintro ⟨mu, hmu, hord, σ, rfl⟩
        rw [hmin.2 mu hmu hord]; exact ⟨σ, rfl⟩
      · rintro ⟨σ, rfl⟩
        exact ⟨lam, hlam, by rw [rootOrder, sub_self]; exact AddSubmonoid.zero_mem _, σ, rfl⟩
    rwa [← heq]
  -- (2) → (3):
  have h23 : R.IsSaturated orb →
      ∀ α ∈ R.Φ, cartanBracket lam α = -1 ∨ cartanBracket lam α = 0 ∨ cartanBracket lam α = 1 := by
    intro hsat α hα
    obtain ⟨k, hk⟩ := hlam.1 α hα
    have hα_pos : 0 < ⟪α, α⟫ := real_inner_self_pos.mpr (R.ne_zero hα)
    have hnorm_sub : ∀ c : ℝ, ⟪lam - c • α, lam - c • α⟫ =
        ⟪lam, lam⟫ + c * (c - (k : ℝ)) * ⟪α, α⟫ := fun c => by
      have hinner : 2 * ⟪lam, α⟫ = (k : ℝ) * ⟪α, α⟫ := by
        rw [cartanBracket] at hk; exact (div_eq_iff hα_pos.ne').mp hk
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
      simp_rw [real_inner_comm lam α]
      linear_combination -c * hinner
    have hle1 : k ≤ 1 := by
      by_contra hgt
      have h2 : (2 : ℤ) ≤ k := by omega
      have hmem : lam - (1 : ℝ) • α ∈ orb :=
        hsat.2 lam ⟨1, rfl⟩ α hα 1 (Or.inl ⟨by omega, by rw [hk]; exact_mod_cast (show (1 : ℤ) ≤ k by omega)⟩)
      rcases hmem with ⟨σ, hσ⟩
      have hsame : ⟪lam - (1 : ℝ) • α, lam - (1 : ℝ) • α⟫ = ⟪lam, lam⟫ := by
        rw [← hσ]; exact R.weylGroup_inner σ.2 lam lam
      rw [hnorm_sub 1] at hsame
      have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2
      nlinarith
    have hge1 : -1 ≤ k := by
      by_contra hlt
      have h2 : k ≤ -2 := by omega
      have hmem : lam - (-1 : ℝ) • α ∈ orb :=
        hsat.2 lam ⟨1, rfl⟩ α hα (-1) (Or.inr ⟨by rw [hk]; exact_mod_cast (show k ≤ -1 by omega), by omega⟩)
      rcases hmem with ⟨σ, hσ⟩
      have hsame : ⟪lam - (-1 : ℝ) • α, lam - (-1 : ℝ) • α⟫ = ⟪lam, lam⟫ := by
        rw [← hσ]; exact R.weylGroup_inner σ.2 lam lam
      rw [hnorm_sub (-1)] at hsame
      have hkR : (k : ℝ) ≤ -2 := by exact_mod_cast h2
      nlinarith
    have : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl | rfl <;> simp [hk]
  -- (3) → (1):
  have h31 : (∀ α ∈ R.Φ, cartanBracket lam α = -1 ∨ cartanBracket lam α = 0 ∨ cartanBracket lam α = 1) →
      R.IsMinimalWeight Δ lam := by
    intro h3
    have horb_sat : R.IsSaturated orb := by
      refine ⟨by rintro _ ⟨σ, rfl⟩; exact R.weylGroup_mapsTo_weightLattice hlam.1, ?_⟩
      rintro _ ⟨σ, rfl⟩ α hα i hi
      have hbr : cartanBracket (σ.1 lam) α = cartanBracket lam (σ⁻¹.1 α) := by
        rw [cartanBracket, cartanBracket, ← R.weylGroup_inner σ.2 lam (σ⁻¹.1 α),
          ← R.weylGroup_inner σ.2 (σ⁻¹.1 α) (σ⁻¹.1 α)]
        have : σ.1 (σ⁻¹.1 α) = α := σ.1.apply_symm_apply α
        rw [this]
      rw [hbr] at hi
      rcases h3 (σ⁻¹.1 α) (R.weylGroup_mapsTo σ⁻¹.2 α hα) with h | h | h
      · rw [h] at hi
        have : i = 0 ∨ i = -1 := by
          rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have : i ≤ -1 := by exact_mod_cast h2
            omega
          · have : -1 ≤ i := by exact_mod_cast h1
            omega
        rcases this with rfl | rfl
        · exact ⟨σ, by simp⟩
        · refine ⟨⟨reflectionEquiv α, R.reflectionEquiv_mem_weylGroup hα⟩ * σ, ?_⟩
          change reflection α (σ.1 lam) = _
          rw [reflection_apply, hbr, h]; simp
      · rw [h] at hi
        have : i = 0 := by
          rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have : i ≤ 0 := by exact_mod_cast h2
            omega
          · have : 0 ≤ i := by exact_mod_cast h1
            omega
        exact ⟨σ, by simp [this]⟩
      · rw [h] at hi
        have : i = 0 ∨ i = 1 := by
          rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have : i ≤ 1 := by exact_mod_cast h2
            omega
          · have : 1 ≤ i := by exact_mod_cast h1
            omega
        rcases this with rfl | rfl
        · exact ⟨σ, by simp⟩
        · refine ⟨⟨reflectionEquiv α, R.reflectionEquiv_mem_weylGroup hα⟩ * σ, ?_⟩
          change reflection α (σ.1 lam) = _
          rw [reflection_apply, hbr, h]; simp
    have horb_hi : R.HasHighestWeight Δ orb lam :=
      ⟨hlam, ⟨1, rfl⟩, by rintro _ ⟨σ, rfl⟩; exact (R.lemma_13_2A hΔ).2.1 lam hlam σ⟩
    refine ⟨hlam, fun mu hmu hord => ?_⟩
    have hmu_orb : mu ∈ orb := (R.lemma_13_4B hΔ horb_sat horb_hi).1 mu hmu hord
    rcases hmu_orb with ⟨σ, hσ⟩
    exact (R.lemma_10_3B hΔ hlam.2 hmu.2 hσ).2.symm
  exact ⟨⟨h12, fun ⟨h2, _⟩ => h31 (h23 h2)⟩, ⟨fun h1 => h23 (h12 h1).1, h31⟩⟩

/-- **Exercise 13.13, Part 2 (Humphreys §13, p. 72)**:
Every coset of `Λ_r` in `Λ` contains **precisely one** minimal dominant weight `λ`. -/
theorem HumphreysRootSystem.exercise_13_13_unique_per_coset (R : HumphreysRootSystem E)
    {Δ : Set E} (hΔ : R.IsBase Δ) (q : R.fundamentalGroup) :
    ∃! lam : E, R.IsMinimalWeight Δ lam ∧
      ∃ hlam : lam ∈ R.weightLattice, QuotientAddGroup.mk ⟨lam, hlam⟩ = q := by
  have : Finite Δ := (R.finite.subset hΔ.1).to_subtype
  haveI : Fintype Δ := Fintype.ofFinite Δ
  -- Helper 1: `0 ≺ γ` for EVERY `γ ∈ Λ⁺ ∩ Λ_r` (from `Ex. 13.7` / `fundamentalWeight_nonneg_rat_coords`!).
  have hzero_le_dom_root : ∀ γ, R.IsDominantWeight Δ γ → γ ∈ R.rootLattice → R.rootOrder Δ 0 γ := by
    intro γ hγ hγr
    rw [rootOrder, sub_zero, R.closure_posRoots_eq_closure hΔ]
    have hdecomp : γ = ∑ β : Δ, ((R.baseBasis hΔ).repr γ β) • β.1 := by
      simpa [R.baseBasis_apply hΔ] using ((R.baseBasis hΔ).sum_repr γ).symm
    have hnn : ∀ β : Δ, 0 ≤ (R.baseBasis hΔ).repr γ β := fun β => by
      have hγ_w : γ = ∑ α : Δ, cartanBracket γ α.1 • R.fundamentalWeight hΔ α :=
        R.eq_sum_fundamentalWeight hΔ γ
      rw [hγ_w, map_sum, Finset.sum_apply']
      refine Finset.sum_nonneg fun α _ => ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact mul_nonneg (((R.isDominantWeight_iff_cartanBracket hΔ).mp hγ).2 α.1 α.2)
        (R.fundamentalWeight_nonneg_rat_coords hΔ α β).1
    have hint : ∀ x ∈ R.rootLattice, ∀ β : Δ, ∃ m : ℤ, (R.baseBasis hΔ).repr x β = m := by
      intro x hx β
      rw [R.rootLattice_eq_closure_base hΔ] at hx
      refine AddSubgroup.closure_induction ?_ ⟨0, by simp⟩
        (fun a b _ _ ⟨ma, hma⟩ ⟨mb, hmb⟩ => ⟨ma + mb, by rw [map_add, Finsupp.add_apply, hma, hmb]; push_cast; rfl⟩)
        (fun a _ ⟨ma, hma⟩ => ⟨-ma, by rw [map_neg, Finsupp.neg_apply, hma]; push_cast; rfl⟩) hx
      intro α hα
      rw [show α = R.baseBasis hΔ ⟨α, hα⟩ from (R.baseBasis_apply hΔ ⟨α, hα⟩).symm,
        Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
    rw [hdecomp]
    refine AddSubmonoid.sum_mem _ fun β _ => ?_
    obtain ⟨m, hm⟩ := hint γ hγr β
    have hm0 : (0 : ℤ) ≤ m := by have := hnn β; rw [hm] at this; exact_mod_cast this
    rw [hm, show (m : ℝ) = ((m.toNat : ℕ) : ℝ) by exact_mod_cast (Int.toNat_of_nonneg hm0).symm,
      Nat.cast_smul_eq_nsmul ℝ]
    exact (AddSubmonoid.closure Δ).nsmul_mem (AddSubmonoid.subset_closure β.2) m.toNat
  -- Helper 2: `rootOrder` is antisymmetric (since `Δ` is linearly independent) and transitive!
  have hord_trans : ∀ {a b c : E}, R.rootOrder Δ a b → R.rootOrder Δ b c → R.rootOrder Δ a c := by
    intro a b c hab hbc
    rw [rootOrder, R.closure_posRoots_eq_closure hΔ] at hab hbc ⊢
    rw [show c - a = (c - b) + (b - a) by abel]
    exact AddSubmonoid.add_mem _ hbc hab
  have hord_antisymm : ∀ {a b : E}, R.rootOrder Δ a b → R.rootOrder Δ b a → a = b := by
    intro a b hab hba
    rw [rootOrder, R.closure_posRoots_eq_closure hΔ] at hab hba
    have hcl_nn : ∀ x ∈ AddSubmonoid.closure Δ, ∀ β : Δ, 0 ≤ (R.baseBasis hΔ).repr x β := by
      intro x hx β
      refine AddSubmonoid.closure_induction ?_ (by simp)
        (fun _ _ _ _ ha hb => by rw [map_add, Finsupp.add_apply]; exact add_nonneg ha hb) hx
      intro γ hγ
      rw [show γ = R.baseBasis hΔ ⟨γ, hγ⟩ from (R.baseBasis_apply hΔ ⟨γ, hγ⟩).symm,
        Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs <;> norm_num
    have hsum0 : (b - a) + (a - b) = 0 := by abel
    have hrep0 : ∀ β : Δ, (R.baseBasis hΔ).repr (b - a) β = 0 := fun β => by
      have h1 := hcl_nn _ hab β
      have h2 := hcl_nn _ hba β
      have h3 : (R.baseBasis hΔ).repr (b - a) β + (R.baseBasis hΔ).repr (a - b) β = 0 := by
        rw [← Finsupp.add_apply, ← map_add, hsum0, map_zero]; rfl
      linarith
    have hba0 : b - a = 0 := (R.baseBasis hΔ).repr.injective (Finsupp.ext fun β => by
      simpa using hrep0 β)
    exact (sub_eq_zero.mp hba0).symm
  -- Existence: conjugate a representative of `q` to dominant `v⁺`, then take a minimum-norm element of
  -- the finite nonempty set `{mu ∈ Λ⁺ | mu ≺ v⁺}` (or minimum of `⟪mu, δ⟫`!)!
  refine QuotientAddGroup.induction_on q fun ⟨v, hv⟩ => ?_
  obtain ⟨v', ⟨hv'_dom, σ, hσ⟩, _⟩ := (R.lemma_13_2A hΔ).1 v hv
  have hv'_coset : (QuotientAddGroup.mk ⟨v', hv'_dom.1⟩ : R.fundamentalGroup) =
      QuotientAddGroup.mk ⟨v, hv⟩ := by
    rw [QuotientAddGroup.eq]
    change -v' + v ∈ R.rootLattice
    have h1 := R.weylGroup_sub_mem_rootLattice_of_mem_weightLattice hv σ
    rw [hσ] at h1
    have h2 := R.rootLattice.neg_mem h1
    rwa [show -(v' - v) = -v' + v by abel] at h2
  let S : Set E := {mu : E | R.IsDominantWeight Δ mu ∧ R.rootOrder Δ mu v'}
  have hS_fin : S.Finite := R.lemma_13_2B hΔ hv'_dom
  have hS_ne : S.Nonempty := ⟨v', hv'_dom, by rw [rootOrder, sub_self]; exact AddSubmonoid.zero_mem _⟩
  let δ := R.weylVector Δ
  have hδ_sdom := (R.lemma_13_3A hΔ).2
  -- Take `lam ∈ S` minimizing `⟪mu, δ⟫`!
  obtain ⟨lam, hlamS, hlam_min⟩ := hS_fin.toFinset.exists_min_image (fun mu => ⟪mu, δ⟫)
    (by rwa [Set.Finite.toFinset_nonempty])
  rw [Set.Finite.mem_toFinset] at hlamS
  have hlam_minw : R.IsMinimalWeight Δ lam := by
    refine ⟨hlamS.1, fun mu hmu hord => ?_⟩
    have hmuS : mu ∈ hS_fin.toFinset := hS_fin.mem_toFinset.mpr ⟨hmu, hord_trans hord hlamS.2⟩
    have hle : ⟪lam, δ⟫ ≤ ⟪mu, δ⟫ := hlam_min mu hmuS
    rw [rootOrder, R.closure_posRoots_eq_closure hΔ] at hord
    have hnn : 0 ≤ ⟪lam - mu, δ⟫ :=
      AddSubmonoid.closure_induction (fun α hα => by rw [real_inner_comm]; exact (hδ_sdom.2 α hα).le)
        (by simp) (fun _ _ _ _ ha hb => by rw [inner_add_left]; exact add_nonneg ha hb) hord
    have h0 : ⟪lam - mu, δ⟫ = 0 := by rw [inner_sub_left] at hnn ⊢; linarith
    -- Strongly dominant `δ` forces `lam - mu = 0`!
    have hcl_zero : ∀ x ∈ AddSubmonoid.closure Δ, ⟪x, δ⟫ = 0 → x = 0 := by
      intro x hx
      refine AddSubmonoid.closure_induction ?_ (fun _ => rfl) ?_ hx
      · intro α hα h1; have hpos := hδ_sdom.2 α hα; rw [real_inner_comm] at hpos; linarith
      · intro a b ha hb iha ihb hab
        have hnn_cl : ∀ y ∈ AddSubmonoid.closure Δ, 0 ≤ ⟪y, δ⟫ := fun y hy =>
          AddSubmonoid.closure_induction (fun α hα => by rw [real_inner_comm]; exact (hδ_sdom.2 α hα).le)
            (by simp) (fun _ _ _ _ h1 h2 => by rw [inner_add_left]; exact add_nonneg h1 h2) hy
        rw [inner_add_left] at hab
        rw [iha (by linarith [hnn_cl a ha, hnn_cl b hb]),
          ihb (by linarith [hnn_cl a ha, hnn_cl b hb]), add_zero]
    exact (sub_eq_zero.mp (hcl_zero _ hord h0)).symm
  have hlam_coset : (QuotientAddGroup.mk ⟨lam, hlamS.1.1⟩ : R.fundamentalGroup) =
      QuotientAddGroup.mk ⟨v, hv⟩ := by
    rw [← hv'_coset, QuotientAddGroup.eq]
    change -lam + v' ∈ R.rootLattice
    have h1 := hlamS.2
    rw [rootOrder, R.closure_posRoots_eq_closure hΔ] at h1
    rw [R.rootLattice_eq_closure_base hΔ, show -lam + v' = v' - lam by abel]
    exact AddSubmonoid.closure_induction (motive := fun x _ => x ∈ AddSubgroup.closure Δ)
      (fun x hx => AddSubgroup.subset_closure hx) (AddSubgroup.zero_mem _)
      (fun _ _ _ _ ha hb => AddSubgroup.add_mem _ ha hb) h1
  refine ⟨lam, ⟨hlam_minw, hlamS.1.1, hlam_coset⟩, ?_⟩
  -- Uniqueness: choose `mu' ∈ W · mu` minimizing `‖lam - mu'‖²`!
  rintro mu ⟨hmu_min, hmu_W, hmu_coset⟩
  have hdiff_r : lam - mu ∈ R.rootLattice := by
    have hq : (QuotientAddGroup.mk ⟨mu, hmu_W⟩ : R.fundamentalGroup) =
        QuotientAddGroup.mk ⟨lam, hlamS.1.1⟩ := hmu_coset.trans hlam_coset.symm
    rw [QuotientAddGroup.eq] at hq
    change -mu + lam ∈ R.rootLattice at hq
    rwa [show -mu + lam = lam - mu by abel] at hq
  haveI : Fintype R.weylGroup := Fintype.ofFinite R.weylGroup
  obtain ⟨τ, _, hτ_min⟩ := Finset.univ.exists_min_image
    (fun w : R.weylGroup => ⟪lam - w.1 mu, lam - w.1 mu⟫) ⟨1, Finset.mem_univ 1⟩
  let mu' := τ.1 mu
  -- For every `α ∈ Φ`, `⟨lam, α⟩ * ⟨mu', α⟩ ≥ 0`, hence `⟨lam - mu', α⟩ ∈ {-1, 0, 1}`!
  have hbr_lam := (R.exercise_13_13_equiv hΔ hlamS.1).2.mp hlam_minw
  have hbr_mu := (R.exercise_13_13_equiv hΔ hmu_min.1).2.mp hmu_min
  have hbr_mu' : ∀ α ∈ R.Φ, cartanBracket mu' α = -1 ∨ cartanBracket mu' α = 0 ∨ cartanBracket mu' α = 1 := by
    intro α hα
    have h1 : cartanBracket mu' α = cartanBracket mu (τ⁻¹.1 α) := by
      rw [cartanBracket, cartanBracket, ← R.weylGroup_inner τ.2 mu (τ⁻¹.1 α),
        ← R.weylGroup_inner τ.2 (τ⁻¹.1 α) (τ⁻¹.1 α)]
      have : τ.1 (τ⁻¹.1 α) = α := τ.1.apply_symm_apply α
      rw [this]
    rw [h1]; exact hbr_mu _ (R.weylGroup_mapsTo τ⁻¹.2 α hα)
  have hbr_diff : ∀ α ∈ R.Φ,
      cartanBracket (lam - mu') α = -1 ∨ cartanBracket (lam - mu') α = 0 ∨ cartanBracket (lam - mu') α = 1 := by
    intro α hα
    let s : R.weylGroup := ⟨reflectionEquiv α, R.reflectionEquiv_mem_weylGroup hα⟩
    have hle := hτ_min (s * τ) (Finset.mem_univ _)
    have hnorm_diff : ⟪lam - (s * τ).1 mu, lam - (s * τ).1 mu⟫ - ⟪lam - mu', lam - mu'⟫ =
        cartanBracket mu' α * cartanBracket lam α * ⟪α, α⟫ := by
      have hst : (s * τ).1 mu = mu' - cartanBracket mu' α • α := by
        change reflection α mu' = _; rw [reflection_apply]
      have hα_pos : 0 < ⟪α, α⟫ := real_inner_self_pos.mpr (R.ne_zero hα)
      have h2l : 2 * ⟪lam, α⟫ = cartanBracket lam α * ⟪α, α⟫ := by
        rw [cartanBracket]; exact (div_mul_cancel₀ _ hα_pos.ne').symm
      have h2m : 2 * ⟪mu', α⟫ = cartanBracket mu' α * ⟪α, α⟫ := by
        rw [cartanBracket]; exact (div_mul_cancel₀ _ hα_pos.ne').symm
      rw [hst, show lam - (mu' - cartanBracket mu' α • α) = (lam - mu') + cartanBracket mu' α • α by abel,
        inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right]
      simp_rw [real_inner_comm (lam - mu') α, inner_sub_left]
      linear_combination cartanBracket mu' α * h2l - cartanBracket mu' α * h2m
    have hα_pos : 0 < ⟪α, α⟫ := real_inner_self_pos.mpr (R.ne_zero hα)
    have hprod_nn : 0 ≤ cartanBracket mu' α * cartanBracket lam α := by nlinarith
    rw [cartanBracket_sub_left]
    rcases hbr_lam α hα with h1 | h1 | h1 <;> rcases hbr_mu' α hα with h2 | h2 | h2 <;>
      (rw [h1, h2] at hprod_nn ⊢; first | linarith | norm_num)
  -- Conjugate `lam - mu' ∈ R.rootLattice` to dominant `γ = w (lam - mu') ∈ Λ⁺ ∩ Λ_r`!
  have hdiff'_r : lam - mu' ∈ R.rootLattice := by
    have h1 := R.weylGroup_sub_mem_rootLattice_of_mem_weightLattice hmu_W τ
    have h2 : lam - mu' = (lam - mu) - (mu' - mu) := by abel
    rw [h2]; exact R.rootLattice.sub_mem hdiff_r h1
  obtain ⟨γ, ⟨hγ_dom, w, hw⟩, _⟩ := (R.lemma_13_2A hΔ).1 (lam - mu') (R.rootLattice_le_weightLattice hdiff'_r)
  have hγ_r : γ ∈ R.rootLattice := hw ▸ R.autGroup_mapsTo_rootLattice (g := ⟨w.1, R.weylGroup_le_autGroup w.2⟩) hdiff'_r
  have hγ_min : R.IsMinimalWeight Δ γ := by
    rw [(R.exercise_13_13_equiv hΔ hγ_dom).2]
    intro α hα
    rw [← hw]
    have h1 : cartanBracket (w.1 (lam - mu')) α = cartanBracket (lam - mu') (w⁻¹.1 α) := by
      rw [cartanBracket, cartanBracket, ← R.weylGroup_inner w.2 (lam - mu') (w⁻¹.1 α),
        ← R.weylGroup_inner w.2 (w⁻¹.1 α) (w⁻¹.1 α)]
      have : w.1 (w⁻¹.1 α) = α := w.1.apply_symm_apply α
      rw [this]
    rw [h1]; exact hbr_diff _ (R.weylGroup_mapsTo w⁻¹.2 α hα)
  have hγ0 : γ = 0 := (hγ_min.2 0 R.isDominantWeight_zero (hzero_le_dom_root γ hγ_dom hγ_r)).symm
  have hlam_eq_mu' : lam = mu' := by
    have : w.1 (lam - mu') = 0 := hw.trans hγ0
    exact sub_eq_zero.mp (w.1.injective (this.trans (map_zero w.1).symm))
  exact (R.lemma_10_3B hΔ hmu_min.1.2 hlamS.1.2 (hlam_eq_mu'.symm : τ.1 mu = lam)).2

/-- Key criterion for Part 3 of Exercise 13.13:
For an irreducible root system `R` with base `Δ` and dual highest root `β^∨ = ∑_{α : Δ} c_α α^∨`
(in `R.dual` with base `Δ^∨ = corootVec '' Δ`), a fundamental dominant weight `λ_α` is minimal
if and only if `c_α = 1`! -/
lemma HumphreysRootSystem.isMinimalWeight_fundamentalWeight_iff_dual_highestRoot_coeff_eq_one
    (R : HumphreysRootSystem E) (hirr : R.IsIrreducible) {Δ : Set E} (hΔ : R.IsBase Δ) [Fintype Δ]
    (α : Δ) :
    let hΔdual : R.dual.IsBase (corootVec '' Δ) := (R.exercise_10_1 hΔ).1
    let hirr_dual : R.dual.IsIrreducible := (R.exercise_10_11 hirr hΔ).1
    ∀ βdual : E, βdual ∈ R.dual.Φ → (∀ γ ∈ R.dual.Φ, R.dual.rootOrder (corootVec '' Δ) γ βdual) →
      (R.IsMinimalWeight Δ (R.fundamentalWeight hΔ α) ↔ ⟪R.fundamentalWeight hΔ α, βdual⟫ = 1) := by
  intro hΔdual hirr_dual βdual hβdual hβdual_max
  rw [(R.exercise_13_13_equiv hΔ (R.fundamentalWeight_isDominantWeight hΔ α)).2]
  have hinner_eq : ∀ γ : E, cartanBracket (R.fundamentalWeight hΔ α) γ =
      ⟪R.fundamentalWeight hΔ α, corootVec γ⟫ := fun γ => by
    rw [cartanBracket, corootVec, real_inner_smul_right]; ring
  have hcl_nn : ∀ x ∈ AddSubmonoid.closure (corootVec '' Δ), 0 ≤ ⟪R.fundamentalWeight hΔ α, x⟫ := by
    intro x hx
    refine AddSubmonoid.closure_induction ?_ (by simp)
      (fun _ _ _ _ ha hb => by rw [inner_add_right]; exact add_nonneg ha hb) hx
    rintro _ ⟨γ, hγ, rfl⟩
    rw [R.inner_fundamentalWeight_corootVec hΔ α ⟨γ, hγ⟩]; split_ifs <;> norm_num
  have hβ_ge1 : 1 ≤ ⟪R.fundamentalWeight hΔ α, βdual⟫ := by
    have hcor : corootVec α.1 ∈ R.dual.Φ := ⟨α.1, hΔ.1 α.2, rfl⟩
    have hord := hβdual_max (corootVec α.1) hcor
    rw [rootOrder, R.dual.closure_posRoots_eq_closure hΔdual] at hord
    have hnn := hcl_nn _ hord
    rw [inner_sub_right, R.inner_fundamentalWeight_corootVec hΔ α α, if_pos rfl] at hnn
    linarith
  constructor
  · intro hmin
    rcases hβdual with ⟨β, hβΦ, rfl⟩
    rcases hmin β hβΦ with h | h | h
    · rw [hinner_eq] at h; linarith
    · rw [hinner_eq] at h; linarith
    · rw [hinner_eq] at h; exact h
  · intro h1 γ hγ
    rw [hinner_eq γ]
    -- Every `corootVec γ ∈ R.dual.Φ` is either in `posRoots` or `negRoots` of `R.dual`!
    have hcor : corootVec γ ∈ R.dual.Φ := ⟨γ, hγ, rfl⟩
    have hint : ∃ m : ℤ, ⟪R.fundamentalWeight hΔ α, corootVec γ⟫ = m := by
      rw [← hinner_eq]; exact R.fundamentalWeight_mem_weightLattice hΔ α γ hγ
    obtain ⟨m, hm⟩ := hint
    have hun : corootVec γ ∈ R.dual.posRoots (corootVec '' Δ) ∪ R.dual.negRoots (corootVec '' Δ) := by
      rw [R.dual.posRoots_union_negRoots hΔdual]; exact hcor
    rcases hun with hpos | hneg
    · have hlo : 0 ≤ ⟪R.fundamentalWeight hΔ α, corootVec γ⟫ := hcl_nn _ hpos.2
      have hord := hβdual_max (corootVec γ) hcor
      rw [rootOrder, R.dual.closure_posRoots_eq_closure hΔdual] at hord
      have hhi : ⟪R.fundamentalWeight hΔ α, corootVec γ⟫ ≤ 1 := by
        have hnn := hcl_nn _ hord; rw [inner_sub_right, h1] at hnn; linarith
      have hm_bounds : (0 : ℤ) ≤ m ∧ m ≤ 1 := ⟨by rw [hm] at hlo; exact_mod_cast hlo,
        by rw [hm] at hhi; exact_mod_cast hhi⟩
      have : m = 0 ∨ m = 1 := by omega
      rcases this with rfl | rfl <;> simp [hm]
    · have hpos : -(corootVec γ) ∈ R.dual.posRoots (corootVec '' Δ) :=
        ⟨R.dual.neg_mem hneg.1, hneg.2⟩
      have hlo : 0 ≤ ⟪R.fundamentalWeight hΔ α, -(corootVec γ)⟫ := hcl_nn _ hpos.2
      have hord := hβdual_max (-(corootVec γ)) hpos.1
      rw [rootOrder, R.dual.closure_posRoots_eq_closure hΔdual] at hord
      have hhi : ⟪R.fundamentalWeight hΔ α, -(corootVec γ)⟫ ≤ 1 := by
        have hnn := hcl_nn _ hord; rw [inner_sub_right, h1] at hnn; linarith
      rw [inner_neg_right, hm] at hlo hhi
      have hm_bounds : (-1 : ℤ) ≤ m ∧ m ≤ 0 := ⟨by exact_mod_cast (show (-1 : ℝ) ≤ (m : ℝ) by linarith),
        by exact_mod_cast (show (m : ℝ) ≤ 0 by linarith)⟩
      have : m = -1 ∨ m = 0 := by omega
      rcases this with rfl | rfl <;> simp [hm]

/-- Helper: transporting `IsMinimalWeight` along a `RootSystemIso` sending `Δ₁` to `Δ₂`. -/
lemma isMinimalWeight_of_iso {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {R₁ : HumphreysRootSystem E₁} {R₂ : HumphreysRootSystem E₂}
    (ϕ : RootSystemIso R₁ R₂) {Δ₁ : Set E₁} (hΔ₁ : R₁.IsBase Δ₁)
    (hΔ₂ : R₂.IsBase ((ϕ.toLinearEquiv : E₁ → E₂) '' Δ₁)) {lam : E₁}
    (hlam : R₁.IsDominantWeight Δ₁ lam) :
    R₁.IsMinimalWeight Δ₁ lam ↔ R₂.IsMinimalWeight ((ϕ.toLinearEquiv : E₁ → E₂) '' Δ₁) (ϕ.toLinearEquiv lam) := by
  have hbr_all : ∀ v : E₁, ∀ α ∈ R₁.Φ, cartanBracket (ϕ.toLinearEquiv v) (ϕ.toLinearEquiv α) = cartanBracket v α := by
    intro v α hα
    let f₁ : E₁ →ₗ[ℝ] ℝ :=
      { toFun := fun x => cartanBracket (ϕ.toLinearEquiv x) (ϕ.toLinearEquiv α)
        map_add' := fun a b => by rw [map_add, cartanBracket_add_left]
        map_smul' := fun r a => by rw [map_smul, cartanBracket_smul_left]; rfl }
    let f₂ : E₁ →ₗ[ℝ] ℝ :=
      { toFun := fun x => cartanBracket x α
        map_add' := fun a b => cartanBracket_add_left a b α
        map_smul' := fun r a => by rw [cartanBracket_smul_left]; rfl }
    have heq : f₁ = f₂ := LinearMap.ext_on (s := R₁.Φ) R₁.span_eq_top fun β hβ => ϕ.map_cartanBracket α hα β hβ
    exact congrArg (fun f : E₁ →ₗ[ℝ] ℝ => f v) heq
  have hdom₂ : R₂.IsDominantWeight ((ϕ.toLinearEquiv : E₁ → E₂) '' Δ₁) (ϕ.toLinearEquiv lam) := by
    rw [R₂.isDominantWeight_iff_nat hΔ₂]
    rintro _ ⟨α, hα, rfl⟩
    rw [hbr_all lam α (hΔ₁.1 hα)]
    exact (R₁.isDominantWeight_iff_nat hΔ₁).mp hlam α hα
  rw [(R₁.exercise_13_13_equiv hΔ₁ hlam).2, (R₂.exercise_13_13_equiv hΔ₂ hdom₂).2]
  constructor
  · intro h β hβ
    rw [← ϕ.image_roots] at hβ
    rcases hβ with ⟨α, hα, rfl⟩
    rw [hbr_all lam α hα]; exact h α hα
  · intro h α hα
    rw [← hbr_all lam α hα]
    exact h (ϕ.toLinearEquiv α) (by rw [← ϕ.image_roots]; exact ⟨α, hα, rfl⟩)

/-- **Exercise 13.13, Part 3 (Classification of Nonzero Minimal Weights, Humphreys §13, p. 72)**:
Complete determination of all nonzero minimal (minuscule) dominant weights for every irreducible
root system (in Bourbaki / Table 1 numbering, 0-indexed `Fin ℓ`):
- `A_ℓ` (`ℓ ≥ 1`): `{λ₀, …, λ_{ℓ-1}}` (all `ℓ` fundamental dominant weights);
- `B_ℓ` (`ℓ ≥ 2`): `{λ_{ℓ-1}}` (1-indexed: `λ_ℓ`);
- `C_ℓ` (`ℓ ≥ 2`): `{λ₀}` (1-indexed: `λ₁`);
- `D_ℓ` (`ℓ ≥ 4`): `{λ₀, λ_{ℓ-2}, λ_{ℓ-1}}` (1-indexed: `λ₁, λ_{ℓ-1}, λ_ℓ`);
- `E₆`: `{λ₀, λ₅}` (1-indexed: `λ₁, λ₆`);
- `E₇`: `{λ₆}` (1-indexed: `λ₇`);
- `E₈, F₄, G₂`: `∅` (none — `0` is the only minimal weight since `Λ = Λ_r`). -/
theorem exercise_13_13_classification :
    -- Helper notation: `{lam ≠ 0 | R.IsMinimalWeight Δ lam}` for all 9 irreducible models!
    -- 1. `A_ℓ` (`ℓ ≥ 1`): all `λ_i` (`i : Fin ℓ`)
    (∀ (ℓ : ℕ) (_hℓ : 1 ≤ ℓ),
      {lam : subspaceA ℓ | lam ≠ 0 ∧ (rootSystemA ℓ).IsMinimalWeight (baseA ℓ) lam} =
        Set.range fun i : Fin ℓ => (rootSystemA ℓ).fundamentalWeight (rootSystemA_isBase ℓ) (baseAOrd ℓ i)) ∧
    -- 2. `B_ℓ` (`ℓ ≥ 2`): `{λ_{ℓ-1}}`
    (∀ (ℓ : ℕ) (hℓ : 2 ≤ ℓ),
      {lam : EuclideanSpace ℝ (Fin ℓ) | lam ≠ 0 ∧ (rootSystemB ℓ).IsMinimalWeight (baseB ℓ) lam} =
        {(rootSystemB ℓ).fundamentalWeight (rootSystemB_isBase ℓ) (baseBOrd ℓ ⟨ℓ - 1, by omega⟩)}) ∧
    -- 3. `C_ℓ` (`ℓ ≥ 2`): `{λ₀}`
    (∀ (ℓ : ℕ) (hℓ : 2 ≤ ℓ),
      {lam : EuclideanSpace ℝ (Fin ℓ) | lam ≠ 0 ∧ (rootSystemC ℓ).IsMinimalWeight (baseC ℓ) lam} =
        {(rootSystemC ℓ).fundamentalWeight (rootSystemC_isBase ℓ) (baseCOrd ℓ ⟨0, by omega⟩)}) ∧
    -- 4. `D_ℓ` (`ℓ ≥ 4`): `{λ₀, λ_{ℓ-2}, λ_{ℓ-1}}`
    (∀ (ℓ : ℕ) (hℓ : 4 ≤ ℓ),
      {lam : EuclideanSpace ℝ (Fin ℓ) | lam ≠ 0 ∧
          (rootSystemD ℓ (by omega)).IsMinimalWeight (baseD ℓ (by omega)) lam} =
        {(rootSystemD ℓ (by omega)).fundamentalWeight (rootSystemD_isBase ℓ (by omega))
            (baseDOrd ℓ (by omega) ⟨0, by omega⟩),
         (rootSystemD ℓ (by omega)).fundamentalWeight (rootSystemD_isBase ℓ (by omega))
            (baseDOrd ℓ (by omega) ⟨ℓ - 2, by omega⟩),
         (rootSystemD ℓ (by omega)).fundamentalWeight (rootSystemD_isBase ℓ (by omega))
            (baseDOrd ℓ (by omega) ⟨ℓ - 1, by omega⟩)}) ∧
    -- 5. `E₆`: `{λ₀, λ₅}`
    ({lam : subspaceE6 | lam ≠ 0 ∧ rootSystemE6.IsMinimalWeight baseE6 lam} =
      {rootSystemE6.fundamentalWeight rootSystemE6_isBase (baseE6Ord 0),
       rootSystemE6.fundamentalWeight rootSystemE6_isBase (baseE6Ord 5)}) ∧
    -- 6. `E₇`: `{λ₆}`
    ({lam : subspaceE7 | lam ≠ 0 ∧ rootSystemE7.IsMinimalWeight baseE7 lam} =
      {rootSystemE7.fundamentalWeight rootSystemE7_isBase (baseE7Ord 6)}) ∧
    -- 7. `E₈`: `∅`
    ({lam : EuclideanSpace ℝ (Fin 8) | lam ≠ 0 ∧ rootSystemE8.IsMinimalWeight baseE8 lam} = ∅) ∧
    -- 8. `F₄`: `∅`
    ({lam : EuclideanSpace ℝ (Fin 4) | lam ≠ 0 ∧ rootSystemF4.IsMinimalWeight baseF4 lam} = ∅) ∧
    -- 9. `G₂`: `∅`
    ({lam : subspaceA 2 | lam ≠ 0 ∧ rootSystemG2_R3.IsMinimalWeight baseG2_R3 lam} = ∅) := by
  -- Universal counting helper: if a finite set `T ⊆ {lam ≠ 0 | R.IsMinimalWeight Δ lam}` consists of
  -- elements in pairwise-distinct NONZERO cosets of `Λ_r` and `T.ncard = Nat.card R.fundamentalGroup - 1`,
  -- then `{lam ≠ 0 | R.IsMinimalWeight Δ lam} = T`!!
  have hcount : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (R : HumphreysRootSystem E) {Δ : Set E} (hΔ : R.IsBase Δ) (T : Set E),
      T.Finite →
      (∀ x ∈ T, x ≠ 0 ∧ R.IsMinimalWeight Δ x) →
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → x - y ∉ R.rootLattice) →
      T.ncard + 1 = Nat.card R.fundamentalGroup →
      {lam : E | lam ≠ 0 ∧ R.IsMinimalWeight Δ lam} = T := by
    intro E _ _ _ R Δ hΔ T hTfin hTmin hTdist hTcard
    haveI : Finite R.fundamentalGroup := R.finite_fundamentalGroup
    have h0_min : R.IsMinimalWeight Δ 0 := by
      refine ⟨R.isDominantWeight_zero, fun mu hmu hord => ?_⟩
      -- Every dominant weight `mu ≺ 0` has `‖mu‖ ≤ ‖0‖ = 0`!
      rw [HumphreysRootSystem.rootOrder, R.closure_posRoots_eq_closure hΔ, zero_sub] at hord
      have hnn : 0 ≤ ⟪mu, -mu⟫ :=
        AddSubmonoid.closure_induction (fun α hα => hmu.2 α hα) (by simp)
          (fun _ _ _ _ ha hb => by rw [inner_add_right]; exact add_nonneg ha hb) hord
      rw [inner_neg_right] at hnn
      exact inner_self_eq_zero.mp (le_antisymm (by linarith) real_inner_self_nonneg)
    -- Map `T ∪ {0}` injectively into `R.fundamentalGroup`:
    let S : Set E := insert 0 T
    have h0_notT : (0 : E) ∉ T := fun h => (hTmin 0 h).1 rfl
    have hS_fin : S.Finite := hTfin.insert 0
    have hS_min : ∀ x ∈ S, R.IsMinimalWeight Δ x := by
      rintro x (rfl | hx); exact h0_min; exact (hTmin x hx).2
    let φ : S → R.fundamentalGroup := fun x => QuotientAddGroup.mk ⟨x.1, (hS_min x.1 x.2).1.1⟩
    have hφ_inj : Function.Injective φ := by
      intro x y hxy
      apply Subtype.ext
      rcases x.2 with hx0 | hxT <;> rcases y.2 with hy0 | hyT
      · exact hx0.trans hy0.symm
      · exfalso
        have huniq := R.exercise_13_13_unique_per_coset hΔ (φ x)
        have h1 : x.1 = y.1 := (huniq.choose_spec.2 x.1 ⟨hS_min x.1 x.2, _, rfl⟩).trans
          (huniq.choose_spec.2 y.1 ⟨hS_min y.1 y.2, _, hxy.symm⟩).symm
        exact (hTmin y.1 hyT).1 (h1.symm.trans hx0)
      · exfalso
        have huniq := R.exercise_13_13_unique_per_coset hΔ (φ x)
        have h1 : x.1 = y.1 := (huniq.choose_spec.2 x.1 ⟨hS_min x.1 x.2, _, rfl⟩).trans
          (huniq.choose_spec.2 y.1 ⟨hS_min y.1 y.2, _, hxy.symm⟩).symm
        exact (hTmin x.1 hxT).1 (h1.trans hy0)
      · by_contra hne
        rw [QuotientAddGroup.eq] at hxy
        change -x.1 + y.1 ∈ R.rootLattice at hxy
        have hneg := R.rootLattice.neg_mem hxy
        rw [show -(-x.1 + y.1) = x.1 - y.1 by abel] at hneg
        exact hTdist x.1 hxT y.1 hyT hne hneg
    have hS_card : Nat.card S = Nat.card R.fundamentalGroup := by
      rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem h0_notT hTfin, hTcard]
    haveI : Finite S := hS_fin.to_subtype
    haveI : Fintype S := hS_fin.fintype
    haveI : Fintype R.fundamentalGroup := Fintype.ofFinite R.fundamentalGroup
    have hS_card' : Fintype.card S = Fintype.card R.fundamentalGroup := by
      rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hS_card
    have hφ_surj : Function.Surjective φ :=
      ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hS_card'⟩).2
    ext lam
    constructor
    · rintro ⟨hlam0, hlam_min⟩
      obtain ⟨⟨x, hxS⟩, hx_eq⟩ := hφ_surj (QuotientAddGroup.mk ⟨lam, hlam_min.1.1⟩)
      have huniq := R.exercise_13_13_unique_per_coset hΔ (QuotientAddGroup.mk ⟨lam, hlam_min.1.1⟩)
      have hlam_x : lam = x := (huniq.choose_spec.2 lam ⟨hlam_min, hlam_min.1.1, rfl⟩).trans
        (huniq.choose_spec.2 x ⟨hS_min x hxS, _, hx_eq⟩).symm
      rw [hlam_x] at hlam0 ⊢
      rcases hxS with rfl | hxT
      · exact absurd rfl hlam0
      · exact hxT
    · exact hTmin lam
  -- Helper: `λ_α ≠ 0` for every `α : Δ`!
  have hw_ne0 : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (R : HumphreysRootSystem E) {Δ : Set E} (hΔ : R.IsBase Δ) (α : Δ),
      R.fundamentalWeight hΔ α ≠ 0 := by
    intro E _ _ _ R Δ hΔ α h0
    have := R.cartanBracket_fundamentalWeight hΔ α α
    rw [h0, cartanBracket, inner_zero_left, mul_zero, zero_div, if_pos rfl] at this; norm_num at this
  -- Helper: for simply-laced models where all roots have squared length `2`, `corootVec γ = γ`!
  have hcor_eq_self : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (γ : E),
      ⟪γ, γ⟫ = 2 → corootVec γ = γ := fun γ h2 => by
    rw [corootVec, h2, div_self (by norm_num), one_smul]
  -- Helper for `E₈, F₄, G₂`: when `Nat.card R.fundamentalGroup = 1`, no nonzero minimal weight exists!
  have hcard1_empty : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (R : HumphreysRootSystem E) {Δ : Set E} (hΔ : R.IsBase Δ),
      Nat.card R.fundamentalGroup = 1 →
      {lam : E | lam ≠ 0 ∧ R.IsMinimalWeight Δ lam} = ∅ := by
    intro E _ _ _ R Δ hΔ h1
    exact hcount R hΔ ∅ Set.finite_empty (fun _ h => False.elim h) (fun _ h => False.elim h) (by simp [h1])
  -- Elementary `ℤ`-square helpers (avoids `nlinarith` over `ℤ`):
  have hint_sq_ge_one : ∀ n : ℤ, n ≠ 0 → 1 ≤ n ^ 2 := fun n hn => by
    rcases lt_or_gt_of_ne hn with h | h
    · have : n ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ n := by omega
      nlinarith
  have hint_sq_le_two : ∀ n : ℤ, n ^ 2 ≤ 2 → n = -1 ∨ n = 0 ∨ n = 1 := fun n h => by
    have h1 : -1 ≤ n := by
      by_contra hlt
      have : n ≤ -2 := by omega
      nlinarith
    have h2 : n ≤ 1 := by
      by_contra hgt
      have : 2 ≤ n := by omega
      nlinarith
    omega
  have hint_sq_le_four : ∀ n : ℤ, n ^ 2 ≤ 4 → -2 ≤ n ∧ n ≤ 2 := fun n h => by
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have : n ≤ -3 := by omega
      nlinarith
    · by_contra hgt
      have : 3 ≤ n := by omega
      nlinarith
  have hint_abs_le_sq : ∀ n : ℤ, |n| ≤ n ^ 2 := fun n => by
    rcases le_or_gt 0 n with h | h
    · rw [abs_of_nonneg h]
      by_cases h0 : n = 0
      · simp [h0]
      · have : 1 ≤ n := by omega
        nlinarith
    · rw [abs_of_neg h]
      have : n ≤ -1 := by omega
      nlinarith
  -- Helper for checking `R.IsMinimalWeight Δ λ_i` via `∀ α ∈ R.Φ, ⟨λ_i, α⟩ ∈ {-1, 0, 1}`!
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. `A_ℓ` (`ℓ ≥ 1`):
    intro ℓ hℓ
    let R := rootSystemA ℓ
    let hΔ := rootSystemA_isBase ℓ
    let ord := baseAOrd ℓ
    have hmin : ∀ i : Fin ℓ, R.IsMinimalWeight (baseA ℓ) (R.fundamentalWeight hΔ (ord i)) := by
      intro i
      rw [(R.exercise_13_13_equiv hΔ (R.fundamentalWeight_isDominantWeight hΔ (ord i))).2]
      rintro _ ⟨a, b, hab, rfl⟩
      -- Explicit formula for `λ_i` in `subspaceA ℓ`: `⟪λ_i, ε_a - ε_b⟫ = (if a ≤ i then 1 else 0) - (if b ≤ i then 1 else 0)`!
      let uVec : EuclideanSpace ℝ (Fin (ℓ + 1)) := WithLp.toLp 2 fun k : Fin (ℓ + 1) =>
        if k.1 ≤ i.1 then ((ℓ - i.1 : ℕ) : ℝ) / ((ℓ : ℝ) + 1)
        else -(((i.1 + 1 : ℕ) : ℝ) / ((ℓ : ℝ) + 1))
      have hu_mem : uVec ∈ subspaceA ℓ := by
        rw [mem_subspaceA_iff]
        have hpos : (ℓ : ℝ) + 1 ≠ 0 := by positivity
        have hsplit : ∑ k : Fin (ℓ + 1), uVec k =
            (∑ _k ∈ Finset.univ.filter (fun k : Fin (ℓ + 1) => k.1 ≤ i.1), ((ℓ - i.1 : ℕ) : ℝ) / ((ℓ : ℝ) + 1)) +
            (∑ _k ∈ Finset.univ.filter (fun k : Fin (ℓ + 1) => ¬ k.1 ≤ i.1), -(((i.1 + 1 : ℕ) : ℝ) / ((ℓ : ℝ) + 1))) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (ℓ + 1) => k.1 ≤ i.1)]
          congr 1
          · refine Finset.sum_congr rfl fun k hk => by simp [uVec, (Finset.mem_filter.mp hk).2]
          · refine Finset.sum_congr rfl fun k hk => by simp [uVec, (Finset.mem_filter.mp hk).2]
        have hc1 : (Finset.univ.filter (fun k : Fin (ℓ + 1) => k.1 ≤ i.1)).card = i.1 + 1 := by
          have : (Finset.univ.filter (fun k : Fin (ℓ + 1) => k.1 ≤ i.1)).image Fin.val = Finset.range (i.1 + 1) := by
            ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
            constructor
            · rintro ⟨k, hk, rfl⟩; omega
            · intro hm; exact ⟨⟨m, by have := i.2; omega⟩, by dsimp; omega, rfl⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, this, Finset.card_range]
        have hc2 : (Finset.univ.filter (fun k : Fin (ℓ + 1) => ¬ k.1 ≤ i.1)).card = ℓ - i.1 := by
          have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (ℓ + 1))))
            (fun k : Fin (ℓ + 1) => k.1 ≤ i.1)
          rw [Finset.card_univ, Fintype.card_fin, hc1] at htot; omega
        rw [hsplit, Finset.sum_const, Finset.sum_const, hc1, hc2, nsmul_eq_mul, nsmul_eq_mul]
        field_simp [hpos]; ring
      let u : subspaceA ℓ := ⟨uVec, hu_mem⟩
      have hu_br : ∀ a' b' : Fin (ℓ + 1), a' ≠ b' →
          cartanBracket u (rootVecA ℓ a' b') =
            (if a'.1 ≤ i.1 then (1 : ℝ) else 0) - (if b'.1 ≤ i.1 then 1 else 0) := by
        intro a' b' hab'
        have hn : ⟪rootVecA ℓ a' b', rootVecA ℓ a' b'⟫ = 2 := by
          change ⟪stdVec (ℓ + 1) a' - stdVec (ℓ + 1) b', stdVec (ℓ + 1) a' - stdVec (ℓ + 1) b'⟫ = 2
          rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec]
          simp [hab', hab'.symm]; norm_num
        rw [cartanBracket, hn, show ⟪u, rootVecA ℓ a' b'⟫ = uVec a' - uVec b' by
          change ⟪uVec, stdVec (ℓ + 1) a' - stdVec (ℓ + 1) b'⟫ = _
          rw [inner_sub_right, inner_stdVec_right, inner_stdVec_right]]
        have hpos : (ℓ : ℝ) + 1 ≠ 0 := by positivity
        have hsub : ((ℓ - i.1 : ℕ) : ℝ) = (ℓ : ℝ) - (i.1 : ℝ) := by rw [Nat.cast_sub (by have := i.2; omega)]
        simp only [uVec]
        split_ifs <;> ((try rw [hsub]); push_cast; field_simp [hpos]; ring)
      have hu_eq : u = R.fundamentalWeight hΔ (ord i) := by
        refine R.fundamentalWeight_unique hΔ fun β => ?_
        let j := ord.symm β
        have hβ : β = ord j := (ord.apply_symm_apply β).symm
        rw [hβ]
        have hne : j.castSucc ≠ j.succ := fun h => by have := congrArg Fin.val h; simp at this
        change cartanBracket u (rootVecA ℓ j.castSucc j.succ) = _
        rw [hu_br j.castSucc j.succ hne]
        by_cases hij : i = j
        · subst hij; simp [Fin.val_castSucc, Fin.val_succ]
        · have hne' : ord i ≠ ord j := fun h => hij (ord.injective h)
          have hval_ne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
          rw [if_neg hne']
          simp only [Fin.val_castSucc, Fin.val_succ]
          split_ifs <;> first | omega | norm_num
      rw [← hu_eq, hu_br a b hab]
      split_ifs <;> norm_num
    refine hcount R hΔ _ (Set.finite_range _) ?_ ?_ ?_
    · rintro _ ⟨i, rfl⟩; exact ⟨hw_ne0 R hΔ (ord i), hmin i⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hsub
      have hij : i ≠ j := fun h => hne (by rw [h])
      have hq : (QuotientAddGroup.mk ⟨R.fundamentalWeight hΔ (ord i),
          R.fundamentalWeight_mem_weightLattice hΔ _⟩ : R.fundamentalGroup) =
        QuotientAddGroup.mk ⟨R.fundamentalWeight hΔ (ord j),
          R.fundamentalWeight_mem_weightLattice hΔ _⟩ := by
        rw [QuotientAddGroup.eq]
        change -(R.fundamentalWeight hΔ (ord i)) + R.fundamentalWeight hΔ (ord j) ∈ R.rootLattice
        have hneg := R.rootLattice.neg_mem hsub
        rwa [show -(R.fundamentalWeight hΔ (ord i) - R.fundamentalWeight hΔ (ord j)) =
          -(R.fundamentalWeight hΔ (ord i)) + R.fundamentalWeight hΔ (ord j) by abel] at hneg
      have heq := congrArg (R.fundamentalGroupEquivZModA hΔ hℓ ord (rootSystemA_orderedCartanMatrix ℓ)) hq
      simp only [R.fundamentalGroupEquivZModA_fundamentalWeight] at heq
      haveI : NeZero (ℓ + 1) := ⟨Nat.succ_ne_zero ℓ⟩
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt (by have := i.2; omega),
        ZMod.val_natCast_of_lt (by have := j.2; omega)] at hval
      exact hij (Fin.ext (by omega))
    · have hinj : Function.Injective (fun i : Fin ℓ => R.fundamentalWeight hΔ (ord i)) := fun i j h => by
        have h1 := congrArg (fun v => cartanBracket v (ord i).1) h
        rw [R.cartanBracket_fundamentalWeight, R.cartanBracket_fundamentalWeight, if_pos rfl] at h1
        by_contra hne
        have hne' : ord j ≠ ord i := fun he => hne (ord.injective he).symm
        rw [if_neg hne'] at h1; norm_num at h1
      rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin,
        R.card_fundamentalGroup_of_isIrreducible (rootSystemA_isIrreducible hℓ),
        rootSystemA_dynkinType hℓ]
  · -- 2. `B_ℓ` (`ℓ ≥ 2`): `{λ_{ℓ-1}}` (where `λ_{ℓ-1} = ½(ε₀ + … + ε_{ℓ-1})`!)
    intro ℓ hℓ
    let R := rootSystemB ℓ
    let hΔ := rootSystemB_isBase ℓ
    let ord := baseBOrd ℓ
    let lastIdx : Fin ℓ := ⟨ℓ - 1, by omega⟩
    let u : EuclideanSpace ℝ (Fin ℓ) := WithLp.toLp 2 fun _ => (1 / 2 : ℝ)
    have hu_eq : u = R.fundamentalWeight hΔ (ord lastIdx) := by
      refine R.fundamentalWeight_unique hΔ fun β => ?_
      let j := ord.symm β
      have hβ : β = ord j := (ord.apply_symm_apply β).symm
      rw [hβ]
      change cartanBracket u (simpleRootB ℓ j) = _
      rw [simpleRootB]
      by_cases hlt : j.1 + 1 < ℓ
      · rw [dif_pos hlt]
        have hne : ord lastIdx ≠ ord j := fun h => by
          have := congrArg Fin.val (ord.injective h); dsimp only [lastIdx] at this; omega
        rw [if_neg hne, cartanBracket, inner_sub_right, inner_stdVec_right, inner_stdVec_right]
        simp [u]
      · rw [dif_neg hlt]
        have hj : ord lastIdx = ord j := congrArg ord (Fin.ext (by dsimp [lastIdx]; have := j.2; omega))
        rw [if_pos hj, cartanBracket, inner_stdVec_right, inner_stdVec]; simp [u]
    have hmin : R.IsMinimalWeight (baseB ℓ) (R.fundamentalWeight hΔ (ord lastIdx)) := by
      rw [(R.exercise_13_13_equiv hΔ (R.fundamentalWeight_isDominantWeight hΔ _)).2, ← hu_eq]
      rintro _ ⟨⟨z, rfl⟩, h1 | h2⟩
      · have hsq : ∑ k : Fin ℓ, z k ^ 2 = 1 := by rw [inner_intLatticeVec_self] at h1; exact_mod_cast h1
        have hsum_le : (∑ k : Fin ℓ, z k) ^ 2 ≤ 1 := by
          -- Only one coordinate is ±1, rest 0!
          have hnz : ∃ k₀ : Fin ℓ, z k₀ ^ 2 = 1 ∧ ∀ k ≠ k₀, z k = 0 := by
            have hex : ∃ k₀ : Fin ℓ, z k₀ ≠ 0 := by
              by_contra h; push Not at h; simp [h] at hsq
            obtain ⟨k₀, hk₀⟩ := hex
            have h1k : 1 ≤ z k₀ ^ 2 := hint_sq_ge_one (z k₀) hk₀
            have hrest : ∑ k ∈ Finset.univ.erase k₀, z k ^ 2 = 0 := by
              have hsplit := Finset.add_sum_erase Finset.univ (fun k => z k ^ 2) (Finset.mem_univ k₀)
              have hnn : 0 ≤ ∑ k ∈ Finset.univ.erase k₀, z k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
              linarith
            refine ⟨k₀, by linarith [Finset.add_sum_erase Finset.univ (fun k => z k ^ 2) (Finset.mem_univ k₀)],
              fun k hkne => ?_⟩
            have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (z j))).mp hrest k
              (Finset.mem_erase.mpr ⟨hkne, Finset.mem_univ k⟩)
            exact sq_eq_zero_iff.mp this
          obtain ⟨k₀, hk₀, hrest⟩ := hnz
          rw [Finset.sum_eq_single k₀ (fun k _ hne => hrest k hne) (fun h => absurd (Finset.mem_univ _) h)]
          exact hk₀.le
        have hbr : cartanBracket u (intLatticeVec z) = ((∑ k : Fin ℓ, z k : ℤ) : ℝ) := by
          rw [cartanBracket, h1, div_one, PiLp.inner_apply, Finset.mul_sum]
          simp only [u, intLatticeVec, RCLike.inner_apply, conj_trivial, WithLp.ofLp_toLp, Int.cast_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hbr]
        have hsum_cases : ∑ k : Fin ℓ, z k = -1 ∨ ∑ k : Fin ℓ, z k = 0 ∨ ∑ k : Fin ℓ, z k = 1 :=
          hint_sq_le_two _ (by omega)
        rcases hsum_cases with h | h | h <;> simp [h]
      · have hsq : ∑ k : Fin ℓ, z k ^ 2 = 2 := by rw [inner_intLatticeVec_self] at h2; exact_mod_cast h2
        have hbr : cartanBracket u (intLatticeVec z) = ((∑ k : Fin ℓ, z k : ℤ) : ℝ) / 2 := by
          rw [cartanBracket, h2, PiLp.inner_apply, Finset.mul_sum, Finset.sum_div]
          simp only [u, intLatticeVec, RCLike.inner_apply, conj_trivial, WithLp.ofLp_toLp, Int.cast_sum,
            Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hbr]
        have hsum_abs : (∑ k : Fin ℓ, z k) ^ 2 ≤ 4 := by
          -- At most two coordinates nonzero (each ±1), so |∑ z k| ≤ 2!
          have h1 : |∑ k : Fin ℓ, z k| ≤ 2 := by
            calc |∑ k : Fin ℓ, z k| ≤ ∑ k : Fin ℓ, |z k| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ k : Fin ℓ, z k ^ 2 := Finset.sum_le_sum fun k _ => hint_abs_le_sq (z k)
              _ = 2 := hsq
          nlinarith [sq_abs (∑ k : Fin ℓ, z k), abs_nonneg (∑ k : Fin ℓ, z k)]
        have heven : (∑ k : Fin ℓ, z k) % 2 = 0 := by
          have : (∑ k : Fin ℓ, z k) % 2 = (∑ k : Fin ℓ, z k ^ 2) % 2 := by
            rw [Finset.sum_int_mod (f := fun k => z k), Finset.sum_int_mod (f := fun k => z k ^ 2)]
            congr 1; refine Finset.sum_congr rfl fun k _ => by
              rw [sq, Int.mul_emod]; have : z k % 2 = 0 ∨ z k % 2 = 1 := by omega
              rcases this with h | h <;> simp [h]
          rw [this, hsq]; decide
        have hcases : ∑ k : Fin ℓ, z k = -2 ∨ ∑ k : Fin ℓ, z k = 0 ∨ ∑ k : Fin ℓ, z k = 2 := by
          have hb := hint_sq_le_four _ hsum_abs
          omega
        rcases hcases with h | h | h <;> (rw [h]; norm_num)
    refine hcount R hΔ _ (Set.finite_singleton _) (by rintro _ rfl; exact ⟨hw_ne0 R hΔ _, hmin⟩)
      (by rintro _ rfl _ rfl h; exact absurd rfl h) ?_
    rw [Set.ncard_singleton, R.card_fundamentalGroup_of_isIrreducible (rootSystemB_isIrreducible (by omega)),
      rootSystemB_dynkinType hℓ]
  · -- 3. `C_ℓ` (`ℓ ≥ 2`): `{λ₀}` (where `λ₀ = ε₀`!)
    intro ℓ hℓ
    let R := rootSystemC ℓ
    let hΔ := rootSystemC_isBase ℓ
    let ord := baseCOrd ℓ
    let idx0 : Fin ℓ := ⟨0, by omega⟩
    let u : EuclideanSpace ℝ (Fin ℓ) := stdVec ℓ idx0
    have hu_eq : u = R.fundamentalWeight hΔ (ord idx0) := by
      refine R.fundamentalWeight_unique hΔ fun β => ?_
      let j := ord.symm β
      have hβ : β = ord j := (ord.apply_symm_apply β).symm
      rw [hβ]
      change cartanBracket u (simpleRootC ℓ j) = _
      rw [simpleRootC_eq]
      by_cases hlt : j.1 + 1 < ℓ
      · rw [dif_pos hlt]
        have hnorm : ⟪stdVec ℓ j - stdVec ℓ ⟨j.1 + 1, hlt⟩, stdVec ℓ j - stdVec ℓ ⟨j.1 + 1, hlt⟩⟫ = 2 := by
          have hne : j ≠ ⟨j.1 + 1, hlt⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
          rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec]
          simp [hne, hne.symm]; norm_num
        rw [cartanBracket, hnorm, inner_sub_right, inner_stdVec, inner_stdVec]
        have hne1 : idx0 ≠ ⟨j.1 + 1, hlt⟩ :=
          fun h => by have := congrArg Fin.val h; dsimp only [idx0] at this; omega
        simp only [hne1, ↓reduceIte, sub_zero]
        by_cases hj0 : j = idx0
        · rw [if_pos hj0.symm, if_pos (congrArg ord hj0.symm)]; norm_num
        · have hne' : ord idx0 ≠ ord j := fun h => hj0 (ord.injective h).symm
          rw [if_neg (Ne.symm hj0), if_neg hne']; norm_num
      · rw [dif_neg hlt]
        have hne : ord idx0 ≠ ord j := fun h => by
          have := congrArg Fin.val (ord.injective h); dsimp only [idx0] at this; omega
        have hne0 : idx0 ≠ j := fun h => by
          have := congrArg Fin.val h; dsimp only [idx0] at this; omega
        rw [if_neg hne, cartanBracket, real_inner_smul_right, inner_stdVec, if_neg hne0]; simp
    have hmin : R.IsMinimalWeight (baseC ℓ) (R.fundamentalWeight hΔ (ord idx0)) := by
      rw [(R.exercise_13_13_equiv hΔ (R.fundamentalWeight_isDominantWeight hΔ _)).2, ← hu_eq]
      rintro _ ⟨y, ⟨⟨z, rfl⟩, h1 | h2⟩, rfl⟩
      · have hsq : ∑ k : Fin ℓ, z k ^ 2 = 1 := by rw [inner_intLatticeVec_self] at h1; exact_mod_cast h1
        have hz0 : z idx0 ^ 2 ≤ 1 := by
          calc z idx0 ^ 2 ≤ ∑ k : Fin ℓ, z k ^ 2 :=
                Finset.single_le_sum (f := fun k => z k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
            _ = 1 := hsq
        have hcor : corootVec (intLatticeVec z) = (2 : ℝ) • intLatticeVec z := by rw [corootVec, h1, div_one]
        rw [hcor, cartanBracket, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
          h1, inner_stdVec_left]
        simp only [intLatticeVec, WithLp.ofLp_toLp]
        have hcases : z idx0 = -1 ∨ z idx0 = 0 ∨ z idx0 = 1 := hint_sq_le_two _ (by omega)
        rcases hcases with h | h | h <;> (rw [h]; norm_num)
      · have hsq : ∑ k : Fin ℓ, z k ^ 2 = 2 := by rw [inner_intLatticeVec_self] at h2; exact_mod_cast h2
        have hz0 : z idx0 ^ 2 ≤ 2 := by
          calc z idx0 ^ 2 ≤ ∑ k : Fin ℓ, z k ^ 2 :=
                Finset.single_le_sum (f := fun k => z k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
            _ = 2 := hsq
        have hcor : corootVec (intLatticeVec z) = intLatticeVec z := by
          rw [corootVec, h2, div_self (by norm_num), one_smul]
        rw [hcor, cartanBracket, h2, inner_stdVec_left]
        simp only [intLatticeVec, WithLp.ofLp_toLp]
        have hcases : z idx0 = -1 ∨ z idx0 = 0 ∨ z idx0 = 1 := hint_sq_le_two _ hz0
        rcases hcases with h | h | h <;> (rw [h]; norm_num)
    refine hcount R hΔ _ (Set.finite_singleton _) (by rintro _ rfl; exact ⟨hw_ne0 R hΔ _, hmin⟩)
      (by rintro _ rfl _ rfl h; exact absurd rfl h) ?_
    rw [Set.ncard_singleton, R.card_fundamentalGroup_of_isIrreducible (rootSystemC_isIrreducible (by omega))]
    by_cases h2 : ℓ = 2
    · subst h2
      have ht : (rootSystemC 2).dynkinType (rootSystemC_isIrreducible (by omega)) = TauCeti.DynkinType.B 2 := by
        -- `C₂ ≃ B₂` (since `B₂` is self-dual, `rootSystemC 2 = (rootSystemB 2).dual`)!
        have hself : Nonempty (RootSystemIso (rootSystemB 2) (rootSystemC 2)) :=
          (exercise_11_5 (rootSystemB 2) (rootSystemB_isIrreducible (by omega))).2
            (rootSystemB_dynkinType (by omega))
        exact (((rootSystemB 2).nonempty_iso_iff_dynkinType_eq (rootSystemC 2)
          (rootSystemB_isIrreducible (by omega)) (rootSystemC_isIrreducible (by omega))).mp hself).symm.trans
          (rootSystemB_dynkinType (by omega))
      rw [ht]
    · rw [rootSystemC_dynkinType (by omega)]
  · -- 4. `D_ℓ` (`ℓ ≥ 4`): `{λ₀, λ_{ℓ-2}, λ_{ℓ-1}}`!
    intro ℓ hℓ
    let R := rootSystemD ℓ (by omega)
    let hΔ := rootSystemD_isBase ℓ (by omega)
    let ord := baseDOrd ℓ (by omega)
    let idx0 : Fin ℓ := ⟨0, by omega⟩
    let idx1 : Fin ℓ := ⟨ℓ - 2, by omega⟩
    let idx2 : Fin ℓ := ⟨ℓ - 1, by omega⟩
    -- `λ₀ = ε₀`, `λ_{ℓ-2} = ½(ε₀ + … + ε_{ℓ-2} - ε_{ℓ-1})`, `λ_{ℓ-1} = ½(ε₀ + … + ε_{ℓ-2} + ε_{ℓ-1})`!
    let u0 : EuclideanSpace ℝ (Fin ℓ) := stdVec ℓ idx0
    let u1 : EuclideanSpace ℝ (Fin ℓ) := WithLp.toLp 2 fun k : Fin ℓ => if k.1 = ℓ - 1 then -(1 / 2 : ℝ) else (1 / 2 : ℝ)
    let u2 : EuclideanSpace ℝ (Fin ℓ) := WithLp.toLp 2 fun _ : Fin ℓ => (1 / 2 : ℝ)
    have hnormD : ∀ α ∈ R.Φ, ⟪α, α⟫ = 2 := fun _ hα => hα.2
    have hu0_eq : u0 = R.fundamentalWeight hΔ (ord idx0) := by
      refine R.fundamentalWeight_unique hΔ fun β => ?_
      let j := ord.symm β; have hβ : β = ord j := (ord.apply_symm_apply β).symm; rw [hβ]
      have hn : ⟪(ord j).1, (ord j).1⟫ = 2 := hnormD _ (hΔ.1 (ord j).2)
      rw [cartanBracket, hn]
      change 2 * ⟪u0, simpleRootD ℓ (by omega) j⟫ / 2 = _
      rw [simpleRootD]
      by_cases hlt : j.1 + 1 < ℓ
      · rw [dif_pos hlt, inner_sub_right, inner_stdVec, inner_stdVec]
        have hne1 : idx0 ≠ ⟨j.1 + 1, hlt⟩ := fun h => by have := congrArg Fin.val h; dsimp only [idx0] at this; omega
        simp only [hne1, ↓reduceIte, sub_zero]
        by_cases hj0 : j = idx0
        · rw [if_pos hj0.symm, if_pos (congrArg ord hj0.symm)]; norm_num
        · have hne' : ord idx0 ≠ ord j := fun h => hj0 (ord.injective h).symm
          rw [if_neg (Ne.symm hj0), if_neg hne']; norm_num
      · rw [dif_neg hlt]
        have hne0 : idx0 ≠ ⟨ℓ - 2, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only [idx0] at this; omega
        have hne1 : idx0 ≠ ⟨ℓ - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only [idx0] at this; omega
        have hne' : ord idx0 ≠ ord j := fun h => by have := congrArg Fin.val (ord.injective h); dsimp only [idx0] at this; omega
        rw [if_neg hne', inner_add_right, inner_stdVec, inner_stdVec, if_neg hne0, if_neg hne1]; norm_num
    have hu1_eq : u1 = R.fundamentalWeight hΔ (ord idx1) := by
      refine R.fundamentalWeight_unique hΔ fun β => ?_
      let j := ord.symm β; have hβ : β = ord j := (ord.apply_symm_apply β).symm; rw [hβ]
      have hn : ⟪(ord j).1, (ord j).1⟫ = 2 := hnormD _ (hΔ.1 (ord j).2)
      rw [cartanBracket, hn]
      change 2 * ⟪u1, simpleRootD ℓ (by omega) j⟫ / 2 = _
      rw [simpleRootD]
      by_cases hlt : j.1 + 1 < ℓ
      · rw [dif_pos hlt, inner_sub_right, inner_stdVec_right, inner_stdVec_right]
        simp only [u1, show ¬ (j.1 = ℓ - 1) by omega, ↓reduceIte]
        by_cases hj2 : j.1 = ℓ - 2
        · have heq : ord idx1 = ord j := congrArg ord (Fin.ext (by dsimp [idx1]; exact hj2.symm))
          rw [if_pos heq, if_pos (show j.1 + 1 = ℓ - 1 by omega)]; norm_num
        · have hne' : ord idx1 ≠ ord j := fun h => hj2 (by have := congrArg Fin.val (ord.injective h); dsimp [idx1] at this; exact this.symm)
          rw [if_neg hne', if_neg (show ¬ (j.1 + 1 = ℓ - 1) by omega)]; norm_num
      · rw [dif_neg hlt]
        have hne' : ord idx1 ≠ ord j := fun h => by have := congrArg Fin.val (ord.injective h); dsimp only [idx1] at this; omega
        rw [if_neg hne', inner_add_right, inner_stdVec_right, inner_stdVec_right]
        simp only [u1, show ¬ (ℓ - 2 = ℓ - 1) by omega, ↓reduceIte]; norm_num
    have hu2_eq : u2 = R.fundamentalWeight hΔ (ord idx2) := by
      refine R.fundamentalWeight_unique hΔ fun β => ?_
      let j := ord.symm β; have hβ : β = ord j := (ord.apply_symm_apply β).symm; rw [hβ]
      have hn : ⟪(ord j).1, (ord j).1⟫ = 2 := hnormD _ (hΔ.1 (ord j).2)
      rw [cartanBracket, hn]
      change 2 * ⟪u2, simpleRootD ℓ (by omega) j⟫ / 2 = _
      rw [simpleRootD]
      by_cases hlt : j.1 + 1 < ℓ
      · rw [dif_pos hlt]
        have hne' : ord idx2 ≠ ord j := fun h => by have := congrArg Fin.val (ord.injective h); dsimp only [idx2] at this; omega
        rw [if_neg hne', inner_sub_right, inner_stdVec_right, inner_stdVec_right]; simp [u2]
      · rw [dif_neg hlt]
        have hj : ord idx2 = ord j := congrArg ord (Fin.ext (by dsimp [idx2]; have := j.2; omega))
        rw [if_pos hj, inner_add_right, inner_stdVec_right, inner_stdVec_right]; simp [u2]; norm_num
    -- Verify `u0, u1, u2` are all minimal (using `⟨u, α⟩ ∈ {-1, 0, 1}` on `intLatticeVec z` with `∑ z_k^2 = 2`)!
    have hD_min_of_half : ∀ v : EuclideanSpace ℝ (Fin ℓ), R.IsDominantWeight (baseD ℓ (by omega)) v →
        (∀ k : Fin ℓ, v k = 1 / 2 ∨ v k = -(1 / 2)) → R.IsMinimalWeight (baseD ℓ (by omega)) v := by
      intro v hv_dom hv_half
      rw [(R.exercise_13_13_equiv hΔ hv_dom).2]
      rintro _ ⟨⟨z, rfl⟩, h2⟩
      have hsq : ∑ k : Fin ℓ, z k ^ 2 = 2 := by rw [inner_intLatticeVec_self] at h2; exact_mod_cast h2
      obtain ⟨k, hk⟩ := hv_dom.1 (intLatticeVec z) ⟨⟨z, rfl⟩, h2⟩
      have hbound : |cartanBracket v (intLatticeVec z)| ≤ 1 := by
        rw [cartanBracket, h2, show 2 * ⟪v, intLatticeVec z⟫ / 2 = ⟪v, intLatticeVec z⟫ by ring,
          PiLp.inner_apply]
        calc |∑ i : Fin ℓ, inner ℝ (v i) ((intLatticeVec z) i)|
            ≤ ∑ i : Fin ℓ, |inner ℝ (v i) ((intLatticeVec z) i)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin ℓ, (1 / 2 : ℝ) * ((z i : ℝ) ^ 2) := by
              refine Finset.sum_le_sum fun i _ => ?_
              simp only [RCLike.inner_apply, conj_trivial, intLatticeVec, WithLp.ofLp_toLp, abs_mul]
              have hvabs : |v i| = 1 / 2 := by rcases hv_half i with h | h <;> (rw [h]; norm_num)
              have hzabs : |(z i : ℝ)| ≤ (z i : ℝ) ^ 2 := by exact_mod_cast hint_abs_le_sq (z i)
              rw [hvabs]; linarith [mul_le_mul_of_nonneg_left hzabs (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
          _ = 1 := by
              rw [← Finset.mul_sum]; have hsqR : ∑ i : Fin ℓ, (z i : ℝ) ^ 2 = 2 := by exact_mod_cast hsq
              rw [hsqR]; norm_num
      rw [hk] at hbound
      have hk_abs : -1 ≤ k ∧ k ≤ 1 := by
        have h1 : (-1 : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ 1 := abs_le.mp hbound
        exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
      have : k = -1 ∨ k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl | rfl <;> simp [hk]
    have hmin0 : R.IsMinimalWeight (baseD ℓ (by omega)) (R.fundamentalWeight hΔ (ord idx0)) := by
      rw [(R.exercise_13_13_equiv hΔ (R.fundamentalWeight_isDominantWeight hΔ _)).2, ← hu0_eq]
      rintro _ ⟨⟨z, rfl⟩, h2⟩
      have hsq : ∑ k : Fin ℓ, z k ^ 2 = 2 := by rw [inner_intLatticeVec_self] at h2; exact_mod_cast h2
      have hz0 : z idx0 ^ 2 ≤ 2 := by
        calc z idx0 ^ 2 ≤ ∑ k : Fin ℓ, z k ^ 2 :=
              Finset.single_le_sum (f := fun k => z k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
          _ = 2 := hsq
      rw [cartanBracket, h2, show 2 * ⟪u0, intLatticeVec z⟫ / 2 = ⟪u0, intLatticeVec z⟫ by ring,
        inner_stdVec_left]
      simp only [intLatticeVec, WithLp.ofLp_toLp]
      have hcases : z idx0 = -1 ∨ z idx0 = 0 ∨ z idx0 = 1 := hint_sq_le_two _ hz0
      rcases hcases with h | h | h <;> simp [h]
    have hmin1 : R.IsMinimalWeight (baseD ℓ (by omega)) (R.fundamentalWeight hΔ (ord idx1)) := by
      rw [← hu1_eq]
      exact hD_min_of_half u1 (hu1_eq ▸ R.fundamentalWeight_isDominantWeight hΔ _) fun k => by
        simp only [u1, WithLp.ofLp_toLp]; split_ifs; right; rfl; left; rfl
    have hmin2 : R.IsMinimalWeight (baseD ℓ (by omega)) (R.fundamentalWeight hΔ (ord idx2)) := by
      rw [← hu2_eq]
      exact hD_min_of_half u2 (hu2_eq ▸ R.fundamentalWeight_isDominantWeight hΔ _) fun k => Or.inl rfl
    let w0 := R.fundamentalWeight hΔ (ord idx0)
    let w1 := R.fundamentalWeight hΔ (ord idx1)
    let w2 := R.fundamentalWeight hΔ (ord idx2)
    have hdiff_coset : ∀ x ∈ ({w0, w1, w2} : Set _), ∀ y ∈ ({w0, w1, w2} : Set _),
        x ≠ y → x - y ∉ R.rootLattice := by
      -- Map into `ZMod 4` (odd `ℓ`) or `ZMod 2 × ZMod 2` (even `ℓ`) via `Ex. 13.4`!
      have hM := rootSystemD_orderedCartanMatrix ℓ (by omega)
      have hcoset_ne : ∀ (a b : Fin ℓ),
          a ∈ ({idx0, idx1, idx2} : Set (Fin ℓ)) →
          b ∈ ({idx0, idx1, idx2} : Set (Fin ℓ)) →
          a ≠ b →
          R.fundamentalWeight hΔ (ord a) - R.fundamentalWeight hΔ (ord b) ∉ R.rootLattice := by
        intro a b ha hb hab hsub
        have hq : (QuotientAddGroup.mk ⟨R.fundamentalWeight hΔ (ord a),
            R.fundamentalWeight_mem_weightLattice hΔ _⟩ : R.fundamentalGroup) =
          QuotientAddGroup.mk ⟨R.fundamentalWeight hΔ (ord b),
            R.fundamentalWeight_mem_weightLattice hΔ _⟩ := by
          rw [QuotientAddGroup.eq]
          change -(R.fundamentalWeight hΔ (ord a)) + R.fundamentalWeight hΔ (ord b) ∈ R.rootLattice
          have hneg := R.rootLattice.neg_mem hsub
          rwa [show -(R.fundamentalWeight hΔ (ord a) - R.fundamentalWeight hΔ (ord b)) =
            -(R.fundamentalWeight hΔ (ord a)) + R.fundamentalWeight hΔ (ord b) by abel] at hneg
        rcases Nat.even_or_odd ℓ with hev | hodd
        · have heq := congrArg (R.fundamentalGroupEquivKleinD hΔ hℓ hev ord hM) hq
          simp only [R.fundamentalGroupEquivKleinD_fundamentalWeight] at heq
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          all_goals try exact absurd rfl hab
          all_goals
            simp only [idx0, idx1, idx2, show (0 : ℕ) + 2 < ℓ by omega, show (0 : ℕ) % 2 = 0 by decide,
              show ¬ (ℓ - 2) + 2 < ℓ by omega, show ¬ (ℓ - 1) + 2 < ℓ by omega,
              show ¬ (ℓ - 1 = ℓ - 2) by omega, ↓reduceIte] at heq
            exact absurd heq (by decide)
        · have heq := congrArg (R.fundamentalGroupEquivZMod4D hΔ hℓ hodd ord hM) hq
          simp only [R.fundamentalGroupEquivZMod4D_fundamentalWeight] at heq
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          all_goals try exact absurd rfl hab
          all_goals
            simp only [idx0, idx1, idx2, show (0 : ℕ) + 2 < ℓ by omega, show (0 : ℕ) % 2 = 0 by decide,
              show ¬ (ℓ - 2) + 2 < ℓ by omega, show ¬ (ℓ - 1) + 2 < ℓ by omega,
              show ¬ (ℓ - 1 = ℓ - 2) by omega, ↓reduceIte] at heq
            exact absurd heq (by decide)
      rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hne
      all_goals try exact absurd rfl hne
      · exact hcoset_ne _ _ (Or.inl rfl) (Or.inr (Or.inl rfl)) (fun h => by have := congrArg Fin.val h; dsimp [idx0, idx1] at this; omega)
      · exact hcoset_ne _ _ (Or.inl rfl) (Or.inr (Or.inr rfl)) (fun h => by have := congrArg Fin.val h; dsimp [idx0, idx2] at this; omega)
      · exact hcoset_ne _ _ (Or.inr (Or.inl rfl)) (Or.inl rfl) (fun h => by have := congrArg Fin.val h; dsimp [idx0, idx1] at this; omega)
      · exact hcoset_ne _ _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (fun h => by have := congrArg Fin.val h; dsimp [idx1, idx2] at this; omega)
      · exact hcoset_ne _ _ (Or.inr (Or.inr rfl)) (Or.inl rfl) (fun h => by have := congrArg Fin.val h; dsimp [idx0, idx2] at this; omega)
      · exact hcoset_ne _ _ (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (fun h => by have := congrArg Fin.val h; dsimp [idx1, idx2] at this; omega)
    have hw_ne01 : w0 ≠ w1 := fun h => by
      have := congrArg (fun v => cartanBracket v (ord idx0).1) h
      rw [R.cartanBracket_fundamentalWeight, R.cartanBracket_fundamentalWeight, if_pos rfl,
        if_neg (fun he => by have := congrArg Fin.val (ord.injective he); dsimp [idx0, idx1] at this; omega)] at this; norm_num at this
    have hw_ne02 : w0 ≠ w2 := fun h => by
      have := congrArg (fun v => cartanBracket v (ord idx0).1) h
      rw [R.cartanBracket_fundamentalWeight, R.cartanBracket_fundamentalWeight, if_pos rfl,
        if_neg (fun he => by have := congrArg Fin.val (ord.injective he); dsimp [idx0, idx2] at this; omega)] at this; norm_num at this
    have hw_ne12 : w1 ≠ w2 := fun h => by
      have := congrArg (fun v => cartanBracket v (ord idx1).1) h
      rw [R.cartanBracket_fundamentalWeight, R.cartanBracket_fundamentalWeight, if_pos rfl,
        if_neg (fun he => by have := congrArg Fin.val (ord.injective he); dsimp [idx1, idx2] at this; omega)] at this; norm_num at this
    refine hcount R hΔ {w0, w1, w2} (by simp)
      (by rintro x (rfl | rfl | rfl); exact ⟨hw_ne0 R hΔ _, hmin0⟩; exact ⟨hw_ne0 R hΔ _, hmin1⟩; exact ⟨hw_ne0 R hΔ _, hmin2⟩)
      hdiff_coset ?_
    rw [Set.ncard_insert_of_notMem (by simp [hw_ne01, hw_ne02]) (by simp),
      Set.ncard_pair hw_ne12,
      R.card_fundamentalGroup_of_isIrreducible (rootSystemD_isIrreducible (by omega)),
      rootSystemD_dynkinType hℓ]
  · -- 5. `E₆`: `{λ₀, λ₅}`!
    let R := rootSystemE6
    let hΔ := rootSystemE6_isBase
    let ord := baseE6Ord
    haveI : Fintype baseE6 := Fintype.ofEquiv (Fin 6) ord
    -- All roots of `E₆` have squared norm `2`, so `R.dual = R` on roots (`corootVec γ = γ`),
    -- and the highest root `β_E6 = α₀ + 2α₁ + 2α₂ + 3α₃ + 2α₄ + α₅` has coeff `1` at `0` and `5`!
    have hE6_norm2 : ∀ γ ∈ R.Φ, ⟪γ, γ⟫ = 2 := by
      rintro γ ⟨⟨v, _, hv, hv8⟩, _⟩
      change γ.1 = halfIntVec v at hv
      change ⟪γ.1, γ.1⟫ = 2; rw [hv, inner_halfIntVec_self, hv8]; norm_num
    have hE6_dual_eq : R.dual.Φ = R.Φ := by
      ext γ; constructor
      · rintro ⟨α, hα, rfl⟩; rwa [hcor_eq_self α (hE6_norm2 α hα)]
      · intro hγ; exact ⟨γ, hγ, hcor_eq_self γ (hE6_norm2 γ hγ)⟩
    have hE6_base_eq : corootVec '' baseE6 = baseE6 := by
      ext γ; constructor
      · rintro ⟨α, hα, rfl⟩; rwa [hcor_eq_self α (hE6_norm2 α (hΔ.1 hα))]
      · intro hγ; exact ⟨γ, hγ, hcor_eq_self γ (hE6_norm2 γ (hΔ.1 hγ))⟩
    let βE6 : subspaceE6 := simpleRootE6 0 + (2 : ℝ) • simpleRootE6 1 + (2 : ℝ) • simpleRootE6 2 +
      (3 : ℝ) • simpleRootE6 3 + (2 : ℝ) • simpleRootE6 4 + simpleRootE6 5
    have hβE6 := exercise_12_2.2.2.2.2.1
    have hβ_dual_mem : βE6 ∈ R.dual.Φ := hE6_dual_eq ▸ hβE6.1
    have hβ_dual_max : ∀ γ ∈ R.dual.Φ, R.dual.rootOrder (corootVec '' baseE6) γ βE6 := by
      intro γ hγ
      rw [HumphreysRootSystem.rootOrder, R.dual.closure_posRoots_eq_closure (R.exercise_10_1 hΔ).1, hE6_base_eq]
      have := hβE6.2.2 γ (hE6_dual_eq ▸ hγ)
      rwa [HumphreysRootSystem.rootOrder, R.closure_posRoots_eq_closure hΔ] at this
    have hβ_br : ∀ i : Fin 6, ⟪R.fundamentalWeight hΔ (ord i), βE6⟫ =
        (![(1 : ℝ), 2, 2, 3, 2, 1] i) := fun i => by
      have hpair : ∀ j : Fin 6, ⟪R.fundamentalWeight hΔ (ord i), simpleRootE6 j⟫ = if i = j then 1 else 0 := fun j => by
        change ⟪R.fundamentalWeight hΔ (ord i), (ord j).1⟫ = _
        rw [R.inner_fundamentalWeight_simple hΔ (ord i) (ord j), hE6_norm2 _ (hΔ.1 (ord j).2)]
        by_cases h : i = j
        · subst h; simp
        · simp [h]
      have hsmul : ∀ (r : ℝ) (j : Fin 6),
          ⟪R.fundamentalWeight hΔ (ord i), r • simpleRootE6 j⟫ =
            r * ⟪R.fundamentalWeight hΔ (ord i), simpleRootE6 j⟫ := fun r j => by
        change ⟪(R.fundamentalWeight hΔ (ord i)).1, r • (simpleRootE6 j).1⟫ =
          r * ⟪(R.fundamentalWeight hΔ (ord i)).1, (simpleRootE6 j).1⟫
        exact real_inner_smul_right _ _ r
      dsimp only [βE6]
      rw [inner_add_right, inner_add_right, inner_add_right, inner_add_right, inner_add_right,
        hsmul, hsmul, hsmul, hsmul,
        hpair 0, hpair 1, hpair 2, hpair 3, hpair 4, hpair 5]
      fin_cases i <;> norm_num
    have hmin0 : R.IsMinimalWeight baseE6 (R.fundamentalWeight hΔ (ord 0)) :=
      (R.isMinimalWeight_fundamentalWeight_iff_dual_highestRoot_coeff_eq_one
        rootSystemE6_isIrreducible hΔ (ord 0) βE6 hβ_dual_mem hβ_dual_max).mpr (hβ_br 0)
    have hmin5 : R.IsMinimalWeight baseE6 (R.fundamentalWeight hΔ (ord 5)) :=
      (R.isMinimalWeight_fundamentalWeight_iff_dual_highestRoot_coeff_eq_one
        rootSystemE6_isIrreducible hΔ (ord 5) βE6 hβ_dual_mem hβ_dual_max).mpr (hβ_br 5)
    have hne05 : R.fundamentalWeight hΔ (ord 0) ≠ R.fundamentalWeight hΔ (ord 5) := fun h => by
      have := congrArg (fun v => cartanBracket v (ord 0).1) h
      rw [R.cartanBracket_fundamentalWeight, R.cartanBracket_fundamentalWeight, if_pos rfl,
        if_neg (fun he => absurd (ord.injective he) (by decide))] at this; norm_num at this
    have hnot_sub : R.fundamentalWeight hΔ (ord 0) - R.fundamentalWeight hΔ (ord 5) ∉ R.rootLattice := by
      intro hmem
      have hE6_t := (table_13_1 R hΔ).2.2.2.2.1 ord rootSystemE6_orderedCartanMatrix
      have hdiff : R.fundamentalWeight hΔ (ord 0) - R.fundamentalWeight hΔ (ord 5) =
          ∑ j : Fin 6, (((table13_1_E6 0 j - table13_1_E6 5 j : ℤ) : ℝ) / 3) • (ord j).1 := by
        rw [hE6_t 0, hE6_t 5, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by rw [smul_smul, smul_smul, ← sub_smul]; congr 1; push_cast; ring
      have hint : ∀ x ∈ R.rootLattice, ∃ m : ℤ, (R.baseBasis hΔ).repr x (ord 0) = m := by
        intro x hx
        rw [R.rootLattice_eq_closure_base hΔ] at hx
        refine AddSubgroup.closure_induction ?_ ⟨0, by simp⟩
          (fun a b _ _ ⟨ma, hma⟩ ⟨mb, hmb⟩ => ⟨ma + mb, by rw [map_add, Finsupp.add_apply, hma, hmb]; push_cast; rfl⟩)
          (fun a _ ⟨ma, hma⟩ => ⟨-ma, by rw [map_neg, Finsupp.neg_apply, hma]; push_cast; rfl⟩) hx
        intro α hα
        rw [show α = R.baseBasis hΔ ⟨α, hα⟩ from (R.baseBasis_apply hΔ ⟨α, hα⟩).symm,
          Module.Basis.repr_self, Finsupp.single_apply]
        split_ifs
        · exact ⟨1, by simp⟩
        · exact ⟨0, by simp⟩
      obtain ⟨m, hm⟩ := hint _ hmem
      rw [hdiff, map_sum, Finset.sum_apply'] at hm
      have heval : (∑ j : Fin 6, (R.baseBasis hΔ).repr
          ((((table13_1_E6 0 j - table13_1_E6 5 j : ℤ) : ℝ) / 3) • (ord j).1) (ord 0)) = 2 / 3 := by
        trans ∑ j : Fin 6, if j = 0 then (((table13_1_E6 0 j - table13_1_E6 5 j : ℤ) : ℝ) / 3) else 0
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul,
            show (ord j).1 = R.baseBasis hΔ (ord j) from (R.baseBasis_apply hΔ (ord j)).symm,
            Module.Basis.repr_self, Finsupp.single_apply]
          by_cases hj : j = 0
          · subst hj; simp
          · simp [hj, fun he => hj (ord.injective he)]
        · simp [table13_1_E6]; norm_num
      rw [heval] at hm
      have hmZ : (3 : ℤ) * m = 2 := by
        have : (3 : ℝ) * (m : ℝ) = 2 := by linarith
        exact_mod_cast this
      omega
    refine hcount R hΔ _ (by simp)
      (by rintro x (rfl | rfl); exact ⟨hw_ne0 R hΔ _, hmin0⟩; exact ⟨hw_ne0 R hΔ _, hmin5⟩)
      (by
        rintro x (rfl | rfl) y (rfl | rfl) hne
        · exact absurd rfl hne
        · exact hnot_sub
        · intro h; exact hnot_sub (by have := R.rootLattice.neg_mem h; rwa [neg_sub] at this)
        · exact absurd rfl hne) ?_
    rw [Set.ncard_pair hne05, R.card_fundamentalGroup_of_isIrreducible rootSystemE6_isIrreducible,
      rootSystemE6_dynkinType]
  · -- 6. `E₇`: `{λ₆}`!
    let R := rootSystemE7
    let hΔ := rootSystemE7_isBase
    let ord := baseE7Ord
    haveI : Fintype baseE7 := Fintype.ofEquiv (Fin 7) ord
    have hE7_norm2 : ∀ γ ∈ R.Φ, ⟪γ, γ⟫ = 2 := by
      rintro γ ⟨⟨v, _, hv, hv8⟩, _⟩
      change γ.1 = halfIntVec v at hv
      change ⟪γ.1, γ.1⟫ = 2; rw [hv, inner_halfIntVec_self, hv8]; norm_num
    have hE7_dual_eq : R.dual.Φ = R.Φ := by
      ext γ; constructor
      · rintro ⟨α, hα, rfl⟩; rwa [hcor_eq_self α (hE7_norm2 α hα)]
      · intro hγ; exact ⟨γ, hγ, hcor_eq_self γ (hE7_norm2 γ hγ)⟩
    have hE7_base_eq : corootVec '' baseE7 = baseE7 := by
      ext γ; constructor
      · rintro ⟨α, hα, rfl⟩; rwa [hcor_eq_self α (hE7_norm2 α (hΔ.1 hα))]
      · intro hγ; exact ⟨γ, hγ, hcor_eq_self γ (hE7_norm2 γ (hΔ.1 hγ))⟩
    let βE7 : subspaceE7 := (2 : ℝ) • simpleRootE7 0 + (2 : ℝ) • simpleRootE7 1 +
      (3 : ℝ) • simpleRootE7 2 + (4 : ℝ) • simpleRootE7 3 + (3 : ℝ) • simpleRootE7 4 +
      (2 : ℝ) • simpleRootE7 5 + simpleRootE7 6
    have hβE7 := exercise_12_2.2.2.2.2.2.1
    have hβ_dual_mem : βE7 ∈ R.dual.Φ := hE7_dual_eq ▸ hβE7.1
    have hβ_dual_max : ∀ γ ∈ R.dual.Φ, R.dual.rootOrder (corootVec '' baseE7) γ βE7 := by
      intro γ hγ
      rw [HumphreysRootSystem.rootOrder, R.dual.closure_posRoots_eq_closure (R.exercise_10_1 hΔ).1, hE7_base_eq]
      have := hβE7.2.2 γ (hE7_dual_eq ▸ hγ)
      rwa [HumphreysRootSystem.rootOrder, R.closure_posRoots_eq_closure hΔ] at this
    have hβ_br6 : ⟪R.fundamentalWeight hΔ (ord 6), βE7⟫ = 1 := by
      have hpair : ∀ j : Fin 7, ⟪R.fundamentalWeight hΔ (ord 6), simpleRootE7 j⟫ = if (6 : Fin 7) = j then 1 else 0 := fun j => by
        change ⟪R.fundamentalWeight hΔ (ord 6), (ord j).1⟫ = _
        rw [R.inner_fundamentalWeight_simple hΔ (ord 6) (ord j), hE7_norm2 _ (hΔ.1 (ord j).2)]
        by_cases h : (6 : Fin 7) = j
        · subst h; simp
        · simp [h]
      have hsmul : ∀ (r : ℝ) (j : Fin 7),
          ⟪R.fundamentalWeight hΔ (ord 6), r • simpleRootE7 j⟫ =
            r * ⟪R.fundamentalWeight hΔ (ord 6), simpleRootE7 j⟫ := fun r j => by
        change ⟪(R.fundamentalWeight hΔ (ord 6)).1, r • (simpleRootE7 j).1⟫ =
          r * ⟪(R.fundamentalWeight hΔ (ord 6)).1, (simpleRootE7 j).1⟫
        exact real_inner_smul_right _ _ r
      dsimp only [βE7]
      rw [inner_add_right, inner_add_right, inner_add_right, inner_add_right, inner_add_right,
        inner_add_right, hsmul, hsmul, hsmul, hsmul, hsmul, hsmul,
        hpair 0, hpair 1, hpair 2, hpair 3, hpair 4, hpair 5, hpair 6]
      norm_num
    have hmin6 : R.IsMinimalWeight baseE7 (R.fundamentalWeight hΔ (ord 6)) :=
      (R.isMinimalWeight_fundamentalWeight_iff_dual_highestRoot_coeff_eq_one
        rootSystemE7_isIrreducible hΔ (ord 6) βE7 hβ_dual_mem hβ_dual_max).mpr hβ_br6
    refine hcount R hΔ _ (Set.finite_singleton _) (by rintro _ rfl; exact ⟨hw_ne0 R hΔ _, hmin6⟩)
      (by rintro _ rfl _ rfl h; exact absurd rfl h) ?_
    rw [Set.ncard_singleton, R.card_fundamentalGroup_of_isIrreducible rootSystemE7_isIrreducible,
      rootSystemE7_dynkinType]
  · -- 7. `E₈`: `∅` (`|Λ / Λ_r| = 1`)
    exact hcard1_empty rootSystemE8 rootSystemE8_isBase (by
      rw [rootSystemE8.card_fundamentalGroup_of_isIrreducible rootSystemE8_isIrreducible,
        rootSystemE8_dynkinType])
  · -- 8. `F₄`: `∅` (`|Λ / Λ_r| = 1`)
    exact hcard1_empty rootSystemF4 rootSystemF4_isBase (by
      rw [rootSystemF4.card_fundamentalGroup_of_isIrreducible rootSystemF4_isIrreducible,
        rootSystemF4_dynkinType])
  · -- 9. `G₂`: `∅` (`|Λ / Λ_r| = 1`)
    exact hcard1_empty rootSystemG2_R3 rootSystemG2_R3_isBase (by
      rw [rootSystemG2_R3.card_fundamentalGroup_of_isIrreducible rootSystemG2_R3_isIrreducible,
        rootSystemG2_R3_dynkinType])

end Exercise13_13

end HumphreysCh3
