/-
Copyright (c) 2026 Formalize-Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Humphreys.Ch3.Constructions12
import TauCeti.LinearAlgebra.RootSystem.DiagramPermutations
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Humphreys, Chapter III, §12.2: Automorphisms, Diagram Symmetries, and Table 1 (pp. 65–66)

This module formalizes §12.2 and Table 1 of J. E. Humphreys, *Introduction to Lie Algebras
and Representation Theory* (Springer GTM 9, 1972; 3rd printing, revised, 1980):

- `HumphreysRootSystem.diagramAutGroup`: the subgroup `Γ = {τ ∈ Aut Φ | τ(Δ) = Δ}` of
  diagram automorphisms relative to a base `Δ`.
- `HumphreysRootSystem.autGroup_semidirect_weylGroup` (§12.2, p. 65):
  `W ∩ Γ = 1`, `W · Γ = Aut Φ`, and `Aut Φ ≃* W ⋊ Γ`.
- `HumphreysRootSystem.diagramAutGroup_equiv_matrixSymmetryGroup` &
  `HumphreysRootSystem.diagramAutGroup_equiv_dynkinSymmetry`:
  identification of `Γ` with the Cartan-matrix / Dynkin-diagram symmetry group
  `TauCeti.DynkinType.diagramSymmetry`.
- Exact classification of `t.diagramSymmetry` for all 9 irreducible Dynkin types:
  trivial for `A₁, B_ℓ, C_ℓ, E₇, E₈, F₄, G₂`; order 2 (`≃* ℤˣ`) for `A_ℓ (ℓ ≥ 2)`,
  `D_ℓ (ℓ > 4)`, `E₆`; and `S₃` (`≃* Equiv.Perm (Fin 3)`) for `D₄`.
- Reusable dominant-vector descent lemma `dominant_sub_weyl_mem_posRootCone` (used both for
  Table 2 highest long/short roots and §13 Lemma 13.2A) and the unified orbit–stabilizer
  formula `card_weylGroup_eq_orbit_mul_parabolic`.
- Exact exceptional Weyl group orders:
  `|W(F₄)| = 1152 = 2^7 · 3^2`, `|W(E₆)| = 51840 = 2^7 · 3^4 · 5`,
  `|W(E₇)| = 2903040 = 2^{10} · 3^4 · 5 · 7`, `|W(E₈)| = 696729600 = 2^{14} · 3^5 · 5^2 · 7`,
  and `W(G₂) ≃* D₆` (`|W(G₂)| = 12`).
- `table_12_2`: complete formalization of Table 1 (p. 66).
-/

open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace HumphreysCh3

/-! ## §12.2 Diagram Automorphisms and `Aut Φ = W ⋊ Γ` (p. 65) -/

namespace HumphreysRootSystem

section Sec12_2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (R : HumphreysRootSystem E)

/-- The group `Γ = {τ ∈ Aut Φ | τ(Δ) = Δ}` of **diagram automorphisms** relative to a base `Δ`
(Humphreys §12.2, p. 65). -/
def diagramAutGroup {Δ : Set E} (_hΔ : R.IsBase Δ) : Subgroup (E ≃ₗ[ℝ] E) where
  carrier := {τ : E ≃ₗ[ℝ] E | τ ∈ R.autGroup ∧ (τ : E → E) '' Δ = Δ}
  one_mem' := ⟨R.autGroup.one_mem, by simp⟩
  mul_mem' {a b} ha hb := ⟨R.autGroup.mul_mem ha.1 hb.1, by
    change ((a : E → E) ∘ (b : E → E)) '' Δ = Δ
    rw [Set.image_comp, hb.2, ha.2]⟩
  inv_mem' {a} ha := ⟨R.autGroup.inv_mem ha.1, by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← ha.2] at hy
      rcases hy with ⟨z, hz, rfl⟩
      simpa using hz
    · intro hx
      refine ⟨a x, ?_, by simp⟩
      rw [← ha.2]; exact ⟨x, hx, rfl⟩⟩

lemma diagramAutGroup_le_autGroup {Δ : Set E} (hΔ : R.IsBase Δ) :
    R.diagramAutGroup hΔ ≤ R.autGroup :=
  fun _ h => h.1

/-- An automorphism of `R` maps any base `Δ` to a base `σ '' Δ`. -/
lemma isBase_image_autGroup {Δ : Set E} (hΔ : R.IsBase Δ) {σ : E ≃ₗ[ℝ] E} (hσ : σ ∈ R.autGroup) :
    R.IsBase ((σ : E → E) '' Δ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨α, hα, rfl⟩
    exact hσ α (hΔ.1 hα)
  · have h1 : LinearIndependent ℝ (fun x : Δ => σ x.1) :=
      hΔ.2.1.map' σ.toLinearMap (LinearEquiv.ker σ)
    let e : ((σ : E → E) '' Δ) ≃ Δ :=
      { toFun := fun y => ⟨σ.symm y.1, by rcases y.2 with ⟨x, hx, hx'⟩; rw [← hx', σ.symm_apply_apply]; exact hx⟩
        invFun := fun x => ⟨σ x.1, ⟨x.1, x.2, rfl⟩⟩
        left_inv := fun y => Subtype.ext (σ.apply_symm_apply y.1)
        right_inv := fun x => Subtype.ext (σ.symm_apply_apply x.1) }
    have hcomp : (Subtype.val : ((σ : E → E) '' Δ) → E) = (fun x : Δ => σ x.1) ∘ e := by
      ext y; exact (σ.apply_symm_apply y.1).symm
    change LinearIndependent ℝ (Subtype.val : ((σ : E → E) '' Δ) → E)
    rw [hcomp]
    exact h1.comp e e.injective
  · change Submodule.span ℝ (σ.toLinearMap '' Δ) = ⊤
    rw [← Submodule.map_span σ.toLinearMap, hΔ.2.2.1, Submodule.map_top, LinearEquiv.range]
  · intro β hβ
    have hinv_mem : σ.symm β ∈ R.Φ := R.autGroup.inv_mem hσ β hβ
    have hmap_closure : ∀ v ∈ AddSubmonoid.closure Δ, σ v ∈ AddSubmonoid.closure ((σ : E → E) '' Δ) := by
      intro v hv
      refine AddSubmonoid.closure_induction
        (fun x hx => AddSubmonoid.subset_closure ⟨x, hx, rfl⟩)
        (by rw [map_zero]; exact AddSubmonoid.zero_mem _)
        (fun x y _ _ hx hy => by rw [map_add]; exact AddSubmonoid.add_mem _ hx hy) hv
    rcases hΔ.2.2.2 (σ.symm β) hinv_mem with h | h
    · left; simpa using hmap_closure (σ.symm β) h
    · right
      have := hmap_closure (-(σ.symm β)) h
      simpa [map_neg] using this

/-- Conjugation action of `Γ = R.diagramAutGroup hΔ` on the normal subgroup `W = R.weylGroup`
(reusing `exercise_9_6`). -/
def diagramConjAction {Δ : Set E} (hΔ : R.IsBase Δ) :
    R.diagramAutGroup hΔ →* MulAut R.weylGroup where
  toFun γ :=
    { toFun := fun w => ⟨γ.1 * w.1 * γ.1⁻¹,
        (exercise_9_6 R).1 γ.1 γ.2.1 w.1 w.2⟩
      invFun := fun w => ⟨γ.1⁻¹ * w.1 * γ.1, by
        have h := (exercise_9_6 R).1 γ.1⁻¹ (R.autGroup.inv_mem γ.2.1) w.1 w.2
        simpa using h⟩
      left_inv := fun w => Subtype.ext (by change γ.1⁻¹ * (γ.1 * w.1 * γ.1⁻¹) * γ.1 = w.1; group)
      right_inv := fun w => Subtype.ext (by change γ.1 * (γ.1⁻¹ * w.1 * γ.1) * γ.1⁻¹ = w.1; group)
      map_mul' := fun w₁ w₂ => Subtype.ext (by
        change γ.1 * (w₁.1 * w₂.1) * γ.1⁻¹ = (γ.1 * w₁.1 * γ.1⁻¹) * (γ.1 * w₂.1 * γ.1⁻¹)
        group) }
  map_one' := MulEquiv.ext fun w => Subtype.ext (by
    change (1 : E ≃ₗ[ℝ] E) * w.1 * (1 : E ≃ₗ[ℝ] E)⁻¹ = w.1; simp)
  map_mul' γ₁ γ₂ := MulEquiv.ext fun w => Subtype.ext (by
    change (γ₁.1 * γ₂.1) * w.1 * (γ₁.1 * γ₂.1)⁻¹ = γ₁.1 * (γ₂.1 * w.1 * γ₂.1⁻¹) * γ₁.1⁻¹
    group)

/-- **§12.2 (p. 65)**: `Aut Φ` is the internal semidirect product of `W` and `Γ = {τ ∈ Aut Φ | τ(Δ) = Δ}`:
1. `W ∩ Γ = 1`;
2. `W ⊔ Γ = Aut Φ` (every `σ ∈ Aut Φ` factors uniquely as `w * γ` with `w ∈ W`, `γ ∈ Γ`);
3. `Aut Φ ≃* W ⋊ Γ`. -/
theorem autGroup_semidirect_weylGroup {Δ : Set E} (hΔ : R.IsBase Δ) :
    R.weylGroup ⊓ R.diagramAutGroup hΔ = ⊥ ∧
    R.weylGroup ⊔ R.diagramAutGroup hΔ = R.autGroup ∧
    Nonempty (R.autGroup ≃* (R.weylGroup ⋊[R.diagramConjAction hΔ] R.diagramAutGroup hΔ)) := by
  have hinf : R.weylGroup ⊓ R.diagramAutGroup hΔ = ⊥ := by
    rw [eq_bot_iff]
    rintro w ⟨hwW, _, hwΔ⟩
    rw [Subgroup.mem_bot]
    have heq : (⟨w, hwW⟩ : R.weylGroup) = 1 := (R.theorem_10_3 hΔ).2.2.2.2 ⟨w, hwW⟩ hwΔ
    exact congrArg Subtype.val heq
  -- Explicit homomorphism `ψ : W ⋊ Γ →* Aut Φ`, `(w, γ) ↦ w * γ`:
  let ψ : (R.weylGroup ⋊[R.diagramConjAction hΔ] R.diagramAutGroup hΔ) →* R.autGroup :=
    { toFun := fun p => ⟨p.left.1 * p.right.1,
        R.autGroup.mul_mem (R.weylGroup_le_autGroup p.left.2) p.right.2.1⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun p₁ p₂ => Subtype.ext (by
        change (p₁.left.1 * (p₁.right.1 * p₂.left.1 * p₁.right.1⁻¹)) * (p₁.right.1 * p₂.right.1) =
          (p₁.left.1 * p₁.right.1) * (p₂.left.1 * p₂.right.1)
        group) }
  have hψ_inj : Function.Injective ψ := by
    intro p₁ p₂ h
    have hval : p₁.left.1 * p₁.right.1 = p₂.left.1 * p₂.right.1 := congrArg Subtype.val h
    have hmem : p₂.left.1⁻¹ * p₁.left.1 ∈ R.weylGroup ⊓ R.diagramAutGroup hΔ := by
      refine ⟨R.weylGroup.mul_mem (R.weylGroup.inv_mem p₂.left.2) p₁.left.2, ?_⟩
      have heq : p₂.left.1⁻¹ * p₁.left.1 = p₂.right.1 * p₁.right.1⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul]
        calc p₁.left.1 = (p₁.left.1 * p₁.right.1) * p₁.right.1⁻¹ := by group
          _ = (p₂.left.1 * p₂.right.1) * p₁.right.1⁻¹ := by rw [hval]
          _ = p₂.left.1 * (p₂.right.1 * p₁.right.1⁻¹) := by group
      rw [heq]
      exact (R.diagramAutGroup hΔ).mul_mem p₂.right.2 ((R.diagramAutGroup hΔ).inv_mem p₁.right.2)
    rw [hinf, Subgroup.mem_bot] at hmem
    have hl : p₁.left = p₂.left := Subtype.ext (inv_mul_eq_one.mp hmem).symm
    have hr : p₁.right = p₂.right := Subtype.ext (by
      have hl' : p₁.left.1 = p₂.left.1 := congrArg Subtype.val hl
      rw [hl'] at hval; exact mul_left_cancel hval)
    exact SemidirectProduct.ext hl hr
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨σ, hσ⟩
    have hσΔ : R.IsBase ((σ : E → E) '' Δ) := R.isBase_image_autGroup hΔ hσ
    obtain ⟨w, hwΔ⟩ := (R.theorem_10_3 hΔ).2.1 ((σ : E → E) '' Δ) hσΔ
    have hγ : w.1 * σ ∈ R.diagramAutGroup hΔ := by
      refine ⟨R.autGroup.mul_mem (R.weylGroup_le_autGroup w.2) hσ, ?_⟩
      change ((w.1 : E → E) ∘ (σ : E → E)) '' Δ = Δ
      rw [Set.image_comp, hwΔ]
    exact ⟨⟨w⁻¹, ⟨w.1 * σ, hγ⟩⟩, Subtype.ext (by change w.1⁻¹ * (w.1 * σ) = σ; group)⟩
  have hsup : R.weylGroup ⊔ R.diagramAutGroup hΔ = R.autGroup := by
    apply le_antisymm
    · exact sup_le R.weylGroup_le_autGroup (R.diagramAutGroup_le_autGroup hΔ)
    · intro σ hσ
      obtain ⟨p, hp⟩ := hψ_surj ⟨σ, hσ⟩
      have hval : p.left.1 * p.right.1 = σ := congrArg Subtype.val hp
      rw [← hval]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left p.left.2) (Subgroup.mem_sup_right p.right.2)
  exact ⟨hinf, hsup, ⟨(MulEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).symm⟩⟩

/-- **§12.2 (pp. 65–66)**: Relative to any ordering `ord : Fin ℓ ≃ Δ` of a base `Δ`,
the diagram automorphism group `Γ = R.diagramAutGroup hΔ` is canonically isomorphic to
`TauCeti.matrixSymmetryGroup (R.orderedCartanMatrix hΔ ord)`. -/
def diagramAutGroupEquivMatrixSymmetry {Δ : Set E} (hΔ : R.IsBase Δ) {ℓ : ℕ} (ord : Fin ℓ ≃ Δ) :
    R.diagramAutGroup hΔ ≃* TauCeti.matrixSymmetryGroup (R.orderedCartanMatrix hΔ ord) := by
  let toPermFun : R.diagramAutGroup hΔ → Equiv.Perm (Fin ℓ) := fun τ =>
    { toFun := fun i => ord.symm ⟨τ.1 (ord i).1, by
        have h : τ.1 (ord i).1 ∈ (τ.1 : E → E) '' Δ := ⟨(ord i).1, (ord i).2, rfl⟩
        rwa [τ.2.2] at h⟩
      invFun := fun i => ord.symm ⟨τ.1⁻¹ (ord i).1, by
        have h : τ.1⁻¹ (ord i).1 ∈ ((τ.1⁻¹ : E ≃ₗ[ℝ] E) : E → E) '' Δ := ⟨(ord i).1, (ord i).2, rfl⟩
        rwa [((R.diagramAutGroup hΔ).inv_mem τ.2).2] at h⟩
      left_inv := fun i => by
        have hmem : τ.1 (ord i).1 ∈ Δ := by
          have h : τ.1 (ord i).1 ∈ (τ.1 : E → E) '' Δ := ⟨(ord i).1, (ord i).2, rfl⟩
          rwa [τ.2.2] at h
        have h1 : (ord (ord.symm ⟨τ.1 (ord i).1, hmem⟩)).1 =
            τ.1 (ord i).1 := congrArg Subtype.val (ord.apply_symm_apply _)
        apply ord.injective
        apply Subtype.ext
        rw [ord.apply_symm_apply]
        change τ.1⁻¹ (ord (ord.symm ⟨τ.1 (ord i).1, hmem⟩)).1 = (ord i).1
        rw [h1]; exact τ.1.symm_apply_apply _
      right_inv := fun i => by
        have hmem : τ.1⁻¹ (ord i).1 ∈ Δ := by
          have h : τ.1⁻¹ (ord i).1 ∈ ((τ.1⁻¹ : E ≃ₗ[ℝ] E) : E → E) '' Δ := ⟨(ord i).1, (ord i).2, rfl⟩
          rwa [((R.diagramAutGroup hΔ).inv_mem τ.2).2] at h
        have h1 : (ord (ord.symm ⟨τ.1⁻¹ (ord i).1, hmem⟩)).1 =
            τ.1⁻¹ (ord i).1 := congrArg Subtype.val (ord.apply_symm_apply _)
        apply ord.injective
        apply Subtype.ext
        rw [ord.apply_symm_apply]
        change τ.1 (ord (ord.symm ⟨τ.1⁻¹ (ord i).1, hmem⟩)).1 = (ord i).1
        rw [h1]; exact τ.1.apply_symm_apply _ }
  have htoPerm_apply : ∀ (τ : R.diagramAutGroup hΔ) (i : Fin ℓ),
      (ord (toPermFun τ i)).1 = τ.1 (ord i).1 := fun τ i =>
    congrArg Subtype.val (ord.apply_symm_apply _)
  have htoPerm_mem : ∀ τ : R.diagramAutGroup hΔ,
      toPermFun τ ∈ TauCeti.matrixSymmetryGroup (R.orderedCartanMatrix hΔ ord) := by
    intro τ
    rw [TauCeti.mem_matrixSymmetryGroup_iff]
    ext i j
    apply Int.cast_injective (α := ℝ)
    simp only [Matrix.submatrix_apply]
    rw [R.orderedCartanMatrix_cast, R.orderedCartanMatrix_cast, htoPerm_apply, htoPerm_apply]
    exact (R.lemma_9_2 τ.1 τ.2.1).2 (ord j).1 (hΔ.1 (ord j).2) (ord i).1 (hΔ.1 (ord i).2)
  let φ : R.diagramAutGroup hΔ →* TauCeti.matrixSymmetryGroup (R.orderedCartanMatrix hΔ ord) :=
    { toFun := fun τ => ⟨toPermFun τ, htoPerm_mem τ⟩
      map_one' := Subtype.ext (Equiv.ext fun i => ord.injective (Subtype.ext (by
        rw [htoPerm_apply]; rfl)))
      map_mul' := fun τ₁ τ₂ => Subtype.ext (Equiv.ext fun i => ord.injective (Subtype.ext (by
        change (ord (toPermFun (τ₁ * τ₂) i)).1 = (ord (toPermFun τ₁ (toPermFun τ₂ i))).1
        rw [htoPerm_apply, htoPerm_apply, htoPerm_apply]; rfl))) }
  have hφ_inj : Function.Injective φ := by
    intro τ₁ τ₂ h
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_injective
    refine LinearMap.ext_on (s := Δ) (by rw [hΔ.2.2.1]) fun x hx => ?_
    let i := ord.symm ⟨x, hx⟩
    have hi : (ord i).1 = x := congrArg Subtype.val (ord.apply_symm_apply ⟨x, hx⟩)
    have hperm : toPermFun τ₁ i = toPermFun τ₂ i :=
      congrArg (fun p => p.1 i) h
    have h1 := htoPerm_apply τ₁ i
    have h2 := htoPerm_apply τ₂ i
    rw [hperm] at h1
    change τ₁.1 x = τ₂.1 x
    rw [← hi, ← h1, ← h2]
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨π, hπ⟩
    rw [TauCeti.mem_matrixSymmetryGroup_iff] at hπ
    have hcart : R.orderedCartanMatrix hΔ ord = R.orderedCartanMatrix hΔ (π.trans ord) := by
      ext i j
      have h1 := congrFun₂ hπ i j
      simp only [Matrix.submatrix_apply] at h1
      rw [← h1]
      apply Int.cast_injective (α := ℝ)
      rw [R.orderedCartanMatrix_cast, R.orderedCartanMatrix_cast]
      rfl
    obtain ⟨ϕ, hϕ, _⟩ := proposition_11_1 R R hΔ hΔ ord (π.trans ord) hcart
    have hτ_aut : ϕ.toLinearEquiv ∈ R.autGroup := fun α hα => by
      rw [← ϕ.image_roots]; exact ⟨α, hα, rfl⟩
    have hτ_Δ : (ϕ.toLinearEquiv : E → E) '' Δ = Δ := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        let i := ord.symm ⟨y, hy⟩
        have hi : (ord i).1 = y := congrArg Subtype.val (ord.apply_symm_apply ⟨y, hy⟩)
        rw [← hi, hϕ i]; exact (ord (π i)).2
      · intro hx
        let j := ord.symm ⟨x, hx⟩
        have hj : (ord j).1 = x := congrArg Subtype.val (ord.apply_symm_apply ⟨x, hx⟩)
        refine ⟨(ord (π.symm j)).1, (ord (π.symm j)).2, ?_⟩
        rw [hϕ (π.symm j)]; simp [hj]
    refine ⟨⟨ϕ.toLinearEquiv, hτ_aut, hτ_Δ⟩, Subtype.ext (Equiv.ext fun i => ?_)⟩
    apply ord.injective; apply Subtype.ext
    change (ord (toPermFun ⟨ϕ.toLinearEquiv, hτ_aut, hτ_Δ⟩ i)).1 = (ord (π i)).1
    rw [htoPerm_apply]; exact hϕ i
  exact MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩

/-- For an irreducible root system `R` of Dynkin type `t = R.dynkinType hirr`,
the diagram automorphism group `Γ` is isomorphic to `t.diagramSymmetry`. -/
theorem diagramAutGroup_equiv_dynkinSymmetry (hirr : R.IsIrreducible) {Δ : Set E} (hΔ : R.IsBase Δ) :
    Nonempty (R.diagramAutGroup hΔ ≃* (R.dynkinType hirr).diagramSymmetry) := by
  obtain ⟨ord, hord⟩ := (R.dynkinType_eq_iff hirr hΔ (R.dynkinType_valid hirr)).mp rfl
  refine ⟨(R.diagramAutGroupEquivMatrixSymmetry hΔ ord).trans ?_⟩
  exact MulEquiv.subgroupCongr (by rw [TauCeti.DynkinType.diagramSymmetry, hord])

end Sec12_2

end HumphreysRootSystem

/-! ## Exact Diagram Symmetry Groups `Γ` for All 9 Irreducible Dynkin Types (Table 1, p. 66) -/

section DiagramSymmetries

/-- Helper: a subgroup `{1, g}` with `g ≠ 1` and `g * g = 1` is isomorphic to `ℤˣ` and has order 2. -/
private lemma subgroup_orderTwo_equiv_units {G : Type*} [Group G] {H : Subgroup G} {g : G}
    (hg : g ∈ H) (hne : g ≠ 1) (hsq : g * g = 1) (hclass : ∀ x, x ∈ H ↔ x = 1 ∨ x = g) :
    Nonempty (H ≃* ℤˣ) ∧ Nat.card H = 2 := by
  classical
  have hneg1 : (-1 : ℤˣ) ≠ 1 := by decide
  let toF : H → ℤˣ := fun x => if x.1 = 1 then 1 else -1
  let invF : ℤˣ → H := fun u => if u = 1 then 1 else ⟨g, hg⟩
  let e : H ≃* ℤˣ :=
    { toFun := toF
      invFun := invF
      left_inv := fun ⟨x, hx⟩ => by
        rcases (hclass x).mp hx with hx1 | hxg
        · apply Subtype.ext; change (invF (toF ⟨x, hx⟩)).1 = x
          simp [toF, invF, hx1]
        · apply Subtype.ext; change (invF (toF ⟨x, hx⟩)).1 = x
          simp [toF, invF, hxg, hne, hneg1]
      right_inv := fun u => by
        rcases Int.units_eq_one_or u with rfl | rfl
        · change toF (invF 1) = 1; simp [toF, invF]
        · change toF (invF (-1)) = -1; simp [toF, invF, hne, hneg1]
      map_mul' := fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ => by
        rcases (hclass x₁).mp hx₁ with h1 | h1 <;> rcases (hclass x₂).mp hx₂ with h2 | h2
        · change toF ⟨x₁ * x₂, _⟩ = toF ⟨x₁, _⟩ * toF ⟨x₂, _⟩; simp [toF, h1, h2]
        · change toF ⟨x₁ * x₂, _⟩ = toF ⟨x₁, _⟩ * toF ⟨x₂, _⟩; simp [toF, h1, h2, hne]
        · change toF ⟨x₁ * x₂, _⟩ = toF ⟨x₁, _⟩ * toF ⟨x₂, _⟩; simp [toF, h1, h2, hne]
        · change toF ⟨x₁ * x₂, _⟩ = toF ⟨x₁, _⟩ * toF ⟨x₂, _⟩; simp [toF, h1, h2, hne, hsq] }
  refine ⟨⟨e⟩, ?_⟩
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]; decide

/-- Helper: if `K ≃* L` and `L = ⊥`, then `K = ⊥`. -/
private lemma subgroup_eq_bot_of_mulEquiv {G H : Type*} [Group G] [Group H]
    {K : Subgroup G} {L : Subgroup H} (e : K ≃* L) (hL : L = ⊥) : K = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  have h1 : e ⟨g, hg⟩ = 1 := by
    apply Subtype.ext
    change (e ⟨g, hg⟩).1 = 1
    rw [← Subgroup.mem_bot, ← hL]
    exact (e ⟨g, hg⟩).2
  have h2 : (⟨g, hg⟩ : K) = 1 := e.injective (h1.trans (map_one e).symm)
  exact congrArg Subtype.val h2

/-- Helper: every `σ ∈ matrixSymmetryGroup M` preserves the count of entries equal to `c` in row `i`. -/
private lemma card_row_eq_of_submatrix {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    {σ : Equiv.Perm (Fin n)} (hσ : M.submatrix σ σ = M) (c : ℤ) (i : Fin n) :
    (Finset.univ.filter fun j : Fin n => M (σ i) j = c).card =
      (Finset.univ.filter fun j : Fin n => M i j = c).card := by
  refine Finset.card_bij (fun j _ => σ.symm j) (fun j hj => ?_)
    (fun _ _ _ _ h => σ.symm.injective h) (fun j hj => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have h1 := congrFun₂ hσ i (σ.symm j)
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply] at h1
    rw [← h1, hj]
  · refine ⟨σ j, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have h1 := congrFun₂ hσ i j
    simp only [Matrix.submatrix_apply] at h1
    rw [h1, hj]

/-- Helper for `A_ℓ`: entries of `CartanMatrix.A ℓ`. -/
private lemma cartanMatrix_A_eq_neg_one_iff (ℓ : ℕ) (i j : Fin ℓ) :
    CartanMatrix.A ℓ i j = -1 ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
  unfold CartanMatrix.A; simp only [Matrix.of_apply]
  by_cases h1 : i = j
  · subst h1; simp
  · simp only [h1, ↓reduceIte]
    by_cases h2 : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 <;> simp [h2]

/-- **Table 1 (`A₁`)**: `Γ(A₁) = 1`. -/
theorem diagramSymmetry_A_one : (TauCeti.DynkinType.A 1).diagramSymmetry = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro σ _
  dsimp only [TauCeti.DynkinType.rank] at σ ⊢
  ext i; fin_cases i; have := (σ 0).2; change (σ 0).1 = 0; omega

/-- **Table 1 (`A_ℓ`, `ℓ ≥ 2`)**: `Γ(A_ℓ) = {1, graphPermA ℓ} ≃* ℤˣ` (order 2). -/
theorem diagramSymmetry_A_ge_two {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (∀ σ : Equiv.Perm (Fin ℓ), σ ∈ (TauCeti.DynkinType.A ℓ).diagramSymmetry ↔
      σ = 1 ∨ σ = TauCeti.graphPermA ℓ) ∧
    Nonempty ((TauCeti.DynkinType.A ℓ).diagramSymmetry ≃* ℤˣ) ∧
    Nat.card (TauCeti.DynkinType.A ℓ).diagramSymmetry = 2 := by
  have hrev_mem : TauCeti.graphPermA ℓ ∈ (TauCeti.DynkinType.A ℓ).diagramSymmetry :=
    TauCeti.DynkinType.mem_diagramSymmetry_iff.mpr (TauCeti.cartanMatrix_A_graphPermA ℓ)
  -- Any symmetry of `A_ℓ` fixing node `0` is the identity!
  have hfix0 : ∀ σ : Equiv.Perm (Fin ℓ),
      σ ∈ (TauCeti.DynkinType.A ℓ).diagramSymmetry → σ ⟨0, by omega⟩ = ⟨0, by omega⟩ → σ = 1 := by
    intro σ hσ h0
    have hM : ∀ i j : Fin ℓ, CartanMatrix.A ℓ (σ i) (σ j) = CartanMatrix.A ℓ i j :=
      TauCeti.DynkinType.mem_diagramSymmetry_iff.mp hσ
    have hall : ∀ k : ℕ, ∀ (hk : k < ℓ), σ ⟨k, hk⟩ = ⟨k, hk⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk
        match k with
        | 0 => exact h0
        | 1 =>
          have hadj := hM ⟨0, by omega⟩ ⟨1, hk⟩
          rw [h0] at hadj
          have hneg : CartanMatrix.A ℓ ⟨0, by omega⟩ (σ ⟨1, hk⟩) = -1 := by
            rw [hadj]; exact (cartanMatrix_A_eq_neg_one_iff ℓ _ _).mpr (Or.inl rfl)
          rw [cartanMatrix_A_eq_neg_one_iff] at hneg
          exact Fin.ext (by simp at hneg ⊢; omega)
        | k + 2 =>
          have hk1 : σ ⟨k + 1, by omega⟩ = ⟨k + 1, by omega⟩ := ih (k + 1) (by omega) (by omega)
          have hk0 : σ ⟨k, by omega⟩ = ⟨k, by omega⟩ := ih k (by omega) (by omega)
          have hadj := hM ⟨k + 1, by omega⟩ ⟨k + 2, hk⟩
          rw [hk1] at hadj
          have hneg : CartanMatrix.A ℓ ⟨k + 1, by omega⟩ (σ ⟨k + 2, hk⟩) = -1 := by
            rw [hadj]; exact (cartanMatrix_A_eq_neg_one_iff ℓ _ _).mpr (Or.inl rfl)
          rw [cartanMatrix_A_eq_neg_one_iff] at hneg
          have hne : σ ⟨k + 2, hk⟩ ≠ ⟨k, by omega⟩ := by
            rw [← hk0]; exact σ.injective.ne (fun h => by have := congrArg Fin.val h; simp at this)
          have hne' : (σ ⟨k + 2, hk⟩).1 ≠ k := fun h => hne (Fin.ext h)
          exact Fin.ext (by simp at hneg ⊢; omega)
    ext i; exact congrArg Fin.val (hall i.1 i.2)
  have hclass : ∀ σ : Equiv.Perm (Fin ℓ), σ ∈ (TauCeti.DynkinType.A ℓ).diagramSymmetry ↔
      σ = 1 ∨ σ = TauCeti.graphPermA ℓ := by
    intro σ
    constructor
    · intro hσ
      -- Node `0` has degree 1; the only nodes of degree 1 are `0` and `ℓ - 1`!
      have hdeg0 : (Finset.univ.filter fun j : Fin ℓ => CartanMatrix.A ℓ ⟨0, by omega⟩ j = -1).card = 1 := by
        have heq : (Finset.univ.filter fun j : Fin ℓ => CartanMatrix.A ℓ ⟨0, by omega⟩ j = -1) =
            {⟨1, by omega⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            cartanMatrix_A_eq_neg_one_iff, Fin.ext_iff]
          constructor <;> intro h <;> omega
        rw [heq, Finset.card_singleton]
      have hsub : (CartanMatrix.A ℓ).submatrix σ σ = CartanMatrix.A ℓ :=
        TauCeti.DynkinType.mem_diagramSymmetry_iff_submatrix.mp hσ
      have hdegσ0 : (Finset.univ.filter fun j : Fin ℓ => CartanMatrix.A ℓ (σ ⟨0, by omega⟩) j = -1).card = 1 := by
        have := card_row_eq_of_submatrix hsub (-1) (⟨0, by omega⟩ : Fin ℓ)
        simpa [hdeg0] using this
      have hσ0_end : (σ ⟨0, by omega⟩).1 = 0 ∨ (σ ⟨0, by omega⟩).1 = ℓ - 1 := by
        by_contra hmid
        have hlt1 : 0 < (σ ⟨0, by omega⟩).1 := by omega
        have hlt2 : (σ ⟨0, by omega⟩).1 + 1 < ℓ := by have := (σ ⟨0, by omega⟩).2; omega
        let a : Fin ℓ := ⟨(σ ⟨0, by omega⟩).1 - 1, by omega⟩
        let b : Fin ℓ := ⟨(σ ⟨0, by omega⟩).1 + 1, by omega⟩
        have hsub' : ({a, b} : Finset (Fin ℓ)) ⊆
            Finset.univ.filter fun j : Fin ℓ => CartanMatrix.A ℓ (σ ⟨0, by omega⟩) j = -1 := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, cartanMatrix_A_eq_neg_one_iff]
          rcases hj with rfl | rfl
          · right; dsimp [a]; omega
          · left; dsimp [b]
        have hne : a ≠ b := fun h => by have := congrArg Fin.val h; dsimp [a, b] at this; omega
        have h2 : 2 ≤ (Finset.univ.filter fun j : Fin ℓ => CartanMatrix.A ℓ (σ ⟨0, by omega⟩) j = -1).card := by
          calc 2 = ({a, b} : Finset (Fin ℓ)).card := (Finset.card_pair hne).symm
            _ ≤ _ := Finset.card_le_card hsub'
        omega
      rcases hσ0_end with h0 | hlast
      · exact Or.inl (hfix0 σ hσ (Fin.ext h0))
      · right
        have hmul_mem := (TauCeti.DynkinType.A ℓ).diagramSymmetry.mul_mem hrev_mem hσ
        have hmul0 : (TauCeti.graphPermA ℓ * σ) ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
          rw [Equiv.Perm.mul_apply, TauCeti.graphPermA_apply]
          exact Fin.ext (by simp [Fin.val_rev, hlast]; omega)
        have h1 := hfix0 (TauCeti.graphPermA ℓ * σ) hmul_mem hmul0
        have hsq : TauCeti.graphPermA ℓ * TauCeti.graphPermA ℓ = 1 := by
          simpa [pow_two] using TauCeti.graphPermA_sq ℓ
        calc σ = (TauCeti.graphPermA ℓ * TauCeti.graphPermA ℓ) * σ := by rw [hsq, one_mul]
          _ = TauCeti.graphPermA ℓ * (TauCeti.graphPermA ℓ * σ) := mul_assoc _ _ _
          _ = TauCeti.graphPermA ℓ := by rw [h1, mul_one]
    · rintro (rfl | rfl)
      · exact Subgroup.one_mem _
      · exact hrev_mem
  have hne : TauCeti.graphPermA ℓ ≠ 1 := TauCeti.graphPermA_ne_one hℓ
  have hsq : TauCeti.graphPermA ℓ * TauCeti.graphPermA ℓ = 1 := by
    simpa [pow_two] using TauCeti.graphPermA_sq ℓ
  exact ⟨hclass, subgroup_orderTwo_equiv_units hrev_mem hne hsq hclass⟩

/-- **Table 1 (`B_ℓ`, `ℓ ≥ 2`)**: `Γ(B_ℓ) = 1`. -/
theorem diagramSymmetry_B_eq_bot {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (TauCeti.DynkinType.B ℓ).diagramSymmetry = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro σ hσ
  dsimp only [TauCeti.DynkinType.rank] at σ hσ ⊢
  have hM : ∀ i j : Fin ℓ, CartanMatrix.B ℓ (σ i) (σ j) = CartanMatrix.B ℓ i j :=
    TauCeti.DynkinType.mem_diagramSymmetry_iff.mp hσ
  have hneg2 : ∀ i j : Fin ℓ, CartanMatrix.B ℓ i j = -2 ↔ i.1 + 2 = ℓ ∧ j.1 + 1 = ℓ := by
    intro i j; have hi := i.2; have hj := j.2
    unfold CartanMatrix.B; simp only [Matrix.of_apply]
    by_cases h1 : i = j
    · subst h1; simp; omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i.1 + 1 = j.1
      · simp only [h2, ↓reduceIte]
        by_cases h3 : j.1 = ℓ - 1 <;> simp [h3] <;> omega
      · simp only [h2, ↓reduceIte]
        by_cases h3 : j.1 + 1 = i.1 <;> simp [h3] <;> omega
  let i2 : Fin ℓ := ⟨ℓ - 2, by omega⟩
  let i1 : Fin ℓ := ⟨ℓ - 1, by omega⟩
  have hlast2 : CartanMatrix.B ℓ (σ i2) (σ i1) = -2 := by
    rw [hM i2 i1]
    exact (hneg2 _ _).mpr ⟨by dsimp [i2]; omega, by dsimp [i1]; omega⟩
  obtain ⟨hσ2, hσ1⟩ := (hneg2 _ _).mp hlast2
  have hσ2_eq : σ i2 = i2 := Fin.ext (by change (σ i2).1 = ℓ - 2; omega)
  have hσ1_eq : σ i1 = i1 := Fin.ext (by change (σ i1).1 = ℓ - 1; omega)
  have hneg1 : ∀ i j : Fin ℓ, CartanMatrix.B ℓ i j = -1 ↔
      (i.1 + 1 = j.1 ∧ j.1 + 1 < ℓ) ∨ j.1 + 1 = i.1 := by
    intro i j; have hi := i.2; have hj := j.2
    unfold CartanMatrix.B; simp only [Matrix.of_apply]
    by_cases h1 : i = j
    · subst h1; simp
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i.1 + 1 = j.1
      · simp only [h2, ↓reduceIte]
        by_cases h3 : j.1 = ℓ - 1 <;> simp [h3] <;> omega
      · simp only [h2, ↓reduceIte]
        by_cases h3 : j.1 + 1 = i.1 <;> simp [h3] <;> omega
  -- Downward induction fixes every node from `ℓ - 1` down to `0`!
  have hdown : ∀ d : ℕ, ∀ (hd : d < ℓ), σ ⟨ℓ - 1 - d, by omega⟩ = ⟨ℓ - 1 - d, by omega⟩ := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd
      match d with
      | 0 =>
        have heq0 : (⟨ℓ - 1 - 0, by omega⟩ : Fin ℓ) = i1 := Fin.ext rfl
        rw [heq0]; exact hσ1_eq
      | 1 =>
        have heq1 : (⟨ℓ - 1 - 1, by omega⟩ : Fin ℓ) = i2 := Fin.ext (by dsimp [i2]; omega)
        rw [heq1]; exact hσ2_eq
      | d + 2 =>
        have hprev1 := ih (d + 1) (by omega) (by omega)
        have hprev0 := ih d (by omega) (by omega)
        have hadj := hM ⟨ℓ - 1 - (d + 2), by omega⟩ ⟨ℓ - 1 - (d + 1), by omega⟩
        rw [hprev1] at hadj
        have h1 : CartanMatrix.B ℓ (σ ⟨ℓ - 1 - (d + 2), by omega⟩) ⟨ℓ - 1 - (d + 1), by omega⟩ = -1 := by
          rw [hadj]; exact (hneg1 _ _).mpr (Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)
        rw [hneg1] at h1
        have hne : σ ⟨ℓ - 1 - (d + 2), by omega⟩ ≠ ⟨ℓ - 1 - d, by omega⟩ := by
          rw [← hprev0]; exact σ.injective.ne (fun h => by have := congrArg Fin.val h; simp at this; omega)
        have hne' : (σ ⟨ℓ - 1 - (d + 2), by omega⟩).1 ≠ ℓ - 1 - d := fun h => hne (Fin.ext h)
        exact Fin.ext (by simp at h1 ⊢; omega)
  ext i
  have := hdown (ℓ - 1 - i.1) (by omega)
  have heq : (⟨ℓ - 1 - (ℓ - 1 - i.1), by omega⟩ : Fin ℓ) = i := Fin.ext (by simp; omega)
  rw [heq] at this
  exact congrArg Fin.val this

/-- **Table 1 (`C_ℓ`, `ℓ ≥ 3`)**: `Γ(C_ℓ) = 1`. -/
theorem diagramSymmetry_C_eq_bot {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    (TauCeti.DynkinType.C ℓ).diagramSymmetry = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro σ hσ
  dsimp only [TauCeti.DynkinType.rank] at σ hσ ⊢
  have hM : ∀ i j : Fin ℓ, CartanMatrix.C ℓ (σ i) (σ j) = CartanMatrix.C ℓ i j :=
    TauCeti.DynkinType.mem_diagramSymmetry_iff.mp hσ
  have hneg2 : ∀ i j : Fin ℓ, CartanMatrix.C ℓ i j = -2 ↔ i.1 + 1 = ℓ ∧ j.1 + 2 = ℓ := by
    intro i j; have hi := i.2; have hj := j.2
    unfold CartanMatrix.C; simp only [Matrix.of_apply]
    by_cases h1 : i = j
    · subst h1; simp; omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i.1 + 1 = j.1
      · simp only [h2, ↓reduceIte]; omega
      · simp only [h2, ↓reduceIte]
        by_cases h3 : j.1 + 1 = i.1
        · simp only [h3, ↓reduceIte]
          by_cases h4 : i.1 = ℓ - 1 <;> simp [h4] <;> omega
        · simp [h3]; omega
  let i1 : Fin ℓ := ⟨ℓ - 1, by omega⟩
  let i2 : Fin ℓ := ⟨ℓ - 2, by omega⟩
  have hlast2 : CartanMatrix.C ℓ (σ i1) (σ i2) = -2 := by
    rw [hM i1 i2]
    exact (hneg2 _ _).mpr ⟨by dsimp [i1]; omega, by dsimp [i2]; omega⟩
  obtain ⟨hσ1, hσ2⟩ := (hneg2 _ _).mp hlast2
  have hσ1_eq : σ i1 = i1 := Fin.ext (by change (σ i1).1 = ℓ - 1; omega)
  have hσ2_eq : σ i2 = i2 := Fin.ext (by change (σ i2).1 = ℓ - 2; omega)
  have hneg1 : ∀ i j : Fin ℓ, CartanMatrix.C ℓ i j = -1 ↔
      i.1 + 1 = j.1 ∨ (j.1 + 1 = i.1 ∧ i.1 + 1 < ℓ) := by
    intro i j; have hi := i.2; have hj := j.2
    unfold CartanMatrix.C; simp only [Matrix.of_apply]
    by_cases h1 : i = j
    · subst h1; simp
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i.1 + 1 = j.1
      · simp [h2]
      · simp only [h2, ↓reduceIte]
        by_cases h3 : j.1 + 1 = i.1
        · simp only [h3, ↓reduceIte]
          by_cases h4 : i.1 = ℓ - 1 <;> simp [h4] <;> omega
        · simp [h3]
  have hdown : ∀ d : ℕ, ∀ (hd : d < ℓ), σ ⟨ℓ - 1 - d, by omega⟩ = ⟨ℓ - 1 - d, by omega⟩ := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd
      match d with
      | 0 =>
        have heq0 : (⟨ℓ - 1 - 0, by omega⟩ : Fin ℓ) = i1 := Fin.ext rfl
        rw [heq0]; exact hσ1_eq
      | 1 =>
        have heq1 : (⟨ℓ - 1 - 1, by omega⟩ : Fin ℓ) = i2 := Fin.ext (by dsimp [i2]; omega)
        rw [heq1]; exact hσ2_eq
      | d + 2 =>
        have hprev1 := ih (d + 1) (by omega) (by omega)
        have hprev0 := ih d (by omega) (by omega)
        have hadj := hM ⟨ℓ - 1 - (d + 2), by omega⟩ ⟨ℓ - 1 - (d + 1), by omega⟩
        rw [hprev1] at hadj
        have h1 : CartanMatrix.C ℓ (σ ⟨ℓ - 1 - (d + 2), by omega⟩) ⟨ℓ - 1 - (d + 1), by omega⟩ = -1 := by
          rw [hadj]; exact (hneg1 _ _).mpr (Or.inl (by dsimp only; omega))
        rw [hneg1] at h1
        have hne : σ ⟨ℓ - 1 - (d + 2), by omega⟩ ≠ ⟨ℓ - 1 - d, by omega⟩ := by
          rw [← hprev0]; exact σ.injective.ne (fun h => by have := congrArg Fin.val h; simp at this; omega)
        have hne' : (σ ⟨ℓ - 1 - (d + 2), by omega⟩).1 ≠ ℓ - 1 - d := fun h => hne (Fin.ext h)
        exact Fin.ext (by simp at h1 ⊢; omega)
  ext i
  have := hdown (ℓ - 1 - i.1) (by omega)
  have heq : (⟨ℓ - 1 - (ℓ - 1 - i.1), by omega⟩ : Fin ℓ) = i := Fin.ext (by simp; omega)
  rw [heq] at this
  exact congrArg Fin.val this

/-- **Table 1 (`D₄`)**: `Γ(D₄) ≃* S₃ = Equiv.Perm (Fin 3)` (order 6, fixing the central node `1`
and permuting the three outer nodes `{0, 2, 3}` arbitrarily). -/
theorem diagramSymmetry_D4_equiv :
    Nonempty ((TauCeti.DynkinType.D 4).diagramSymmetry ≃* Equiv.Perm (Fin 3)) ∧
    Nat.card (TauCeti.DynkinType.D 4).diagramSymmetry = 6 := by
  -- Bijection between `Fin 3` and the 3 outer nodes `{0, 2, 3}` of `D₄`:
  let outer : Fin 3 → Fin 4 | 0 => 0 | 1 => 2 | 2 => 3
  let unOuter : Fin 4 → Fin 3 | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2
  have hfix1 : ∀ σ : Equiv.Perm (Fin 4), σ ∈ (TauCeti.DynkinType.D 4).diagramSymmetry → σ 1 = 1 := by
    intro σ hσ
    have hsub : (CartanMatrix.D 4).submatrix σ σ = CartanMatrix.D 4 :=
      TauCeti.DynkinType.mem_diagramSymmetry_iff_submatrix.mp hσ
    have hdeg := card_row_eq_of_submatrix hsub (-1) (1 : Fin 4)
    have h1 : (Finset.univ.filter fun j : Fin 4 => CartanMatrix.D 4 1 j = -1).card = 3 := by decide
    rw [h1] at hdeg
    have h0 : (Finset.univ.filter fun j : Fin 4 => CartanMatrix.D 4 0 j = -1).card = 1 := by decide
    have h2 : (Finset.univ.filter fun j : Fin 4 => CartanMatrix.D 4 2 j = -1).card = 1 := by decide
    have h3 : (Finset.univ.filter fun j : Fin 4 => CartanMatrix.D 4 3 j = -1).card = 1 := by decide
    generalize hx : σ 1 = x
    rw [hx] at hdeg
    fin_cases x
    · exact absurd (h0.symm.trans hdeg) (by decide)
    · rfl
    · exact absurd (h2.symm.trans hdeg) (by decide)
    · exact absurd (h3.symm.trans hdeg) (by decide)
  have houter_ne1 : ∀ k : Fin 3, outer k ≠ 1 := fun k => by fin_cases k <;> decide
  have hun_outer : ∀ k : Fin 3, unOuter (outer k) = k := fun k => by fin_cases k <;> rfl
  have houter_un : ∀ a : Fin 4, a ≠ 1 → outer (unOuter a) = a := fun a ha => by
    fin_cases a <;> simp [outer, unOuter] at ha ⊢
  let fromPerm3 : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 4) := fun π =>
    { toFun := fun i => if i = 1 then 1 else outer (π (unOuter i))
      invFun := fun i => if i = 1 then 1 else outer (π.symm (unOuter i))
      left_inv := fun i => by
        dsimp only
        by_cases hi : i = 1
        · subst hi; simp
        · simp only [hi, ↓reduceIte, houter_ne1, hun_outer, Equiv.symm_apply_apply, houter_un i hi]
      right_inv := fun i => by
        dsimp only
        by_cases hi : i = 1
        · subst hi; simp
        · simp only [hi, ↓reduceIte, houter_ne1, hun_outer, Equiv.apply_symm_apply, houter_un i hi] }
  have hmem_from : ∀ π : Equiv.Perm (Fin 3), fromPerm3 π ∈ (TauCeti.DynkinType.D 4).diagramSymmetry := by
    intro π
    change fromPerm3 π ∈ TauCeti.matrixSymmetryGroup (CartanMatrix.D 4)
    rw [TauCeti.mem_matrixSymmetryGroup_iff]
    ext i j
    simp only [Matrix.submatrix_apply]
    have hD4 : ∀ a b : Fin 4, CartanMatrix.D 4 a b =
        if a = b then 2 else if a = 1 ∨ b = 1 then -1 else 0 := fun a b => by
      fin_cases a <;> fin_cases b <;> decide
    rw [hD4, hD4]
    have h1 : fromPerm3 π i = fromPerm3 π j ↔ i = j := (fromPerm3 π).injective.eq_iff
    have h2 : fromPerm3 π i = 1 ↔ i = 1 := by
      have : fromPerm3 π 1 = 1 := rfl
      rw [← this]; exact (fromPerm3 π).injective.eq_iff
    have h3 : fromPerm3 π j = 1 ↔ j = 1 := by
      have : fromPerm3 π 1 = 1 := rfl
      rw [← this]; exact (fromPerm3 π).injective.eq_iff
    simp only [h1, h2, h3]
  let ψ : Equiv.Perm (Fin 3) →* (TauCeti.DynkinType.D 4).diagramSymmetry :=
    { toFun := fun π => ⟨fromPerm3 π, hmem_from π⟩
      map_one' := Subtype.ext (Equiv.ext fun i => by fin_cases i <;> rfl)
      map_mul' := fun π₁ π₂ => Subtype.ext (Equiv.ext fun i => by
        dsimp only [TauCeti.DynkinType.rank] at i
        change (if i = (1 : Fin 4) then (1 : Fin 4) else outer (π₁ (π₂ (unOuter i)))) =
          if (if i = (1 : Fin 4) then (1 : Fin 4) else outer (π₂ (unOuter i))) = 1 then 1
          else outer (π₁ (unOuter (if i = (1 : Fin 4) then (1 : Fin 4) else outer (π₂ (unOuter i)))))
        by_cases hi : i = (1 : Fin 4)
        · subst hi; simp
        · simp only [hi, ↓reduceIte, houter_ne1, hun_outer]) }
  have hψ_inj : Function.Injective ψ := by
    intro π₁ π₂ h
    have hval : fromPerm3 π₁ = fromPerm3 π₂ := congrArg Subtype.val h
    apply Equiv.ext; intro k
    have hk := congrArg (fun f : Equiv.Perm (Fin 4) => f (outer k)) hval
    have hne : outer k ≠ 1 := by fin_cases k <;> decide
    have hun : unOuter (outer k) = k := by fin_cases k <;> rfl
    simp only [fromPerm3, Equiv.coe_fn_mk, hne, ↓reduceIte, hun] at hk
    have houter_inj : Function.Injective outer := fun a b hab => by
      fin_cases a <;> fin_cases b <;> simp [outer] at hab ⊢
    exact houter_inj hk
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨σ, hσ⟩
    dsimp only [TauCeti.DynkinType.rank] at σ hσ ⊢
    have h1 : σ (1 : Fin 4) = 1 := hfix1 σ hσ
    have hne : ∀ k : Fin 3, σ (outer k) ≠ (1 : Fin 4) := fun k h => by
      have : outer k = 1 := σ.injective (h.trans h1.symm)
      fin_cases k <;> simp [outer] at this
    have hne_symm : ∀ k : Fin 3, σ.symm (outer k) ≠ (1 : Fin 4) := fun k h => by
      have : outer k = 1 := by
        have h' := congrArg σ h; simp [h1] at h'; exact h'
      fin_cases k <;> simp [outer] at this
    have houter_un : ∀ a : Fin 4, a ≠ 1 → outer (unOuter a) = a := fun a ha => by
      fin_cases a <;> simp [outer, unOuter] at ha ⊢
    let π : Equiv.Perm (Fin 3) :=
      { toFun := fun k => unOuter (σ (outer k))
        invFun := fun k => unOuter (σ.symm (outer k))
        left_inv := fun k => by
          dsimp only; rw [houter_un _ (hne k), Equiv.symm_apply_apply]; fin_cases k <;> rfl
        right_inv := fun k => by
          dsimp only; rw [houter_un _ (hne_symm k), Equiv.apply_symm_apply]; fin_cases k <;> rfl }
    refine ⟨π, Subtype.ext (Equiv.ext fun i => ?_)⟩
    change (if i = (1 : Fin 4) then (1 : Fin 4) else outer (unOuter (σ (outer (unOuter i))))) = σ i
    by_cases hi : i = (1 : Fin 4)
    · subst hi; simp [h1]
    · simp only [hi, ↓reduceIte, houter_un i hi]
      exact houter_un (σ i) (fun h => hi (σ.injective (h.trans h1.symm)))
  let e : (TauCeti.DynkinType.D 4).diagramSymmetry ≃* Equiv.Perm (Fin 3) :=
    (MulEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).symm
  refine ⟨⟨e⟩, ?_⟩
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  decide

/-- Helper for `D_ℓ` (`ℓ ≥ 5`): entries `-1` of `CartanMatrix.D ℓ`. -/
private lemma cartanMatrix_D_eq_neg_one_iff {ℓ : ℕ} (hℓ : 5 ≤ ℓ) (a b : Fin ℓ) :
    CartanMatrix.D ℓ a b = -1 ↔
      (a.1 + 1 = b.1 ∧ b.1 + 2 < ℓ) ∨ (b.1 + 1 = a.1 ∧ a.1 + 2 < ℓ) ∨
      (a.1 + 3 = ℓ ∧ (b.1 + 2 = ℓ ∨ b.1 + 1 = ℓ)) ∨
      (b.1 + 3 = ℓ ∧ (a.1 + 2 = ℓ ∨ a.1 + 1 = ℓ)) := by
  have ha := a.2; have hb := b.2
  unfold CartanMatrix.D; simp only [Matrix.of_apply, show ¬ (ℓ ≤ 2) by omega, ↓reduceIte]
  by_cases h1 : a = b
  · subst h1; simp; omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : a.1 + 1 = b.1 ∧ b.1 + 2 < ℓ
    · simp [h2]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : b.1 + 1 = a.1 ∧ a.1 + 2 < ℓ
      · simp [h3]
      · simp only [h3, ↓reduceIte]
        by_cases h4 : a.1 + 3 = ℓ ∧ (b.1 + 2 = ℓ ∨ b.1 + 1 = ℓ)
        · simp [h4]
        · simp only [h4, ↓reduceIte]
          by_cases h5 : b.1 + 3 = ℓ ∧ (a.1 + 2 = ℓ ∨ a.1 + 1 = ℓ) <;> simp [h5] <;> omega

/-- **Table 1 (`D_ℓ`, `ℓ > 4`)**: `Γ(D_ℓ) = {1, graphPermD ℓ} ≃* ℤˣ` (order 2). -/
theorem diagramSymmetry_D_gt_four {ℓ : ℕ} (hℓ : 5 ≤ ℓ) :
    (∀ σ : Equiv.Perm (Fin ℓ), σ ∈ (TauCeti.DynkinType.D ℓ).diagramSymmetry ↔
      σ = 1 ∨ σ = TauCeti.graphPermD ℓ (by omega)) ∧
    Nonempty ((TauCeti.DynkinType.D ℓ).diagramSymmetry ≃* ℤˣ) ∧
    Nat.card (TauCeti.DynkinType.D ℓ).diagramSymmetry = 2 := by
  have hfork_mem : TauCeti.graphPermD ℓ (by omega) ∈ (TauCeti.DynkinType.D ℓ).diagramSymmetry :=
    TauCeti.DynkinType.mem_diagramSymmetry_iff.mpr (TauCeti.cartanMatrix_D_graphPermD ℓ (by omega))
  -- Exact degrees in `D_ℓ` (`ℓ ≥ 5`): `ℓ - 3` is the UNIQUE node of degree 3; `ℓ - 4` has degree 2;
  -- `ℓ - 2` and `ℓ - 1` have degree 1!
  have hdeg_branch : (Finset.univ.filter fun j : Fin ℓ =>
      CartanMatrix.D ℓ ⟨ℓ - 3, by omega⟩ j = -1).card = 3 := by
    have heq : (Finset.univ.filter fun j : Fin ℓ => CartanMatrix.D ℓ ⟨ℓ - 3, by omega⟩ j = -1) =
        {⟨ℓ - 4, by omega⟩, ⟨ℓ - 2, by omega⟩, ⟨ℓ - 1, by omega⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, cartanMatrix_D_eq_neg_one_iff hℓ, Fin.ext_iff]
      constructor <;> intro h <;> omega
    rw [heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [Fin.ext_iff]; omega
    · simp [Fin.ext_iff]; omega
  have hdeg_nonbranch : ∀ a : Fin ℓ, a.1 ≠ ℓ - 3 →
      (Finset.univ.filter fun j : Fin ℓ => CartanMatrix.D ℓ a j = -1).card ≤ 2 := by
    intro a ha
    by_cases ha0 : a.1 = 0
    · have heq : (Finset.univ.filter fun j : Fin ℓ => CartanMatrix.D ℓ a j = -1) = {⟨1, by omega⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          cartanMatrix_D_eq_neg_one_iff hℓ, Fin.ext_iff]
        constructor <;> intro h <;> omega
      rw [heq, Finset.card_singleton]; omega
    · by_cases hafork : a.1 = ℓ - 2 ∨ a.1 = ℓ - 1
      · have heq : (Finset.univ.filter fun j : Fin ℓ => CartanMatrix.D ℓ a j = -1) = {⟨ℓ - 3, by omega⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            cartanMatrix_D_eq_neg_one_iff hℓ, Fin.ext_iff]
          constructor <;> intro h <;> omega
        rw [heq, Finset.card_singleton]; omega
      · have heq : (Finset.univ.filter fun j : Fin ℓ => CartanMatrix.D ℓ a j = -1) =
            {⟨a.1 - 1, by omega⟩, ⟨a.1 + 1, by omega⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, cartanMatrix_D_eq_neg_one_iff hℓ, Fin.ext_iff]
          have := a.2; constructor <;> intro h <;> omega
        rw [heq]; exact Finset.card_le_two
  have hdeg_mid : (Finset.univ.filter fun j : Fin ℓ => CartanMatrix.D ℓ ⟨ℓ - 4, by omega⟩ j = -1).card = 2 := by
    have heq : (Finset.univ.filter fun j : Fin ℓ => CartanMatrix.D ℓ ⟨ℓ - 4, by omega⟩ j = -1) =
        {⟨ℓ - 5, by omega⟩, ⟨ℓ - 3, by omega⟩} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, cartanMatrix_D_eq_neg_one_iff hℓ, Fin.ext_iff]
      constructor <;> intro h <;> omega
    rw [heq, Finset.card_pair (fun h => by have := congrArg Fin.val h; simp at this; omega)]
  have hdeg_leaf : ∀ a : Fin ℓ, (a.1 = ℓ - 2 ∨ a.1 = ℓ - 1) →
      (Finset.univ.filter fun j : Fin ℓ => CartanMatrix.D ℓ a j = -1).card = 1 := by
    intro a ha
    have heq : (Finset.univ.filter fun j : Fin ℓ => CartanMatrix.D ℓ a j = -1) = {⟨ℓ - 3, by omega⟩} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        cartanMatrix_D_eq_neg_one_iff hℓ, Fin.ext_iff]
      constructor <;> intro h <;> omega
    rw [heq, Finset.card_singleton]
  have hclass : ∀ σ : Equiv.Perm (Fin ℓ), σ ∈ (TauCeti.DynkinType.D ℓ).diagramSymmetry ↔
      σ = 1 ∨ σ = TauCeti.graphPermD ℓ (by omega) := by
    intro σ
    constructor
    · intro hσ
      have hM : ∀ i j : Fin ℓ, CartanMatrix.D ℓ (σ i) (σ j) = CartanMatrix.D ℓ i j :=
        TauCeti.DynkinType.mem_diagramSymmetry_iff.mp hσ
      have hsub : (CartanMatrix.D ℓ).submatrix σ σ = CartanMatrix.D ℓ :=
        TauCeti.DynkinType.mem_diagramSymmetry_iff_submatrix.mp hσ
      -- Step 1: `σ (ℓ - 3) = ℓ - 3` (unique node of degree 3):
      have hσ_branch : σ ⟨ℓ - 3, by omega⟩ = ⟨ℓ - 3, by omega⟩ := by
        have hdeg := card_row_eq_of_submatrix hsub (-1) (⟨ℓ - 3, by omega⟩ : Fin ℓ)
        rw [hdeg_branch] at hdeg
        by_contra hne
        have hle := hdeg_nonbranch (σ ⟨ℓ - 3, by omega⟩) (fun h => hne (Fin.ext h))
        omega
      -- Step 2: `σ (ℓ - 4) = ℓ - 4` (unique neighbor of `ℓ - 3` of degree 2):
      have hσ_mid : σ ⟨ℓ - 4, by omega⟩ = ⟨ℓ - 4, by omega⟩ := by
        have hadj := hM ⟨ℓ - 3, by omega⟩ ⟨ℓ - 4, by omega⟩
        rw [hσ_branch] at hadj
        have h1 : CartanMatrix.D ℓ ⟨ℓ - 3, by omega⟩ (σ ⟨ℓ - 4, by omega⟩) = -1 := by
          rw [hadj]; exact (cartanMatrix_D_eq_neg_one_iff hℓ _ _).mpr (Or.inr (Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩))
        rw [cartanMatrix_D_eq_neg_one_iff hℓ] at h1
        have hdeg := card_row_eq_of_submatrix hsub (-1) (⟨ℓ - 4, by omega⟩ : Fin ℓ)
        rw [hdeg_mid] at hdeg
        have hlt := (σ ⟨ℓ - 4, by omega⟩).2
        have hval : (σ ⟨ℓ - 4, by omega⟩).1 = ℓ - 4 ∨
            (σ ⟨ℓ - 4, by omega⟩).1 = ℓ - 2 ∨ (σ ⟨ℓ - 4, by omega⟩).1 = ℓ - 1 := by
          dsimp only at h1; omega
        rcases hval with h | h
        · exact Fin.ext h
        · exfalso; have := hdeg_leaf _ h; omega
      -- Step 3: downward induction fixes all `0 ≤ i ≤ ℓ - 3`!
      have hdown : ∀ d : ℕ, ∀ (hd : d ≤ ℓ - 3), σ ⟨ℓ - 3 - d, by omega⟩ = ⟨ℓ - 3 - d, by omega⟩ := by
        intro d
        induction d using Nat.strong_induction_on with
        | ind d ih =>
          intro hd
          match d with
          | 0 => exact hσ_branch
          | 1 => exact hσ_mid
          | d + 2 =>
            have hprev1 := ih (d + 1) (by omega) (by omega)
            have hprev0 := ih d (by omega) (by omega)
            have hadj := hM ⟨ℓ - 3 - (d + 1), by omega⟩ ⟨ℓ - 3 - (d + 2), by omega⟩
            rw [hprev1] at hadj
            have h1 : CartanMatrix.D ℓ ⟨ℓ - 3 - (d + 1), by omega⟩ (σ ⟨ℓ - 3 - (d + 2), by omega⟩) = -1 := by
              rw [hadj]; exact (cartanMatrix_D_eq_neg_one_iff hℓ _ _).mpr (Or.inr (Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩))
            rw [cartanMatrix_D_eq_neg_one_iff hℓ] at h1
            have hne : σ ⟨ℓ - 3 - (d + 2), by omega⟩ ≠ ⟨ℓ - 3 - d, by omega⟩ := by
              rw [← hprev0]; exact σ.injective.ne (fun h => by have := congrArg Fin.val h; simp at this; omega)
            have hne' : (σ ⟨ℓ - 3 - (d + 2), by omega⟩).1 ≠ ℓ - 3 - d := fun h => hne (Fin.ext h)
            exact Fin.ext (by simp at h1 ⊢; omega)
      have hfix_stem : ∀ i : Fin ℓ, i.1 ≤ ℓ - 3 → σ i = i := fun i hi => by
        have := hdown (ℓ - 3 - i.1) (by omega)
        have heq : (⟨ℓ - 3 - (ℓ - 3 - i.1), by omega⟩ : Fin ℓ) = i := Fin.ext (by simp; omega)
        rwa [heq] at this
      -- Step 4: `σ` permutes `{ℓ - 2, ℓ - 1}`!
      have hσ2_cases : σ ⟨ℓ - 2, by omega⟩ = ⟨ℓ - 2, by omega⟩ ∨
          σ ⟨ℓ - 2, by omega⟩ = ⟨ℓ - 1, by omega⟩ := by
        by_contra h
        have hlt : (σ ⟨ℓ - 2, by omega⟩).1 ≤ ℓ - 3 := by
          have := (σ ⟨ℓ - 2, by omega⟩).2
          have h1 : (σ ⟨ℓ - 2, by omega⟩).1 ≠ ℓ - 2 := fun he => h (Or.inl (Fin.ext he))
          have h2 : (σ ⟨ℓ - 2, by omega⟩).1 ≠ ℓ - 1 := fun he => h (Or.inr (Fin.ext he))
          omega
        have hfix := hfix_stem (σ ⟨ℓ - 2, by omega⟩) hlt
        have heq := σ.injective hfix.symm
        have := congrArg Fin.val heq; omega
      have hσ1_cases : σ ⟨ℓ - 1, by omega⟩ = ⟨ℓ - 2, by omega⟩ ∨
          σ ⟨ℓ - 1, by omega⟩ = ⟨ℓ - 1, by omega⟩ := by
        by_contra h
        have hlt : (σ ⟨ℓ - 1, by omega⟩).1 ≤ ℓ - 3 := by
          have := (σ ⟨ℓ - 1, by omega⟩).2
          have h1 : (σ ⟨ℓ - 1, by omega⟩).1 ≠ ℓ - 2 := fun he => h (Or.inl (Fin.ext he))
          have h2 : (σ ⟨ℓ - 1, by omega⟩).1 ≠ ℓ - 1 := fun he => h (Or.inr (Fin.ext he))
          omega
        have hfix := hfix_stem (σ ⟨ℓ - 1, by omega⟩) hlt
        have heq := σ.injective hfix.symm
        have := congrArg Fin.val heq; omega
      rcases hσ2_cases with h2 | h2
      · left
        have h1 : σ ⟨ℓ - 1, by omega⟩ = ⟨ℓ - 1, by omega⟩ := by
          rcases hσ1_cases with h1 | h1
          · exfalso
            have := congrArg Fin.val (σ.injective (h1.trans h2.symm)); simp at this; omega
          · exact h1
        ext i
        by_cases hi : i.1 ≤ ℓ - 3
        · exact congrArg Fin.val (hfix_stem i hi)
        · have : i = ⟨ℓ - 2, by omega⟩ ∨ i = ⟨ℓ - 1, by omega⟩ := by
            have := i.2; rcases (by omega : i.1 = ℓ - 2 ∨ i.1 = ℓ - 1) with h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext h)
          rcases this with hi2 | hi1
          · rw [hi2]; exact congrArg Fin.val h2
          · rw [hi1]; exact congrArg Fin.val h1
      · right
        have h1 : σ ⟨ℓ - 1, by omega⟩ = ⟨ℓ - 2, by omega⟩ := by
          rcases hσ1_cases with h1 | h1
          · exact h1
          · exfalso
            have := congrArg Fin.val (σ.injective (h1.trans h2.symm)); simp at this; omega
        ext i
        by_cases hi : i.1 ≤ ℓ - 3
        · rw [hfix_stem i hi, TauCeti.graphPermD_apply_of_ne_of_ne ℓ (by omega) i (by omega) (by omega)]
        · have : i = ⟨ℓ - 2, by omega⟩ ∨ i = ⟨ℓ - 1, by omega⟩ := by
            have := i.2; rcases (by omega : i.1 = ℓ - 2 ∨ i.1 = ℓ - 1) with h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext h)
          rcases this with hi2 | hi1
          · rw [hi2, h2, TauCeti.graphPermD_apply_left]
          · rw [hi1, h1, TauCeti.graphPermD_apply_right]
    · rintro (rfl | rfl)
      · exact Subgroup.one_mem _
      · exact hfork_mem
  have hne : TauCeti.graphPermD ℓ (by omega) ≠ 1 := TauCeti.graphPermD_ne_one ℓ (by omega)
  have hsq : TauCeti.graphPermD ℓ (by omega) * TauCeti.graphPermD ℓ (by omega) = 1 := by
    simpa [pow_two] using TauCeti.graphPermD_sq ℓ (by omega)
  exact ⟨hclass, subgroup_orderTwo_equiv_units hfork_mem hne hsq hclass⟩

/-- **Table 1 (`E₆`)**: `Γ(E₆) = {1, graphPermE6} ≃* ℤˣ` (order 2). -/
theorem diagramSymmetry_E6_equiv :
    (∀ σ : Equiv.Perm (Fin 6), σ ∈ TauCeti.DynkinType.E6.diagramSymmetry ↔
      σ = 1 ∨ σ = TauCeti.graphPermE6) ∧
    Nonempty (TauCeti.DynkinType.E6.diagramSymmetry ≃* ℤˣ) ∧
    Nat.card TauCeti.DynkinType.E6.diagramSymmetry = 2 := by
  have hmem : TauCeti.graphPermE6 ∈ TauCeti.DynkinType.E6.diagramSymmetry :=
    TauCeti.DynkinType.mem_diagramSymmetry_iff.mpr TauCeti.cartanMatrix_E6_graphPermE6
  have hclass : ∀ σ : Equiv.Perm (Fin 6), σ ∈ TauCeti.DynkinType.E6.diagramSymmetry ↔
      σ = 1 ∨ σ = TauCeti.graphPermE6 := by
    intro σ
    constructor
    · intro hσ
      have hsub : (CartanMatrix.E 6).submatrix σ σ = CartanMatrix.E 6 :=
        TauCeti.DynkinType.cartanMatrix_E6 ▸ TauCeti.DynkinType.mem_diagramSymmetry_iff_submatrix.mp hσ
      -- `v₂ = E₆ *ᵥ (E₆ *ᵥ 1)` has values `(2, 3, 0, -3, 0, 2)`, separating `{3}`, `{1}`, `{2, 4}`, `{0, 5}`!
      have hinv (v : Fin 6 → ℤ) (hv : v ∘ σ = v) :
          (Matrix.mulVec (CartanMatrix.E 6) v) ∘ σ = Matrix.mulVec (CartanMatrix.E 6) v := by
        conv_rhs => rw [← hsub, ← hv]
        rw [Matrix.submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
      let v₂ : Fin 6 → ℤ := Matrix.mulVec (CartanMatrix.E 6) (Matrix.mulVec (CartanMatrix.E 6) fun _ => 1)
      have hv₂ : ∀ i : Fin 6, v₂ (σ i) = v₂ i := congrFun (hinv _ (hinv (fun _ => 1) rfl))
      have hv₂_val : ∀ i : Fin 6, v₂ i = match i with
          | 0 => 2 | 1 => 3 | 2 => 0 | 3 => -3 | 4 => 0 | 5 => 2 := by decide +kernel
      have hσ1 : σ 1 = 1 := by
        have h := hv₂ 1; rw [hv₂_val, hv₂_val] at h
        generalize hx : σ 1 = x at h ⊢
        fin_cases x <;> (dsimp only at h ⊢; first | rfl | omega)
      have hσ3 : σ 3 = 3 := by
        have h := hv₂ 3; rw [hv₂_val, hv₂_val] at h
        generalize hx : σ 3 = x at h ⊢
        fin_cases x <;> (dsimp only at h ⊢; first | rfl | omega)
      have hσ2 : σ 2 = 2 ∨ σ 2 = 4 := by
        have h := hv₂ 2; rw [hv₂_val, hv₂_val] at h
        generalize hx : σ 2 = x at h ⊢
        fin_cases x <;> (dsimp only at h ⊢; first | omega | (left; rfl) | (right; rfl))
      have hM : ∀ i j : Fin 6, CartanMatrix.E 6 (σ i) (σ j) = CartanMatrix.E 6 i j := fun i j =>
        congrFun₂ hsub i j
      have hσ0 : σ 0 = 0 ∨ σ 0 = 5 := by
        have h := hv₂ 0; rw [hv₂_val, hv₂_val] at h
        generalize hx : σ 0 = x at h ⊢
        fin_cases x <;> (dsimp only at h ⊢; first | omega | (left; rfl) | (right; rfl))
      have hσ5 : σ 5 = 0 ∨ σ 5 = 5 := by
        have h := hv₂ 5; rw [hv₂_val, hv₂_val] at h
        generalize hx : σ 5 = x at h ⊢
        fin_cases x <;> (dsimp only at h ⊢; first | omega | (left; rfl) | (right; rfl))
      have hσ4 : σ 4 = 2 ∨ σ 4 = 4 := by
        have h := hv₂ 4; rw [hv₂_val, hv₂_val] at h
        generalize hx : σ 4 = x at h ⊢
        fin_cases x <;> (dsimp only at h ⊢; first | omega | (left; rfl) | (right; rfl))
      rcases hσ2 with h2 | h2
      · left
        have h4 : σ 4 = 4 := hσ4.resolve_left fun h4 =>
          absurd (σ.injective (h4.trans h2.symm)) (by decide)
        have h0 : σ 0 = 0 := by
          rcases hσ0 with h0 | h0
          · exact h0
          · exfalso; have h := hM 0 2; rw [h0, h2] at h; revert h; decide
        have h5 : σ 5 = 5 := hσ5.resolve_left fun h5 =>
          absurd (σ.injective (h5.trans h0.symm)) (by decide)
        ext i; fin_cases i <;> simp [h0, hσ1, h2, hσ3, h4, h5]
      · right
        have h4 : σ 4 = 2 := hσ4.resolve_right fun h4 =>
          absurd (σ.injective (h4.trans h2.symm)) (by decide)
        have h0 : σ 0 = 5 := by
          rcases hσ0 with h0 | h0
          · exfalso; have h := hM 0 2; rw [h0, h2] at h; revert h; decide
          · exact h0
        have h5 : σ 5 = 0 := hσ5.resolve_right fun h5 =>
          absurd (σ.injective (h5.trans h0.symm)) (by decide)
        ext i; fin_cases i <;> simp [h0, hσ1, h2, hσ3, h4, h5]
    · rintro (rfl | rfl)
      · exact Subgroup.one_mem _
      · exact hmem
  have hne : TauCeti.graphPermE6 ≠ 1 := by decide
  have hsq : TauCeti.graphPermE6 * TauCeti.graphPermE6 = 1 := by decide
  exact ⟨hclass, subgroup_orderTwo_equiv_units hmem hne hsq hclass⟩

/-- **Table 1 (`E₇`)**: `Γ(E₇) = 1`. -/
theorem diagramSymmetry_E7_eq_bot : TauCeti.DynkinType.E7.diagramSymmetry = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro σ hσ
  dsimp only [TauCeti.DynkinType.rank] at σ hσ ⊢
  have hsub : (CartanMatrix.E 7).submatrix σ σ = CartanMatrix.E 7 :=
    TauCeti.DynkinType.cartanMatrix_E7 ▸ TauCeti.DynkinType.mem_diagramSymmetry_iff_submatrix.mp hσ
  have hinv (v : Fin 7 → ℤ) (hv : v ∘ σ = v) :
      (Matrix.mulVec (CartanMatrix.E 7) v) ∘ σ = Matrix.mulVec (CartanMatrix.E 7) v := by
    conv_rhs => rw [← hsub, ← hv]
    rw [Matrix.submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  have hfix := hinv _ (hinv _ (hinv _ (hinv (fun _ => 1) rfl)))
  have hinj : Function.Injective (Matrix.mulVec (CartanMatrix.E 7) (Matrix.mulVec (CartanMatrix.E 7)
      (Matrix.mulVec (CartanMatrix.E 7) (Matrix.mulVec (CartanMatrix.E 7) fun _ => (1 : ℤ))))) := by
    decide +kernel
  ext i
  exact congrArg Fin.val (hinj (congrFun hfix i))

/-- **Table 1 (`E₈`)**: `Γ(E₈) = 1` (reusing `TauCeti.DynkinType.diagramSymmetry_E8_eq_bot`). -/
theorem diagramSymmetry_E8_eq_bot : TauCeti.DynkinType.E8.diagramSymmetry = ⊥ :=
  TauCeti.DynkinType.diagramSymmetry_E8_eq_bot

/-- **Table 1 (`F₄`)**: `Γ(F₄) = 1`. -/
theorem diagramSymmetry_F4_eq_bot : TauCeti.DynkinType.F4.diagramSymmetry = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro σ hσ
  dsimp only [TauCeti.DynkinType.rank] at σ hσ ⊢
  have hsub : CartanMatrix.F₄.submatrix σ σ = CartanMatrix.F₄ :=
    TauCeti.DynkinType.cartanMatrix_F4 ▸ TauCeti.DynkinType.mem_diagramSymmetry_iff_submatrix.mp hσ
  have hM : ∀ i j : Fin 4, CartanMatrix.F₄ (σ i) (σ j) = CartanMatrix.F₄ i j := fun i j =>
    congrFun₂ hsub i j
  have h12 : CartanMatrix.F₄ (σ 1) (σ 2) = -2 := by rw [hM 1 2]; decide
  have hσ1 : σ 1 = 1 := by
    generalize hx1 : σ 1 = x1 at h12 ⊢
    generalize hx2 : σ 2 = x2 at h12
    fin_cases x1 <;> fin_cases x2 <;> revert h12 <;> decide
  have hσ2 : σ 2 = 2 := by
    rw [hσ1] at h12
    generalize hx2 : σ 2 = x2 at h12 ⊢
    fin_cases x2 <;> revert h12 <;> decide
  have h01 : CartanMatrix.F₄ (σ 0) 1 = -1 := by rw [← hσ1, hM 0 1]; decide
  have hσ0 : σ 0 = 0 := by
    have hne : σ 0 ≠ 2 := fun h => by have := σ.injective (h.trans hσ2.symm); revert this; decide
    generalize hx0 : σ 0 = x0 at h01 hne ⊢
    fin_cases x0
    · dsimp only; rfl
    · exfalso; revert h01; decide
    · exact absurd rfl hne
    · exfalso; revert h01; decide
  have hσ3 : σ 3 = 3 := by
    generalize hx3 : σ 3 = x3
    fin_cases x3
    · exact absurd (σ.injective (hx3.trans hσ0.symm)) (by decide)
    · exact absurd (σ.injective (hx3.trans hσ1.symm)) (by decide)
    · exact absurd (σ.injective (hx3.trans hσ2.symm)) (by decide)
    · rfl
  exact Equiv.ext fun i => by
    change σ i = i
    fin_cases i
    · exact hσ0
    · exact hσ1
    · exact hσ2
    · exact hσ3

/-- **Table 1 (`G₂`)**: `Γ(G₂) = 1`. -/
theorem diagramSymmetry_G2_eq_bot : TauCeti.DynkinType.G2.diagramSymmetry = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro σ hσ
  dsimp only [TauCeti.DynkinType.rank] at σ hσ ⊢
  have hM : ∀ i j : Fin 2, TauCeti.DynkinType.G2.cartanMatrix (σ i) (σ j) =
      TauCeti.DynkinType.G2.cartanMatrix i j :=
    TauCeti.DynkinType.mem_diagramSymmetry_iff.mp hσ
  have h01 := hM 0 1
  generalize hx0 : σ 0 = x0 at h01
  generalize hx1 : σ 1 = x1 at h01
  fin_cases x0 <;> fin_cases x1
  · exact absurd (σ.injective (hx0.trans hx1.symm)) (by decide)
  · exact Equiv.ext fun i => by
      change σ i = i
      fin_cases i
      · exact hx0
      · exact hx1
  · exfalso; revert h01; decide
  · exact absurd (σ.injective (hx0.trans hx1.symm)) (by decide)

end DiagramSymmetries

/-! ## Dominant-Vector Descent Lemma & Unified Orbit–Stabilizer Order Formula -/

namespace HumphreysRootSystem

section OrbitStabilizer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (R : HumphreysRootSystem E)

/-- **Dominant-vector descent lemma** (reused for §12 Table 2 and §13 Lemma 13.2A):
If `v ∈ E` is dominant (`∀ α ∈ Δ, 0 ≤ ⟪v, α⟫`) and has integral pairings with `Δ`
(`∀ α ∈ Δ, ∃ k : ℤ, cartanBracket v α = k`), then for every `w ∈ W`,
`v - w v ∈ AddSubmonoid.closure Δ` (equivalently `R.rootOrder Δ (w v) v`!). -/
theorem dominant_sub_weyl_mem_closure {Δ : Set E} (hΔ : R.IsBase Δ) {v : E}
    (hdom : ∀ α ∈ Δ, 0 ≤ ⟪v, α⟫)
    (hint : ∀ α ∈ Δ, ∃ k : ℤ, cartanBracket v α = k)
    (w : R.weylGroup) :
    v - w.1 v ∈ AddSubmonoid.closure Δ := by
  have : Finite R.Φ := R.finite.to_subtype
  have hnegPos_zero : ∀ u : R.weylGroup, R.negPosCount Δ u = 0 → u = 1 := by
    intro u hu
    have hsub_fin : ({β ∈ R.posRoots Δ | u.1 β ∈ R.negRoots Δ} : Set E).Finite :=
      R.finite.subset fun _ h => h.1.1
    have hempty : {β ∈ R.posRoots Δ | u.1 β ∈ R.negRoots Δ} = ∅ :=
      (Set.ncard_eq_zero hsub_fin).mp hu
    have hinv_empty : TauCeti.inversions R.toRootPairing (R.toMathlibBase hΔ)
        (R.weylGroupEquivMathlib u) = ∅ := by
      ext a
      simp only [TauCeti.mem_inversions, Set.mem_empty_iff_false, iff_false, not_and]
      intro hpos hneg
      have h1 : a.1 ∈ R.posRoots Δ := (R.toMathlibBase_isPos_iff hΔ a).mp hpos
      have h2 : u.1 a.1 ∈ R.negRoots Δ := by
        simpa using (R.toMathlibBase_not_isPos_iff hΔ _).mp hneg
      have hmem : a.1 ∈ ({β ∈ R.posRoots Δ | u.1 β ∈ R.negRoots Δ} : Set E) := ⟨h1, h2⟩
      rw [hempty] at hmem; exact hmem
    have h1 := TauCeti.eq_one_of_inversions_eq_empty hinv_empty
    exact R.weylGroupEquivMathlib.injective (by rw [map_one]; exact h1)
  have hnegPos_mul_simple : ∀ (w' : R.weylGroup) {α : E} (hα : α ∈ Δ),
      w'.1 α ∈ R.posRoots Δ →
      R.negPosCount Δ (w' * ⟨reflectionEquiv α, R.reflectionEquiv_mem_weylGroup (hΔ.1 hα)⟩) =
        R.negPosCount Δ w' + 1 := by
    intro w' α hα hw'α
    let s : R.weylGroup := ⟨reflectionEquiv α, R.reflectionEquiv_mem_weylGroup (hΔ.1 hα)⟩
    let S₁ : Set E := {β ∈ R.posRoots Δ | (w' * s).1 β ∈ R.negRoots Δ}
    let S₂ : Set E := {γ ∈ R.posRoots Δ | w'.1 γ ∈ R.negRoots Δ}
    have hbij := (R.lemma_10_2B hΔ hα).1
    have hα_pos : α ∈ R.posRoots Δ := ⟨hΔ.1 hα, AddSubmonoid.subset_closure hα⟩
    have hS_eq : S₁ = insert α ((reflection α) '' S₂) := by
      ext β
      simp only [S₁, S₂, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_image]
      constructor
      · rintro ⟨hβpos, hβneg⟩
        by_cases hβα : β = α
        · exact Or.inl hβα
        · right
          have hγmem : reflection α β ∈ R.posRoots Δ \ {α} := hbij.mapsTo ⟨hβpos, hβα⟩
          refine ⟨reflection α β, ⟨hγmem.1, ?_⟩, reflection_involutive α β⟩
          exact hβneg
      · rintro (hβα | ⟨γ, ⟨hγpos, hγneg⟩, rfl⟩)
        · rw [hβα]
          refine ⟨hα_pos, ?_⟩
          have h1 : (w' * s).1 α = -(w'.1 α) := by
            change w'.1 (reflection α α) = -(w'.1 α)
            rw [reflection_self (R.ne_zero (hΔ.1 hα)), map_neg]
          rw [h1]
          exact ⟨R.neg_mem hw'α.1, by simpa using hw'α.2⟩
        · have hγα : γ ≠ α := fun h => by
            subst h; exact Set.disjoint_left.mp (R.posRoots_disjoint_negRoots hΔ) hw'α hγneg
          have himg : reflection α γ ∈ R.posRoots Δ \ {α} := hbij.mapsTo ⟨hγpos, hγα⟩
          refine ⟨himg.1, ?_⟩
          change w'.1 (reflection α (reflection α γ)) ∈ R.negRoots Δ
          rw [reflection_involutive]; exact hγneg
    have hnotmem : α ∉ (reflection α) '' S₂ := by
      rintro ⟨γ, ⟨hγpos, hγneg⟩, hγeq⟩
      have hγα : γ ≠ α := fun h => by
        subst h; exact Set.disjoint_left.mp (R.posRoots_disjoint_negRoots hΔ) hw'α hγneg
      exact (hbij.mapsTo ⟨hγpos, hγα⟩).2 hγeq
    have hS₂_fin : S₂.Finite := R.finite.subset fun _ h => h.1.1
    change S₁.ncard = S₂.ncard + 1
    rw [hS_eq, Set.ncard_insert_of_notMem hnotmem (hS₂_fin.image _),
      Set.ncard_image_of_injective _ (reflection_involutive α).injective]
  suffices ∀ n : ℕ, ∀ w : R.weylGroup, R.negPosCount Δ w = n →
      v - w.1 v ∈ AddSubmonoid.closure Δ from this (R.negPosCount Δ w) w rfl
  intro n
  induction n with
  | zero =>
    intro w hw
    have hw1 : w = 1 := hnegPos_zero w hw
    subst hw1; simp
  | succ n ih =>
    intro w hw
    -- Find a simple root `α ∈ Δ` with `w α ∈ Φ⁻`, so `n(w * σ_α) = n` and `(w * σ_α) α ∈ Φ⁺`!
    have hex : ∃ α ∈ Δ, w.1 α ∈ R.negRoots Δ := by
      by_contra hall
      push Not at hall
      have hwpos : ∀ α ∈ Δ, w.1 α ∈ R.posRoots Δ := fun α hα => by
        have hmem : w.1 α ∈ R.Φ := R.weylGroup_mapsTo w.2 α (hΔ.1 hα)
        rw [← R.posRoots_union_negRoots hΔ] at hmem
        exact hmem.resolve_right (hall α hα)
      have hwlen0 : R.negPosCount Δ w = 0 := by
        unfold negPosCount
        have hempty : {β ∈ R.posRoots Δ | w.1 β ∈ R.negRoots Δ} = ∅ := by
          ext β; simp only [Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨_, hcl⟩, hwβ⟩
          have hpos_img : w.1 β ∈ AddSubmonoid.closure Δ := by
            refine AddSubmonoid.closure_induction
              (fun α hα => (hwpos α hα).2)
              (by rw [map_zero]; exact AddSubmonoid.zero_mem _)
              (fun x y _ _ hx hy => by rw [map_add]; exact AddSubmonoid.add_mem _ hx hy) hcl
          exact Set.disjoint_left.mp (R.posRoots_disjoint_negRoots hΔ) ⟨hwβ.1, hpos_img⟩ hwβ
        rw [hempty, Set.ncard_empty]
      omega
    obtain ⟨α, hα, hwα_neg⟩ := hex
    let s : R.weylGroup := ⟨reflectionEquiv α, R.reflectionEquiv_mem_weylGroup (hΔ.1 hα)⟩
    let w' : R.weylGroup := w * s
    have hs_sq : s * s = 1 := Subtype.ext (LinearEquiv.ext fun x => by
      change reflection α (reflection α x) = x; exact reflection_involutive α x)
    have hw_eq : w = w' * s := by simp [w', mul_assoc, hs_sq]
    have hw'α_pos : w'.1 α ∈ R.posRoots Δ := by
      have : w'.1 α = -(w.1 α) := by
        change w.1 (reflection α α) = -(w.1 α)
        rw [reflection_self (R.ne_zero (hΔ.1 hα)), map_neg]
      rw [this]
      exact ⟨R.neg_mem hwα_neg.1, by simpa using hwα_neg.2⟩
    have hw'_len : R.negPosCount Δ w' = n := by
      have hstep := hnegPos_mul_simple w' hα hw'α_pos
      change R.negPosCount Δ (w' * s) = R.negPosCount Δ w' + 1 at hstep
      rw [← hw_eq, hw] at hstep
      omega
    have hih := ih w' hw'_len
    obtain ⟨k, hk⟩ := hint α hα
    have hk_nonneg : 0 ≤ k := by
      have hpos : 0 < ⟪α, α⟫ := real_inner_self_pos.mpr (R.ne_zero (hΔ.1 hα))
      have hbr_nonneg : 0 ≤ cartanBracket v α := by
        rw [cartanBracket]; exact div_nonneg (mul_nonneg (by norm_num) (hdom α hα)) hpos.le
      rw [hk] at hbr_nonneg
      exact_mod_cast hbr_nonneg
    have hdecomp : v - w.1 v = (v - w'.1 v) + k.toNat • (w'.1 α) := by
      have hws : w.1 v = w'.1 (v - (k : ℝ) • α) := by
        rw [hw_eq]
        change w'.1 (reflection α v) = _
        rw [reflection_apply, hk]
      have hk_nat : (k : ℝ) = ((k.toNat : ℕ) : ℝ) := by
        have : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk_nonneg
        exact_mod_cast this.symm
      rw [hws, map_sub, map_smul, hk_nat, Nat.cast_smul_eq_nsmul ℝ]
      abel
    rw [hdecomp]
    exact AddSubmonoid.add_mem _ hih (nsmul_mem hw'α_pos.2 k.toNat)

/-- Corollary for irreducible root systems: for any root `α₀ ∈ R.Φ`, there is a **unique**
dominant root `β ∈ R.Φ` of norm `‖α₀‖`, and it satisfies `R.rootOrder Δ γ β` for every
`γ ∈ R.Φ` with `‖γ‖ = ‖α₀‖`! -/
theorem existsUnique_dominant_root_of_norm (hirr : R.IsIrreducible) {Δ : Set E} (hΔ : R.IsBase Δ)
    {α₀ : E} (hα₀ : α₀ ∈ R.Φ) :
    ∃! β : E, β ∈ R.Φ ∧ ‖β‖ = ‖α₀‖ ∧ ∀ α ∈ Δ, 0 ≤ ⟪β, α⟫ := by
  -- Existence: conjugate `α₀` into the closed fundamental Weyl chamber by Exercise 10.14!
  obtain ⟨w, hw⟩ := R.exercise_10_14 hΔ α₀
  have hβΦ : w.1 α₀ ∈ R.Φ := R.weylGroup_mapsTo w.2 α₀ hα₀
  have hβnorm : ‖w.1 α₀‖ = ‖α₀‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, R.weylGroup_inner w.2]
  refine ⟨w.1 α₀, ⟨hβΦ, hβnorm, hw⟩, ?_⟩
  rintro β' ⟨hβ'Φ, hβ'norm, hβ'dom⟩
  obtain ⟨u, hu⟩ := (R.lemma_10_4C hirr).2 (w.1 α₀) hβΦ β' hβ'Φ (hβnorm.trans hβ'norm.symm)
  exact ((R.lemma_10_3B hΔ hw hβ'dom hu).2).symm

/-- Any dominant root `β ∈ R.Φ` of an irreducible root system is maximal in `rootOrder` among
all roots of norm `‖β‖`. -/
theorem dominant_root_ge_of_norm_eq (hirr : R.IsIrreducible) {Δ : Set E} (hΔ : R.IsBase Δ)
    {β : E} (hβΦ : β ∈ R.Φ) (hβdom : ∀ α ∈ Δ, 0 ≤ ⟪β, α⟫)
    {γ : E} (hγΦ : γ ∈ R.Φ) (hnorm : ‖γ‖ = ‖β‖) :
    R.rootOrder Δ γ β := by
  obtain ⟨w, hw⟩ := (R.lemma_10_4C hirr).2 β hβΦ γ hγΦ hnorm.symm
  rw [R.rootOrder_iff hΔ, ← hw]
  exact R.dominant_sub_weyl_mem_closure hΔ hβdom (fun α hα => R.pairing_int α (hΔ.1 hα) β hβΦ) w

/-- **Unified Orbit–Stabilizer Order Formula** (for computing `|W(F₄)|, |W(E₆)|, |W(E₇)|, |W(E₈)|`):
Let `R` be irreducible with base `Δ`, and let `β ∈ R.Φ` be dominant (`∀ α ∈ Δ, 0 ≤ ⟪β, α⟫`).
Let `Δ' = {α ∈ Δ | ⟪β, α⟫ = 0}` and `R' = R.parabolicRootSystem hΔ Δ' (fun _ h => h.1)`.
Then:
`Nat.card R.weylGroup = ({γ ∈ R.Φ | ‖γ‖ = ‖β‖}).ncard * Nat.card R'.weylGroup`. -/
theorem card_weylGroup_eq_orbit_mul_parabolic (hirr : R.IsIrreducible) {Δ : Set E} (hΔ : R.IsBase Δ)
    {β : E} (hβΦ : β ∈ R.Φ) (hβdom : ∀ α ∈ Δ, 0 ≤ ⟪β, α⟫) :
    Nat.card R.weylGroup =
      ({γ ∈ R.Φ | ‖γ‖ = ‖β‖}).ncard *
      Nat.card (R.parabolicRootSystem hΔ {α ∈ Δ | ⟪β, α⟫ = 0} (fun _ h => h.1)).weylGroup := by
  let Δ' : Set E := {α ∈ Δ | ⟪β, α⟫ = 0}
  have hΔ'sub : Δ' ⊆ Δ := fun _ h => h.1
  let E' : Submodule ℝ E := Submodule.span ℝ Δ'
  let R' : HumphreysRootSystem E' := R.parabolicRootSystem hΔ Δ' hΔ'sub
  let baseR' : Set E' := E'.subtype ⁻¹' Δ'
  have hbaseR' : R'.IsBase baseR' := R.parabolicRootSystem_isBase hΔ Δ' hΔ'sub
  -- Let `W` act on `E` via its `LinearEquiv` action!
  letI : MulAction R.weylGroup E :=
    { smul := fun w x => w.1 x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  -- Step 1: `MulAction.orbit R.weylGroup β = {γ ∈ R.Φ | ‖γ‖ = ‖β‖}` (by Lemma 10.4C):
  have horbit : (MulAction.orbit R.weylGroup β : Set E) = {γ ∈ R.Φ | ‖γ‖ = ‖β‖} := by
    ext γ
    simp only [MulAction.mem_orbit_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨R.weylGroup_mapsTo w.2 β hβΦ, ?_⟩
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq]
      exact R.weylGroup_inner w.2 β β
    · rintro ⟨hγΦ, hnorm⟩
      exact (R.lemma_10_4C hirr).2 β hβΦ γ hγΦ hnorm.symm
  -- Step 2: `MulAction.stabilizer R.weylGroup β = Subgroup.closure {σ_α | α ∈ Δ'}` (by Lemma 10.3B):
  let genSet : Set R.weylGroup :=
    {s : R.weylGroup | ∃ (α : E) (hα : α ∈ Δ'),
      s = ⟨reflectionEquiv α, R.reflectionEquiv_mem_weylGroup (hΔ.1 (hΔ'sub hα))⟩}
  have hstab_eq : MulAction.stabilizer R.weylGroup β = Subgroup.closure genSet := by
    apply le_antisymm
    · intro w hw
      have h10_3B := (R.lemma_10_3B hΔ hβdom hβdom hw).1
      refine Subgroup.closure_mono ?_ h10_3B
      rintro s ⟨α, hα, hfix, rfl⟩
      refine ⟨α, ⟨hα, ?_⟩, rfl⟩
      have hsub : β - reflection α β = 0 := sub_eq_zero.mpr hfix.symm
      rw [reflection_apply, sub_sub_cancel] at hsub
      have hbr0 : cartanBracket β α = 0 := (smul_eq_zero.mp hsub).resolve_right (R.ne_zero (hΔ.1 hα))
      exact (cartanBracket_eq_zero_iff (R.ne_zero (hΔ.1 hα))).mp hbr0
    · rw [Subgroup.closure_le]
      rintro _ ⟨α, ⟨hαΔ, hα0⟩, rfl⟩
      show reflection α β = β
      rw [reflection_apply, cartanBracket, hα0]; simp
  -- Step 3: Every `w ∈ Stab_W(β)` maps `E'` to `E'` and fixes `E'ᗮ` pointwise!
  have hmaps_E' : ∀ w ∈ MulAction.stabilizer R.weylGroup β, ∀ x ∈ E', w.1 x ∈ E' := by
    intro w hw
    rw [hstab_eq] at hw
    refine Subgroup.closure_induction ?_ (fun x hx => hx)
      (fun a b _ _ ha hb x hx => ha _ (hb x hx))
      (fun a _ ha x hx => ?_) hw
    · rintro _ ⟨α, hα, rfl⟩ x hx
      show reflection α x ∈ E'
      rw [reflection_apply]
      exact E'.sub_mem hx (E'.smul_mem _ (Submodule.subset_span hα))
    · -- `a⁻¹` also preserves `E'` because `a` is an injective linear map on finite-dim `E'`:
      have hmap_le : E'.map a.1.toLinearMap ≤ E' := by
        rintro _ ⟨y, hy, rfl⟩; exact ha y hy
      have hfin : Module.finrank ℝ (E'.map a.1.toLinearMap) = Module.finrank ℝ E' :=
        LinearEquiv.finrank_map_eq a.1 E'
      have hmap_eq : E'.map a.1.toLinearMap = E' := Submodule.eq_of_le_of_finrank_eq hmap_le hfin
      have hx' : x ∈ E'.map a.1.toLinearMap := hmap_eq.symm ▸ hx
      rcases hx' with ⟨y, hy, rfl⟩
      simpa using hy
  have hfix_orth : ∀ w ∈ MulAction.stabilizer R.weylGroup β, ∀ x ∈ E'ᗮ, w.1 x = x := by
    intro w hw
    rw [hstab_eq] at hw
    refine Subgroup.closure_induction ?_ (fun _ _ => rfl)
      (fun a b _ _ ha hb x hx => by change a.1 (b.1 x) = x; rw [hb x hx, ha x hx])
      (fun a _ ha x hx => by
        change a.1.symm x = x
        have := congrArg a.1.symm (ha x hx); simpa using this.symm) hw
    · rintro _ ⟨α, hα, rfl⟩ x hx
      show reflection α x = x
      have h0 : ⟪x, α⟫ = 0 := by
        rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).mp hx α (Submodule.subset_span hα)
      rw [reflection_apply, cartanBracket, h0]; simp
  -- Step 4: Restriction homomorphism `res : Stab_W(β) →* R'.weylGroup` is a `MulEquiv`!
  let resLin : (w : MulAction.stabilizer R.weylGroup β) → (E' ≃ₗ[ℝ] E') := fun w =>
    { toFun := fun x => ⟨w.1.1 x.1, hmaps_E' w.1 w.2 x.1 x.2⟩
      invFun := fun x => ⟨w.1.1.symm x.1, hmaps_E' w.1⁻¹ ((MulAction.stabilizer R.weylGroup β).inv_mem w.2) x.1 x.2⟩
      map_add' := fun x y => Subtype.ext (w.1.1.map_add x.1 y.1)
      map_smul' := fun r x => Subtype.ext (w.1.1.map_smul r x.1)
      left_inv := fun x => Subtype.ext (w.1.1.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (w.1.1.apply_symm_apply x.1) }
  have hres_refl : ∀ (α : E) (hα : α ∈ Δ'),
      resLin ⟨⟨reflectionEquiv α, R.reflectionEquiv_mem_weylGroup (hΔ.1 (hΔ'sub hα))⟩,
        hstab_eq.symm ▸ Subgroup.subset_closure ⟨α, hα, rfl⟩⟩ =
      reflectionEquiv (⟨α, Submodule.subset_span hα⟩ : E') := fun α hα => by
    apply LinearEquiv.ext; intro x; apply Subtype.ext
    change reflection α x.1 = (reflection (⟨α, Submodule.subset_span hα⟩ : E') x).1
    rw [reflection_apply, reflection_apply, cartanBracket_subtype]
    simp
  have hres_mem : ∀ w : MulAction.stabilizer R.weylGroup β, resLin w ∈ R'.weylGroup := by
    rintro ⟨w, hw⟩
    rw [hstab_eq] at hw
    have hmul : ∀ (a b : MulAction.stabilizer R.weylGroup β),
        resLin (a * b) = resLin a * resLin b := fun a b =>
      LinearEquiv.ext fun x => Subtype.ext rfl
    -- Induction on `Subgroup.closure genSet`:
    have hpred : ∀ u : R.weylGroup, (hu : u ∈ Subgroup.closure genSet) →
        resLin ⟨u, hstab_eq.symm ▸ hu⟩ ∈ R'.weylGroup := by
      intro u hu
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨α, hα, rfl⟩
        rw [hres_refl α hα]
        exact R'.reflectionEquiv_mem_weylGroup ⟨hΔ.1 (hΔ'sub hα), Submodule.subset_span hα⟩
      · have : resLin ⟨1, hstab_eq.symm ▸ Subgroup.one_mem _⟩ = 1 :=
          LinearEquiv.ext fun x => Subtype.ext rfl
        rw [this]; exact Subgroup.one_mem _
      · intro a b ha hb iha ihb
        have : resLin ⟨a * b, hstab_eq.symm ▸ Subgroup.mul_mem _ ha hb⟩ =
            resLin ⟨a, hstab_eq.symm ▸ ha⟩ * resLin ⟨b, hstab_eq.symm ▸ hb⟩ :=
          LinearEquiv.ext fun x => Subtype.ext rfl
        rw [this]; exact Subgroup.mul_mem _ iha ihb
      · intro a ha iha
        have : resLin ⟨a⁻¹, hstab_eq.symm ▸ Subgroup.inv_mem _ ha⟩ =
            (resLin ⟨a, hstab_eq.symm ▸ ha⟩)⁻¹ :=
          LinearEquiv.ext fun x => Subtype.ext rfl
        rw [this]; exact Subgroup.inv_mem _ iha
    exact hpred w hw
  let res : MulAction.stabilizer R.weylGroup β →* R'.weylGroup :=
    { toFun := fun w => ⟨resLin w, hres_mem w⟩
      map_one' := Subtype.ext (LinearEquiv.ext fun x => Subtype.ext rfl)
      map_mul' := fun _ _ => Subtype.ext (LinearEquiv.ext fun x => Subtype.ext rfl) }
  have hres_inj : Function.Injective res := by
    intro w₁ w₂ h
    apply Subtype.ext; apply Subtype.ext; apply LinearEquiv.ext; intro x
    have hdecomp : x ∈ E' ⊔ E'ᗮ := by rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
    rcases Submodule.mem_sup.mp hdecomp with ⟨y, hy, z, hz, rfl⟩
    rw [map_add, map_add, hfix_orth w₁.1 w₁.2 z hz, hfix_orth w₂.1 w₂.2 z hz]
    have hy_eq : (resLin w₁ ⟨y, hy⟩).1 = (resLin w₂ ⟨y, hy⟩).1 :=
      congrArg (fun f : R'.weylGroup => (f.1 ⟨y, hy⟩).1) h
    exact congrArg (· + z) hy_eq
  have hres_surj : Function.Surjective res := by
    intro u
    have hgen := (R'.theorem_10_3 hbaseR').2.2.2.1
    have hu : u.1 ∈ Subgroup.closure {s : E' ≃ₗ[ℝ] E' | ∃ α ∈ baseR', s = reflectionEquiv α} := by
      rw [← hgen]; exact u.2
    have hsub : ∀ f ∈ Subgroup.closure {s : E' ≃ₗ[ℝ] E' | ∃ α ∈ baseR', s = reflectionEquiv α},
        ∃ w : MulAction.stabilizer R.weylGroup β, resLin w = f := by
      intro f hf
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨⟨α, hαE'⟩, hαb, rfl⟩
        exact ⟨⟨⟨reflectionEquiv α, R.reflectionEquiv_mem_weylGroup (hΔ.1 (hΔ'sub hαb))⟩,
          hstab_eq.symm ▸ Subgroup.subset_closure ⟨α, hαb, rfl⟩⟩, hres_refl α hαb⟩
      · exact ⟨1, LinearEquiv.ext fun _ => Subtype.ext rfl⟩
      · rintro f₁ f₂ _ _ ⟨w₁, rfl⟩ ⟨w₂, rfl⟩
        exact ⟨w₁ * w₂, LinearEquiv.ext fun _ => Subtype.ext rfl⟩
      · rintro f₁ _ ⟨w₁, rfl⟩
        exact ⟨w₁⁻¹, LinearEquiv.ext fun _ => Subtype.ext rfl⟩
    obtain ⟨w, hw⟩ := hsub u.1 hu
    exact ⟨w, Subtype.ext hw⟩
  let eStab : MulAction.stabilizer R.weylGroup β ≃* R'.weylGroup :=
    MulEquiv.ofBijective res ⟨hres_inj, hres_surj⟩
  -- Step 5: Orbit–Stabilizer Theorem!
  have hfinW : Finite R.weylGroup := by
    haveI : Finite R.Φ := R.finite.to_subtype
    exact Finite.of_injective R.weylGroupToPerm R.weylGroupToPerm_injective
  haveI : Fintype R.weylGroup := Fintype.ofFinite R.weylGroup
  have hfinOrb : Finite (MulAction.orbit R.weylGroup β) := by
    have hsub : (MulAction.orbit R.weylGroup β : Set E).Finite := by
      rw [horbit]; exact R.finite.subset fun _ h => h.1
    exact hsub.to_subtype
  haveI : Fintype (MulAction.orbit R.weylGroup β) := Fintype.ofFinite _
  haveI : Fintype (MulAction.stabilizer R.weylGroup β) := Fintype.ofFinite _
  have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group R.weylGroup β
  rw [Nat.card_eq_fintype_card, ← hos, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    Nat.card_congr eStab.toEquiv, Nat.card_coe_set_eq, horbit]

end OrbitStabilizer

end HumphreysRootSystem

/-! ## Exceptional Weyl Group Orders and Complete Table 1 (Humphreys §12.2, p. 66) -/

section ExceptionalOrders

/-- **Table 1 (`F₄`)**: `|W(F₄)| = 1152 = 2^7 · 3^2` via highest root `β = ε₀ + ε₁`
(24 long roots, stabilizer `W(C₃)` of order 48). -/
theorem rootSystemF4_weylGroup_card :
    Nat.card rootSystemF4.weylGroup = 1152 := by
  let β : EuclideanSpace ℝ (Fin 4) := stdVec 4 0 + stdVec 4 1
  have hβΦ : β ∈ rootSystemF4.Φ :=
    ⟨![2, 2, 0, 0], show ∀ k : Fin 4, (![2, 2, 0, 0] : Fin 4 → ℤ) k % 2 = (![2, 2, 0, 0] : Fin 4 → ℤ) 0 % 2 by decide,
      by ext k; fin_cases k <;> simp [β, halfIntVec] <;> norm_num, Or.inr (by decide)⟩
  have hβ_inner : ∀ i : Fin 4, ⟪β, simpleRootF4 i⟫ = if i = 0 then 1 else 0 := fun i => by
    fin_cases i
    · simp only [β, simpleRootF4, inner_add_left, inner_sub_right, inner_stdVec]; norm_num
    · simp only [β, simpleRootF4, inner_add_left, inner_sub_right, inner_stdVec]; norm_num
    · simp only [β, simpleRootF4, inner_add_left, inner_stdVec]; norm_num
    · dsimp only
      have hβh : β = halfIntVec ![2, 2, 0, 0] := by
        ext k; fin_cases k <;> simp [β, halfIntVec] <;> norm_num
      have h3 : simpleRootF4 3 = halfIntVec ![1, -1, -1, -1] := by
        ext k; fin_cases k <;> simp [simpleRootF4, halfIntVec]
      change ⟪β, simpleRootF4 3⟫ = 0
      rw [hβh, h3, inner_halfIntVec]; simp [Fin.sum_univ_four]
  have hβdom : ∀ α ∈ baseF4, 0 ≤ ⟪β, α⟫ := by
    rintro _ ⟨i, rfl⟩; rw [hβ_inner i]; split_ifs <;> norm_num
  have hformula := rootSystemF4.card_weylGroup_eq_orbit_mul_parabolic rootSystemF4_isIrreducible
    rootSystemF4_isBase hβΦ hβdom
  -- Orbit size = 24 (the 24 long roots of `F₄`, squared norm 2):
  have hβnorm2 : ⟪β, β⟫ = 2 := by
    simp only [β, inner_add_left, inner_add_right, inner_stdVec]; norm_num
  have horb_eq : {γ ∈ rootSystemF4.Φ | ‖γ‖ = ‖β‖} = {γ ∈ rootSystemF4.Φ | ⟪γ, γ⟫ = 2} := by
    ext γ; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hγ, hn⟩
      refine ⟨hγ, ?_⟩
      rw [real_inner_self_eq_norm_sq, hn, ← real_inner_self_eq_norm_sq, hβnorm2]
    · rintro ⟨hγ, h2⟩
      refine ⟨hγ, ?_⟩
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, h2, hβnorm2]
  have horb_card : ({γ ∈ rootSystemF4.Φ | ‖γ‖ = ‖β‖}).ncard = 24 := by
    rw [horb_eq]; exact rootSystemF4_ncard.2.2
  -- Parabolic subsystem on `Δ' = {α₁, α₂, α₃}` is isomorphic to `rootSystemC 3` (via reversed order `(3, 2, 1)`)!
  let Δ' : Set (EuclideanSpace ℝ (Fin 4)) := {α ∈ baseF4 | ⟪β, α⟫ = 0}
  let R' := rootSystemF4.parabolicRootSystem rootSystemF4_isBase Δ' (fun _ h => h.1)
  let baseR' : Set (Submodule.span ℝ Δ') := (Submodule.span ℝ Δ').subtype ⁻¹' Δ'
  have hbaseR' : R'.IsBase baseR' := rootSystemF4.parabolicRootSystem_isBase rootSystemF4_isBase Δ' (fun _ h => h.1)
  let idx : Fin 3 → Fin 4 | 0 => 3 | 1 => 2 | 2 => 1
  have hidx_mem : ∀ k : Fin 3, simpleRootF4 (idx k) ∈ Δ' := fun k => by
    refine ⟨⟨idx k, rfl⟩, ?_⟩
    rw [hβ_inner]; fin_cases k <;> simp [idx]
  let ordR' : Fin 3 ≃ baseR' :=
    { toFun := fun k => ⟨⟨simpleRootF4 (idx k), Submodule.subset_span (hidx_mem k)⟩, hidx_mem k⟩
      invFun := fun x =>
        have hmem := x.2
        open Classical in
        if x.1.1 = simpleRootF4 3 then 0 else if x.1.1 = simpleRootF4 2 then 1 else 2
      left_inv := fun k => by
        fin_cases k
        · simp [idx]
        · simp [idx, show simpleRootF4 2 ≠ simpleRootF4 3 from simpleRootF4_injective.ne (by decide)]
        · simp [idx, show simpleRootF4 1 ≠ simpleRootF4 3 from simpleRootF4_injective.ne (by decide),
            show simpleRootF4 1 ≠ simpleRootF4 2 from simpleRootF4_injective.ne (by decide)]
      right_inv := fun y => by
        rcases y with ⟨⟨x, hxspan⟩, ⟨⟨i, hi⟩, h0⟩⟩
        have hx : x = simpleRootF4 i := hi.symm
        subst hx
        change ⟪β, simpleRootF4 i⟫ = 0 at h0
        rw [hβ_inner] at h0
        have hi_ne0 : i ≠ 0 := fun h => by subst h; simp at h0
        apply Subtype.ext; apply Subtype.ext
        fin_cases i
        · exact absurd rfl hi_ne0
        · simp [idx, show simpleRootF4 1 ≠ simpleRootF4 3 from simpleRootF4_injective.ne (by decide),
            show simpleRootF4 1 ≠ simpleRootF4 2 from simpleRootF4_injective.ne (by decide)]
        · simp [idx, show simpleRootF4 2 ≠ simpleRootF4 3 from simpleRootF4_injective.ne (by decide)]
        · simp [idx] }
  have hcart : R'.orderedCartanMatrix hbaseR' ordR' =
      (rootSystemC 3).orderedCartanMatrix (rootSystemC_isBase 3) (baseCOrd 3) := by
    rw [rootSystemC_orderedCartanMatrix]
    ext i j
    apply Int.cast_injective (α := ℝ)
    rw [R'.orderedCartanMatrix_cast]
    change cartanBracket (ordR' i).1 (ordR' j).1 = ((CartanMatrix.C 3 i j : ℤ) : ℝ)
    rw [cartanBracket_subtype]
    change cartanBracket (simpleRootF4 (idx i)) (simpleRootF4 (idx j)) = _
    have hF4 := congrFun₂ rootSystemF4_orderedCartanMatrix (idx i) (idx j)
    have hF4R : ((rootSystemF4.orderedCartanMatrix rootSystemF4_isBase baseF4Ord (idx i) (idx j) : ℤ) : ℝ) =
        ((CartanMatrix.F₄ (idx i) (idx j) : ℤ) : ℝ) := congrArg Int.cast hF4
    rw [rootSystemF4.orderedCartanMatrix_cast] at hF4R
    change cartanBracket (simpleRootF4 (idx i)) (simpleRootF4 (idx j)) = _ at hF4R
    rw [hF4R]
    congr 1
    fin_cases i <;> fin_cases j <;> decide
  obtain ⟨ϕ, -, -⟩ := HumphreysRootSystem.proposition_11_1 R' (rootSystemC 3) hbaseR' (rootSystemC_isBase 3)
    ordR' (baseCOrd 3) hcart
  have hW' : Nat.card R'.weylGroup = 48 := by
    rw [Nat.card_congr ϕ.weylGroupEquiv.toEquiv, rootSystemC_weylGroup_card]; norm_num
  rw [hformula, horb_card, hW']

/-- **Table 1 (`E₆`)**: `|W(E₆)| = 51840 = 2^7 · 3^4 · 5` via highest root
`β = ½(ε₀ + ε₁ + ε₂ + ε₃ + ε₄ - ε₅ - ε₆ + ε₇)` (72 roots, stabilizer `W(A₅)` of order 720). -/
theorem rootSystemE6_weylGroup_card :
    Nat.card rootSystemE6.weylGroup = 51840 := by
  let vβ : Fin 8 → ℤ := ![1, 1, 1, 1, 1, -1, -1, 1]
  have hβ_sub : halfIntVec vβ ∈ subspaceE6 := (mem_subspaceE6_iff _).mpr (by
    simp [halfIntVec, vβ])
  let β : subspaceE6 := ⟨halfIntVec vβ, hβ_sub⟩
  have hβΦ : β ∈ rootSystemE6.Φ :=
    ⟨⟨vβ, ⟨by decide, by decide⟩, rfl, by decide⟩, hβ_sub⟩
  have hβ_inner : ∀ i : Fin 6, ⟪β, simpleRootE6 i⟫ = if i = 1 then 1 else 0 := fun i => by
    change ⟪halfIntVec vβ, simpleRootE8 ⟨i.1, by omega⟩⟫ = _
    rw [simpleRootE8, inner_halfIntVec]
    fin_cases i <;> (simp [vβ, TauCeti.DynkinType.e8DoubledSimpleRoot, Fin.sum_univ_eight] <;> norm_num)
  have hβdom : ∀ α ∈ baseE6, 0 ≤ ⟪β, α⟫ := by
    rintro α ⟨i, _, hi⟩
    have hα : α = simpleRootE6 i := Subtype.ext hi.symm
    rw [hα, hβ_inner i]; split_ifs <;> norm_num
  have hformula := rootSystemE6.card_weylGroup_eq_orbit_mul_parabolic rootSystemE6_isIrreducible
    rootSystemE6_isBase hβΦ hβdom
  -- Every root of `E₆` has squared norm 2, so the orbit is all of `rootSystemE6.Φ` (72 roots)!
  have horb_eq : {γ ∈ rootSystemE6.Φ | ‖γ‖ = ‖β‖} = rootSystemE6.Φ := by
    ext γ; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro hγ
    rcases hγ.1 with ⟨v, _, hv, hv8⟩
    change γ.1 = halfIntVec v at hv
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    change ⟪γ.1, γ.1⟫ = ⟪halfIntVec vβ, halfIntVec vβ⟫
    rw [hv, inner_halfIntVec_self, inner_halfIntVec_self, hv8]
    have hvβ8 : ∑ i : Fin 8, vβ i ^ 2 = 8 := by decide
    rw [hvβ8]
  have horb_card : ({γ ∈ rootSystemE6.Φ | ‖γ‖ = ‖β‖}).ncard = 72 := by
    rw [horb_eq]; exact rootSystemE6_ncard.1
  -- Parabolic subsystem on `Δ' = {α₀, α₂, α₃, α₄, α₅}` is isomorphic to `rootSystemA 5`!
  let Δ' : Set subspaceE6 := {α ∈ baseE6 | ⟪β, α⟫ = 0}
  let R' := rootSystemE6.parabolicRootSystem rootSystemE6_isBase Δ' (fun _ h => h.1)
  let baseR' : Set (Submodule.span ℝ Δ') := (Submodule.span ℝ Δ').subtype ⁻¹' Δ'
  have hbaseR' : R'.IsBase baseR' := rootSystemE6.parabolicRootSystem_isBase rootSystemE6_isBase Δ' (fun _ h => h.1)
  let idx : Fin 5 → Fin 6 | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5
  have hidx_mem : ∀ k : Fin 5, simpleRootE6 (idx k) ∈ Δ' := fun k => by
    refine ⟨⟨idx k, Set.mem_univ _, rfl⟩, ?_⟩
    rw [hβ_inner]; fin_cases k <;> simp [idx]
  have hs6_inj : Function.Injective simpleRootE6 := fun a b h =>
    Fin.ext (congrArg (fun x : Fin 8 => x.1) (simpleRootE8_injective (congrArg Subtype.val h)))
  let ordR' : Fin 5 ≃ baseR' :=
    { toFun := fun k => ⟨⟨simpleRootE6 (idx k), Submodule.subset_span (hidx_mem k)⟩, hidx_mem k⟩
      invFun := fun x =>
        open Classical in
        if x.1.1 = simpleRootE6 0 then 0
        else if x.1.1 = simpleRootE6 2 then 1
        else if x.1.1 = simpleRootE6 3 then 2
        else if x.1.1 = simpleRootE6 4 then 3
        else 4
      left_inv := fun k => by
        fin_cases k
        · simp [idx]
        · simp [idx, show simpleRootE6 2 ≠ simpleRootE6 0 from hs6_inj.ne (by decide)]
        · simp [idx, show simpleRootE6 3 ≠ simpleRootE6 0 from hs6_inj.ne (by decide),
            show simpleRootE6 3 ≠ simpleRootE6 2 from hs6_inj.ne (by decide)]
        · simp [idx, show simpleRootE6 4 ≠ simpleRootE6 0 from hs6_inj.ne (by decide),
            show simpleRootE6 4 ≠ simpleRootE6 2 from hs6_inj.ne (by decide),
            show simpleRootE6 4 ≠ simpleRootE6 3 from hs6_inj.ne (by decide)]
        · simp [idx, show simpleRootE6 5 ≠ simpleRootE6 0 from hs6_inj.ne (by decide),
            show simpleRootE6 5 ≠ simpleRootE6 2 from hs6_inj.ne (by decide),
            show simpleRootE6 5 ≠ simpleRootE6 3 from hs6_inj.ne (by decide),
            show simpleRootE6 5 ≠ simpleRootE6 4 from hs6_inj.ne (by decide)]
      right_inv := fun ⟨⟨x, _⟩, ⟨⟨i, _, hi⟩, h0⟩⟩ => by
        have hx : x = simpleRootE6 i := Subtype.ext hi.symm
        subst hx
        change ⟪β, simpleRootE6 i⟫ = 0 at h0
        rw [hβ_inner] at h0
        have hi_ne1 : i ≠ 1 := fun h => by subst h; simp at h0
        apply Subtype.ext; apply Subtype.ext
        fin_cases i
        · simp [idx]
        · exact absurd rfl hi_ne1
        · simp [idx, show simpleRootE6 2 ≠ simpleRootE6 0 from hs6_inj.ne (by decide)]
        · simp [idx, show simpleRootE6 3 ≠ simpleRootE6 0 from hs6_inj.ne (by decide),
            show simpleRootE6 3 ≠ simpleRootE6 2 from hs6_inj.ne (by decide)]
        · simp [idx, show simpleRootE6 4 ≠ simpleRootE6 0 from hs6_inj.ne (by decide),
            show simpleRootE6 4 ≠ simpleRootE6 2 from hs6_inj.ne (by decide),
            show simpleRootE6 4 ≠ simpleRootE6 3 from hs6_inj.ne (by decide)]
        · simp [idx, show simpleRootE6 5 ≠ simpleRootE6 0 from hs6_inj.ne (by decide),
            show simpleRootE6 5 ≠ simpleRootE6 2 from hs6_inj.ne (by decide),
            show simpleRootE6 5 ≠ simpleRootE6 3 from hs6_inj.ne (by decide),
            show simpleRootE6 5 ≠ simpleRootE6 4 from hs6_inj.ne (by decide)] }
  have hcart : R'.orderedCartanMatrix hbaseR' ordR' =
      (rootSystemA 5).orderedCartanMatrix (rootSystemA_isBase 5) (baseAOrd 5) := by
    rw [rootSystemA_orderedCartanMatrix]
    ext i j
    apply Int.cast_injective (α := ℝ)
    rw [R'.orderedCartanMatrix_cast]
    change cartanBracket (ordR' i).1 (ordR' j).1 = ((CartanMatrix.A 5 i j : ℤ) : ℝ)
    rw [cartanBracket_subtype]
    change cartanBracket (simpleRootE6 (idx i)) (simpleRootE6 (idx j)) = _
    have hE6 := congrFun₂ rootSystemE6_orderedCartanMatrix (idx i) (idx j)
    have hE6R : ((rootSystemE6.orderedCartanMatrix rootSystemE6_isBase baseE6Ord (idx i) (idx j) : ℤ) : ℝ) =
        ((CartanMatrix.E 6 (idx i) (idx j) : ℤ) : ℝ) := congrArg Int.cast hE6
    rw [rootSystemE6.orderedCartanMatrix_cast] at hE6R
    change cartanBracket (simpleRootE6 (idx i)) (simpleRootE6 (idx j)) = _ at hE6R
    rw [hE6R]
    congr 1
    fin_cases i <;> fin_cases j <;> decide
  obtain ⟨ϕ, -, -⟩ := HumphreysRootSystem.proposition_11_1 R' (rootSystemA 5) hbaseR' (rootSystemA_isBase 5)
    ordR' (baseAOrd 5) hcart
  have hW' : Nat.card R'.weylGroup = 720 := by
    rw [Nat.card_congr ϕ.weylGroupEquiv.toEquiv, rootSystemA_weylGroup_card]; decide
  rw [hformula, horb_card, hW']

private lemma cartanMatrix_E7_sub_D6 (i j : Fin 6) :
    CartanMatrix.E 7 (match i with | 0 => 6 | 1 => 5 | 2 => 4 | 3 => 3 | 4 => 2 | 5 => 1)
      (match j with | 0 => 6 | 1 => 5 | 2 => 4 | 3 => 3 | 4 => 2 | 5 => 1) =
    CartanMatrix.D 6 i j := by
  fin_cases i <;> fin_cases j <;> decide

/-- **Table 1 (`E₇`)**: `|W(E₇)| = 2903040 = 2^{10} · 3^4 · 5 · 7` via highest root
`β = ε₇ - ε₆` (126 roots, stabilizer `W(D₆)` of order 23040). -/
theorem rootSystemE7_weylGroup_card :
    Nat.card rootSystemE7.weylGroup = 2903040 := by
  let vβ : Fin 8 → ℤ := ![0, 0, 0, 0, 0, 0, -2, 2]
  have hβ_sub : halfIntVec vβ ∈ subspaceE7 := (mem_subspaceE7_iff _).mpr (by
    simp [halfIntVec, vβ])
  let β : subspaceE7 := ⟨halfIntVec vβ, hβ_sub⟩
  have hβΦ : β ∈ rootSystemE7.Φ :=
    ⟨⟨vβ, ⟨by decide, by decide⟩, rfl, by decide⟩, hβ_sub⟩
  have hβ_inner : ∀ i : Fin 7, ⟪β, simpleRootE7 i⟫ = if i = 0 then 1 else 0 := fun i => by
    change ⟪halfIntVec vβ, simpleRootE8 i.castSucc⟫ = _
    rw [simpleRootE8, inner_halfIntVec]
    fin_cases i <;> (simp [vβ, TauCeti.DynkinType.e8DoubledSimpleRoot, Fin.sum_univ_eight] <;> norm_num)
  have hβdom : ∀ α ∈ baseE7, 0 ≤ ⟪β, α⟫ := by
    rintro α ⟨i, _, hi⟩
    have hα : α = simpleRootE7 i := Subtype.ext hi.symm
    rw [hα, hβ_inner i]; split_ifs <;> norm_num
  have hformula := rootSystemE7.card_weylGroup_eq_orbit_mul_parabolic rootSystemE7_isIrreducible
    rootSystemE7_isBase hβΦ hβdom
  have horb_eq : {γ ∈ rootSystemE7.Φ | ‖γ‖ = ‖β‖} = rootSystemE7.Φ := by
    ext γ; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro hγ
    rcases hγ.1 with ⟨v, _, hv, hv8⟩
    change γ.1 = halfIntVec v at hv
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    change ⟪γ.1, γ.1⟫ = ⟪halfIntVec vβ, halfIntVec vβ⟫
    rw [hv, inner_halfIntVec_self, inner_halfIntVec_self, hv8]
    have hvβ8 : ∑ i : Fin 8, vβ i ^ 2 = 8 := by decide
    rw [hvβ8]
  have horb_card : ({γ ∈ rootSystemE7.Φ | ‖γ‖ = ‖β‖}).ncard = 126 := by
    rw [horb_eq]; exact rootSystemE7_ncard.1
  -- Parabolic subsystem on `Δ' = {α₁..α₆}` is isomorphic to `rootSystemD 6` via order `(6, 5, 4, 3, 2, 1)`!
  let Δ' : Set subspaceE7 := {α ∈ baseE7 | ⟪β, α⟫ = 0}
  let R' := rootSystemE7.parabolicRootSystem rootSystemE7_isBase Δ' (fun _ h => h.1)
  let baseR' : Set (Submodule.span ℝ Δ') := (Submodule.span ℝ Δ').subtype ⁻¹' Δ'
  have hbaseR' : R'.IsBase baseR' := rootSystemE7.parabolicRootSystem_isBase rootSystemE7_isBase Δ' (fun _ h => h.1)
  let idx : Fin 6 → Fin 7 | 0 => 6 | 1 => 5 | 2 => 4 | 3 => 3 | 4 => 2 | 5 => 1
  have hidx_mem : ∀ k : Fin 6, simpleRootE7 (idx k) ∈ Δ' := fun k => by
    refine ⟨⟨idx k, Set.mem_univ _, rfl⟩, ?_⟩
    rw [hβ_inner]; fin_cases k <;> simp [idx]
  have hs7_inj : Function.Injective simpleRootE7 := fun a b h =>
    Fin.castSucc_injective 7 (simpleRootE8_injective (congrArg Subtype.val h))
  let ordR' : Fin 6 ≃ baseR' :=
    { toFun := fun k => ⟨⟨simpleRootE7 (idx k), Submodule.subset_span (hidx_mem k)⟩, hidx_mem k⟩
      invFun := fun x =>
        open Classical in
        if x.1.1 = simpleRootE7 6 then 0
        else if x.1.1 = simpleRootE7 5 then 1
        else if x.1.1 = simpleRootE7 4 then 2
        else if x.1.1 = simpleRootE7 3 then 3
        else if x.1.1 = simpleRootE7 2 then 4
        else 5
      left_inv := fun k => by
        fin_cases k
        · simp [idx]
        · simp [idx, show simpleRootE7 5 ≠ simpleRootE7 6 from hs7_inj.ne (by decide)]
        · simp [idx, show simpleRootE7 4 ≠ simpleRootE7 6 from hs7_inj.ne (by decide),
            show simpleRootE7 4 ≠ simpleRootE7 5 from hs7_inj.ne (by decide)]
        · simp [idx, show simpleRootE7 3 ≠ simpleRootE7 6 from hs7_inj.ne (by decide),
            show simpleRootE7 3 ≠ simpleRootE7 5 from hs7_inj.ne (by decide),
            show simpleRootE7 3 ≠ simpleRootE7 4 from hs7_inj.ne (by decide)]
        · simp [idx, show simpleRootE7 2 ≠ simpleRootE7 6 from hs7_inj.ne (by decide),
            show simpleRootE7 2 ≠ simpleRootE7 5 from hs7_inj.ne (by decide),
            show simpleRootE7 2 ≠ simpleRootE7 4 from hs7_inj.ne (by decide),
            show simpleRootE7 2 ≠ simpleRootE7 3 from hs7_inj.ne (by decide)]
        · simp [idx, show simpleRootE7 1 ≠ simpleRootE7 6 from hs7_inj.ne (by decide),
            show simpleRootE7 1 ≠ simpleRootE7 5 from hs7_inj.ne (by decide),
            show simpleRootE7 1 ≠ simpleRootE7 4 from hs7_inj.ne (by decide),
            show simpleRootE7 1 ≠ simpleRootE7 3 from hs7_inj.ne (by decide),
            show simpleRootE7 1 ≠ simpleRootE7 2 from hs7_inj.ne (by decide)]
      right_inv := fun ⟨⟨x, _⟩, ⟨⟨i, _, hi⟩, h0⟩⟩ => by
        have hx : x = simpleRootE7 i := Subtype.ext hi.symm
        subst hx
        change ⟪β, simpleRootE7 i⟫ = 0 at h0
        rw [hβ_inner] at h0
        have hi_ne0 : i ≠ 0 := fun h => by subst h; simp at h0
        apply Subtype.ext; apply Subtype.ext
        fin_cases i
        · exact absurd rfl hi_ne0
        · simp [idx, show simpleRootE7 1 ≠ simpleRootE7 6 from hs7_inj.ne (by decide),
            show simpleRootE7 1 ≠ simpleRootE7 5 from hs7_inj.ne (by decide),
            show simpleRootE7 1 ≠ simpleRootE7 4 from hs7_inj.ne (by decide),
            show simpleRootE7 1 ≠ simpleRootE7 3 from hs7_inj.ne (by decide),
            show simpleRootE7 1 ≠ simpleRootE7 2 from hs7_inj.ne (by decide)]
        · simp [idx, show simpleRootE7 2 ≠ simpleRootE7 6 from hs7_inj.ne (by decide),
            show simpleRootE7 2 ≠ simpleRootE7 5 from hs7_inj.ne (by decide),
            show simpleRootE7 2 ≠ simpleRootE7 4 from hs7_inj.ne (by decide),
            show simpleRootE7 2 ≠ simpleRootE7 3 from hs7_inj.ne (by decide)]
        · simp [idx, show simpleRootE7 3 ≠ simpleRootE7 6 from hs7_inj.ne (by decide),
            show simpleRootE7 3 ≠ simpleRootE7 5 from hs7_inj.ne (by decide),
            show simpleRootE7 3 ≠ simpleRootE7 4 from hs7_inj.ne (by decide)]
        · simp [idx, show simpleRootE7 4 ≠ simpleRootE7 6 from hs7_inj.ne (by decide),
            show simpleRootE7 4 ≠ simpleRootE7 5 from hs7_inj.ne (by decide)]
        · simp [idx, show simpleRootE7 5 ≠ simpleRootE7 6 from hs7_inj.ne (by decide)]
        · simp [idx] }
  have hcart : R'.orderedCartanMatrix hbaseR' ordR' =
      (rootSystemD 6 (by omega)).orderedCartanMatrix (rootSystemD_isBase 6 (by omega)) (baseDOrd 6 (by omega)) := by
    rw [rootSystemD_orderedCartanMatrix]
    ext i j
    apply Int.cast_injective (α := ℝ)
    rw [R'.orderedCartanMatrix_cast]
    change cartanBracket (ordR' i).1 (ordR' j).1 = ((CartanMatrix.D 6 i j : ℤ) : ℝ)
    rw [cartanBracket_subtype]
    change cartanBracket (simpleRootE7 (idx i)) (simpleRootE7 (idx j)) = _
    have hE7 := congrFun₂ rootSystemE7_orderedCartanMatrix (idx i) (idx j)
    have hE7R : ((rootSystemE7.orderedCartanMatrix rootSystemE7_isBase baseE7Ord (idx i) (idx j) : ℤ) : ℝ) =
        ((CartanMatrix.E 7 (idx i) (idx j) : ℤ) : ℝ) := congrArg Int.cast hE7
    rw [rootSystemE7.orderedCartanMatrix_cast] at hE7R
    change cartanBracket (simpleRootE7 (idx i)) (simpleRootE7 (idx j)) = _ at hE7R
    rw [hE7R]
    congr 1
    exact cartanMatrix_E7_sub_D6 i j
  obtain ⟨ϕ, -, -⟩ := HumphreysRootSystem.proposition_11_1 R' (rootSystemD 6 (by omega)) hbaseR'
    (rootSystemD_isBase 6 (by omega)) ordR' (baseDOrd 6 (by omega)) hcart
  have hW' : Nat.card R'.weylGroup = 23040 := by
    rw [Nat.card_congr ϕ.weylGroupEquiv.toEquiv, rootSystemD_weylGroup_card]; decide
  rw [hformula, horb_card, hW']

/-- **Table 1 (`E₈`)**: `|W(E₈)| = 696729600 = 2^{14} · 3^5 · 5^2 · 7` via highest root
`β = ε₆ + ε₇` (240 roots, stabilizer `W(E₇)` of order 2903040). -/
theorem rootSystemE8_weylGroup_card :
    Nat.card rootSystemE8.weylGroup = 696729600 := by
  let vβ : Fin 8 → ℤ := ![0, 0, 0, 0, 0, 0, 2, 2]
  let β : EuclideanSpace ℝ (Fin 8) := halfIntVec vβ
  have hβΦ : β ∈ rootSystemE8.Φ := ⟨vβ, ⟨by decide, by decide⟩, rfl, by decide⟩
  have hβ_inner : ∀ i : Fin 8, ⟪β, simpleRootE8 i⟫ = if i = 7 then 1 else 0 := fun i => by
    rw [show β = halfIntVec vβ from rfl, simpleRootE8, inner_halfIntVec]
    fin_cases i <;> (simp [vβ, TauCeti.DynkinType.e8DoubledSimpleRoot, Fin.sum_univ_eight] <;> norm_num)
  have hβdom : ∀ α ∈ baseE8, 0 ≤ ⟪β, α⟫ := by
    rintro _ ⟨i, rfl⟩; rw [hβ_inner i]; split_ifs <;> norm_num
  have hformula := rootSystemE8.card_weylGroup_eq_orbit_mul_parabolic rootSystemE8_isIrreducible
    rootSystemE8_isBase hβΦ hβdom
  have horb_eq : {γ ∈ rootSystemE8.Φ | ‖γ‖ = ‖β‖} = rootSystemE8.Φ := by
    ext γ; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
    rintro ⟨v, _, rfl, hv8⟩
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_halfIntVec_self, inner_halfIntVec_self, hv8]
    have hvβ8 : ∑ i : Fin 8, vβ i ^ 2 = 8 := by decide
    rw [hvβ8]
  have horb_card : ({γ ∈ rootSystemE8.Φ | ‖γ‖ = ‖β‖}).ncard = 240 := by
    rw [horb_eq]; exact rootSystemE8_ncard.1
  -- `{α ∈ baseE8 | ⟪β, α⟫ = 0}` is LITERALLY `baseE7Set`!
  have hΔ'_eq : {α ∈ baseE8 | ⟪β, α⟫ = 0} = baseE7Set := by
    ext x
    simp only [Set.mem_ofPred_eq, baseE8, baseE7Set, Set.mem_range, Set.mem_image, Set.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, rfl⟩, h0⟩
      rw [hβ_inner] at h0
      have hi7 : i ≠ 7 := fun h => by subst h; simp at h0
      exact ⟨⟨i.1, by have := i.2; have : i.1 ≠ 7 := fun h => hi7 (Fin.ext h); omega⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      refine ⟨⟨i.castSucc, rfl⟩, ?_⟩
      rw [hβ_inner]; have : i.castSucc ≠ 7 := fun h => by have := congrArg Fin.val h; simp at this; omega
      simp [this]
  -- Transfer `|W(R')| = |W(E₇)| = 2903040` by `hΔ'_eq`!
  have hW' : Nat.card (rootSystemE8.parabolicRootSystem rootSystemE8_isBase
      {α ∈ baseE8 | ⟪β, α⟫ = 0} (fun _ h => h.1)).weylGroup = 2903040 := by
    have hsp_eq : Submodule.span ℝ {α ∈ baseE8 | ⟪β, α⟫ = 0} = subspaceE7 := by
      rw [hΔ'_eq, subspaceE7]
    let eLin : Submodule.span ℝ {α ∈ baseE8 | ⟪β, α⟫ = 0} ≃ₗ[ℝ] subspaceE7 :=
      LinearEquiv.ofEq _ _ hsp_eq
    let ϕ : RootSystemIso (rootSystemE8.parabolicRootSystem rootSystemE8_isBase
        {α ∈ baseE8 | ⟪β, α⟫ = 0} (fun _ h => h.1)) rootSystemE7 :=
      { toLinearEquiv := eLin
        image_roots := by
          ext ⟨x, hx⟩
          simp only [Set.mem_image]
          constructor
          · rintro ⟨⟨y, hy⟩, hyΦ, heq⟩
            have hxy : y = x := congrArg Subtype.val heq
            subst hxy; exact ⟨hyΦ.1, hx⟩
          · intro hxΦ
            have hx' : x ∈ Submodule.span ℝ {α ∈ baseE8 | ⟪β, α⟫ = 0} := by rw [hsp_eq]; exact hx
            exact ⟨⟨x, hx'⟩, ⟨hxΦ.1, hx'⟩, Subtype.ext rfl⟩
        map_cartanBracket := fun α _ γ _ => by
          rw [cartanBracket_subtype, cartanBracket_subtype]; rfl }
    rw [Nat.card_congr ϕ.weylGroupEquiv.toEquiv, rootSystemE7_weylGroup_card]
  rw [hformula, horb_card, hW']

/-- **Table 1 (`G₂`)**: `W(G₂) ≃* D₆` (`DihedralGroup 6`) and `|W(G₂)| = 12 = 2² · 3`. -/
theorem rootSystemG2_R3_weylGroup_equiv :
    Nonempty (rootSystemG2_R3.weylGroup ≃* DihedralGroup 6) ∧
    Nat.card rootSystemG2_R3.weylGroup = 12 := by
  obtain ⟨ϕ⟩ := (rootSystemG2_R3.nonempty_iso_iff_dynkinType_eq rootSystemG2
    rootSystemG2_R3_isIrreducible rootSystemG2_isIrreducible).mpr
    (rootSystemG2_R3_dynkinType.trans rootSystemG2_dynkinType.symm)
  obtain ⟨⟨e⟩, hcard⟩ := (@exercise_9_4.{0}).2.2.2.1
  exact ⟨⟨ϕ.weylGroupEquiv.trans e⟩, by rw [Nat.card_congr ϕ.weylGroupEquiv.toEquiv, hcard]⟩

/-- **Table 1 (Humphreys §12.2, p. 66)**:
Complete summary of positive-root counts `|Φ⁺|`, Weyl group orders `|W|`, classical/dihedral
Weyl group structures, and diagram automorphism groups `Γ` for all 9 irreducible root systems. -/
theorem table_12_2 :
    -- Row 1: `A_ℓ` (`ℓ ≥ 1`)
    (∀ ℓ ≥ 1,
      ((rootSystemA ℓ).posRoots (baseA ℓ)).ncard = Nat.choose (ℓ + 1) 2 ∧
      Nat.card (rootSystemA ℓ).weylGroup = (ℓ + 1).factorial ∧
      Nonempty ((rootSystemA ℓ).weylGroup ≃* Equiv.Perm (Fin (ℓ + 1))) ∧
      (ℓ = 1 → (rootSystemA ℓ).diagramAutGroup (rootSystemA_isBase ℓ) = ⊥) ∧
      (2 ≤ ℓ → Nonempty ((rootSystemA ℓ).diagramAutGroup (rootSystemA_isBase ℓ) ≃* ℤˣ))) ∧
    -- Row 2: `B_ℓ`, `C_ℓ` (`ℓ ≥ 2` for `B`, `ℓ ≥ 3` for `C`)
    (∀ ℓ ≥ 2,
      ((rootSystemB ℓ).posRoots (baseB ℓ)).ncard = ℓ ^ 2 ∧
      Nat.card (rootSystemB ℓ).weylGroup = 2 ^ ℓ * ℓ.factorial ∧
      Nonempty ((rootSystemB ℓ).weylGroup ≃* ((Fin ℓ → ℤˣ) ⋊[permSignAction ℓ] Equiv.Perm (Fin ℓ))) ∧
      (rootSystemB ℓ).diagramAutGroup (rootSystemB_isBase ℓ) = ⊥) ∧
    (∀ ℓ ≥ 3,
      ((rootSystemC ℓ).posRoots (baseC ℓ)).ncard = ℓ ^ 2 ∧
      Nat.card (rootSystemC ℓ).weylGroup = 2 ^ ℓ * ℓ.factorial ∧
      Nonempty ((rootSystemC ℓ).weylGroup ≃* ((Fin ℓ → ℤˣ) ⋊[permSignAction ℓ] Equiv.Perm (Fin ℓ))) ∧
      (rootSystemC ℓ).diagramAutGroup (rootSystemC_isBase ℓ) = ⊥) ∧
    -- Row 3: `D_ℓ` (`ℓ ≥ 4`)
    (∀ (ℓ : ℕ) (hℓ : 4 ≤ ℓ),
      ((rootSystemD ℓ (by omega)).posRoots (baseD ℓ (by omega))).ncard = ℓ ^ 2 - ℓ ∧
      Nat.card (rootSystemD ℓ (by omega)).weylGroup = 2 ^ (ℓ - 1) * ℓ.factorial ∧
      Nonempty ((rootSystemD ℓ (by omega)).weylGroup ≃*
        (evenSignSubgroup ℓ ⋊[permEvenSignAction ℓ] Equiv.Perm (Fin ℓ))) ∧
      (ℓ = 4 → Nonempty ((rootSystemD ℓ (by omega)).diagramAutGroup (rootSystemD_isBase ℓ (by omega)) ≃*
        Equiv.Perm (Fin 3))) ∧
      (5 ≤ ℓ → Nonempty ((rootSystemD ℓ (by omega)).diagramAutGroup (rootSystemD_isBase ℓ (by omega)) ≃* ℤˣ))) ∧
    -- Row 4: `E₆`
    ((rootSystemE6.posRoots baseE6).ncard = 36 ∧
      Nat.card rootSystemE6.weylGroup = 2 ^ 7 * 3 ^ 4 * 5 ∧
      Nonempty (rootSystemE6.diagramAutGroup rootSystemE6_isBase ≃* ℤˣ)) ∧
    -- Row 5: `E₇`
    ((rootSystemE7.posRoots baseE7).ncard = 63 ∧
      Nat.card rootSystemE7.weylGroup = 2 ^ 10 * 3 ^ 4 * 5 * 7 ∧
      rootSystemE7.diagramAutGroup rootSystemE7_isBase = ⊥) ∧
    -- Row 6: `E₈`
    ((rootSystemE8.posRoots baseE8).ncard = 120 ∧
      Nat.card rootSystemE8.weylGroup = 2 ^ 14 * 3 ^ 5 * 5 ^ 2 * 7 ∧
      rootSystemE8.diagramAutGroup rootSystemE8_isBase = ⊥) ∧
    -- Row 7: `F₄`
    ((rootSystemF4.posRoots baseF4).ncard = 24 ∧
      Nat.card rootSystemF4.weylGroup = 2 ^ 7 * 3 ^ 2 ∧
      rootSystemF4.diagramAutGroup rootSystemF4_isBase = ⊥) ∧
    -- Row 8: `G₂`
    ((rootSystemG2_R3.posRoots baseG2_R3).ncard = 6 ∧
      Nat.card rootSystemG2_R3.weylGroup = 2 ^ 2 * 3 ∧
      Nonempty (rootSystemG2_R3.weylGroup ≃* DihedralGroup 6) ∧
      rootSystemG2_R3.diagramAutGroup rootSystemG2_R3_isBase = ⊥) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ hℓ
    refine ⟨rootSystemA_posRoots_ncard ℓ, rootSystemA_weylGroup_card ℓ, rootSystemA_weylGroup_equiv ℓ,
      fun h1 => ?_, fun h2 => ?_⟩
    · subst h1
      have ⟨e⟩ := (rootSystemA 1).diagramAutGroup_equiv_dynkinSymmetry (rootSystemA_isIrreducible le_rfl)
        (rootSystemA_isBase 1)
      rw [rootSystemA_dynkinType le_rfl] at e
      exact subgroup_eq_bot_of_mulEquiv e diagramSymmetry_A_one
    · have ⟨e⟩ := (rootSystemA ℓ).diagramAutGroup_equiv_dynkinSymmetry (rootSystemA_isIrreducible hℓ)
        (rootSystemA_isBase ℓ)
      rw [rootSystemA_dynkinType hℓ] at e
      obtain ⟨e2⟩ := (diagramSymmetry_A_ge_two h2).2.1
      exact ⟨e.trans e2⟩
  · intro ℓ hℓ
    have ⟨e⟩ := (rootSystemB ℓ).diagramAutGroup_equiv_dynkinSymmetry (rootSystemB_isIrreducible (by omega))
      (rootSystemB_isBase ℓ)
    rw [rootSystemB_dynkinType hℓ] at e
    exact ⟨rootSystemB_posRoots_ncard ℓ, rootSystemB_weylGroup_card ℓ, rootSystemB_weylGroup_equiv ℓ,
      subgroup_eq_bot_of_mulEquiv e (diagramSymmetry_B_eq_bot hℓ)⟩
  · intro ℓ hℓ
    have ⟨e⟩ := (rootSystemC ℓ).diagramAutGroup_equiv_dynkinSymmetry (rootSystemC_isIrreducible (by omega))
      (rootSystemC_isBase ℓ)
    rw [rootSystemC_dynkinType hℓ] at e
    exact ⟨rootSystemC_posRoots_ncard ℓ, rootSystemC_weylGroup_card ℓ, rootSystemC_weylGroup_equiv ℓ,
      subgroup_eq_bot_of_mulEquiv e (diagramSymmetry_C_eq_bot hℓ)⟩
  · intro ℓ hℓ
    refine ⟨rootSystemD_posRoots_ncard ℓ (by omega), rootSystemD_weylGroup_card ℓ (by omega),
      rootSystemD_weylGroup_equiv ℓ (by omega), fun h4 => ?_, fun h5 => ?_⟩
    · subst h4
      have ⟨e⟩ := (rootSystemD 4 (by omega)).diagramAutGroup_equiv_dynkinSymmetry
        (rootSystemD_isIrreducible (by omega)) (rootSystemD_isBase 4 (by omega))
      rw [rootSystemD_dynkinType le_rfl] at e
      obtain ⟨e2⟩ := diagramSymmetry_D4_equiv.1
      exact ⟨e.trans e2⟩
    · have ⟨e⟩ := (rootSystemD ℓ (by omega)).diagramAutGroup_equiv_dynkinSymmetry
        (rootSystemD_isIrreducible (by omega)) (rootSystemD_isBase ℓ (by omega))
      rw [rootSystemD_dynkinType hℓ] at e
      obtain ⟨e2⟩ := (diagramSymmetry_D_gt_four h5).2.1
      exact ⟨e.trans e2⟩
  · have ⟨e⟩ := rootSystemE6.diagramAutGroup_equiv_dynkinSymmetry rootSystemE6_isIrreducible rootSystemE6_isBase
    rw [rootSystemE6_dynkinType] at e
    obtain ⟨e2⟩ := diagramSymmetry_E6_equiv.2.1
    exact ⟨rootSystemE6_ncard.2, by rw [rootSystemE6_weylGroup_card]; norm_num, ⟨e.trans e2⟩⟩
  · have ⟨e⟩ := rootSystemE7.diagramAutGroup_equiv_dynkinSymmetry rootSystemE7_isIrreducible rootSystemE7_isBase
    rw [rootSystemE7_dynkinType] at e
    exact ⟨rootSystemE7_ncard.2, by rw [rootSystemE7_weylGroup_card]; norm_num,
      subgroup_eq_bot_of_mulEquiv e diagramSymmetry_E7_eq_bot⟩
  · have ⟨e⟩ := rootSystemE8.diagramAutGroup_equiv_dynkinSymmetry rootSystemE8_isIrreducible rootSystemE8_isBase
    rw [rootSystemE8_dynkinType] at e
    exact ⟨rootSystemE8_ncard.2, by rw [rootSystemE8_weylGroup_card]; norm_num,
      subgroup_eq_bot_of_mulEquiv e diagramSymmetry_E8_eq_bot⟩
  · have ⟨e⟩ := rootSystemF4.diagramAutGroup_equiv_dynkinSymmetry rootSystemF4_isIrreducible rootSystemF4_isBase
    rw [rootSystemF4_dynkinType] at e
    exact ⟨rootSystemF4_ncard.2.1, by rw [rootSystemF4_weylGroup_card]; norm_num,
      subgroup_eq_bot_of_mulEquiv e diagramSymmetry_F4_eq_bot⟩
  · have ⟨e⟩ := rootSystemG2_R3.diagramAutGroup_equiv_dynkinSymmetry rootSystemG2_R3_isIrreducible
      rootSystemG2_R3_isBase
    rw [rootSystemG2_R3_dynkinType] at e
    exact ⟨rootSystemG2_R3_ncard.2, by rw [rootSystemG2_R3_weylGroup_equiv.2]; norm_num,
      rootSystemG2_R3_weylGroup_equiv.1, subgroup_eq_bot_of_mulEquiv e diagramSymmetry_G2_eq_bot⟩

end ExceptionalOrders

end HumphreysCh3
