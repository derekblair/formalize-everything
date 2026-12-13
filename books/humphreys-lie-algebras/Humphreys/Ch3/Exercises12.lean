/-
Copyright (c) 2026 Formalize-Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Humphreys.Ch3.Automorphisms12

/-!
# Humphreys, Chapter III, §12 Exercises (pp. 66–67)

This module formalizes Exercises 12.2–12.7 of J. E. Humphreys, *Introduction to Lie Algebras and
Representation Theory* (Springer GTM 9, 1972; 3rd printing, revised, 1980)
(Exercise 12.1 is formalized in `Constructions12.lean`):

- `exercise_12_2`: Verification of **Table 2** (p. 66): exact simple-root expansions of the
  unique highest long root and (when two root lengths occur) unique highest short root for all
  9 irreducible root systems `A_ℓ, B_ℓ, C_ℓ, D_ℓ, E₆, E₇, E₈, F₄, G₂`.
- `exercise_12_3`: Classification of irreducible non-reduced root systems (`BC_n`): every
  irreducible non-reduced root system `Φ` in `E` (`n = dim E`) is the union `Φ₁ ∪ Φ₂` of reduced
  irreducible root systems of types `B_n` and `C_n` in `E`, where (for `n ≥ 2`) the long roots
  of `B_n` coincide with the short roots of `C_n`.
- `exercise_12_4`: The long roots of `G₂` form a root system of type `A₂`.
- `exercise_12_5`: In constructing `C_ℓ`, `Φ = {v ∈ I | ⟪v, v⟫ ∈ {2, 4}}` holds iff `ℓ ≤ 3`
  (for `ℓ ≥ 4`, `ε₀ + ε₁ + ε₂ + ε₃ ∈ I` has squared length 4 but is not a root).
- `exercise_12_6`: `α ↦ -α` belongs to `Aut Φ` for every root system, and for irreducible `Φ` it
  belongs to `W` iff `Φ` has type `A₁, B_ℓ, C_ℓ, D_ℓ (ℓ even), E₇, E₈, F₄, G₂`.
- `exercise_12_7`: Description of `Aut Φ` for general (reducible) `Φ`:
  `Aut Φ ≃* W ⋊ Γ` with `W ≃* Π c, W_c`, and the component-permutation homomorphism
  `componentPermHom : Γ →* Equiv.Perm C` maps onto all isomorphism-preserving component permutations
  with kernel `≃* Π c, Γ_c`.
-/

open scoped RealInnerProductSpace BigOperators DirectSum

noncomputable section

namespace HumphreysCh3

/-! ## Reusable Helpers: `-1 ∈ GL(E)` and Weight-Lattice Invariance (used for Ex. 12.6 and §13) -/

/-- The negation automorphism `x ↦ -x` as an element of `E ≃ₗ[ℝ] E`. -/
def negEquiv (E : Type*) [AddCommGroup E] [Module ℝ E] : E ≃ₗ[ℝ] E where
  toFun x := -x
  invFun x := -x
  map_add' := neg_add
  map_smul' r x := by simp
  left_inv := neg_neg
  right_inv := neg_neg

@[simp] lemma negEquiv_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (x : E) :
    negEquiv E x = -x := rfl

namespace HumphreysRootSystem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (R : HumphreysRootSystem E)

/-- Every `w ∈ W` moves any weight-like vector `v` (satisfying `∀ α ∈ Φ, ⟨v, α⟩ ∈ ℤ`) by an
element of the root lattice `AddSubgroup.closure R.Φ`. Reused for `Ex. 12.6` and `§13`. -/
theorem weylGroup_sub_mem_rootLattice {v : E}
    (hv : ∀ α ∈ R.Φ, ∃ k : ℤ, cartanBracket v α = k) (w : R.weylGroup) :
    w.1 v - v ∈ AddSubgroup.closure R.Φ := by
  have hcl : ∀ g ∈ R.weylGroup, g v - v ∈ AddSubgroup.closure R.Φ := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem s hs =>
      rcases hs with ⟨α, hα, rfl⟩
      rcases hv α hα with ⟨k, hk⟩
      have heq : reflectionEquiv α v - v = (-k) • α := by
        rw [reflectionEquiv_apply, reflection_apply, hk, ← Int.cast_smul_eq_zsmul ℝ]
        push_cast; module
      rw [heq]
      exact zsmul_mem (AddSubgroup.subset_closure hα) (-k)
    | one => simp
    | mul a b ha _ iha ihb =>
      have ha_maps : ∀ x ∈ AddSubgroup.closure R.Φ, a x ∈ AddSubgroup.closure R.Φ := by
        intro x hx
        refine AddSubgroup.closure_induction
          (fun α hα => AddSubgroup.subset_closure (R.weylGroup_mapsTo ha α hα))
          (by rw [map_zero]; exact AddSubgroup.zero_mem _)
          (fun x y _ _ hx hy => by rw [map_add]; exact AddSubgroup.add_mem _ hx hy)
          (fun x _ hx => by rw [map_neg]; exact AddSubgroup.neg_mem _ hx) hx
      have hdecomp : (a * b) v - v = a (b v - v) + (a v - v) := by
        change a (b v) - v = _; rw [map_sub]; abel
      rw [hdecomp]
      exact AddSubgroup.add_mem _ (ha_maps _ ihb) iha
    | inv a ha iha =>
      have ha_inv_maps : ∀ x ∈ AddSubgroup.closure R.Φ, a⁻¹ x ∈ AddSubgroup.closure R.Φ := by
        intro x hx
        refine AddSubgroup.closure_induction
          (fun α hα => AddSubgroup.subset_closure (R.weylGroup_mapsTo (R.weylGroup.inv_mem ha) α hα))
          (by rw [map_zero]; exact AddSubgroup.zero_mem _)
          (fun x y _ _ hx hy => by rw [map_add]; exact AddSubgroup.add_mem _ hx hy)
          (fun x _ hx => by rw [map_neg]; exact AddSubgroup.neg_mem _ hx) hx
      have hdecomp : a⁻¹ v - v = -(a⁻¹ (a v - v)) := by
        rw [map_sub]
        have : a⁻¹ (a v) = v := a.symm_apply_apply v
        rw [this]; abel
      rw [hdecomp]
      exact AddSubgroup.neg_mem _ (ha_inv_maps _ iha)
  exact hcl w.1 w.2

private lemma neg_one_mem_weylGroup_of_iso_mp {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {R₁ : HumphreysRootSystem E₁} {R₂ : HumphreysRootSystem E₂}
    (ψ : RootSystemIso R₁ R₂) (hmem : negEquiv E₁ ∈ R₁.weylGroup) :
    negEquiv E₂ ∈ R₂.weylGroup := by
  have h1 := (ψ.weylGroupEquiv ⟨negEquiv E₁, hmem⟩).2
  have heq : (ψ.weylGroupEquiv ⟨negEquiv E₁, hmem⟩).1 = negEquiv E₂ := by
    apply LinearEquiv.ext; intro x
    change ψ.toLinearEquiv (-(ψ.toLinearEquiv.symm x)) = -x
    rw [map_neg, ψ.toLinearEquiv.apply_symm_apply]
  rwa [heq] at h1

/-- A `RootSystemIso` preserves `-1 ∈ W` (`negEquiv E ∈ R.weylGroup`). -/
lemma neg_one_mem_weylGroup_of_iso {E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] {R₂ : HumphreysRootSystem E₂} (ϕ : RootSystemIso R R₂) :
    negEquiv E ∈ R.weylGroup ↔ negEquiv E₂ ∈ R₂.weylGroup :=
  ⟨neg_one_mem_weylGroup_of_iso_mp ϕ, neg_one_mem_weylGroup_of_iso_mp ϕ.symm⟩

/-- Every root system has `-1 ∈ Aut Φ`. -/
lemma neg_one_mem_autGroup : negEquiv E ∈ R.autGroup :=
  fun α hα => R.neg_mem hα

/-- If `Γ = R.diagramAutGroup hΔ = ⊥`, then `-1 ∈ R.weylGroup`!
Proof: `(-1)(Δ)` is a base, so some `w ∈ W` satisfies `w((-1)(Δ)) = Δ`, hence
`w * (-1) ∈ Γ = ⊥`, so `-1 = w⁻¹ ∈ W`. -/
lemma neg_one_mem_weylGroup_of_diagramAutGroup_eq_bot {Δ : Set E} (hΔ : R.IsBase Δ)
    (hΓ : R.diagramAutGroup hΔ = ⊥) : negEquiv E ∈ R.weylGroup := by
  have hnegΔ : R.IsBase ((negEquiv E : E → E) '' Δ) :=
    R.isBase_image_autGroup hΔ R.neg_one_mem_autGroup
  obtain ⟨w, hw⟩ := (R.theorem_10_3 hΔ).2.1 ((negEquiv E : E → E) '' Δ) hnegΔ
  have hmem : w.1 * negEquiv E ∈ R.diagramAutGroup hΔ :=
    ⟨R.autGroup.mul_mem (R.weylGroup_le_autGroup w.2) R.neg_one_mem_autGroup, by
      change ((w.1 : E → E) ∘ (negEquiv E : E → E)) '' Δ = Δ
      rw [Set.image_comp, hw]⟩
  rw [hΓ, Subgroup.mem_bot] at hmem
  have heq : negEquiv E = w.1⁻¹ := eq_inv_of_mul_eq_one_right hmem
  rw [heq]
  exact R.weylGroup.inv_mem w.2

end HumphreysRootSystem

/-! ## Exercise 12.2: Verification of Table 2 (Highest Long & Short Roots, p. 66) -/

section Exercise12_2

/-- Helper for `A_ℓ` (`ℓ ≥ 1`): `∑ i : Fin ℓ, simpleRootA ℓ i = rootVecA ℓ 0 ⟨ℓ, _⟩`. -/
lemma highestRootA_eq (ℓ : ℕ) :
    ∑ i : Fin ℓ, simpleRootA ℓ i = rootVecA ℓ ⟨0, Nat.zero_lt_succ ℓ⟩ ⟨ℓ, Nat.lt_succ_self ℓ⟩ := by
  apply Subtype.ext; ext k
  have hsum : (∑ i : Fin ℓ, simpleRootA ℓ i).1 k = ∑ i : Fin ℓ, (simpleRootA ℓ i).1 k := by
    induction (Finset.univ : Finset (Fin ℓ)) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp [Finset.sum_cons, ih]
  rw [hsum]
  change ∑ i : Fin ℓ, (stdVec (ℓ + 1) i.castSucc k - stdVec (ℓ + 1) i.succ k) =
    stdVec (ℓ + 1) ⟨0, Nat.zero_lt_succ ℓ⟩ k - stdVec (ℓ + 1) ⟨ℓ, Nat.lt_succ_self ℓ⟩ k
  have htele : ∀ n : ℕ, (hn : n ≤ ℓ) →
      ∑ i : Fin n, (stdVec (ℓ + 1) ⟨i.1, by omega⟩ k - stdVec (ℓ + 1) ⟨i.1 + 1, by omega⟩ k) =
        stdVec (ℓ + 1) ⟨0, Nat.zero_lt_succ ℓ⟩ k - stdVec (ℓ + 1) ⟨n, by omega⟩ k := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.coe_castSucc, Fin.val_last]
      rw [ih (by omega)]
      ring
  exact htele ℓ le_rfl

/-- Helper for `B_ℓ` (`ℓ ≥ 2`): highest long root `ε₀ + ε₁` and highest short root `ε₀`. -/
lemma highestRootsB_eq {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (simpleRootB ℓ ⟨0, by omega⟩ +
      ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => 1 ≤ i.1), (2 : ℝ) • simpleRootB ℓ i =
        stdVec ℓ ⟨0, by omega⟩ + stdVec ℓ ⟨1, by omega⟩) ∧
    (∑ i : Fin ℓ, simpleRootB ℓ i = stdVec ℓ ⟨0, by omega⟩) := by
  have htail : ∀ m : ℕ, (hm : m < ℓ) →
      ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => m ≤ i.1), simpleRootB ℓ i = stdVec ℓ ⟨m, hm⟩ := by
    intro m hm
    have haux : ∀ d : ℕ, (hd : d < ℓ) →
        ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => ℓ - 1 - d ≤ i.1), simpleRootB ℓ i =
          stdVec ℓ ⟨ℓ - 1 - d, by omega⟩ := by
      intro d
      induction d with
      | zero =>
        intro hd
        have hfilt : Finset.univ.filter (fun i : Fin ℓ => ℓ - 1 - 0 ≤ i.1) = {⟨ℓ - 1, by omega⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          have := i.2; omega
        rw [hfilt, Finset.sum_singleton, simpleRootB]
        simp only [show ¬ (ℓ - 1 + 1 < ℓ) by omega, ↓reduceDIte]
        exact congrArg (stdVec ℓ) (Fin.ext (by simp))
      | succ d ih =>
        intro hd
        let idx : Fin ℓ := ⟨ℓ - 1 - (d + 1), by omega⟩
        have hfilt : Finset.univ.filter (fun i : Fin ℓ => ℓ - 1 - (d + 1) ≤ i.1) =
            insert idx (Finset.univ.filter (fun i : Fin ℓ => ℓ - 1 - d ≤ i.1)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, idx]
          have := i.2; omega
        have hnotmem : idx ∉ Finset.univ.filter (fun i : Fin ℓ => ℓ - 1 - d ≤ i.1) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx]; omega
        rw [hfilt, Finset.sum_insert hnotmem, ih (by omega), simpleRootB]
        simp only [idx, show ℓ - 1 - (d + 1) + 1 < ℓ by omega, ↓reduceDIte]
        have hnext : (⟨ℓ - 1 - (d + 1) + 1, by omega⟩ : Fin ℓ) = ⟨ℓ - 1 - d, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hnext]; abel
    have h1 := haux (ℓ - 1 - m) (by omega)
    have heq : ℓ - 1 - (ℓ - 1 - m) = m := by omega
    convert h1 using 2
    · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, heq]
    · exact Fin.ext heq.symm
  have hshort : ∑ i : Fin ℓ, simpleRootB ℓ i = stdVec ℓ ⟨0, by omega⟩ := by
    have h1 := htail 0 (by omega)
    have hfilt : Finset.univ.filter (fun i : Fin ℓ => 0 ≤ i.1) = Finset.univ := by ext i; simp
    rwa [hfilt] at h1
  have hlong : simpleRootB ℓ ⟨0, by omega⟩ +
      ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => 1 ≤ i.1), (2 : ℝ) • simpleRootB ℓ i =
        stdVec ℓ ⟨0, by omega⟩ + stdVec ℓ ⟨1, by omega⟩ := by
    rw [← Finset.smul_sum, htail 1 (by omega), simpleRootB]
    simp only [show 0 + 1 < ℓ by omega, ↓reduceDIte]
    module
  exact ⟨hlong, hshort⟩

/-- Helper for `C_ℓ` (`ℓ ≥ 2`): highest long root `2 ε₀` and highest short root `ε₀ + ε₁`. -/
lemma highestRootsC_eq {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ((∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => i.1 + 1 < ℓ), (2 : ℝ) • simpleRootC ℓ i) +
      simpleRootC ℓ ⟨ℓ - 1, by omega⟩ = (2 : ℝ) • stdVec ℓ ⟨0, by omega⟩) ∧
    (simpleRootC ℓ ⟨0, by omega⟩ +
      (∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => 1 ≤ i.1 ∧ i.1 + 1 < ℓ), (2 : ℝ) • simpleRootC ℓ i) +
      simpleRootC ℓ ⟨ℓ - 1, by omega⟩ = stdVec ℓ ⟨0, by omega⟩ + stdVec ℓ ⟨1, by omega⟩) := by
  have hsum_range : ∀ m : ℕ, (hm : m < ℓ) →
      ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => m ≤ i.1 ∧ i.1 + 1 < ℓ), simpleRootC ℓ i =
        stdVec ℓ ⟨m, hm⟩ - stdVec ℓ ⟨ℓ - 1, by omega⟩ := by
    intro m hm
    have haux : ∀ d : ℕ, (hd : d < ℓ) →
        ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => ℓ - 1 - d ≤ i.1 ∧ i.1 + 1 < ℓ), simpleRootC ℓ i =
          stdVec ℓ ⟨ℓ - 1 - d, by omega⟩ - stdVec ℓ ⟨ℓ - 1, by omega⟩ := by
      intro d
      induction d with
      | zero =>
        intro hd
        have hempty : Finset.univ.filter (fun i : Fin ℓ => ℓ - 1 - 0 ≤ i.1 ∧ i.1 + 1 < ℓ) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          have := i.2; omega
        rw [hempty, Finset.sum_empty]
        have : (⟨ℓ - 1 - 0, by omega⟩ : Fin ℓ) = ⟨ℓ - 1, by omega⟩ := Fin.ext rfl
        rw [this, sub_self]
      | succ d ih =>
        intro hd
        let idx : Fin ℓ := ⟨ℓ - 1 - (d + 1), by omega⟩
        have hfilt : Finset.univ.filter (fun i : Fin ℓ => ℓ - 1 - (d + 1) ≤ i.1 ∧ i.1 + 1 < ℓ) =
            insert idx (Finset.univ.filter (fun i : Fin ℓ => ℓ - 1 - d ≤ i.1 ∧ i.1 + 1 < ℓ)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, idx]
          have := i.2; omega
        have hnotmem : idx ∉ Finset.univ.filter (fun i : Fin ℓ => ℓ - 1 - d ≤ i.1 ∧ i.1 + 1 < ℓ) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx]; omega
        rw [hfilt, Finset.sum_insert hnotmem, ih (by omega), simpleRootC_eq]
        simp only [idx, show ℓ - 1 - (d + 1) + 1 < ℓ by omega, ↓reduceDIte]
        have hnext : (⟨ℓ - 1 - (d + 1) + 1, by omega⟩ : Fin ℓ) = ⟨ℓ - 1 - d, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hnext]; abel
    have h1 := haux (ℓ - 1 - m) (by omega)
    have heq : ℓ - 1 - (ℓ - 1 - m) = m := by omega
    have hfin : (⟨ℓ - 1 - (ℓ - 1 - m), by omega⟩ : Fin ℓ) = ⟨m, hm⟩ := Fin.ext heq
    have hfilt : Finset.univ.filter (fun i : Fin ℓ => ℓ - 1 - (ℓ - 1 - m) ≤ i.1 ∧ i.1 + 1 < ℓ) =
        Finset.univ.filter (fun i : Fin ℓ => m ≤ i.1 ∧ i.1 + 1 < ℓ) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, heq]
    rwa [hfilt, hfin] at h1
  have hlast : simpleRootC ℓ ⟨ℓ - 1, by omega⟩ = (2 : ℝ) • stdVec ℓ ⟨ℓ - 1, by omega⟩ := by
    rw [simpleRootC_eq]; simp only [show ¬ (ℓ - 1 + 1 < ℓ) by omega, ↓reduceDIte]
  have hlong : (∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => i.1 + 1 < ℓ), (2 : ℝ) • simpleRootC ℓ i) +
      simpleRootC ℓ ⟨ℓ - 1, by omega⟩ = (2 : ℝ) • stdVec ℓ ⟨0, by omega⟩ := by
    rw [← Finset.smul_sum]
    have h0 := hsum_range 0 (by omega)
    have hfilt : Finset.univ.filter (fun i : Fin ℓ => i.1 + 1 < ℓ) =
        Finset.univ.filter (fun i : Fin ℓ => 0 ≤ i.1 ∧ i.1 + 1 < ℓ) := by ext i; simp
    rw [hfilt, h0, hlast]; module
  have hshort : simpleRootC ℓ ⟨0, by omega⟩ +
      (∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => 1 ≤ i.1 ∧ i.1 + 1 < ℓ), (2 : ℝ) • simpleRootC ℓ i) +
      simpleRootC ℓ ⟨ℓ - 1, by omega⟩ = stdVec ℓ ⟨0, by omega⟩ + stdVec ℓ ⟨1, by omega⟩ := by
    rw [← Finset.smul_sum, hsum_range 1 (by omega), hlast, simpleRootC_eq]
    simp only [show 0 + 1 < ℓ by omega, ↓reduceDIte]
    module
  exact ⟨hlong, hshort⟩

/-- Helper for `D_ℓ` (`ℓ ≥ 4`): highest root `ε₀ + ε₁`. -/
lemma highestRootD_eq {ℓ : ℕ} (hℓ : 4 ≤ ℓ) :
    simpleRootD ℓ (by omega) ⟨0, by omega⟩ +
      (∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => 1 ≤ i.1 ∧ i.1 + 2 < ℓ),
        (2 : ℝ) • simpleRootD ℓ (by omega) i) +
      simpleRootD ℓ (by omega) ⟨ℓ - 2, by omega⟩ +
      simpleRootD ℓ (by omega) ⟨ℓ - 1, by omega⟩ =
        stdVec ℓ ⟨0, by omega⟩ + stdVec ℓ ⟨1, by omega⟩ := by
  have hsum : ∀ d : ℕ, (hd : d + 2 ≤ ℓ) →
      ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => ℓ - 2 - d ≤ i.1 ∧ i.1 + 2 < ℓ),
        simpleRootD ℓ (by omega) i =
          stdVec ℓ ⟨ℓ - 2 - d, by omega⟩ - stdVec ℓ ⟨ℓ - 2, by omega⟩ := by
    intro d
    induction d with
    | zero =>
      intro hd
      have hempty : Finset.univ.filter (fun i : Fin ℓ => ℓ - 2 - 0 ≤ i.1 ∧ i.1 + 2 < ℓ) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      rw [hempty, Finset.sum_empty]
      have : (⟨ℓ - 2 - 0, by omega⟩ : Fin ℓ) = ⟨ℓ - 2, by omega⟩ := Fin.ext rfl
      rw [this, sub_self]
    | succ d ih =>
      intro hd
      let idx : Fin ℓ := ⟨ℓ - 2 - (d + 1), by omega⟩
      have hfilt : Finset.univ.filter (fun i : Fin ℓ => ℓ - 2 - (d + 1) ≤ i.1 ∧ i.1 + 2 < ℓ) =
          insert idx (Finset.univ.filter (fun i : Fin ℓ => ℓ - 2 - d ≤ i.1 ∧ i.1 + 2 < ℓ)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, idx]; omega
      have hnotmem : idx ∉ Finset.univ.filter (fun i : Fin ℓ => ℓ - 2 - d ≤ i.1 ∧ i.1 + 2 < ℓ) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx]; omega
      rw [hfilt, Finset.sum_insert hnotmem, ih (by omega), simpleRootD]
      simp only [idx, show ℓ - 2 - (d + 1) + 1 < ℓ by omega, ↓reduceDIte]
      have hnext : (⟨ℓ - 2 - (d + 1) + 1, by omega⟩ : Fin ℓ) = ⟨ℓ - 2 - d, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hnext]; abel
  have h1 := hsum (ℓ - 3) (by omega)
  have heq : ℓ - 2 - (ℓ - 3) = 1 := by omega
  have hfin : (⟨ℓ - 2 - (ℓ - 3), by omega⟩ : Fin ℓ) = ⟨1, by omega⟩ := Fin.ext heq
  have hfilt : Finset.univ.filter (fun i : Fin ℓ => ℓ - 2 - (ℓ - 3) ≤ i.1 ∧ i.1 + 2 < ℓ) =
      Finset.univ.filter (fun i : Fin ℓ => 1 ≤ i.1 ∧ i.1 + 2 < ℓ) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, heq]
  have hmid : ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => 1 ≤ i.1 ∧ i.1 + 2 < ℓ),
      simpleRootD ℓ (by omega) i = stdVec ℓ ⟨1, by omega⟩ - stdVec ℓ ⟨ℓ - 2, by omega⟩ := by
    rwa [hfilt, hfin] at h1
  have h0 : simpleRootD ℓ (by omega) ⟨0, by omega⟩ = stdVec ℓ ⟨0, by omega⟩ - stdVec ℓ ⟨1, by omega⟩ := by
    rw [simpleRootD]; simp only [show 0 + 1 < ℓ by omega, ↓reduceDIte]
  have h2 : simpleRootD ℓ (by omega) ⟨ℓ - 2, by omega⟩ =
      stdVec ℓ ⟨ℓ - 2, by omega⟩ - stdVec ℓ ⟨ℓ - 1, by omega⟩ := by
    rw [simpleRootD]; simp only [show ℓ - 2 + 1 < ℓ by omega, ↓reduceDIte]
    congr 2; exact Fin.ext (by dsimp only; omega)
  have h3 : simpleRootD ℓ (by omega) ⟨ℓ - 1, by omega⟩ =
      stdVec ℓ ⟨ℓ - 2, by omega⟩ + stdVec ℓ ⟨ℓ - 1, by omega⟩ := by
    rw [simpleRootD]; simp only [show ¬ (ℓ - 1 + 1 < ℓ) by omega, ↓reduceDIte]
  rw [← Finset.smul_sum, hmid, h0, h2, h3]
  module

/-- **Exercise 12.2 (Table 2, Humphreys §12, p. 66)**:
Exact simple-root expansions of the unique highest long root (also the unique highest root) and,
where two root lengths occur, the unique highest short root, for all 9 irreducible root systems. -/
theorem exercise_12_2 :
    -- 1. `A_ℓ` (`ℓ ≥ 1`)
    (∀ (ℓ : ℕ) (hℓ : 1 ≤ ℓ),
      let β := ∑ i : Fin ℓ, simpleRootA ℓ i;
      β ∈ (rootSystemA ℓ).Φ ∧ (∀ α ∈ baseA ℓ, 0 ≤ ⟪β, α⟫) ∧
      (∀ γ ∈ (rootSystemA ℓ).Φ, (rootSystemA ℓ).rootOrder (baseA ℓ) γ β)) ∧
    -- 2. `B_ℓ` (`ℓ ≥ 2`)
    (∀ (ℓ : ℕ) (hℓ : 2 ≤ ℓ),
      let βL := simpleRootB ℓ ⟨0, by omega⟩ +
        ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => 1 ≤ i.1), (2 : ℝ) • simpleRootB ℓ i;
      let βS := ∑ i : Fin ℓ, simpleRootB ℓ i;
      (βL ∈ (rootSystemB ℓ).Φ ∧ ⟪βL, βL⟫ = 2 ∧ (∀ α ∈ baseB ℓ, 0 ≤ ⟪βL, α⟫) ∧
        (∀ γ ∈ (rootSystemB ℓ).Φ, ⟪γ, γ⟫ = 2 → (rootSystemB ℓ).rootOrder (baseB ℓ) γ βL)) ∧
      (βS ∈ (rootSystemB ℓ).Φ ∧ ⟪βS, βS⟫ = 1 ∧ (∀ α ∈ baseB ℓ, 0 ≤ ⟪βS, α⟫) ∧
        (∀ γ ∈ (rootSystemB ℓ).Φ, ⟪γ, γ⟫ = 1 → (rootSystemB ℓ).rootOrder (baseB ℓ) γ βS))) ∧
    -- 3. `C_ℓ` (`ℓ ≥ 2`)
    (∀ (ℓ : ℕ) (hℓ : 2 ≤ ℓ),
      let βL := (∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => i.1 + 1 < ℓ), (2 : ℝ) • simpleRootC ℓ i) +
        simpleRootC ℓ ⟨ℓ - 1, by omega⟩;
      let βS := simpleRootC ℓ ⟨0, by omega⟩ +
        (∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => 1 ≤ i.1 ∧ i.1 + 1 < ℓ), (2 : ℝ) • simpleRootC ℓ i) +
        simpleRootC ℓ ⟨ℓ - 1, by omega⟩;
      (βL ∈ (rootSystemC ℓ).Φ ∧ ⟪βL, βL⟫ = 4 ∧ (∀ α ∈ baseC ℓ, 0 ≤ ⟪βL, α⟫) ∧
        (∀ γ ∈ (rootSystemC ℓ).Φ, ⟪γ, γ⟫ = 4 → (rootSystemC ℓ).rootOrder (baseC ℓ) γ βL)) ∧
      (βS ∈ (rootSystemC ℓ).Φ ∧ ⟪βS, βS⟫ = 2 ∧ (∀ α ∈ baseC ℓ, 0 ≤ ⟪βS, α⟫) ∧
        (∀ γ ∈ (rootSystemC ℓ).Φ, ⟪γ, γ⟫ = 2 → (rootSystemC ℓ).rootOrder (baseC ℓ) γ βS))) ∧
    -- 4. `D_ℓ` (`ℓ ≥ 4`)
    (∀ (ℓ : ℕ) (hℓ : 4 ≤ ℓ),
      let β := simpleRootD ℓ (by omega) ⟨0, by omega⟩ +
        (∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => 1 ≤ i.1 ∧ i.1 + 2 < ℓ),
          (2 : ℝ) • simpleRootD ℓ (by omega) i) +
        simpleRootD ℓ (by omega) ⟨ℓ - 2, by omega⟩ +
        simpleRootD ℓ (by omega) ⟨ℓ - 1, by omega⟩;
      β ∈ (rootSystemD ℓ (by omega)).Φ ∧ (∀ α ∈ baseD ℓ (by omega), 0 ≤ ⟪β, α⟫) ∧
      (∀ γ ∈ (rootSystemD ℓ (by omega)).Φ, (rootSystemD ℓ (by omega)).rootOrder (baseD ℓ (by omega)) γ β)) ∧
    -- 5. `E₆`
    (let β := simpleRootE6 0 + (2 : ℝ) • simpleRootE6 1 + (2 : ℝ) • simpleRootE6 2 +
        (3 : ℝ) • simpleRootE6 3 + (2 : ℝ) • simpleRootE6 4 + simpleRootE6 5;
      β ∈ rootSystemE6.Φ ∧ (∀ α ∈ baseE6, 0 ≤ ⟪β, α⟫) ∧
      (∀ γ ∈ rootSystemE6.Φ, rootSystemE6.rootOrder baseE6 γ β)) ∧
    -- 6. `E₇`
    (let β := (2 : ℝ) • simpleRootE7 0 + (2 : ℝ) • simpleRootE7 1 + (3 : ℝ) • simpleRootE7 2 +
        (4 : ℝ) • simpleRootE7 3 + (3 : ℝ) • simpleRootE7 4 + (2 : ℝ) • simpleRootE7 5 + simpleRootE7 6;
      β ∈ rootSystemE7.Φ ∧ (∀ α ∈ baseE7, 0 ≤ ⟪β, α⟫) ∧
      (∀ γ ∈ rootSystemE7.Φ, rootSystemE7.rootOrder baseE7 γ β)) ∧
    -- 7. `E₈`
    (let β := (2 : ℝ) • simpleRootE8 0 + (3 : ℝ) • simpleRootE8 1 + (4 : ℝ) • simpleRootE8 2 +
        (6 : ℝ) • simpleRootE8 3 + (5 : ℝ) • simpleRootE8 4 + (4 : ℝ) • simpleRootE8 5 +
        (3 : ℝ) • simpleRootE8 6 + (2 : ℝ) • simpleRootE8 7;
      β ∈ rootSystemE8.Φ ∧ (∀ α ∈ baseE8, 0 ≤ ⟪β, α⟫) ∧
      (∀ γ ∈ rootSystemE8.Φ, rootSystemE8.rootOrder baseE8 γ β)) ∧
    -- 8. `F₄`
    (let βL := (2 : ℝ) • simpleRootF4 0 + (3 : ℝ) • simpleRootF4 1 +
        (4 : ℝ) • simpleRootF4 2 + (2 : ℝ) • simpleRootF4 3;
      let βS := simpleRootF4 0 + (2 : ℝ) • simpleRootF4 1 +
        (3 : ℝ) • simpleRootF4 2 + (2 : ℝ) • simpleRootF4 3;
      (βL ∈ rootSystemF4.Φ ∧ ⟪βL, βL⟫ = 2 ∧ (∀ α ∈ baseF4, 0 ≤ ⟪βL, α⟫) ∧
        (∀ γ ∈ rootSystemF4.Φ, ⟪γ, γ⟫ = 2 → rootSystemF4.rootOrder baseF4 γ βL)) ∧
      (βS ∈ rootSystemF4.Φ ∧ ⟪βS, βS⟫ = 1 ∧ (∀ α ∈ baseF4, 0 ≤ ⟪βS, α⟫) ∧
        (∀ γ ∈ rootSystemF4.Φ, ⟪γ, γ⟫ = 1 → rootSystemF4.rootOrder baseF4 γ βS))) ∧
    -- 9. `G₂`
    (let βL := (3 : ℝ) • simpleRootG2_R3 0 + (2 : ℝ) • simpleRootG2_R3 1;
      let βS := (2 : ℝ) • simpleRootG2_R3 0 + simpleRootG2_R3 1;
      (βL ∈ rootSystemG2_R3.Φ ∧ ⟪βL, βL⟫ = 6 ∧ (∀ α ∈ baseG2_R3, 0 ≤ ⟪βL, α⟫) ∧
        (∀ γ ∈ rootSystemG2_R3.Φ, ⟪γ, γ⟫ = 6 → rootSystemG2_R3.rootOrder baseG2_R3 γ βL)) ∧
      (βS ∈ rootSystemG2_R3.Φ ∧ ⟪βS, βS⟫ = 2 ∧ (∀ α ∈ baseG2_R3, 0 ≤ ⟪βS, α⟫) ∧
        (∀ γ ∈ rootSystemG2_R3.Φ, ⟪γ, γ⟫ = 2 → rootSystemG2_R3.rootOrder baseG2_R3 γ βS))) := by
  have hnorm_eq : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E},
      ⟪x, x⟫ = ⟪y, y⟫ → ‖x‖ = ‖y‖ := fun {E} _ _ {x y} h => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. `A_ℓ`
    intro ℓ hℓ
    dsimp only
    rw [highestRootA_eq ℓ]
    have h0ℓ : (⟨0, Nat.zero_lt_succ ℓ⟩ : Fin (ℓ + 1)) ≠ ⟨ℓ, Nat.lt_succ_self ℓ⟩ :=
      fun h => by have := congrArg Fin.val h; dsimp only at this; omega
    have hβΦ : rootVecA ℓ ⟨0, Nat.zero_lt_succ ℓ⟩ ⟨ℓ, Nat.lt_succ_self ℓ⟩ ∈ (rootSystemA ℓ).Φ :=
      ⟨_, _, h0ℓ, rfl⟩
    have hβdom : ∀ α ∈ baseA ℓ, 0 ≤ ⟪rootVecA ℓ ⟨0, Nat.zero_lt_succ ℓ⟩ ⟨ℓ, Nat.lt_succ_self ℓ⟩, α⟫ := by
      rintro _ ⟨i, rfl⟩
      change 0 ≤ ⟪stdVec (ℓ + 1) ⟨0, Nat.zero_lt_succ ℓ⟩ - stdVec (ℓ + 1) ⟨ℓ, Nat.lt_succ_self ℓ⟩,
        stdVec (ℓ + 1) i.castSucc - stdVec (ℓ + 1) i.succ⟫
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec]
      have h1 : (⟨0, Nat.zero_lt_succ ℓ⟩ : Fin (ℓ + 1)) ≠ i.succ :=
        fun h => by have := congrArg Fin.val h; simp at this
      have h2 : (⟨ℓ, Nat.lt_succ_self ℓ⟩ : Fin (ℓ + 1)) ≠ i.castSucc :=
        fun h => by
          have := congrArg Fin.val h
          simp only [Fin.val_castSucc] at this
          exact absurd this (Nat.ne_of_gt i.isLt)
      simp only [h1, h2, ↓reduceIte]; split_ifs <;> norm_num
    refine ⟨hβΦ, hβdom, fun γ hγ => ?_⟩
    refine (rootSystemA ℓ).dominant_root_ge_of_norm_eq (rootSystemA_isIrreducible hℓ)
      (rootSystemA_isBase ℓ) hβΦ hβdom hγ (hnorm_eq ?_)
    rcases hγ with ⟨a, b, hab, rfl⟩
    change ⟪stdVec (ℓ + 1) a - stdVec (ℓ + 1) b, stdVec (ℓ + 1) a - stdVec (ℓ + 1) b⟫ =
      ⟪stdVec (ℓ + 1) ⟨0, _⟩ - stdVec (ℓ + 1) ⟨ℓ, _⟩, stdVec (ℓ + 1) ⟨0, _⟩ - stdVec (ℓ + 1) ⟨ℓ, _⟩⟫
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec]
    simp [hab, hab.symm, show ℓ ≠ 0 by omega]
  · -- 2. `B_ℓ`
    intro ℓ hℓ
    dsimp only
    rw [(highestRootsB_eq hℓ).1, (highestRootsB_eq hℓ).2]
    have h01 : (⟨0, by omega⟩ : Fin ℓ) ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
    have hLnorm : ⟪stdVec ℓ ⟨0, by omega⟩ + stdVec ℓ ⟨1, by omega⟩,
        stdVec ℓ ⟨0, by omega⟩ + stdVec ℓ ⟨1, by omega⟩⟫ = 2 := by
      rw [inner_add_left, inner_add_right, inner_add_right, inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec]
      simp [h01, h01.symm]; norm_num
    have hLΦ : stdVec ℓ ⟨0, by omega⟩ + stdVec ℓ ⟨1, by omega⟩ ∈ (rootSystemB ℓ).Φ :=
      ⟨⟨fun k => (if k = ⟨0, by omega⟩ then 1 else 0) + (if k = ⟨1, by omega⟩ then 1 else 0), by
        rw [intLatticeVec_pair]; simp⟩, Or.inr hLnorm⟩
    have hLdom : ∀ α ∈ baseB ℓ, 0 ≤ ⟪stdVec ℓ ⟨0, by omega⟩ + stdVec ℓ ⟨1, by omega⟩, α⟫ := by
      rintro _ ⟨i, rfl⟩
      rw [simpleRootB]; split_ifs with hlt
      · rw [inner_add_left, inner_sub_right, inner_sub_right, inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec]
        by_cases hi0 : i.1 = 0
        · have h0i : (⟨0, by omega⟩ : Fin ℓ) = i := Fin.ext hi0.symm
          have h1i : (⟨1, by omega⟩ : Fin ℓ) = ⟨i.1 + 1, hlt⟩ := Fin.ext (by dsimp only; omega)
          have hi_ne : i ≠ ⟨i.1 + 1, hlt⟩ :=
            fun h => by have := congrArg Fin.val h; dsimp only at this; omega
          simp [h0i, h1i, hi_ne, hi_ne.symm]
        · by_cases hi1 : i.1 = 1
          · have h1i : (⟨1, by omega⟩ : Fin ℓ) = i := Fin.ext hi1.symm
            have h0i : (⟨0, by omega⟩ : Fin ℓ) ≠ i := fun h => hi0 (congrArg Fin.val h).symm
            have hne0 : (⟨0, by omega⟩ : Fin ℓ) ≠ ⟨i.1 + 1, hlt⟩ :=
              fun h => by have := congrArg Fin.val h; dsimp only at this; omega
            have hi_ne : i ≠ ⟨i.1 + 1, hlt⟩ :=
              fun h => by have := congrArg Fin.val h; dsimp only at this; omega
            simp [h1i, h0i, hne0, hi_ne]
          · have ha : (⟨0, by omega⟩ : Fin ℓ) ≠ i := fun h => hi0 (congrArg Fin.val h).symm
            have hb : (⟨0, by omega⟩ : Fin ℓ) ≠ ⟨i.1 + 1, hlt⟩ :=
              fun h => by have := congrArg Fin.val h; dsimp only at this; omega
            have hc : (⟨1, by omega⟩ : Fin ℓ) ≠ i := fun h => hi1 (congrArg Fin.val h).symm
            have hd : (⟨1, by omega⟩ : Fin ℓ) ≠ ⟨i.1 + 1, hlt⟩ :=
              fun h => by have := congrArg Fin.val h; dsimp only at this; omega
            simp [ha, hb, hc, hd]
      · rw [inner_add_left, inner_stdVec, inner_stdVec]; split_ifs <;> norm_num
    have hSnorm : ⟪stdVec ℓ ⟨0, by omega⟩, stdVec ℓ ⟨0, by omega⟩⟫ = 1 := by rw [inner_stdVec]; simp
    have hSΦ : stdVec ℓ ⟨0, by omega⟩ ∈ (rootSystemB ℓ).Φ :=
      ⟨⟨fun k => if k = ⟨0, by omega⟩ then 1 else 0, by rw [intLatticeVec_single]; simp⟩, Or.inl hSnorm⟩
    have hSdom : ∀ α ∈ baseB ℓ, 0 ≤ ⟪stdVec ℓ ⟨0, by omega⟩, α⟫ := by
      rintro _ ⟨i, rfl⟩
      rw [simpleRootB]; split_ifs with hlt
      · rw [inner_sub_right, inner_stdVec, inner_stdVec]
        have hne : (⟨0, by omega⟩ : Fin ℓ) ≠ ⟨i.1 + 1, hlt⟩ :=
          fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        simp [hne]; split_ifs <;> norm_num
      · rw [inner_stdVec]; split_ifs <;> norm_num
    refine ⟨⟨hLΦ, hLnorm, hLdom, fun γ hγ hn =>
      (rootSystemB ℓ).dominant_root_ge_of_norm_eq (rootSystemB_isIrreducible (by omega))
        (rootSystemB_isBase ℓ) hLΦ hLdom hγ (hnorm_eq (hn.trans hLnorm.symm))⟩,
      ⟨hSΦ, hSnorm, hSdom, fun γ hγ hn =>
      (rootSystemB ℓ).dominant_root_ge_of_norm_eq (rootSystemB_isIrreducible (by omega))
        (rootSystemB_isBase ℓ) hSΦ hSdom hγ (hnorm_eq (hn.trans hSnorm.symm))⟩⟩
  · -- 3. `C_ℓ`
    intro ℓ hℓ
    dsimp only
    rw [(highestRootsC_eq hℓ).1, (highestRootsC_eq hℓ).2]
    have h01 : (⟨0, by omega⟩ : Fin ℓ) ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
    have hLnorm : ⟪(2 : ℝ) • stdVec ℓ ⟨0, by omega⟩, (2 : ℝ) • stdVec ℓ ⟨0, by omega⟩⟫ = 4 := by
      rw [real_inner_smul_left, real_inner_smul_right, inner_stdVec]; norm_num
    have hLΦ : (2 : ℝ) • stdVec ℓ ⟨0, by omega⟩ ∈ (rootSystemC ℓ).Φ := by
      refine ⟨stdVec ℓ ⟨0, by omega⟩,
        ⟨⟨fun k => if k = ⟨0, by omega⟩ then 1 else 0, by rw [intLatticeVec_single]; simp⟩,
         Or.inl (by rw [inner_stdVec]; simp)⟩, ?_⟩
      rw [corootVec, inner_stdVec]; simp
    have hLdom : ∀ α ∈ baseC ℓ, 0 ≤ ⟪(2 : ℝ) • stdVec ℓ ⟨0, by omega⟩, α⟫ := by
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      change 0 ≤ ⟪(2 : ℝ) • stdVec ℓ ⟨0, by omega⟩, simpleRootC ℓ i⟫
      rw [simpleRootC_eq]; split_ifs with hlt
      · rw [real_inner_smul_left, inner_sub_right, inner_stdVec, inner_stdVec]
        have hne : (⟨0, by omega⟩ : Fin ℓ) ≠ ⟨i.1 + 1, hlt⟩ :=
          fun h => by have := congrArg Fin.val h; dsimp only at this; omega
        simp [hne]; split_ifs <;> norm_num
      · rw [real_inner_smul_left, real_inner_smul_right, inner_stdVec]; split_ifs <;> norm_num
    have hSnorm : ⟪stdVec ℓ ⟨0, by omega⟩ + stdVec ℓ ⟨1, by omega⟩,
        stdVec ℓ ⟨0, by omega⟩ + stdVec ℓ ⟨1, by omega⟩⟫ = 2 := by
      rw [inner_add_left, inner_add_right, inner_add_right, inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec]
      simp [h01, h01.symm]; norm_num
    have hSΦ : stdVec ℓ ⟨0, by omega⟩ + stdVec ℓ ⟨1, by omega⟩ ∈ (rootSystemC ℓ).Φ := by
      refine ⟨stdVec ℓ ⟨0, by omega⟩ + stdVec ℓ ⟨1, by omega⟩,
        ⟨⟨fun k => (if k = ⟨0, by omega⟩ then 1 else 0) + (if k = ⟨1, by omega⟩ then 1 else 0), by
          rw [intLatticeVec_pair]; simp⟩, Or.inr hSnorm⟩, ?_⟩
      rw [corootVec, hSnorm, div_self (by norm_num), one_smul]
    have hSdom : ∀ α ∈ baseC ℓ, 0 ≤ ⟪stdVec ℓ ⟨0, by omega⟩ + stdVec ℓ ⟨1, by omega⟩, α⟫ := by
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      change 0 ≤ ⟪stdVec ℓ ⟨0, by omega⟩ + stdVec ℓ ⟨1, by omega⟩, simpleRootC ℓ i⟫
      rw [simpleRootC_eq]; split_ifs with hlt
      · rw [inner_add_left, inner_sub_right, inner_sub_right, inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec]
        by_cases hi0 : i.1 = 0
        · have h0i : (⟨0, by omega⟩ : Fin ℓ) = i := Fin.ext hi0.symm
          have h1i : (⟨1, by omega⟩ : Fin ℓ) = ⟨i.1 + 1, hlt⟩ := Fin.ext (by dsimp only; omega)
          have hi_ne : i ≠ ⟨i.1 + 1, hlt⟩ :=
            fun h => by have := congrArg Fin.val h; dsimp only at this; omega
          simp [h0i, h1i, hi_ne, hi_ne.symm]
        · by_cases hi1 : i.1 = 1
          · have h1i : (⟨1, by omega⟩ : Fin ℓ) = i := Fin.ext hi1.symm
            have h0i : (⟨0, by omega⟩ : Fin ℓ) ≠ i := fun h => hi0 (congrArg Fin.val h).symm
            have hne0 : (⟨0, by omega⟩ : Fin ℓ) ≠ ⟨i.1 + 1, hlt⟩ :=
              fun h => by have := congrArg Fin.val h; dsimp only at this; omega
            have hi_ne : i ≠ ⟨i.1 + 1, hlt⟩ :=
              fun h => by have := congrArg Fin.val h; dsimp only at this; omega
            simp [h1i, h0i, hne0, hi_ne]
          · have ha : (⟨0, by omega⟩ : Fin ℓ) ≠ i := fun h => hi0 (congrArg Fin.val h).symm
            have hb : (⟨0, by omega⟩ : Fin ℓ) ≠ ⟨i.1 + 1, hlt⟩ :=
              fun h => by have := congrArg Fin.val h; dsimp only at this; omega
            have hc : (⟨1, by omega⟩ : Fin ℓ) ≠ i := fun h => hi1 (congrArg Fin.val h).symm
            have hd : (⟨1, by omega⟩ : Fin ℓ) ≠ ⟨i.1 + 1, hlt⟩ :=
              fun h => by have := congrArg Fin.val h; dsimp only at this; omega
            simp [ha, hb, hc, hd]
      · rw [real_inner_smul_right, inner_add_left, inner_stdVec, inner_stdVec]; split_ifs <;> norm_num
    refine ⟨⟨hLΦ, hLnorm, hLdom, fun γ hγ hn =>
      (rootSystemC ℓ).dominant_root_ge_of_norm_eq (rootSystemC_isIrreducible (by omega))
        (rootSystemC_isBase ℓ) hLΦ hLdom hγ (hnorm_eq (hn.trans hLnorm.symm))⟩,
      ⟨hSΦ, hSnorm, hSdom, fun γ hγ hn =>
      (rootSystemC ℓ).dominant_root_ge_of_norm_eq (rootSystemC_isIrreducible (by omega))
        (rootSystemC_isBase ℓ) hSΦ hSdom hγ (hnorm_eq (hn.trans hSnorm.symm))⟩⟩
  · -- 4. `D_ℓ`
    intro ℓ hℓ
    dsimp only
    rw [highestRootD_eq hℓ]
    have h01 : (⟨0, by omega⟩ : Fin ℓ) ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
    have hβnorm : ⟪stdVec ℓ ⟨0, by omega⟩ + stdVec ℓ ⟨1, by omega⟩,
        stdVec ℓ ⟨0, by omega⟩ + stdVec ℓ ⟨1, by omega⟩⟫ = 2 := by
      rw [inner_add_left, inner_add_right, inner_add_right, inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec]
      simp [h01, h01.symm]; norm_num
    have hβΦ : stdVec ℓ ⟨0, by omega⟩ + stdVec ℓ ⟨1, by omega⟩ ∈ (rootSystemD ℓ (by omega)).Φ :=
      ⟨⟨fun k => (if k = ⟨0, by omega⟩ then 1 else 0) + (if k = ⟨1, by omega⟩ then 1 else 0), by
        rw [intLatticeVec_pair]; simp⟩, hβnorm⟩
    have hβdom : ∀ α ∈ baseD ℓ (by omega), 0 ≤ ⟪stdVec ℓ ⟨0, by omega⟩ + stdVec ℓ ⟨1, by omega⟩, α⟫ := by
      rintro _ ⟨i, rfl⟩
      rw [simpleRootD]; split_ifs with hlt
      · rw [inner_add_left, inner_sub_right, inner_sub_right, inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec]
        by_cases hi0 : i.1 = 0
        · have h0i : (⟨0, by omega⟩ : Fin ℓ) = i := Fin.ext hi0.symm
          have h1i : (⟨1, by omega⟩ : Fin ℓ) = ⟨i.1 + 1, hlt⟩ := Fin.ext (by dsimp only; omega)
          have hi_ne : i ≠ ⟨i.1 + 1, hlt⟩ :=
            fun h => by have := congrArg Fin.val h; dsimp only at this; omega
          simp [h0i, h1i, hi_ne, hi_ne.symm]
        · by_cases hi1 : i.1 = 1
          · have h1i : (⟨1, by omega⟩ : Fin ℓ) = i := Fin.ext hi1.symm
            have h0i : (⟨0, by omega⟩ : Fin ℓ) ≠ i := fun h => hi0 (congrArg Fin.val h).symm
            have hne0 : (⟨0, by omega⟩ : Fin ℓ) ≠ ⟨i.1 + 1, hlt⟩ :=
              fun h => by have := congrArg Fin.val h; dsimp only at this; omega
            have hi_ne : i ≠ ⟨i.1 + 1, hlt⟩ :=
              fun h => by have := congrArg Fin.val h; dsimp only at this; omega
            simp [h1i, h0i, hne0, hi_ne]
          · have ha : (⟨0, by omega⟩ : Fin ℓ) ≠ i := fun h => hi0 (congrArg Fin.val h).symm
            have hb : (⟨0, by omega⟩ : Fin ℓ) ≠ ⟨i.1 + 1, hlt⟩ :=
              fun h => by have := congrArg Fin.val h; dsimp only at this; omega
            have hc : (⟨1, by omega⟩ : Fin ℓ) ≠ i := fun h => hi1 (congrArg Fin.val h).symm
            have hd : (⟨1, by omega⟩ : Fin ℓ) ≠ ⟨i.1 + 1, hlt⟩ :=
              fun h => by have := congrArg Fin.val h; dsimp only at this; omega
            simp [ha, hb, hc, hd]
      · rw [inner_add_left, inner_add_right, inner_add_right, inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec]
        split_ifs <;> norm_num
    refine ⟨hβΦ, hβdom, fun γ hγ => ?_⟩
    exact (rootSystemD ℓ (by omega)).dominant_root_ge_of_norm_eq (rootSystemD_isIrreducible (by omega))
      (rootSystemD_isBase ℓ (by omega)) hβΦ hβdom hγ (hnorm_eq (hγ.2.trans hβnorm.symm))
  · -- 5. `E₆`
    dsimp only
    let vβ : Fin 8 → ℤ := ![1, 1, 1, 1, 1, -1, -1, 1]
    have hvβ_mem : halfIntVec vβ ∈ subspaceE6 := (mem_subspaceE6_iff _).mpr (by simp [halfIntVec, vβ])
    have hβ_eq : simpleRootE6 0 + (2 : ℝ) • simpleRootE6 1 + (2 : ℝ) • simpleRootE6 2 +
        (3 : ℝ) • simpleRootE6 3 + (2 : ℝ) • simpleRootE6 4 + simpleRootE6 5 =
        ⟨halfIntVec vβ, hvβ_mem⟩ := by
      apply Subtype.ext; ext k
      fin_cases k <;> simp [simpleRootE6, simpleRootE8, halfIntVec, vβ,
        TauCeti.DynkinType.e8DoubledSimpleRoot] <;> norm_num
    rw [hβ_eq]
    have hβΦ : (⟨halfIntVec vβ, hvβ_mem⟩ : subspaceE6) ∈
        rootSystemE6.Φ := ⟨⟨vβ, ⟨by decide, by decide⟩, rfl, by decide⟩, hvβ_mem⟩
    have hβdom : ∀ α ∈ baseE6, 0 ≤ ⟪(⟨halfIntVec vβ, hvβ_mem⟩ : subspaceE6), α⟫ := by
      rintro α ⟨i, _, hi⟩
      have hα : α = simpleRootE6 i := Subtype.ext hi.symm
      rw [hα]
      change 0 ≤ ⟪halfIntVec vβ, simpleRootE8 ⟨i.1, by omega⟩⟫
      rw [simpleRootE8, inner_halfIntVec]
      fin_cases i <;> simp [vβ, TauCeti.DynkinType.e8DoubledSimpleRoot, Fin.sum_univ_eight] <;> norm_num
    refine ⟨hβΦ, hβdom, fun γ hγ => ?_⟩
    refine rootSystemE6.dominant_root_ge_of_norm_eq rootSystemE6_isIrreducible rootSystemE6_isBase
      hβΦ hβdom hγ (hnorm_eq ?_)
    rcases hγ.1 with ⟨v, _, hv, hv8⟩
    change γ.1 = halfIntVec v at hv
    change ⟪γ.1, γ.1⟫ = ⟪halfIntVec vβ, halfIntVec vβ⟫
    rw [hv, inner_halfIntVec_self, inner_halfIntVec_self, hv8, show ∑ i : Fin 8, vβ i ^ 2 = 8 by decide]
  · -- 6. `E₇`
    dsimp only
    let vβ : Fin 8 → ℤ := ![0, 0, 0, 0, 0, 0, -2, 2]
    have hvβ_mem : halfIntVec vβ ∈ subspaceE7 := (mem_subspaceE7_iff _).mpr (by simp [halfIntVec, vβ])
    have hβ_eq : (2 : ℝ) • simpleRootE7 0 + (2 : ℝ) • simpleRootE7 1 + (3 : ℝ) • simpleRootE7 2 +
        (4 : ℝ) • simpleRootE7 3 + (3 : ℝ) • simpleRootE7 4 + (2 : ℝ) • simpleRootE7 5 + simpleRootE7 6 =
        ⟨halfIntVec vβ, hvβ_mem⟩ := by
      apply Subtype.ext; ext k
      fin_cases k <;> simp [simpleRootE7, simpleRootE8, halfIntVec, vβ,
        TauCeti.DynkinType.e8DoubledSimpleRoot] <;> norm_num
    rw [hβ_eq]
    have hβΦ : (⟨halfIntVec vβ, hvβ_mem⟩ : subspaceE7) ∈
        rootSystemE7.Φ := ⟨⟨vβ, ⟨by decide, by decide⟩, rfl, by decide⟩, hvβ_mem⟩
    have hβdom : ∀ α ∈ baseE7, 0 ≤ ⟪(⟨halfIntVec vβ, hvβ_mem⟩ : subspaceE7), α⟫ := by
      rintro α ⟨i, _, hi⟩
      have hα : α = simpleRootE7 i := Subtype.ext hi.symm
      rw [hα]
      change 0 ≤ ⟪halfIntVec vβ, simpleRootE8 i.castSucc⟫
      rw [simpleRootE8, inner_halfIntVec]
      fin_cases i <;> simp [vβ, TauCeti.DynkinType.e8DoubledSimpleRoot, Fin.sum_univ_eight] <;> norm_num
    refine ⟨hβΦ, hβdom, fun γ hγ => ?_⟩
    refine rootSystemE7.dominant_root_ge_of_norm_eq rootSystemE7_isIrreducible rootSystemE7_isBase
      hβΦ hβdom hγ (hnorm_eq ?_)
    rcases hγ.1 with ⟨v, _, hv, hv8⟩
    change γ.1 = halfIntVec v at hv
    change ⟪γ.1, γ.1⟫ = ⟪halfIntVec vβ, halfIntVec vβ⟫
    rw [hv, inner_halfIntVec_self, inner_halfIntVec_self, hv8, show ∑ i : Fin 8, vβ i ^ 2 = 8 by decide]
  · -- 7. `E₈`
    dsimp only
    let vβ : Fin 8 → ℤ := ![0, 0, 0, 0, 0, 0, 2, 2]
    have hβ_eq : (2 : ℝ) • simpleRootE8 0 + (3 : ℝ) • simpleRootE8 1 + (4 : ℝ) • simpleRootE8 2 +
        (6 : ℝ) • simpleRootE8 3 + (5 : ℝ) • simpleRootE8 4 + (4 : ℝ) • simpleRootE8 5 +
        (3 : ℝ) • simpleRootE8 6 + (2 : ℝ) • simpleRootE8 7 = halfIntVec vβ := by
      ext k
      fin_cases k <;> simp [simpleRootE8, halfIntVec, vβ,
        TauCeti.DynkinType.e8DoubledSimpleRoot] <;> norm_num
    rw [hβ_eq]
    have hβΦ : halfIntVec vβ ∈ rootSystemE8.Φ := ⟨vβ, ⟨by decide, by decide⟩, rfl, by decide⟩
    have hβdom : ∀ α ∈ baseE8, 0 ≤ ⟪halfIntVec vβ, α⟫ := by
      rintro _ ⟨i, rfl⟩
      rw [simpleRootE8, inner_halfIntVec]
      fin_cases i <;> simp [vβ, TauCeti.DynkinType.e8DoubledSimpleRoot, Fin.sum_univ_eight] <;> norm_num
    refine ⟨hβΦ, hβdom, fun γ hγ => ?_⟩
    refine rootSystemE8.dominant_root_ge_of_norm_eq rootSystemE8_isIrreducible rootSystemE8_isBase
      hβΦ hβdom hγ (hnorm_eq ?_)
    rcases hγ with ⟨v, _, rfl, hv8⟩
    rw [inner_halfIntVec_self, inner_halfIntVec_self, hv8, show ∑ i : Fin 8, vβ i ^ 2 = 8 by decide]
  · -- 8. `F₄`
    dsimp only
    have hL_eq : (2 : ℝ) • simpleRootF4 0 + (3 : ℝ) • simpleRootF4 1 +
        (4 : ℝ) • simpleRootF4 2 + (2 : ℝ) • simpleRootF4 3 = halfIntVec ![2, 2, 0, 0] := by
      ext k; fin_cases k <;> simp [simpleRootF4, halfIntVec] <;> norm_num
    have hS_eq : simpleRootF4 0 + (2 : ℝ) • simpleRootF4 1 +
        (3 : ℝ) • simpleRootF4 2 + (2 : ℝ) • simpleRootF4 3 = halfIntVec ![2, 0, 0, 0] := by
      ext k; fin_cases k <;> simp [simpleRootF4, halfIntVec] <;> norm_num
    rw [hL_eq, hS_eq]
    have hLΦ : halfIntVec ![2, 2, 0, 0] ∈ rootSystemF4.Φ :=
      ⟨![2, 2, 0, 0], fun i => by fin_cases i <;> decide, rfl, Or.inr (by decide)⟩
    have hSΦ : halfIntVec ![2, 0, 0, 0] ∈ rootSystemF4.Φ :=
      ⟨![2, 0, 0, 0], fun i => by fin_cases i <;> decide, rfl, Or.inl (by decide)⟩
    have hLnorm : ⟪halfIntVec ![2, 2, 0, 0], halfIntVec ![2, 2, 0, 0]⟫ = 2 := by
      rw [inner_halfIntVec_self]; simp [Fin.sum_univ_four]; norm_num
    have hSnorm : ⟪halfIntVec ![2, 0, 0, 0], halfIntVec ![2, 0, 0, 0]⟫ = 1 := by
      rw [inner_halfIntVec_self]; simp [Fin.sum_univ_four]
    have hF0 : simpleRootF4 0 = halfIntVec ![0, 2, -2, 0] := by
      ext k; fin_cases k <;> simp [simpleRootF4, halfIntVec] <;> norm_num
    have hF1 : simpleRootF4 1 = halfIntVec ![0, 0, 2, -2] := by
      ext k; fin_cases k <;> simp [simpleRootF4, halfIntVec] <;> norm_num
    have hF2 : simpleRootF4 2 = halfIntVec ![0, 0, 0, 2] := by
      ext k; fin_cases k <;> simp [simpleRootF4, halfIntVec] <;> norm_num
    have hF3 : simpleRootF4 3 = halfIntVec ![1, -1, -1, -1] := by
      ext k; fin_cases k <;> simp [simpleRootF4, halfIntVec]
    have hLdom : ∀ α ∈ baseF4, 0 ≤ ⟪halfIntVec ![2, 2, 0, 0], α⟫ := by
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · change 0 ≤ ⟪halfIntVec ![2, 2, 0, 0], simpleRootF4 0⟫
        rw [hF0, inner_halfIntVec]; simp [Fin.sum_univ_four]
      · change 0 ≤ ⟪halfIntVec ![2, 2, 0, 0], simpleRootF4 1⟫
        rw [hF1, inner_halfIntVec]; simp [Fin.sum_univ_four]
      · change 0 ≤ ⟪halfIntVec ![2, 2, 0, 0], simpleRootF4 2⟫
        rw [hF2, inner_halfIntVec]; simp [Fin.sum_univ_four]
      · change 0 ≤ ⟪halfIntVec ![2, 2, 0, 0], simpleRootF4 3⟫
        rw [hF3, inner_halfIntVec]; simp [Fin.sum_univ_four]
    have hSdom : ∀ α ∈ baseF4, 0 ≤ ⟪halfIntVec ![2, 0, 0, 0], α⟫ := by
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · change 0 ≤ ⟪halfIntVec ![2, 0, 0, 0], simpleRootF4 0⟫
        rw [hF0, inner_halfIntVec]; simp [Fin.sum_univ_four]
      · change 0 ≤ ⟪halfIntVec ![2, 0, 0, 0], simpleRootF4 1⟫
        rw [hF1, inner_halfIntVec]; simp [Fin.sum_univ_four]
      · change 0 ≤ ⟪halfIntVec ![2, 0, 0, 0], simpleRootF4 2⟫
        rw [hF2, inner_halfIntVec]; simp [Fin.sum_univ_four]
      · change 0 ≤ ⟪halfIntVec ![2, 0, 0, 0], simpleRootF4 3⟫
        rw [hF3, inner_halfIntVec]; simp [Fin.sum_univ_four]; norm_num
    refine ⟨⟨hLΦ, hLnorm, hLdom, fun γ hγ hn =>
      rootSystemF4.dominant_root_ge_of_norm_eq rootSystemF4_isIrreducible rootSystemF4_isBase
        hLΦ hLdom hγ (hnorm_eq (hn.trans hLnorm.symm))⟩,
      ⟨hSΦ, hSnorm, hSdom, fun γ hγ hn =>
      rootSystemF4.dominant_root_ge_of_norm_eq rootSystemF4_isIrreducible rootSystemF4_isBase
        hSΦ hSdom hγ (hnorm_eq (hn.trans hSnorm.symm))⟩⟩
  · -- 9. `G₂`
    dsimp only
    have hL_eq : (3 : ℝ) • simpleRootG2_R3 0 + (2 : ℝ) • simpleRootG2_R3 1 =
        g2R3Vec ![-1, -1, 2] (by decide) := by
      apply Subtype.ext; ext k; fin_cases k <;> simp [simpleRootG2_R3, g2R3Vec] <;> norm_num
    have hS_eq : (2 : ℝ) • simpleRootG2_R3 0 + simpleRootG2_R3 1 =
        g2R3Vec ![0, -1, 1] (by decide) := by
      apply Subtype.ext; ext k; fin_cases k <;> simp [simpleRootG2_R3, g2R3Vec] <;> norm_num
    rw [hL_eq, hS_eq]
    have hLnorm : ⟪g2R3Vec ![-1, -1, 2] (by decide), g2R3Vec ![-1, -1, 2] (by decide)⟫ = 6 := by
      change ⟪intLatticeVec ![-1, -1, 2], intLatticeVec ![-1, -1, 2]⟫ = 6
      rw [inner_intLatticeVec_self]; simp [Fin.sum_univ_three]
    have hSnorm : ⟪g2R3Vec ![0, -1, 1] (by decide), g2R3Vec ![0, -1, 1] (by decide)⟫ = 2 := by
      change ⟪intLatticeVec ![0, -1, 1], intLatticeVec ![0, -1, 1]⟫ = 2
      rw [inner_intLatticeVec_self]; simp [Fin.sum_univ_three]
    have hLΦ : g2R3Vec ![-1, -1, 2] (by decide) ∈ rootSystemG2_R3.Φ := ⟨⟨![-1, -1, 2], rfl⟩, Or.inr hLnorm⟩
    have hSΦ : g2R3Vec ![0, -1, 1] (by decide) ∈ rootSystemG2_R3.Φ := ⟨⟨![0, -1, 1], rfl⟩, Or.inl hSnorm⟩
    have hLdom : ∀ α ∈ baseG2_R3, 0 ≤ ⟪g2R3Vec ![-1, -1, 2] (by decide), α⟫ := by
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · change 0 ≤ ⟪intLatticeVec ![-1, -1, 2], intLatticeVec ![1, -1, 0]⟫
        rw [inner_intLatticeVec]; simp [Fin.sum_univ_three]
      · change 0 ≤ ⟪intLatticeVec ![-1, -1, 2], intLatticeVec ![-2, 1, 1]⟫
        rw [inner_intLatticeVec]; simp [Fin.sum_univ_three]
    have hSdom : ∀ α ∈ baseG2_R3, 0 ≤ ⟪g2R3Vec ![0, -1, 1] (by decide), α⟫ := by
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · change 0 ≤ ⟪intLatticeVec ![0, -1, 1], intLatticeVec ![1, -1, 0]⟫
        rw [inner_intLatticeVec]; simp [Fin.sum_univ_three]
      · change 0 ≤ ⟪intLatticeVec ![0, -1, 1], intLatticeVec ![-2, 1, 1]⟫
        rw [inner_intLatticeVec]; simp [Fin.sum_univ_three]
    refine ⟨⟨hLΦ, hLnorm, hLdom, fun γ hγ hn =>
      rootSystemG2_R3.dominant_root_ge_of_norm_eq rootSystemG2_R3_isIrreducible rootSystemG2_R3_isBase
        hLΦ hLdom hγ (hnorm_eq (hn.trans hLnorm.symm))⟩,
      ⟨hSΦ, hSnorm, hSdom, fun γ hγ hn =>
      rootSystemG2_R3.dominant_root_ge_of_norm_eq rootSystemG2_R3_isIrreducible rootSystemG2_R3_isBase
        hSΦ hSdom hγ (hnorm_eq (hn.trans hSnorm.symm))⟩⟩

end Exercise12_2

/-! ## Exercise 12.3: Irreducible Non-Reduced Root Systems `BC_n` (p. 66) -/

section Exercise12_3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Irreducibility predicate for a `NonReducedRootSystem E` (in the sense of §11, p. 66):
`Φ` is nonempty and cannot be partitioned into two nonempty mutually orthogonal subsets. -/
def NonReducedRootSystem.IsIrreducible (R : NonReducedRootSystem E) : Prop :=
  R.Φ.Nonempty ∧
  ∀ A B : Set E, A.Nonempty → B.Nonempty → R.Φ = A ∪ B →
    (∀ α ∈ A, ∀ β ∈ B, ⟪α, β⟫ = 0) → False

private lemma dynkinType_eq_A1_of_finrank_one {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (S : HumphreysRootSystem F) (hS : S.IsIrreducible)
    (h1 : Module.finrank ℝ F = 1) :
    S.dynkinType hS = TauCeti.DynkinType.A 1 := by
  have hr : (S.dynkinType hS).rank = 1 := (S.dynkinType_rank_eq hS).trans h1
  have hv := S.dynkinType_valid hS
  cases ht : S.dynkinType hS <;> rw [ht] at hr hv <;>
    simp only [TauCeti.DynkinType.rank, TauCeti.DynkinType.Valid] at hr hv
  · subst hr; rfl
  all_goals omega

/-- **Exercise 12.3 (Humphreys §12, p. 66)**:
Let `Φ ⊂ E` satisfy `(R1), (R3), (R4)` (`R : NonReducedRootSystem E`), fail `(R2)` (non-reduced),
and be irreducible. Let `n = Module.finrank ℝ E`. Then there exist reduced irreducible root systems
`R₁, R₂ : HumphreysRootSystem E` such that:
1. `R.Φ = R₁.Φ ∪ R₂.Φ`,
2. `R₁` is isomorphic to `rootSystemB n` (type `B_n`, and for `n ≥ 2` `R₁.dynkinType = B n`),
3. `R₂` is isomorphic to `rootSystemC n` (type `C_n`, and for `n ≥ 3` `R₂.dynkinType = C n`),
4. For `n ≥ 2`, the long roots of `R₁` coincide with the short roots of `R₂`:
   `{α ∈ R₁.Φ | ∀ β ∈ R₁.Φ, ‖β‖ ≤ ‖α‖} = {α ∈ R₂.Φ | ∀ β ∈ R₂.Φ, ‖α‖ ≤ ‖β‖}`. -/
theorem exercise_12_3 (R : NonReducedRootSystem E)
    (hnonred : ¬ ∀ α ∈ R.Φ, ∀ c : ℝ, c • α ∈ R.Φ → c = 1 ∨ c = -1)
    (hirr : R.IsIrreducible) :
    let n := Module.finrank ℝ E
    ∃ (R₁ R₂ : HumphreysRootSystem E) (h₁ : R₁.IsIrreducible) (h₂ : R₂.IsIrreducible),
      R.Φ = R₁.Φ ∪ R₂.Φ ∧
      Nonempty (RootSystemIso R₁ (rootSystemB n)) ∧
      Nonempty (RootSystemIso R₂ (rootSystemC n)) ∧
      (2 ≤ n →
        R₁.dynkinType h₁ = TauCeti.DynkinType.B n ∧
        {α ∈ R₁.Φ | ∀ β ∈ R₁.Φ, ‖β‖ ≤ ‖α‖} = {α ∈ R₂.Φ | ∀ β ∈ R₂.Φ, ‖α‖ ≤ ‖β‖}) ∧
      (3 ≤ n → R₂.dynkinType h₂ = TauCeti.DynkinType.C n) := by
  intro n
  have hmult := (exercise_9_9 R).1
  let R₁ : HumphreysRootSystem E :=
    { Φ := {α ∈ R.Φ | ((1 / 2 : ℝ) • α) ∉ R.Φ}
      finite := R.finite.subset fun _ h => h.1
      zero_notMem := fun h => R.zero_notMem h.1
      span_eq_top := by
        rw [eq_top_iff, ← R.span_eq_top, Submodule.span_le]
        intro α hα
        by_cases hhalf : (1 / 2 : ℝ) • α ∈ R.Φ
        · have hq : (1 / 2 : ℝ) • ((1 / 2 : ℝ) • α) ∉ R.Φ := by
            intro hq
            have hq' : (1 / 4 : ℝ) • α ∈ R.Φ := by rwa [smul_smul, show (1/2 : ℝ) * (1/2) = 1/4 by norm_num] at hq
            rcases hmult α hα (1 / 4) hq' with h | h | h | h | h | h <;> norm_num at h
          have hmem : (1 / 2 : ℝ) • α ∈ Submodule.span ℝ {α ∈ R.Φ | (1 / 2 : ℝ) • α ∉ R.Φ} :=
            Submodule.subset_span ⟨hhalf, hq⟩
          have h2 := Submodule.smul_mem _ (2 : ℝ) hmem
          rwa [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] at h2
        · exact Submodule.subset_span ⟨hα, hhalf⟩
      reduced := by
        rintro α ⟨hα, hα_nd⟩ c ⟨hcα, hcα_nd⟩
        rcases hmult α hα c hcα with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hcα hα_nd
        · have hpos : (1 / 2 : ℝ) • α ∈ R.Φ := by
            have := R.neg_mem hcα; rwa [neg_smul, neg_neg] at this
          exact absurd hpos hα_nd
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exfalso; apply hcα_nd
          rwa [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
        · exfalso; apply hcα_nd
          rw [smul_smul, show (1 / 2 : ℝ) * (-2) = -1 by norm_num, neg_one_smul]
          exact R.neg_mem hα
      reflection_mapsTo := by
        rintro α ⟨hα, _⟩ β ⟨hβ, hβ_nd⟩
        refine ⟨R.reflection_mapsTo α hα β hβ, fun hhalf => hβ_nd ?_⟩
        have h1 := R.reflection_mapsTo α hα _ hhalf
        rw [map_smul, reflection_involutive] at h1
        exact h1
      pairing_int := fun α hα β hβ => R.pairing_int α hα.1 β hβ.1 }
  obtain ⟨⟨R₂, hR₂Φ⟩⟩ := (exercise_9_9 R).2.1
  -- Step 1: `R.Φ = R₁.Φ ∪ R₂.Φ`
  have hunion : R.Φ = R₁.Φ ∪ R₂.Φ := by
    ext α
    simp only [Set.mem_union, hR₂Φ]
    constructor
    · intro hα
      by_cases hhalf : (1 / 2 : ℝ) • α ∈ R.Φ
      · right
        refine ⟨hα, fun h2 => ?_⟩
        have h4 : (4 : ℝ) • ((1 / 2 : ℝ) • α) ∈ R.Φ := by
          rwa [smul_smul, show (4 : ℝ) * (1 / 2) = 2 by norm_num]
        rcases hmult _ hhalf 4 h4 with h | h | h | h | h | h <;> norm_num at h
      · left; exact ⟨hα, hhalf⟩
    · rintro (h | h) <;> exact h.1
  -- Step 2: Both `R₁` and `R₂` are irreducible!
  have hirr₁ : R₁.IsIrreducible := by
    refine ⟨?_, fun A₁ B₁ hA₁ hB₁ hpart horth => ?_⟩
    · rcases hirr.1 with ⟨α, hα⟩
      by_cases hhalf : (1 / 2 : ℝ) • α ∈ R.Φ
      · refine ⟨(1 / 2 : ℝ) • α, hhalf, fun hq => ?_⟩
        have hq' : (1 / 4 : ℝ) • α ∈ R.Φ := by rwa [smul_smul, show (1/2 : ℝ) * (1/2) = 1/4 by norm_num] at hq
        rcases hmult α hα (1 / 4) hq' with h | h | h | h | h | h <;> norm_num at h
      · exact ⟨α, hα, hhalf⟩
    · let A : Set E := {x ∈ R.Φ | x ∈ A₁ ∨ (1 / 2 : ℝ) • x ∈ A₁}
      let B : Set E := {x ∈ R.Φ | x ∈ B₁ ∨ (1 / 2 : ℝ) • x ∈ B₁}
      have hA : A.Nonempty := by
        rcases hA₁ with ⟨a, ha⟩
        have ha₁ : a ∈ R₁.Φ := by rw [hpart]; exact Or.inl ha
        exact ⟨a, ha₁.1, Or.inl ha⟩
      have hB : B.Nonempty := by
        rcases hB₁ with ⟨b, hb⟩
        have hb₁ : b ∈ R₁.Φ := by rw [hpart]; exact Or.inr hb
        exact ⟨b, hb₁.1, Or.inl hb⟩
      have hAB : R.Φ = A ∪ B := by
        ext x; constructor
        · intro hx
          by_cases hhalf : (1 / 2 : ℝ) • x ∈ R.Φ
          · have hmem₁ : (1 / 2 : ℝ) • x ∈ R₁.Φ := ⟨hhalf, fun hq => by
              have hq' : (1 / 4 : ℝ) • x ∈ R.Φ := by rwa [smul_smul, show (1/2 : ℝ) * (1/2) = 1/4 by norm_num] at hq
              rcases hmult x hx (1 / 4) hq' with h | h | h | h | h | h <;> norm_num at h⟩
            rw [hpart] at hmem₁
            rcases hmem₁ with h | h
            · exact Or.inl ⟨hx, Or.inr h⟩
            · exact Or.inr ⟨hx, Or.inr h⟩
          · have hmem₁ : x ∈ R₁.Φ := ⟨hx, hhalf⟩
            rw [hpart] at hmem₁
            rcases hmem₁ with h | h
            · exact Or.inl ⟨hx, Or.inl h⟩
            · exact Or.inr ⟨hx, Or.inl h⟩
        · rintro (h | h) <;> exact h.1
      apply hirr.2 A B hA hB hAB
      rintro α ⟨_, hα⟩ β ⟨_, hβ⟩
      rcases hα with hα | hα <;> rcases hβ with hβ | hβ
      · exact horth α hα β hβ
      · have h0 := horth α hα _ hβ; rw [real_inner_smul_right] at h0; linarith
      · have h0 := horth _ hα β hβ; rw [real_inner_smul_left] at h0; linarith
      · have h0 := horth _ hα _ hβ; rw [real_inner_smul_left, real_inner_smul_right] at h0; linarith
  have hirr₂ : R₂.IsIrreducible := by
    refine ⟨?_, fun A₂ B₂ hA₂ hB₂ hpart horth => ?_⟩
    · rcases hirr.1 with ⟨α, hα⟩
      by_cases h2 : (2 : ℝ) • α ∈ R.Φ
      · refine ⟨(2 : ℝ) • α, ?_⟩
        rw [hR₂Φ]; refine ⟨h2, fun h4 => ?_⟩
        have h4' : (4 : ℝ) • α ∈ R.Φ := by rwa [smul_smul, show (2 : ℝ) * 2 = 4 by norm_num] at h4
        rcases hmult α hα 4 h4' with h | h | h | h | h | h <;> norm_num at h
      · exact ⟨α, by rw [hR₂Φ]; exact ⟨hα, h2⟩⟩
    · let A : Set E := {x ∈ R.Φ | x ∈ A₂ ∨ (2 : ℝ) • x ∈ A₂}
      let B : Set E := {x ∈ R.Φ | x ∈ B₂ ∨ (2 : ℝ) • x ∈ B₂}
      have hA : A.Nonempty := by
        rcases hA₂ with ⟨a, ha⟩
        have ha₂ : a ∈ R₂.Φ := by rw [hpart]; exact Or.inl ha
        rw [hR₂Φ] at ha₂; exact ⟨a, ha₂.1, Or.inl ha⟩
      have hB : B.Nonempty := by
        rcases hB₂ with ⟨b, hb⟩
        have hb₂ : b ∈ R₂.Φ := by rw [hpart]; exact Or.inr hb
        rw [hR₂Φ] at hb₂; exact ⟨b, hb₂.1, Or.inl hb⟩
      have hAB : R.Φ = A ∪ B := by
        ext x; constructor
        · intro hx
          by_cases h2 : (2 : ℝ) • x ∈ R.Φ
          · have hmem₂ : (2 : ℝ) • x ∈ R₂.Φ := by
              rw [hR₂Φ]; refine ⟨h2, fun h4 => ?_⟩
              have h4' : (4 : ℝ) • x ∈ R.Φ := by rwa [smul_smul, show (2 : ℝ) * 2 = 4 by norm_num] at h4
              rcases hmult x hx 4 h4' with h | h | h | h | h | h <;> norm_num at h
            rw [hpart] at hmem₂
            rcases hmem₂ with h | h
            · exact Or.inl ⟨hx, Or.inr h⟩
            · exact Or.inr ⟨hx, Or.inr h⟩
          · have hmem₂ : x ∈ R₂.Φ := by rw [hR₂Φ]; exact ⟨hx, h2⟩
            rw [hpart] at hmem₂
            rcases hmem₂ with h | h
            · exact Or.inl ⟨hx, Or.inl h⟩
            · exact Or.inr ⟨hx, Or.inl h⟩
        · rintro (h | h) <;> exact h.1
      apply hirr.2 A B hA hB hAB
      rintro α ⟨_, hα⟩ β ⟨_, hβ⟩
      rcases hα with hα | hα <;> rcases hβ with hβ | hβ
      · exact horth α hα β hβ
      · have h0 := horth α hα _ hβ; rw [real_inner_smul_right] at h0; linarith
      · have h0 := horth _ hα β hβ; rw [real_inner_smul_left] at h0; linarith
      · have h0 := horth _ hα _ hβ; rw [real_inner_smul_left, real_inner_smul_right] at h0; linarith
  -- Step 3: There exists a root `γ ∈ R₁.Φ` with `2 • γ ∈ R.Φ`!
  have hex_double : ∃ γ ∈ R₁.Φ, (2 : ℝ) • γ ∈ R.Φ := by
    push Not at hnonred
    rcases hnonred with ⟨α, hα, c, hcα, hc1, hcneg1⟩
    rcases hmult α hα c hcα with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨(1 / 2 : ℝ) • α, ⟨hcα, fun hq => ?_⟩, ?_⟩
      · have hq' : (1 / 4 : ℝ) • α ∈ R.Φ := by rwa [smul_smul, show (1/2 : ℝ) * (1/2) = 1/4 by norm_num] at hq
        rcases hmult α hα (1 / 4) hq' with h | h | h | h | h | h <;> norm_num at h
      · rwa [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
    · have hpos : (1 / 2 : ℝ) • α ∈ R.Φ := by
        have := R.neg_mem hcα; rwa [neg_smul, neg_neg] at this
      refine ⟨(1 / 2 : ℝ) • α, ⟨hpos, fun hq => ?_⟩, ?_⟩
      · have hq' : (1 / 4 : ℝ) • α ∈ R.Φ := by rwa [smul_smul, show (1/2 : ℝ) * (1/2) = 1/4 by norm_num] at hq
        rcases hmult α hα (1 / 4) hq' with h | h | h | h | h | h <;> norm_num at h
      · rwa [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
    · exact absurd rfl hc1
    · exact absurd rfl hcneg1
    · refine ⟨α, ⟨hα, fun hhalf => ?_⟩, hcα⟩
      have h4 : (4 : ℝ) • ((1 / 2 : ℝ) • α) ∈ R.Φ := by
        rwa [smul_smul, show (4 : ℝ) * (1 / 2) = 2 by norm_num]
      rcases hmult _ hhalf 4 h4 with h | h | h | h | h | h <;> norm_num at h
    · have h2 : (2 : ℝ) • α ∈ R.Φ := by
        have := R.neg_mem hcα; rwa [neg_smul, neg_neg] at this
      refine ⟨α, ⟨hα, fun hhalf => ?_⟩, h2⟩
      have h4 : (4 : ℝ) • ((1 / 2 : ℝ) • α) ∈ R.Φ := by
        rwa [smul_smul, show (4 : ℝ) * (1 / 2) = 2 by norm_num]
      rcases hmult _ hhalf 4 h4 with h | h | h | h | h | h <;> norm_num at h
  obtain ⟨γ, hγ₁, h2γ⟩ := hex_double
  have hn_pos : 1 ≤ n := Module.finrank_pos_iff.mpr ⟨γ, 0, R₁.ne_zero hγ₁⟩
  -- Case split `n = 1` vs `n ≥ 2`!
  by_cases hn1 : n = 1
  · have hB1_irr : (rootSystemB 1).IsIrreducible := rootSystemB_isIrreducible (by omega)
    have hC1_irr : (rootSystemC 1).IsIrreducible := rootSystemC_isIrreducible (by omega)
    have ht1 : R₁.dynkinType hirr₁ = TauCeti.DynkinType.A 1 := dynkinType_eq_A1_of_finrank_one R₁ hirr₁ hn1
    have ht2 : R₂.dynkinType hirr₂ = TauCeti.DynkinType.A 1 := dynkinType_eq_A1_of_finrank_one R₂ hirr₂ hn1
    have hB1_type : (rootSystemB 1).dynkinType hB1_irr = TauCeti.DynkinType.A 1 :=
      dynkinType_eq_A1_of_finrank_one (rootSystemB 1) hB1_irr (by simp)
    have hC1_type : (rootSystemC 1).dynkinType hC1_irr = TauCeti.DynkinType.A 1 :=
      dynkinType_eq_A1_of_finrank_one (rootSystemC 1) hC1_irr (by simp)
    refine ⟨R₁, R₂, hirr₁, hirr₂, hunion, ?_, ?_, fun h2 => by omega, fun h3 => by omega⟩
    · rw [hn1]
      exact (R₁.nonempty_iso_iff_dynkinType_eq (rootSystemB 1) hirr₁ hB1_irr).mpr (ht1.trans hB1_type.symm)
    · rw [hn1]
      exact (R₂.nonempty_iso_iff_dynkinType_eq (rootSystemC 1) hirr₂ hC1_irr).mpr (ht2.trans hC1_type.symm)
  · -- Case `n ≥ 2`!
    have hn2 : 2 ≤ n := by omega
    have hrank₁ : (R₁.dynkinType hirr₁).rank = n := R₁.dynkinType_rank_eq hirr₁
    -- Key Claim A: whenever `α ∈ R₁.Φ` has `2 • α ∈ R.Φ`, every non-orthogonal `β ∈ R₁.Φ`
    -- (`β ≠ ±α`) satisfies `⟪β, β⟫ = 2 * ⟪α, α⟫`!
    have hclaimA : ∀ α ∈ R₁.Φ, (2 : ℝ) • α ∈ R.Φ →
        ∀ β ∈ R₁.Φ, β ≠ α → β ≠ -α → ⟪β, α⟫ ≠ 0 → ⟪β, β⟫ = 2 * ⟪α, α⟫ := by
      intro α hα₁ h2α β hβ₁ hβα hβneg horth
      obtain ⟨k, hk⟩ := R.pairing_int ((2 : ℝ) • α) h2α β hβ₁.1
      obtain ⟨m, hm⟩ := R₁.pairing_int α hα₁ β hβ₁
      obtain ⟨p, hp⟩ := R₁.pairing_int β hβ₁ α hα₁
      have hmeq : m = 2 * k := by
        have h1 : cartanBracket β ((2 : ℝ) • α) = cartanBracket β α / 2 := by
          rw [cartanBracket_smul_right (by norm_num)]
          field_simp
        rw [hk, hm] at h1
        have : (m : ℝ) = 2 * (k : ℝ) := by linarith
        exact_mod_cast this
      have hα0 := R₁.ne_zero hα₁
      have hβ0 := R₁.ne_zero hβ₁
      have hprod_pos : 0 < (m : ℝ) * (p : ℝ) := by
        rw [← hm, ← hp, cartanBracket, cartanBracket]
        have ha : 0 < ⟪α, α⟫ := real_inner_self_pos.mpr hα0
        have hb : 0 < ⟪β, β⟫ := real_inner_self_pos.mpr hβ0
        have hsq : 0 < ⟪β, α⟫ ^ 2 := sq_pos_of_ne_zero horth
        have : (2 * ⟪β, α⟫ / ⟪α, α⟫) * (2 * ⟪α, β⟫ / ⟪β, β⟫) = 4 * ⟪β, α⟫ ^ 2 / (⟪α, α⟫ * ⟪β, β⟫) := by
          rw [real_inner_comm α β]; ring
        rw [this]; positivity
      have hprod_lt4 : (m : ℝ) * (p : ℝ) < 4 := by
        have hnotprop : ∀ c : ℝ, β ≠ c • α := by
          intro c hc
          have hcα : c • α ∈ R₁.Φ := hc ▸ hβ₁
          rcases R₁.reduced α hα₁ c hcα with rfl | rfl
          · exact hβα (by simpa using hc)
          · exact hβneg (by simpa using hc)
        have hstrict : ⟪β, α⟫ ^ 2 < ⟪β, β⟫ * ⟪α, α⟫ := by
          have hnz : β - (⟪β, α⟫ / ⟪α, α⟫) • α ≠ 0 := fun h => hnotprop _ (sub_eq_zero.mp h)
          have hpos := real_inner_self_pos.mpr hnz
          have ha : 0 < ⟪α, α⟫ := real_inner_self_pos.mpr hα0
          rw [inner_sub_left, inner_sub_right, inner_sub_right,
            real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
            real_inner_comm β α] at hpos
          have ha0 : ⟪α, α⟫ ≠ 0 := ha.ne'
          have hmul : 0 < ⟪α, α⟫ * (⟪β, β⟫ - ⟪β, α⟫ / ⟪α, α⟫ * ⟪β, α⟫ -
              (⟪β, α⟫ / ⟪α, α⟫ * ⟪β, α⟫ - ⟪β, α⟫ / ⟪α, α⟫ * (⟪β, α⟫ / ⟪α, α⟫ * ⟪α, α⟫))) :=
            mul_pos ha hpos
          have hsimp : ⟪α, α⟫ * (⟪β, β⟫ - ⟪β, α⟫ / ⟪α, α⟫ * ⟪β, α⟫ -
              (⟪β, α⟫ / ⟪α, α⟫ * ⟪β, α⟫ - ⟪β, α⟫ / ⟪α, α⟫ * (⟪β, α⟫ / ⟪α, α⟫ * ⟪α, α⟫))) =
              ⟪β, β⟫ * ⟪α, α⟫ - ⟪β, α⟫ ^ 2 := by
            field_simp [ha0]; ring
          linarith
        rw [← hm, ← hp, cartanBracket, cartanBracket]
        have ha : 0 < ⟪α, α⟫ := real_inner_self_pos.mpr hα0
        have hb : 0 < ⟪β, β⟫ := real_inner_self_pos.mpr hβ0
        have : (2 * ⟪β, α⟫ / ⟪α, α⟫) * (2 * ⟪α, β⟫ / ⟪β, β⟫) = 4 * ⟪β, α⟫ ^ 2 / (⟪α, α⟫ * ⟪β, β⟫) := by
          rw [real_inner_comm α β]; ring
        rw [this, div_lt_iff₀ (mul_pos ha hb)]; linarith
      have hmp_int : 0 < m * p ∧ m * p < 4 := ⟨by exact_mod_cast hprod_pos, by exact_mod_cast hprod_lt4⟩
      have hkp1 : k * p = 1 := by
        have h1 : 0 < 2 * (k * p) := by rw [← mul_assoc, ← hmeq]; exact hmp_int.1
        have h2 : 2 * (k * p) < 4 := by rw [← mul_assoc, ← hmeq]; exact hmp_int.2
        omega
      have hratio : (m : ℝ) = 2 * (p : ℝ) := by
        have hk_eq_p : k = p := by
          have hk_dvd : k ∣ 1 := ⟨p, hkp1.symm⟩
          rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hk_dvd) with rfl | rfl <;> omega
        have : m = 2 * p := by rw [hmeq, hk_eq_p]
        exact_mod_cast this
      rw [← hm, ← hp, cartanBracket, cartanBracket, real_inner_comm β α] at hratio
      have ha0 : ⟪α, α⟫ ≠ 0 := (real_inner_self_pos.mpr hα0).ne'
      have hb0 : ⟪β, β⟫ ≠ 0 := (real_inner_self_pos.mpr hβ0).ne'
      have h1 := congrArg (fun t => t * ⟪α, α⟫ * ⟪β, β⟫) hratio
      field_simp [ha0, hb0] at h1
      exact h1
    -- Step 4: Since `n ≥ 2` and `R₁` is irreducible, there exists `β₀ ∈ R₁.Φ` non-orthogonal to `γ` (`β₀ ≠ ±γ`)!
    have hex_β₀ : ∃ β₀ ∈ R₁.Φ, β₀ ≠ γ ∧ β₀ ≠ -γ ∧ ⟪β₀, γ⟫ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      let A : Set E := {γ, -γ}
      let B : Set E := R₁.Φ \ A
      have hA : A.Nonempty := ⟨γ, Or.inl rfl⟩
      have hB : B.Nonempty := by
        by_contra hBe
        rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hBe
        have hsp : Submodule.span ℝ R₁.Φ ≤ Submodule.span ℝ ({γ} : Set E) := by
          rw [Submodule.span_le]
          intro x hx
          rcases hBe hx with rfl | rfl
          · exact Submodule.subset_span rfl
          · exact Submodule.neg_mem _ (Submodule.subset_span rfl)
        rw [R₁.span_eq_top] at hsp
        have hle : Module.finrank ℝ E ≤ 1 := by
          calc Module.finrank ℝ E = Module.finrank ℝ (⊤ : Submodule ℝ E) := (finrank_top ℝ E).symm
            _ ≤ Module.finrank ℝ (Submodule.span ℝ ({γ} : Set E)) := Submodule.finrank_mono hsp
            _ ≤ ({γ} : Set E).toFinset.card := finrank_span_le_card ({γ} : Set E)
            _ = 1 := by simp
        omega
      have hpart : R₁.Φ = A ∪ B := by
        ext x; constructor
        · intro hx; by_cases hxA : x ∈ A; exact Or.inl hxA; exact Or.inr ⟨hx, hxA⟩
        · rintro ((rfl | rfl) | ⟨hx, _⟩)
          · exact hγ₁
          · exact R₁.neg_mem hγ₁
          · exact hx
      apply hirr₁.2 A B hA hB hpart
      rintro a ha b ⟨hbΦ, hbA⟩
      have hb0 := hnone b hbΦ (fun h => hbA (Or.inl h)) (fun h => hbA (Or.inr h))
      rcases ha with rfl | rfl
      · rw [real_inner_comm]; exact hb0
      · rw [inner_neg_left, real_inner_comm, hb0, neg_zero]
    obtain ⟨β₀, hβ₀₁, hβ₀_ne1, hβ₀_ne2, hβ₀_orth⟩ := hex_β₀
    have hβ₀_norm : ⟪β₀, β₀⟫ = 2 * ⟪γ, γ⟫ := hclaimA γ hγ₁ h2γ β₀ hβ₀₁ hβ₀_ne1 hβ₀_ne2 hβ₀_orth
    have hγ_pos : 0 < ⟪γ, γ⟫ := real_inner_self_pos.mpr (R₁.ne_zero hγ₁)
    -- Every root of `R₁` has norm² either `⟪γ, γ⟫` (short) or `2 * ⟪γ, γ⟫` (long)!
    have htwo_norms : ∀ α ∈ R₁.Φ, ⟪α, α⟫ = ⟪γ, γ⟫ ∨ ⟪α, α⟫ = 2 * ⟪γ, γ⟫ := by
      have hle2 : ((fun α : E => ‖α‖) '' R₁.Φ).ncard ≤ 2 := (R₁.lemma_10_4C hirr₁).1
      have hne_norm : ‖γ‖ ≠ ‖β₀‖ := by
        intro heq
        have : ⟪γ, γ⟫ = ⟪β₀, β₀⟫ := by
          rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, heq]
        linarith
      have hsub : ({‖γ‖, ‖β₀‖} : Set ℝ) ⊆ (fun α : E => ‖α‖) '' R₁.Φ := by
        rintro _ (rfl | rfl)
        · exact ⟨γ, hγ₁, rfl⟩
        · exact ⟨β₀, hβ₀₁, rfl⟩
      have hpair_card : ({‖γ‖, ‖β₀‖} : Set ℝ).ncard = 2 := Set.ncard_pair hne_norm
      have hfin_img : ((fun α : E => ‖α‖) '' R₁.Φ).Finite := R₁.finite.image _
      have heq_set : ({‖γ‖, ‖β₀‖} : Set ℝ) = (fun α : E => ‖α‖) '' R₁.Φ :=
        Set.eq_of_subset_of_ncard_le hsub (by omega) hfin_img
      intro α hα
      have hmem : ‖α‖ ∈ ({‖γ‖, ‖β₀‖} : Set ℝ) := heq_set.symm ▸ ⟨α, hα, rfl⟩
      rcases hmem with h | h
      · left; rw [real_inner_self_eq_norm_sq, h, ← real_inner_self_eq_norm_sq]
      · right; rw [real_inner_self_eq_norm_sq, h, ← real_inner_self_eq_norm_sq, hβ₀_norm]
    -- Every short root `α ∈ R₁.Φ` (`⟪α, α⟫ = ⟪γ, γ⟫`) has `2 • α ∈ R.Φ`!
    have hW1_maps : ∀ w ∈ R₁.weylGroup, ∀ x ∈ R.Φ, w x ∈ R.Φ := by
      intro w hw
      induction hw using Subgroup.closure_induction with
      | mem s hs =>
        rcases hs with ⟨α, hα, rfl⟩
        intro x hx; exact R.reflection_mapsTo α hα.1 x hx
      | one => intro x hx; exact hx
      | mul a b _ _ ha hb => intro x hx; exact ha _ (hb x hx)
      | inv a _ ha =>
        intro x hx
        have : Finite R.Φ := R.finite.to_subtype
        let f : R.Φ → R.Φ := fun y => ⟨a y.1, ha y.1 y.2⟩
        have hf : Function.Bijective f := Finite.injective_iff_bijective.mp fun u v h =>
          Subtype.ext (a.injective (congrArg Subtype.val h))
        rcases hf.2 ⟨x, hx⟩ with ⟨y, hy⟩
        have hyx : a y.1 = x := congrArg Subtype.val hy
        rw [← hyx]; simpa using y.2
    have hshort_double : ∀ α ∈ R₁.Φ, ⟪α, α⟫ = ⟪γ, γ⟫ → (2 : ℝ) • α ∈ R.Φ := by
      intro α hα hnorm
      have hnorm' : ‖γ‖ = ‖α‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq, hnorm]
      obtain ⟨w, hw⟩ := (R₁.lemma_10_4C hirr₁).2 γ hγ₁ α hα hnorm'
      rw [← hw, ← map_smul]
      exact hW1_maps w.1 w.2 _ h2γ
    -- No two distinct non-opposite short roots of `R₁` can be non-orthogonal!
    have hshort_orth : ∀ α₁ ∈ R₁.Φ, ∀ α₂ ∈ R₁.Φ,
        ⟪α₁, α₁⟫ = ⟪γ, γ⟫ → ⟪α₂, α₂⟫ = ⟪γ, γ⟫ → α₂ ≠ α₁ → α₂ ≠ -α₁ → ⟪α₂, α₁⟫ = 0 := by
      intro α₁ hα₁ α₂ hα₂ hn1 hn2 hne1 hne2
      by_contra hnz
      have h2 := hclaimA α₁ hα₁ (hshort_double α₁ hα₁ hn1) α₂ hα₂ hne1 hne2 hnz
      linarith
    -- Step 5: Deduce `R₁.dynkinType hirr₁ = TauCeti.DynkinType.B n`!
    have htype₁ : R₁.dynkinType hirr₁ = TauCeti.DynkinType.B n := by
      obtain ⟨Δ₁, hΔ₁⟩ := R₁.theorem_10_1
      obtain ⟨ord₁, hord₁⟩ := (R₁.dynkinType_eq_iff hirr₁ hΔ₁ (R₁.dynkinType_valid hirr₁)).mp rfl
      have hC_eq : ∀ i j : Fin (R₁.dynkinType hirr₁).rank,
          cartanBracket (ord₁ i).1 (ord₁ j).1 = ((R₁.dynkinType hirr₁).cartanMatrix i j : ℝ) := by
        intro i j
        have := congrFun₂ hord₁ i j
        have hR : ((R₁.orderedCartanMatrix hΔ₁ ord₁ i j : ℤ) : ℝ) = (((R₁.dynkinType hirr₁).cartanMatrix i j : ℤ) : ℝ) :=
          congrArg Int.cast this
        rwa [R₁.orderedCartanMatrix_cast] at hR
      have hsym_eq : ∀ i j, cartanBracket (ord₁ i).1 (ord₁ j).1 = -1 →
          cartanBracket (ord₁ j).1 (ord₁ i).1 = -1 →
          ⟪(ord₁ i).1, (ord₁ i).1⟫ = ⟪(ord₁ j).1, (ord₁ j).1⟫ ∧ ⟪(ord₁ i).1, (ord₁ j).1⟫ ≠ 0 := by
        intro i j hij hji
        have hi0 := R₁.ne_zero (hΔ₁.1 (ord₁ i).2)
        have hj0 := R₁.ne_zero (hΔ₁.1 (ord₁ j).2)
        have hnz : ⟪(ord₁ i).1, (ord₁ j).1⟫ ≠ 0 := fun h0 => by
          rw [cartanBracket, h0] at hij; norm_num at hij
        rw [cartanBracket, div_eq_iff (real_inner_self_pos.mpr hj0).ne'] at hij
        rw [cartanBracket, real_inner_comm, div_eq_iff (real_inner_self_pos.mpr hi0).ne'] at hji
        exact ⟨by linarith, hnz⟩
      have hasym_2 : ∀ i j, cartanBracket (ord₁ i).1 (ord₁ j).1 = -2 →
          cartanBracket (ord₁ j).1 (ord₁ i).1 = -1 →
          ⟪(ord₁ j).1, (ord₁ j).1⟫ = ⟪γ, γ⟫ := by
        intro i j hij hji
        have hi0 := R₁.ne_zero (hΔ₁.1 (ord₁ i).2)
        have hj0 := R₁.ne_zero (hΔ₁.1 (ord₁ j).2)
        rw [cartanBracket, div_eq_iff (real_inner_self_pos.mpr hj0).ne'] at hij
        rw [cartanBracket, real_inner_comm, div_eq_iff (real_inner_self_pos.mpr hi0).ne'] at hji
        have h2 : ⟪(ord₁ i).1, (ord₁ i).1⟫ = 2 * ⟪(ord₁ j).1, (ord₁ j).1⟫ := by linarith
        rcases htwo_norms _ (hΔ₁.1 (ord₁ i).2) with hi | hi <;>
          rcases htwo_norms _ (hΔ₁.1 (ord₁ j).2) with hj | hj <;> linarith
      have hnot_simply : ¬ (∀ i j : Fin (R₁.dynkinType hirr₁).rank,
          (R₁.dynkinType hirr₁).cartanMatrix i j = (R₁.dynkinType hirr₁).cartanMatrix j i) := by
        intro hsym
        have hall_eq : ∀ i j : Fin (R₁.dynkinType hirr₁).rank,
            ⟪(ord₁ i).1, (ord₁ i).1⟫ = ⟪(ord₁ j).1, (ord₁ j).1⟫ := by
          have hconn := (R₁.isIrreducible_iff_coxeterGraph_connected hΔ₁).mp hirr₁
          intro i j
          obtain ⟨p⟩ := hconn (ord₁ i) (ord₁ j)
          have hwalk : ∀ {a b : Δ₁}, (R₁.coxeterGraph hΔ₁).Walk a b → ⟪a.1, a.1⟫ = ⟪b.1, b.1⟫ := by
            intro a b w
            induction w with
            | nil => rfl
            | @cons u v z huv _ ih =>
              rw [← ih]
              have hu0 := R₁.ne_zero (hΔ₁.1 u.2)
              have hv0 := R₁.ne_zero (hΔ₁.1 v.2)
              have hne : ⟪u.1, v.1⟫ ≠ 0 := huv.2
              have heq_br : cartanBracket u.1 v.1 = cartanBracket v.1 u.1 := by
                have hu' : ord₁ (ord₁.symm u) = u := ord₁.apply_symm_apply u
                have hv' : ord₁ (ord₁.symm v) = v := ord₁.apply_symm_apply v
                rw [← hu', ← hv', hC_eq, hC_eq, hsym]
              rw [cartanBracket, cartanBracket, real_inner_comm u.1 v.1] at heq_br
              have h1 := (div_eq_div_iff (real_inner_self_pos.mpr hv0).ne'
                (real_inner_self_pos.mpr hu0).ne').mp heq_br
              have h2 : ⟪u.1, v.1⟫ * (⟪u.1, u.1⟫ - ⟪v.1, v.1⟫) = 0 := by linarith
              rcases mul_eq_zero.mp h2 with h0 | h0
              · exact absurd h0 hne
              · linarith
          exact hwalk p
        obtain ⟨w₁, hw₁⟩ := (R₁.theorem_10_3 hΔ₁).2.2.1 γ hγ₁
        obtain ⟨w₂, hw₂⟩ := (R₁.theorem_10_3 hΔ₁).2.2.1 β₀ hβ₀₁
        have heq1 : ⟪γ, γ⟫ = ⟪w₁.1 γ, w₁.1 γ⟫ := (R₁.weylGroup_inner w₁.2 γ γ).symm
        have heq2 : ⟪β₀, β₀⟫ = ⟪w₂.1 β₀, w₂.1 β₀⟫ := (R₁.weylGroup_inner w₂.2 β₀ β₀).symm
        have heq3 := hall_eq (ord₁.symm ⟨w₁.1 γ, hw₁⟩) (ord₁.symm ⟨w₂.1 β₀, hw₂⟩)
        rw [ord₁.apply_symm_apply, ord₁.apply_symm_apply] at heq3
        linarith
      have hv := R₁.dynkinType_valid hirr₁
      generalize ht : R₁.dynkinType hirr₁ = t at hrank₁ hv ord₁ hord₁ hC_eq hsym_eq hasym_2 hnot_simply
      cases t with
      | A k =>
        exfalso; apply hnot_simply; intro i j
        dsimp only [TauCeti.DynkinType.rank] at i j
        change CartanMatrix.A k i j = CartanMatrix.A k j i
        unfold CartanMatrix.A; simp only [Matrix.of_apply]
        by_cases h : i = j
        · subst h; simp
        · simp [h, Ne.symm h, or_comm]
      | B k =>
        dsimp only [TauCeti.DynkinType.rank] at hrank₁; rw [hrank₁]
      | C k =>
        exfalso
        dsimp only [TauCeti.DynkinType.Valid, TauCeti.DynkinType.rank] at hv hrank₁
        have hk3 : 3 ≤ k := hv
        let a : Fin k := ⟨k - 1, by omega⟩
        let b : Fin k := ⟨k - 2, by omega⟩
        let c : Fin k := ⟨k - 3, by omega⟩
        have hba : cartanBracket (ord₁ a).1 (ord₁ b).1 = -2 := by
          rw [hC_eq a b]; change ((CartanMatrix.C k a b : ℤ) : ℝ) = -2
          have : CartanMatrix.C k a b = -2 := by
            unfold CartanMatrix.C; simp only [Matrix.of_apply, a, b, Fin.ext_iff]
            split_ifs <;> omega
          rw [this]; norm_num
        have hab : cartanBracket (ord₁ b).1 (ord₁ a).1 = -1 := by
          rw [hC_eq b a]; change ((CartanMatrix.C k b a : ℤ) : ℝ) = -1
          have : CartanMatrix.C k b a = -1 := by
            unfold CartanMatrix.C; simp only [Matrix.of_apply, a, b, Fin.ext_iff]
            split_ifs <;> omega
          rw [this]; norm_num
        have hbc : cartanBracket (ord₁ b).1 (ord₁ c).1 = -1 := by
          rw [hC_eq b c]; change ((CartanMatrix.C k b c : ℤ) : ℝ) = -1
          have : CartanMatrix.C k b c = -1 := by
            unfold CartanMatrix.C; simp only [Matrix.of_apply, b, c, Fin.ext_iff]
            split_ifs <;> omega
          rw [this]; norm_num
        have hcb : cartanBracket (ord₁ c).1 (ord₁ b).1 = -1 := by
          rw [hC_eq c b]; change ((CartanMatrix.C k c b : ℤ) : ℝ) = -1
          have : CartanMatrix.C k c b = -1 := by
            unfold CartanMatrix.C; simp only [Matrix.of_apply, b, c, Fin.ext_iff]
            split_ifs <;> omega
          rw [this]; norm_num
        have hb_short : ⟪(ord₁ b).1, (ord₁ b).1⟫ = ⟪γ, γ⟫ := hasym_2 a b hba hab
        obtain ⟨hbc_norm, hbc_nz⟩ := hsym_eq b c hbc hcb
        have hc_short : ⟪(ord₁ c).1, (ord₁ c).1⟫ = ⟪γ, γ⟫ := hbc_norm.symm.trans hb_short
        have hne_bc : (ord₁ b).1 ≠ (ord₁ c).1 := fun h => by
          have := ord₁.injective (Subtype.ext h); have := congrArg Fin.val this; dsimp [b, c] at this; omega
        have hne_neg : (ord₁ b).1 ≠ -(ord₁ c).1 := fun h => by
          have hpos : (ord₁ b).1 ∈ R₁.posRoots Δ₁ := R₁.subset_posRoots hΔ₁ (ord₁ b).2
          have hneg : (ord₁ b).1 ∈ R₁.negRoots Δ₁ := by
            rw [h]; exact ⟨R₁.neg_mem (hΔ₁.1 (ord₁ c).2), by simpa using AddSubmonoid.subset_closure (ord₁ c).2⟩
          exact Set.disjoint_left.mp (R₁.posRoots_disjoint_negRoots hΔ₁) hpos hneg
        exact hbc_nz (hshort_orth _ (hΔ₁.1 (ord₁ c).2) _ (hΔ₁.1 (ord₁ b).2) hc_short hb_short hne_bc hne_neg)
      | D k =>
        exfalso; apply hnot_simply; intro i j
        dsimp only [TauCeti.DynkinType.rank] at i j
        change CartanMatrix.D k i j = CartanMatrix.D k j i
        unfold CartanMatrix.D; simp only [Matrix.of_apply]
        by_cases h : i = j
        · subst h; simp
        · simp only [h, Ne.symm h, ↓reduceIte]
          by_cases hk : k ≤ 2
          · simp [hk]
          · simp only [hk, ↓reduceIte]; split_ifs <;> first | rfl | omega
      | E6 =>
        exfalso; apply hnot_simply; intro i j
        dsimp only [TauCeti.DynkinType.rank] at i j
        change CartanMatrix.E 6 i j = CartanMatrix.E 6 j i
        fin_cases i <;> fin_cases j <;> decide
      | E7 =>
        exfalso; apply hnot_simply; intro i j
        dsimp only [TauCeti.DynkinType.rank] at i j
        change CartanMatrix.E 7 i j = CartanMatrix.E 7 j i
        fin_cases i <;> fin_cases j <;> decide
      | E8 =>
        exfalso; apply hnot_simply; intro i j
        dsimp only [TauCeti.DynkinType.rank] at i j
        change CartanMatrix.E 8 i j = CartanMatrix.E 8 j i
        fin_cases i <;> fin_cases j <;> decide
      | F4 =>
        exfalso
        have h12 : cartanBracket (ord₁ (1 : Fin 4)).1 (ord₁ (2 : Fin 4)).1 = -2 := by
          rw [hC_eq (1 : Fin 4) (2 : Fin 4)]
          change ((CartanMatrix.F₄ 1 2 : ℤ) : ℝ) = -2; rw [show CartanMatrix.F₄ 1 2 = -2 by decide]; norm_num
        have h21 : cartanBracket (ord₁ (2 : Fin 4)).1 (ord₁ (1 : Fin 4)).1 = -1 := by
          rw [hC_eq (2 : Fin 4) (1 : Fin 4)]
          change ((CartanMatrix.F₄ 2 1 : ℤ) : ℝ) = -1; rw [show CartanMatrix.F₄ 2 1 = -1 by decide]; norm_num
        have h23 : cartanBracket (ord₁ (2 : Fin 4)).1 (ord₁ (3 : Fin 4)).1 = -1 := by
          rw [hC_eq (2 : Fin 4) (3 : Fin 4)]
          change ((CartanMatrix.F₄ 2 3 : ℤ) : ℝ) = -1; rw [show CartanMatrix.F₄ 2 3 = -1 by decide]; norm_num
        have h32 : cartanBracket (ord₁ (3 : Fin 4)).1 (ord₁ (2 : Fin 4)).1 = -1 := by
          rw [hC_eq (3 : Fin 4) (2 : Fin 4)]
          change ((CartanMatrix.F₄ 3 2 : ℤ) : ℝ) = -1; rw [show CartanMatrix.F₄ 3 2 = -1 by decide]; norm_num
        have h2_short := hasym_2 (1 : Fin 4) (2 : Fin 4) h12 h21
        obtain ⟨h23_norm, h23_nz⟩ := hsym_eq (2 : Fin 4) (3 : Fin 4) h23 h32
        have h3_short : ⟪(ord₁ (3 : Fin 4)).1, (ord₁ (3 : Fin 4)).1⟫ = ⟪γ, γ⟫ := h23_norm.symm.trans h2_short
        have hne23 : (ord₁ (2 : Fin 4)).1 ≠ (ord₁ (3 : Fin 4)).1 := fun h => by
          have := congrArg Fin.val (ord₁.injective (Subtype.ext h)); norm_num at this
        have hne_neg : (ord₁ (2 : Fin 4)).1 ≠ -(ord₁ (3 : Fin 4)).1 := fun h => by
          have hpos : (ord₁ (2 : Fin 4)).1 ∈ R₁.posRoots Δ₁ := R₁.subset_posRoots hΔ₁ (ord₁ (2 : Fin 4)).2
          have hneg : (ord₁ (2 : Fin 4)).1 ∈ R₁.negRoots Δ₁ := by
            rw [h]; exact ⟨R₁.neg_mem (hΔ₁.1 (ord₁ (3 : Fin 4)).2),
              by simpa using AddSubmonoid.subset_closure (ord₁ (3 : Fin 4)).2⟩
          exact Set.disjoint_left.mp (R₁.posRoots_disjoint_negRoots hΔ₁) hpos hneg
        exact h23_nz (hshort_orth _ (hΔ₁.1 (ord₁ (3 : Fin 4)).2) _ (hΔ₁.1 (ord₁ (2 : Fin 4)).2)
          h3_short h2_short hne23 hne_neg)
      | G2 =>
        exfalso
        have h01 := hC_eq (0 : Fin 2) (1 : Fin 2)
        have h10 := hC_eq (1 : Fin 2) (0 : Fin 2)
        have hratios : ⟪(ord₁ (0 : Fin 2)).1, (ord₁ (0 : Fin 2)).1⟫ =
            3 * ⟪(ord₁ (1 : Fin 2)).1, (ord₁ (1 : Fin 2)).1⟫ ∨
            ⟪(ord₁ (1 : Fin 2)).1, (ord₁ (1 : Fin 2)).1⟫ =
            3 * ⟪(ord₁ (0 : Fin 2)).1, (ord₁ (0 : Fin 2)).1⟫ := by
          have hc0 := R₁.ne_zero (hΔ₁.1 (ord₁ (0 : Fin 2)).2)
          have hc1 := R₁.ne_zero (hΔ₁.1 (ord₁ (1 : Fin 2)).2)
          have hval : (TauCeti.DynkinType.G2.cartanMatrix (0 : Fin 2) (1 : Fin 2) = -3 ∧
              TauCeti.DynkinType.G2.cartanMatrix (1 : Fin 2) (0 : Fin 2) = -1) ∨
              (TauCeti.DynkinType.G2.cartanMatrix (0 : Fin 2) (1 : Fin 2) = -1 ∧
              TauCeti.DynkinType.G2.cartanMatrix (1 : Fin 2) (0 : Fin 2) = -3) := by decide
          rcases hval with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · left; rw [ha] at h01; rw [hb] at h10
            rw [cartanBracket, div_eq_iff (real_inner_self_pos.mpr hc1).ne'] at h01
            rw [cartanBracket, real_inner_comm, div_eq_iff (real_inner_self_pos.mpr hc0).ne'] at h10
            norm_num at h01 h10
            rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; linarith
          · right; rw [ha] at h01; rw [hb] at h10
            rw [cartanBracket, div_eq_iff (real_inner_self_pos.mpr hc1).ne'] at h01
            rw [cartanBracket, real_inner_comm, div_eq_iff (real_inner_self_pos.mpr hc0).ne'] at h10
            norm_num at h01 h10
            rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; linarith
        rcases htwo_norms _ (hΔ₁.1 (ord₁ (0 : Fin 2)).2) with h0 | h0 <;>
          rcases htwo_norms _ (hΔ₁.1 (ord₁ (1 : Fin 2)).2) with h1 | h1 <;>
          rcases hratios with hr | hr <;> linarith
    -- Step 6: Prove `R₂.Φ = (⟪γ, γ⟫ • ·) '' R₁.dual.Φ`, hence `R₂ ≃ R₁.dual ≃ rootSystemC n`!
    have hlong_not_double : ∀ β ∈ R₁.Φ, ⟪β, β⟫ = 2 * ⟪γ, γ⟫ → (2 : ℝ) • β ∉ R.Φ := by
      intro β hβ hbnorm h2β
      have hex_α : ∃ α ∈ R₁.Φ, α ≠ β ∧ α ≠ -β ∧ ⟪α, β⟫ ≠ 0 := by
        by_contra hnone; push Not at hnone
        let A : Set E := {β, -β}; let B : Set E := R₁.Φ \ A
        have hB : B.Nonempty := by
          refine ⟨γ, hγ₁, ?_⟩
          rintro (h | h)
          · have : ⟪γ, γ⟫ = ⟪β, β⟫ := by rw [h]
            linarith
          · have : ⟪γ, γ⟫ = ⟪β, β⟫ := by rw [h, inner_neg_left, inner_neg_right, neg_neg]
            linarith
        have hpart : R₁.Φ = A ∪ B := by
          ext x; constructor
          · intro hx; by_cases h : x ∈ A; exact Or.inl h; exact Or.inr ⟨hx, h⟩
          · rintro ((rfl | rfl) | ⟨hx, _⟩); exact hβ; exact R₁.neg_mem hβ; exact hx
        apply hirr₁.2 A B ⟨β, Or.inl rfl⟩ hB hpart
        rintro a ha b ⟨hbΦ, hbA⟩
        have hb0 := hnone b hbΦ (fun h => hbA (Or.inl h)) (fun h => hbA (Or.inr h))
        rcases ha with rfl | rfl
        · rw [real_inner_comm]; exact hb0
        · rw [inner_neg_left, real_inner_comm, hb0, neg_zero]
      obtain ⟨α, hα, hne1, hne2, horth⟩ := hex_α
      have h4 := hclaimA β hβ h2β α hα hne1 hne2 horth
      rcases htwo_norms α hα with h | h <;> linarith
    have hR₂_eq_dual : R₂.Φ = (fun x : E => ⟪γ, γ⟫ • x) '' R₁.dual.Φ := by
      ext x
      rw [hR₂Φ]
      change (x ∈ R.Φ ∧ (2 : ℝ) • x ∉ R.Φ) ↔ x ∈ (fun y : E => ⟪γ, γ⟫ • y) '' (corootVec '' R₁.Φ)
      simp only [Set.mem_image]
      constructor
      · rintro ⟨hxΦ, hx2⟩
        by_cases hhalf : (1 / 2 : ℝ) • x ∈ R.Φ
        · have hy₁ : (1 / 2 : ℝ) • x ∈ R₁.Φ := ⟨hhalf, fun hq => by
            have hq' : (1 / 4 : ℝ) • x ∈ R.Φ := by rwa [smul_smul, show (1/2 : ℝ) * (1/2) = 1/4 by norm_num] at hq
            rcases hmult x hxΦ (1 / 4) hq' with h | h | h | h | h | h <;> norm_num at h⟩
          have h2y : (2 : ℝ) • ((1 / 2 : ℝ) • x) ∈ R.Φ := by
            rwa [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
          have hy_short : ⟪(1 / 2 : ℝ) • x, (1 / 2 : ℝ) • x⟫ = ⟪γ, γ⟫ := by
            rcases htwo_norms _ hy₁ with h | h
            · exact h
            · exact absurd h2y (hlong_not_double _ hy₁ h)
          refine ⟨corootVec ((1 / 2 : ℝ) • x), ⟨_, hy₁, rfl⟩, ?_⟩
          rw [corootVec, hy_short, smul_smul, mul_div_cancel₀ _ hγ_pos.ne', smul_smul]
          norm_num
        · have hx₁ : x ∈ R₁.Φ := ⟨hxΦ, hhalf⟩
          have hx_long : ⟪x, x⟫ = 2 * ⟪γ, γ⟫ := by
            rcases htwo_norms x hx₁ with h | h
            · exact absurd (hshort_double x hx₁ h) hx2
            · exact h
          refine ⟨corootVec x, ⟨x, hx₁, rfl⟩, ?_⟩
          rw [corootVec, hx_long, smul_smul,
            show ⟪γ, γ⟫ * (2 / (2 * ⟪γ, γ⟫)) = 1 by field_simp [hγ_pos.ne'], one_smul]
      · rintro ⟨_, ⟨y, hy₁, rfl⟩, rfl⟩
        rcases htwo_norms y hy₁ with hshort | hlong
        · have heq : ⟪γ, γ⟫ • corootVec y = (2 : ℝ) • y := by
            rw [corootVec, hshort, smul_smul, mul_div_cancel₀ _ hγ_pos.ne']
          rw [heq]
          refine ⟨hshort_double y hy₁ hshort, fun h4 => ?_⟩
          have h4' : (4 : ℝ) • y ∈ R.Φ := by rwa [smul_smul, show (2 : ℝ) * 2 = 4 by norm_num] at h4
          rcases hmult y hy₁.1 4 h4' with h | h | h | h | h | h <;> norm_num at h
        · have heq : ⟪γ, γ⟫ • corootVec y = y := by
            rw [corootVec, hlong, smul_smul,
              show ⟪γ, γ⟫ * (2 / (2 * ⟪γ, γ⟫)) = 1 by field_simp [hγ_pos.ne'], one_smul]
          rw [heq]
          exact ⟨hy₁.1, hlong_not_double y hy₁ hlong⟩
    let dilate : E ≃ₗ[ℝ] E := LinearEquiv.smulOfNeZero ℝ E ⟪γ, γ⟫ hγ_pos.ne'
    let ϕ_dual : RootSystemIso R₁.dual R₂ :=
      { toLinearEquiv := dilate
        image_roots := hR₂_eq_dual.symm
        map_cartanBracket := fun α _ β _ => by
          change cartanBracket (⟪γ, γ⟫ • β) (⟪γ, γ⟫ • α) = cartanBracket β α
          rw [cartanBracket_smul_left, cartanBracket_smul_right hγ_pos.ne']
          field_simp [hγ_pos.ne'] }
    obtain ⟨ϕB⟩ := (R₁.nonempty_iso_iff_dynkinType_eq (rootSystemB n) hirr₁
      (rootSystemB_isIrreducible hn_pos)).mpr (htype₁.trans (rootSystemB_dynkinType hn2).symm)
    -- Build `RootSystemIso R₁.dual (rootSystemC n)` via Cartan matrix transpose (`proposition_11_1`)!
    obtain ⟨Δ₁, hΔ₁⟩ := R₁.theorem_10_1
    obtain ⟨ord₁, hord₁⟩ := (R₁.dynkinType_eq_iff hirr₁ hΔ₁ (show (TauCeti.DynkinType.B n).Valid from hn2)).mp htype₁
    dsimp only [TauCeti.DynkinType.rank] at ord₁ hord₁
    let Δ₁dual : Set E := corootVec '' Δ₁
    have hΔ₁dual : R₁.dual.IsBase Δ₁dual := (R₁.exercise_10_1 hΔ₁).1
    let e_cor : Δ₁ ≃ Δ₁dual :=
      { toFun := fun α => ⟨corootVec α.1, ⟨α.1, α.2, rfl⟩⟩
        invFun := fun β => ⟨corootVec β.1, by
          rcases β.2 with ⟨α, hα, hαβ⟩
          rw [← hαβ, corootVec_involutive (R₁.ne_zero (hΔ₁.1 hα))]; exact hα⟩
        left_inv := fun α => Subtype.ext (corootVec_involutive (R₁.ne_zero (hΔ₁.1 α.2)))
        right_inv := fun β => Subtype.ext (by
          rcases β.2 with ⟨α, hα, hαβ⟩; dsimp only
          rw [← hαβ, corootVec_involutive (R₁.ne_zero (hΔ₁.1 hα))]) }
    let ord₁dual : Fin n ≃ Δ₁dual := ord₁.trans e_cor
    have hcart_dual : R₁.dual.orderedCartanMatrix hΔ₁dual ord₁dual =
        (rootSystemC n).orderedCartanMatrix (rootSystemC_isBase n) (baseCOrd n) := by
      rw [rootSystemC_orderedCartanMatrix]
      ext i j
      apply Int.cast_injective (α := ℝ)
      rw [R₁.dual.orderedCartanMatrix_cast]
      change cartanBracket (corootVec (ord₁ i).1) (corootVec (ord₁ j).1) = ((CartanMatrix.C n i j : ℤ) : ℝ)
      rw [cartanBracket_corootVec (R₁.ne_zero (hΔ₁.1 (ord₁ i).2)) (R₁.ne_zero (hΔ₁.1 (ord₁ j).2))]
      have hBji := congrFun₂ hord₁ j i
      have hBjiR : ((R₁.orderedCartanMatrix hΔ₁ ord₁ j i : ℤ) : ℝ) = ((CartanMatrix.B n j i : ℤ) : ℝ) :=
        congrArg Int.cast hBji
      rw [R₁.orderedCartanMatrix_cast] at hBjiR
      rw [hBjiR]
      congr 1
      -- `CartanMatrix.B n j i = CartanMatrix.C n i j`!
      unfold CartanMatrix.B CartanMatrix.C; simp only [Matrix.of_apply]
      by_cases h1 : i = j
      · subst h1; simp
      · simp only [h1, Ne.symm h1, ↓reduceIte]
        by_cases h2 : j.1 + 1 = i.1
        · simp only [h2, ↓reduceIte, show ¬ (i.1 + 1 = j.1) by omega]
        · simp only [h2, ↓reduceIte]
    obtain ⟨ϕ_dualC, -, -⟩ := HumphreysRootSystem.proposition_11_1 R₁.dual (rootSystemC n)
      hΔ₁dual (rootSystemC_isBase n) ord₁dual (baseCOrd n) hcart_dual
    let ϕC : RootSystemIso R₂ (rootSystemC n) := ϕ_dual.symm.trans ϕ_dualC
    -- Verify `long(R₁) = short(R₂)`!
    have hlong_short : {α ∈ R₁.Φ | ∀ β ∈ R₁.Φ, ‖β‖ ≤ ‖α‖} = {α ∈ R₂.Φ | ∀ β ∈ R₂.Φ, ‖α‖ ≤ ‖β‖} := by
      have hR₂_norms : ∀ x ∈ R₂.Φ, ⟪x, x⟫ = 2 * ⟪γ, γ⟫ ∨ ⟪x, x⟫ = 4 * ⟪γ, γ⟫ := by
        intro x hx
        rw [hR₂_eq_dual] at hx
        rcases hx with ⟨_, ⟨y, hy₁, rfl⟩, rfl⟩
        dsimp only
        rcases htwo_norms y hy₁ with hshort | hlong
        · right
          rw [corootVec, hshort, smul_smul, mul_div_cancel₀ _ hγ_pos.ne',
            real_inner_smul_left, real_inner_smul_right, hshort]; ring
        · left
          rw [corootVec, hlong, smul_smul,
            show ⟪γ, γ⟫ * (2 / (2 * ⟪γ, γ⟫)) = 1 by field_simp [hγ_pos.ne'], one_smul, hlong]
      have hβ₀_R₂ : β₀ ∈ R₂.Φ := by rw [hR₂Φ]; exact ⟨hβ₀₁.1, hlong_not_double β₀ hβ₀₁ hβ₀_norm⟩
      ext x
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hx₁, hmax⟩
        have hxn : ⟪x, x⟫ = 2 * ⟪γ, γ⟫ := by
          rcases htwo_norms x hx₁ with h | h
          · exfalso
            have hle := hmax β₀ hβ₀₁
            have : ⟪β₀, β₀⟫ ≤ ⟪x, x⟫ := by
              rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
              exact sq_le_sq' (by linarith [norm_nonneg β₀, norm_nonneg x]) hle
            linarith
          · exact h
        refine ⟨by rw [hR₂Φ]; exact ⟨hx₁.1, hlong_not_double x hx₁ hxn⟩, fun β hβ₂ => ?_⟩
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq]
        rcases hR₂_norms β hβ₂ with h | h <;> linarith
      · rintro ⟨hx₂, hmin⟩
        have hxn : ⟪x, x⟫ = 2 * ⟪γ, γ⟫ := by
          rcases hR₂_norms x hx₂ with h | h
          · exact h
          · exfalso
            have hle := hmin β₀ hβ₀_R₂
            have : ⟪x, x⟫ ≤ ⟪β₀, β₀⟫ := by
              rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
              exact sq_le_sq' (by linarith [norm_nonneg β₀, norm_nonneg x]) hle
            linarith
        have hx₁ : x ∈ R₁.Φ := by
          rw [hR₂_eq_dual] at hx₂
          rcases hx₂ with ⟨_, ⟨y, hy₁, rfl⟩, rfl⟩
          dsimp only at hxn ⊢
          rcases htwo_norms y hy₁ with hshort | hlong
          · exfalso
            rw [corootVec, hshort, smul_smul, mul_div_cancel₀ _ hγ_pos.ne',
              real_inner_smul_left, real_inner_smul_right, hshort] at hxn; linarith
          · rwa [corootVec, hlong, smul_smul,
              show ⟪γ, γ⟫ * (2 / (2 * ⟪γ, γ⟫)) = 1 by field_simp [hγ_pos.ne'], one_smul]
        refine ⟨hx₁, fun β hβ₁ => ?_⟩
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq]
        rcases htwo_norms β hβ₁ with h | h <;> linarith
    refine ⟨R₁, R₂, hirr₁, hirr₂, hunion, ⟨ϕB⟩, ⟨ϕC⟩, fun _ => ⟨htype₁, hlong_short⟩, fun hn3 => ?_⟩
    exact ((R₂.nonempty_iso_iff_dynkinType_eq (rootSystemC n) hirr₂
      (rootSystemC_isIrreducible hn_pos)).mp ⟨ϕC⟩).trans (rootSystemC_dynkinType hn3)

end Exercise12_3

/-! ## Exercise 12.4: Long Roots of `G₂` Form a Root System of Type `A₂` (p. 67) -/

section Exercise12_4

/-- **Exercise 12.4 (Humphreys §12, p. 67)**:
The long roots of `G₂` (`{α ∈ rootSystemG2.Φ | ⟪α, α⟫ = 3}`) form an irreducible root system
in `ℝ²` isomorphic to `rootSystemA2` and of Dynkin type `A₂`. -/
theorem exercise_12_4 :
    ∃ (Rlong : HumphreysRootSystem (EuclideanSpace ℝ (Fin 2))) (hirr : Rlong.IsIrreducible),
      Rlong.Φ = {α ∈ rootSystemG2.Φ | ⟪α, α⟫ = 3} ∧
      Nonempty (RootSystemIso rootSystemA2 Rlong) ∧
      Rlong.dynkinType hirr = TauCeti.DynkinType.A 2 := by
  obtain ⟨ϕ, hinner, himg⟩ := (@exercise_9_11.{0} (EuclideanSpace ℝ (Fin 2)) _ _ _ rootSystemG2).2.2.2.2.2.2
  have hbr : ∀ u v : EuclideanSpace ℝ (Fin 2), cartanBracket (ϕ u) (ϕ v) = cartanBracket u v := by
    intro u v
    rw [cartanBracket, cartanBracket, hinner, hinner]
    field_simp
  let Rlong : HumphreysRootSystem (EuclideanSpace ℝ (Fin 2)) :=
    { Φ := {α ∈ rootSystemG2.Φ | ⟪α, α⟫ = 3}
      finite := rootSystemG2.finite.subset fun _ h => h.1
      zero_notMem := fun h => rootSystemG2.zero_notMem h.1
      span_eq_top := by
        rw [← himg, show (ϕ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) '' rootSystemA2.Φ =
          ϕ.toLinearMap '' rootSystemA2.Φ from rfl, ← Submodule.map_span, rootSystemA2.span_eq_top,
          Submodule.map_top, LinearEquiv.range]
      reduced := fun α hα c hc => rootSystemG2.reduced α hα.1 c hc.1
      reflection_mapsTo := fun α hα β hβ =>
        ⟨rootSystemG2.reflection_mapsTo α hα.1 β hβ.1, by rw [reflection_inner, hβ.2]⟩
      pairing_int := fun α hα β hβ => rootSystemG2.pairing_int α hα.1 β hβ.1 }
  let iso : RootSystemIso rootSystemA2 Rlong :=
    { toLinearEquiv := ϕ
      image_roots := himg
      map_cartanBracket := fun α _ β _ => hbr β α }
  -- Prove `rootSystemA2` is irreducible of type `A₂` via explicit base `{g2Vec 2 0, g2Vec (-1) 1}`!
  let α₀ : EuclideanSpace ℝ (Fin 2) := g2Vec 2 0
  let α₁ : EuclideanSpace ℝ (Fin 2) := g2Vec (-1) 1
  have hα₀Φ : α₀ ∈ rootSystemA2.Φ := ⟨(2, 0), by decide, rfl⟩
  have hα₁Φ : α₁ ∈ rootSystemA2.Φ := ⟨(-1, 1), by decide, rfl⟩
  have hA2_base : rootSystemA2.IsBase ({α₀, α₁} : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine ⟨by rintro _ (rfl | rfl); exact hα₀Φ; exact hα₁Φ, ?_, ?_, ?_⟩
    · rw [linearIndepOn_iff']
      intro s c hc hsum i hi
      have h0 : (∑ x ∈ s, c x • x) 0 = 0 := by rw [hsum]; rfl
      have h1 : (∑ x ∈ s, c x • x) 1 = 0 := by rw [hsum]; rfl
      have hsub : s ⊆ {α₀, α₁} := fun x hx => by
        have := hc hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
        simp [this]
      have hne : α₀ ≠ α₁ := fun h => by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h; simp [α₀, α₁, g2Vec] at this; norm_num at this
      have hsum_full : ∑ x ∈ ({α₀, α₁} : Finset _), (if x ∈ s then c x else 0) • x = 0 := by
        calc ∑ x ∈ ({α₀, α₁} : Finset _), (if x ∈ s then c x else 0) • x
            = ∑ x ∈ ({α₀, α₁} : Finset _), if x ∈ s then c x • x else 0 :=
              Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
          _ = ∑ x ∈ ({α₀, α₁} : Finset _).filter (fun x => x ∈ s), c x • x :=
              (Finset.sum_filter _ _).symm
          _ = ∑ x ∈ s, c x • x := by
              congr 1; ext x; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hx => hsub hx
          _ = 0 := hsum
      rw [Finset.sum_pair hne] at hsum_full
      have hα0_0 : α₀ 0 = 1 := by simp [α₀, g2Vec, vec2]
      have hα0_1 : α₀ 1 = 0 := by simp [α₀, g2Vec, vec2]
      have hα1_0 : α₁ 0 = -(1 / 2) := by simp [α₁, g2Vec, vec2]; ring
      have hα1_1 : α₁ 1 = Real.sqrt 3 / 2 := by simp [α₁, g2Vec, vec2]
      have heq0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hsum_full
      have heq1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hsum_full
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        hα0_0, hα0_1, hα1_0, hα1_1] at heq0 heq1
      have hsq3 : 0 < Real.sqrt 3 := by positivity
      have hc1 : (if α₁ ∈ s then c α₁ else 0) = 0 := by nlinarith
      have hc0 : (if α₀ ∈ s then c α₀ else 0) = 0 := by nlinarith
      rcases hc hi with rfl | rfl
      · simpa [hi] using hc0
      · simpa [hi] using hc1
    · rw [eq_top_iff, ← rootSystemA2.span_eq_top, Submodule.span_le]
      rintro _ ⟨p, hp, rfl⟩
      have hm0 : α₀ ∈ Submodule.span ℝ ({α₀, α₁} : Set _) := Submodule.subset_span (Or.inl rfl)
      have hm1 : α₁ ∈ Submodule.span ℝ ({α₀, α₁} : Set _) := Submodule.subset_span (Or.inr rfl)
      have hdec : g2Vec p.1 p.2 = (((p.1 + p.2 : ℤ) : ℝ) / 2) • α₀ + (p.2 : ℝ) • α₁ := by
        apply vec2_ext <;> simp [α₀, α₁, g2Vec] <;> ring
      dsimp only
      rw [hdec]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hm0) (Submodule.smul_mem _ _ hm1)
    · rintro _ ⟨p, hp, rfl⟩
      have hm0 : α₀ ∈ AddSubmonoid.closure ({α₀, α₁} : Set _) := AddSubmonoid.subset_closure (Or.inl rfl)
      have hm1 : α₁ ∈ AddSubmonoid.closure ({α₀, α₁} : Set _) := AddSubmonoid.subset_closure (Or.inr rfl)
      rw [Finset.mem_coe] at hp
      simp only [a2Coords, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
      · left; exact hm0
      · right; rw [show -g2Vec (-2) 0 = α₀ by apply vec2_ext <;> simp [α₀, g2Vec]]; exact hm0
      · left; rw [show g2Vec 1 1 = α₀ + α₁ by apply vec2_ext <;> simp [α₀, α₁, g2Vec] <;> ring]
        exact AddSubmonoid.add_mem _ hm0 hm1
      · right; rw [show -g2Vec (-1) (-1) = α₀ + α₁ by apply vec2_ext <;> simp [α₀, α₁, g2Vec] <;> ring]
        exact AddSubmonoid.add_mem _ hm0 hm1
      · left; exact hm1
      · right; rw [show -g2Vec 1 (-1) = α₁ by apply vec2_ext <;> simp [α₁, g2Vec] <;> ring]; exact hm1
  have hA2_irr : rootSystemA2.IsIrreducible := by
    rw [rootSystemA2.isIrreducible_iff_coxeterGraph_connected hA2_base]
    refine ⟨fun a b => ?_⟩
    have hadj : (rootSystemA2.coxeterGraph hA2_base).Adj ⟨α₀, Or.inl rfl⟩ ⟨α₁, Or.inr rfl⟩ := by
      refine ⟨fun h => ?_, ?_⟩
      · have := congrArg (fun x : ({α₀, α₁} : Set _) => x.1 0) h; simp [α₀, α₁, g2Vec] at this; norm_num at this
      · simp [α₀, α₁, inner_g2Vec]
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact hadj.reachable
    · exact hadj.symm.reachable
    · exact SimpleGraph.Reachable.refl _
  have hA2_type : rootSystemA2.dynkinType hA2_irr = TauCeti.DynkinType.A 2 := by
    rw [rootSystemA2.dynkinType_eq_iff hA2_irr hA2_base (show (TauCeti.DynkinType.A 2).Valid by decide)]
    have hne : α₀ ≠ α₁ := fun h => by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h; simp [α₀, α₁, g2Vec] at this; norm_num at this
    let ord : Fin (TauCeti.DynkinType.A 2).rank ≃ ({α₀, α₁} : Set (EuclideanSpace ℝ (Fin 2))) :=
      { toFun := fun i => match i.1 with | 0 => ⟨α₀, Or.inl rfl⟩ | _ => ⟨α₁, Or.inr rfl⟩
        invFun := fun x => open Classical in if x.1 = α₀ then ⟨0, by decide⟩ else ⟨1, by decide⟩
        left_inv := fun i => by
          dsimp only [TauCeti.DynkinType.rank] at i
          fin_cases i <;> simp [hne.symm]
        right_inv := fun ⟨x, hx⟩ => by rcases hx with rfl | rfl <;> simp [hne.symm] }
    refine ⟨ord, ?_⟩
    ext i j
    apply Int.cast_injective (α := ℝ)
    rw [rootSystemA2.orderedCartanMatrix_cast]
    dsimp only [TauCeti.DynkinType.rank] at i j
    have hn0 : ‖g2Vec 2 0‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, inner_g2Vec]; norm_num
    have hn1 : ‖g2Vec (-1) 1‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, inner_g2Vec]; norm_num
    fin_cases i <;> fin_cases j <;>
      (change cartanBracket _ _ = ((CartanMatrix.A 2 _ _ : ℤ) : ℝ);
       dsimp only [ord, Equiv.coe_fn_mk];
       simp [α₀, α₁, cartanBracket, inner_g2Vec, hn0, hn1, CartanMatrix.A] <;> norm_num)
  have hirr : Rlong.IsIrreducible := by
    refine ⟨⟨ϕ α₀, by
      change ϕ α₀ ∈ {α | α ∈ rootSystemG2.Φ ∧ ⟪α, α⟫ = 3}
      rw [← himg]; exact ⟨α₀, hα₀Φ, rfl⟩⟩, ?_⟩
    intro A B hA hB hpart horth
    let A' : Set (EuclideanSpace ℝ (Fin 2)) := ϕ ⁻¹' A
    let B' : Set (EuclideanSpace ℝ (Fin 2)) := ϕ ⁻¹' B
    have hA' : A'.Nonempty := by rcases hA with ⟨a, ha⟩; exact ⟨ϕ.symm a, by simpa [A'] using ha⟩
    have hB' : B'.Nonempty := by rcases hB with ⟨b, hb⟩; exact ⟨ϕ.symm b, by simpa [B'] using hb⟩
    have hpart' : rootSystemA2.Φ = A' ∪ B' := by
      ext x
      have hx : x ∈ rootSystemA2.Φ ↔ ϕ x ∈ Rlong.Φ := by
        change x ∈ rootSystemA2.Φ ↔ ϕ x ∈ {α ∈ rootSystemG2.Φ | ⟪α, α⟫ = 3}
        rw [← himg]
        exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, hy, hyx⟩ => ϕ.injective hyx ▸ hy⟩
      rw [hx, hpart]; rfl
    apply hA2_irr.2 A' B' hA' hB' hpart'
    intro a ha b hb
    have h0 := horth (ϕ a) ha (ϕ b) hb
    rw [hinner] at h0; linarith
  have htype : Rlong.dynkinType hirr = TauCeti.DynkinType.A 2 :=
    ((Rlong.nonempty_iso_iff_dynkinType_eq rootSystemA2 hirr hA2_irr).mp ⟨iso.symm⟩).trans hA2_type
  exact ⟨Rlong, hirr, rfl, ⟨iso⟩, htype⟩

end Exercise12_4

/-! ## Exercise 12.5: Norm Characterization of `C_ℓ` (p. 67) -/

section Exercise12_5

/-- **Exercise 12.5 (Humphreys §12, p. 67)**:
In constructing `C_ℓ`, characterizing `Φ` as `{v ∈ I | ⟪v, v⟫ ∈ {2, 4}}` (where `I = ℤ^ℓ`)
is correct **if and only if** `ℓ ≤ 3`. For `ℓ ≥ 4`, the vector `ε₀ + ε₁ + ε₂ + ε₃ ∈ I` has
squared length `4` but is not a root of `C_ℓ`. -/
theorem exercise_12_5 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ((rootSystemC ℓ).Φ = {v : EuclideanSpace ℝ (Fin ℓ) |
      (∀ i : Fin ℓ, ∃ k : ℤ, v i = k) ∧ (⟪v, v⟫ = 2 ∨ ⟪v, v⟫ = 4)} ↔ ℓ ≤ 3) ∧
    (∀ (h4 : 4 ≤ ℓ),
      let w : EuclideanSpace ℝ (Fin ℓ) :=
        stdVec ℓ ⟨0, by omega⟩ + stdVec ℓ ⟨1, by omega⟩ +
        stdVec ℓ ⟨2, by omega⟩ + stdVec ℓ ⟨3, by omega⟩
      (∀ i : Fin ℓ, ∃ k : ℤ, w i = k) ∧ ⟪w, w⟫ = 4 ∧ w ∉ (rootSystemC ℓ).Φ) := by
  -- Clean exact characterization of `(rootSystemC ℓ).Φ` via `intLatticeVec`:
  -- `v ∈ Φ(C_ℓ) ↔ ∃ z : Fin ℓ → ℤ, v = intLatticeVec z ∧ (⟪v, v⟫ = 2 ∨ (⟪v, v⟫ = 4 ∧ ∀ i, Even (z i)))`!
  have hmemC : ∀ v : EuclideanSpace ℝ (Fin ℓ), v ∈ (rootSystemC ℓ).Φ ↔
      ∃ z : Fin ℓ → ℤ, v = intLatticeVec z ∧ (⟪v, v⟫ = 2 ∨ (⟪v, v⟫ = 4 ∧ ∀ i, Even (z i))) := by
    intro v
    constructor
    · rintro ⟨y, ⟨⟨u, rfl⟩, h1 | h2⟩, rfl⟩
      · refine ⟨fun i => 2 * u i, ?_, Or.inr ⟨?_, fun i => ⟨u i, by ring⟩⟩⟩
        · rw [corootVec, h1, div_one]; ext k; simp [intLatticeVec]
        · rw [corootVec, h1, div_one, real_inner_smul_left, real_inner_smul_right, h1]; norm_num
      · refine ⟨u, ?_, Or.inl ?_⟩
        · rw [corootVec, h2, div_self (by norm_num), one_smul]
        · rw [corootVec, h2, div_self (by norm_num), one_smul]; exact h2
    · rintro ⟨z, rfl, h2 | ⟨h4, heven⟩⟩
      · refine ⟨intLatticeVec z, ⟨⟨z, rfl⟩, Or.inr h2⟩, ?_⟩
        rw [corootVec, h2, div_self (by norm_num), one_smul]
      · choose u hu using heven
        have hzu : intLatticeVec z = (2 : ℝ) • intLatticeVec u := by
          ext k; simp only [intLatticeVec, PiLp.smul_apply, smul_eq_mul, hu k]; push_cast; ring
        have hu1 : ⟪intLatticeVec u, intLatticeVec u⟫ = 1 := by
          rw [hzu, real_inner_smul_left, real_inner_smul_right] at h4; linarith
        refine ⟨intLatticeVec u, ⟨⟨u, rfl⟩, Or.inl hu1⟩, ?_⟩
        rw [corootVec, hu1, div_one, hzu]
  -- Counterexample for `ℓ ≥ 4`:
  have hcounter : ∀ (h4 : 4 ≤ ℓ),
      let w : EuclideanSpace ℝ (Fin ℓ) :=
        stdVec ℓ ⟨0, by omega⟩ + stdVec ℓ ⟨1, by omega⟩ +
        stdVec ℓ ⟨2, by omega⟩ + stdVec ℓ ⟨3, by omega⟩
      (∀ i : Fin ℓ, ∃ k : ℤ, w i = k) ∧ ⟪w, w⟫ = 4 ∧ w ∉ (rootSystemC ℓ).Φ := by
    intro h4 w
    have hw_coord : ∀ i : Fin ℓ, w i = if i.1 < 4 then 1 else 0 := by
      intro i
      simp only [w, PiLp.add_apply, stdVec_apply, Fin.ext_iff]
      by_cases h0 : i.1 = 0
      · simp [h0]
      · by_cases h1 : i.1 = 1
        · simp [h1]
        · by_cases h2 : i.1 = 2
          · simp [h2]
          · by_cases h3 : i.1 = 3
            · simp [h3]
            · have : ¬ (i.1 < 4) := by omega
              simp [h0, h1, h2, h3, this]
    have hw_norm : ⟪w, w⟫ = 4 := by
      rw [PiLp.inner_apply]
      have hsum : ∑ i : Fin ℓ, inner ℝ (w i) (w i) =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin ℓ => i.1 < 4), (1 : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin ℓ => i.1 < 4)]
        have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ => ¬ i.1 < 4), inner ℝ (w i) (w i) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have hnot : ¬ i.1 < 4 := (Finset.mem_filter.mp hi).2
            rw [hw_coord, if_neg hnot]; simp
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun i hi => by
          have hlt : i.1 < 4 := (Finset.mem_filter.mp hi).2
          rw [hw_coord, if_pos hlt]; simp
      rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (Finset.univ.filter (fun i : Fin ℓ => i.1 < 4)).card = 4 := by
        have heq : Finset.univ.filter (fun i : Fin ℓ => i.1 < 4) =
            {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]; omega
        rw [heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [Fin.ext_iff]
      rw [hcard]; norm_num
    refine ⟨fun i => by rw [hw_coord]; split_ifs; exact ⟨1, by simp⟩; exact ⟨0, by simp⟩, hw_norm, ?_⟩
    rw [hmemC]
    rintro ⟨z, hz, h2 | ⟨_, heven⟩⟩
    · linarith
    · have hz0 : (z ⟨0, by omega⟩ : ℝ) = 1 := by
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin ℓ) => v ⟨0, by omega⟩) hz
        rw [hw_coord] at h1; simpa [intLatticeVec] using h1.symm
      have hz0' : z ⟨0, by omega⟩ = 1 := by exact_mod_cast hz0
      rcases heven ⟨0, by omega⟩ with ⟨m, hm⟩
      omega
  refine ⟨⟨fun heq => ?_, fun hle3 => ?_⟩, hcounter⟩
  · by_contra hgt
    have h4 : 4 ≤ ℓ := by omega
    obtain ⟨hint, hnorm, hnotmem⟩ := hcounter h4
    exact hnotmem (by rw [heq]; exact ⟨hint, Or.inr hnorm⟩)
  · ext v
    simp only [Set.mem_ofPred_eq, hmemC]
    constructor
    · rintro ⟨z, rfl, h2 | ⟨h4, _⟩⟩
      · exact ⟨fun i => ⟨z i, rfl⟩, Or.inl h2⟩
      · exact ⟨fun i => ⟨z i, rfl⟩, Or.inr h4⟩
    · rintro ⟨hint, h2 | h4⟩
      · choose z hz using hint
        exact ⟨z, by ext i; exact hz i, Or.inl h2⟩
      · choose z hz using hint
        have hvz : v = intLatticeVec z := by ext i; exact hz i
        refine ⟨z, hvz, Or.inr ⟨h4, fun i => ?_⟩⟩
        -- For `ℓ ≤ 3` and `∑ (z k)² = 4`, EVERY `z i` MUST be even!
        have hsum4 : ∑ k : Fin ℓ, z k ^ 2 = 4 := by
          rw [hvz, inner_intLatticeVec_self] at h4; exact_mod_cast h4
        by_contra hodd
        -- Every odd integer `a` has `a^2 % 4 = 1`, while even has `a^2 % 4 = 0`,
        -- so if `z i` is odd, `∑_{k : Fin ℓ} (z k ^ 2 % 4)` is divisible by 4, ≥ 1, and ≤ ℓ ≤ 3!
        have hmod4 : ∀ a : ℤ, a ^ 2 % 4 = if Even a then 0 else 1 := fun a => by
          by_cases he : Even a
          · simp only [he, ↓reduceIte]
            rcases he with ⟨m, rfl⟩
            have : (m + m) ^ 2 = 4 * (m * m) := by ring
            rw [this]; omega
          · simp only [he, ↓reduceIte]
            have hmod2 : a % 2 = 1 := by
              have hne : a % 2 ≠ 0 := fun h => he ⟨a / 2, by omega⟩
              omega
            have hdiv : a = 2 * (a / 2) + 1 := by omega
            have hsq : a ^ 2 = 4 * ((a / 2) * (a / 2) + a / 2) + 1 := by
              calc a ^ 2 = (2 * (a / 2) + 1) ^ 2 := by rw [← hdiv]
                _ = 4 * ((a / 2) * (a / 2) + a / 2) + 1 := by ring
            rw [hsq]; omega
        have hsum_mod : (∑ k : Fin ℓ, z k ^ 2 % 4) % 4 = 0 := by
          have : (∑ k : Fin ℓ, z k ^ 2) % 4 = (∑ k : Fin ℓ, z k ^ 2 % 4) % 4 := by
            rw [Finset.sum_int_mod]
          rw [← this, hsum4]; decide
        have hle_sum : ∑ k : Fin ℓ, z k ^ 2 % 4 ≤ (ℓ : ℤ) := by
          calc ∑ k : Fin ℓ, z k ^ 2 % 4
              ≤ ∑ _k : Fin ℓ, (1 : ℤ) := Finset.sum_le_sum fun k _ => by rw [hmod4]; split_ifs <;> omega
            _ = (ℓ : ℤ) := by simp
        have hge_one : 1 ≤ ∑ k : Fin ℓ, z k ^ 2 % 4 := by
          have hmem : i ∈ Finset.univ := Finset.mem_univ i
          calc (1 : ℤ) = z i ^ 2 % 4 := by rw [hmod4]; simp [hodd]
            _ ≤ ∑ k : Fin ℓ, z k ^ 2 % 4 :=
              Finset.single_le_sum (f := fun k : Fin ℓ => z k ^ 2 % 4)
                (fun k _ => by rw [hmod4]; split_ifs <;> omega) hmem
        omega

end Exercise12_5

/-! ## Exercise 12.6: `-1 ∈ Aut Φ` and When `-1 ∈ W` (p. 67) -/

section Exercise12_6

/-- `-1 ∉ W(A_ℓ)` for `ℓ ≥ 2` (proved via weight-lattice invariance on `λ₁`). -/
lemma neg_one_notMem_weylGroup_A {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    negEquiv (subspaceA ℓ) ∉ (rootSystemA ℓ).weylGroup := by
  intro hmem
  let uVec : EuclideanSpace ℝ (Fin (ℓ + 1)) := WithLp.toLp 2 fun k : Fin (ℓ + 1) =>
    if k.1 = 0 then (ℓ : ℝ) / ((ℓ : ℝ) + 1) else -1 / ((ℓ : ℝ) + 1)
  have hu_mem : uVec ∈ subspaceA ℓ := by
    rw [mem_subspaceA_iff, Fin.sum_univ_succ]
    simp only [uVec, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpos : (ℓ : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hpos]; ring
  let u : subspaceA ℓ := ⟨uVec, hu_mem⟩
  have hu_int : ∀ α ∈ (rootSystemA ℓ).Φ, ∃ k : ℤ, cartanBracket u α = k := by
    rintro _ ⟨i, j, hij, rfl⟩
    have hnorm : ⟪rootVecA ℓ i j, rootVecA ℓ i j⟫ = 2 := by
      change ⟪stdVec (ℓ + 1) i - stdVec (ℓ + 1) j, stdVec (ℓ + 1) i - stdVec (ℓ + 1) j⟫ = 2
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec]
      simp [hij, hij.symm]; norm_num
    rw [cartanBracket, hnorm]
    have hval : ⟪u, rootVecA ℓ i j⟫ = uVec i - uVec j := by
      change ⟪uVec, stdVec (ℓ + 1) i - stdVec (ℓ + 1) j⟫ = _
      rw [inner_sub_right, inner_stdVec_right, inner_stdVec_right]
    rw [hval]
    have hpos : (ℓ : ℝ) + 1 ≠ 0 := by positivity
    by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
    · exact absurd (Fin.ext (hi0.trans hj0.symm)) hij
    · refine ⟨1, ?_⟩; simp only [uVec, hi0, hj0, ↓reduceIte]; field_simp [hpos]; ring
    · refine ⟨-1, ?_⟩; simp only [uVec, hi0, hj0, ↓reduceIte]; field_simp [hpos]; ring
    · refine ⟨0, ?_⟩; simp only [uVec, hi0, hj0, ↓reduceIte]; ring
  have hsub := (rootSystemA ℓ).weylGroup_sub_mem_rootLattice hu_int ⟨negEquiv (subspaceA ℓ), hmem⟩
  have hint0 : ∀ x ∈ AddSubgroup.closure (rootSystemA ℓ).Φ, ∃ m : ℤ, x.1 (0 : Fin (ℓ + 1)) = m := by
    intro x hx
    refine AddSubgroup.closure_induction ?_ ⟨0, by simp⟩
      (fun a b _ _ ⟨ma, hma⟩ ⟨mb, hmb⟩ => ⟨ma + mb, by simp [hma, hmb]⟩)
      (fun a _ ⟨ma, hma⟩ => ⟨-ma, by simp [hma]⟩) hx
    rintro _ ⟨i, j, _, rfl⟩
    change ∃ m : ℤ, stdVec (ℓ + 1) i (0 : Fin (ℓ + 1)) - stdVec (ℓ + 1) j (0 : Fin (ℓ + 1)) = m
    simp only [stdVec_apply]
    split_ifs
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  obtain ⟨m, hm⟩ := hint0 _ hsub
  have hcalc : (negEquiv (subspaceA ℓ) u - u).1 (0 : Fin (ℓ + 1)) =
      -2 * (ℓ : ℝ) / ((ℓ : ℝ) + 1) := by
    change -(uVec (0 : Fin (ℓ + 1))) - uVec (0 : Fin (ℓ + 1)) = _
    simp only [uVec, Fin.val_zero, ↓reduceIte]; ring
  rw [hcalc] at hm
  have hpos : (ℓ : ℝ) + 1 ≠ 0 := by positivity
  have hmR : (m : ℝ) * ((ℓ : ℝ) + 1) = -2 * (ℓ : ℝ) := by
    have := (div_eq_iff hpos).mp hm; linarith
  have hmZ : m * ((ℓ : ℤ) + 1) = -2 * (ℓ : ℤ) := by exact_mod_cast hmR
  have hdvd : ((ℓ : ℤ) + 1) ∣ 2 := ⟨m + 2, by linarith⟩
  have hle : (ℓ : ℤ) + 1 ≤ 2 := Int.le_of_dvd (by norm_num) hdvd
  omega

/-- `-1 ∈ W(D_ℓ) ↔ Even ℓ` (`ℓ ≥ 4`). -/
lemma neg_one_mem_weylGroup_D_iff {ℓ : ℕ} (hℓ : 4 ≤ ℓ) :
    negEquiv (EuclideanSpace ℝ (Fin ℓ)) ∈ (rootSystemD ℓ (by omega)).weylGroup ↔ Even ℓ := by
  constructor
  · intro hmem
    let u : EuclideanSpace ℝ (Fin ℓ) := WithLp.toLp 2 fun _ => (1 / 2 : ℝ)
    have hu_int : ∀ α ∈ (rootSystemD ℓ (by omega)).Φ, ∃ k : ℤ, cartanBracket u α = k := by
      rintro _ ⟨⟨z, rfl⟩, hnorm⟩
      rw [cartanBracket, hnorm]
      have hinner : ⟪u, intLatticeVec z⟫ = (∑ i : Fin ℓ, (z i : ℝ)) / 2 := by
        rw [PiLp.inner_apply, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [u, intLatticeVec, RCLike.inner_apply, conj_trivial]; ring
      rw [hinner]
      -- Since `∑ z i ^ 2 = 2`, `∑ z i` is EVEN (because `a^2 % 2 = a % 2`)!
      have hsq2 : ∑ i : Fin ℓ, z i ^ 2 = 2 := by
        rw [inner_intLatticeVec_self] at hnorm; exact_mod_cast hnorm
      have heven_sum : Even (∑ i : Fin ℓ, z i) := by
        have hmod : (∑ i : Fin ℓ, z i) % 2 = (∑ i : Fin ℓ, z i ^ 2) % 2 := by
          rw [Finset.sum_int_mod (f := fun i => z i), Finset.sum_int_mod (f := fun i => z i ^ 2)]
          congr 1; refine Finset.sum_congr rfl fun i _ => ?_
          rw [sq, Int.mul_emod]
          have : z i % 2 = 0 ∨ z i % 2 = 1 := by omega
          rcases this with h | h <;> simp [h]
        rw [hsq2] at hmod
        exact ⟨(∑ i : Fin ℓ, z i) / 2, by omega⟩
      rcases heven_sum with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have hsumR : ∑ i : Fin ℓ, (z i : ℝ) = 2 * (m : ℝ) := by
        have : ∑ i : Fin ℓ, z i = 2 * m := by omega
        exact_mod_cast this
      rw [hsumR]; ring
    have hsub := (rootSystemD ℓ (by omega)).weylGroup_sub_mem_rootLattice hu_int ⟨negEquiv _, hmem⟩
    have heven_sum : ∀ x ∈ AddSubgroup.closure (rootSystemD ℓ (by omega)).Φ,
        ∃ m : ℤ, ∑ k : Fin ℓ, x k = (2 * m : ℤ) := by
      intro x hx
      refine AddSubgroup.closure_induction ?_ ⟨0, by simp⟩
        (fun a b _ _ ⟨ma, hma⟩ ⟨mb, hmb⟩ => ⟨ma + mb, by
          simp only [PiLp.add_apply, Finset.sum_add_distrib, hma, hmb]; push_cast; ring⟩)
        (fun a _ ⟨ma, hma⟩ => ⟨-ma, by
          simp only [PiLp.neg_apply, Finset.sum_neg_distrib, hma]; push_cast; ring⟩) hx
      rintro _ ⟨⟨z, rfl⟩, hnorm⟩
      have hsq2 : ∑ i : Fin ℓ, z i ^ 2 = 2 := by
        rw [inner_intLatticeVec_self] at hnorm; exact_mod_cast hnorm
      have hmod : (∑ i : Fin ℓ, z i) % 2 = 0 := by
        have : (∑ i : Fin ℓ, z i) % 2 = (∑ i : Fin ℓ, z i ^ 2) % 2 := by
          rw [Finset.sum_int_mod (f := fun i => z i), Finset.sum_int_mod (f := fun i => z i ^ 2)]
          congr 1; refine Finset.sum_congr rfl fun i _ => ?_
          rw [sq, Int.mul_emod]
          have : z i % 2 = 0 ∨ z i % 2 = 1 := by omega
          rcases this with h | h <;> simp [h]
        rw [this, hsq2]; decide
      refine ⟨(∑ i : Fin ℓ, z i) / 2, ?_⟩
      have hdiv : ∑ i : Fin ℓ, z i = 2 * ((∑ i : Fin ℓ, z i) / 2) := by omega
      have hR : ∑ k : Fin ℓ, (intLatticeVec z) k = ((∑ k : Fin ℓ, z k : ℤ) : ℝ) := by
        simp [intLatticeVec]
      rw [hR]; exact_mod_cast hdiv
    obtain ⟨m, hm⟩ := heven_sum _ hsub
    have hcalc : ∑ k : Fin ℓ, (negEquiv (EuclideanSpace ℝ (Fin ℓ)) u - u) k = -(ℓ : ℝ) := by
      have hterm : ∀ k : Fin ℓ, (negEquiv (EuclideanSpace ℝ (Fin ℓ)) u - u) k = -1 := fun k => by
        change -(u k) - u k = -1; simp only [u]; norm_num
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg_one]
    rw [hcalc] at hm
    have hmZ : -(ℓ : ℤ) = 2 * m := by exact_mod_cast hm
    exact ⟨(-m).toNat, by omega⟩
  · rintro ⟨k, hk⟩
    have hpair_flip : ∀ {i j : Fin ℓ}, i ≠ j →
        ∃ g ∈ (rootSystemD ℓ (by omega)).weylGroup,
          ∀ (x : EuclideanSpace ℝ (Fin ℓ)) (t : Fin ℓ),
            g x t = if t = i ∨ t = j then -x t else x t := by
      intro i j hij
      let α₁ := stdVec ℓ i - stdVec ℓ j
      let α₂ := stdVec ℓ i + stdVec ℓ j
      have hn1 : ⟪α₁, α₁⟫ = 2 := by
        simp only [α₁, inner_sub_left, inner_sub_right, inner_stdVec, hij, hij.symm, ↓reduceIte]; norm_num
      have hn2 : ⟪α₂, α₂⟫ = 2 := by
        simp only [α₂, inner_add_left, inner_add_right, inner_stdVec, hij, hij.symm, ↓reduceIte]; norm_num
      have hα₁ : α₁ ∈ (rootSystemD ℓ (by omega)).Φ :=
        ⟨⟨fun t => (if t = i then 1 else 0) + (if t = j then -1 else 0), by
          rw [intLatticeVec_pair]; simp [α₁, sub_eq_add_neg]⟩, hn1⟩
      have hα₂ : α₂ ∈ (rootSystemD ℓ (by omega)).Φ :=
        ⟨⟨fun t => (if t = i then 1 else 0) + (if t = j then 1 else 0), by
          rw [intLatticeVec_pair]; simp [α₂]⟩, hn2⟩
      refine ⟨reflectionEquiv α₁ * reflectionEquiv α₂,
        (rootSystemD ℓ (by omega)).weylGroup.mul_mem
          ((rootSystemD ℓ (by omega)).reflectionEquiv_mem_weylGroup hα₁)
          ((rootSystemD ℓ (by omega)).reflectionEquiv_mem_weylGroup hα₂), ?_⟩
      intro x t
      have horth : ⟪α₂, α₁⟫ = 0 := by
        simp only [α₁, α₂, inner_add_left, inner_sub_right, inner_stdVec, hij, hij.symm, ↓reduceIte]; norm_num
      change reflection α₁ (reflection α₂ x) t = _
      have h2x : reflection α₂ x = x - (x i + x j) • α₂ := by
        rw [reflection_apply, cartanBracket, hn2, inner_add_right, inner_stdVec_right, inner_stdVec_right]
        congr 1; ring
      have h12 : reflection α₁ (reflection α₂ x) = (x - (x i + x j) • α₂) - (x i - x j) • α₁ := by
        rw [h2x, reflection_apply, cartanBracket, hn1, inner_sub_left, real_inner_smul_left,
          horth, mul_zero, sub_zero, inner_sub_right, inner_stdVec_right, inner_stdVec_right]
        congr 1; ring
      rw [h12]
      simp only [α₁, α₂, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, stdVec_apply]
      by_cases hti : t = i
      · subst hti; simp [hij]; ring
      · by_cases htj : t = j
        · subst htj; simp [hij.symm]; ring
        · simp [hti, htj, Ne.symm hti, Ne.symm htj]
    have hind : ∀ m : ℕ, m ≤ k →
        ∃ g ∈ (rootSystemD ℓ (by omega)).weylGroup,
          ∀ (x : EuclideanSpace ℝ (Fin ℓ)) (t : Fin ℓ),
            g x t = if t.1 < 2 * m then -x t else x t := by
      intro m
      induction m with
      | zero => intro _; exact ⟨1, Subgroup.one_mem _, fun x t => by simp⟩
      | succ m ih =>
        intro hm
        obtain ⟨g₁, hg₁, hg₁_eq⟩ := ih (by omega)
        let i : Fin ℓ := ⟨2 * m, by omega⟩
        let j : Fin ℓ := ⟨2 * m + 1, by omega⟩
        have hij : i ≠ j := fun h => by have := congrArg Fin.val h; dsimp [i, j] at this; omega
        obtain ⟨g₂, hg₂, hg₂_eq⟩ := hpair_flip hij
        refine ⟨g₂ * g₁, (rootSystemD ℓ (by omega)).weylGroup.mul_mem hg₂ hg₁, fun x t => ?_⟩
        change g₂ (g₁ x) t = _
        rw [hg₂_eq, hg₁_eq]
        by_cases hlt : t.1 < 2 * m
        · have hne1 : t ≠ i := fun h => by rw [h] at hlt; dsimp [i] at hlt; omega
          have hne2 : t ≠ j := fun h => by rw [h] at hlt; dsimp [j] at hlt; omega
          have hlt' : t.1 < 2 * (m + 1) := by omega
          simp [hlt, hlt', hne1, hne2]
        · by_cases hlt' : t.1 < 2 * (m + 1)
          · have hor : t = i ∨ t = j := by
              rcases (by omega : t.1 = 2 * m ∨ t.1 = 2 * m + 1) with h | h
              · exact Or.inl (Fin.ext h)
              · exact Or.inr (Fin.ext h)
            simp [hlt, hlt', hor]
          · have hne1 : t ≠ i := fun h => by rw [h] at hlt'; dsimp [i] at hlt'; omega
            have hne2 : t ≠ j := fun h => by rw [h] at hlt'; dsimp [j] at hlt'; omega
            simp [hlt, hlt', hne1, hne2]
    obtain ⟨g, hg, hg_eq⟩ := hind k le_rfl
    have hge : g = negEquiv (EuclideanSpace ℝ (Fin ℓ)) := by
      apply LinearEquiv.ext; intro x; ext t
      rw [hg_eq x t, if_pos (by have := t.2; omega)]; rfl
    rwa [← hge]

/-- `-1 ∉ W(E₆)` (proved via weight-lattice invariance on `v = (2/3)(ε₇ - ε₆ - ε₅) ∈ subspaceE6`). -/
lemma neg_one_notMem_weylGroup_E6 :
    negEquiv subspaceE6 ∉ rootSystemE6.weylGroup := by
  intro hmem
  let vVec : EuclideanSpace ℝ (Fin 8) :=
    (2 / 3 : ℝ) • (stdVec 8 7 - stdVec 8 6 - stdVec 8 5)
  have hv_sub : vVec ∈ subspaceE6 := (mem_subspaceE6_iff _).mpr (by
    simp only [vVec, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, stdVec_apply]; norm_num)
  let v : subspaceE6 := ⟨vVec, hv_sub⟩
  have hv_base : ∀ i : Fin 6, ∃ k : ℤ, cartanBracket v (simpleRootE6 i) = k := by
    intro i
    have hnorm : ⟪simpleRootE6 i, simpleRootE6 i⟫ = 2 := by
      change ⟪simpleRootE8 ⟨i.1, by omega⟩, simpleRootE8 ⟨i.1, by omega⟩⟫ = 2
      rw [simpleRootE8, inner_halfIntVec_self]
      fin_cases i <;> (simp [TauCeti.DynkinType.e8DoubledSimpleRoot, Fin.sum_univ_eight]; norm_num)
    rw [cartanBracket, hnorm]
    have hval : ⟪v, simpleRootE6 i⟫ = if i = 0 then 1 else 0 := by
      change ⟪vVec, simpleRootE8 ⟨i.1, by omega⟩⟫ = _
      rw [simpleRootE8]
      simp only [vVec, real_inner_smul_left, inner_sub_left, inner_stdVec_left, halfIntVec]
      fin_cases i <;> simp [TauCeti.DynkinType.e8DoubledSimpleRoot] <;> norm_num
    rw [hval]
    split_ifs
    · exact ⟨1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  have hsub : (negEquiv subspaceE6 v - v) ∈ AddSubgroup.closure baseE6 := by
    have hcl : ∀ g ∈ rootSystemE6.weylGroup, g v - v ∈ AddSubgroup.closure baseE6 := by
      intro g hg
      rw [(rootSystemE6.theorem_10_3 rootSystemE6_isBase).2.2.2.1] at hg
      have hroot_eq : AddSubgroup.closure baseE6 = AddSubgroup.closure rootSystemE6.Φ := by
        apply le_antisymm
        · exact AddSubgroup.closure_mono rootSystemE6_isBase.1
        · rw [AddSubgroup.closure_le]
          intro β hβ
          rcases rootSystemE6_isBase.2.2.2 β hβ with h | h
          · exact AddSubmonoid.closure_induction (fun x hx => AddSubgroup.subset_closure hx)
              (AddSubgroup.zero_mem _) (fun _ _ _ _ hx hy => AddSubgroup.add_mem _ hx hy) h
          · have hneg : -β ∈ AddSubgroup.closure baseE6 :=
              AddSubmonoid.closure_induction (motive := fun x _ => x ∈ AddSubgroup.closure baseE6)
                (fun x hx => AddSubgroup.subset_closure hx)
                (AddSubgroup.zero_mem _) (fun _ _ _ _ hx hy => AddSubgroup.add_mem _ hx hy) h
            simpa using AddSubgroup.neg_mem _ hneg
      have hmaps : ∀ a ∈ rootSystemE6.weylGroup, ∀ x ∈ AddSubgroup.closure baseE6,
          a x ∈ AddSubgroup.closure baseE6 := by
        intro a ha x hx
        rw [hroot_eq] at hx ⊢
        exact AddSubgroup.closure_induction
          (fun α hα => AddSubgroup.subset_closure (rootSystemE6.weylGroup_mapsTo ha α hα))
          (by rw [map_zero]; exact AddSubgroup.zero_mem _)
          (fun _ _ _ _ h1 h2 => by rw [map_add]; exact AddSubgroup.add_mem _ h1 h2)
          (fun _ _ h1 => by rw [map_neg]; exact AddSubgroup.neg_mem _ h1) hx
      induction hg using Subgroup.closure_induction with
      | mem s hs =>
        rcases hs with ⟨α, hα, rfl⟩
        rcases hα with ⟨i, hi_mem, hi⟩
        have hαeq : α = simpleRootE6 i := Subtype.ext hi.symm
        subst hαeq
        obtain ⟨k, hk⟩ := hv_base i
        have heq : reflectionEquiv (simpleRootE6 i) v - v = (-k) • simpleRootE6 i := by
          rw [reflectionEquiv_apply, reflection_apply, hk, ← Int.cast_smul_eq_zsmul ℝ]
          push_cast; module
        rw [heq]
        have hmem_base : simpleRootE6 i ∈ baseE6 := ⟨i, hi_mem, hi⟩
        exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure hmem_base) (-k)
      | one => simp
      | mul a b ha hb iha ihb =>
        have haW : a ∈ rootSystemE6.weylGroup := by
          rw [(rootSystemE6.theorem_10_3 rootSystemE6_isBase).2.2.2.1]; exact ha
        have hdecomp : (a * b) v - v = a (b v - v) + (a v - v) := by
          change a (b v) - v = _; rw [map_sub]; abel
        rw [hdecomp]
        exact AddSubgroup.add_mem _ (hmaps a haW _ ihb) iha
      | inv a ha iha =>
        have haW : a ∈ rootSystemE6.weylGroup := by
          rw [(rootSystemE6.theorem_10_3 rootSystemE6_isBase).2.2.2.1]; exact ha
        have hdecomp : a⁻¹ v - v = -(a⁻¹ (a v - v)) := by
          rw [map_sub]; have : a⁻¹ (a v) = v := a.symm_apply_apply v; rw [this]; abel
        rw [hdecomp]
        exact AddSubgroup.neg_mem _ (hmaps a⁻¹ (rootSystemE6.weylGroup.inv_mem haW) _ iha)
    exact hcl _ hmem
  have hhalf_int : ∀ x ∈ AddSubgroup.closure baseE6, ∃ m : ℤ, 2 * x.1 7 = m := by
    intro x hx
    refine AddSubgroup.closure_induction ?_ ⟨0, by simp⟩
      (fun a b _ _ ⟨ma, hma⟩ ⟨mb, hmb⟩ => ⟨ma + mb, by
        simp only [AddSubmonoid.coe_add, Submodule.coe_add, PiLp.add_apply]; push_cast; linarith⟩)
      (fun a _ ⟨ma, hma⟩ => ⟨-ma, by
        simp only [NegMemClass.coe_neg, PiLp.neg_apply]; push_cast; linarith⟩) hx
    rintro α ⟨i, _, hi⟩
    have hα : α = simpleRootE6 i := Subtype.ext hi.symm
    rw [hα]
    change ∃ m : ℤ, 2 * (simpleRootE8 ⟨i.1, by omega⟩) 7 = m
    fin_cases i <;> [exact ⟨1, by simp [simpleRootE8, halfIntVec, TauCeti.DynkinType.e8DoubledSimpleRoot]⟩;
      exact ⟨0, by simp [simpleRootE8, halfIntVec, TauCeti.DynkinType.e8DoubledSimpleRoot]⟩;
      exact ⟨0, by simp [simpleRootE8, halfIntVec, TauCeti.DynkinType.e8DoubledSimpleRoot]⟩;
      exact ⟨0, by simp [simpleRootE8, halfIntVec, TauCeti.DynkinType.e8DoubledSimpleRoot]⟩;
      exact ⟨0, by simp [simpleRootE8, halfIntVec, TauCeti.DynkinType.e8DoubledSimpleRoot]⟩;
      exact ⟨0, by simp [simpleRootE8, halfIntVec, TauCeti.DynkinType.e8DoubledSimpleRoot]⟩]
  obtain ⟨m, hm⟩ := hhalf_int _ hsub
  have hcalc : 2 * (negEquiv subspaceE6 v - v).1 7 = -(8 / 3 : ℝ) := by
    change 2 * (-(vVec 7) - vVec 7) = -(8 / 3 : ℝ)
    simp only [vVec, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, stdVec_apply]; norm_num
  rw [hcalc] at hm
  have hmZ : 3 * m = -8 := by
    have : 3 * (m : ℝ) = -8 := by linarith
    exact_mod_cast this
  omega

/-- **Exercise 12.6 (Humphreys §12, p. 67)**:
1. For every root system `R`, `α ↦ -α` (`negEquiv E`) lies in `R.autGroup`.
2. For every irreducible root system `R`, `negEquiv E ∈ R.weylGroup` if and only if
   `R.dynkinType hirr` is one of `A₁`, `B_ℓ`, `C_ℓ`, `D_ℓ` (`ℓ` even), `E₇`, `E₈`, `F₄`, or `G₂`. -/
theorem exercise_12_6 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : HumphreysRootSystem E) :
    (negEquiv E ∈ R.autGroup) ∧
    (∀ (hirr : R.IsIrreducible),
      negEquiv E ∈ R.weylGroup ↔
        match R.dynkinType hirr with
        | .A 1 => True
        | .A _ => False
        | .B _ => True
        | .C _ => True
        | .D ℓ => Even ℓ
        | .E6 => False
        | .E7 => True
        | .E8 => True
        | .F4 => True
        | .G2 => True) := by
  refine ⟨R.neg_one_mem_autGroup, fun hirr => ?_⟩
  obtain ⟨Δ, hΔ⟩ := R.theorem_10_1
  have hv := R.dynkinType_valid hirr
  have hbot : ∀ (hΓ : (R.dynkinType hirr).diagramSymmetry = ⊥), negEquiv E ∈ R.weylGroup := by
    intro hΓ
    obtain ⟨e⟩ := R.diagramAutGroup_equiv_dynkinSymmetry hirr hΔ
    have hΓ' : R.diagramAutGroup hΔ = ⊥ := by
      rw [Subgroup.eq_bot_iff_forall]
      intro g hg
      have h1 : e ⟨g, hg⟩ = 1 := Subtype.ext (by
        change (e ⟨g, hg⟩).1 = 1; rw [← Subgroup.mem_bot, ← hΓ]; exact (e ⟨g, hg⟩).2)
      exact congrArg Subtype.val (e.injective (h1.trans (map_one e).symm))
    exact R.neg_one_mem_weylGroup_of_diagramAutGroup_eq_bot hΔ hΓ'
  cases ht : R.dynkinType hirr with
  | A ℓ =>
    rw [ht] at hv
    dsimp only [TauCeti.DynkinType.Valid] at hv
    by_cases h1 : ℓ = 1
    · subst h1
      simp only [iff_true]
      exact hbot (by rw [ht]; exact diagramSymmetry_A_one)
    · cases ℓ with
      | zero => omega
      | succ k =>
        cases k with
        | zero => omega
        | succ k' =>
          simp only [iff_false]
          obtain ⟨ϕ⟩ := (R.nonempty_iso_iff_dynkinType_eq (rootSystemA (k' + 2)) hirr
            (rootSystemA_isIrreducible hv)).mpr (ht.trans (rootSystemA_dynkinType hv).symm)
          rw [R.neg_one_mem_weylGroup_of_iso ϕ]
          exact neg_one_notMem_weylGroup_A (by omega)
  | B ℓ =>
    rw [ht] at hv; dsimp only [TauCeti.DynkinType.Valid] at hv
    simp only [iff_true]
    exact hbot (by rw [ht]; exact diagramSymmetry_B_eq_bot hv)
  | C ℓ =>
    rw [ht] at hv; dsimp only [TauCeti.DynkinType.Valid] at hv
    simp only [iff_true]
    exact hbot (by rw [ht]; exact diagramSymmetry_C_eq_bot hv)
  | D ℓ =>
    rw [ht] at hv; dsimp only [TauCeti.DynkinType.Valid] at hv
    obtain ⟨ϕ⟩ := (R.nonempty_iso_iff_dynkinType_eq (rootSystemD ℓ (by omega)) hirr
      (rootSystemD_isIrreducible (by omega))).mpr (ht.trans (rootSystemD_dynkinType hv).symm)
    rw [R.neg_one_mem_weylGroup_of_iso ϕ]
    exact neg_one_mem_weylGroup_D_iff hv
  | E6 =>
    simp only [iff_false]
    obtain ⟨ϕ⟩ := (R.nonempty_iso_iff_dynkinType_eq rootSystemE6 hirr
      rootSystemE6_isIrreducible).mpr (ht.trans rootSystemE6_dynkinType.symm)
    rw [R.neg_one_mem_weylGroup_of_iso ϕ]
    exact neg_one_notMem_weylGroup_E6
  | E7 =>
    simp only [iff_true]
    exact hbot (by rw [ht]; exact diagramSymmetry_E7_eq_bot)
  | E8 =>
    simp only [iff_true]
    exact hbot (by rw [ht]; exact diagramSymmetry_E8_eq_bot)
  | F4 =>
    simp only [iff_true]
    exact hbot (by rw [ht]; exact diagramSymmetry_F4_eq_bot)
  | G2 =>
    simp only [iff_true]
    exact hbot (by rw [ht]; exact diagramSymmetry_G2_eq_bot)

end Exercise12_6

/-! ## Exercise 12.7: Description of `Aut Φ` for General (Reducible) `Φ` (p. 67) -/

namespace HumphreysRootSystem

section Exercise12_7

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (R : HumphreysRootSystem E)

/-- Every diagram automorphism `γ ∈ R.diagramAutGroup hΔ` restricts to a permutation of `Δ`. -/
def diagramAutCoxeterEquiv {Δ : Set E} (hΔ : R.IsBase Δ) (γ : R.diagramAutGroup hΔ) :
    Equiv.Perm Δ where
  toFun α := ⟨γ.1 α.1, by
    have h : γ.1 α.1 ∈ (γ.1 : E → E) '' Δ := ⟨α.1, α.2, rfl⟩
    rwa [γ.2.2] at h⟩
  invFun α := ⟨γ.1⁻¹ α.1, by
    have h : γ.1⁻¹ α.1 ∈ ((γ.1⁻¹ : E ≃ₗ[ℝ] E) : E → E) '' Δ := ⟨α.1, α.2, rfl⟩
    rwa [((R.diagramAutGroup hΔ).inv_mem γ.2).2] at h⟩
  left_inv α := Subtype.ext (γ.1.symm_apply_apply α.1)
  right_inv α := Subtype.ext (γ.1.apply_symm_apply α.1)

lemma diagramAutCoxeterEquiv_adj {Δ : Set E} (hΔ : R.IsBase Δ) (γ : R.diagramAutGroup hΔ)
    {α β : Δ} :
    (R.coxeterGraph hΔ).Adj (R.diagramAutCoxeterEquiv hΔ γ α) (R.diagramAutCoxeterEquiv hΔ γ β) ↔
      (R.coxeterGraph hΔ).Adj α β := by
  simp only [coxeterGraph, diagramAutCoxeterEquiv, Equiv.coe_fn_mk, ne_eq, Subtype.mk.injEq]
  have hinj : γ.1 α.1 ≠ γ.1 β.1 ↔ α ≠ β := by
    rw [not_iff_not]; exact ⟨fun h => Subtype.ext (γ.1.injective h), fun h => h ▸ rfl⟩
  have hbr := (R.lemma_9_2 γ.1 γ.2.1).2 β.1 (hΔ.1 β.2) α.1 (hΔ.1 α.2)
  have hβ' : γ.1 β.1 ≠ 0 := R.ne_zero (γ.2.1 β.1 (hΔ.1 β.2))
  have horth : ⟪γ.1 α.1, γ.1 β.1⟫ ≠ 0 ↔ ⟪α.1, β.1⟫ ≠ 0 := by
    rw [not_iff_not, ← cartanBracket_eq_zero_iff hβ',
      ← cartanBracket_eq_zero_iff (R.ne_zero (hΔ.1 β.2))]
    exact ⟨fun h => hbr ▸ h, fun h => hbr.symm ▸ h⟩
  exact and_congr hinj horth

/-- Induced permutation of connected components `C = (R.coxeterGraph hΔ).ConnectedComponent`
by a diagram automorphism `γ ∈ Γ`. -/
def componentPermHom {Δ : Set E} (hΔ : R.IsBase Δ) :
    R.diagramAutGroup hΔ →* Equiv.Perm (R.coxeterGraph hΔ).ConnectedComponent where
  toFun γ :=
    let f : (R.coxeterGraph hΔ) ≃g (R.coxeterGraph hΔ) :=
      { toEquiv := R.diagramAutCoxeterEquiv hΔ γ
        map_rel_iff' := R.diagramAutCoxeterEquiv_adj hΔ γ }
    { toFun := SimpleGraph.ConnectedComponent.map f.toHom
      invFun := SimpleGraph.ConnectedComponent.map f.symm.toHom
      left_inv := fun c => by
        refine c.ind fun α => ?_
        simp only [SimpleGraph.ConnectedComponent.map_mk]
        exact congrArg (R.coxeterGraph hΔ).connectedComponentMk (f.symm_apply_apply α)
      right_inv := fun c => by
        refine c.ind fun α => ?_
        simp only [SimpleGraph.ConnectedComponent.map_mk]
        exact congrArg (R.coxeterGraph hΔ).connectedComponentMk (f.apply_symm_apply α) }
  map_one' := Equiv.ext fun c => c.ind fun α => by
    simp only [Equiv.coe_fn_mk, Equiv.Perm.one_apply, SimpleGraph.ConnectedComponent.map_mk]
    rfl
  map_mul' γ₁ γ₂ := Equiv.ext fun c => c.ind fun α => by
    simp only [Equiv.coe_fn_mk, Equiv.Perm.mul_apply, SimpleGraph.ConnectedComponent.map_mk]
    rfl

lemma componentPermHom_maps_componentBase {Δ : Set E} (hΔ : R.IsBase Δ)
    (γ : R.diagramAutGroup hΔ) (c : (R.coxeterGraph hΔ).ConnectedComponent) :
    (γ.1 : E → E) '' R.componentBase hΔ c = R.componentBase hΔ (R.componentPermHom hΔ γ c) := by
  ext x
  simp only [Set.mem_image, componentBase]
  constructor
  · rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩
    refine ⟨R.diagramAutCoxeterEquiv hΔ γ α, ?_, rfl⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hα ⊢
    rw [← hα]
    dsimp only [componentPermHom, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk]
    rw [SimpleGraph.ConnectedComponent.map_mk]; rfl
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨(R.diagramAutCoxeterEquiv hΔ γ).symm β |>.1, ⟨_, ?_, rfl⟩, ?_⟩
    · rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hβ ⊢
      have h1 : R.componentPermHom hΔ γ ((R.coxeterGraph hΔ).connectedComponentMk
          ((R.diagramAutCoxeterEquiv hΔ γ).symm β)) = (R.coxeterGraph hΔ).connectedComponentMk β := by
        rw [show R.componentPermHom hΔ γ ((R.coxeterGraph hΔ).connectedComponentMk _) =
            (R.coxeterGraph hΔ).connectedComponentMk
              ((R.diagramAutCoxeterEquiv hΔ γ) ((R.diagramAutCoxeterEquiv hΔ γ).symm β)) from
            SimpleGraph.ConnectedComponent.map_mk _ _, Equiv.apply_symm_apply]
      exact (R.componentPermHom hΔ γ).injective (h1.trans hβ)
    · exact γ.1.apply_symm_apply β.1

lemma componentPermHom_maps_componentSubspace {Δ : Set E} (hΔ : R.IsBase Δ)
    (γ : R.diagramAutGroup hΔ) (c : (R.coxeterGraph hΔ).ConnectedComponent)
    {x : E} (hx : x ∈ R.componentSubspace hΔ c) :
    γ.1 x ∈ R.componentSubspace hΔ (R.componentPermHom hΔ γ c) := by
  unfold componentSubspace at hx ⊢
  rw [← R.componentPermHom_maps_componentBase hΔ γ c]
  have h1 : γ.1 x ∈ (Submodule.span ℝ (R.componentBase hΔ c)).map γ.1.toLinearMap := ⟨x, hx, rfl⟩
  rwa [Submodule.map_span] at h1

/-- **Exercise 12.7 (Humphreys §12, p. 67)**:
Complete structural description of `Aut Φ` for an arbitrary (possibly reducible) root system `Φ`
with base `Δ` and connected components `C = (R.coxeterGraph hΔ).ConnectedComponent`:
1. `Aut Φ ≃* W ⋊ Γ` (with `W ≃* Π c : C, W_c` from `Classification11`).
2. Every `γ ∈ Γ` permutes mutually isomorphic components:
   `∀ c : C, Nonempty (RootSystemIso (R.componentRootSystem hΔ c) (R.componentRootSystem hΔ (componentPermHom hΔ γ c)))`.
3. `componentPermHom hΔ` surjects onto the subgroup of all isomorphism-preserving permutations of `C`.
4. The kernel of `componentPermHom hΔ` (diagram automorphisms stabilizing each component) is
   canonically isomorphic to the direct product `Π c : C, Γ_c` of the component diagram automorphism groups. -/
theorem exercise_12_7 {Δ : Set E} (hΔ : R.IsBase Δ) :
    let C := (R.coxeterGraph hΔ).ConnectedComponent
    let baseC := fun c : C => (R.componentSubspace hΔ c).subtype ⁻¹' R.componentBase hΔ c
    let hbaseC := fun c : C => R.parabolicRootSystem_isBase hΔ (R.componentBase hΔ c) (R.componentBase_subset hΔ c)
    Nonempty (R.autGroup ≃* (R.weylGroup ⋊[R.diagramConjAction hΔ] R.diagramAutGroup hΔ)) ∧
    Nonempty (R.weylGroup ≃* ∀ c : C, (R.componentRootSystem hΔ c).weylGroup) ∧
    (∀ (γ : R.diagramAutGroup hΔ) (c : C),
      Nonempty (RootSystemIso (R.componentRootSystem hΔ c)
        (R.componentRootSystem hΔ (R.componentPermHom hΔ γ c)))) ∧
    (∀ π : Equiv.Perm C,
      (∀ c : C, Nonempty (RootSystemIso (R.componentRootSystem hΔ c) (R.componentRootSystem hΔ (π c)))) →
      ∃ γ : R.diagramAutGroup hΔ, R.componentPermHom hΔ γ = π) ∧
    Nonempty ((R.componentPermHom hΔ).ker ≃*
      ∀ c : C, (R.componentRootSystem hΔ c).diagramAutGroup (hbaseC c)) := by
  classical
  intro C baseC hbaseC
  have hprop := HumphreysRootSystem.proposition_11_3.{_, 0} R hΔ
  have hinternal := hprop.2.2.1
  have hΦ_union := hprop.2.2.2.1
  refine ⟨(R.autGroup_semidirect_weylGroup hΔ).2.2, exercise_11_4 R hΔ, ?_, ?_, ?_⟩
  · -- Part 2: `γ` restricts to a `RootSystemIso` from `R_c` to `R_{π c}`!
    intro γ c
    let eLin : R.componentSubspace hΔ c ≃ₗ[ℝ] R.componentSubspace hΔ (R.componentPermHom hΔ γ c) :=
      { toFun := fun x => ⟨γ.1 x.1, R.componentPermHom_maps_componentSubspace hΔ γ c x.2⟩
        invFun := fun y => ⟨γ.1⁻¹ y.1, by
          have h := R.componentPermHom_maps_componentSubspace hΔ γ⁻¹ (R.componentPermHom hΔ γ c) y.2
          rwa [map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h⟩
        map_add' := fun x y => Subtype.ext (γ.1.map_add x.1 y.1)
        map_smul' := fun r x => Subtype.ext (γ.1.map_smul r x.1)
        left_inv := fun x => Subtype.ext (γ.1.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (γ.1.apply_symm_apply y.1) }
    refine ⟨{
      toLinearEquiv := eLin
      image_roots := by
        ext ⟨y, hy⟩
        simp only [Set.mem_image]
        constructor
        · rintro ⟨⟨x, hx⟩, hxΦ, heq⟩
          have hyx : γ.1 x = y := congrArg Subtype.val heq
          exact ⟨hyx ▸ γ.2.1 x hxΦ.1, hy⟩
        · intro hyΦ
          have hxmem : γ.1⁻¹ y ∈ R.componentSubspace hΔ c := by
            have h := R.componentPermHom_maps_componentSubspace hΔ γ⁻¹ (R.componentPermHom hΔ γ c) hy
            rwa [map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h
          refine ⟨⟨γ.1⁻¹ y, hxmem⟩, ⟨R.autGroup.inv_mem γ.2.1 y hyΦ.1, hxmem⟩,
            Subtype.ext (γ.1.apply_symm_apply y)⟩
      map_cartanBracket := fun α hα β hβ => by
        rw [cartanBracket_subtype, cartanBracket_subtype]
        exact (R.lemma_9_2 γ.1 γ.2.1).2 α.1 hα.1 β.1 hβ.1 }⟩
  · -- Part 3: Surjectivity onto isomorphism-preserving permutations of `C`!
    intro π hiso
    have hex_base_iso : ∀ c : C, ∃ ψ : RootSystemIso (R.componentRootSystem hΔ c)
        (R.componentRootSystem hΔ (π c)),
        (ψ.toLinearEquiv : _ → _) '' baseC c = baseC (π c) := by
      intro c
      obtain ⟨ϕ⟩ := hiso c
      have hbase_img : (R.componentRootSystem hΔ (π c)).IsBase ((ϕ.toLinearEquiv : _ → _) '' baseC c) := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rintro _ ⟨α, hα, rfl⟩
          rw [← ϕ.image_roots]; exact ⟨α, (hbaseC c).1 hα, rfl⟩
        · have h1 := (hbaseC c).2.1.map' ϕ.toLinearEquiv.toLinearMap (LinearEquiv.ker ϕ.toLinearEquiv)
          let e : ((ϕ.toLinearEquiv : _ → _) '' baseC c) ≃ baseC c :=
            { toFun := fun y => ⟨ϕ.toLinearEquiv.symm y.1, by
                rcases y.2 with ⟨x, hx, hx'⟩; rw [← hx', ϕ.toLinearEquiv.symm_apply_apply]; exact hx⟩
              invFun := fun x => ⟨ϕ.toLinearEquiv x.1, ⟨x.1, x.2, rfl⟩⟩
              left_inv := fun y => Subtype.ext (ϕ.toLinearEquiv.apply_symm_apply y.1)
              right_inv := fun x => Subtype.ext (ϕ.toLinearEquiv.symm_apply_apply x.1) }
          have hcomp : (Subtype.val : ((ϕ.toLinearEquiv : _ → _) '' baseC c) → _) =
              (fun x : baseC c => ϕ.toLinearEquiv x.1) ∘ e := by
            funext y
            exact (ϕ.toLinearEquiv.apply_symm_apply y.1).symm
          change LinearIndependent ℝ (Subtype.val : ((ϕ.toLinearEquiv : _ → _) '' baseC c) → _)
          rw [hcomp]; exact h1.comp e e.injective
        · change Submodule.span ℝ (ϕ.toLinearEquiv.toLinearMap '' baseC c) = ⊤
          have hspan : Submodule.span ℝ (baseC c) = ⊤ := (hbaseC c).2.2.1
          rw [← Submodule.map_span, hspan, Submodule.map_top, LinearEquiv.range]
        · intro β hβ
          have hinv : ϕ.toLinearEquiv.symm β ∈ (R.componentRootSystem hΔ c).Φ := by
            rw [← ϕ.image_roots] at hβ; rcases hβ with ⟨x, hx, rfl⟩; simpa using hx
          have hmap_cl : ∀ v ∈ AddSubmonoid.closure (baseC c),
              ϕ.toLinearEquiv v ∈ AddSubmonoid.closure ((ϕ.toLinearEquiv : _ → _) '' baseC c) := fun v hv =>
            AddSubmonoid.closure_induction (fun x hx => AddSubmonoid.subset_closure ⟨x, hx, rfl⟩)
              (by rw [map_zero]; exact AddSubmonoid.zero_mem _)
              (fun _ _ _ _ hx hy => by rw [map_add]; exact AddSubmonoid.add_mem _ hx hy) hv
          rcases (hbaseC c).2.2.2 _ hinv with h | h
          · left; simpa using hmap_cl _ h
          · right
            have h1 := hmap_cl _ h
            have hneg : ϕ.toLinearEquiv (-ϕ.toLinearEquiv.symm β) = -β :=
              (map_neg ϕ.toLinearEquiv (ϕ.toLinearEquiv.symm β)).trans
                (congrArg Neg.neg (ϕ.toLinearEquiv.apply_symm_apply β))
            exact hneg ▸ h1
      obtain ⟨w, hw⟩ := ((R.componentRootSystem hΔ (π c)).theorem_10_3 (hbaseC (π c))).2.1 _ hbase_img
      let wIso : RootSystemIso (R.componentRootSystem hΔ (π c)) (R.componentRootSystem hΔ (π c)) :=
        { toLinearEquiv := w.1
          image_roots := (R.componentRootSystem hΔ (π c)).mem_autGroup_iff.mp
            ((R.componentRootSystem hΔ (π c)).weylGroup_le_autGroup w.2)
          map_cartanBracket := fun α hα β hβ =>
            ((R.componentRootSystem hΔ (π c)).lemma_9_2 w.1
              ((R.componentRootSystem hΔ (π c)).weylGroup_le_autGroup w.2)).2 α hα β hβ }
      refine ⟨ϕ.trans wIso, ?_⟩
      change ((w.1 : _ → _) ∘ (ϕ.toLinearEquiv : _ → _)) '' baseC c = baseC (π c)
      rw [Set.image_comp, hw]; rfl
    choose ψ hψ using hex_base_iso
    let eDS : (⨁ c : C, R.componentSubspace hΔ c) ≃ₗ[ℝ] E :=
      LinearEquiv.ofBijective (DirectSum.coeLinearMap (R.componentSubspace hΔ)) hinternal
    let fDS : (⨁ c : C, R.componentSubspace hΔ c) →ₗ[ℝ] (⨁ c : C, R.componentSubspace hΔ c) :=
      DirectSum.toModule ℝ C _ fun c => (DirectSum.lof ℝ C _ (π c)).comp (ψ c).toLinearEquiv.toLinearMap
    let gDS : (⨁ c : C, R.componentSubspace hΔ c) →ₗ[ℝ] (⨁ c : C, R.componentSubspace hΔ c) :=
      DirectSum.toModule ℝ C _ fun c =>
        (DirectSum.lof ℝ C (fun c => R.componentSubspace hΔ c) (π.symm c)).comp
          ((ψ (π.symm c)).toLinearEquiv.symm.toLinearMap.comp
            (LinearEquiv.ofEq _ _ (congrArg (R.componentSubspace hΔ) (π.apply_symm_apply c).symm)).toLinearMap)
    have hfg : fDS.comp gDS = LinearMap.id := by
      apply DirectSum.linearMap_ext; intro c; apply LinearMap.ext; intro x
      simp only [LinearMap.comp_apply, LinearMap.id_apply, fDS, gDS, DirectSum.toModule_lof]
      have haux : ∀ (d : C) (h : π d = c),
          DirectSum.lof ℝ C (fun c => R.componentSubspace hΔ c) (π d)
            ((ψ d).toLinearEquiv ((ψ d).toLinearEquiv.symm
              (LinearEquiv.ofEq _ _ (congrArg (R.componentSubspace hΔ) h.symm) x))) =
          DirectSum.lof ℝ C (fun c => R.componentSubspace hΔ c) c x := by
        rintro d rfl; rw [LinearEquiv.apply_symm_apply]; rfl
      exact haux (π.symm c) (π.apply_symm_apply c)
    have hgf : gDS.comp fDS = LinearMap.id := by
      apply DirectSum.linearMap_ext; intro c; apply LinearMap.ext; intro x
      simp only [LinearMap.comp_apply, LinearMap.id_apply, fDS, gDS, DirectSum.toModule_lof]
      have haux : ∀ (c' : C) (h : c' = c) (h2 : π c = π c'),
          DirectSum.lof ℝ C (fun c => R.componentSubspace hΔ c) c'
            ((ψ c').toLinearEquiv.symm
              (LinearEquiv.ofEq _ _ (congrArg (R.componentSubspace hΔ) h2) ((ψ c).toLinearEquiv x))) =
          DirectSum.lof ℝ C (fun c => R.componentSubspace hΔ c) c x := by
        rintro c' rfl _; simp
      exact haux (π.symm (π c)) (π.symm_apply_apply c) (π.apply_symm_apply (π c)).symm
    let γLin : E ≃ₗ[ℝ] E := eDS.symm.trans ((({ fDS with invFun := gDS, left_inv := fun v => congrArg (fun f : _ →ₗ[ℝ] _ => f v) hgf, right_inv := fun v => congrArg (fun f : _ →ₗ[ℝ] _ => f v) hfg } : _ ≃ₗ[ℝ] _)).trans eDS)
    have hγ_on : ∀ (c : C) (x : R.componentSubspace hΔ c), γLin x.1 = ((ψ c).toLinearEquiv x).1 := by
      intro c x
      have hlof : ∀ (d : C) (y : R.componentSubspace hΔ d),
          eDS (DirectSum.lof ℝ C (fun c => R.componentSubspace hΔ c) d y) = y.1 := fun d y =>
        DirectSum.coeLinearMap_of (R.componentSubspace hΔ) d y
      have hx : eDS.symm x.1 = DirectSum.lof ℝ C (fun c => R.componentSubspace hΔ c) c x := by
        apply eDS.injective; rw [eDS.apply_symm_apply, hlof]
      change eDS (fDS (eDS.symm x.1)) = _
      rw [hx]
      simp only [fDS, DirectSum.toModule_lof, LinearMap.comp_apply, LinearEquiv.coe_coe]
      exact hlof (π c) ((ψ c).toLinearEquiv x)
    have hγ_aut : γLin ∈ R.autGroup := by
      intro α hα
      rw [hΦ_union] at hα
      rcases Set.mem_iUnion.mp hα with ⟨c, x, hxΦ, rfl⟩
      rw [hγ_on c x]
      have hmem : (ψ c).toLinearEquiv x ∈ (R.componentRootSystem hΔ (π c)).Φ := by
        rw [← (ψ c).image_roots]; exact ⟨x, hxΦ, rfl⟩
      exact hmem.1
    have hγ_Δ : (γLin : E → E) '' Δ = Δ := by
      ext y
      constructor
      · rintro ⟨α, hα, rfl⟩
        let c : C := (R.coxeterGraph hΔ).connectedComponentMk ⟨α, hα⟩
        have hαc : α ∈ R.componentBase hΔ c := ⟨⟨α, hα⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff c _).mpr rfl, rfl⟩
        let x : R.componentSubspace hΔ c := ⟨α, Submodule.subset_span hαc⟩
        rw [hγ_on c x]
        have hx_img : (ψ c).toLinearEquiv x ∈ baseC (π c) := by
          rw [← hψ c]; exact ⟨x, hαc, rfl⟩
        exact R.componentBase_subset hΔ (π c) hx_img
      · intro hy
        let d : C := (R.coxeterGraph hΔ).connectedComponentMk ⟨y, hy⟩
        have hyd : y ∈ R.componentBase hΔ d := ⟨⟨y, hy⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff d _).mpr rfl, rfl⟩
        let yd : R.componentSubspace hΔ d := ⟨y, Submodule.subset_span hyd⟩
        let c : C := π.symm d
        have hπc : π c = d := π.apply_symm_apply d
        have hy' : (⟨y, hπc.symm ▸ yd.2⟩ : R.componentSubspace hΔ (π c)) ∈ baseC (π c) := by
          change y ∈ R.componentBase hΔ (π c); rw [hπc]; exact hyd
        rw [← hψ c] at hy'
        rcases hy' with ⟨x, hxbase, hxy⟩
        refine ⟨x.1, R.componentBase_subset hΔ c hxbase, ?_⟩
        rw [hγ_on c x]
        exact congrArg Subtype.val hxy
    refine ⟨⟨γLin, hγ_aut, hγ_Δ⟩, Equiv.ext fun c => c.ind fun α => ?_⟩
    have hαc : α.1 ∈ R.componentBase hΔ ((R.coxeterGraph hΔ).connectedComponentMk α) :=
      ⟨α, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, rfl⟩
    let x : R.componentSubspace hΔ ((R.coxeterGraph hΔ).connectedComponentMk α) :=
      ⟨α.1, Submodule.subset_span hαc⟩
    have himg : (ψ ((R.coxeterGraph hΔ).connectedComponentMk α)).toLinearEquiv x ∈
        baseC (π ((R.coxeterGraph hΔ).connectedComponentMk α)) := by
      rw [← hψ _]; exact ⟨x, hαc, rfl⟩
    rcases himg with ⟨β, hβ, hβeq⟩
    have hβ' : R.diagramAutCoxeterEquiv hΔ ⟨γLin, hγ_aut, hγ_Δ⟩ α = β := by
      apply Subtype.ext
      change γLin α.1 = β.1
      rw [hγ_on _ x]; exact hβeq.symm
    change (R.coxeterGraph hΔ).connectedComponentMk (R.diagramAutCoxeterEquiv hΔ ⟨γLin, hγ_aut, hγ_Δ⟩ α) = _
    rw [hβ']
    exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hβ
  · -- Part 4: `ker(componentPermHom hΔ) ≃* Π c : C, Γ_c`!
    let resC (γ : (R.componentPermHom hΔ).ker) (c : C) :
        (R.componentRootSystem hΔ c).diagramAutGroup (hbaseC c) :=
      have hfix : R.componentPermHom hΔ γ.1 c = c := by
        have hker : R.componentPermHom hΔ γ.1 = 1 := γ.2
        rw [hker]; rfl
      have hmaps : ∀ x ∈ R.componentSubspace hΔ c, γ.1.1 x ∈ R.componentSubspace hΔ c := fun x hx =>
        hfix ▸ R.componentPermHom_maps_componentSubspace hΔ γ.1 c hx
      have hmaps_inv : ∀ x ∈ R.componentSubspace hΔ c, γ.1.1⁻¹ x ∈ R.componentSubspace hΔ c := fun x hx => by
        have h := R.componentPermHom_maps_componentSubspace hΔ γ.1⁻¹ c hx
        have hfix' : R.componentPermHom hΔ γ.1⁻¹ c = c := by
          rw [map_inv, show R.componentPermHom hΔ γ.1 = 1 from γ.2, inv_one]; rfl
        exact hfix' ▸ h
      let eLin : R.componentSubspace hΔ c ≃ₗ[ℝ] R.componentSubspace hΔ c :=
        { toFun := fun x => ⟨γ.1.1 x.1, hmaps x.1 x.2⟩
          invFun := fun x => ⟨γ.1.1⁻¹ x.1, hmaps_inv x.1 x.2⟩
          map_add' := fun x y => Subtype.ext (γ.1.1.map_add x.1 y.1)
          map_smul' := fun r x => Subtype.ext (γ.1.1.map_smul r x.1)
          left_inv := fun x => Subtype.ext (γ.1.1.symm_apply_apply x.1)
          right_inv := fun x => Subtype.ext (γ.1.1.apply_symm_apply x.1) }
      ⟨eLin, ⟨fun α hα => ⟨γ.1.2.1 α.1 hα.1, hmaps α.1 α.2⟩, by
        change (eLin : _ → _) '' baseC c = baseC c
        ext ⟨y, hy⟩
        simp only [Set.mem_image]
        have hbase_eq : (γ.1.1 : E → E) '' R.componentBase hΔ c = R.componentBase hΔ c := by
          rw [R.componentPermHom_maps_componentBase hΔ γ.1 c, hfix]
        constructor
        · rintro ⟨⟨x, hx⟩, hxbase, heq⟩
          have hyx : γ.1.1 x = y := congrArg Subtype.val heq
          change y ∈ R.componentBase hΔ c
          rw [← hbase_eq, ← hyx]; exact ⟨x, hxbase, rfl⟩
        · intro hybase
          change y ∈ R.componentBase hΔ c at hybase
          rw [← hbase_eq] at hybase
          rcases hybase with ⟨x, hxbase, rfl⟩
          exact ⟨⟨x, Submodule.subset_span hxbase⟩, hxbase, Subtype.ext rfl⟩⟩⟩
    let φ : (R.componentPermHom hΔ).ker →* ∀ c : C, (R.componentRootSystem hΔ c).diagramAutGroup (hbaseC c) :=
      { toFun := resC
        map_one' := funext fun c => Subtype.ext (LinearEquiv.ext fun x => Subtype.ext rfl)
        map_mul' := fun γ₁ γ₂ => funext fun c => Subtype.ext (LinearEquiv.ext fun x => Subtype.ext rfl) }
    have hφ_inj : Function.Injective φ := by
      intro γ₁ γ₂ h
      apply Subtype.ext; apply Subtype.ext
      apply LinearEquiv.toLinearMap_injective
      refine LinearMap.ext_on (s := Δ) (by rw [hΔ.2.2.1]) fun α hα => ?_
      let c : C := (R.coxeterGraph hΔ).connectedComponentMk ⟨α, hα⟩
      have hαc : α ∈ R.componentSubspace hΔ c :=
        Submodule.subset_span ⟨⟨α, hα⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff c _).mpr rfl, rfl⟩
      have hc := congrFun h c
      exact congrArg (fun g : (R.componentRootSystem hΔ c).diagramAutGroup (hbaseC c) => (g.1 ⟨α, hαc⟩).1) hc
    have hφ_surj : Function.Surjective φ := by
      intro g
      let eDS : (⨁ c : C, R.componentSubspace hΔ c) ≃ₗ[ℝ] E :=
        LinearEquiv.ofBijective (DirectSum.coeLinearMap (R.componentSubspace hΔ)) hinternal
      let fDS : (⨁ c : C, R.componentSubspace hΔ c) →ₗ[ℝ] (⨁ c : C, R.componentSubspace hΔ c) :=
        DirectSum.toModule ℝ C _ fun c => (DirectSum.lof ℝ C _ c).comp (g c).1.toLinearMap
      let gDS : (⨁ c : C, R.componentSubspace hΔ c) →ₗ[ℝ] (⨁ c : C, R.componentSubspace hΔ c) :=
        DirectSum.toModule ℝ C _ fun c => (DirectSum.lof ℝ C _ c).comp (g c).1.symm.toLinearMap
      have hfg : fDS.comp gDS = LinearMap.id := by
        apply DirectSum.linearMap_ext; intro c; apply LinearMap.ext; intro x
        simp [fDS, gDS]
      have hgf : gDS.comp fDS = LinearMap.id := by
        apply DirectSum.linearMap_ext; intro c; apply LinearMap.ext; intro x
        simp [fDS, gDS]
      let γLin : E ≃ₗ[ℝ] E := eDS.symm.trans ((({ fDS with invFun := gDS, left_inv := fun v => congrArg (fun f : _ →ₗ[ℝ] _ => f v) hgf, right_inv := fun v => congrArg (fun f : _ →ₗ[ℝ] _ => f v) hfg } : _ ≃ₗ[ℝ] _)).trans eDS)
      have hγ_on : ∀ (c : C) (x : R.componentSubspace hΔ c), γLin x.1 = ((g c).1 x).1 := by
        intro c x
        have hlof : ∀ (d : C) (y : R.componentSubspace hΔ d),
            eDS (DirectSum.lof ℝ C (fun c => R.componentSubspace hΔ c) d y) = y.1 := fun d y =>
          DirectSum.coeLinearMap_of (R.componentSubspace hΔ) d y
        have hx : eDS.symm x.1 = DirectSum.lof ℝ C (fun c => R.componentSubspace hΔ c) c x := by
          apply eDS.injective; rw [eDS.apply_symm_apply, hlof]
        change eDS (fDS (eDS.symm x.1)) = _
        rw [hx]
        simp only [fDS, DirectSum.toModule_lof, LinearMap.comp_apply, LinearEquiv.coe_coe]
        exact hlof c ((g c).1 x)
      have hg_img : ∀ c : C, ((g c).1 : _ → _) '' baseC c = baseC c := fun c => (g c).2.2
      have hγ_aut : γLin ∈ R.autGroup := by
        intro α hα
        rw [hΦ_union] at hα
        rcases Set.mem_iUnion.mp hα with ⟨c, x, hxΦ, rfl⟩
        rw [hγ_on c x]
        exact ((g c).2.1 x hxΦ).1
      have hγ_Δ : (γLin : E → E) '' Δ = Δ := by
        ext y
        constructor
        · rintro ⟨α, hα, rfl⟩
          let c : C := (R.coxeterGraph hΔ).connectedComponentMk ⟨α, hα⟩
          have hαc : α ∈ R.componentBase hΔ c :=
            ⟨⟨α, hα⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff c _).mpr rfl, rfl⟩
          let x : R.componentSubspace hΔ c := ⟨α, Submodule.subset_span hαc⟩
          rw [hγ_on c x]
          have hx' : (g c).1 x ∈ baseC c := by rw [← hg_img c]; exact ⟨x, hαc, rfl⟩
          exact R.componentBase_subset hΔ c hx'
        · intro hy
          let c : C := (R.coxeterGraph hΔ).connectedComponentMk ⟨y, hy⟩
          have hyc : y ∈ R.componentBase hΔ c :=
            ⟨⟨y, hy⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff c _).mpr rfl, rfl⟩
          have hy' : (⟨y, Submodule.subset_span hyc⟩ : R.componentSubspace hΔ c) ∈ baseC c := hyc
          rw [← hg_img c] at hy'
          rcases hy' with ⟨x, hxbase, hxy⟩
          refine ⟨x.1, R.componentBase_subset hΔ c hxbase, ?_⟩
          rw [hγ_on c x]; exact congrArg Subtype.val hxy
      have hγ_ker : R.componentPermHom hΔ ⟨γLin, hγ_aut, hγ_Δ⟩ = 1 := by
        apply Equiv.ext; intro c
        refine c.ind fun α => ?_
        let c₀ : C := (R.coxeterGraph hΔ).connectedComponentMk α
        have hαc : α.1 ∈ R.componentBase hΔ c₀ :=
          ⟨α, (SimpleGraph.ConnectedComponent.mem_supp_iff c₀ _).mpr rfl, rfl⟩
        let x : R.componentSubspace hΔ c₀ := ⟨α.1, Submodule.subset_span hαc⟩
        have hx' : (g c₀).1 x ∈ baseC c₀ := by rw [← hg_img c₀]; exact ⟨x, hαc, rfl⟩
        rcases hx' with ⟨β, hβ, hβeq⟩
        have hβ' : R.diagramAutCoxeterEquiv hΔ ⟨γLin, hγ_aut, hγ_Δ⟩ α = β := by
          apply Subtype.ext; change γLin α.1 = β.1; rw [hγ_on c₀ x]; exact hβeq.symm
        change (R.coxeterGraph hΔ).connectedComponentMk (R.diagramAutCoxeterEquiv hΔ ⟨γLin, hγ_aut, hγ_Δ⟩ α) = c₀
        rw [hβ']
        exact (SimpleGraph.ConnectedComponent.mem_supp_iff c₀ β).mp hβ
      refine ⟨⟨⟨γLin, hγ_aut, hγ_Δ⟩, hγ_ker⟩, funext fun c => Subtype.ext (LinearEquiv.ext fun x => Subtype.ext ?_)⟩
      exact hγ_on c x
    exact ⟨MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩⟩

end Exercise12_7

end HumphreysRootSystem

end HumphreysCh3
