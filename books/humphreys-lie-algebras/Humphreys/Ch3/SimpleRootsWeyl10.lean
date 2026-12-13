/-
Copyright (c) 2026 Formalize-Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Humphreys.Ch3.Axiomatics9
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import Mathlib.LinearAlgebra.RootSystem.Irreducible
import TauCeti.LinearAlgebra.RootSystem.FundamentalDomain
import TauCeti.LinearAlgebra.RootSystem.HighestRoot
import TauCeti.LinearAlgebra.RootSystem.Inversions.Length
import TauCeti.LinearAlgebra.RootSystem.Weyl.Bases
import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector

/-!
# Humphreys, Chapter III, §10 — Simple Roots and Weyl Group (pp. 47–55)

Formalization of all main-text definitions, constructions, lemmas, corollaries, and theorems of
§10 from J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory* (GTM 9, 1972;
3rd printing, revised, 1980), pp. 47–53:

* §10.1 Bases, positive/negative roots, height, partial order `≺`, regular/singular vectors,
  Weyl chambers, fundamental Weyl chamber `C(Δ)`, and canonical bridges to Mathlib/TauCeti
  `RootPairing.Base`:
  - `lemma_10_1`: distinct simple roots satisfy `(α, β) ≤ 0` and `α - β ∉ Φ`.
  - `theorem_10_1`: every root system `Φ` has a base.
  - `theorem_10_1_prime`: regular `γ` determines a base `Δ(γ)` of indecomposable roots in `Φ⁺(γ)`,
    every base arises this way, Weyl chambers (connected components of `E \ ⋃ P_α`) correspond
    bijectively to bases via `C(Δ)`, and `Aut Φ` (hence `W`) acts equivariantly.
* §10.2 Simple reflections, Weyl vector `δ`, and exchange condition:
  - `lemma_10_2A`, `corollary_10_2A`: building positive roots by adding simple roots.
  - `lemma_10_2B`: `σ_α` permutes `Φ⁺ \ {α}` for `α ∈ Δ`.
  - `corollary_10_2B`: `δ = (1/2) ∑_{β ∈ Φ⁺} β` satisfies `σ_α(δ) = δ - α` (`α ∈ Δ`).
  - `lemma_10_2C`, `corollary_10_2C`: exchange condition and reduced-expression descent.
* §10.3 The Weyl group:
  - `theorem_10_3`: all five parts `(a)–(e)` (transitivity on Weyl chambers, transitivity on bases,
    every root `W`-conjugate to a simple root, generation by simple reflections, simple transitivity
    on bases).
  - `lemma_10_3A`: `ℓ(σ) = n(σ)`.
  - `lemma_10_3B`: closure of `C(Δ)` as strict fundamental domain & wall-reflection stabilizer.
* §10.4 Irreducible root systems:
  - `IsIrreducible` (matching Mathlib `RootPairing.IsIrreducible`, requiring `Φ.Nonempty`) and
    characterization via indecomposability of a base `Δ`.
  - `lemma_10_4A`: unique maximal root `β`, strict max height, dominant, all simple coefficients `> 0`.
  - `lemma_10_4B`: `W` acts irreducibly on `E`, and `W · α` spans `E`.
  - `lemma_10_4C`: at most two root lengths, and equal-length roots are `W`-conjugate.
  - `lemma_10_4D`: maximal root `β` is long.
-/

open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace HumphreysCh3

namespace HumphreysRootSystem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (R : HumphreysRootSystem E)

/-! ## Canonical bridges with Mathlib `RootPairing` and TauCeti -/

section Bridges

/-- The underlying `RootPairing.Aut` of `R.weylGroupEquivMathlib w` is `R.autGroupEquivMathlib w`. -/
@[simp]
lemma weylGroupEquivMathlib_coe (w : R.weylGroup) :
    (R.weylGroupEquivMathlib w : R.toRootPairing.Aut) =
      R.autGroupEquivMathlib ⟨w.1, R.weylGroup_le_autGroup w.2⟩ := rfl

/-- The action of `R.weylGroupEquivMathlib w` on `E` agrees with `w.1`. -/
@[simp]
lemma weylGroupEquivMathlib_smul (w : R.weylGroup) (x : E) :
    R.weylGroupEquivMathlib w • x = w.1 x := rfl

/-- The root-index permutation of `R.autGroupEquivMathlib σ` acts by `σ.1`. -/
@[simp]
lemma autGroupEquivMathlib_indexEquiv_val (σ : R.autGroup) (α : R.Φ) :
    ((R.autGroupEquivMathlib σ : R.toRootPairing.Aut).indexEquiv α).1 = σ.1 α.1 := rfl

/-- The root-index permutation of `R.weylGroupEquivMathlib w` acts by `w.1`. -/
@[simp]
lemma weylGroupEquivMathlib_toPerm_val (w : R.weylGroup) (α : R.Φ) :
    (R.toRootPairing.weylGroupToPerm (R.weylGroupEquivMathlib w) α).1 = w.1 α.1 := rfl

/-- Evaluating `R.toRootPairing.toLinearMap` on a coroot gives `cartanBracket`. -/
@[simp]
lemma toRootPairing_toLinearMap_corootVec (v α : E) :
    R.toRootPairing.toLinearMap v (corootVec α) = cartanBracket v α := by
  change ⟪v, corootVec α⟫ = 2 * ⟪v, α⟫ / ⟪α, α⟫
  simp only [corootVec, real_inner_smul_right]
  ring

/-- The simple/root reflection `reflectionEquiv α` maps to `RootPairing.weylGroup.ofIdx`. -/
@[simp]
lemma weylGroupEquivMathlib_reflection (α : R.Φ) :
    R.weylGroupEquivMathlib ⟨reflectionEquiv α.1, R.reflectionEquiv_mem_weylGroup α.2⟩ =
      RootPairing.weylGroup.ofIdx R.toRootPairing α := by
  apply Subtype.ext
  exact R.autGroupEquivMathlib_reflection α

@[simp]
lemma toRootPairing_reflectionPerm_val (α β : R.Φ) :
    (R.toRootPairing.reflectionPerm α β).1 = reflection α.1 β.1 := rfl

lemma toRootPairing_pairingIn_cast (β α : R.Φ) :
    ((R.toRootPairing.pairingIn ℤ β α : ℤ) : ℝ) = cartanBracket β.1 α.1 := by
  rw [← R.toRootPairing_pairing β α]
  exact R.toRootPairing.algebraMap_pairingIn ℤ β α

lemma toRootPairing_pairingIn_pos_iff (β α : R.Φ) :
    0 < R.toRootPairing.pairingIn ℤ β α ↔ 0 < ⟪β.1, α.1⟫ := by
  have hcast := R.toRootPairing_pairingIn_cast β α
  have hpos : 0 < ⟪α.1, α.1⟫ := real_inner_self_pos.mpr (R.ne_zero α.2)
  constructor
  · intro h
    have hR : (0 : ℝ) < cartanBracket β.1 α.1 := by rw [← hcast]; exact_mod_cast h
    rw [cartanBracket, div_pos_iff_of_pos_right hpos] at hR; linarith
  · intro h
    have hR : (0 : ℝ) < ((R.toRootPairing.pairingIn ℤ β α : ℤ) : ℝ) := by
      rw [hcast, cartanBracket, div_pos_iff_of_pos_right hpos]; linarith
    exact_mod_cast hR

lemma toRootPairing_pairingIn_nonneg_iff (β α : R.Φ) :
    0 ≤ R.toRootPairing.pairingIn ℤ β α ↔ 0 ≤ ⟪β.1, α.1⟫ := by
  have hcast := R.toRootPairing_pairingIn_cast β α
  have hpos : 0 < ⟪α.1, α.1⟫ := real_inner_self_pos.mpr (R.ne_zero α.2)
  constructor
  · intro h
    have hR : (0 : ℝ) ≤ cartanBracket β.1 α.1 := by rw [← hcast]; exact_mod_cast h
    rw [cartanBracket, div_nonneg_iff] at hR
    rcases hR with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  · intro h
    have hR : (0 : ℝ) ≤ ((R.toRootPairing.pairingIn ℤ β α : ℤ) : ℝ) := by
      rw [hcast, cartanBracket]; exact div_nonneg (by linarith) hpos.le
    exact_mod_cast hR

lemma toRootPairing_pairingIn_le_zero_iff (β α : R.Φ) :
    R.toRootPairing.pairingIn ℤ β α ≤ 0 ↔ ⟪β.1, α.1⟫ ≤ 0 := by
  have hcast := R.toRootPairing_pairingIn_cast β α
  have hpos : 0 < ⟪α.1, α.1⟫ := real_inner_self_pos.mpr (R.ne_zero α.2)
  constructor
  · intro h
    have hR : cartanBracket β.1 α.1 ≤ 0 := by rw [← hcast]; exact_mod_cast h
    rw [cartanBracket, div_nonpos_iff] at hR
    rcases hR with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
  · intro h
    have hR : ((R.toRootPairing.pairingIn ℤ β α : ℤ) : ℝ) ≤ 0 := by
      rw [hcast, cartanBracket]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
    exact_mod_cast hR

lemma toRootPositiveForm_rootLength (α : R.Φ) :
    R.toRootPositiveForm.rootLength α = ⟪α.1, α.1⟫ := by
  have h := R.toRootPositiveForm.algebraMap_rootLength α
  simpa [HumphreysRootSystem.toRootPositiveForm] using h

end Bridges

/-! ## §10.1 Bases, positive/negative roots, height, partial order, and Weyl chambers (pp. 47–49) -/

section Sec10_1

/-- Humphreys §10.1 (p. 47): a subset `Δ ⊆ Φ` is a **base** of `Φ` if:
* `(B1)` `Δ` is a basis of `E` (`LinearIndepOn ℝ id Δ` and `Submodule.span ℝ Δ = ⊤`);
* `(B2)` every root `β ∈ Φ` can be written as an integral linear combination of `Δ` with all
  coefficients nonnegative or all nonpositive (`β ∈ AddSubmonoid.closure Δ ∨ -β ∈ AddSubmonoid.closure Δ`). -/
def IsBase (Δ : Set E) : Prop :=
  Δ ⊆ R.Φ ∧
  LinearIndepOn ℝ (fun x : E => x) Δ ∧
  Submodule.span ℝ Δ = ⊤ ∧
  ∀ β ∈ R.Φ, β ∈ AddSubmonoid.closure Δ ∨ -β ∈ AddSubmonoid.closure Δ

/-- Every base `Δ` of `Φ` is finite. -/
lemma IsBase.finite {Δ : Set E} (hΔ : R.IsBase Δ) : Δ.Finite :=
  R.finite.subset hΔ.1

/-- A base `Δ` yields an `ℝ`-basis of `E` indexed by `Δ`. -/
def IsBase.toBasis {Δ : Set E} (hΔ : R.IsBase Δ) : Module.Basis Δ ℝ E :=
  Module.Basis.mk hΔ.2.1 (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hΔ.2.2.1])

@[simp]
lemma IsBase.toBasis_apply {Δ : Set E} (hΔ : R.IsBase Δ) (α : Δ) :
    HumphreysRootSystem.IsBase.toBasis R hΔ α = α.1 :=
  congrFun (Module.Basis.coe_mk hΔ.2.1 _) α

/-- The cardinality of any base equals `rank Φ = dim E` (§10.1, p. 47). -/
lemma IsBase.ncard_eq_rank {Δ : Set E} (hΔ : R.IsBase Δ) : Δ.ncard = R.rank := by
  haveI : Fintype Δ := hΔ.finite.fintype
  rw [Set.ncard_eq_toFinset_card Δ hΔ.finite, Set.Finite.card_toFinset]
  exact (Module.finrank_eq_card_basis (IsBase.toBasis R hΔ)).symm

/-- Canonical conversion of a Humphreys base `Δ` to Mathlib's `R.toRootPairing.Base`. -/
def toMathlibBase {Δ : Set E} (hΔ : R.IsBase Δ) : R.toRootPairing.Base := by
  haveI : Finite R.Φ := R.finite.to_subtype
  let s : Set R.Φ := Subtype.val ⁻¹' Δ
  have hs_img : R.toRootPairing.root '' s = Δ := by
    ext x
    simp only [Set.mem_image, toRootPairing_root, Set.mem_preimage, s]
    exact ⟨fun ⟨a, ha, h⟩ => h ▸ ha, fun hx => ⟨⟨x, hΔ.1 hx⟩, hx, rfl⟩⟩
  have hli : LinearIndepOn ℝ R.toRootPairing.root s := by
    change LinearIndepOn ℝ Subtype.val s
    rw [linearIndepOn_iff_image (fun a _ b _ h => Subtype.ext h)]
    have hs_img' : Subtype.val '' s = Δ := hs_img
    rw [hs_img']
    exact hΔ.2.1
  have hsp : ∀ α : R.Φ, R.toRootPairing.root α ∈ AddSubmonoid.closure (R.toRootPairing.root '' s) ∨
      -R.toRootPairing.root α ∈ AddSubmonoid.closure (R.toRootPairing.root '' s) := by
    intro α; rw [hs_img]; exact hΔ.2.2.2 α.1 α.2
  exact RootPairing.Base.mk' R.toRootPairing s hli hsp

@[simp]
lemma mem_toMathlibBase_support {Δ : Set E} (hΔ : R.IsBase Δ) (α : R.Φ) :
    α ∈ (R.toMathlibBase hΔ).support ↔ α.1 ∈ Δ := by
  simp [toMathlibBase, RootPairing.Base.mk']

@[simp]
lemma image_toMathlibBase_support {Δ : Set E} (hΔ : R.IsBase Δ) :
    R.toRootPairing.root '' ((R.toMathlibBase hΔ).support : Set R.Φ) = Δ := by
  ext x
  simp only [Set.mem_image, Finset.mem_coe, mem_toMathlibBase_support, toRootPairing_root]
  exact ⟨fun ⟨a, ha, h⟩ => h ▸ ha, fun hx => ⟨⟨x, hΔ.1 hx⟩, hx, rfl⟩⟩

@[simp]
lemma posRootCone_toMathlibBase {Δ : Set E} (hΔ : R.IsBase Δ) :
    TauCeti.posRootCone R.toRootPairing (R.toMathlibBase hΔ) = AddSubmonoid.closure Δ := by
  unfold TauCeti.posRootCone
  rw [R.image_toMathlibBase_support hΔ]

/-- Conversely, every Mathlib `R.toRootPairing.Base` defines a Humphreys base `Δ ⊆ Φ`. -/
lemma isBase_of_mathlibBase (b : R.toRootPairing.Base) :
    R.IsBase (Subtype.val '' (b.support : Set R.Φ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨α, _, rfl⟩; exact α.2
  · have hli : LinearIndepOn ℝ Subtype.val (b.support : Set R.Φ) := b.linearIndepOn_root
    rw [linearIndepOn_iff_image (fun a _ b _ h => Subtype.ext h)] at hli
    exact hli
  · have hsp := b.span_root_support
    rw [RootPairing.rootSpan, RootPairing.IsRootSystem.span_root_eq_top] at hsp
    exact hsp
  · intro β hβ
    exact b.root_mem_or_neg_mem ⟨β, hβ⟩

/-- Positive roots `Φ⁺` relative to a base `Δ` (§10.1, p. 47). -/
def posRoots (Δ : Set E) : Set E :=
  {β ∈ R.Φ | β ∈ AddSubmonoid.closure Δ}

/-- Negative roots `Φ⁻` relative to a base `Δ` (§10.1, p. 47). -/
def negRoots (Δ : Set E) : Set E :=
  {β ∈ R.Φ | -β ∈ AddSubmonoid.closure Δ}

lemma posRoots_subset_roots (Δ : Set E) : R.posRoots Δ ⊆ R.Φ := fun _ h => h.1
lemma negRoots_subset_roots (Δ : Set E) : R.negRoots Δ ⊆ R.Φ := fun _ h => h.1
lemma subset_posRoots {Δ : Set E} (hΔ : R.IsBase Δ) : Δ ⊆ R.posRoots Δ :=
  fun α hα => ⟨hΔ.1 hα, AddSubmonoid.subset_closure hα⟩

lemma toMathlibBase_isPos_iff {Δ : Set E} (hΔ : R.IsBase Δ) (α : R.Φ) :
    (R.toMathlibBase hΔ).IsPos α ↔ α.1 ∈ R.posRoots Δ := by
  haveI : Finite R.Φ := R.finite.to_subtype
  rw [← TauCeti.mem_posRoots R.toRootPairing (R.toMathlibBase hΔ) α,
    TauCeti.mem_posRoots_iff_root_mem_posRootCone, R.posRootCone_toMathlibBase hΔ]
  exact ⟨fun h => ⟨α.2, h⟩, fun h => h.2⟩

lemma toMathlibBase_not_isPos_iff {Δ : Set E} (hΔ : R.IsBase Δ) (α : R.Φ) :
    ¬ (R.toMathlibBase hΔ).IsPos α ↔ α.1 ∈ R.negRoots Δ := by
  haveI : Finite R.Φ := R.finite.to_subtype
  letI := R.toRootPairing.indexNeg
  rw [← RootPairing.Base.IsPos.neg_iff_not, R.toMathlibBase_isPos_iff hΔ]
  have hneg_val : (-α : R.Φ).1 = -α.1 := by
    simpa [toRootPairing_root] using RootPairing.root_neg_index R.toRootPairing α
  simp only [posRoots, negRoots, Set.mem_ofPred_eq, hneg_val]
  exact ⟨fun h => ⟨α.2, h.2⟩, fun h => ⟨R.neg_mem α.2, h.2⟩⟩

lemma posRoots_disjoint_negRoots {Δ : Set E} (hΔ : R.IsBase Δ) :
    Disjoint (R.posRoots Δ) (R.negRoots Δ) := by
  rw [Set.disjoint_left]
  intro β hpos hneg
  have h1 := (R.toMathlibBase_isPos_iff hΔ ⟨β, hpos.1⟩).mpr hpos
  have h2 := (R.toMathlibBase_not_isPos_iff hΔ ⟨β, hpos.1⟩).mpr hneg
  exact h2 h1

lemma posRoots_union_negRoots {Δ : Set E} (hΔ : R.IsBase Δ) :
    R.posRoots Δ ∪ R.negRoots Δ = R.Φ := by
  ext β
  constructor
  · rintro (h | h) <;> exact h.1
  · intro hβ
    rcases hΔ.2.2.2 β hβ with h | h
    · exact Or.inl ⟨hβ, h⟩
    · exact Or.inr ⟨hβ, h⟩

/-- Explicit coordinate characterization of `(B2)` in `hΔ.toBasis`: every root `β ∈ Φ` has
integer simple coordinates, all `≥ 0` (for `β ∈ Φ⁺`) or all `≤ 0` (for `β ∈ Φ⁻`). -/
lemma IsBase.coords_int_of_mem {Δ : Set E} (hΔ : R.IsBase Δ) [Fintype Δ] {β : E} (hβ : β ∈ R.Φ) :
    ∃ k : Δ → ℤ, β = ∑ α : Δ, (k α : ℝ) • α.1 ∧
      ((∀ α : Δ, 0 ≤ k α) ∧ β ∈ R.posRoots Δ ∨ (∀ α : Δ, k α ≤ 0) ∧ β ∈ R.negRoots Δ) := by
  have : Finite R.Φ := R.finite.to_subtype
  let b := R.toMathlibBase hΔ
  obtain ⟨f, hf_supp, hf_sign, hf_eq⟩ := b.exists_root_eq_sum_int ⟨β, hβ⟩
  have hsum : ∑ α : Δ, (f ⟨α.1, hΔ.1 α.2⟩ : ℝ) • α.1 = ∑ j ∈ b.support, f j • R.toRootPairing.root j := by
    let e : Δ ≃ b.support :=
      { toFun := fun α => ⟨⟨α.1, hΔ.1 α.2⟩, (R.mem_toMathlibBase_support hΔ _).mpr α.2⟩
        invFun := fun j => ⟨j.1.1, (R.mem_toMathlibBase_support hΔ _).mp j.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Finset.sum_coe_sort b.support]
    refine Fintype.sum_equiv e _ _ fun α => ?_
    simp [e, Int.cast_smul_eq_zsmul]
  refine ⟨fun α => f ⟨α.1, hΔ.1 α.2⟩, ?_, ?_⟩
  · rw [hsum]; exact hf_eq
  · rcases hf_sign with hpos | hneg
    · left
      refine ⟨fun α => hpos.le _, hβ, ?_⟩
      rw [← R.posRootCone_toMathlibBase hΔ]
      exact (TauCeti.mem_posRoots_iff_root_mem_posRootCone R.toRootPairing b).mp
        ((TauCeti.mem_posRoots R.toRootPairing b ⟨β, hβ⟩).mpr <| by
          rw [RootPairing.Base.isPos_iff, b.height_eq_sum hf_eq]
          have hne : b.height ⟨β, hβ⟩ ≠ 0 := b.height_ne_zero ⟨β, hβ⟩
          rw [b.height_eq_sum hf_eq] at hne
          have hnonneg : 0 ≤ ∑ j ∈ b.support, f j := Finset.sum_nonneg fun j _ => hpos.le j
          omega)
    · right
      refine ⟨fun α => hneg.le _, ?_⟩
      rw [← R.toMathlibBase_not_isPos_iff hΔ ⟨β, hβ⟩, RootPairing.Base.isPos_iff, b.height_eq_sum hf_eq]
      have hne : b.height ⟨β, hβ⟩ ≠ 0 := b.height_ne_zero ⟨β, hβ⟩
      rw [b.height_eq_sum hf_eq] at hne
      have hnonpos : ∑ j ∈ b.support, f j ≤ 0 := Finset.sum_nonpos fun j _ => hneg.le j
      omega

/-- Height of a root `ht(β) = ∑_{α ∈ Δ} k_α` relative to a base `Δ` (§10.1, p. 47). -/
def rootHeight {Δ : Set E} (hΔ : R.IsBase Δ) (β : E) : ℤ :=
  open Classical in
  if hβ : β ∈ R.Φ then (R.toMathlibBase hΔ).height ⟨β, hβ⟩ else 0

lemma rootHeight_of_mem {Δ : Set E} (hΔ : R.IsBase Δ) {β : E} (hβ : β ∈ R.Φ) :
    R.rootHeight hΔ β = (R.toMathlibBase hΔ).height ⟨β, hβ⟩ := by
  simp [rootHeight, hβ]

lemma rootHeight_eq_sum {Δ : Set E} (hΔ : R.IsBase Δ) [Fintype Δ] {β : E} (hβ : β ∈ R.Φ)
    {k : Δ → ℤ} (hk : β = ∑ α : Δ, (k α : ℝ) • α.1) :
    R.rootHeight hΔ β = ∑ α : Δ, k α := by
  classical
  rw [R.rootHeight_of_mem hΔ hβ]
  let b := R.toMathlibBase hΔ
  let f : R.Φ → ℤ := fun j => if hj : j.1 ∈ Δ then k ⟨j.1, hj⟩ else 0
  have hfeq : R.toRootPairing.root ⟨β, hβ⟩ = ∑ j ∈ b.support, f j • R.toRootPairing.root j := by
    change β = ∑ j ∈ b.support, f j • R.toRootPairing.root j
    rw [hk]
    let e : Δ ≃ b.support :=
      { toFun := fun α => ⟨⟨α.1, hΔ.1 α.2⟩, (R.mem_toMathlibBase_support hΔ _).mpr α.2⟩
        invFun := fun j => ⟨j.1.1, (R.mem_toMathlibBase_support hΔ _).mp j.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Finset.sum_coe_sort b.support]
    refine Fintype.sum_equiv e _ _ fun α => ?_
    simp [e, f, α.2, Int.cast_smul_eq_zsmul]
  rw [b.height_eq_sum hfeq]
  let e : Δ ≃ b.support :=
    { toFun := fun α => ⟨⟨α.1, hΔ.1 α.2⟩, (R.mem_toMathlibBase_support hΔ _).mpr α.2⟩
      invFun := fun j => ⟨j.1.1, (R.mem_toMathlibBase_support hΔ _).mp j.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Finset.sum_coe_sort b.support]
  exact (Fintype.sum_equiv e _ _ fun α => by simp [e, f, α.2]).symm

/-- Partial order `μ ≺ λ` on `E` induced by a base `Δ` (§10.1, p. 47):
`μ ≺ λ` iff `λ - μ` is a sum of positive roots or `μ = λ` (equivalently `λ - μ ∈ AddSubmonoid.closure Δ`). -/
def rootOrder (Δ : Set E) (μ lam : E) : Prop :=
  lam - μ ∈ AddSubmonoid.closure (R.posRoots Δ)

lemma closure_posRoots_eq_closure {Δ : Set E} (hΔ : R.IsBase Δ) :
    AddSubmonoid.closure (R.posRoots Δ) = AddSubmonoid.closure Δ := by
  apply le_antisymm
  · rw [AddSubmonoid.closure_le]; intro β hβ; exact hβ.2
  · exact AddSubmonoid.closure_mono (R.subset_posRoots hΔ)

lemma rootOrder_iff {Δ : Set E} (hΔ : R.IsBase Δ) {μ lam : E} :
    R.rootOrder Δ μ lam ↔ lam - μ ∈ AddSubmonoid.closure Δ := by
  rw [rootOrder, R.closure_posRoots_eq_closure hΔ]

lemma rootOrder_refl (Δ : Set E) (μ : E) : R.rootOrder Δ μ μ := by
  simp [rootOrder]

lemma rootOrder_trans (Δ : Set E) {x y z : E}
    (h1 : R.rootOrder Δ x y) (h2 : R.rootOrder Δ y z) : R.rootOrder Δ x z := by
  have heq : z - x = (z - y) + (y - x) := by abel
  rw [rootOrder, heq]
  exact AddSubmonoid.add_mem _ h2 h1

lemma rootOrder_antisymm {Δ : Set E} (hΔ : R.IsBase Δ) {x y : E}
    (h1 : R.rootOrder Δ x y) (h2 : R.rootOrder Δ y x) : x = y := by
  haveI : Finite R.Φ := R.finite.to_subtype
  rw [R.rootOrder_iff hΔ, ← R.posRootCone_toMathlibBase hΔ] at h1 h2
  have hzero : y - x = 0 :=
    TauCeti.eq_zero_of_add_eq_zero_of_mem_posRootCone R.toRootPairing (R.toMathlibBase hΔ) h1 h2 (by abel)
  exact (sub_eq_zero.mp hzero).symm

/-- **Lemma 10.1** (Humphreys §10.1, p. 47):
If `Δ` is a base of `Φ`, then `(α, β) ≤ 0` and `α - β ∉ Φ` for all distinct `α, β ∈ Δ`. -/
theorem lemma_10_1 {Δ : Set E} (hΔ : R.IsBase Δ) {α β : E}
    (hα : α ∈ Δ) (hβ : β ∈ Δ) (hne : α ≠ β) :
    ⟪α, β⟫ ≤ 0 ∧ α - β ∉ R.Φ := by
  haveI : Finite R.Φ := R.finite.to_subtype
  let b := R.toMathlibBase hΔ
  let a : R.Φ := ⟨α, hΔ.1 hα⟩
  let c : R.Φ := ⟨β, hΔ.1 hβ⟩
  have ha : a ∈ b.support := (R.mem_toMathlibBase_support hΔ a).mpr hα
  have hc : c ∈ b.support := (R.mem_toMathlibBase_support hΔ c).mpr hβ
  have hac : a ≠ c := fun h => hne (congrArg Subtype.val h)
  constructor
  · exact (R.toRootPairing_pairingIn_le_zero_iff a c).mp (b.pairingIn_le_zero_of_ne hac ha hc)
  · intro hsub
    exact b.sub_notMem_range_root ha hc ⟨⟨α - β, hsub⟩, rfl⟩

/-- **Theorem 10.1** (Humphreys §10.1, p. 48):
Every root system `Φ` has a base. -/
theorem theorem_10_1 : ∃ Δ : Set E, R.IsBase Δ := by
  haveI : Finite R.Φ := R.finite.to_subtype
  obtain ⟨b⟩ := RootPairing.nonempty_base R.toRootPairing
  exact ⟨Subtype.val '' (b.support : Set R.Φ), R.isBase_of_mathlibBase b⟩

/-- A vector `γ ∈ E` is **regular** if it lies in no reflecting hyperplane `P_α` (`α ∈ Φ`),
and **singular** otherwise (§10.1, p. 48). -/
def IsRegular (γ : E) : Prop :=
  ∀ α ∈ R.Φ, ⟪γ, α⟫ ≠ 0

def IsSingular (γ : E) : Prop :=
  ¬ R.IsRegular γ

/-- The positive roots `Φ⁺(γ) = {α ∈ Φ | (γ, α) > 0}` determined by a regular vector `γ` (§10.1, p. 48). -/
def posRootsOf (γ : E) : Set E :=
  {α ∈ R.Φ | 0 < ⟪γ, α⟫}

/-- A root `α ∈ Φ⁺(γ)` is **decomposable** if `α = β₁ + β₂` for some `β₁, β₂ ∈ Φ⁺(γ)`,
and **indecomposable** otherwise (§10.1, p. 48). -/
def IsIndecomposable (γ : E) (α : E) : Prop :=
  α ∈ R.posRootsOf γ ∧ ∀ β₁ ∈ R.posRootsOf γ, ∀ β₂ ∈ R.posRootsOf γ, α ≠ β₁ + β₂

/-- `Δ(γ)`: the set of all indecomposable roots in `Φ⁺(γ)` (§10.1, p. 48). -/
def baseOfRegular (γ : E) : Set E :=
  {α | R.IsIndecomposable γ α}

/-- The **Weyl chamber** `C(γ)` containing a regular vector `γ`: the set of regular vectors on the
same side of every reflecting hyperplane `P_α` as `γ` (§10.1, p. 49). Below
(`weylChamber_eq_connectedComponentIn`) we prove this equals the connected component of
`E \ ⋃_{α ∈ Φ} P_α` containing `γ`. -/
def weylChamber (γ : E) : Set E :=
  {x : E | R.IsRegular x ∧ ∀ α ∈ R.Φ, 0 < ⟪γ, α⟫ ↔ 0 < ⟪x, α⟫}

/-- The **fundamental Weyl chamber** `C(Δ) = {x ∈ E | ∀ α ∈ Δ, (x, α) > 0}` (§10.1, p. 49). -/
def fundamentalWeylChamber (Δ : Set E) : Set E :=
  let _ := R
  {x : E | ∀ α ∈ Δ, 0 < ⟪x, α⟫}

/-- The **closed fundamental Weyl chamber** `{x ∈ E | ∀ α ∈ Δ, (x, α) ≥ 0}` (§10.3, p. 52). -/
def closedFundamentalWeylChamber (Δ : Set E) : Set E :=
  let _ := R
  {x : E | ∀ α ∈ Δ, 0 ≤ ⟪x, α⟫}

lemma toMathlibBase_dominantChamber {Δ : Set E} (hΔ : R.IsBase Δ) :
    RootPairing.dominantChamber R.toRootPairing (R.toMathlibBase hΔ) =
      R.closedFundamentalWeylChamber Δ := by
  ext x
  simp only [RootPairing.mem_dominantChamber, closedFundamentalWeylChamber, Set.mem_ofPred_eq,
    toRootPairing_coroot', mem_toMathlibBase_support]
  constructor
  · intro h α hα
    have hx := h ⟨α, hΔ.1 hα⟩ hα
    have hpos : 0 < ⟪α, α⟫ := real_inner_self_pos.mpr (R.ne_zero (hΔ.1 hα))
    rw [cartanBracket, div_nonneg_iff] at hx
    rcases hx with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  · intro h α hα
    have hx := h α.1 hα
    have hpos : 0 < ⟪α.1, α.1⟫ := real_inner_self_pos.mpr (R.ne_zero α.2)
    rw [cartanBracket]
    exact div_nonneg (by linarith) hpos.le

lemma toMathlibBase_openDominantChamber {Δ : Set E} (hΔ : R.IsBase Δ) :
    RootPairing.openDominantChamber R.toRootPairing (R.toMathlibBase hΔ) =
      R.fundamentalWeylChamber Δ := by
  ext x
  simp only [RootPairing.mem_openDominantChamber, fundamentalWeylChamber, Set.mem_ofPred_eq,
    toRootPairing_coroot', mem_toMathlibBase_support]
  constructor
  · intro h α hα
    have hx := h ⟨α, hΔ.1 hα⟩ hα
    have hpos : 0 < ⟪α, α⟫ := real_inner_self_pos.mpr (R.ne_zero (hΔ.1 hα))
    rw [cartanBracket, div_pos_iff_of_pos_right hpos] at hx
    linarith
  · intro h α hα
    have hx := h α.1 hα
    have hpos : 0 < ⟪α.1, α.1⟫ := real_inner_self_pos.mpr (R.ne_zero α.2)
    rw [cartanBracket, div_pos_iff_of_pos_right hpos]
    linarith

/-- For any regular `γ`, `R.weylChamber γ` is literally the topological connected component of
`{x : E | R.IsRegular x} = E \ ⋃_{α ∈ Φ} P_α` containing `γ` (§10.1, p. 49). -/
theorem weylChamber_eq_connectedComponentIn {γ : E} (hγ : R.IsRegular γ) :
    R.weylChamber γ = connectedComponentIn {x : E | R.IsRegular x} γ := by
  have hγ_mem : γ ∈ R.weylChamber γ := ⟨hγ, fun _ _ => Iff.rfl⟩
  have hsub_reg : R.weylChamber γ ⊆ {x : E | R.IsRegular x} := fun _ hx => hx.1
  have hconv : Convex ℝ (R.weylChamber γ) := by
    intro x hx y hy a b ha hb hab
    have hsign : ∀ α ∈ R.Φ, (0 < ⟪γ, α⟫ → 0 < ⟪a • x + b • y, α⟫) ∧
        (⟪γ, α⟫ < 0 → ⟪a • x + b • y, α⟫ < 0) := by
      intro α hα
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      constructor
      · intro hpos
        have hxpos : 0 < ⟪x, α⟫ := (hx.2 α hα).mp hpos
        have hypos : 0 < ⟪y, α⟫ := (hy.2 α hα).mp hpos
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          rw [hb1]; linarith
        · nlinarith
      · intro hneg
        have hxneg : ⟪x, α⟫ < 0 := lt_of_le_of_ne (le_of_not_gt fun h =>
          hneg.not_ge (le_of_lt ((hx.2 α hα).mpr h))) (hx.1 α hα)
        have hyneg : ⟪y, α⟫ < 0 := lt_of_le_of_ne (le_of_not_gt fun h =>
          hneg.not_ge (le_of_lt ((hy.2 α hα).mpr h))) (hy.1 α hα)
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          rw [hb1]; linarith
        · nlinarith
    refine ⟨fun α hα => ?_, fun α hα => ?_⟩
    · rcases lt_or_gt_of_ne (hγ α hα) with h | h
      · exact ((hsign α hα).2 h).ne
      · exact ((hsign α hα).1 h).ne'
    · constructor
      · exact (hsign α hα).1
      · intro hpos
        rcases lt_or_gt_of_ne (hγ α hα) with h | h
        · exfalso; linarith [(hsign α hα).2 h]
        · exact h
  apply Set.Subset.antisymm
  · exact hconv.isPreconnected.subset_connectedComponentIn hγ_mem hsub_reg
  · intro x hx
    have hcomp_sub : connectedComponentIn {z : E | R.IsRegular z} γ ⊆ {z : E | R.IsRegular z} :=
      connectedComponentIn_subset _ _
    refine ⟨hcomp_sub hx, fun α hα => ?_⟩
    -- Continuous map `f(z) = ⟪z, α⟫` sends the connected component into `ℝ \ {0}`, so its sign is constant!
    have hpre : IsPreconnected ((fun z : E => ⟪z, α⟫) '' connectedComponentIn {z : E | R.IsRegular z} γ) :=
      isPreconnected_connectedComponentIn.image _ (Continuous.inner continuous_id continuous_const).continuousOn
    have hγ_img : ⟪γ, α⟫ ∈ (fun z : E => ⟪z, α⟫) '' connectedComponentIn {z : E | R.IsRegular z} γ :=
      ⟨γ, mem_connectedComponentIn hγ, rfl⟩
    have hx_img : ⟪x, α⟫ ∈ (fun z : E => ⟪z, α⟫) '' connectedComponentIn {z : E | R.IsRegular z} γ :=
      ⟨x, hx, rfl⟩
    have hne0 : (0 : ℝ) ∉ (fun z : E => ⟪z, α⟫) '' connectedComponentIn {z : E | R.IsRegular z} γ := by
      rintro ⟨z, hz, hz0⟩; exact hcomp_sub hz α hα hz0
    have hord := hpre.ordConnected
    constructor
    · intro hγpos
      by_contra hxle
      push Not at hxle
      have h0mem : (0 : ℝ) ∈ Set.Icc ⟪x, α⟫ ⟪γ, α⟫ := ⟨hxle, le_of_lt hγpos⟩
      exact hne0 (hord.out hx_img hγ_img h0mem)
    · intro hxpos
      by_contra hγle
      push Not at hγle
      have h0mem : (0 : ℝ) ∈ Set.Icc ⟪γ, α⟫ ⟪x, α⟫ := ⟨hγle, le_of_lt hxpos⟩
      exact hne0 (hord.out hγ_img hx_img h0mem)

/-- Step 1–4 of Humphreys's proof of Theorem' 10.1 (p. 48): for any regular `γ : E`,
`Δ(γ)` (the indecomposable roots in `Φ⁺(γ)`) is a base of `Φ`, with `Φ⁺(Δ(γ)) = Φ⁺(γ)`. -/
theorem isBase_baseOfRegular {γ : E} (hγ : R.IsRegular γ) :
    R.IsBase (R.baseOfRegular γ) ∧ R.posRoots (R.baseOfRegular γ) = R.posRootsOf γ := by
  have hsub : R.baseOfRegular γ ⊆ R.Φ := fun _ h => h.1.1
  -- Step 1: Every `α ∈ Φ⁺(γ)` is in `AddSubmonoid.closure (R.baseOfRegular γ)`.
  have hstep1 : ∀ α ∈ R.posRootsOf γ, α ∈ AddSubmonoid.closure (R.baseOfRegular γ) := by
    by_contra hcontra
    push Not at hcontra
    let bad : Set E := {α ∈ R.posRootsOf γ | α ∉ AddSubmonoid.closure (R.baseOfRegular γ)}
    have hbad_fin : bad.Finite := R.finite.subset (fun _ h => h.1.1)
    have hbad_ne : bad.Nonempty := by rcases hcontra with ⟨α, h1, h2⟩; exact ⟨α, h1, h2⟩
    obtain ⟨α, hα_bad, hα_min⟩ := hbad_fin.exists_minimalFor (fun v => ⟪γ, v⟫) bad hbad_ne
    have hα_pos : α ∈ R.posRootsOf γ := hα_bad.1
    have hα_not : α ∉ AddSubmonoid.closure (R.baseOfRegular γ) := hα_bad.2
    have hα_decomp : ¬ R.IsIndecomposable γ α := fun hi =>
      hα_not (AddSubmonoid.subset_closure hi)
    simp only [IsIndecomposable, hα_pos, true_and, not_forall, Classical.not_not] at hα_decomp
    rcases hα_decomp with ⟨β₁, hβ₁, β₂, hβ₂, hsum⟩
    have hlt₁ : ⟪γ, β₁⟫ < ⟪γ, α⟫ := by rw [hsum, inner_add_right]; linarith [hβ₂.2]
    have hlt₂ : ⟪γ, β₂⟫ < ⟪γ, α⟫ := by rw [hsum, inner_add_right]; linarith [hβ₁.2]
    have hmem₁ : β₁ ∈ AddSubmonoid.closure (R.baseOfRegular γ) := by
      by_contra hn
      have := hα_min ⟨hβ₁, hn⟩ hlt₁.le
      linarith
    have hmem₂ : β₂ ∈ AddSubmonoid.closure (R.baseOfRegular γ) := by
      by_contra hn
      have := hα_min ⟨hβ₂, hn⟩ hlt₂.le
      linarith
    exact hα_not (hsum ▸ AddSubmonoid.add_mem _ hmem₁ hmem₂)
  -- Step 2: Distinct elements of `Δ(γ)` have `(α, β) ≤ 0`.
  have hstep2 : ∀ α ∈ R.baseOfRegular γ, ∀ β ∈ R.baseOfRegular γ, α ≠ β → ⟪α, β⟫ ≤ 0 := by
    intro α hα β hβ hne
    by_contra hpos
    push Not at hpos
    have hneg : β ≠ -α := by
      intro heq; rw [heq, inner_neg_right] at hpos
      have := real_inner_self_pos.mpr (R.ne_zero hα.1.1); linarith
    have hsub_mem : α - β ∈ R.Φ := (R.lemma_9_4 hα.1.1 hβ.1.1 hne.symm hneg).1 hpos
    rcases lt_or_gt_of_ne (hγ (α - β) hsub_mem) with hlt | hgt
    · have hba : β - α ∈ R.posRootsOf γ := by
        refine ⟨by simpa [neg_sub] using R.neg_mem hsub_mem, ?_⟩
        rw [show β - α = -(α - β) by abel, inner_neg_right]; linarith
      exact hβ.2 (β - α) hba α hα.1 (by abel)
    · have hab : α - β ∈ R.posRootsOf γ := ⟨hsub_mem, hgt⟩
      exact hα.2 (α - β) hab β hβ.1 (by abel)
  -- Step 3: `Δ(γ)` is linearly independent over `ℝ`.
  have hstep3 : LinearIndepOn ℝ (fun x : E => x) (R.baseOfRegular γ) := by
    classical
    have hfin : (R.baseOfRegular γ).Finite := R.finite.subset hsub
    have : Fintype (R.baseOfRegular γ) := hfin.fintype
    change LinearIndepOn ℝ id (R.baseOfRegular γ)
    rw [← linearIndependent_subtype_iff]
    rw [Fintype.linearIndependent_iff]
    intro c hc
    -- Split `c = c_+ - c_-` into positive and negative parts!
    let P : Finset (R.baseOfRegular γ) := Finset.univ.filter (fun α => 0 < c α)
    let N : Finset (R.baseOfRegular γ) := Finset.univ.filter (fun α => c α < 0)
    let v : E := ∑ α ∈ P, c α • α.1
    have hv_eq : v = ∑ β ∈ N, (-c β) • β.1 := by
      have htot : ∑ α : R.baseOfRegular γ, c α • α.1 =
          ∑ α ∈ P, c α • α.1 + ∑ β ∈ N, c β • β.1 := by
        have hdisj : Disjoint P N := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
        rw [← Finset.sum_union hdisj]
        refine (Finset.sum_subset (Finset.subset_univ _) fun α _ hnot => ?_).symm
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, P, N] at hnot
        push Not at hnot
        have hc0 : c α = 0 := by linarith
        simp [hc0]
      rw [htot] at hc
      have h1 : v = -(∑ β ∈ N, c β • β.1) := eq_neg_of_add_eq_zero_left hc
      rw [h1, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun β _ => by rw [neg_smul]
    have hvv_le : ⟪v, v⟫ ≤ 0 := by
      have hinner : ⟪v, v⟫ = ⟪∑ α ∈ P, c α • α.1, ∑ β ∈ N, (-c β) • β.1⟫ := by
        nth_rw 2 [hv_eq]
      rw [hinner, sum_inner]
      refine Finset.sum_nonpos fun α hα => ?_
      rw [inner_sum]
      refine Finset.sum_nonpos fun β hβ => ?_
      rw [real_inner_smul_left, real_inner_smul_right]
      have hαp : 0 < c α := (Finset.mem_filter.mp hα).2
      have hβn : c β < 0 := (Finset.mem_filter.mp hβ).2
      have hne : α.1 ≠ β.1 := by intro heq; have : α = β := Subtype.ext heq; subst this; linarith
      have hin : ⟪α.1, β.1⟫ ≤ 0 := hstep2 α.1 α.2 β.1 β.2 hne
      exact mul_nonpos_of_nonneg_of_nonpos hαp.le (mul_nonpos_of_nonneg_of_nonpos (by linarith) hin)
    have hv0 : v = 0 := inner_self_eq_zero.mp (le_antisymm hvv_le real_inner_self_nonneg)
    have hγv : ⟪γ, v⟫ = 0 := by rw [hv0, inner_zero_right]
    have hP_zero : ∀ α ∈ P, c α = 0 := by
      intro α hα
      exfalso
      have hsum_pos : 0 < ∑ x ∈ P, c x * ⟪γ, x.1⟫ := by
        refine Finset.sum_pos' (fun x hx => ?_) ⟨α, hα, ?_⟩
        · exact mul_nonneg (le_of_lt (Finset.mem_filter.mp hx).2) (le_of_lt x.2.1.2)
        · exact mul_pos (Finset.mem_filter.mp hα).2 α.2.1.2
      have hsum_eq : ⟪γ, v⟫ = ∑ x ∈ P, c x * ⟪γ, x.1⟫ := by
        simp only [v, inner_sum, real_inner_smul_right]
      linarith
    have hN_zero : ∀ β ∈ N, c β = 0 := by
      intro β hβ
      exfalso
      have hsum_pos : 0 < ∑ x ∈ N, (-c x) * ⟪γ, x.1⟫ := by
        refine Finset.sum_pos' (fun x hx => ?_) ⟨β, hβ, ?_⟩
        · exact mul_nonneg (by linarith [(Finset.mem_filter.mp hx).2]) (le_of_lt x.2.1.2)
        · exact mul_pos (by linarith [(Finset.mem_filter.mp hβ).2]) β.2.1.2
      have hsum_eq : ⟪γ, v⟫ = ∑ x ∈ N, (-c x) * ⟪γ, x.1⟫ := by
        rw [hv_eq]; simp only [inner_sum, real_inner_smul_right]
      linarith
    intro α
    rcases lt_trichotomy (c α) 0 with hlt | heq | hgt
    · exact hN_zero α (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    · exact heq
    · exact hP_zero α (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
  -- Step 4: Every root is in `closure Δ(γ)` or `-closure Δ(γ)`, and `Δ(γ)` spans `E`.
  have hB2 : ∀ β ∈ R.Φ, β ∈ AddSubmonoid.closure (R.baseOfRegular γ) ∨
      -β ∈ AddSubmonoid.closure (R.baseOfRegular γ) := by
    intro β hβ
    rcases lt_or_gt_of_ne (hγ β hβ) with hlt | hgt
    · right
      exact hstep1 (-β) ⟨R.neg_mem hβ, by rw [inner_neg_right]; linarith⟩
    · left
      exact hstep1 β ⟨hβ, hgt⟩
  have hspan : Submodule.span ℝ (R.baseOfRegular γ) = ⊤ := by
    rw [eq_top_iff, ← R.span_eq_top, Submodule.span_le]
    intro β hβ
    have hcl_sub : (AddSubmonoid.closure (R.baseOfRegular γ) : Set E) ⊆
        Submodule.span ℝ (R.baseOfRegular γ) := by
      intro x hx
      refine AddSubmonoid.closure_induction (fun y hy => Submodule.subset_span hy)
        (Submodule.zero_mem _) (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb) hx
    rcases hB2 β hβ with h | h
    · exact hcl_sub h
    · have := Submodule.neg_mem _ (hcl_sub h); simpa using this
  have hbase : R.IsBase (R.baseOfRegular γ) := ⟨hsub, hstep3, hspan, hB2⟩
  refine ⟨hbase, ?_⟩
  ext β
  constructor
  · rintro ⟨hβ, hcl⟩
    refine ⟨hβ, ?_⟩
    have hpos_cl : ∀ x ∈ AddSubmonoid.closure (R.baseOfRegular γ), 0 ≤ ⟪γ, x⟫ := by
      intro x hx
      refine AddSubmonoid.closure_induction (fun y hy => le_of_lt hy.1.2)
        (by simp) (fun _ _ _ _ ha hb => by rw [inner_add_right]; linarith) hx
    exact lt_of_le_of_ne (hpos_cl β hcl) (hγ β hβ).symm
  · intro hβ; exact ⟨hβ.1, hstep1 β hβ⟩

/-- For any base `Δ`, every vector `γ ∈ C(Δ)` is regular, satisfies `Φ⁺(γ) = Φ⁺(Δ)`,
`Δ(γ) = Δ`, and `weylChamber γ = C(Δ)`. -/
lemma fundamentalWeylChamber_props {Δ : Set E} (hΔ : R.IsBase Δ) {γ : E}
    (hγ : γ ∈ R.fundamentalWeylChamber Δ) :
    R.IsRegular γ ∧ R.posRootsOf γ = R.posRoots Δ ∧
      R.baseOfRegular γ = Δ ∧ R.weylChamber γ = R.fundamentalWeylChamber Δ := by
  haveI : Finite R.Φ := R.finite.to_subtype
  have hpos_gt : ∀ β ∈ R.posRoots Δ, 0 < ⟪γ, β⟫ := by
    intro β hβ
    have hcl : ∀ x ∈ AddSubmonoid.closure Δ, x ≠ 0 → 0 < ⟪γ, x⟫ := by
      intro x hx
      refine AddSubmonoid.closure_induction (fun y hy _ => hγ y hy)
        (fun h => absurd rfl h) (fun a b ha hb iha ihb hab => ?_) hx
      rw [inner_add_right]
      by_cases ha0 : a = 0
      · subst ha0; simp only [zero_add] at hab ⊢; simp [ihb hab]
      · by_cases hb0 : b = 0
        · subst hb0; simp only [add_zero] at hab ⊢; simp [iha hab]
        · linarith [iha ha0, ihb hb0]
    exact hcl β hβ.2 (R.ne_zero hβ.1)
  have hreg : R.IsRegular γ := by
    intro β hβ
    rcases hΔ.2.2.2 β hβ with h | h
    · exact (hpos_gt β ⟨hβ, h⟩).ne'
    · have h1 := hpos_gt (-β) ⟨R.neg_mem hβ, h⟩
      rw [inner_neg_right] at h1; linarith
  have hpos_eq : R.posRootsOf γ = R.posRoots Δ := by
    ext β
    constructor
    · intro hβ
      rcases hΔ.2.2.2 β hβ.1 with h | h
      · exact ⟨hβ.1, h⟩
      · exfalso
        have h1 := hpos_gt (-β) ⟨R.neg_mem hβ.1, h⟩
        rw [inner_neg_right] at h1; linarith [hβ.2]
    · intro hβ; exact ⟨hβ.1, hpos_gt β hβ⟩
  have hbase_eq : R.baseOfRegular γ = Δ := by
    ext α
    simp only [baseOfRegular, Set.mem_ofPred_eq, IsIndecomposable, hpos_eq]
    constructor
    · rintro ⟨hαpos, hind⟩
      have hαΦ := hαpos.1
      have hsupp := (TauCeti.mem_support_iff_isPos_and_forall_ne_add (P := R.toRootPairing)
        (b := R.toMathlibBase hΔ) (i := ⟨α, hαΦ⟩)).mpr
        ⟨(R.toMathlibBase_isPos_iff hΔ ⟨α, hαΦ⟩).mpr hαpos, fun j k hj hk =>
          hind j.1 ((R.toMathlibBase_isPos_iff hΔ j).mp hj)
            k.1 ((R.toMathlibBase_isPos_iff hΔ k).mp hk)⟩
      exact (R.mem_toMathlibBase_support hΔ ⟨α, hαΦ⟩).mp hsupp
    · intro hα
      have hsupp : (⟨α, hΔ.1 hα⟩ : R.Φ) ∈ (R.toMathlibBase hΔ).support :=
        (R.mem_toMathlibBase_support hΔ _).mpr hα
      obtain ⟨hpos, hind⟩ := (TauCeti.mem_support_iff_isPos_and_forall_ne_add
        (P := R.toRootPairing) (b := R.toMathlibBase hΔ) (i := ⟨α, hΔ.1 hα⟩)).mp hsupp
      refine ⟨(R.toMathlibBase_isPos_iff hΔ _).mp hpos, fun β₁ hβ₁ β₂ hβ₂ => ?_⟩
      exact hind ⟨β₁, hβ₁.1⟩ ⟨β₂, hβ₂.1⟩
        ((R.toMathlibBase_isPos_iff hΔ ⟨β₁, hβ₁.1⟩).mpr hβ₁)
        ((R.toMathlibBase_isPos_iff hΔ ⟨β₂, hβ₂.1⟩).mpr hβ₂)
  have hchamber_eq : R.weylChamber γ = R.fundamentalWeylChamber Δ := by
    ext x
    constructor
    · rintro ⟨_, hiff⟩ α hα
      exact (hiff α (hΔ.1 hα)).mp (hγ α hα)
    · intro hx
      have hpos_x : ∀ β ∈ R.posRoots Δ, 0 < ⟪x, β⟫ := by
        intro β hβ
        have hcl : ∀ y ∈ AddSubmonoid.closure Δ, y ≠ 0 → 0 < ⟪x, y⟫ := by
          intro y hy
          refine AddSubmonoid.closure_induction (fun z hz _ => hx z hz)
            (fun h => absurd rfl h) (fun a b ha hb iha ihb hab => ?_) hy
          rw [inner_add_right]
          by_cases ha0 : a = 0
          · subst ha0; simp only [zero_add] at hab ⊢; simp [ihb hab]
          · by_cases hb0 : b = 0
            · subst hb0; simp only [add_zero] at hab ⊢; simp [iha hab]
            · linarith [iha ha0, ihb hb0]
        exact hcl β hβ.2 (R.ne_zero hβ.1)
      refine ⟨fun β hβ => ?_, fun β hβ => ?_⟩
      · rcases hΔ.2.2.2 β hβ with h | h
        · exact (hpos_x β ⟨hβ, h⟩).ne'
        · have h1 := hpos_x (-β) ⟨R.neg_mem hβ, h⟩
          rw [inner_neg_right] at h1; linarith
      · constructor
        · intro h1; exact hpos_x β (by rw [← hpos_eq]; exact ⟨hβ, h1⟩)
        · intro h1
          rcases hΔ.2.2.2 β hβ with h | h
          · exact hpos_gt β ⟨hβ, h⟩
          · exfalso
            have h2 := hpos_x (-β) ⟨R.neg_mem hβ, h⟩
            rw [inner_neg_right] at h2; linarith
  exact ⟨hreg, hpos_eq, hbase_eq, hchamber_eq⟩

/-- Every base `Δ` has a nonempty fundamental Weyl chamber `C(Δ)` (witnessed by `2ρ` / dual sum). -/
lemma fundamentalWeylChamber_nonempty {Δ : Set E} (hΔ : R.IsBase Δ) :
    (R.fundamentalWeylChamber Δ).Nonempty := by
  haveI : Finite R.Φ := R.finite.to_subtype
  obtain ⟨γ, hγ⟩ := TauCeti.openDominantChamber_nonempty R.toRootPairing (R.toMathlibBase hΔ)
  rw [R.toMathlibBase_openDominantChamber hΔ] at hγ
  exact ⟨γ, hγ⟩

/-- **Theorem' 10.1** (Humphreys §10.1, pp. 48–49):
1. For every regular `γ ∈ E`, `Δ(γ)` is a base of `Φ`.
2. Every base `Δ` of `Φ` has the form `Δ = Δ(γ)` for some regular `γ ∈ E` (indeed for every `γ ∈ C(Δ)`).
3. Weyl chambers `C(γ)` are in bijection with bases via `Δ ↦ C(Δ)` (with `C(Δ(γ)) = C(γ)` and
   `C(Δ₁) = C(Δ₂) ↔ Δ₁ = Δ₂`).
4. `W` (and in fact any orthogonal automorphism `σ ∈ O(E) ∩ Aut Φ`) acts equivariantly:
   `σ '' Δ(γ) = Δ(σ γ)` and `σ '' C(Δ) = C(σ '' Δ)`. -/
theorem theorem_10_1_prime :
    (∀ γ : E, R.IsRegular γ → R.IsBase (R.baseOfRegular γ)) ∧
    (∀ Δ : Set E, R.IsBase Δ → ∃ γ : E, R.IsRegular γ ∧ Δ = R.baseOfRegular γ) ∧
    (∀ γ : E, R.IsRegular γ → R.fundamentalWeylChamber (R.baseOfRegular γ) = R.weylChamber γ) ∧
    (∀ Δ₁ Δ₂ : Set E, R.IsBase Δ₁ → R.IsBase Δ₂ →
      (R.fundamentalWeylChamber Δ₁ = R.fundamentalWeylChamber Δ₂ ↔ Δ₁ = Δ₂)) ∧
    (∀ w ∈ R.weylGroup,
      (∀ γ : E, R.IsRegular γ → (w : E → E) '' R.baseOfRegular γ = R.baseOfRegular (w γ)) ∧
      (∀ Δ : Set E, (w : E → E) '' R.fundamentalWeylChamber Δ =
        R.fundamentalWeylChamber ((w : E → E) '' Δ))) := by
  refine ⟨fun γ hγ => (R.isBase_baseOfRegular hγ).1, ?_, ?_, ?_, ?_⟩
  · intro Δ hΔ
    obtain ⟨γ, hγ⟩ := R.fundamentalWeylChamber_nonempty hΔ
    obtain ⟨hreg, _, hbase, _⟩ := R.fundamentalWeylChamber_props hΔ hγ
    exact ⟨γ, hreg, hbase.symm⟩
  · intro γ hγ
    obtain ⟨hΔ, hpos⟩ := R.isBase_baseOfRegular hγ
    have hγC : γ ∈ R.fundamentalWeylChamber (R.baseOfRegular γ) := fun α hα => hα.1.2
    exact (R.fundamentalWeylChamber_props hΔ hγC).2.2.2.symm
  · intro Δ₁ Δ₂ hΔ₁ hΔ₂
    constructor
    · intro hEq
      obtain ⟨γ, hγ⟩ := R.fundamentalWeylChamber_nonempty hΔ₁
      have h1 := (R.fundamentalWeylChamber_props hΔ₁ hγ).2.2.1
      have h2 := (R.fundamentalWeylChamber_props hΔ₂ (hEq ▸ hγ)).2.2.1
      exact h1.symm.trans h2
    · rintro rfl; rfl
  · intro w hw
    have horth := R.weylGroup_inner hw
    have hmaps := R.weylGroup_mapsTo hw
    have hmaps_inv := R.weylGroup_mapsTo (R.weylGroup.inv_mem hw)
    constructor
    · intro γ hγ
      have hpos_img : (w : E → E) '' R.posRootsOf γ = R.posRootsOf (w γ) := by
        ext x
        simp only [Set.mem_image, posRootsOf, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨α, ⟨hαΦ, hαpos⟩, rfl⟩
          exact ⟨hmaps α hαΦ, by rw [horth]; exact hαpos⟩
        · rintro ⟨hxΦ, hxpos⟩
          refine ⟨w.symm x, ⟨hmaps_inv x hxΦ, ?_⟩, w.apply_symm_apply x⟩
          have := horth γ (w.symm x)
          rw [w.apply_symm_apply] at this
          linarith
      ext x
      simp only [Set.mem_image, baseOfRegular, Set.mem_ofPred_eq, IsIndecomposable]
      constructor
      · rintro ⟨α, ⟨hαpos, hind⟩, rfl⟩
        refine ⟨hpos_img ▸ ⟨α, hαpos, rfl⟩, fun β₁ hβ₁ β₂ hβ₂ hsum => ?_⟩
        rw [← hpos_img] at hβ₁ hβ₂
        rcases hβ₁ with ⟨u₁, hu₁, rfl⟩
        rcases hβ₂ with ⟨u₂, hu₂, rfl⟩
        rw [← map_add] at hsum
        exact hind u₁ hu₁ u₂ hu₂ (w.injective hsum)
      · rintro ⟨hxpos, hind⟩
        have hx' := hpos_img.symm ▸ hxpos
        rcases hx' with ⟨α, hαpos, rfl⟩
        refine ⟨α, ⟨hαpos, fun β₁ hβ₁ β₂ hβ₂ hsum => ?_⟩, rfl⟩
        exact hind (w β₁) (hpos_img ▸ ⟨β₁, hβ₁, rfl⟩) (w β₂) (hpos_img ▸ ⟨β₂, hβ₂, rfl⟩)
          (by rw [hsum, map_add])
    · intro Δ
      ext x
      simp only [Set.mem_image, fundamentalWeylChamber, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨y, hy, rfl⟩ _ ⟨α, hα, rfl⟩
        rw [horth]; exact hy α hα
      · intro hx
        refine ⟨w.symm x, fun α hα => ?_, w.apply_symm_apply x⟩
        have := horth (w.symm x) α
        rw [w.apply_symm_apply] at this
        rw [← this]
        exact hx (w α) ⟨α, hα, rfl⟩

end Sec10_1

/-! ## §10.2 Simple reflections, Weyl vector `δ`, and exchange condition (pp. 50–51) -/

section Sec10_2

/-- **Lemma 10.2A** (Humphreys §10.2, p. 50):
If `α ∈ Φ⁺ \ Δ`, then `α - β ∈ Φ⁺` for some `β ∈ Δ`. -/
theorem lemma_10_2A {Δ : Set E} (hΔ : R.IsBase Δ) {α : E}
    (hα : α ∈ R.posRoots Δ) (hnot : α ∉ Δ) :
    ∃ β ∈ Δ, α - β ∈ R.posRoots Δ := by
  haveI : Finite R.Φ := R.finite.to_subtype
  let b := R.toMathlibBase hΔ
  let a : R.Φ := ⟨α, hα.1⟩
  have ha_pos : b.IsPos a := (R.toMathlibBase_isPos_iff hΔ a).mpr hα
  obtain ⟨j, hj_supp, hpos⟩ := ha_pos.exists_mem_support_pos_pairingIn
  have hjΔ : j.1 ∈ Δ := (R.mem_toMathlibBase_support hΔ j).mp hj_supp
  have hne : a ≠ j := by
    intro h
    have heq : α = j.1 := congrArg Subtype.val h
    exact hnot (heq ▸ hjΔ)
  have hpos' : 0 < R.toRootPairing.pairingIn ℤ a j :=
    (R.toRootPairing_pairingIn_pos_iff a j).mpr (by
      rw [real_inner_comm]
      exact (R.toRootPairing_pairingIn_pos_iff j a).mp hpos)
  obtain ⟨k, hk⟩ := R.toRootPairing.root_sub_root_mem_of_pairingIn_pos hpos' hne
  have hk_pos : b.IsPos k := ha_pos.sub hj_supp hk
  refine ⟨j.1, hjΔ, ?_⟩
  have hk_eq : k.1 = α - j.1 := hk
  rw [← hk_eq]
  exact (R.toMathlibBase_isPos_iff hΔ k).mp hk_pos

/-- **Corollary 10.2A** (Humphreys §10.2, p. 50):
Each `β ∈ Φ⁺` can be written in the form `α₁ + … + α_k` (`k ≥ 1`, `α_i ∈ Δ`, not necessarily
distinct) such that each partial sum `α₁ + … + α_i` is a root (indeed in `Φ⁺`). -/
theorem corollary_10_2A {Δ : Set E} (hΔ : R.IsBase Δ) {β : E} (hβ : β ∈ R.posRoots Δ) :
    ∃ l : List E, l ≠ [] ∧ (∀ α ∈ l, α ∈ Δ) ∧ l.sum = β ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ l.length → (l.take k).sum ∈ R.posRoots Δ := by
  haveI : Finite R.Φ := R.finite.to_subtype
  let b := R.toMathlibBase hΔ
  have hmain : ∀ n : ℕ, ∀ β : E, (hβ : β ∈ R.posRoots Δ) →
      R.rootHeight hΔ β = (n : ℤ) →
      ∃ l : List E, l ≠ [] ∧ (∀ α ∈ l, α ∈ Δ) ∧ l.sum = β ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ l.length → (l.take k).sum ∈ R.posRoots Δ := by
    intro n
    induction n with
    | zero =>
      intro β hβ hht
      exfalso
      rw [R.rootHeight_of_mem hΔ hβ.1] at hht
      exact b.height_ne_zero ⟨β, hβ.1⟩ hht
    | succ d ih =>
      intro β hβ hht
      by_cases hβΔ : β ∈ Δ
      · refine ⟨[β], by simp, by simp [hβΔ], by simp, fun k hk1 hk2 => ?_⟩
        have hk : k = 1 := by simp at hk2; omega
        subst hk; simpa using hβ
      · obtain ⟨α, hαΔ, hsub⟩ := R.lemma_10_2A hΔ hβ hβΔ
        have hht_sub : R.rootHeight hΔ (β - α) = (d : ℤ) := by
          rw [R.rootHeight_of_mem hΔ hsub.1]
          have h1 : b.height ⟨β - α, hsub.1⟩ = b.height ⟨β, hβ.1⟩ - b.height ⟨α, hΔ.1 hαΔ⟩ :=
            b.height_sub (i := ⟨β, hβ.1⟩) (j := ⟨α, hΔ.1 hαΔ⟩) (k := ⟨β - α, hsub.1⟩) rfl
          have h2 : b.height ⟨α, hΔ.1 hαΔ⟩ = 1 :=
            RootPairing.Base.height_one_of_mem_support
              ((R.mem_toMathlibBase_support hΔ ⟨α, hΔ.1 hαΔ⟩).mpr hαΔ)
          rw [R.rootHeight_of_mem hΔ hβ.1] at hht
          change b.height ⟨β - α, hsub.1⟩ = (d : ℤ)
          change b.height ⟨β, hβ.1⟩ = (d.succ : ℤ) at hht
          omega
        obtain ⟨l, hlne, hlΔ, hlsum, hlpart⟩ := ih (β - α) hsub hht_sub
        refine ⟨l ++ [α], by simp, fun x hx => ?_, ?_, fun k hk1 hk2 => ?_⟩
        · rcases List.mem_append.mp hx with h | h
          · exact hlΔ x h
          · rw [List.mem_singleton.mp h]; exact hαΔ
        · rw [List.sum_append, hlsum, List.sum_singleton, sub_add_cancel]
        · by_cases hk_le : k ≤ l.length
          · rw [List.take_append_of_le_length hk_le]
            exact hlpart k hk1 hk_le
          · have hk_eq : k = l.length + 1 := by simp at hk2; omega
            rw [hk_eq, show l.length + 1 = (l ++ [α]).length by simp, List.take_length,
              List.sum_append, hlsum, List.sum_singleton, sub_add_cancel]
            exact hβ
  have hht_pos : 0 < R.rootHeight hΔ β := by
    rw [R.rootHeight_of_mem hΔ hβ.1]
    exact (R.toMathlibBase_isPos_iff hΔ ⟨β, hβ.1⟩).mpr hβ
  exact hmain (R.rootHeight hΔ β).toNat β hβ (Int.toNat_of_nonneg hht_pos.le).symm

/-- **Lemma 10.2B** (Humphreys §10.2, p. 50):
If `α ∈ Δ`, then `σ_α` permutes the positive roots other than `α` (`Set.BijOn (reflection α) (Φ⁺ \ {α}) (Φ⁺ \ {α})`)
and sends `α` to `-α`. -/
theorem lemma_10_2B {Δ : Set E} (hΔ : R.IsBase Δ) {α : E} (hα : α ∈ Δ) :
    Set.BijOn (reflection α) (R.posRoots Δ \ {α}) (R.posRoots Δ \ {α}) ∧
    reflection α α = -α := by
  haveI : Finite R.Φ := R.finite.to_subtype
  let b := R.toMathlibBase hΔ
  let a : R.Φ := ⟨α, hΔ.1 hα⟩
  have ha : a ∈ b.support := (R.mem_toMathlibBase_support hΔ a).mpr hα
  have hbij := TauCeti.bijOn_reflectionPerm_posRoots_diff_singleton R.toRootPairing b ha
  have hmaps : Set.MapsTo (reflection α) (R.posRoots Δ \ {α}) (R.posRoots Δ \ {α}) := by
    rintro β ⟨hβpos, hβne⟩
    have hmem : (⟨β, hβpos.1⟩ : R.Φ) ∈ TauCeti.posRoots R.toRootPairing b \ {a} :=
      ⟨(R.toMathlibBase_isPos_iff hΔ ⟨β, hβpos.1⟩).mpr hβpos,
        fun h => hβne (congrArg Subtype.val h)⟩
    have himg := hbij.mapsTo hmem
    refine ⟨(R.toMathlibBase_isPos_iff hΔ _).mp himg.1, ?_⟩
    intro heq
    apply himg.2
    exact Subtype.ext heq
  refine ⟨Set.InvOn.bijOn ⟨fun x _ => reflection_involutive α x,
    fun x _ => reflection_involutive α x⟩ hmaps hmaps, reflection_self (R.ne_zero (hΔ.1 hα))⟩

/-- The **Weyl vector** `δ = (1/2) ∑_{β ∈ Φ⁺} β` (§10.2, p. 50). -/
def weylVector (Δ : Set E) : E :=
  (1 / 2 : ℝ) • ∑ β ∈ (R.finite.subset (R.posRoots_subset_roots Δ)).toFinset, β

lemma weylVector_eq_mathlib {Δ : Set E} (hΔ : R.IsBase Δ) :
    R.weylVector Δ = TauCeti.weylVector R.toRootPairing (R.toMathlibBase hΔ) := by
  classical
  haveI : Finite R.Φ := R.finite.to_subtype
  let b := R.toMathlibBase hΔ
  rw [weylVector, TauCeti.weylVector_def, TauCeti.twoWeylVector_def]
  have hinv : (⅟(2 : ℝ)) = (1 / 2 : ℝ) := by norm_num
  rw [hinv]
  congr 1
  have hbij : Set.BijOn (Subtype.val : R.Φ → E)
      (TauCeti.posRootsFinset R.toRootPairing b : Set R.Φ)
      ((R.finite.subset (R.posRoots_subset_roots Δ)).toFinset : Set E) := by
    refine ⟨?_, Subtype.val_injective.injOn, ?_⟩
    · intro x hx
      rw [Finset.mem_coe, TauCeti.mem_posRootsFinset] at hx
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact (R.toMathlibBase_isPos_iff hΔ x).mp hx
    · intro y hy
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hy
      exact ⟨⟨y, hy.1⟩, by
        rw [Finset.mem_coe, TauCeti.mem_posRootsFinset]
        exact (R.toMathlibBase_isPos_iff hΔ ⟨y, hy.1⟩).mpr hy, rfl⟩
  exact (Finset.sum_bij' (fun x _ => x.1)
    (fun y hy => ⟨y, ((R.finite.subset (R.posRoots_subset_roots Δ)).mem_toFinset.mp hy).1⟩)
    (fun x hx => hbij.mapsTo hx)
    (fun y hy => by
      rw [TauCeti.mem_posRootsFinset]
      exact (R.toMathlibBase_isPos_iff hΔ _).mpr
        ((R.finite.subset (R.posRoots_subset_roots Δ)).mem_toFinset.mp hy))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)).symm

/-- **Corollary 10.2B** (Humphreys §10.2, p. 50):
Let `δ = (1/2) ∑_{β ∈ Φ⁺} β`. Then `σ_α(δ) = δ - α` (and `⟨δ, α⟩ = 1`) for all `α ∈ Δ`. -/
theorem corollary_10_2B {Δ : Set E} (hΔ : R.IsBase Δ) {α : E} (hα : α ∈ Δ) :
    reflection α (R.weylVector Δ) = R.weylVector Δ - α ∧
    cartanBracket (R.weylVector Δ) α = 1 := by
  haveI : Finite R.Φ := R.finite.to_subtype
  let b := R.toMathlibBase hΔ
  let a : R.Φ := ⟨α, hΔ.1 hα⟩
  have ha : a ∈ b.support := (R.mem_toMathlibBase_support hΔ a).mpr hα
  rw [R.weylVector_eq_mathlib hΔ]
  constructor
  · have h1 := TauCeti.reflection_weylVector R.toRootPairing b ha
    simpa [toRootPairing_reflection, reflectionEquiv_apply, toRootPairing_root] using h1
  · have h2 := TauCeti.coroot'_weylVector R.toRootPairing b ha
    simpa [toRootPairing_coroot'] using h2

/-- The Weyl-group element spelled by a list of simple roots `[α₁, …, α_k]` (`α_i ∈ Δ`). -/
def simpleWordProd {Δ : Set E} (hΔ : R.IsBase Δ) (l : List Δ) : R.weylGroup :=
  (l.map fun α => ⟨reflectionEquiv α.1, R.reflectionEquiv_mem_weylGroup (hΔ.1 α.2)⟩).prod

@[simp]
lemma simpleWordProd_nil {Δ : Set E} (hΔ : R.IsBase Δ) : R.simpleWordProd hΔ [] = 1 := rfl

@[simp]
lemma simpleWordProd_cons {Δ : Set E} (hΔ : R.IsBase Δ) (α : Δ) (l : List Δ) :
    R.simpleWordProd hΔ (α :: l) =
      ⟨reflectionEquiv α.1, R.reflectionEquiv_mem_weylGroup (hΔ.1 α.2)⟩ * R.simpleWordProd hΔ l := rfl

@[simp]
lemma simpleWordProd_append {Δ : Set E} (hΔ : R.IsBase Δ) (l₁ l₂ : List Δ) :
    R.simpleWordProd hΔ (l₁ ++ l₂) = R.simpleWordProd hΔ l₁ * R.simpleWordProd hΔ l₂ := by
  simp [simpleWordProd]

/-- Conversion between a list of simple roots `l : List Δ` and a TauCeti word `List b.support`. -/
def listToMathlibWord {Δ : Set E} (hΔ : R.IsBase Δ) (l : List Δ) :
    List (R.toMathlibBase hΔ).support :=
  l.map fun α => ⟨⟨α.1, hΔ.1 α.2⟩, (R.mem_toMathlibBase_support hΔ _).mpr α.2⟩

lemma weylGroupEquivMathlib_simpleWordProd {Δ : Set E} (hΔ : R.IsBase Δ) (l : List Δ) :
    R.weylGroupEquivMathlib (R.simpleWordProd hΔ l) =
      TauCeti.wordProd R.toRootPairing (R.toMathlibBase hΔ) (R.listToMathlibWord hΔ l) := by
  induction l with
  | nil => simp [listToMathlibWord]
  | cons α l ih =>
    simp only [simpleWordProd_cons, listToMathlibWord, List.map_cons, map_mul,
      TauCeti.wordProd_cons, ih]
    congr 1
    exact R.weylGroupEquivMathlib_reflection ⟨α.1, hΔ.1 α.2⟩

/-- **Lemma 10.2C** (Humphreys §10.2, p. 50 — Exchange Condition):
Let `α₁, …, α_{t-1}, α_t ∈ Δ` (`l = [α₁, …, α_{t-1}]`), `σ_i = σ_{α_i}`.
If `(σ_1 … σ_{t-1})(α_t) ∈ Φ⁻`, then for some `s < l.length`,
`(σ_1 … σ_{t-1}) σ_t = σ_1 … \widehat{σ_s} … σ_{t-1}` (`simpleWordProd hΔ (l.eraseIdx s)`). -/
theorem lemma_10_2C {Δ : Set E} (hΔ : R.IsBase Δ) (l : List Δ) (α_t : Δ)
    (hneg : (R.simpleWordProd hΔ l).1 α_t.1 ∈ R.negRoots Δ) :
    ∃ s < l.length,
      R.simpleWordProd hΔ l * ⟨reflectionEquiv α_t.1, R.reflectionEquiv_mem_weylGroup (hΔ.1 α_t.2)⟩ =
        R.simpleWordProd hΔ (l.eraseIdx s) := by
  haveI : Finite R.Φ := R.finite.to_subtype
  let b := R.toMathlibBase hΔ
  let k : R.Φ := ⟨α_t.1, hΔ.1 α_t.2⟩
  have hk_pos : b.IsPos k :=
    RootPairing.Base.isPos_of_mem_support ((R.mem_toMathlibBase_support hΔ k).mpr α_t.2)
  have hneg_m : ¬ b.IsPos (R.toRootPairing.weylGroupToPerm
      (TauCeti.wordProd R.toRootPairing b (R.listToMathlibWord hΔ l)) k) := by
    rw [← R.weylGroupEquivMathlib_simpleWordProd hΔ l, R.toMathlibBase_not_isPos_iff hΔ]
    simpa [k] using hneg
  obtain ⟨s, hs_lt, hs_eq⟩ := TauCeti.exists_wordProd_eraseIdx_eq_mul_ofIdx R.toRootPairing b
    hk_pos (R.listToMathlibWord hΔ l) hneg_m
  refine ⟨s, by simpa [listToMathlibWord] using hs_lt, ?_⟩
  apply R.weylGroupEquivMathlib.injective
  rw [map_mul, R.weylGroupEquivMathlib_simpleWordProd hΔ l,
    R.weylGroupEquivMathlib_simpleWordProd hΔ (l.eraseIdx s),
    R.weylGroupEquivMathlib_reflection k]
  have herase : R.listToMathlibWord hΔ (l.eraseIdx s) = (R.listToMathlibWord hΔ l).eraseIdx s := by
    simp [listToMathlibWord, List.eraseIdx_map]
  rw [herase, hs_eq]

/-- **Corollary 10.2C** (Humphreys §10.2, p. 50):
If `σ = σ_1 … σ_t` (`l` nonempty) is a reduced (minimal-length) expression for `σ ∈ W` in simple
reflections (`α_t = l.getLast hlne`), then `σ(α_t) ∈ Φ⁻`. -/
theorem corollary_10_2C {Δ : Set E} (hΔ : R.IsBase Δ) (l : List Δ) (hlne : l ≠ [])
    (hmin : ∀ l' : List Δ, R.simpleWordProd hΔ l' = R.simpleWordProd hΔ l → l.length ≤ l'.length) :
    (R.simpleWordProd hΔ l).1 (l.getLast hlne).1 ∈ R.negRoots Δ := by
  haveI : Finite R.Φ := R.finite.to_subtype
  rcases List.eq_nil_or_concat l with rfl | ⟨l₁, α_t, rfl⟩
  · exact absurd rfl hlne
  have hlast : (l₁.concat α_t).getLast hlne = α_t := by
    simp only [List.concat_eq_append, List.getLast_append_singleton]
  rw [hlast]
  rw [List.concat_eq_append] at hmin ⊢
  have hprod : R.simpleWordProd hΔ (l₁ ++ [α_t]) =
      R.simpleWordProd hΔ l₁ * ⟨reflectionEquiv α_t.1, R.reflectionEquiv_mem_weylGroup (hΔ.1 α_t.2)⟩ := by
    simp
  -- If `σ(α_t) ∈ Φ⁺`, then `(σ_1 … σ_{t-1})(α_t) = -σ(α_t) ∈ Φ⁻`, so Lemma 10.2C gives a shorter word!
  by_contra hnot
  have hmemΦ : (R.simpleWordProd hΔ (l₁ ++ [α_t])).1 α_t.1 ∈ R.Φ :=
    R.weylGroup_mapsTo (R.simpleWordProd hΔ (l₁ ++ [α_t])).2 α_t.1 (hΔ.1 α_t.2)
  have hpos : (R.simpleWordProd hΔ (l₁ ++ [α_t])).1 α_t.1 ∈ R.posRoots Δ := by
    have h1 := R.posRoots_union_negRoots hΔ
    have h2 : (R.simpleWordProd hΔ (l₁ ++ [α_t])).1 α_t.1 ∈ R.posRoots Δ ∪ R.negRoots Δ :=
      h1.symm ▸ hmemΦ
    exact h2.resolve_right hnot
  have hl1_neg : (R.simpleWordProd hΔ l₁).1 α_t.1 ∈ R.negRoots Δ := by
    have heq : (R.simpleWordProd hΔ (l₁ ++ [α_t])).1 α_t.1 = -((R.simpleWordProd hΔ l₁).1 α_t.1) := by
      rw [hprod]
      change (R.simpleWordProd hΔ l₁).1 (reflection α_t.1 α_t.1) = _
      rw [reflection_self (R.ne_zero (hΔ.1 α_t.2)), map_neg]
    exact ⟨R.weylGroup_mapsTo (R.simpleWordProd hΔ l₁).2 α_t.1 (hΔ.1 α_t.2), heq ▸ hpos.2⟩
  obtain ⟨s, hs_lt, hs_eq⟩ := R.lemma_10_2C hΔ l₁ α_t hl1_neg
  have hle := hmin (l₁.eraseIdx s) (by rw [← hs_eq, ← hprod])
  have hlen := List.length_eraseIdx_add_one hs_lt
  simp only [List.length_append, List.length_singleton] at hle
  omega

end Sec10_2

/-! ## §10.3 The Weyl group (pp. 51–52) -/

section Sec10_3

/-- **Theorem 10.3(a)–(e)** (Humphreys §10.3, p. 51):
Let `Δ` be a base of `Φ`:
* `(a)` If `γ ∈ E` is regular, there exists `σ ∈ W` such that `⟪σ γ, α⟫ > 0` for all `α ∈ Δ`
  (equivalently `σ '' C(γ) = C(Δ)`, so `W` acts transitively on Weyl chambers).
* `(b)` If `Δ'` is another base of `Φ`, there exists `σ ∈ W` such that `σ '' Δ' = Δ`
  (`W` acts transitively on bases).
* `(c)` If `α ∈ Φ`, there exists `σ ∈ W` such that `σ α ∈ Δ`.
* `(d)` `W` is generated by the simple reflections `{σ_α | α ∈ Δ}`.
* `(e)` If `σ ∈ W` satisfies `σ '' Δ = Δ`, then `σ = 1` (`W` acts simply transitively on bases
  and Weyl chambers). -/
theorem theorem_10_3 {Δ : Set E} (hΔ : R.IsBase Δ) :
    (∀ γ : E, R.IsRegular γ → ∃ σ : R.weylGroup,
      σ.1 γ ∈ R.fundamentalWeylChamber Δ ∧ (σ.1 : E → E) '' R.weylChamber γ = R.fundamentalWeylChamber Δ) ∧
    (∀ Δ' : Set E, R.IsBase Δ' → ∃ σ : R.weylGroup, (σ.1 : E → E) '' Δ' = Δ) ∧
    (∀ α ∈ R.Φ, ∃ σ : R.weylGroup, σ.1 α ∈ Δ) ∧
    (R.weylGroup = Subgroup.closure {g : E ≃ₗ[ℝ] E | ∃ α ∈ Δ, g = reflectionEquiv α}) ∧
    (∀ σ : R.weylGroup, (σ.1 : E → E) '' Δ = Δ → σ = 1) := by
  classical
  have : Finite R.Φ := R.finite.to_subtype
  let b := R.toMathlibBase hΔ
  -- Helper: `(b'.map (w : Aut)).support` corresponds to `(w : E → E) '' Δ'`.
  have hmap_base : ∀ {Δ₁ Δ₂ : Set E} (h₁ : R.IsBase Δ₁) (h₂ : R.IsBase Δ₂) (σ : R.weylGroup),
      (R.toMathlibBase h₁).map (R.weylGroupEquivMathlib σ : R.toRootPairing.Aut) = R.toMathlibBase h₂ ↔
        (σ.1 : E → E) '' Δ₁ = Δ₂ := by
    intro Δ₁ Δ₂ h₁ h₂ σ
    constructor
    · intro h
      have hsupp : ((R.toMathlibBase h₁).map (R.weylGroupEquivMathlib σ : R.toRootPairing.Aut)).support =
          (R.toMathlibBase h₂).support := congrArg RootPairing.Base.support h
      ext x
      constructor
      · rintro ⟨α, hα, rfl⟩
        have hmem : (⟨σ.1 α, R.weylGroup_mapsTo σ.2 α (h₁.1 hα)⟩ : R.Φ) ∈ (R.toMathlibBase h₂).support := by
          rw [← hsupp, RootPairing.Base.support_map_eq]
          exact Finset.mem_image.mpr ⟨⟨α, h₁.1 hα⟩, (R.mem_toMathlibBase_support h₁ _).mpr hα, rfl⟩
        exact (R.mem_toMathlibBase_support h₂ _).mp hmem
      · intro hx
        have hmem : (⟨x, h₂.1 hx⟩ : R.Φ) ∈
            ((R.toMathlibBase h₁).map (R.weylGroupEquivMathlib σ : R.toRootPairing.Aut)).support := by
          rw [hsupp]; exact (R.mem_toMathlibBase_support h₂ _).mpr hx
        rw [RootPairing.Base.support_map_eq] at hmem
        rcases Finset.mem_image.mp hmem with ⟨α, hα, hαx⟩
        exact ⟨α.1, (R.mem_toMathlibBase_support h₁ _).mp hα, congrArg Subtype.val hαx⟩
    · intro himg
      ext j
      rw [RootPairing.Base.support_map_eq, Finset.mem_image, R.mem_toMathlibBase_support h₂]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rw [← himg]
        exact ⟨i.1, (R.mem_toMathlibBase_support h₁ _).mp hi, rfl⟩
      · intro hj
        rw [← himg] at hj
        rcases hj with ⟨α, hα, hαj⟩
        exact ⟨⟨α, h₁.1 hα⟩, (R.mem_toMathlibBase_support h₁ _).mpr hα, Subtype.ext hαj⟩
  -- Part (b): Transitivity on bases via `RootPairing.Base.existsUnique_map_eq`.
  have hb : ∀ Δ' : Set E, R.IsBase Δ' → ∃ σ : R.weylGroup, (σ.1 : E → E) '' Δ' = Δ := by
    intro Δ' hΔ'
    obtain ⟨w, hw, _⟩ := (R.toMathlibBase hΔ').existsUnique_map_eq b
    refine ⟨R.weylGroupEquivMathlib.symm w, ?_⟩
    rw [← hmap_base hΔ' hΔ]
    simpa using hw
  -- Part (a): Transitivity on Weyl chambers (follows from (b) + Theorem' 10.1!).
  have ha : ∀ γ : E, R.IsRegular γ → ∃ σ : R.weylGroup,
      σ.1 γ ∈ R.fundamentalWeylChamber Δ ∧ (σ.1 : E → E) '' R.weylChamber γ = R.fundamentalWeylChamber Δ := by
    intro γ hγ
    have hΔγ : R.IsBase (R.baseOfRegular γ) := (R.isBase_baseOfRegular hγ).1
    obtain ⟨σ, hσ⟩ := hb (R.baseOfRegular γ) hΔγ
    have hch := (R.theorem_10_1_prime).2.2.1 γ hγ
    have heq := (R.theorem_10_1_prime).2.2.2.2 σ.1 σ.2
    have hCimg : (σ.1 : E → E) '' R.weylChamber γ = R.fundamentalWeylChamber Δ := by
      rw [← hch, heq.2, hσ]
    exact ⟨σ, hCimg ▸ ⟨γ, ⟨hγ, fun _ _ => Iff.rfl⟩, rfl⟩, hCimg⟩
  -- Part (c): Every root is `W`-conjugate to a simple root (`TauCeti.exists_mem_support_weylGroupToPerm_eq`).
  have hc : ∀ α ∈ R.Φ, ∃ σ : R.weylGroup, σ.1 α ∈ Δ := by
    intro α hα
    obtain ⟨i, hi, w, hw⟩ := TauCeti.exists_mem_support_weylGroupToPerm_eq b ⟨α, hα⟩
    refine ⟨(R.weylGroupEquivMathlib.symm w)⁻¹, ?_⟩
    have h1 : (R.toRootPairing.weylGroupToPerm w⁻¹ ⟨α, hα⟩).1 = i.1 := by
      have : R.toRootPairing.weylGroupToPerm w⁻¹ ⟨α, hα⟩ = i := by
        rw [← hw, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
      exact congrArg Subtype.val this
    have h2 : (R.weylGroupEquivMathlib.symm w)⁻¹.1 α = i.1 := by
      have := R.weylGroupEquivMathlib_toPerm_val (R.weylGroupEquivMathlib.symm w)⁻¹ ⟨α, hα⟩
      rw [map_inv, MulEquiv.apply_symm_apply] at this
      exact this.symm.trans h1
    rw [h2]
    exact (R.mem_toMathlibBase_support hΔ i).mp hi
  -- Part (d): `W` is generated by `{σ_α | α ∈ Δ}` (`TauCeti.weylGroup_eq_closure_simple`).
  have hd : R.weylGroup = Subgroup.closure {g : E ≃ₗ[ℝ] E | ∃ α ∈ Δ, g = reflectionEquiv α} := by
    apply le_antisymm
    · intro w hw
      have hmem : R.weylGroupEquivMathlib ⟨w, hw⟩ ∈
          Subgroup.closure (Set.range fun i : b.support =>
            RootPairing.weylGroup.ofIdx R.toRootPairing (i : R.Φ)) := by
        rw [← TauCeti.weylGroup_eq_closure_simple R.toRootPairing b]
        trivial
      have hmap : ∀ u : R.toRootPairing.weylGroup,
          u ∈ Subgroup.closure (Set.range fun i : b.support =>
            RootPairing.weylGroup.ofIdx R.toRootPairing (i : R.Φ)) →
          (R.weylGroupEquivMathlib.symm u).1 ∈
            Subgroup.closure {g : E ≃ₗ[ℝ] E | ∃ α ∈ Δ, g = reflectionEquiv α} := by
        intro u hu
        induction hu using Subgroup.closure_induction with
        | mem g hg =>
          rcases hg with ⟨i, rfl⟩
          have heq : R.weylGroupEquivMathlib.symm (RootPairing.weylGroup.ofIdx R.toRootPairing i.1) =
              ⟨reflectionEquiv i.1.1, R.reflectionEquiv_mem_weylGroup i.1.2⟩ := by
            apply R.weylGroupEquivMathlib.injective
            rw [MulEquiv.apply_symm_apply, R.weylGroupEquivMathlib_reflection]
          rw [heq]
          exact Subgroup.subset_closure ⟨i.1.1, (R.mem_toMathlibBase_support hΔ i.1).mp i.2, rfl⟩
        | one => rw [map_one]; exact Subgroup.one_mem _
        | mul x y _ _ hx hy => rw [map_mul]; exact Subgroup.mul_mem _ hx hy
        | inv x _ hx => rw [map_inv]; exact Subgroup.inv_mem _ hx
      simpa using hmap _ hmem
    · rw [Subgroup.closure_le]
      rintro _ ⟨α, hα, rfl⟩
      exact R.reflectionEquiv_mem_weylGroup (hΔ.1 hα)
  -- Part (e): Simple transitivity on bases (`RootPairing.Base.existsUnique_map_eq`).
  have he : ∀ σ : R.weylGroup, (σ.1 : E → E) '' Δ = Δ → σ = 1 := by
    intro σ hσ
    have hmap := (hmap_base hΔ hΔ σ).mpr hσ
    have hmap1 : b.map (1 : R.toRootPairing.Aut) = b := by
      ext j; simp [RootPairing.Base.support_map_eq]
    obtain ⟨_, _, huniq⟩ := b.existsUnique_map_eq b
    have h1 := huniq (R.weylGroupEquivMathlib σ) hmap
    have h2 := huniq 1 hmap1
    exact R.weylGroupEquivMathlib.injective (by rw [map_one, h1, h2])
  exact ⟨ha, hb, hc, hd, he⟩

/-- Length `ℓ(σ)` of `σ ∈ W` relative to a base `Δ`: the minimum length of a word in simple
reflections spelling `σ` (§10.3, p. 51). -/
def weylLength {Δ : Set E} (hΔ : R.IsBase Δ) (σ : R.weylGroup) : ℕ :=
  open Classical in
  sInf {k : ℕ | ∃ l : List Δ, R.simpleWordProd hΔ l = σ ∧ l.length = k}

/-- `n(σ)`: the number of positive roots sent to negative roots by `σ ∈ W` (§10.3, p. 51). -/
def negPosCount (Δ : Set E) (σ : R.weylGroup) : ℕ :=
  {α ∈ R.posRoots Δ | σ.1 α ∈ R.negRoots Δ}.ncard

/-- **Lemma 10.3A** (Humphreys §10.3, p. 52):
For every `σ ∈ W`, `ℓ(σ) = n(σ)`, i.e. the minimal simple-reflection word length equals the number
of positive roots sent to negative roots by `σ`. -/
theorem lemma_10_3A {Δ : Set E} (hΔ : R.IsBase Δ) (σ : R.weylGroup) :
    R.weylLength hΔ σ = R.negPosCount Δ σ := by
  haveI : Finite R.Φ := R.finite.to_subtype
  let b := R.toMathlibBase hΔ
  let w := R.weylGroupEquivMathlib σ
  have hleast := TauCeti.isLeast_ncard_inversions R.toRootPairing b w
  -- Identify the word-length sets on both sides:
  have hset : {k : ℕ | ∃ l : List Δ, R.simpleWordProd hΔ l = σ ∧ l.length = k} =
      {k : ℕ | ∃ l : List b.support, TauCeti.wordProd R.toRootPairing b l = w ∧ l.length = k} := by
    ext k
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨l, hl, rfl⟩
      refine ⟨R.listToMathlibWord hΔ l, ?_, by simp [listToMathlibWord]⟩
      rw [← R.weylGroupEquivMathlib_simpleWordProd hΔ l, hl]
    · rintro ⟨l, hl, rfl⟩
      let l' : List Δ := l.map fun i => ⟨i.1.1, (R.mem_toMathlibBase_support hΔ i.1).mp i.2⟩
      have hback : R.listToMathlibWord hΔ l' = l := by
        simp only [listToMathlibWord, l', List.map_map]
        exact List.map_id'' (fun i => rfl) l
      refine ⟨l', ?_, by simp [l']⟩
      apply R.weylGroupEquivMathlib.injective
      rw [R.weylGroupEquivMathlib_simpleWordProd hΔ l', hback, hl]
  -- Identify `n(σ)` with `(TauCeti.inversions R.toRootPairing b w).ncard`:
  have hinv : R.negPosCount Δ σ = (TauCeti.inversions R.toRootPairing b w).ncard := by
    unfold negPosCount
    have himg : Subtype.val '' TauCeti.inversions R.toRootPairing b w =
        {α ∈ R.posRoots Δ | σ.1 α ∈ R.negRoots Δ} := by
      ext α
      simp only [Set.mem_image, TauCeti.mem_inversions, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨a, ⟨hpos, hneg⟩, rfl⟩
        exact ⟨(R.toMathlibBase_isPos_iff hΔ a).mp hpos,
          by simpa [w] using (R.toMathlibBase_not_isPos_iff hΔ _).mp hneg⟩
      · rintro ⟨hpos, hneg⟩
        refine ⟨⟨α, hpos.1⟩, ⟨(R.toMathlibBase_isPos_iff hΔ _).mpr hpos, ?_⟩, rfl⟩
        rw [R.toMathlibBase_not_isPos_iff hΔ]
        simpa [w] using hneg
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  rw [weylLength, hset, hinv]
  exact hleast.csInf_eq

/-- Topological closure of `C(Δ)` equals the closed fundamental Weyl chamber
`{x ∈ E | ∀ α ∈ Δ, (x, α) ≥ 0}` (§10.3, p. 52). -/
theorem closure_fundamentalWeylChamber {Δ : Set E} (hΔ : R.IsBase Δ) :
    closure (R.fundamentalWeylChamber Δ) = R.closedFundamentalWeylChamber Δ := by
  apply Set.Subset.antisymm
  · refine closure_minimal (fun x hx α hα => le_of_lt (hx α hα)) ?_
    have heq : R.closedFundamentalWeylChamber Δ = ⋂ α ∈ Δ, {x : E | 0 ≤ ⟪x, α⟫} := by
      ext x; simp [closedFundamentalWeylChamber]
    rw [heq]
    exact isClosed_biInter fun α _ =>
      isClosed_le continuous_const (Continuous.inner continuous_id continuous_const)
  · intro x hx
    by_cases hΔemp : Δ = ∅
    · exact subset_closure fun α hα => (hΔemp ▸ hα).elim
    obtain ⟨γ, hγ⟩ := R.fundamentalWeylChamber_nonempty hΔ
    have hγ_ne : γ ≠ 0 := by
      intro hγz; subst hγz
      obtain ⟨α, hα⟩ := Set.nonempty_iff_ne_empty.mpr hΔemp
      have := hγ α hα
      simp at this
    have hγ0 : ‖γ‖ ≠ 0 := norm_ne_zero_iff.mpr hγ_ne
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := ε / (2 * ‖γ‖)
    have ht_pos : 0 < t := div_pos hε (mul_pos two_pos (lt_of_le_of_ne (norm_nonneg γ) (Ne.symm hγ0)))
    refine ⟨x + t • γ, fun α hα => ?_, ?_⟩
    · rw [inner_add_left, real_inner_smul_left]
      linarith [hx α hα, mul_pos ht_pos (hγ α hα)]
    · rw [dist_eq_norm, show x - (x + t • γ) = -(t • γ) by abel, norm_neg, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      dsimp only [t]
      have hcalc : ε / (2 * ‖γ‖) * ‖γ‖ = ε / 2 := by field_simp [hγ0]
      linarith

/-- **Lemma 10.3B** (Humphreys §10.3, p. 52):
Let `λ, μ ∈ \overline{C(Δ)}`. If `σ λ = μ` for some `σ ∈ W`, then `σ` is a product of simple
reflections which fix `λ`; in particular, `λ = μ`. -/
theorem lemma_10_3B {Δ : Set E} (hΔ : R.IsBase Δ) {lam mu : E}
    (hlam : lam ∈ R.closedFundamentalWeylChamber Δ)
    (hmu : mu ∈ R.closedFundamentalWeylChamber Δ)
    {σ : R.weylGroup} (hσ : σ.1 lam = mu) :
    σ ∈ Subgroup.closure
      {s : R.weylGroup | ∃ (α : E) (hα : α ∈ Δ), s.1 lam = lam ∧
        s = ⟨reflectionEquiv α, R.reflectionEquiv_mem_weylGroup (hΔ.1 hα)⟩} ∧
    lam = mu := by
  haveI : Finite R.Φ := R.finite.to_subtype
  let b := R.toMathlibBase hΔ
  let w := R.weylGroupEquivMathlib σ
  have hlam' : lam ∈ RootPairing.dominantChamber R.toRootPairing b := by
    rwa [R.toMathlibBase_dominantChamber hΔ]
  have hmu' : w • lam ∈ RootPairing.dominantChamber R.toRootPairing b := by
    rw [R.toMathlibBase_dominantChamber hΔ]
    simpa [w, hσ] using hmu
  have hmem := TauCeti.mem_closure_wallReflections_of_smul_mem_dominantChamber R.toRootPairing b w hlam' hmu'
  have hfix := TauCeti.smul_eq_self_of_smul_mem_dominantChamber R.toRootPairing b w hlam' hmu'
  constructor
  · have hback : ∀ u : R.toRootPairing.weylGroup,
        u ∈ Subgroup.closure (TauCeti.wallReflections R.toRootPairing b lam) →
        R.weylGroupEquivMathlib.symm u ∈ Subgroup.closure
          {s : R.weylGroup | ∃ (α : E) (hα : α ∈ Δ), s.1 lam = lam ∧
            s = ⟨reflectionEquiv α, R.reflectionEquiv_mem_weylGroup (hΔ.1 hα)⟩} := by
      intro u hu
      induction hu using Subgroup.closure_induction with
      | mem g hg =>
        rcases (TauCeti.mem_wallReflections.mp hg) with ⟨i, hi_supp, hcor0, rfl⟩
        have hiΔ : i.1 ∈ Δ := (R.mem_toMathlibBase_support hΔ i).mp hi_supp
        have heq : R.weylGroupEquivMathlib.symm (RootPairing.weylGroup.ofIdx R.toRootPairing i) =
            ⟨reflectionEquiv i.1, R.reflectionEquiv_mem_weylGroup (hΔ.1 hiΔ)⟩ := by
          apply R.weylGroupEquivMathlib.injective
          rw [MulEquiv.apply_symm_apply, R.weylGroupEquivMathlib_reflection]
        rw [heq]
        refine Subgroup.subset_closure ⟨i.1, hiΔ, ?_, rfl⟩
        change reflection i.1 lam = lam
        rw [reflection_apply]
        have hbr0 : cartanBracket lam i.1 = 0 := by simpa [toRootPairing_coroot'] using hcor0
        rw [hbr0, zero_smul, sub_zero]
      | one => rw [map_one]; exact Subgroup.one_mem _
      | mul x y _ _ hx hy => rw [map_mul]; exact Subgroup.mul_mem _ hx hy
      | inv x _ hx => rw [map_inv]; exact Subgroup.inv_mem _ hx
    simpa [w] using hback w hmem
  · exact (hfix.symm.trans hσ)

end Sec10_3

/-! ## §10.4 Irreducible root systems (pp. 52–53) -/

section Sec10_4

/-- Humphreys §10.4 (p. 52): a root system `Φ` is **irreducible** if it is nonempty and cannot be
partitioned into the union of two nonempty mutually orthogonal subsets `Φ₁, Φ₂`.
(Requiring `Φ.Nonempty` excludes the degenerate rank-0 empty root system, matching Lemmas 10.4A–D,
Theorem 11.4, and Mathlib `RootPairing.IsIrreducible`.) -/
def IsIrreducible : Prop :=
  R.Φ.Nonempty ∧
  ∀ Φ₁ Φ₂ : Set E, Φ₁.Nonempty → Φ₂.Nonempty → R.Φ = Φ₁ ∪ Φ₂ →
    (∀ α ∈ Φ₁, ∀ β ∈ Φ₂, ⟪α, β⟫ = 0) → False

/-- Canonical equivalence `R.IsIrreducible ↔ R.toRootPairing.IsIrreducible`. -/
theorem isIrreducible_iff_mathlib :
    R.IsIrreducible ↔ R.toRootPairing.IsIrreducible := by
  constructor
  · rintro ⟨⟨α₀, hα₀⟩, hirr⟩
    haveI : Nontrivial E := ⟨⟨α₀, 0, R.ne_zero hα₀⟩⟩
    refine RootPairing.IsIrreducible.mk' R.toRootPairing fun q hq hq0 => ?_
    refine RootPairing.eq_top_of_mem_invtSubmodule_of_forall_eq_univ R.toRootPairing q hq0 hq ?_
    intro S hSne hSq hSker
    by_contra hnot
    have hcomp_ne : Sᶜ.Nonempty := Set.nonempty_compl.mpr hnot
    refine hirr (Subtype.val '' S) (Subtype.val '' Sᶜ)
      (hSne.image _) (hcomp_ne.image _) ?_ ?_
    · ext x
      simp only [Set.mem_union, Set.mem_image, Set.mem_compl_iff]
      constructor
      · intro hx
        by_cases h : (⟨x, hx⟩ : R.Φ) ∈ S
        · exact Or.inl ⟨⟨x, hx⟩, h, rfl⟩
        · exact Or.inr ⟨⟨x, hx⟩, h, rfl⟩
      · rintro (⟨a, _, rfl⟩ | ⟨a, _, rfl⟩) <;> exact a.2
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      have hker := hSker b hb (hSq ⟨a, ha, rfl⟩)
      rw [LinearMap.mem_ker, toRootPairing_coroot'] at hker
      exact (cartanBracket_eq_zero_iff (R.ne_zero b.2)).mp hker
  · intro hirr
    haveI := hirr
    haveI : Nontrivial E := RootPairing.IsIrreducible.nontrivial R.toRootPairing
    have hΦne : R.Φ.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have htop := R.span_eq_top
      rw [hemp, Submodule.span_empty] at htop
      rcases exists_ne (0 : E) with ⟨x, hx⟩
      have : x ∈ (⊥ : Submodule ℝ E) := htop.symm ▸ Submodule.mem_top
      exact hx ((Submodule.mem_bot ℝ).mp this)
    refine ⟨hΦne, fun Φ₁ Φ₂ h1ne h2ne hunion horth => ?_⟩
    let q : Submodule ℝ E := Submodule.span ℝ Φ₁
    have hq_inv : ∀ i : R.Φ, q ∈ Module.End.invtSubmodule (R.toRootPairing.reflection i) := by
      intro i
      rw [Module.End.mem_invtSubmodule, Submodule.span_le]
      intro x hx
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_coe, toRootPairing_reflection,
        reflectionEquiv_apply]
      have hi_mem : i.1 ∈ Φ₁ ∪ Φ₂ := hunion ▸ i.2
      rcases hi_mem with hi1 | hi2
      · rw [reflection_apply]
        exact q.sub_mem (Submodule.subset_span hx) (q.smul_mem _ (Submodule.subset_span hi1))
      · have h0 : ⟪x, i.1⟫ = 0 := horth x hx i.1 hi2
        rw [reflection_of_mem_reflectingHyperplane (mem_reflectingHyperplane_iff.mpr h0)]
        exact Submodule.subset_span hx
    have hq0 : q ≠ ⊥ := by
      rcases h1ne with ⟨α, hα⟩
      intro hbot
      have : α ∈ (⊥ : Submodule ℝ E) := hbot ▸ Submodule.subset_span hα
      have hαΦ : α ∈ R.Φ := by rw [hunion]; exact Or.inl hα
      exact R.ne_zero hαΦ ((Submodule.mem_bot ℝ).mp this)
    have hq_top : q = ⊤ :=
      RootPairing.IsIrreducible.eq_top_of_invtSubmodule_reflection q hq_inv hq0
    rcases h2ne with ⟨β, hβ⟩
    have hβ_orth : ∀ x ∈ q, ⟪x, β⟫ = 0 := by
      intro x hx
      refine Submodule.span_induction (fun y hy => horth y hy β hβ)
        (by simp) (fun _ _ _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
        (fun r _ _ ha => by rw [real_inner_smul_left, ha, mul_zero]) hx
    have hβ0 : ⟪β, β⟫ = 0 := hβ_orth β (hq_top.symm ▸ Submodule.mem_top)
    exact R.ne_zero (hunion.symm ▸ Or.inr hβ) (inner_self_eq_zero.mp hβ0)

/-- Characterization of irreducibility in terms of a base `Δ` (Humphreys §10.4, p. 52):
`Φ` is irreducible iff `Δ` is nonempty and cannot be partitioned into two nonempty mutually
orthogonal subsets `Δ₁, Δ₂`. -/
theorem isIrreducible_iff_base {Δ : Set E} (hΔ : R.IsBase Δ) :
    R.IsIrreducible ↔
      Δ.Nonempty ∧
      ∀ Δ₁ Δ₂ : Set E, Δ₁.Nonempty → Δ₂.Nonempty → Δ = Δ₁ ∪ Δ₂ →
        (∀ α ∈ Δ₁, ∀ β ∈ Δ₂, ⟪α, β⟫ = 0) → False := by
  constructor
  · intro hirr
    haveI : R.toRootPairing.IsIrreducible := (R.isIrreducible_iff_mathlib).mp hirr
    haveI : Nonempty R.Φ := hirr.1.to_subtype
    have hΔne : Δ.Nonempty := by
      rcases (R.toMathlibBase hΔ).support_nonempty with ⟨i, hi⟩
      exact ⟨i.1, (R.mem_toMathlibBase_support hΔ i).mp hi⟩
    refine ⟨hΔne, fun Δ₁ Δ₂ h1ne h2ne hunion horth => ?_⟩
    -- Any root `γ ∈ Φ` lies in `span Δ₁` or `span Δ₂` (since `σ_α` preserves `span Δ₁ ∪ span Δ₂`!).
    let E₁ : Submodule ℝ E := Submodule.span ℝ Δ₁
    let E₂ : Submodule ℝ E := Submodule.span ℝ Δ₂
    have hE_orth : ∀ x ∈ E₁, ∀ y ∈ E₂, ⟪x, y⟫ = 0 := by
      intro x hx y hy
      refine Submodule.span_induction (fun a ha => ?_) (by simp)
        (fun _ _ _ _ h1 h2 => by rw [inner_add_left, h1, h2, add_zero])
        (fun r _ _ h1 => by rw [real_inner_smul_left, h1, mul_zero]) hx
      refine Submodule.span_induction (fun b hb => horth a ha b hb) (by simp)
        (fun _ _ _ _ h1 h2 => by rw [inner_add_right, h1, h2, add_zero])
        (fun r _ _ h1 => by rw [real_inner_smul_right, h1, mul_zero]) hy
    have hE₁_inv : ∀ w ∈ R.weylGroup, ∀ x ∈ E₁, w x ∈ E₁ := by
      intro w hw
      rw [(R.theorem_10_3 hΔ).2.2.2.1] at hw
      induction hw using Subgroup.closure_induction with
      | mem g hg =>
        rcases hg with ⟨α, hα, rfl⟩
        intro x hx
        rcases (hunion ▸ hα) with hα1 | hα2
        · rw [reflectionEquiv_apply, reflection_apply]
          exact E₁.sub_mem hx (E₁.smul_mem _ (Submodule.subset_span hα1))
        · rw [reflectionEquiv_apply, reflection_of_mem_reflectingHyperplane
            (mem_reflectingHyperplane_iff.mpr (hE_orth x hx α (Submodule.subset_span hα2)))]
          exact hx
      | one => intro x hx; exact hx
      | mul a b _ _ ha hb => intro x hx; exact ha _ (hb _ hx)
      | inv a _ ha =>
        -- `a` is an orthogonal bijection on finite-dimensional `E₁`, hence `a⁻¹` maps `E₁` into `E₁`!
        haveI : FiniteDimensional ℝ E₁ := inferInstance
        let f : E₁ →ₗ[ℝ] E₁ :=
          { toFun := fun v => ⟨a v.1, ha v.1 v.2⟩
            map_add' := fun u v => Subtype.ext (map_add a u.1 v.1)
            map_smul' := fun r u => Subtype.ext (map_smul a r u.1) }
        have hf_inj : Function.Injective f := fun u v h =>
          Subtype.ext (a.injective (congrArg Subtype.val h))
        have hf_surj : Function.Surjective f :=
          (LinearMap.injective_iff_surjective.mp hf_inj)
        intro x hx
        rcases hf_surj ⟨x, hx⟩ with ⟨y, hy⟩
        have hay : a y.1 = x := congrArg Subtype.val hy
        have : a⁻¹ x = y.1 := by rw [← hay]; exact a.symm_apply_apply y.1
        rw [this]; exact y.2
    have hq_inv : ∀ i : R.Φ, E₁ ∈ Module.End.invtSubmodule (R.toRootPairing.reflection i) := by
      intro i
      rw [Module.End.mem_invtSubmodule]
      intro x hx
      rw [Submodule.mem_comap, LinearEquiv.coe_coe, toRootPairing_reflection]
      exact hE₁_inv _ (R.reflectionEquiv_mem_weylGroup i.2) x hx
    have hE₁_ne : E₁ ≠ ⊥ := by
      rcases h1ne with ⟨α, hα⟩
      intro hbot
      have hαΔ : α ∈ Δ := by rw [hunion]; exact Or.inl hα
      exact R.ne_zero (hΔ.1 hαΔ)
        ((Submodule.mem_bot ℝ).mp (hbot ▸ Submodule.subset_span hα))
    have hE₁_top : E₁ = ⊤ :=
      RootPairing.IsIrreducible.eq_top_of_invtSubmodule_reflection E₁ hq_inv hE₁_ne
    rcases h2ne with ⟨β, hβ⟩
    have hβ0 : ⟪β, β⟫ = 0 := hE_orth β (hE₁_top.symm ▸ Submodule.mem_top) β (Submodule.subset_span hβ)
    exact R.ne_zero (hΔ.1 (hunion.symm ▸ Or.inr hβ)) (inner_self_eq_zero.mp hβ0)
  · rintro ⟨⟨α₀, hα₀⟩, hbase_irr⟩
    refine ⟨⟨α₀, hΔ.1 hα₀⟩, fun Φ₁ Φ₂ h1ne h2ne hunion horth => ?_⟩
    -- Partition `Δ = (Δ ∩ Φ₁) ∪ (Δ ∩ Φ₂)`. If one is empty, say `Δ ⊆ Φ₁`, then every root in `Φ₂`
    -- is orthogonal to `Δ` (which spans `E`), impossible!
    have hΔ1_ne : (Δ ∩ Φ₁).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hΔsub2 : Δ ⊆ Φ₂ := fun α hα => by
        rcases (hunion ▸ hΔ.1 hα) with h1 | h2
        · exfalso; have : α ∈ (∅ : Set E) := hemp ▸ ⟨hα, h1⟩; exact this
        · exact h2
      rcases h1ne with ⟨β, hβ⟩
      have hβ_orth : ∀ x ∈ Submodule.span ℝ Δ, ⟪β, x⟫ = 0 := by
        intro x hx
        refine Submodule.span_induction (fun y hy => horth β hβ y (hΔsub2 hy))
          (by simp) (fun _ _ _ _ ha hb => by rw [inner_add_right, ha, hb, add_zero])
          (fun r _ _ ha => by rw [real_inner_smul_right, ha, mul_zero]) hx
      have hβ0 : ⟪β, β⟫ = 0 := hβ_orth β (hΔ.2.2.1.symm ▸ Submodule.mem_top)
      exact R.ne_zero (hunion.symm ▸ Or.inl hβ) (inner_self_eq_zero.mp hβ0)
    have hΔ2_ne : (Δ ∩ Φ₂).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hΔsub1 : Δ ⊆ Φ₁ := fun α hα => by
        rcases (hunion ▸ hΔ.1 hα) with h1 | h2
        · exact h1
        · exfalso; have : α ∈ (∅ : Set E) := hemp ▸ ⟨hα, h2⟩; exact this
      rcases h2ne with ⟨β, hβ⟩
      have hβ_orth : ∀ x ∈ Submodule.span ℝ Δ, ⟪x, β⟫ = 0 := by
        intro x hx
        refine Submodule.span_induction (fun y hy => horth y (hΔsub1 hy) β hβ)
          (by simp) (fun _ _ _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
          (fun r _ _ ha => by rw [real_inner_smul_left, ha, mul_zero]) hx
      have hβ0 : ⟪β, β⟫ = 0 := hβ_orth β (hΔ.2.2.1.symm ▸ Submodule.mem_top)
      exact R.ne_zero (hunion.symm ▸ Or.inr hβ) (inner_self_eq_zero.mp hβ0)
    refine hbase_irr (Δ ∩ Φ₁) (Δ ∩ Φ₂) hΔ1_ne hΔ2_ne ?_ (fun α hα β hβ => horth α hα.2 β hβ.2)
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff]
    exact ⟨fun hx => by rcases (hunion ▸ hΔ.1 hx) with h1 | h2; exact Or.inl ⟨hx, h1⟩; exact Or.inr ⟨hx, h2⟩,
      by rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx⟩

/-- **Lemma 10.4A** (Humphreys §10.4, p. 52):
Let `Φ` be irreducible and `Δ` a base. Relative to the partial ordering `≺`, there is a unique
maximal root `β ∈ Φ` (satisfying `γ ≺ β` for all `γ ∈ Φ`). Moreover:
1. For every `γ ∈ Φ` with `γ ≠ β`, `ht(γ) < ht(β)`.
2. `(β, α) ≥ 0` for all `α ∈ Δ`, and `(β, α) > 0` for at least one `α ∈ Δ`.
3. Writing `β = ∑_{α ∈ Δ} k_α α`, every coefficient `k_α` is a strictly positive integer (`k_α > 0`). -/
theorem lemma_10_4A (hirr : R.IsIrreducible) {Δ : Set E} (hΔ : R.IsBase Δ) [Fintype Δ] :
    ∃! β : E, β ∈ R.Φ ∧ (∀ γ ∈ R.Φ, R.rootOrder Δ γ β) ∧
      (∀ γ ∈ R.Φ, γ ≠ β → R.rootHeight hΔ γ < R.rootHeight hΔ β) ∧
      (∀ α ∈ Δ, 0 ≤ ⟪β, α⟫) ∧ (∃ α ∈ Δ, 0 < ⟪β, α⟫) ∧
      (∃ k : Δ → ℕ, (∀ α : Δ, 0 < k α) ∧ β = ∑ α : Δ, (k α : ℝ) • α.1) := by
  haveI : Finite R.Φ := R.finite.to_subtype
  haveI : Nonempty R.Φ := hirr.1.to_subtype
  haveI : R.toRootPairing.IsIrreducible := (R.isIrreducible_iff_mathlib).mp hirr
  let b := R.toMathlibBase hΔ
  let θ : R.Φ := b.highestRoot
  refine ⟨θ.1, ⟨θ.2, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro γ hγ
    rw [R.rootOrder_iff hΔ, ← R.posRootCone_toMathlibBase hΔ]
    exact b.root_highestRoot_sub_mem_posRootCone ⟨γ, hγ⟩
  · intro γ hγ hne
    rw [R.rootHeight_of_mem hΔ hγ, R.rootHeight_of_mem hΔ θ.2]
    exact b.height_lt_height_highestRoot (fun h => hne (congrArg Subtype.val h))
  · intro α hα
    exact (R.toRootPairing_pairingIn_nonneg_iff θ ⟨α, hΔ.1 hα⟩).mp
      (b.pairingIn_highestRoot_nonneg ((R.mem_toMathlibBase_support hΔ _).mpr hα))
  · obtain ⟨k, hk_supp, hk_pos⟩ := b.isPos_highestRoot.exists_mem_support_pos_pairingIn
    refine ⟨k.1, (R.mem_toMathlibBase_support hΔ k).mp hk_supp, ?_⟩
    rw [real_inner_comm]
    exact (R.toRootPairing_pairingIn_pos_iff k θ).mp hk_pos
  · obtain ⟨f, hf_pos, hf_eq⟩ := b.exists_root_highestRoot_eq_sum_nat
    refine ⟨fun α => f ⟨α.1, hΔ.1 α.2⟩, fun α => hf_pos _ ((R.mem_toMathlibBase_support hΔ _).mpr α.2), ?_⟩
    let e : Δ ≃ b.support :=
      { toFun := fun α => ⟨⟨α.1, hΔ.1 α.2⟩, (R.mem_toMathlibBase_support hΔ _).mpr α.2⟩
        invFun := fun j => ⟨j.1.1, (R.mem_toMathlibBase_support hΔ _).mp j.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsum : ∑ α : Δ, (f ⟨α.1, hΔ.1 α.2⟩ : ℝ) • α.1 = ∑ k ∈ b.support, f k • R.toRootPairing.root k := by
      rw [← Finset.sum_coe_sort b.support]
      exact Fintype.sum_equiv e _ _ fun α => by simp [e, Nat.cast_smul_eq_nsmul]
    rw [hsum]; exact hf_eq
  · rintro β' ⟨hβ'Φ, hmax, -⟩
    have h1 : R.rootOrder Δ θ.1 β' := hmax θ.1 θ.2
    have h2 : R.rootOrder Δ β' θ.1 := by
      rw [R.rootOrder_iff hΔ, ← R.posRootCone_toMathlibBase hΔ]
      exact b.root_highestRoot_sub_mem_posRootCone ⟨β', hβ'Φ⟩
    exact R.rootOrder_antisymm hΔ h2 h1

/-- **Lemma 10.4B** (Humphreys §10.4, p. 53):
Let `Φ` be irreducible. Then `W` acts irreducibly on `E` (the only `W`-invariant subspaces of `E`
are `⊥` and `⊤`). In particular, the `W`-orbit of any root spans `E`. -/
theorem lemma_10_4B (hirr : R.IsIrreducible) :
    (∀ V : Submodule ℝ E, (∀ w ∈ R.weylGroup, ∀ x ∈ V, w x ∈ V) → V = ⊥ ∨ V = ⊤) ∧
    (∀ α ∈ R.Φ, Submodule.span ℝ {v : E | ∃ w : R.weylGroup, v = w.1 α} = ⊤) := by
  haveI : R.toRootPairing.IsIrreducible := (R.isIrreducible_iff_mathlib).mp hirr
  have h1 : ∀ V : Submodule ℝ E, (∀ w ∈ R.weylGroup, ∀ x ∈ V, w x ∈ V) → V = ⊥ ∨ V = ⊤ := by
    intro V hV
    by_cases hbot : V = ⊥
    · exact Or.inl hbot
    · right
      refine RootPairing.IsIrreducible.eq_top_of_invtSubmodule_reflection (P := R.toRootPairing) V
        (fun i => ?_) hbot
      rw [Module.End.mem_invtSubmodule]
      intro x hx
      rw [Submodule.mem_comap, LinearEquiv.coe_coe, toRootPairing_reflection]
      exact hV _ (R.reflectionEquiv_mem_weylGroup i.2) x hx
  refine ⟨h1, fun α hα => ?_⟩
  let V := Submodule.span ℝ {v : E | ∃ w : R.weylGroup, v = w.1 α}
  have hV_inv : ∀ w ∈ R.weylGroup, ∀ x ∈ V, w x ∈ V := by
    intro w hw x hx
    refine Submodule.span_induction (fun y hy => ?_) (by simp)
      (fun _ _ _ _ ha hb => by rw [map_add]; exact V.add_mem ha hb)
      (fun r _ _ ha => by rw [map_smul]; exact V.smul_mem r ha) hx
    rcases hy with ⟨u, rfl⟩
    exact Submodule.subset_span ⟨⟨w, hw⟩ * u, rfl⟩
  rcases h1 V hV_inv with hbot | htop
  · exfalso
    have hmem : α ∈ V := Submodule.subset_span ⟨1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact R.ne_zero hα hmem
  · exact htop

/-- **Lemma 10.4C** (Humphreys §10.4, p. 53):
Let `Φ` be irreducible. Then:
1. At most two root lengths occur in `Φ` (`((fun α => ‖α‖) '' R.Φ).ncard ≤ 2`).
2. All roots of a given length are conjugate under `W`. -/
theorem lemma_10_4C (hirr : R.IsIrreducible) :
    ((fun α : E => ‖α‖) '' R.Φ).ncard ≤ 2 ∧
    (∀ α ∈ R.Φ, ∀ β ∈ R.Φ, ‖α‖ = ‖β‖ → ∃ w : R.weylGroup, w.1 α = β) := by
  -- Helper: for any two roots `α, β ∈ Φ`, some `w ∈ W` has `⟪w α, β⟫ ≠ 0` (by Lemma 10.4B!).
  have hex_nonorth : ∀ α ∈ R.Φ, ∀ β ∈ R.Φ, ∃ w : R.weylGroup, ⟪w.1 α, β⟫ ≠ 0 := by
    intro α hα β hβ
    by_contra hall
    push Not at hall
    have hspan := (R.lemma_10_4B hirr).2 α hα
    have hβ_orth : ∀ x ∈ Submodule.span ℝ {v : E | ∃ w : R.weylGroup, v = w.1 α}, ⟪x, β⟫ = 0 := by
      intro x hx
      refine Submodule.span_induction (fun y hy => by rcases hy with ⟨w, rfl⟩; exact hall w)
        (by simp) (fun _ _ _ _ h1 h2 => by rw [inner_add_left, h1, h2, add_zero])
        (fun r _ _ h1 => by rw [real_inner_smul_left, h1, mul_zero]) hx
    have h0 : ⟪β, β⟫ = 0 := hβ_orth β (hspan.symm ▸ Submodule.mem_top)
    exact R.ne_zero hβ (inner_self_eq_zero.mp h0)
  -- Helper: for any `α, β ∈ Φ` with `‖α‖ ≤ ‖β‖`, `‖β‖² / ‖α‖² ∈ {1, 2, 3}`!
  have hratio : ∀ α ∈ R.Φ, ∀ β ∈ R.Φ, ‖α‖ ≤ ‖β‖ →
      ‖β‖ ^ 2 = ‖α‖ ^ 2 ∨ ‖β‖ ^ 2 = 2 * ‖α‖ ^ 2 ∨ ‖β‖ ^ 2 = 3 * ‖α‖ ^ 2 := by
    intro α hα β hβ hle
    obtain ⟨w, hw⟩ := hex_nonorth α hα β hβ
    have hwαΦ : w.1 α ∈ R.Φ := R.weylGroup_mapsTo w.2 α hα
    have hwnorm : ‖w.1 α‖ = ‖α‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, R.weylGroup_inner w.2]
    by_cases h1 : β = w.1 α
    · left; rw [h1, hwnorm]
    by_cases h2 : β = -w.1 α
    · left; rw [h2, norm_neg, hwnorm]
    have hαsq_ne : ‖w.1 α‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr (R.ne_zero hwαΦ))).ne'
    rcases R.table_9_4 hwαΦ hβ h1 h2 (hwnorm.symm ▸ hle) with t | t | t | t | t | t | t
    · exfalso; exact hw ((cartanBracket_eq_zero_iff (R.ne_zero hβ)).mp t.1)
    · left; have := t.2.2.2; rw [div_eq_iff hαsq_ne] at this; rw [← hwnorm]; linarith
    · left; have := t.2.2.2; rw [div_eq_iff hαsq_ne] at this; rw [← hwnorm]; linarith
    · right; left; have := t.2.2.2; rw [div_eq_iff hαsq_ne] at this; rw [← hwnorm]; linarith
    · right; left; have := t.2.2.2; rw [div_eq_iff hαsq_ne] at this; rw [← hwnorm]; linarith
    · right; right; have := t.2.2.2; rw [div_eq_iff hαsq_ne] at this; rw [← hwnorm]; linarith
    · right; right; have := t.2.2.2; rw [div_eq_iff hαsq_ne] at this; rw [← hwnorm]; linarith
  constructor
  · -- At most two distinct root lengths (otherwise `r₁ < r₂ < r₃` forces `r₃² ≥ 4 r₁²`, contradicting `hratio`!).
    by_contra hgt
    push Not at hgt
    have hfin : ((fun α : E => ‖α‖) '' R.Φ).Finite := R.finite.image _
    have h3 : 3 ≤ hfin.toFinset.card := by rwa [Set.ncard_eq_toFinset_card _ hfin] at hgt
    obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq h3
    rw [Finset.card_eq_three] at hs_card
    rcases hs_card with ⟨a, b, c, hab, hac, hbc, rfl⟩
    -- Sort `a, b, c` into `r₁ < r₂ < r₃`:
    have hmem : ∀ r ∈ ({a, b, c} : Finset ℝ), ∃ α ∈ R.Φ, ‖α‖ = r := fun r hr =>
      (hfin.mem_toFinset.mp (hs_sub hr))
    have hno3 : ∀ r₁ r₂ r₃ : ℝ, r₁ < r₂ → r₂ < r₃ →
        (∃ α ∈ R.Φ, ‖α‖ = r₁) → (∃ β ∈ R.Φ, ‖β‖ = r₂) → (∃ γ ∈ R.Φ, ‖γ‖ = r₃) → False := by
      rintro r₁ r₂ r₃ h12 h23 ⟨α, hα, rfl⟩ ⟨β, hβ, rfl⟩ ⟨γ, hγ, rfl⟩
      have hαp : 0 < ‖α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (R.ne_zero hα))
      have h12sq : ‖α‖ ^ 2 < ‖β‖ ^ 2 := sq_lt_sq' (by linarith [norm_nonneg α, norm_nonneg β]) h12
      have h23sq : ‖β‖ ^ 2 < ‖γ‖ ^ 2 := sq_lt_sq' (by linarith [norm_nonneg β, norm_nonneg γ]) h23
      rcases hratio α hα β hβ h12.le with h1 | h1 | h1
      · linarith
      · rcases hratio β hβ γ hγ h23.le with h2 | h2 | h2
        · linarith
        · rcases hratio α hα γ hγ (h12.trans h23).le with h3' | h3' | h3' <;> linarith
        · rcases hratio α hα γ hγ (h12.trans h23).le with h3' | h3' | h3' <;> linarith
      · rcases hratio β hβ γ hγ h23.le with h2 | h2 | h2
        · linarith
        · rcases hratio α hα γ hγ (h12.trans h23).le with h3' | h3' | h3' <;> linarith
        · rcases hratio α hα γ hγ (h12.trans h23).le with h3' | h3' | h3' <;> linarith
    have ha' := hmem a (by simp)
    have hb' := hmem b (by simp)
    have hc' := hmem c (by simp)
    rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2 <;>
      rcases lt_or_gt_of_ne hbc with h3' | h3'
    · exact hno3 a b c h1 h3' ha' hb' hc'
    · exact hno3 a c b h2 h3' ha' hc' hb'
    · exfalso; linarith
    · exact hno3 c a b h2 h1 hc' ha' hb'
    · exact hno3 b a c h1 h2 hb' ha' hc'
    · exfalso; linarith
    · exact hno3 b c a h3' h2 hb' hc' ha'
    · exact hno3 c b a h3' h1 hc' hb' ha'
  · -- All roots of equal length are `W`-conjugate!
    intro α hα β hβ hlen
    obtain ⟨w, hw⟩ := hex_nonorth α hα β hβ
    -- Flip sign if `⟪w α, β⟫ < 0` using `σ_{w α} * w` (which sends `α ↦ -w α`).
    obtain ⟨u, hu_pos⟩ : ∃ u : R.weylGroup, 0 < ⟪u.1 α, β⟫ := by
      rcases lt_or_gt_of_ne hw with hneg | hpos
      · refine ⟨⟨reflectionEquiv (w.1 α), R.reflectionEquiv_mem_weylGroup (R.weylGroup_mapsTo w.2 α hα)⟩ * w, ?_⟩
        change 0 < ⟪reflection (w.1 α) (w.1 α), β⟫
        rw [reflection_self (R.ne_zero (R.weylGroup_mapsTo w.2 α hα)), inner_neg_left]
        linarith
      · exact ⟨w, hpos⟩
    have huαΦ : u.1 α ∈ R.Φ := R.weylGroup_mapsTo u.2 α hα
    have hunorm : ‖u.1 α‖ = ‖β‖ := by
      rw [← hlen, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, R.weylGroup_inner u.2]
    by_cases heq : β = u.1 α
    · exact ⟨u, heq.symm⟩
    have hneg : β ≠ -u.1 α := by
      intro h; rw [h, inner_neg_right] at hu_pos
      have := real_inner_self_pos.mpr (R.ne_zero huαΦ); linarith
    have hdiffΦ : u.1 α - β ∈ R.Φ := (R.lemma_9_4 huαΦ hβ heq hneg).1 hu_pos
    -- Since `‖u α‖ = ‖β‖` and `⟪u α, β⟫ > 0`, Table 1 gives `2 ⟪u α, β⟫ = ⟪β, β⟫`,
    -- so `σ_{u α - β}(u α) = β`!
    have hsq_eq : ⟪u.1 α, u.1 α⟫ = ⟪β, β⟫ := by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hunorm]
    have hinner_half : 2 * ⟪u.1 α, β⟫ = ⟪β, β⟫ := by
      have hβp : 0 < ⟪β, β⟫ := real_inner_self_pos.mpr (R.ne_zero hβ)
      rcases R.table_9_4 huαΦ hβ heq hneg hunorm.le with t | t | t | t | t | t | t
      · exfalso; have := (cartanBracket_eq_zero_iff (R.ne_zero hβ)).mp t.1; linarith
      · have := t.1; rw [cartanBracket, div_eq_iff hβp.ne'] at this; linarith
      · exfalso; have := t.1; rw [cartanBracket, div_eq_iff hβp.ne'] at this; linarith
      · exfalso; have := t.2.2.2; rw [hunorm, div_self (sq_pos_of_pos (norm_pos_iff.mpr (R.ne_zero hβ))).ne'] at this; norm_num at this
      · exfalso; have := t.2.2.2; rw [hunorm, div_self (sq_pos_of_pos (norm_pos_iff.mpr (R.ne_zero hβ))).ne'] at this; norm_num at this
      · exfalso; have := t.2.2.2; rw [hunorm, div_self (sq_pos_of_pos (norm_pos_iff.mpr (R.ne_zero hβ))).ne'] at this; norm_num at this
      · exfalso; have := t.2.2.2; rw [hunorm, div_self (sq_pos_of_pos (norm_pos_iff.mpr (R.ne_zero hβ))).ne'] at this; norm_num at this
    refine ⟨⟨reflectionEquiv (u.1 α - β), R.reflectionEquiv_mem_weylGroup hdiffΦ⟩ * u, ?_⟩
    change reflection (u.1 α - β) (u.1 α) = β
    rw [reflection_apply, cartanBracket]
    have hβu : ⟪β, u.1 α⟫ = ⟪u.1 α, β⟫ := real_inner_comm (u.1 α) β
    have hden : ⟪u.1 α - β, u.1 α - β⟫ = ⟪β, β⟫ := by
      simp only [inner_sub_left, inner_sub_right, hβu, hsq_eq]; linarith
    have hnum : 2 * ⟪u.1 α, u.1 α - β⟫ = ⟪β, β⟫ := by
      simp only [inner_sub_right, hsq_eq]; linarith
    rw [hden, hnum, div_self (real_inner_self_pos.mpr (R.ne_zero hβ)).ne', one_smul]
    abel

/-- **Lemma 10.4D** (Humphreys §10.4, p. 53):
Let `Φ` be irreducible (in particular when two distinct root lengths occur). Then the unique
maximal root `β` of Lemma 10.4A is long (`‖γ‖ ≤ ‖β‖` for all `γ ∈ Φ`). -/
theorem lemma_10_4D (hirr : R.IsIrreducible) {Δ : Set E} (hΔ : R.IsBase Δ) {β : E}
    (hβΦ : β ∈ R.Φ) (hmax : ∀ γ ∈ R.Φ, R.rootOrder Δ γ β) :
    ∀ γ ∈ R.Φ, ‖γ‖ ≤ ‖β‖ := by
  haveI : Finite R.Φ := R.finite.to_subtype
  haveI : Nonempty R.Φ := hirr.1.to_subtype
  haveI : R.toRootPairing.IsIrreducible := (R.isIrreducible_iff_mathlib).mp hirr
  let b := R.toMathlibBase hΔ
  have hβ_eq : (⟨β, hβΦ⟩ : R.Φ) = b.highestRoot :=
    (b.forall_root_sub_mem_posRootCone_iff).mp fun j => by
      rw [R.posRootCone_toMathlibBase hΔ, ← R.rootOrder_iff hΔ]
      exact hmax j.1 j.2
  intro γ hγ
  have hlen := b.rootLength_le_rootLength_highestRoot R.toRootPositiveForm ⟨γ, hγ⟩
  rw [← hβ_eq, R.toRootPositiveForm_rootLength, R.toRootPositiveForm_rootLength,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hlen
  exact le_of_sq_le_sq hlen (norm_nonneg β)

end Sec10_4

end HumphreysRootSystem

end HumphreysCh3
