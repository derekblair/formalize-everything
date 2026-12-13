/-
Copyright (c) 2026 Formalize-Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Humphreys.Ch3.Exercises9
import Humphreys.Ch3.SimpleRootsWeyl10
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
import TauCeti.LinearAlgebra.RootSystem.LongestElement

/-!
# Humphreys, Chapter III, §10 Exercises (pp. 54–55)

Formalization of all 14 exercises of §10 from J. E. Humphreys,
*Introduction to Lie Algebras and Representation Theory* (GTM 9, 1972; 3rd printing, revised, 1980),
pp. 54–55:

* `exercise_10_1`: `Δ^∨ = {α^∨ | α ∈ Δ}` is a base of `Φ^∨` (with the same Weyl chambers).
* `exercise_10_2`: for any `Δ' ⊆ Δ`, `(span_ℤ Δ') ∩ Φ = (span_ℝ Δ') ∩ Φ` is a root system in
  `span_ℝ Δ'` with base `Δ'` and rank `|Δ'|` (in particular rank 2 for `{α, β}`, `α ≠ β`).
* `exercise_10_3`: every rank-2 root system is isomorphic to one of `A₁ × A₁`, `A₂`, `B₂`, `G₂`.
* `exercise_10_4`: direct verification of Corollary 10.2A for `G₂`.
* `exercise_10_5`: if `σ ∈ W` is a product of `t` simple reflections, then `t ≡ ℓ(σ) [MOD 2]`.
* `exercise_10_6`: `sn : W →* ℤˣ`, `sn(σ) = (-1)^{ℓ(σ)}` is a group homomorphism, and
  `W(A₂) ≃* S₃`.
* `exercise_10_7`: the intersection of positive open half-spaces for any basis of `E` is nonempty.
* `exercise_10_8`: length in the rank-2 parabolic subgroup `W_{αβ}` coincides with length in `W`.
* `exercise_10_9`: unique longest element `w₀ ∈ W` sending `Φ⁺` to `Φ⁻`, `w₀² = 1`, `ℓ(w₀) = |Φ⁺|`
  (strict maximum), and every reduced expression of `w₀` uses every simple reflection `σ_α` (`α ∈ Δ`).
* `exercise_10_10`: a root-lattice vector `λ = ∑ k_i α_i` (all `k_i ≥ 0` or all `k_i ≤ 0`) is either
  a scalar multiple of a root or `W`-conjugate to a vector with both positive and negative simple
  coordinates.
* `exercise_10_11`: for irreducible `Φ`, `Φ^∨` is irreducible; single-length implies `Φ^∨ ≃ Φ`;
  two-length implies `Φ^∨` has two lengths swapping long ↔ short; and `Φ` has a unique maximal short
  root relative to `≺`.
* `exercise_10_12`: no nontrivial `σ ∈ W` fixes any `λ ∈ C(Δ)`.
* `exercise_10_13`: the only reflections in `W` are `σ_α` (`α ∈ Φ`).
* `exercise_10_14`: every point of `E` is `W`-conjugate to a point in `\overline{C(Δ)}`.
-/

open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace HumphreysCh3

section SharedHelpers

variable {E E₁ E₂ : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

/-- Convert a Mathlib `RootPairing.Equiv` between `R₁.toRootPairing` and `R₂.toRootPairing` into
a `RootSystemIso R₁ R₂`. -/
def RootSystemIso.ofMathlibEquiv {R₁ : HumphreysRootSystem E₁} {R₂ : HumphreysRootSystem E₂}
    (e : R₁.toRootPairing.Equiv R₂.toRootPairing) : RootSystemIso R₁ R₂ where
  toLinearEquiv := LinearEquiv.ofBijective e.toHom.weightMap e.bijective_weightMap
  image_roots := by
    ext y
    simp only [Set.mem_image, LinearEquiv.ofBijective_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h : e.toHom.weightMap (R₁.toRootPairing.root ⟨x, hx⟩) =
          R₂.toRootPairing.root (e.toHom.indexEquiv ⟨x, hx⟩) :=
        congrFun e.toHom.root_weightMap ⟨x, hx⟩
      change e.toHom.weightMap x = (e.toHom.indexEquiv ⟨x, hx⟩).1 at h
      rw [h]; exact (e.toHom.indexEquiv ⟨x, hx⟩).2
    · intro hy
      let j : R₂.Φ := ⟨y, hy⟩
      let i : R₁.Φ := e.toHom.indexEquiv.symm j
      refine ⟨i.1, i.2, ?_⟩
      have h : e.toHom.weightMap (R₁.toRootPairing.root i) =
          R₂.toRootPairing.root (e.toHom.indexEquiv i) :=
        congrFun e.toHom.root_weightMap i
      change e.toHom.weightMap i.1 = (e.toHom.indexEquiv i).1 at h
      rw [h]; simp [i, j]
  map_cartanBracket := by
    intro α hα β hβ
    simp only [LinearEquiv.ofBijective_apply]
    have hα' : e.toHom.weightMap α = (e.toHom.indexEquiv ⟨α, hα⟩).1 :=
      congrFun e.toHom.root_weightMap ⟨α, hα⟩
    have hβ' : e.toHom.weightMap β = (e.toHom.indexEquiv ⟨β, hβ⟩).1 :=
      congrFun e.toHom.root_weightMap ⟨β, hβ⟩
    rw [hα', hβ', ← R₂.toRootPairing_pairing]
    exact e.toHom.pairing.trans (R₁.toRootPairing_pairing ⟨β, hβ⟩ ⟨α, hα⟩)

/-- Two root systems with bases in Cartan-bracket-preserving bijection are isomorphic via a
unique `RootSystemIso` extending the bijection on bases (preview of Proposition 11.1, used here
for Exercise 10.3 and reused in §11). -/
def isoOfBaseCartanBracketEq {R₁ : HumphreysRootSystem E₁} {R₂ : HumphreysRootSystem E₂}
    {Δ₁ : Set E₁} {Δ₂ : Set E₂} (hΔ₁ : R₁.IsBase Δ₁) (hΔ₂ : R₂.IsBase Δ₂)
    (e : Δ₁ ≃ Δ₂)
    (hcart : ∀ α β : Δ₁, cartanBracket (e α).1 (e β).1 = cartanBracket α.1 β.1) :
    RootSystemIso R₁ R₂ := by
  classical
  have : Finite R₁.Φ := R₁.finite.to_subtype
  have : Finite R₂.Φ := R₂.finite.to_subtype
  let b₁ := R₁.toMathlibBase hΔ₁
  let b₂ := R₂.toMathlibBase hΔ₂
  let e_supp : b₁.support ≃ b₂.support :=
    { toFun := fun i =>
        let α : Δ₁ := ⟨i.1.1, (R₁.mem_toMathlibBase_support hΔ₁ i.1).mp i.2⟩
        ⟨⟨(e α).1, hΔ₂.1 (e α).2⟩, (R₂.mem_toMathlibBase_support hΔ₂ _).mpr (e α).2⟩
      invFun := fun j =>
        let β : Δ₂ := ⟨j.1.1, (R₂.mem_toMathlibBase_support hΔ₂ j.1).mp j.2⟩
        ⟨⟨(e.symm β).1, hΔ₁.1 (e.symm β).2⟩, (R₁.mem_toMathlibBase_support hΔ₁ _).mpr (e.symm β).2⟩
      left_inv := fun i => by
        apply Subtype.ext; apply Subtype.ext
        dsimp only
        exact congrArg Subtype.val
          (e.symm_apply_apply ⟨i.1.1, (R₁.mem_toMathlibBase_support hΔ₁ i.1).mp i.2⟩)
      right_inv := fun j => by
        apply Subtype.ext; apply Subtype.ext
        dsimp only
        exact congrArg Subtype.val
          (e.apply_symm_apply ⟨j.1.1, (R₂.mem_toMathlibBase_support hΔ₂ j.1).mp j.2⟩) }
  have he : ∀ i j : b₁.support, b₂.cartanMatrix (e_supp i) (e_supp j) = b₁.cartanMatrix i j := by
    intro i j
    apply Int.cast_injective (α := ℝ)
    simp only [RootPairing.Base.cartanMatrix, RootPairing.Base.cartanMatrixIn_def,
      R₁.toRootPairing_pairingIn_cast, R₂.toRootPairing_pairingIn_cast]
    exact hcart ⟨i.1.1, (R₁.mem_toMathlibBase_support hΔ₁ i.1).mp i.2⟩
      ⟨j.1.1, (R₁.mem_toMathlibBase_support hΔ₁ j.1).mp j.2⟩
  exact RootSystemIso.ofMathlibEquiv (b₁.equivOfCartanMatrixEq b₂ e_supp he)

lemma isoOfBaseCartanBracketEq_apply {R₁ : HumphreysRootSystem E₁} {R₂ : HumphreysRootSystem E₂}
    {Δ₁ : Set E₁} {Δ₂ : Set E₂} (hΔ₁ : R₁.IsBase Δ₁) (hΔ₂ : R₂.IsBase Δ₂)
    (e : Δ₁ ≃ Δ₂)
    (hcart : ∀ α β : Δ₁, cartanBracket (e α).1 (e β).1 = cartanBracket α.1 β.1)
    (α : Δ₁) :
    (isoOfBaseCartanBracketEq hΔ₁ hΔ₂ e hcart).toLinearEquiv α.1 = (e α).1 := by
  classical
  dsimp only [isoOfBaseCartanBracketEq, RootSystemIso.ofMathlibEquiv,
    RootPairing.Base.equivOfCartanMatrixEq, RootPairing.Equiv.mk', LinearEquiv.ofBijective_apply]
  let i : (R₁.toMathlibBase hΔ₁).support :=
    ⟨⟨α.1, hΔ₁.1 α.2⟩, (R₁.mem_toMathlibBase_support hΔ₁ _).mpr α.2⟩
  have h1 : (R₁.toMathlibBase hΔ₁).toWeightBasis i = α.1 := by
    simp [RootPairing.Base.toWeightBasis, i]
  change ((R₁.toMathlibBase hΔ₁).toWeightBasis.equiv (R₂.toMathlibBase hΔ₂).toWeightBasis _) α.1 = (e α).1
  rw [← h1, Module.Basis.equiv_apply]
  simp [RootPairing.Base.toWeightBasis, i]

/-- A hyperplane `H` in `E` has `finrank H + 1 = finrank E`. -/
lemma finrank_of_isHyperplane {H : Submodule ℝ E} (hH : IsHyperplane H) :
    Module.finrank ℝ H + 1 = Module.finrank ℝ E := by
  have h1 := Submodule.finrank_quotient_add_finrank H
  rw [IsHyperplane] at hH
  omega

/-- Every reflecting hyperplane `P_v` (`v ≠ 0`) has `finrank P_v + 1 = finrank E`. -/
lemma finrank_reflectingHyperplane {v : E} (hv : v ≠ 0) :
    Module.finrank ℝ (reflectingHyperplane v) + 1 = Module.finrank ℝ E :=
  finrank_of_isHyperplane (isHyperplane_reflectingHyperplane hv)

/-- Over `ℝ`, a subspace `H` not contained in any of finitely many subspaces `S ∈ T` contains a
vector lying outside every `S ∈ T`. (Used in Exercises 10.10 and 10.13.) -/
lemma exists_mem_subspace_not_mem_finset (H : Submodule ℝ E) (T : Finset (Submodule ℝ E))
    (hnot : ∀ U ∈ T, ¬ H ≤ U) :
    ∃ x ∈ H, ∀ U ∈ T, x ∉ U := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, H.zero_mem, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert U T' hU_not ih =>
    have hnot' : ∀ V ∈ T', ¬ H ≤ V := fun V hV => hnot V (Finset.mem_insert_of_mem hV)
    obtain ⟨x, hxH, hxT'⟩ := ih hnot'
    by_cases hxU : x ∈ U
    · have hnotU : ¬ H ≤ U := hnot U (Finset.mem_insert_self U T')
      rw [SetLike.not_le_iff_exists] at hnotU
      obtain ⟨y, hyH, hyU⟩ := hnotU
      -- For each `V ∈ T'`, `{t : ℝ | x + t • y ∈ V}` has at most one element!
      have hfin_V : ∀ V ∈ T', ({t : ℝ | x + t • y ∈ V}).Finite := by
        intro V hV
        refine Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ => ?_
        by_contra hne
        have hsub : (t₁ - t₂) • y ∈ V := by
          have := V.sub_mem ht₁ ht₂
          rwa [show (x + t₁ • y) - (x + t₂ • y) = (t₁ - t₂) • y by rw [sub_smul]; abel] at this
        have hyV : y ∈ V := by
          have := V.smul_mem (t₁ - t₂)⁻¹ hsub
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
        have hxV : x ∈ V := by
          have := V.sub_mem ht₁ (V.smul_mem t₁ hyV)
          rwa [add_sub_cancel_right] at this
        exact hxT' V hV hxV
      have hbad_fin : ({(0 : ℝ)} ∪ ⋃ V ∈ (T' : Set (Submodule ℝ E)), {t : ℝ | x + t • y ∈ V}).Finite :=
        (Set.finite_singleton 0).union (T'.finite_toSet.biUnion hfin_V)
      have hnot_univ : ({(0 : ℝ)} ∪ ⋃ V ∈ (T' : Set (Submodule ℝ E)), {t : ℝ | x + t • y ∈ V}) ≠ Set.univ :=
        fun h => Set.infinite_univ (h ▸ hbad_fin)
      obtain ⟨t, ht_not⟩ := Set.nonempty_compl.mpr hnot_univ
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
        Finset.mem_coe, Set.mem_ofPred_eq, not_or, not_exists] at ht_not
      refine ⟨x + t • y, H.add_mem hxH (H.smul_mem t hyH), fun W hW => ?_⟩
      rcases Finset.mem_insert.mp hW with rfl | hW'
      · intro hmem
        have hty : t • y ∈ W := by
          have := W.sub_mem hmem hxU
          rwa [add_sub_cancel_left] at this
        have hyW : y ∈ W := by
          have := W.smul_mem t⁻¹ hty
          rwa [smul_smul, inv_mul_cancel₀ ht_not.1, one_smul] at this
        exact hyU hyW
      · exact ht_not.2 W hW'
    · refine ⟨x, hxH, fun W hW => ?_⟩
      rcases Finset.mem_insert.mp hW with rfl | hW'
      · exact hxU
      · exact hxT' W hW'

end SharedHelpers

namespace HumphreysRootSystem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (R : HumphreysRootSystem E)

/-! ## Exercise 10.1 (p. 54): Dual base `Δ^∨` of `Φ^∨` -/

/-- **Exercise 10.1** (Humphreys §10, p. 54):
If `Δ` is a base of `Φ`, then `Δ^∨ = {α^∨ | α ∈ Δ}` is a base of the dual root system `Φ^∨`,
with identical fundamental Weyl chamber `C_{Φ^∨}(Δ^∨) = C_Φ(Δ)`. -/
theorem exercise_10_1 {Δ : Set E} (hΔ : R.IsBase Δ) :
    R.dual.IsBase (corootVec '' Δ) ∧
    R.dual.fundamentalWeylChamber (corootVec '' Δ) = R.fundamentalWeylChamber Δ := by
  have : Finite R.Φ := R.finite.to_subtype
  let b := R.toMathlibBase hΔ
  have hsub : corootVec '' Δ ⊆ R.dual.Φ := Set.image_mono hΔ.1
  have hli : LinearIndepOn ℝ (fun x : E => x) (corootVec '' Δ) := by
    have h1 : LinearIndepOn ℝ R.toRootPairing.flip.root (b.support : Set R.Φ) :=
      b.flip.linearIndepOn_root
    have hfun : (R.toRootPairing.flip.root : R.Φ → E) = fun α => corootVec α.1 := rfl
    rw [hfun] at h1
    have hinj : Set.InjOn (fun α : R.Φ => corootVec α.1) (b.support : Set R.Φ) := by
      intro x _ y _ hxy
      exact Subtype.ext (corootVec_inj (R.ne_zero x.2) (R.ne_zero y.2) hxy)
    rw [linearIndepOn_iff_image hinj] at h1
    have himg : (fun α : R.Φ => corootVec α.1) '' (b.support : Set R.Φ) = corootVec '' Δ := by
      ext v
      simp only [Set.mem_image, Finset.mem_coe, b, mem_toMathlibBase_support]
      exact ⟨fun ⟨a, ha, h⟩ => ⟨a.1, ha, h⟩, fun ⟨α, hα, h⟩ => ⟨⟨α, hΔ.1 hα⟩, hα, h⟩⟩
    rwa [himg] at h1
  have hspan : Submodule.span ℝ (corootVec '' Δ) = ⊤ := by
    rw [eq_top_iff, ← hΔ.2.2.1, Submodule.span_le]
    intro α hα
    have hpos : ⟪α, α⟫ ≠ 0 := (real_inner_self_pos.mpr (R.ne_zero (hΔ.1 hα))).ne'
    have hmem : corootVec α ∈ Submodule.span ℝ (corootVec '' Δ) :=
      Submodule.subset_span ⟨α, hα, rfl⟩
    have hsmul := Submodule.smul_mem _ (⟪α, α⟫ / 2) hmem
    have heq : (⟪α, α⟫ / 2) • corootVec α = α := by
      rw [corootVec, smul_smul]
      have : ⟪α, α⟫ / 2 * (2 / ⟪α, α⟫) = 1 := by field_simp [hpos]
      rw [this, one_smul]
    rwa [heq] at hsmul
  have hB2 : ∀ β' ∈ R.dual.Φ, β' ∈ AddSubmonoid.closure (corootVec '' Δ) ∨
      -β' ∈ AddSubmonoid.closure (corootVec '' Δ) := by
    rintro _ ⟨α, hα, rfl⟩
    have himg : R.toRootPairing.flip.root '' (b.flip.support : Set R.Φ) = corootVec '' Δ := by
      ext v
      simp only [Set.mem_image, Finset.mem_coe]
      change (∃ a : R.Φ, a ∈ b.support ∧ corootVec a.1 = v) ↔ ∃ a ∈ Δ, corootVec a = v
      simp only [b, mem_toMathlibBase_support]
      exact ⟨fun ⟨a, ha, h⟩ => ⟨a.1, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨⟨a, hΔ.1 ha⟩, ha, h⟩⟩
    have hmem := b.flip.root_mem_or_neg_mem ⟨α, hα⟩
    rwa [himg] at hmem
  refine ⟨⟨hsub, hli, hspan, hB2⟩, ?_⟩
  ext x
  simp only [fundamentalWeylChamber, Set.mem_ofPred_eq, Set.forall_mem_image]
  constructor
  · intro h α hα
    have hx := h hα
    rw [corootVec, real_inner_smul_right] at hx
    have hpos : 0 < 2 / ⟪α, α⟫ := div_pos two_pos (real_inner_self_pos.mpr (R.ne_zero (hΔ.1 hα)))
    exact (mul_pos_iff_of_pos_left hpos).mp hx
  · intro h α hα
    rw [corootVec, real_inner_smul_right]
    exact mul_pos (div_pos two_pos (real_inner_self_pos.mpr (R.ne_zero (hΔ.1 hα)))) (h α hα)

/-! ## Exercise 10.2 (p. 54): Parabolic root subsystems generated by `Δ' ⊆ Δ` -/

/-- For any subset `Δ' ⊆ Δ` of a base `Δ`, every root lying in `span_ℝ Δ'` actually lies in
`AddSubmonoid.closure Δ' ∪ -AddSubmonoid.closure Δ'` (hence in `AddSubgroup.closure Δ'`). -/
lemma mem_pos_or_neg_closure_of_mem_span_subset {Δ Δ' : Set E} (hΔ : R.IsBase Δ) (hsub : Δ' ⊆ Δ)
    {β : E} (hβ : β ∈ R.Φ) (hspan : β ∈ Submodule.span ℝ Δ') :
    β ∈ AddSubmonoid.closure Δ' ∨ -β ∈ AddSubmonoid.closure Δ' := by
  classical
  haveI : Fintype Δ := hΔ.finite.fintype
  obtain ⟨k, hk_eq, hsign⟩ := hΔ.coords_int_of_mem R hβ
  -- Since `β ∈ span ℝ Δ'` and `Δ` is linearly independent, `k α = 0` for all `α ∈ Δ \ Δ'`.
  have hk_zero : ∀ α : Δ, α.1 ∉ Δ' → k α = 0 := by
    have hcoord : ∀ α : Δ, (IsBase.toBasis R hΔ).coord α β = (k α : ℝ) := by
      intro α
      rw [hk_eq, map_sum]
      rw [Finset.sum_eq_single α]
      · rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, ← IsBase.toBasis_apply R hΔ α,
          Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
      · intro γ _ hγα
        rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, ← IsBase.toBasis_apply R hΔ γ,
          Module.Basis.repr_self, Finsupp.single_eq_of_ne hγα.symm, mul_zero]
      · intro h; exact absurd (Finset.mem_univ α) h
    intro α hαnot
    have h0 : (IsBase.toBasis R hΔ).coord α β = 0 := by
      refine Submodule.span_induction (fun y hy => ?_) (by simp)
        (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun r _ _ ha => by rw [map_smul, ha, smul_zero]) hspan
      let γ : Δ := ⟨y, hsub hy⟩
      have hne : γ ≠ α := fun h => hαnot (congrArg Subtype.val h ▸ hy)
      change (IsBase.toBasis R hΔ).coord α γ.1 = 0
      rw [Module.Basis.coord_apply, ← IsBase.toBasis_apply R hΔ γ,
        Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm]
    have hkR : (k α : ℝ) = 0 := by rw [← hcoord α, h0]
    exact Int.cast_injective hkR
  rcases hsign with ⟨hpos, _⟩ | ⟨hneg, _⟩
  · left
    rw [hk_eq]
    refine sum_mem fun α _ => ?_
    by_cases hα' : α.1 ∈ Δ'
    · rw [Int.cast_smul_eq_zsmul, ← Int.toNat_of_nonneg (hpos α), natCast_zsmul]
      exact nsmul_mem (AddSubmonoid.subset_closure hα') _
    · rw [hk_zero α hα']; simp
  · right
    have hneg_eq : -β = ∑ α : Δ, ((-k α : ℤ) : ℝ) • α.1 := by
      rw [hk_eq, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ => by push_cast; rw [neg_smul]
    rw [hneg_eq]
    refine sum_mem fun α _ => ?_
    by_cases hα' : α.1 ∈ Δ'
    · rw [Int.cast_smul_eq_zsmul, ← Int.toNat_of_nonneg (by linarith [hneg α] : 0 ≤ -k α),
        natCast_zsmul]
      exact nsmul_mem (AddSubmonoid.subset_closure hα') _
    · rw [hk_zero α hα']; simp

/-- For any subset `Δ' ⊆ Δ` of a base `Δ`, the parabolic subset `Φ_{Δ'} = (span_ℝ Δ') ∩ Φ`
(which equals `(span_ℤ Δ') ∩ Φ`) forms a `HumphreysRootSystem` in `E_{Δ'} = Submodule.span ℝ Δ'`. -/
def parabolicRootSystem {Δ : Set E} (hΔ : R.IsBase Δ) (Δ' : Set E) (hsub : Δ' ⊆ Δ) :
    HumphreysRootSystem (Submodule.span ℝ Δ') :=
  mkSubspaceRootSystem R (R.Φ ∩ (Submodule.span ℝ Δ' : Set E)) Set.inter_subset_left
    (Submodule.span ℝ Δ')
    (le_antisymm
      (Submodule.span_le.mpr Set.inter_subset_right)
      (Submodule.span_mono fun α hα => ⟨hΔ.1 (hsub hα), Submodule.subset_span hα⟩))
    (fun α hα β hβ =>
      ⟨R.reflection_mapsTo α hα.1 β hβ.1, by
        rw [reflection_apply]
        exact Submodule.sub_mem _ hβ.2 (Submodule.smul_mem _ _ hα.2)⟩)

lemma parabolicRootSystem_roots_eq_intSpan {Δ : Set E} (hΔ : R.IsBase Δ) (Δ' : Set E)
    (hsub : Δ' ⊆ Δ) :
    (Subtype.val : Submodule.span ℝ Δ' → E) '' (R.parabolicRootSystem hΔ Δ' hsub).Φ =
      (AddSubgroup.closure Δ' : Set E) ∩ R.Φ := by
  ext x
  simp only [Set.mem_image, parabolicRootSystem, mkSubspaceRootSystem, Set.mem_preimage,
    Submodule.coe_subtype, Set.mem_inter_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨⟨v, hv⟩, ⟨hvΦ, _⟩, rfl⟩
    refine ⟨?_, hvΦ⟩
    rcases R.mem_pos_or_neg_closure_of_mem_span_subset hΔ hsub hvΦ hv with h | h
    · exact AddSubmonoid.closure_le.mpr (fun y hy => AddSubgroup.subset_closure hy) h
    · have h1 : -v ∈ AddSubgroup.closure Δ' :=
        AddSubmonoid.closure_le.mpr (fun y hy => AddSubgroup.subset_closure hy) h
      simpa using AddSubgroup.neg_mem _ h1
  · rintro ⟨hxZ, hxΦ⟩
    have hxR : x ∈ Submodule.span ℝ Δ' := by
      refine AddSubgroup.closure_induction (fun y hy => Submodule.subset_span hy)
        (Submodule.zero_mem _) (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb)
        (fun _ _ ha => Submodule.neg_mem _ ha) hxZ
    exact ⟨⟨x, hxR⟩, ⟨hxΦ, hxR⟩, rfl⟩

lemma parabolicRootSystem_isBase {Δ : Set E} (hΔ : R.IsBase Δ) (Δ' : Set E) (hsub : Δ' ⊆ Δ) :
    (R.parabolicRootSystem hΔ Δ' hsub).IsBase
      ((Submodule.span ℝ Δ').subtype ⁻¹' Δ') := by
  let E' := Submodule.span ℝ Δ'
  let Δ'_sub : Set E' := E'.subtype ⁻¹' Δ'
  have himg : Subtype.val '' Δ'_sub = Δ' := by
    ext x
    simp only [Set.mem_image, Δ'_sub, Set.mem_preimage, Submodule.coe_subtype]
    exact ⟨fun ⟨v, hv, h⟩ => h ▸ hv, fun hx => ⟨⟨x, Submodule.subset_span hx⟩, hx, rfl⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv
    exact ⟨hΔ.1 (hsub hv), v.2⟩
  · -- Linear independence inherited from `Δ' ⊆ Δ`.
    have hli : LinearIndepOn ℝ (fun x : E => x) Δ' := hΔ.2.1.mono hsub
    have hli' : LinearIndepOn ℝ (Subtype.val : E' → E) Δ'_sub := by
      rw [linearIndepOn_iff_image Subtype.val_injective.injOn, himg]
      exact hli
    have hmap : (Subtype.val : E' → E) = E'.subtype := rfl
    rw [hmap] at hli'
    exact hli'.of_comp E'.subtype
  · -- `Δ'_sub` spans `E'`.
    rw [eq_top_iff]
    intro v _
    have hspan_map : (Submodule.span ℝ Δ'_sub).map E'.subtype = E' := by
      rw [Submodule.map_span]
      change Submodule.span ℝ (Subtype.val '' Δ'_sub) = E'
      rw [himg]
    have hv : (v : E) ∈ (Submodule.span ℝ Δ'_sub).map E'.subtype := hspan_map.symm ▸ v.2
    rcases Submodule.mem_map.mp hv with ⟨w, hw, hweq⟩
    have : w = v := Subtype.ext hweq
    rwa [← this]
  · intro v hv
    have hposneg := R.mem_pos_or_neg_closure_of_mem_span_subset hΔ hsub hv.1 v.2
    have hcl_map : AddSubmonoid.map E'.subtype.toAddMonoidHom (AddSubmonoid.closure Δ'_sub) =
        AddSubmonoid.closure Δ' := by
      rw [AddMonoidHom.map_mclosure]
      congr 1
    rcases hposneg with h | h
    · left
      rw [← hcl_map] at h
      rcases AddSubmonoid.mem_map.mp h with ⟨w, hw, hweq⟩
      have : w = v := Subtype.ext hweq
      rwa [← this]
    · right
      rw [← hcl_map] at h
      rcases AddSubmonoid.mem_map.mp h with ⟨w, hw, hweq⟩
      have : w = -v := Subtype.ext hweq
      rwa [← this]

/-- **Exercise 10.2** (Humphreys §10, p. 54):
1. For any subset `Δ' ⊆ Δ` of a base `Δ`, `Φ_{Δ'} = (span_ℤ Δ') ∩ Φ` is a root system in
   `E_{Δ'} = span_ℝ Δ'` with base `Δ'` and rank `Δ'.ncard`.
2. In particular, for distinct `α, β ∈ Δ`, `(ℤα + ℤβ) ∩ Φ` is a root system of rank 2 in
   `ℝα + ℝβ` with base `{α, β}`. -/
theorem exercise_10_2 {Δ : Set E} (hΔ : R.IsBase Δ) :
    (∀ Δ' : Set E, (hsub : Δ' ⊆ Δ) →
      (Subtype.val : Submodule.span ℝ Δ' → E) '' (R.parabolicRootSystem hΔ Δ' hsub).Φ =
        (AddSubgroup.closure Δ' : Set E) ∩ R.Φ ∧
      (R.parabolicRootSystem hΔ Δ' hsub).IsBase ((Submodule.span ℝ Δ').subtype ⁻¹' Δ') ∧
      (R.parabolicRootSystem hΔ Δ' hsub).rank = Δ'.ncard) ∧
    (∀ {α β : E} (hα : α ∈ Δ) (hβ : β ∈ Δ), α ≠ β →
      let hsub : ({α, β} : Set E) ⊆ Δ := Set.pair_subset hα hβ
      (Subtype.val : Submodule.span ℝ ({α, β} : Set E) → E) ''
          (R.parabolicRootSystem hΔ {α, β} hsub).Φ =
        {γ ∈ R.Φ | ∃ m n : ℤ, γ = m • α + n • β} ∧
      (R.parabolicRootSystem hΔ {α, β} hsub).rank = 2) := by
  have hgen : ∀ Δ' : Set E, (hsub : Δ' ⊆ Δ) →
      (Subtype.val : Submodule.span ℝ Δ' → E) '' (R.parabolicRootSystem hΔ Δ' hsub).Φ =
        (AddSubgroup.closure Δ' : Set E) ∩ R.Φ ∧
      (R.parabolicRootSystem hΔ Δ' hsub).IsBase ((Submodule.span ℝ Δ').subtype ⁻¹' Δ') ∧
      (R.parabolicRootSystem hΔ Δ' hsub).rank = Δ'.ncard := by
    intro Δ' hsub
    have hb := R.parabolicRootSystem_isBase hΔ Δ' hsub
    refine ⟨R.parabolicRootSystem_roots_eq_intSpan hΔ Δ' hsub, hb, ?_⟩
    rw [← hb.ncard_eq_rank]
    have himg : Subtype.val '' ((Submodule.span ℝ Δ').subtype ⁻¹' Δ') = Δ' := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage, Submodule.coe_subtype]
      exact ⟨fun ⟨v, hv, h⟩ => h ▸ hv, fun hx => ⟨⟨x, Submodule.subset_span hx⟩, hx, rfl⟩⟩
    exact (Set.ncard_image_of_injective _ Subtype.val_injective).symm.trans (congrArg Set.ncard himg)
  refine ⟨hgen, fun {α β} hα hβ hne => ?_⟩
  let hsub : ({α, β} : Set E) ⊆ Δ := Set.pair_subset hα hβ
  obtain ⟨hroots, _, hrank⟩ := hgen {α, β} hsub
  refine ⟨?_, ?_⟩
  · rw [hroots]
    ext γ
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hγZ, hγΦ⟩
      refine ⟨hγΦ, ?_⟩
      refine AddSubgroup.closure_induction
        (fun y hy => by
          rcases Set.mem_insert_iff.mp hy with rfl | hy'
          · exact ⟨1, 0, by simp⟩
          · rw [Set.mem_singleton_iff.mp hy']; exact ⟨0, 1, by simp⟩)
        ⟨0, 0, by simp⟩
        (fun _ _ _ _ ⟨m₁, n₁, h1⟩ ⟨m₂, n₂, h2⟩ =>
          ⟨m₁ + m₂, n₁ + n₂, by rw [h1, h2, add_zsmul, add_zsmul]; abel⟩)
        (fun _ _ ⟨m, n, h1⟩ => ⟨-m, -n, by rw [h1, neg_zsmul, neg_zsmul]; abel⟩) hγZ
    · rintro ⟨hγΦ, m, n, rfl⟩
      exact ⟨AddSubgroup.add_mem _
        (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_insert α _)) m)
        (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_insert_of_mem α (Set.mem_singleton β))) n),
        hγΦ⟩
  · rw [hrank, Set.ncard_pair hne]

/-! ## Exercise 10.3 (p. 54): Classification of rank-2 root systems -/

private lemma rootSystemA1xA1_isBase :
    rootSystemA1xA1.IsBase {vec2 1 0, vec2 0 1} := by
  have h10 : vec2 1 0 ∈ rootSystemA1xA1.Φ := ⟨(1, 0), by decide, by simp [vec2]⟩
  have h01 : vec2 0 1 ∈ rootSystemA1xA1.Φ := ⟨(0, 1), by decide, by simp [vec2]⟩
  have hspan : Submodule.span ℝ ({vec2 1 0, vec2 0 1} : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ :=
    vec2_span_top (by simp [vec2_apply_0, vec2_apply_1])
  have hli : LinearIndepOn ℝ (fun x : EuclideanSpace ℝ (Fin 2) => x) {vec2 1 0, vec2 0 1} := by
    have hcard : ({vec2 1 0, vec2 0 1} : Set (EuclideanSpace ℝ (Fin 2))).ncard = 2 :=
      Set.ncard_pair (by intro h; have := congrArg (fun v => v 0) h; simp [vec2_apply_0] at this)
    have hfin : ({vec2 1 0, vec2 0 1} : Set (EuclideanSpace ℝ (Fin 2))).Finite := by simp
    letI : Fintype ({vec2 1 0, vec2 0 1} : Set (EuclideanSpace ℝ (Fin 2))) := hfin.fintype
    have hcard' : Fintype.card ({vec2 1 0, vec2 0 1} : Set (EuclideanSpace ℝ (Fin 2))) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
      rw [← Set.Finite.card_toFinset hfin, ← Set.ncard_eq_toFinset_card _ hfin, hcard,
        finrank_euclideanSpace_fin]
    change LinearIndependent ℝ (Subtype.val : ({vec2 1 0, vec2 0 1} : Set _) → _)
    have htop : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) ≤
        Submodule.span ℝ (Set.range (Subtype.val : ({vec2 1 0, vec2 0 1} : Set _) → _)) := by
      rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hspan]
    exact linearIndependent_of_top_le_span_of_card_eq_finrank htop hcard'
  refine ⟨Set.pair_subset h10 h01, hli, hspan, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  simp only [Finset.mem_coe, a1xA1Coords, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · left; exact AddSubmonoid.subset_closure (by simp [vec2])
  · right
    have : -vec2 ((-1 : ℤ) : ℝ) ((0 : ℤ) : ℝ) = vec2 1 0 := by apply vec2_ext <;> simp [vec2]
    rw [this]; exact AddSubmonoid.subset_closure (by simp)
  · left; exact AddSubmonoid.subset_closure (by simp [vec2])
  · right
    have : -vec2 ((0 : ℤ) : ℝ) ((-1 : ℤ) : ℝ) = vec2 0 1 := by apply vec2_ext <;> simp [vec2]
    rw [this]; exact AddSubmonoid.subset_closure (by simp)

private lemma rootSystemB2_isBase :
    rootSystemB2.IsBase {vec2 1 0, vec2 (-1) 1} := by
  have hα : vec2 1 0 ∈ rootSystemB2.Φ := ⟨(1, 0), by decide, by simp [vec2]⟩
  have hβ : vec2 (-1) 1 ∈ rootSystemB2.Φ := ⟨(-1, 1), by decide, by simp [vec2]⟩
  have hspan : Submodule.span ℝ ({vec2 1 0, vec2 (-1) 1} : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ :=
    vec2_span_top (by simp [vec2_apply_0, vec2_apply_1])
  have hli : LinearIndepOn ℝ (fun x : EuclideanSpace ℝ (Fin 2) => x) {vec2 1 0, vec2 (-1) 1} := by
    have hcard : ({vec2 1 0, vec2 (-1) 1} : Set (EuclideanSpace ℝ (Fin 2))).ncard = 2 :=
      Set.ncard_pair (by intro h; have := congrArg (fun v => v 1) h; simp [vec2_apply_1] at this)
    have hfin : ({vec2 1 0, vec2 (-1) 1} : Set (EuclideanSpace ℝ (Fin 2))).Finite := by simp
    letI : Fintype ({vec2 1 0, vec2 (-1) 1} : Set (EuclideanSpace ℝ (Fin 2))) := hfin.fintype
    have hcard' : Fintype.card ({vec2 1 0, vec2 (-1) 1} : Set (EuclideanSpace ℝ (Fin 2))) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
      rw [← Set.Finite.card_toFinset hfin, ← Set.ncard_eq_toFinset_card _ hfin, hcard,
        finrank_euclideanSpace_fin]
    change LinearIndependent ℝ (Subtype.val : ({vec2 1 0, vec2 (-1) 1} : Set _) → _)
    have htop : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) ≤
        Submodule.span ℝ (Set.range (Subtype.val : ({vec2 1 0, vec2 (-1) 1} : Set _) → _)) := by
      rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hspan]
    exact linearIndependent_of_top_le_span_of_card_eq_finrank htop hcard'
  refine ⟨Set.pair_subset hα hβ, hli, hspan, ?_⟩
  have hmα : vec2 1 0 ∈ AddSubmonoid.closure ({vec2 1 0, vec2 (-1) 1} : Set _) :=
    AddSubmonoid.subset_closure (Set.mem_insert _ _)
  have hmβ : vec2 (-1) 1 ∈ AddSubmonoid.closure ({vec2 1 0, vec2 (-1) 1} : Set _) :=
    AddSubmonoid.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hm01 : vec2 0 1 ∈ AddSubmonoid.closure ({vec2 1 0, vec2 (-1) 1} : Set _) := by
    have : vec2 0 1 = vec2 1 0 + vec2 (-1) 1 := by apply vec2_ext <;> simp [vec2]
    rw [this]; exact AddSubmonoid.add_mem _ hmα hmβ
  have hm11 : vec2 1 1 ∈ AddSubmonoid.closure ({vec2 1 0, vec2 (-1) 1} : Set _) := by
    have : vec2 1 1 = vec2 1 0 + vec2 0 1 := by apply vec2_ext <;> simp [vec2]
    rw [this]; exact AddSubmonoid.add_mem _ hmα hm01
  rintro _ ⟨p, hp, rfl⟩
  simp only [Finset.mem_coe, b2Coords, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · left; simpa using hmα
  · right; convert hmα using 1; apply vec2_ext <;> simp [vec2]
  · left; simpa using hm01
  · right; convert hm01 using 1; apply vec2_ext <;> simp [vec2]
  · left; simpa using hm11
  · right; convert hm11 using 1; apply vec2_ext <;> simp [vec2]
  · left; simpa using hmβ
  · right; convert hmβ using 1; apply vec2_ext <;> simp [vec2]

private lemma rootSystemA2_isBase :
    rootSystemA2.IsBase {g2Vec 2 0, g2Vec (-1) 1} := by
  have hα : g2Vec 2 0 ∈ rootSystemA2.Φ := ⟨(2, 0), by decide, rfl⟩
  have hβ : g2Vec (-1) 1 ∈ rootSystemA2.Φ := ⟨(-1, 1), by decide, rfl⟩
  have hspan : Submodule.span ℝ ({g2Vec 2 0, g2Vec (-1) 1} : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ :=
    vec2_span_top (by simp [g2Vec, vec2_apply_0, vec2_apply_1])
  have hli : LinearIndepOn ℝ (fun x : EuclideanSpace ℝ (Fin 2) => x) {g2Vec 2 0, g2Vec (-1) 1} := by
    have hcard : ({g2Vec 2 0, g2Vec (-1) 1} : Set (EuclideanSpace ℝ (Fin 2))).ncard = 2 :=
      Set.ncard_pair (by intro h; have := (g2Vec_eq_iff.mp h).1; omega)
    have hfin : ({g2Vec 2 0, g2Vec (-1) 1} : Set (EuclideanSpace ℝ (Fin 2))).Finite := by simp
    letI : Fintype ({g2Vec 2 0, g2Vec (-1) 1} : Set (EuclideanSpace ℝ (Fin 2))) := hfin.fintype
    have hcard' : Fintype.card ({g2Vec 2 0, g2Vec (-1) 1} : Set (EuclideanSpace ℝ (Fin 2))) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
      rw [← Set.Finite.card_toFinset hfin, ← Set.ncard_eq_toFinset_card _ hfin, hcard,
        finrank_euclideanSpace_fin]
    change LinearIndependent ℝ (Subtype.val : ({g2Vec 2 0, g2Vec (-1) 1} : Set _) → _)
    have htop : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) ≤
        Submodule.span ℝ (Set.range (Subtype.val : ({g2Vec 2 0, g2Vec (-1) 1} : Set _) → _)) := by
      rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hspan]
    exact linearIndependent_of_top_le_span_of_card_eq_finrank htop hcard'
  refine ⟨Set.pair_subset hα hβ, hli, hspan, ?_⟩
  have hmα : g2Vec 2 0 ∈ AddSubmonoid.closure ({g2Vec 2 0, g2Vec (-1) 1} : Set _) :=
    AddSubmonoid.subset_closure (Set.mem_insert _ _)
  have hmβ : g2Vec (-1) 1 ∈ AddSubmonoid.closure ({g2Vec 2 0, g2Vec (-1) 1} : Set _) :=
    AddSubmonoid.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hm11 : g2Vec 1 1 ∈ AddSubmonoid.closure ({g2Vec 2 0, g2Vec (-1) 1} : Set _) := by
    have : g2Vec 1 1 = g2Vec 2 0 + g2Vec (-1) 1 := by
      apply vec2_ext <;> simp [g2Vec, vec2_apply_0, vec2_apply_1] <;> ring
    rw [this]; exact AddSubmonoid.add_mem _ hmα hmβ
  rintro _ ⟨p, hp, rfl⟩
  simp only [Finset.mem_coe, a2Coords, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · left; exact hmα
  · right; convert hmα using 1; apply vec2_ext <;> simp [g2Vec, vec2_apply_0, vec2_apply_1]
  · left; exact hm11
  · right; convert hm11 using 1; apply vec2_ext <;> simp [g2Vec, vec2_apply_0, vec2_apply_1] <;> ring
  · left; exact hmβ
  · right; convert hmβ using 1; apply vec2_ext <;> simp [g2Vec, vec2_apply_0, vec2_apply_1] <;> ring

lemma rootSystemG2_isBase :
    rootSystemG2.IsBase {g2Vec 2 0, g2Vec (-3) 1} := by
  have hα : g2Vec 2 0 ∈ rootSystemG2.Φ := ⟨(2, 0), by decide, rfl⟩
  have hβ : g2Vec (-3) 1 ∈ rootSystemG2.Φ := ⟨(-3, 1), by decide, rfl⟩
  have hspan : Submodule.span ℝ ({g2Vec 2 0, g2Vec (-3) 1} : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ :=
    vec2_span_top (by simp [g2Vec, vec2_apply_0, vec2_apply_1])
  have hli : LinearIndepOn ℝ (fun x : EuclideanSpace ℝ (Fin 2) => x) {g2Vec 2 0, g2Vec (-3) 1} := by
    have hcard : ({g2Vec 2 0, g2Vec (-3) 1} : Set (EuclideanSpace ℝ (Fin 2))).ncard = 2 :=
      Set.ncard_pair (by intro h; have := (g2Vec_eq_iff.mp h).1; omega)
    have hfin : ({g2Vec 2 0, g2Vec (-3) 1} : Set (EuclideanSpace ℝ (Fin 2))).Finite := by simp
    letI : Fintype ({g2Vec 2 0, g2Vec (-3) 1} : Set (EuclideanSpace ℝ (Fin 2))) := hfin.fintype
    have hcard' : Fintype.card ({g2Vec 2 0, g2Vec (-3) 1} : Set (EuclideanSpace ℝ (Fin 2))) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
      rw [← Set.Finite.card_toFinset hfin, ← Set.ncard_eq_toFinset_card _ hfin, hcard,
        finrank_euclideanSpace_fin]
    change LinearIndependent ℝ (Subtype.val : ({g2Vec 2 0, g2Vec (-3) 1} : Set _) → _)
    have htop : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) ≤
        Submodule.span ℝ (Set.range (Subtype.val : ({g2Vec 2 0, g2Vec (-3) 1} : Set _) → _)) := by
      rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hspan]
    exact linearIndependent_of_top_le_span_of_card_eq_finrank htop hcard'
  refine ⟨Set.pair_subset hα hβ, hli, hspan, ?_⟩
  have hmα : g2Vec 2 0 ∈ AddSubmonoid.closure ({g2Vec 2 0, g2Vec (-3) 1} : Set _) :=
    AddSubmonoid.subset_closure (Set.mem_insert _ _)
  have hmβ : g2Vec (-3) 1 ∈ AddSubmonoid.closure ({g2Vec 2 0, g2Vec (-3) 1} : Set _) :=
    AddSubmonoid.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hm_1_1 : g2Vec (-1) 1 ∈ AddSubmonoid.closure ({g2Vec 2 0, g2Vec (-3) 1} : Set _) := by
    have : g2Vec (-1) 1 = g2Vec 2 0 + g2Vec (-3) 1 := by
      apply vec2_ext <;> simp [g2Vec, vec2_apply_0, vec2_apply_1] <;> ring
    rw [this]; exact AddSubmonoid.add_mem _ hmα hmβ
  have hm_11 : g2Vec 1 1 ∈ AddSubmonoid.closure ({g2Vec 2 0, g2Vec (-3) 1} : Set _) := by
    have : g2Vec 1 1 = g2Vec 2 0 + g2Vec (-1) 1 := by
      apply vec2_ext <;> simp [g2Vec, vec2_apply_0, vec2_apply_1] <;> ring
    rw [this]; exact AddSubmonoid.add_mem _ hmα hm_1_1
  have hm_31 : g2Vec 3 1 ∈ AddSubmonoid.closure ({g2Vec 2 0, g2Vec (-3) 1} : Set _) := by
    have : g2Vec 3 1 = g2Vec 2 0 + g2Vec 1 1 := by
      apply vec2_ext <;> simp [g2Vec, vec2_apply_0, vec2_apply_1] <;> ring
    rw [this]; exact AddSubmonoid.add_mem _ hmα hm_11
  have hm_02 : g2Vec 0 2 ∈ AddSubmonoid.closure ({g2Vec 2 0, g2Vec (-3) 1} : Set _) := by
    have : g2Vec 0 2 = g2Vec 3 1 + g2Vec (-3) 1 := by
      apply vec2_ext <;> simp [g2Vec, vec2_apply_0, vec2_apply_1] <;> ring
    rw [this]; exact AddSubmonoid.add_mem _ hm_31 hmβ
  rintro _ ⟨p, hp, rfl⟩
  simp only [Finset.mem_coe, g2Coords, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · left; exact hmα
  · right; convert hmα using 1; apply vec2_ext <;> simp [g2Vec, vec2_apply_0, vec2_apply_1]
  · left; exact hm_11
  · right; convert hm_11 using 1; apply vec2_ext <;> simp [g2Vec, vec2_apply_0, vec2_apply_1] <;> ring
  · left; exact hm_1_1
  · right; convert hm_1_1 using 1; apply vec2_ext <;> simp [g2Vec, vec2_apply_0, vec2_apply_1] <;> ring
  · left; exact hm_02
  · right; convert hm_02 using 1; apply vec2_ext <;> simp [g2Vec, vec2_apply_0, vec2_apply_1] <;> ring
  · left; exact hm_31
  · right; convert hm_31 using 1; apply vec2_ext <;> simp [g2Vec, vec2_apply_0, vec2_apply_1] <;> ring
  · left; exact hmβ
  · right; convert hmβ using 1; apply vec2_ext <;> simp [g2Vec, vec2_apply_0, vec2_apply_1] <;> ring

private def pairEquiv {α β : Type*} {a₁ a₂ : α} {b₁ b₂ : β} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    ({a₁, a₂} : Set α) ≃ ({b₁, b₂} : Set β) :=
  open Classical in
  { toFun := fun x => if x.1 = a₁ then ⟨b₁, Set.mem_insert _ _⟩ else ⟨b₂, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩
    invFun := fun y => if y.1 = b₁ then ⟨a₁, Set.mem_insert _ _⟩ else ⟨a₂, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩
    left_inv := fun x => by
      rcases x with ⟨x, hx⟩
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · simp
      · obtain rfl : x = a₂ := Set.mem_singleton_iff.mp hx'
        simp [ha.symm, hb.symm]
    right_inv := fun y => by
      rcases y with ⟨y, hy⟩
      rcases Set.mem_insert_iff.mp hy with rfl | hy'
      · simp
      · obtain rfl : y = b₂ := Set.mem_singleton_iff.mp hy'
        simp [ha.symm, hb.symm] }

/-- **Exercise 10.3** (Humphreys §10, p. 54):
Every root system of rank 2 is isomorphic to one of `A₁ × A₁`, `A₂`, `B₂`, or `G₂`. -/
theorem exercise_10_3 (hrank : R.rank = 2) :
    Nonempty (RootSystemIso R rootSystemA1xA1) ∨
    Nonempty (RootSystemIso R rootSystemA2) ∨
    Nonempty (RootSystemIso R rootSystemB2) ∨
    Nonempty (RootSystemIso R rootSystemG2) := by
  classical
  obtain ⟨Δ, hΔ⟩ := R.theorem_10_1
  have hcard : Δ.ncard = 2 := by rw [hΔ.ncard_eq_rank, hrank]
  obtain ⟨u, v, huv, rfl⟩ := Set.ncard_eq_two.mp hcard
  -- Order the pair as `{α, β}` with `‖α‖ ≤ ‖β‖`.
  have hex : ∃ α β : E, α ≠ β ∧ ({u, v} : Set E) = {α, β} ∧ ‖α‖ ≤ ‖β‖ := by
    by_cases h : ‖u‖ ≤ ‖v‖
    · exact ⟨u, v, huv, rfl, h⟩
    · exact ⟨v, u, huv.symm, Set.pair_comm u v, le_of_not_ge h⟩
  rcases hex with ⟨α, β, hne, hpair, hle⟩
  rw [hpair] at hΔ
  have hαΦ : α ∈ R.Φ := hΔ.1 (Set.mem_insert _ _)
  have hβΦ : β ∈ R.Φ := hΔ.1 (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hβ_ne_neg : β ≠ -α := by
    intro h
    have := hΔ.2.1
    have hdep : (1 : ℝ) • α + (1 : ℝ) • β = 0 := by rw [h]; simp
    have h0 := (linearIndepOn_iff'.mp this) ({α, β} : Finset E) (fun _ => (1 : ℝ))
      (by intro x hx; simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl; exact Set.mem_insert _ _; exact Set.mem_insert_of_mem _ (Set.mem_singleton _))
      (by rw [Finset.sum_pair hne]; exact hdep) α (by simp)
    norm_num at h0
  have hin_le : ⟪α, β⟫ ≤ 0 := (R.lemma_10_1 hΔ (Set.mem_insert _ _)
    (Set.mem_insert_of_mem _ (Set.mem_singleton _)) hne).1
  have hbr_le : cartanBracket α β ≤ 0 := by
    rw [cartanBracket]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (real_inner_self_pos.mpr (R.ne_zero hβΦ)).le
  -- Helper to verify `isoOfBaseCartanBracketEq` from the two off-diagonal Cartan brackets.
  have mkIso : ∀ {R₂ : HumphreysRootSystem (EuclideanSpace ℝ (Fin 2))}
      {a₂ b₂ : EuclideanSpace ℝ (Fin 2)} (hne₂ : a₂ ≠ b₂) (hΔ₂ : R₂.IsBase {a₂, b₂}),
      cartanBracket a₂ b₂ = cartanBracket α β →
      cartanBracket b₂ a₂ = cartanBracket β α →
      Nonempty (RootSystemIso R R₂) := by
    intro R₂ a₂ b₂ hne₂ hΔ₂ hab hba
    refine ⟨isoOfBaseCartanBracketEq hΔ hΔ₂ (pairEquiv hne hne₂) fun x y => ?_⟩
    have ha₂0 : a₂ ≠ 0 := R₂.ne_zero (hΔ₂.1 (Set.mem_insert _ _))
    have hb₂0 : b₂ ≠ 0 := R₂.ne_zero (hΔ₂.1 (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
    rcases Set.mem_insert_iff.mp hx with rfl | hx' <;>
    rcases Set.mem_insert_iff.mp hy with rfl | hy'
    · simp [pairEquiv, cartanBracket_self (R.ne_zero hαΦ), cartanBracket_self ha₂0]
    · obtain rfl : y = β := Set.mem_singleton_iff.mp hy'
      simp [pairEquiv, hne.symm, hab]
    · obtain rfl : x = β := Set.mem_singleton_iff.mp hx'
      simp [pairEquiv, hne.symm, hba]
    · have hxβ : x = β := Set.mem_singleton_iff.mp hx'
      have hyβ : y = β := Set.mem_singleton_iff.mp hy'
      subst hxβ; subst hyβ
      simp [pairEquiv, hne.symm, cartanBracket_self (R.ne_zero hβΦ), cartanBracket_self hb₂0]
  -- Apply Table 1 (`table_9_4`): only the 4 nonpositive rows can occur!
  rcases R.table_9_4 hαΦ hβΦ hne.symm hβ_ne_neg hle with t | t | t | t | t | t | t
  · -- Row 1: `(0, 0)` → `A₁ × A₁`
    left
    refine mkIso (by intro h; have := congrArg (fun v => v 0) h; simp [vec2_apply_0] at this)
      rootSystemA1xA1_isBase ?_ ?_
    · rw [t.1, cartanBracket, inner_vec2, inner_vec2]; norm_num
    · rw [t.2.1, cartanBracket, inner_vec2, inner_vec2]; norm_num
  · exfalso; linarith [t.1]
  · -- Row 3: `(-1, -1)` → `A₂`
    right; left
    refine mkIso (by intro h; have := (g2Vec_eq_iff.mp h).1; omega)
      rootSystemA2_isBase ?_ ?_
    · rw [t.1, cartanBracket, inner_g2Vec, inner_g2Vec]; norm_num
    · rw [t.2.1, cartanBracket, inner_g2Vec, inner_g2Vec]; norm_num
  · exfalso; linarith [t.1]
  · -- Row 5: `(-1, -2)` → `B₂`
    right; right; left
    refine mkIso (by intro h; have := congrArg (fun v => v 1) h; simp [vec2_apply_1] at this)
      rootSystemB2_isBase ?_ ?_
    · rw [t.1, cartanBracket, inner_vec2, inner_vec2]; norm_num
    · rw [t.2.1, cartanBracket, inner_vec2, inner_vec2]; norm_num
  · exfalso; linarith [t.1]
  · -- Row 7: `(-1, -3)` → `G₂`
    right; right; right
    refine mkIso (by intro h; have := (g2Vec_eq_iff.mp h).1; omega)
      rootSystemG2_isBase ?_ ?_
    · rw [t.1, cartanBracket, inner_g2Vec, inner_g2Vec]; norm_num
    · rw [t.2.1, cartanBracket, inner_g2Vec, inner_g2Vec]; norm_num

/-! ## Exercise 10.4 (p. 54): Direct verification of Corollary 10.2A for `G₂` -/

/-- **Exercise 10.4** (Humphreys §10, p. 54):
Direct verification of Corollary 10.2A for `G₂` with base `Δ = {α₁, α₂}` where `α₁ = g2Vec 2 0`
(short) and `α₂ = g2Vec (-3) 1` (long): the 6 positive roots are
`α₁, α₂, α₁ + α₂, 2α₁ + α₂, 3α₁ + α₂, 3α₁ + 2α₂`, and each is explicitly exhibited as a sum of
simple roots whose partial sums are all positive roots. -/
theorem exercise_10_4 :
    let α₁ := g2Vec 2 0
    let α₂ := g2Vec (-3) 1
    let Δ : Set (EuclideanSpace ℝ (Fin 2)) := {α₁, α₂}
    rootSystemG2.IsBase Δ ∧
    rootSystemG2.posRoots Δ =
      {α₁, α₂, α₁ + α₂, (2 : ℝ) • α₁ + α₂, (3 : ℝ) • α₁ + α₂, (3 : ℝ) • α₁ + (2 : ℝ) • α₂} ∧
    ∀ β ∈ rootSystemG2.posRoots Δ,
      ∃ l : List (EuclideanSpace ℝ (Fin 2)),
        l ≠ [] ∧ (∀ α ∈ l, α ∈ Δ) ∧ l.sum = β ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ l.length → (l.take k).sum ∈ rootSystemG2.posRoots Δ := by
  dsimp only
  set α₁ := g2Vec 2 0
  set α₂ := g2Vec (-3) 1
  set Δ : Set (EuclideanSpace ℝ (Fin 2)) := {α₁, α₂}
  have hΔ : rootSystemG2.IsBase Δ := rootSystemG2_isBase
  have hmα₁ : α₁ ∈ AddSubmonoid.closure Δ := AddSubmonoid.subset_closure (Set.mem_insert _ _)
  have hmα₂ : α₂ ∈ AddSubmonoid.closure Δ :=
    AddSubmonoid.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have h11 : α₁ + α₂ = g2Vec (-1) 1 := by
    apply vec2_ext <;> simp [α₁, α₂, g2Vec, vec2_apply_0, vec2_apply_1] <;> ring
  have h21 : (2 : ℝ) • α₁ + α₂ = g2Vec 1 1 := by
    apply vec2_ext <;> simp [α₁, α₂, g2Vec, vec2_apply_0, vec2_apply_1] <;> ring
  have h31 : (3 : ℝ) • α₁ + α₂ = g2Vec 3 1 := by
    apply vec2_ext <;> simp [α₁, α₂, g2Vec, vec2_apply_0, vec2_apply_1] <;> ring
  have h32 : (3 : ℝ) • α₁ + (2 : ℝ) • α₂ = g2Vec 0 2 := by
    apply vec2_ext <;> simp [α₁, α₂, g2Vec, vec2_apply_0, vec2_apply_1] <;> ring
  have hp1 : α₁ ∈ rootSystemG2.posRoots Δ := ⟨⟨(2, 0), by decide, rfl⟩, hmα₁⟩
  have hp2 : α₂ ∈ rootSystemG2.posRoots Δ := ⟨⟨(-3, 1), by decide, rfl⟩, hmα₂⟩
  have hp3 : α₁ + α₂ ∈ rootSystemG2.posRoots Δ :=
    ⟨⟨(-1, 1), by decide, h11.symm⟩, AddSubmonoid.add_mem _ hmα₁ hmα₂⟩
  have hp4 : (2 : ℝ) • α₁ + α₂ ∈ rootSystemG2.posRoots Δ :=
    ⟨⟨(1, 1), by decide, h21.symm⟩, by
      rw [show (2 : ℝ) • α₁ + α₂ = α₁ + (α₁ + α₂) by module]
      exact AddSubmonoid.add_mem _ hmα₁ hp3.2⟩
  have hp5 : (3 : ℝ) • α₁ + α₂ ∈ rootSystemG2.posRoots Δ :=
    ⟨⟨(3, 1), by decide, h31.symm⟩, by
      rw [show (3 : ℝ) • α₁ + α₂ = α₁ + ((2 : ℝ) • α₁ + α₂) by module]
      exact AddSubmonoid.add_mem _ hmα₁ hp4.2⟩
  have hp6 : (3 : ℝ) • α₁ + (2 : ℝ) • α₂ ∈ rootSystemG2.posRoots Δ :=
    ⟨⟨(0, 2), by decide, h32.symm⟩, by
      rw [show (3 : ℝ) • α₁ + (2 : ℝ) • α₂ = ((3 : ℝ) • α₁ + α₂) + α₂ by module]
      exact AddSubmonoid.add_mem _ hp5.2 hmα₂⟩
  have hpos_eq : rootSystemG2.posRoots Δ =
      {α₁, α₂, α₁ + α₂, (2 : ℝ) • α₁ + α₂, (3 : ℝ) • α₁ + α₂, (3 : ℝ) • α₁ + (2 : ℝ) • α₂} := by
    -- Every element of `AddSubmonoid.closure Δ` has inner product `≥ 0` with `γ = (1, 2√3) = g2Vec 2 4`?
    -- Actually, use `disjoint (posRoots Δ) (negRoots Δ)`! Each of the other 6 roots is `-p` for one of `hp1..hp6`!
    ext x
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hxcl⟩
      have hnotneg : ∀ y ∈ rootSystemG2.posRoots Δ, g2Vec p.1 p.2 ≠ -y := by
        intro y hy heq
        have hneg : g2Vec p.1 p.2 ∈ rootSystemG2.negRoots Δ :=
          ⟨⟨p, hp, rfl⟩, by rw [heq, neg_neg]; exact hy.2⟩
        exact Set.disjoint_left.mp (rootSystemG2.posRoots_disjoint_negRoots hΔ)
          ⟨⟨p, hp, rfl⟩, hxcl⟩ hneg
      simp only [Finset.mem_coe, g2Coords, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [α₁]
      · exfalso; refine hnotneg α₁ hp1 ?_; apply vec2_ext <;> simp [α₁, g2Vec, vec2_apply_0, vec2_apply_1]
      · simp [h21]
      · exfalso; refine hnotneg _ hp4 ?_; rw [h21]; apply vec2_ext <;> simp [g2Vec, vec2_apply_0, vec2_apply_1] <;> ring
      · simp [h11]
      · exfalso; refine hnotneg _ hp3 ?_; rw [h11]; apply vec2_ext <;> simp [g2Vec, vec2_apply_0, vec2_apply_1] <;> ring
      · simp [h32]
      · exfalso; refine hnotneg _ hp6 ?_; rw [h32]; apply vec2_ext <;> simp [g2Vec, vec2_apply_0, vec2_apply_1] <;> ring
      · simp [h31]
      · exfalso; refine hnotneg _ hp5 ?_; rw [h31]; apply vec2_ext <;> simp [g2Vec, vec2_apply_0, vec2_apply_1] <;> ring
      · simp [α₂]
      · exfalso; refine hnotneg α₂ hp2 ?_; apply vec2_ext <;> simp [α₂, g2Vec, vec2_apply_0, vec2_apply_1] <;> ring
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hp1, hp2, hp3, hp4, hp5, hp6]
  refine ⟨hΔ, hpos_eq, fun β hβ => ?_⟩
  rw [hpos_eq] at hβ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hβ
  rcases hβ with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨[α₁], by simp, by simp [Δ], by simp, fun k hk1 hk2 => ?_⟩
    have : k = 1 := by simp at hk2; omega
    subst this; simpa using hp1
  · refine ⟨[α₂], by simp, by simp [Δ], by simp, fun k hk1 hk2 => ?_⟩
    have : k = 1 := by simp at hk2; omega
    subst this; simpa using hp2
  · refine ⟨[α₁, α₂], by simp, by simp [Δ], by simp, fun k hk1 hk2 => ?_⟩
    have : k = 1 ∨ k = 2 := by simp at hk2; omega
    rcases this with rfl | rfl <;> simpa using ‹_›
  · refine ⟨[α₁, α₂, α₁], by simp, by simp [Δ], by simp; module, fun k hk1 hk2 => ?_⟩
    have : k = 1 ∨ k = 2 ∨ k = 3 := by simp at hk2; omega
    rcases this with rfl | rfl | rfl
    · simpa using hp1
    · simpa using hp3
    · convert hp4 using 1; simp; module
  · refine ⟨[α₁, α₂, α₁, α₁], by simp, by simp [Δ], by simp; module, fun k hk1 hk2 => ?_⟩
    have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by simp at hk2; omega
    rcases this with rfl | rfl | rfl | rfl
    · simpa using hp1
    · simpa using hp3
    · convert hp4 using 1; simp; module
    · convert hp5 using 1; simp; module
  · refine ⟨[α₁, α₂, α₁, α₁, α₂], by simp, by simp [Δ], by simp; module, fun k hk1 hk2 => ?_⟩
    have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by simp at hk2; omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · simpa using hp1
    · simpa using hp3
    · convert hp4 using 1; simp; module
    · convert hp5 using 1; simp; module
    · convert hp6 using 1; simp; module

/-! ## Exercises 10.5 & 10.6 (p. 54): Length parity, sign homomorphism `sn`, and `W(A₂) ≃* S₃` -/

/-- **Exercise 10.5** (Humphreys §10, p. 54):
If `σ ∈ W` is written as a product of `t` simple reflections (`l.length = t`), then `t` has the
same parity as `ℓ(σ)`. -/
theorem exercise_10_5 {Δ : Set E} (hΔ : R.IsBase Δ) (l : List Δ) :
    l.length ≡ R.weylLength hΔ (R.simpleWordProd hΔ l) [MOD 2] := by
  have : Finite R.Φ := R.finite.to_subtype
  let b := R.toMathlibBase hΔ
  have hmod := TauCeti.ncard_inversions_wordProd_modEq_length R.toRootPairing b
    (R.listToMathlibWord hΔ l)
  rw [← R.weylGroupEquivMathlib_simpleWordProd hΔ l] at hmod
  -- Identify `(inversions b (weylGroupEquivMathlib σ)).ncard = R.negPosCount Δ σ = R.weylLength hΔ σ`.
  have hinv : (TauCeti.inversions R.toRootPairing b
      (R.weylGroupEquivMathlib (R.simpleWordProd hΔ l))).ncard =
      R.negPosCount Δ (R.simpleWordProd hΔ l) := by
    unfold negPosCount
    have himg : Subtype.val '' TauCeti.inversions R.toRootPairing b
        (R.weylGroupEquivMathlib (R.simpleWordProd hΔ l)) =
        {α ∈ R.posRoots Δ | (R.simpleWordProd hΔ l).1 α ∈ R.negRoots Δ} := by
      ext α
      simp only [Set.mem_image, TauCeti.mem_inversions, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨a, ⟨hpos, hneg⟩, rfl⟩
        exact ⟨(R.toMathlibBase_isPos_iff hΔ a).mp hpos,
          by simpa using (R.toMathlibBase_not_isPos_iff hΔ _).mp hneg⟩
      · rintro ⟨hpos, hneg⟩
        refine ⟨⟨α, hpos.1⟩, ⟨(R.toMathlibBase_isPos_iff hΔ _).mpr hpos, ?_⟩, rfl⟩
        rw [R.toMathlibBase_not_isPos_iff hΔ]
        simpa using hneg
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  rw [R.lemma_10_3A hΔ, ← hinv]
  have hlen : (R.listToMathlibWord hΔ l).length = l.length := by simp [listToMathlibWord]
  rw [← hlen]
  exact hmod.symm

/-- The sign homomorphism `sn : W →* ℤˣ` defined by `sn(σ) = (-1)^{ℓ(σ)}` (Exercise 10.6, p. 54). -/
def weylSign {Δ : Set E} (hΔ : R.IsBase Δ) : R.weylGroup →* ℤˣ where
  toFun σ := (-1 : ℤˣ) ^ (R.weylLength hΔ σ)
  map_one' := by
    have h0 : R.weylLength hΔ 1 = 0 := by
      rw [R.lemma_10_3A hΔ, negPosCount]
      have hemp : {α ∈ R.posRoots Δ | (1 : R.weylGroup).1 α ∈ R.negRoots Δ} = ∅ := by
        ext α
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hpos hneg
        exact Set.disjoint_left.mp (R.posRoots_disjoint_negRoots hΔ) hpos hneg
      rw [hemp, Set.ncard_empty]
    rw [h0, pow_zero]
  map_mul' σ τ := by
    have : Finite R.Φ := R.finite.to_subtype
    let b := R.toMathlibBase hΔ
    -- Every Weyl element is spelled by some word `l : List Δ`.
    have hex_word : ∀ u : R.weylGroup, ∃ l : List Δ, R.simpleWordProd hΔ l = u := by
      intro u
      obtain ⟨lw, hlw⟩ := TauCeti.exists_wordProd_eq R.toRootPairing b (R.weylGroupEquivMathlib u)
      refine ⟨lw.map fun i => ⟨i.1.1, (R.mem_toMathlibBase_support hΔ i.1).mp i.2⟩, ?_⟩
      apply R.weylGroupEquivMathlib.injective
      rw [R.weylGroupEquivMathlib_simpleWordProd hΔ]
      have hl_eq : R.listToMathlibWord hΔ
          (lw.map fun i => ⟨i.1.1, (R.mem_toMathlibBase_support hΔ i.1).mp i.2⟩) = lw := by
        clear hlw
        induction lw with
        | nil => rfl
        | cons x xs ih =>
          simp only [listToMathlibWord, List.map_cons] at ih ⊢
          exact congrArg (x :: ·) ih
      rw [hl_eq, hlw]
    obtain ⟨l₁, hl₁⟩ := hex_word σ
    obtain ⟨l₂, hl₂⟩ := hex_word τ
    have h1 := R.exercise_10_5 hΔ l₁
    have h2 := R.exercise_10_5 hΔ l₂
    have h12 := R.exercise_10_5 hΔ (l₁ ++ l₂)
    rw [hl₁] at h1
    rw [hl₂] at h2
    rw [simpleWordProd_append, hl₁, hl₂, List.length_append] at h12
    have hmod : R.weylLength hΔ (σ * τ) ≡ R.weylLength hΔ σ + R.weylLength hΔ τ [MOD 2] :=
      h12.symm.trans (h1.add h2)
    rw [← pow_add]
    have hpow_mod : ∀ m n : ℕ, m ≡ n [MOD 2] → (-1 : ℤˣ) ^ m = (-1 : ℤˣ) ^ n := by
      intro m n hmn
      ext
      simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
      have hev : Even m ↔ Even n := by
        simp only [Nat.even_iff, Nat.ModEq] at hmn ⊢
        omega
      by_cases hm : Even m
      · rw [hm.neg_one_pow, (hev.mp hm).neg_one_pow]
      · have ho1 : Odd m := Nat.not_even_iff_odd.mp hm
        have ho2 : Odd n := Nat.not_even_iff_odd.mp (mt hev.mpr hm)
        rw [ho1.neg_one_pow, ho2.neg_one_pow]
    exact hpow_mod _ _ hmod

/-- **Exercise 10.6** (Humphreys §10, p. 54):
1. `sn(σ) = (-1)^{ℓ(σ)}` defines a group homomorphism `W →* ℤˣ`.
2. For `A₂`, the Weyl group `W(A₂)` is isomorphic to the symmetric group `S₃ = Equiv.Perm (Fin 3)`. -/
theorem exercise_10_6 {Δ : Set E} (hΔ : R.IsBase Δ) :
    (∃ sn : R.weylGroup →* ℤˣ, ∀ σ : R.weylGroup, sn σ = (-1 : ℤˣ) ^ (R.weylLength hΔ σ)) ∧
    Nonempty (rootSystemA2.weylGroup ≃* Equiv.Perm (Fin 3)) := by
  refine ⟨⟨R.weylSign hΔ, fun _ => rfl⟩, ?_⟩
  -- For `A₂`, `W(A₂)` permutes the 3 root-lines `{±α₁}, {±α₂}, {±(α₁+α₂)}` faithfully and surjectively!
  let α : Fin 3 → EuclideanSpace ℝ (Fin 2)
    | 0 => g2Vec 2 0
    | 1 => g2Vec (-1) 1
    | 2 => g2Vec 1 1
  have hαΦ : ∀ i : Fin 3, α i ∈ rootSystemA2.Φ := fun i => by
    fin_cases i
    · exact ⟨(2, 0), by decide, rfl⟩
    · exact ⟨(-1, 1), by decide, rfl⟩
    · exact ⟨(1, 1), by decide, rfl⟩
  have hα_classify : ∀ v ∈ rootSystemA2.Φ, ∃! i : Fin 3, v = α i ∨ v = -α i := by
    rintro _ ⟨p, hp, rfl⟩
    have hdisj : ∀ i j : Fin 3, i ≠ j → α i ≠ α j ∧ α i ≠ -α j := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;>
        constructor <;> intro h <;>
        have h0 := congrArg (fun v => v 0) h <;>
        have h1 := congrArg (fun v => v 1) h <;>
        simp [α, g2Vec, vec2_apply_0, vec2_apply_1] at h0 h1 <;>
        linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
    simp only [a2Coords, Finset.mem_insert, Finset.mem_singleton] at hp
    have mk : ∀ i : Fin 3, (g2Vec p.1 p.2 = α i ∨ g2Vec p.1 p.2 = -α i) →
        ∃! j : Fin 3, g2Vec p.1 p.2 = α j ∨ g2Vec p.1 p.2 = -α j := by
      intro i hi
      refine ⟨i, hi, fun j hj => ?_⟩
      by_contra hji
      rcases hi with h1 | h1 <;> rcases hj with h2 | h2
      · exact (hdisj j i hji).1 (h2.symm.trans h1)
      · exact (hdisj j i hji).2 (neg_eq_iff_eq_neg.mp (h2.symm.trans h1))
      · exact (hdisj i j (Ne.symm hji)).2 (neg_eq_iff_eq_neg.mp (h1.symm.trans h2))
      · exact (hdisj j i hji).1 (neg_injective (h2.symm.trans h1))
    simp only [Finset.mem_coe, a2Coords, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact mk 0 (Or.inl rfl)
    · exact mk 0 (Or.inr (by apply vec2_ext <;> simp [α, g2Vec, vec2_apply_0, vec2_apply_1]))
    · exact mk 2 (Or.inl rfl)
    · exact mk 2 (Or.inr (by apply vec2_ext <;> simp [α, g2Vec, vec2_apply_0, vec2_apply_1] <;> ring))
    · exact mk 1 (Or.inl rfl)
    · exact mk 1 (Or.inr (by apply vec2_ext <;> simp [α, g2Vec, vec2_apply_0, vec2_apply_1] <;> ring))
  -- Build the group hom `φ : rootSystemA2.weylGroup →* Equiv.Perm (Fin 3)` via the action on root lines.
  have hact : ∀ (w : rootSystemA2.weylGroup) (i : Fin 3), ∃! j : Fin 3,
      w.1 (α i) = α j ∨ w.1 (α i) = -α j :=
    fun w i => hα_classify (w.1 (α i)) (rootSystemA2.weylGroup_mapsTo w.2 (α i) (hαΦ i))
  let actFun (w : rootSystemA2.weylGroup) (i : Fin 3) : Fin 3 := (hact w i).choose
  have hact_spec (w : rootSystemA2.weylGroup) (i : Fin 3) :
      w.1 (α i) = α (actFun w i) ∨ w.1 (α i) = -α (actFun w i) := (hact w i).choose_spec.1
  have hact_uniq (w : rootSystemA2.weylGroup) (i j : Fin 3)
      (hj : w.1 (α i) = α j ∨ w.1 (α i) = -α j) : actFun w i = j :=
    ((hact w i).choose_spec.2 j hj).symm
  have hact_mul (w₁ w₂ : rootSystemA2.weylGroup) (i : Fin 3) :
      actFun (w₁ * w₂) i = actFun w₁ (actFun w₂ i) := by
    apply hact_uniq
    change w₁.1 (w₂.1 (α i)) = _ ∨ w₁.1 (w₂.1 (α i)) = _
    rcases hact_spec w₂ i with h2 | h2 <;> rw [h2]
    · exact hact_spec w₁ (actFun w₂ i)
    · rw [map_neg]
      rcases hact_spec w₁ (actFun w₂ i) with h1 | h1
      · right; rw [h1]
      · left; rw [h1, neg_neg]
  have hact_one (i : Fin 3) : actFun 1 i = i :=
    hact_uniq 1 i i (Or.inl rfl)
  let φ : rootSystemA2.weylGroup →* Equiv.Perm (Fin 3) :=
    { toFun := fun w =>
        { toFun := actFun w
          invFun := actFun w⁻¹
          left_inv := fun i => by rw [← hact_mul, inv_mul_cancel, hact_one]
          right_inv := fun i => by rw [← hact_mul, mul_inv_cancel, hact_one] }
      map_one' := Equiv.ext fun i => hact_one i
      map_mul' := fun w₁ w₂ => Equiv.ext fun i => hact_mul w₁ w₂ i }
  -- `φ` is injective: if `actFun w = id`, then `w` sends `α₀ ↦ ±α₀`, `α₁ ↦ ±α₁`, `α₂ ↦ ±α₂`.
  -- Since `α₂ = α₀ + α₁`, linearity forces `w = id` or `w = -id`. But `-id ∉ W(A₂)`!
  -- Wait: check `-id ∈ W(A₂)`? No! For `A₂`, `W(A₂)` has order `6 = |S₃|`! Let's check directly:
  -- if `w = -id`, then `w` sends `Δ = {α₀, α₁}` to `-Δ`, so `w = w₀` (longest element),
  -- wait: `w₀` for `A₂` is `σ_{α₀} σ_{α₁} σ_{α₀}` which SWAPS `α₀ ↔ -α₁`, NOT `α₀ ↦ -α₀`!
  -- Indeed, `det(-id) = 1` on `ℝ²`, while `w₀` has `ℓ(w₀) = 3` (odd), so `det(w₀) = -1`!
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro w hw
    have h0 := hact_spec w 0; rw [show actFun w 0 = 0 from congrArg (fun p => p 0) hw] at h0
    have h1 := hact_spec w 1; rw [show actFun w 1 = 1 from congrArg (fun p => p 1) hw] at h1
    have h2 := hact_spec w 2; rw [show actFun w 2 = 2 from congrArg (fun p => p 2) hw] at h2
    have hsum : α 2 = α 0 + α 1 := by
      apply vec2_ext <;> simp [α, g2Vec, vec2_apply_0, vec2_apply_1] <;> ring
    have hwsum : w.1 (α 2) = w.1 (α 0) + w.1 (α 1) := by rw [hsum, map_add]
    have hli : LinearIndepOn ℝ (fun x => x) {α 0, α 1} := rootSystemA2_isBase.2.1
    have hne01 : α 0 ≠ α 1 := by intro h; have := (g2Vec_eq_iff.mp h).1; omega
    -- Show `w.1 (α 0) = α 0 ∧ w.1 (α 1) = α 1` OR `w.1 (α 0) = -α 0 ∧ w.1 (α 1) = -α 1`:
    have hcases : (w.1 (α 0) = α 0 ∧ w.1 (α 1) = α 1) ∨ (w.1 (α 0) = -α 0 ∧ w.1 (α 1) = -α 1) := by
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · exact Or.inl ⟨h0, h1⟩
      · exfalso
        rw [h0, h1] at hwsum
        rcases h2 with h2 | h2
        · rw [h2, hsum] at hwsum
          have h2a : (2 : ℝ) • α 1 = 0 := by
            have h := congrArg (fun x => x - α 0 + α 1) hwsum
            rw [show α 0 + α 1 - α 0 + α 1 = (2 : ℝ) • α 1 by module,
              show α 0 + -α 1 - α 0 + α 1 = 0 by abel] at h
            exact h
          have h1z : α 1 = 0 := (smul_eq_zero.mp h2a).resolve_left two_ne_zero
          exact rootSystemA2.ne_zero (hαΦ 1) h1z
        · rw [h2, hsum] at hwsum
          have : (2 : ℝ) • α 0 = 0 := by
            have := congrArg (fun x => x + α 0 + α 1) hwsum
            rw [show -(α 0 + α 1) + α 0 + α 1 = 0 by abel,
              show α 0 + -α 1 + α 0 + α 1 = (2 : ℝ) • α 0 by module] at this
            exact this.symm
          have h0z : α 0 = 0 := (smul_eq_zero.mp this).resolve_left two_ne_zero
          exact rootSystemA2.ne_zero (hαΦ 0) h0z
      · exfalso
        rw [h0, h1] at hwsum
        rcases h2 with h2 | h2
        · rw [h2, hsum] at hwsum
          have : (2 : ℝ) • α 0 = 0 := by
            have := congrArg (fun x => x + α 0 - α 1) hwsum
            rw [show α 0 + α 1 + α 0 - α 1 = (2 : ℝ) • α 0 by module,
              show -α 0 + α 1 + α 0 - α 1 = 0 by abel] at this
            exact this
          exact rootSystemA2.ne_zero (hαΦ 0) ((smul_eq_zero.mp this).resolve_left two_ne_zero)
        · rw [h2, hsum] at hwsum
          have : (2 : ℝ) • α 1 = 0 := by
            have := congrArg (fun x => x + α 0 + α 1) hwsum
            rw [show -(α 0 + α 1) + α 0 + α 1 = 0 by abel,
              show -α 0 + α 1 + α 0 + α 1 = (2 : ℝ) • α 1 by module] at this
            exact this.symm
          exact rootSystemA2.ne_zero (hαΦ 1) ((smul_eq_zero.mp this).resolve_left two_ne_zero)
      · exact Or.inr ⟨h0, h1⟩
    rcases hcases with ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩
    · -- `w` fixes the base `{α 0, α 1}` pointwise, hence `w = 1`!
      refine (rootSystemA2.theorem_10_3 rootSystemA2_isBase).2.2.2.2 w ?_
      ext x
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, rfl | rfl, rfl⟩
        · exact Or.inl ha0
        · exact Or.inr ha1
      · rintro (rfl | rfl)
        · exact ⟨α 0, Or.inl rfl, ha0⟩
        · exact ⟨α 1, Or.inr rfl, ha1⟩
    · -- `w` sends `α 0 ↦ -α 0` and `α 1 ↦ -α 1`, so `w = -1`, contradicting `det(w₀) = -1`!
      exfalso
      have hw_neg : ∀ x : EuclideanSpace ℝ (Fin 2), w.1 x = -x := by
        intro x
        have hx : x ∈ Submodule.span ℝ ({α 0, α 1} : Set _) :=
          rootSystemA2_isBase.2.2.1.symm ▸ Submodule.mem_top
        refine Submodule.span_induction (fun y hy => ?_) (by simp)
          (fun a b _ _ ha hb => by rw [map_add, ha, hb, neg_add])
          (fun r a _ ha => by rw [map_smul, ha, smul_neg]) hx
        rcases Set.mem_insert_iff.mp hy with rfl | hy'
        · exact ha0
        · rw [Set.mem_singleton_iff.mp hy']; exact ha1
      -- Since `w` sends every positive root to a negative root, `n(w) = |Φ⁺| = 3` (odd)!
      -- Yet `det(w) = det(-id) = (-1)^2 = 1`, while `det(σ) = (-1)^{ℓ(σ)}`!
      have hdet_eq : ∀ u : rootSystemA2.weylGroup,
          LinearMap.det u.1.toLinearMap =
            ((-1 : ℝ) ^ (rootSystemA2.weylLength rootSystemA2_isBase u)) := by
        intro u
        have hgen_eq : rootSystemA2.weylGroup = Subgroup.closure
            {g : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) |
              ∃ β ∈ ({g2Vec 2 0, g2Vec (-1) 1} : Set _), g = reflectionEquiv β} :=
          (rootSystemA2.theorem_10_3 rootSystemA2_isBase).2.2.2.1
        have hhom : ∀ v : rootSystemA2.weylGroup,
            LinearMap.det v.1.toLinearMap =
              ((rootSystemA2.weylSign rootSystemA2_isBase v : ℤ) : ℝ) := by
          have hsub_aux : ∀ (g : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
              (hg : g ∈ Subgroup.closure
                {f | ∃ β ∈ ({g2Vec 2 0, g2Vec (-1) 1} : Set _), f = reflectionEquiv β}),
              (⟨g, hgen_eq.symm ▸ hg⟩ : rootSystemA2.weylGroup) ∈
                Subgroup.closure {s : rootSystemA2.weylGroup |
                  ∃ (β : EuclideanSpace ℝ (Fin 2)) (hβ : β ∈ ({g2Vec 2 0, g2Vec (-1) 1} : Set _)),
                    s = ⟨reflectionEquiv β, rootSystemA2.reflectionEquiv_mem_weylGroup
                      (rootSystemA2_isBase.1 hβ)⟩} := by
            intro g hg
            induction hg using Subgroup.closure_induction with
            | mem f hf =>
              rcases hf with ⟨β, hβ, rfl⟩
              exact Subgroup.subset_closure ⟨β, hβ, rfl⟩
            | one => exact Subgroup.one_mem _
            | mul a b ha hb iha ihb => exact Subgroup.mul_mem _ iha ihb
            | inv a ha iha => exact Subgroup.inv_mem _ iha
          intro v
          have hv : v ∈ Subgroup.closure {s : rootSystemA2.weylGroup |
              ∃ (β : EuclideanSpace ℝ (Fin 2)) (hβ : β ∈ ({g2Vec 2 0, g2Vec (-1) 1} : Set _)),
                s = ⟨reflectionEquiv β, rootSystemA2.reflectionEquiv_mem_weylGroup
                  (rootSystemA2_isBase.1 hβ)⟩} := hsub_aux v.1 (hgen_eq ▸ v.2)
          induction hv using Subgroup.closure_induction with
          | mem s hs =>
            rcases hs with ⟨β, hβ, rfl⟩
            have hdet : LinearMap.det (reflectionEquiv β).toLinearMap = -1 :=
              det_reflectionEquiv (rootSystemA2.ne_zero (rootSystemA2_isBase.1 hβ))
            have hlen1 : rootSystemA2.weylLength rootSystemA2_isBase
                ⟨reflectionEquiv β, rootSystemA2.reflectionEquiv_mem_weylGroup (rootSystemA2_isBase.1 hβ)⟩ = 1 := by
              rw [rootSystemA2.lemma_10_3A rootSystemA2_isBase, negPosCount]
              have hset : {γ ∈ rootSystemA2.posRoots {g2Vec 2 0, g2Vec (-1) 1} |
                  reflection β γ ∈ rootSystemA2.negRoots {g2Vec 2 0, g2Vec (-1) 1}} = {β} := by
                ext γ
                simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
                constructor
                · rintro ⟨hγpos, hγneg⟩
                  by_contra hne
                  have hpos' := (rootSystemA2.lemma_10_2B rootSystemA2_isBase hβ).1.mapsTo ⟨hγpos, hne⟩
                  exact Set.disjoint_left.mp (rootSystemA2.posRoots_disjoint_negRoots rootSystemA2_isBase)
                    hpos'.1 hγneg
                · rintro rfl
                  refine ⟨rootSystemA2.subset_posRoots rootSystemA2_isBase hβ, ?_⟩
                  rw [reflection_self (rootSystemA2.ne_zero (rootSystemA2_isBase.1 hβ))]
                  exact ⟨rootSystemA2.neg_mem (rootSystemA2_isBase.1 hβ),
                    by rw [neg_neg]; exact AddSubmonoid.subset_closure hβ⟩
              change ({γ ∈ rootSystemA2.posRoots {g2Vec 2 0, g2Vec (-1) 1} |
                reflection β γ ∈ rootSystemA2.negRoots {g2Vec 2 0, g2Vec (-1) 1}}).ncard = 1
              rw [hset, Set.ncard_singleton]
            rw [hdet]
            simp [weylSign, hlen1]
          | one => simp
          | mul a b _ _ ha hb =>
            change LinearMap.det (a.1.toLinearMap.comp b.1.toLinearMap) = _
            rw [LinearMap.det_comp, ha, hb, map_mul, Units.val_mul, Int.cast_mul]
          | inv a _ ha =>
            have hmul : LinearMap.det a⁻¹.1.toLinearMap * LinearMap.det a.1.toLinearMap = 1 := by
              rw [← LinearMap.det_comp]
              have : a⁻¹.1.toLinearMap.comp a.1.toLinearMap = LinearMap.id :=
                LinearMap.ext fun x => a.1.symm_apply_apply x
              rw [this, LinearMap.det_id]
            have hsign : ((rootSystemA2.weylSign rootSystemA2_isBase a⁻¹ : ℤ) : ℝ) *
                ((rootSystemA2.weylSign rootSystemA2_isBase a : ℤ) : ℝ) = 1 := by
              rw [← Int.cast_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one]; simp
            have hne0 : ((rootSystemA2.weylSign rootSystemA2_isBase a : ℤ) : ℝ) ≠ 0 := by
              intro h0; rw [h0, mul_zero] at hsign; norm_num at hsign
            rw [ha] at hmul
            exact mul_right_cancel₀ hne0 (hmul.trans hsign.symm)
        rw [hhom u]
        simp [weylSign]
      have hdet_w : LinearMap.det w.1.toLinearMap = 1 := by
        have hlin : w.1.toLinearMap = -LinearMap.id := LinearMap.ext fun x => hw_neg x
        rw [hlin, show (-LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) = (-1 : ℝ) • LinearMap.id by
          exact LinearMap.ext fun x => by simp, LinearMap.det_smul, LinearMap.det_id,
          finrank_euclideanSpace_fin]
        norm_num
      have hlen_w : rootSystemA2.weylLength rootSystemA2_isBase w = 3 := by
        rw [rootSystemA2.lemma_10_3A rootSystemA2_isBase, negPosCount]
        have hpos_set : rootSystemA2.posRoots {α 0, α 1} = {α 0, α 1, α 2} := by
          have hp0 : α 0 ∈ rootSystemA2.posRoots {α 0, α 1} :=
            rootSystemA2.subset_posRoots rootSystemA2_isBase (Set.mem_insert _ _)
          have hp1 : α 1 ∈ rootSystemA2.posRoots {α 0, α 1} :=
            rootSystemA2.subset_posRoots rootSystemA2_isBase (Set.mem_insert_of_mem _ (Set.mem_singleton _))
          have hp2 : α 2 ∈ rootSystemA2.posRoots {α 0, α 1} :=
            ⟨hαΦ 2, hsum ▸ AddSubmonoid.add_mem _ hp0.2 hp1.2⟩
          ext x
          constructor
          · rintro ⟨⟨p, hp, rfl⟩, hxcl⟩
            have hnotneg : ∀ y ∈ rootSystemA2.posRoots {α 0, α 1}, g2Vec p.1 p.2 ≠ -y := by
              intro y hy heq
              exact Set.disjoint_left.mp (rootSystemA2.posRoots_disjoint_negRoots rootSystemA2_isBase)
                ⟨⟨p, hp, rfl⟩, hxcl⟩ ⟨⟨p, hp, rfl⟩, by dsimp only; rw [heq, neg_neg]; exact hy.2⟩
            simp only [Finset.mem_coe, a2Coords, Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
            · simp [α]
            · exfalso; refine hnotneg (α 0) hp0 ?_; apply vec2_ext <;> simp [α, g2Vec, vec2_apply_0, vec2_apply_1]
            · simp [α]
            · exfalso; refine hnotneg (α 2) hp2 ?_; apply vec2_ext <;> simp [α, g2Vec, vec2_apply_0, vec2_apply_1] <;> ring
            · simp [α]
            · exfalso; refine hnotneg (α 1) hp1 ?_; apply vec2_ext <;> simp [α, g2Vec, vec2_apply_0, vec2_apply_1] <;> ring
          · intro hx
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
            rcases hx with rfl | rfl | rfl
            exacts [hp0, hp1, hp2]
        have hfilt : {γ ∈ rootSystemA2.posRoots {α 0, α 1} |
            w.1 γ ∈ rootSystemA2.negRoots {α 0, α 1}} = {α 0, α 1, α 2} := by
          ext γ
          simp only [Set.mem_ofPred_eq, hpos_set]
          constructor
          · exact fun h => h.1
          · intro hγ
            refine ⟨hγ, ?_⟩
            rw [hw_neg γ]
            have hγp : γ ∈ rootSystemA2.posRoots {α 0, α 1} := hpos_set.symm ▸ hγ
            exact ⟨rootSystemA2.neg_mem hγp.1, by rw [neg_neg]; exact hγp.2⟩
        rw [hfilt, Set.ncard_insert_of_notMem, Set.ncard_pair]
        · intro h; have := (g2Vec_eq_iff.mp h).1; omega
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨by intro h; have := (g2Vec_eq_iff.mp h).1; omega,
            by intro h; have := (g2Vec_eq_iff.mp h).1; omega⟩
      have hcontra := hdet_eq w
      rw [hdet_w, hlen_w] at hcontra
      norm_num at hcontra
  -- `φ` is surjective: `φ(σ_{α₀}) = swap 1 2` and `φ(σ_{α₁}) = swap 0 2` generate `S₃`!
  have hφ_surj : Function.Surjective φ := by
    let s₀ : rootSystemA2.weylGroup :=
      ⟨reflectionEquiv (α 0), rootSystemA2.reflectionEquiv_mem_weylGroup (hαΦ 0)⟩
    let s₁ : rootSystemA2.weylGroup :=
      ⟨reflectionEquiv (α 1), rootSystemA2.reflectionEquiv_mem_weylGroup (hαΦ 1)⟩
    have hs₀ : φ s₀ = Equiv.swap (1 : Fin 3) 2 := Equiv.ext fun i => by
      fin_cases i
      · exact hact_uniq s₀ 0 0 (Or.inr (reflection_self (rootSystemA2.ne_zero (hαΦ 0))))
      · refine hact_uniq s₀ 1 2 (Or.inl ?_)
        change reflection (g2Vec 2 0) (g2Vec (-1) 1) = g2Vec 1 1
        rw [reflection_apply, cartanBracket, inner_g2Vec, inner_g2Vec]
        apply vec2_ext <;> simp [g2Vec, vec2_apply_0, vec2_apply_1] <;> ring
      · refine hact_uniq s₀ 2 1 (Or.inl ?_)
        change reflection (g2Vec 2 0) (g2Vec 1 1) = g2Vec (-1) 1
        rw [reflection_apply, cartanBracket, inner_g2Vec, inner_g2Vec]
        apply vec2_ext <;> simp [g2Vec, vec2_apply_0, vec2_apply_1] <;> ring
    have hs₁ : φ s₁ = Equiv.swap (0 : Fin 3) 2 := Equiv.ext fun i => by
      fin_cases i
      · refine hact_uniq s₁ 0 2 (Or.inl ?_)
        change reflection (g2Vec (-1) 1) (g2Vec 2 0) = g2Vec 1 1
        rw [reflection_apply, cartanBracket, inner_g2Vec, inner_g2Vec]
        apply vec2_ext <;> simp [g2Vec, vec2_apply_0, vec2_apply_1] <;> ring
      · exact hact_uniq s₁ 1 1 (Or.inr (reflection_self (rootSystemA2.ne_zero (hαΦ 1))))
      · refine hact_uniq s₁ 2 0 (Or.inl ?_)
        change reflection (g2Vec (-1) 1) (g2Vec 1 1) = g2Vec 2 0
        rw [reflection_apply, cartanBracket, inner_g2Vec, inner_g2Vec]
        apply vec2_ext <;> simp [g2Vec, vec2_apply_0, vec2_apply_1] <;> ring
    -- Since `|S₃| = 6` and the 6 elements `1, s₀, s₁, s₀s₁, s₁s₀, s₀s₁s₀` map to all 6 elements of `S₃`:
    intro p
    -- Check explicitly by `fin_cases` on the 6 elements of `Equiv.Perm (Fin 3)`!
    have hmem_range : ∀ g ∈ ({1, Equiv.swap (1 : Fin 3) 2, Equiv.swap 0 2,
        Equiv.swap 1 2 * Equiv.swap 0 2, Equiv.swap 0 2 * Equiv.swap 1 2,
        Equiv.swap 1 2 * Equiv.swap 0 2 * Equiv.swap 1 2} : Finset (Equiv.Perm (Fin 3))),
        g ∈ Set.range φ := by
      intro g hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, map_one φ⟩
      · exact ⟨s₀, hs₀⟩
      · exact ⟨s₁, hs₁⟩
      · exact ⟨s₀ * s₁, by rw [map_mul, hs₀, hs₁]⟩
      · exact ⟨s₁ * s₀, by rw [map_mul, hs₀, hs₁]⟩
      · exact ⟨s₀ * s₁ * s₀, by rw [map_mul, map_mul, hs₀, hs₁]⟩
    have hall : p ∈ ({1, Equiv.swap (1 : Fin 3) 2, Equiv.swap 0 2,
        Equiv.swap 1 2 * Equiv.swap 0 2, Equiv.swap 0 2 * Equiv.swap 1 2,
        Equiv.swap 1 2 * Equiv.swap 0 2 * Equiv.swap 1 2} : Finset (Equiv.Perm (Fin 3))) := by
      have hcard : ({1, Equiv.swap (1 : Fin 3) 2, Equiv.swap 0 2,
          Equiv.swap 1 2 * Equiv.swap 0 2, Equiv.swap 0 2 * Equiv.swap 1 2,
          Equiv.swap 1 2 * Equiv.swap 0 2 * Equiv.swap 1 2} : Finset (Equiv.Perm (Fin 3))).card =
          Fintype.card (Equiv.Perm (Fin 3)) := by decide
      exact (Finset.eq_univ_of_card _ hcard).symm ▸ Finset.mem_univ p
    exact hmem_range p hall
  exact ⟨MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩⟩

/-! ## Exercise 10.7 (p. 54): Positive open half-spaces of any basis intersect nonemptily -/

/-- **Exercise 10.7** (Humphreys §10, p. 54):
For any basis `(γ_i)` of `E`, the intersection `{x ∈ E | ∀ i, 0 < ⟪x, γ_i⟫}` of positive open
half-spaces is nonempty. -/
theorem exercise_10_7 {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) :
    ∃ x : E, ∀ i : ι, 0 < ⟪x, b i⟫ := by
  let x : E := ∑ j : ι, (InnerProductSpace.toDual ℝ E).symm (b.coord j).toContinuousLinearMap
  refine ⟨x, fun i => ?_⟩
  simp only [x, sum_inner, InnerProductSpace.toDual_symm_apply, LinearMap.coe_toContinuousLinearMap']
  rw [Finset.sum_eq_single i]
  · simp [Module.Basis.coord_apply, Module.Basis.repr_self]
  · intro j _ hji
    simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hji]
  · intro h; exact absurd (Finset.mem_univ i) h

/-! ## Exercise 10.8 (p. 54): Parabolic rank-2 length coincides with ambient length -/

/-- **Exercise 10.8** (Humphreys §10, p. 54):
For distinct `α, β ∈ Δ`, let `Φ_{αβ}` be the rank-2 parabolic root system in `E_{αβ} = span_ℝ {α, β}`
with base `Δ_{αβ} = {α, β}` (Exercise 10.2). Every word `l` in `{α, β}` spells both an element
`w_{αβ} ∈ W_{αβ}` and an element `w ∈ W`; the natural embedding `W_{αβ} ↪ W` (matching `τ_α ↦ σ_α`,
`τ_β ↦ σ_β`) is injective and preserves Coxeter length: `ℓ_{αβ}(w_{αβ}) = ℓ(w)`. -/
theorem exercise_10_8 {Δ : Set E} (hΔ : R.IsBase Δ) {α β : E}
    (hα : α ∈ Δ) (hβ : β ∈ Δ) (hne : α ≠ β) :
    let hsub : ({α, β} : Set E) ⊆ Δ := Set.pair_subset hα hβ
    let R₂ := R.parabolicRootSystem hΔ {α, β} hsub
    let Δ₂ : Set (Submodule.span ℝ ({α, β} : Set E)) := (Submodule.span ℝ ({α, β} : Set E)).subtype ⁻¹' {α, β}
    let hΔ₂ : R₂.IsBase Δ₂ := R.parabolicRootSystem_isBase hΔ {α, β} hsub
    ∃ ι : R₂.weylGroup →* R.weylGroup,
      Function.Injective ι ∧
      (∀ (x : Δ₂), ι ⟨reflectionEquiv x.1, R₂.reflectionEquiv_mem_weylGroup (hΔ₂.1 x.2)⟩ =
        ⟨reflectionEquiv x.1.1, R.reflectionEquiv_mem_weylGroup (hΔ.1 (hsub x.2))⟩) ∧
      ∀ w : R₂.weylGroup, R₂.weylLength hΔ₂ w = R.weylLength hΔ (ι w) := by
  classical
  dsimp only
  let hsub : ({α, β} : Set E) ⊆ Δ := Set.pair_subset hα hβ
  let E₂ : Submodule ℝ E := Submodule.span ℝ ({α, β} : Set E)
  let R₂ := R.parabolicRootSystem hΔ {α, β} hsub
  let Δ₂ : Set E₂ := E₂.subtype ⁻¹' {α, β}
  let hΔ₂ : R₂.IsBase Δ₂ := R.parabolicRootSystem_isBase hΔ {α, β} hsub
  -- Every `w ∈ R₂.weylGroup` extends uniquely to `E` by acting as `w` on `E₂` and `id` on `E₂ᗮ`!
  -- Wait: even cleaner, decompose `E = E₂ ⊕ E₂ᗮ` via `E₂.orthogonalProjection`!
  haveI : E₂.HasOrthogonalProjection := inferInstance
  let extMap (w : R₂.weylGroup) : E ≃ₗ[ℝ] E :=
    let f : E →ₗ[ℝ] E :=
      { toFun := fun x => (w.1 (E₂.orthogonalProjection x) : E) + (x - (E₂.orthogonalProjection x : E))
        map_add' := fun x y => by simp only [map_add, Submodule.coe_add]; abel
        map_smul' := fun r x => by
          simp only [map_smul, SetLike.val_smul, RingHom.id_apply, smul_add, smul_sub] }
    let g : E →ₗ[ℝ] E :=
      { toFun := fun x => (w⁻¹.1 (E₂.orthogonalProjection x) : E) + (x - (E₂.orthogonalProjection x : E))
        map_add' := fun x y => by simp only [map_add, Submodule.coe_add]; abel
        map_smul' := fun r x => by
          simp only [map_smul, SetLike.val_smul, RingHom.id_apply, smul_add, smul_sub] }
    have hfg : ∀ x : E, f (g x) = x := by
      intro x
      have horth : x - (E₂.orthogonalProjection x : E) ∈ E₂ᗮ :=
        Submodule.sub_starProjection_mem_orthogonal x
      have hgx : g x = (w⁻¹.1 (E₂.orthogonalProjection x) : E) + (x - (E₂.orthogonalProjection x : E)) := rfl
      have hproj_sum : E₂.orthogonalProjection (g x) = w⁻¹.1 (E₂.orthogonalProjection x) := by
        rw [hgx, map_add, Submodule.orthogonalProjection_mem_subspace_eq_self,
          (Submodule.orthogonalProjection_eq_zero_iff.mpr horth), add_zero]
      change (w.1 (E₂.orthogonalProjection (g x)) : E) + (g x - (E₂.orthogonalProjection (g x) : E)) = x
      rw [hproj_sum, hgx]
      have hinv : w.1 (w⁻¹.1 (E₂.orthogonalProjection x)) = E₂.orthogonalProjection x :=
        w.1.apply_symm_apply _
      rw [hinv]; abel
    have hgf : ∀ x : E, g (f x) = x := by
      intro x
      have horth : x - (E₂.orthogonalProjection x : E) ∈ E₂ᗮ :=
        Submodule.sub_starProjection_mem_orthogonal x
      have hfx : f x = (w.1 (E₂.orthogonalProjection x) : E) + (x - (E₂.orthogonalProjection x : E)) := rfl
      have hproj_sum : E₂.orthogonalProjection (f x) = w.1 (E₂.orthogonalProjection x) := by
        rw [hfx, map_add, Submodule.orthogonalProjection_mem_subspace_eq_self,
          (Submodule.orthogonalProjection_eq_zero_iff.mpr horth), add_zero]
      change (w⁻¹.1 (E₂.orthogonalProjection (f x)) : E) + (f x - (E₂.orthogonalProjection (f x) : E)) = x
      rw [hproj_sum, hfx]
      have hinv : w⁻¹.1 (w.1 (E₂.orthogonalProjection x)) = E₂.orthogonalProjection x :=
        w.1.symm_apply_apply _
      rw [hinv]; abel
    LinearEquiv.ofLinear f g (LinearMap.ext hfg) (LinearMap.ext hgf)
  have hext_on_E₂ : ∀ (w : R₂.weylGroup) (v : E₂), extMap w v.1 = (w.1 v).1 := by
    intro w v
    change (w.1 (E₂.orthogonalProjection v.1) : E) + (v.1 - (E₂.orthogonalProjection v.1 : E)) = (w.1 v).1
    rw [Submodule.orthogonalProjection_mem_subspace_eq_self v]
    abel
  have hext_on_orth : ∀ (w : R₂.weylGroup) (x : E), x ∈ E₂ᗮ → extMap w x = x := by
    intro w x hx
    change (w.1 (E₂.orthogonalProjection x) : E) + (x - (E₂.orthogonalProjection x : E)) = x
    rw [Submodule.orthogonalProjection_eq_zero_iff.mpr hx]
    simp
  have hext_refl : ∀ (v : E₂) (hv : v ∈ R₂.Φ),
      extMap ⟨reflectionEquiv v, R₂.reflectionEquiv_mem_weylGroup hv⟩ = reflectionEquiv v.1 := by
    intro v hv
    apply LinearEquiv.ext
    intro x
    have horth : x - (E₂.orthogonalProjection x : E) ∈ E₂ᗮ :=
      Submodule.sub_starProjection_mem_orthogonal x
    have hdecomp : x = (E₂.orthogonalProjection x : E) + (x - (E₂.orthogonalProjection x : E)) := by abel
    conv_rhs => rw [hdecomp]
    rw [map_add, reflectionEquiv_apply, reflectionEquiv_apply]
    have h2 : reflection v.1 (x - (E₂.orthogonalProjection x : E)) =
        x - (E₂.orthogonalProjection x : E) := by
      apply reflection_of_mem_reflectingHyperplane
      rw [mem_reflectingHyperplane_iff, real_inner_comm]
      exact (Submodule.mem_orthogonal E₂ _).mp horth v.1 v.2
    rw [h2]
    change (reflection v (E₂.orthogonalProjection x) : E) + _ = _
    rw [coe_reflection_subtype]
  have hext_one : extMap 1 = 1 := by
    apply LinearEquiv.ext; intro x
    change (E₂.orthogonalProjection x : E) + (x - (E₂.orthogonalProjection x : E)) = x
    abel
  have hext_mul : ∀ w₁ w₂ : R₂.weylGroup, extMap (w₁ * w₂) = extMap w₁ * extMap w₂ := by
    intro w₁ w₂
    apply LinearEquiv.ext; intro x
    have horth : x - (E₂.orthogonalProjection x : E) ∈ E₂ᗮ :=
      Submodule.sub_starProjection_mem_orthogonal x
    have hdecomp : x = (E₂.orthogonalProjection x : E) + (x - (E₂.orthogonalProjection x : E)) := by abel
    conv_lhs => rw [hdecomp]
    conv_rhs => rw [hdecomp]
    simp only [LinearEquiv.mul_apply, map_add, hext_on_E₂, hext_on_orth _ _ horth]
    rfl
  have hext_mem_aux : ∀ (g : E₂ ≃ₗ[ℝ] E₂) (hg : g ∈ R₂.weylGroup), extMap ⟨g, hg⟩ ∈ R.weylGroup := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      rcases hg with ⟨v, hv, rfl⟩
      rw [hext_refl v hv]
      exact R.reflectionEquiv_mem_weylGroup hv.1
    | one =>
      change extMap 1 ∈ R.weylGroup
      rw [hext_one]; exact Subgroup.one_mem _
    | mul a b ha hb iha ihb =>
      exact (hext_mul ⟨a, ha⟩ ⟨b, hb⟩) ▸ Subgroup.mul_mem _ iha ihb
    | inv a ha iha =>
      have hinv : extMap (⟨a, ha⟩ : R₂.weylGroup)⁻¹ = (extMap ⟨a, ha⟩)⁻¹ := by
        apply mul_right_cancel (b := extMap ⟨a, ha⟩)
        rw [← hext_mul, inv_mul_cancel, hext_one, inv_mul_cancel]
      exact hinv ▸ Subgroup.inv_mem _ iha
  have hext_mem : ∀ w : R₂.weylGroup, extMap w ∈ R.weylGroup := fun w => hext_mem_aux w.1 w.2
  let ι : R₂.weylGroup →* R.weylGroup :=
    { toFun := fun w => ⟨extMap w, hext_mem w⟩
      map_one' := Subtype.ext hext_one
      map_mul' := fun w₁ w₂ => Subtype.ext (hext_mul w₁ w₂) }
  have hι_inj : Function.Injective ι := by
    intro w₁ w₂ h
    apply Subtype.ext; apply LinearEquiv.ext; intro v
    apply Subtype.ext
    have h' := congrArg (fun u : R.weylGroup => u.1 v.1) h
    simpa [ι, hext_on_E₂] using h'
  have hι_refl : ∀ x : Δ₂,
      ι ⟨reflectionEquiv x.1, R₂.reflectionEquiv_mem_weylGroup (hΔ₂.1 x.2)⟩ =
        ⟨reflectionEquiv x.1.1, R.reflectionEquiv_mem_weylGroup (hΔ.1 (hsub x.2))⟩ :=
    fun x => Subtype.ext (hext_refl x.1 (hΔ₂.1 x.2))
  refine ⟨ι, hι_inj, hι_refl, fun w => ?_⟩
  -- Key lemma: for every `γ ∈ Φ⁺ \ Φ₂⁺`, `ι(w) γ ∈ Φ⁺`!
  -- Because `extMap w x - x ∈ E₂` for EVERY `x ∈ E`!
  have hdiff_E₂ : ∀ x : E, (ι w).1 x - x ∈ E₂ := by
    intro x
    change ((w.1 (E₂.orthogonalProjection x) : E) + (x - (E₂.orthogonalProjection x : E))) - x ∈ E₂
    have heq : ((w.1 (E₂.orthogonalProjection x) : E) + (x - (E₂.orthogonalProjection x : E))) - x =
        (w.1 (E₂.orthogonalProjection x) : E) - (E₂.orthogonalProjection x : E) := by abel
    rw [heq]
    exact E₂.sub_mem (w.1 (E₂.orthogonalProjection x)).2 (E₂.orthogonalProjection x).2
  haveI : Fintype Δ := hΔ.finite.fintype
  have houtside_pos : ∀ γ ∈ R.posRoots Δ, γ ∉ E₂ → (ι w).1 γ ∈ R.posRoots Δ := by
    intro γ hγpos hγnot
    have hwγΦ : (ι w).1 γ ∈ R.Φ := R.weylGroup_mapsTo (ι w).2 γ hγpos.1
    by_contra hnotpos
    have hwγneg : (ι w).1 γ ∈ R.negRoots Δ := by
      have hu := R.posRoots_union_negRoots hΔ
      have : (ι w).1 γ ∈ R.posRoots Δ ∪ R.negRoots Δ := hu.symm ▸ hwγΦ
      exact this.resolve_left hnotpos
    -- Write `γ = ∑ k_δ δ` (`k_δ ≥ 0`) and `ι(w) γ = ∑ m_δ δ` (`m_δ ≤ 0`).
    -- Since `γ ∉ E₂ = span {α, β}`, some `δ₀ ∈ Δ \ {α, β}` has `k_{δ₀} > 0`!
    obtain ⟨k, hk_eq, hk_sign⟩ := hΔ.coords_int_of_mem R hγpos.1
    obtain ⟨m, hm_eq, hm_sign⟩ := hΔ.coords_int_of_mem R hwγΦ
    have hk_nonneg : ∀ δ : Δ, 0 ≤ k δ := by
      rcases hk_sign with ⟨h, _⟩ | ⟨_, hneg⟩
      · exact h
      · exact absurd hneg (Set.disjoint_left.mp (R.posRoots_disjoint_negRoots hΔ) hγpos)
    have hm_nonpos : ∀ δ : Δ, m δ ≤ 0 := by
      rcases hm_sign with ⟨_, hpos⟩ | ⟨h, _⟩
      · exact absurd hpos hnotpos
      · exact h
    have hex_out : ∃ δ₀ : Δ, δ₀.1 ∉ ({α, β} : Set E) ∧ 0 < k δ₀ := by
      by_contra hall
      push Not at hall
      apply hγnot
      rw [hk_eq]
      refine Submodule.sum_mem E₂ fun δ _ => ?_
      by_cases hδ : δ.1 ∈ ({α, β} : Set E)
      · exact E₂.smul_mem _ (Submodule.subset_span hδ)
      · have h0 : k δ = 0 := le_antisymm (hall δ hδ) (hk_nonneg δ)
        rw [h0]; simp
    obtain ⟨δ₀, hδ₀not, hδ₀pos⟩ := hex_out
    -- Yet `(ι w).1 γ - γ ∈ E₂ = span {α, β}`, so its `δ₀`-coordinate in `hΔ.toBasis` is `0`!
    have hcoord_diff : (IsBase.toBasis R hΔ).repr ((ι w).1 γ - γ) δ₀ = 0 := by
      have hmem := hdiff_E₂ γ
      refine Submodule.span_induction (p := fun y _ => (IsBase.toBasis R hΔ).repr y δ₀ = 0)
        (fun y hy => ?_) (by simp)
        (fun a b _ _ ha hb => by rw [map_add, Finsupp.add_apply, ha, hb, add_zero])
        (fun r a _ ha => by rw [map_smul, Finsupp.smul_apply, ha, smul_zero]) hmem
      let y' : Δ := ⟨y, hsub hy⟩
      have hne' : y' ≠ δ₀ := fun h => hδ₀not (congrArg Subtype.val h ▸ hy)
      have h1 : (IsBase.toBasis R hΔ).repr y = Finsupp.single y' 1 := by
        change (IsBase.toBasis R hΔ).repr y'.1 = Finsupp.single y' 1
        rw [← IsBase.toBasis_apply R hΔ y', Module.Basis.repr_self]
      rw [h1, Finsupp.single_eq_of_ne hne'.symm]
    have hcoord_val : (IsBase.toBasis R hΔ).coord δ₀ ((ι w).1 γ - γ) = (m δ₀ - k δ₀ : ℝ) := by
      rw [map_sub, hm_eq, hk_eq, map_sum, map_sum]
      have heval : ∀ f : Δ → ℤ,
          ∑ δ : Δ, (IsBase.toBasis R hΔ).coord δ₀ ((f δ : ℝ) • δ.1) = (f δ₀ : ℝ) := by
        intro f
        rw [Finset.sum_eq_single δ₀]
        · rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, ← IsBase.toBasis_apply R hΔ δ₀,
            Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
        · intro δ _ hneδ
          rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, ← IsBase.toBasis_apply R hΔ δ,
            Module.Basis.repr_self, Finsupp.single_eq_of_ne hneδ.symm, mul_zero]
        · intro h; exact absurd (Finset.mem_univ δ₀) h
      rw [heval m, heval k]
    have hcoord_diff' : (IsBase.toBasis R hΔ).coord δ₀ ((ι w).1 γ - γ) = 0 := hcoord_diff
    have hm0 : m δ₀ = k δ₀ := by
      have : ((m δ₀ - k δ₀ : ℤ) : ℝ) = 0 := by push_cast; linarith
      exact sub_eq_zero.mp (Int.cast_injective this)
    linarith [hm_nonpos δ₀]
  -- Now compare `negPosCount` via `lemma_10_3A`!
  rw [R₂.lemma_10_3A hΔ₂ w, R.lemma_10_3A hΔ (ι w), negPosCount, negPosCount]
  have himg : (Subtype.val : E₂ → E) '' {v ∈ R₂.posRoots Δ₂ | w.1 v ∈ R₂.negRoots Δ₂} =
      {γ ∈ R.posRoots Δ | (ι w).1 γ ∈ R.negRoots Δ} := by
    have hcl_img : ∀ v : E₂, v ∈ AddSubmonoid.closure Δ₂ ↔ v.1 ∈ AddSubmonoid.closure ({α, β} : Set E) := by
      intro v
      have hmap : AddSubmonoid.map E₂.subtype.toAddMonoidHom (AddSubmonoid.closure Δ₂) =
          AddSubmonoid.closure ({α, β} : Set E) := by
        rw [AddMonoidHom.map_mclosure]
        congr 1; ext x
        simp only [Set.mem_image, AddMonoidHom.coe_coe, Submodule.coe_subtype, Δ₂, Set.mem_preimage]
        exact ⟨fun ⟨z, hz, h⟩ => h ▸ hz, fun hx => ⟨⟨x, Submodule.subset_span hx⟩, hx, rfl⟩⟩
      rw [← hmap, AddSubmonoid.mem_map]
      exact ⟨fun hv => ⟨v, hv, rfl⟩, fun ⟨u, hu, huv⟩ => (Subtype.ext huv : u = v) ▸ hu⟩
    have hpos_iff : ∀ v : E₂, v ∈ R₂.posRoots Δ₂ ↔ v.1 ∈ R.posRoots Δ := by
      intro v
      constructor
      · rintro ⟨hvΦ, hvcl⟩
        exact ⟨hvΦ.1, AddSubmonoid.closure_mono hsub ((hcl_img v).mp hvcl)⟩
      · rintro ⟨hvΦ, hvcl⟩
        refine ⟨⟨hvΦ, v.2⟩, (hcl_img v).mpr ?_⟩
        rcases R.mem_pos_or_neg_closure_of_mem_span_subset hΔ hsub hvΦ v.2 with h | h
        · exact h
        · exfalso
          exact Set.disjoint_left.mp (R.posRoots_disjoint_negRoots hΔ)
            ⟨hvΦ, hvcl⟩ ⟨hvΦ, AddSubmonoid.closure_mono hsub h⟩
    have hneg_iff : ∀ v : E₂, v ∈ R₂.negRoots Δ₂ ↔ v.1 ∈ R.negRoots Δ := by
      intro v
      constructor
      · rintro ⟨hvΦ, hvcl⟩
        exact ⟨hvΦ.1, AddSubmonoid.closure_mono hsub ((hcl_img (-v)).mp hvcl)⟩
      · rintro ⟨hvΦ, hvcl⟩
        refine ⟨⟨hvΦ, v.2⟩, (hcl_img (-v)).mpr ?_⟩
        rcases R.mem_pos_or_neg_closure_of_mem_span_subset hΔ hsub hvΦ v.2 with h | h
        · exfalso
          exact Set.disjoint_left.mp (R.posRoots_disjoint_negRoots hΔ)
            ⟨hvΦ, AddSubmonoid.closure_mono hsub h⟩ ⟨hvΦ, hvcl⟩
        · exact h
    ext γ
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, ⟨hvpos, hvneg⟩, rfl⟩
      refine ⟨(hpos_iff v).mp hvpos, ?_⟩
      change extMap w v.1 ∈ R.negRoots Δ
      rw [hext_on_E₂]
      exact (hneg_iff (w.1 v)).mp hvneg
    · rintro ⟨hγpos, hγneg⟩
      have hγE₂ : γ ∈ E₂ := by
        by_contra hnot
        exact Set.disjoint_left.mp (R.posRoots_disjoint_negRoots hΔ)
          (houtside_pos γ hγpos hnot) hγneg
      refine ⟨⟨γ, hγE₂⟩, ⟨(hpos_iff ⟨γ, hγE₂⟩).mpr hγpos, (hneg_iff _).mpr ?_⟩, rfl⟩
      rw [← hext_on_E₂ w ⟨γ, hγE₂⟩]
      exact hγneg
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

/-! ## Exercise 10.9 (p. 54): Unique longest element `w₀ ∈ W` -/

/-- **Exercise 10.9** (Humphreys §10, p. 54):
1. There is a unique element `w₀ ∈ W` sending `Φ⁺` to `Φ⁻` (`w₀ '' Φ⁺ = Φ⁻`).
2. `w₀ ^ 2 = 1`, `ℓ(w₀) = |Φ⁺|`, and `ℓ(σ) ≤ ℓ(w₀)` for all `σ ∈ W` with equality iff `σ = w₀`.
3. Every expression (in particular every reduced expression) `l : List Δ` for `w₀` uses every
   simple root `α ∈ Δ`. -/
theorem exercise_10_9 {Δ : Set E} (hΔ : R.IsBase Δ) :
    ∃! w₀ : R.weylGroup,
      (w₀.1 : E → E) '' R.posRoots Δ = R.negRoots Δ ∧
      w₀ ^ 2 = 1 ∧
      R.weylLength hΔ w₀ = (R.posRoots Δ).ncard ∧
      (∀ σ : R.weylGroup, R.weylLength hΔ σ ≤ R.weylLength hΔ w₀ ∧
        (R.weylLength hΔ σ = R.weylLength hΔ w₀ ↔ σ = w₀)) ∧
      (∀ l : List Δ, R.simpleWordProd hΔ l = w₀ → ∀ α : Δ, α ∈ l) := by
  classical
  have : Finite R.Φ := R.finite.to_subtype
  let b := R.toMathlibBase hΔ
  let w₀ : R.weylGroup := R.weylGroupEquivMathlib.symm (TauCeti.longestElement R.toRootPairing b)
  have hw₀_m : R.weylGroupEquivMathlib w₀ = TauCeti.longestElement R.toRootPairing b :=
    R.weylGroupEquivMathlib.apply_symm_apply _
  have hw₀_maps : ∀ β ∈ R.posRoots Δ, w₀.1 β ∈ R.negRoots Δ := by
    intro β hβ
    have h1 := TauCeti.mapsTo_posRoots_negRoots_longestElement R.toRootPairing b
      ((TauCeti.mem_posRoots R.toRootPairing b ⟨β, hβ.1⟩).mpr ((R.toMathlibBase_isPos_iff hΔ _).mpr hβ))
    rw [TauCeti.mem_negRoots, R.toMathlibBase_not_isPos_iff hΔ, ← hw₀_m] at h1
    simpa using h1
  have hw₀_img : (w₀.1 : E → E) '' R.posRoots Δ = R.negRoots Δ := by
    ext γ
    simp only [Set.mem_image]
    constructor
    · rintro ⟨β, hβ, rfl⟩; exact hw₀_maps β hβ
    · intro hγ
      have h1 := TauCeti.mapsTo_negRoots_posRoots_longestElement R.toRootPairing b
        ((TauCeti.mem_negRoots R.toRootPairing b ⟨γ, hγ.1⟩).mpr ((R.toMathlibBase_not_isPos_iff hΔ _).mpr hγ))
      rw [TauCeti.mem_posRoots, R.toMathlibBase_isPos_iff hΔ, ← hw₀_m] at h1
      have hsq : w₀ ^ 2 = 1 := by
        apply R.weylGroupEquivMathlib.injective
        rw [map_pow, hw₀_m, map_one]
        exact TauCeti.longestElement_sq R.toRootPairing b
      refine ⟨w₀.1 γ, by simpa using h1, ?_⟩
      change (w₀ * w₀).1 γ = γ
      rw [← sq, hsq]; rfl
  have hw₀_sq : w₀ ^ 2 = 1 := by
    apply R.weylGroupEquivMathlib.injective
    rw [map_pow, hw₀_m, map_one]
    exact TauCeti.longestElement_sq R.toRootPairing b
  have hlen_w₀ : R.weylLength hΔ w₀ = (R.posRoots Δ).ncard := by
    rw [R.lemma_10_3A hΔ, negPosCount]
    have heq : {α ∈ R.posRoots Δ | w₀.1 α ∈ R.negRoots Δ} = R.posRoots Δ := by
      ext α; simp only [Set.mem_ofPred_eq]
      exact ⟨fun h => h.1, fun h => ⟨h, hw₀_maps α h⟩⟩
    rw [heq]
  have hmax : ∀ σ : R.weylGroup, R.weylLength hΔ σ ≤ R.weylLength hΔ w₀ ∧
      (R.weylLength hΔ σ = R.weylLength hΔ w₀ ↔ σ = w₀) := by
    intro σ
    rw [R.lemma_10_3A hΔ σ, hlen_w₀, negPosCount]
    have hsub : {α ∈ R.posRoots Δ | σ.1 α ∈ R.negRoots Δ} ⊆ R.posRoots Δ := fun _ h => h.1
    have hfin : (R.posRoots Δ).Finite := R.finite.subset (R.posRoots_subset_roots Δ)
    refine ⟨Set.ncard_le_ncard hsub hfin, ?_⟩
    constructor
    · intro heq
      have hset_eq : {α ∈ R.posRoots Δ | σ.1 α ∈ R.negRoots Δ} = R.posRoots Δ :=
        Set.eq_of_subset_of_ncard_le hsub heq.ge hfin
      apply R.weylGroupEquivMathlib.injective
      rw [hw₀_m]
      apply TauCeti.eq_longestElement_of_inversions_eq_posRoots
      ext i
      simp only [TauCeti.mem_inversions, TauCeti.mem_posRoots]
      constructor
      · exact fun h => h.1
      · intro hi
        have hpos : i.1 ∈ R.posRoots Δ := (R.toMathlibBase_isPos_iff hΔ i).mp hi
        have hmem : i.1 ∈ {α ∈ R.posRoots Δ | σ.1 α ∈ R.negRoots Δ} := hset_eq.symm ▸ hpos
        refine ⟨hi, ?_⟩
        rw [R.toMathlibBase_not_isPos_iff hΔ]
        simpa using hmem.2
    · rintro rfl; rw [← negPosCount, ← R.lemma_10_3A hΔ, hlen_w₀]
  have hall_simple : ∀ l : List Δ, R.simpleWordProd hΔ l = w₀ → ∀ α : Δ, α ∈ l := by
    intro l hl α
    by_contra hnot
    -- If `α ∉ l`, then `(simpleWordProd hΔ l) α - α ∈ span_ℝ {β ∈ Δ | β ≠ α}`, so the
    -- `α`-coordinate of `w₀ α` in `hΔ.toBasis` is `1 > 0`, contradicting `w₀ α ∈ Φ⁻`!
    have hdiff : (R.simpleWordProd hΔ l).1 α.1 - α.1 ∈ Submodule.span ℝ {x : E | x ∈ Δ ∧ x ≠ α.1} := by
      have hgen : ∀ l' : List Δ, (∀ β ∈ l', β ≠ α) → ∀ v : E,
          (R.simpleWordProd hΔ l').1 v - v ∈ Submodule.span ℝ {x : E | x ∈ Δ ∧ x ≠ α.1} := by
        intro l'
        induction l' with
        | nil => intro _ v; simp
        | cons β t ih =>
          intro hβt v
          have hβne : β.1 ≠ α.1 := fun h => hβt β List.mem_cons_self (Subtype.ext h)
          have htne : ∀ γ ∈ t, γ ≠ α := fun γ hγ => hβt γ (List.mem_cons_of_mem _ hγ)
          have h1 := ih htne v
          change reflection β.1 ((R.simpleWordProd hΔ t).1 v) - v ∈ _
          rw [reflection_apply,
            show ((R.simpleWordProd hΔ t).1 v - cartanBracket _ β.1 • β.1) - v =
              ((R.simpleWordProd hΔ t).1 v - v) - cartanBracket _ β.1 • β.1 by abel]
          exact Submodule.sub_mem _ h1
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨β.2, hβne⟩))
      exact hgen l (fun β hβ heq => hnot (heq ▸ hβ)) α.1
    have hcoord0 : (IsBase.toBasis R hΔ).repr ((R.simpleWordProd hΔ l).1 α.1 - α.1) α = 0 := by
      refine Submodule.span_induction (fun y hy => ?_) (by simp)
        (fun _ _ _ _ ha hb => by rw [map_add, Finsupp.add_apply, ha, hb, add_zero])
        (fun r _ _ ha => by rw [map_smul, Finsupp.smul_apply, ha, smul_zero]) hdiff
      rcases hy with ⟨hyΔ, hyne⟩
      let y' : Δ := ⟨y, hyΔ⟩
      have hne' : y' ≠ α := fun h => hyne (congrArg Subtype.val h)
      change (IsBase.toBasis R hΔ).repr y'.1 α = 0
      rw [← IsBase.toBasis_apply R hΔ y', Module.Basis.repr_self, Finsupp.single_eq_of_ne hne'.symm]
    have hcoord_w₀ : (IsBase.toBasis R hΔ).repr (w₀.1 α.1) α = 1 := by
      rw [← hl]
      have hsub := congrArg (fun x => x + (IsBase.toBasis R hΔ).repr α.1 α) hcoord0
      rw [map_sub, Finsupp.sub_apply, sub_add_cancel, zero_add] at hsub
      rw [hsub, ← IsBase.toBasis_apply R hΔ α, Module.Basis.repr_self, Finsupp.single_eq_same]
    have hneg : w₀.1 α.1 ∈ R.negRoots Δ := hw₀_maps α.1 (R.subset_posRoots hΔ α.2)
    haveI : Fintype Δ := hΔ.finite.fintype
    obtain ⟨k, hk_eq, hk_sign⟩ := hΔ.coords_int_of_mem R hneg.1
    have hk_le : k α ≤ 0 := by
      rcases hk_sign with ⟨_, hpos⟩ | ⟨h, _⟩
      · exact absurd hneg (Set.disjoint_left.mp (R.posRoots_disjoint_negRoots hΔ) hpos)
      · exact h α
    have hcoord_k : (IsBase.toBasis R hΔ).coord α (w₀.1 α.1) = (k α : ℝ) := by
      rw [hk_eq, map_sum]
      rw [Finset.sum_eq_single α]
      · rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, ← IsBase.toBasis_apply R hΔ α,
          Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
      · intro γ _ hne
        rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, ← IsBase.toBasis_apply R hΔ γ,
          Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm, mul_zero]
      · intro h; exact absurd (Finset.mem_univ α) h
    have hk1 : (k α : ℝ) = 1 := hcoord_k.symm.trans hcoord_w₀
    have hk1' : k α = 1 := by exact_mod_cast hk1
    omega
  refine ⟨w₀, ⟨hw₀_img, hw₀_sq, hlen_w₀, hmax, hall_simple⟩, fun w ⟨hw_img, _⟩ => ?_⟩
  have hlen_eq : R.weylLength hΔ w = R.weylLength hΔ w₀ := by
    rw [R.lemma_10_3A hΔ w, hlen_w₀, negPosCount]
    have heq : {α ∈ R.posRoots Δ | w.1 α ∈ R.negRoots Δ} = R.posRoots Δ := by
      ext α; simp only [Set.mem_ofPred_eq]
      exact ⟨fun h => h.1, fun h => ⟨h, hw_img ▸ ⟨α, h, rfl⟩⟩⟩
    rw [heq]
  exact (hmax w).2.mp hlen_eq

/-! ## Exercise 10.10 (p. 54): Mixed-sign `W`-conjugate of non-root-multiple lattice vectors -/

/-- **Exercise 10.10** (Humphreys §10, p. 54):
Given a base `Δ` and `λ = ∑_{α ∈ Δ} k_α α` (`k_α ∈ ℤ`, all `k_α ≥ 0` or all `k_α ≤ 0`), either
`λ` is a real scalar multiple (possibly 0) of a root, or there exists `σ ∈ W` such that
`σ λ = ∑_{α ∈ Δ} k'_α α` (`k'_α ∈ ℤ`) has at least one strictly positive and at least one
strictly negative coefficient `k'_α`. -/
theorem exercise_10_10 {Δ : Set E} (hΔ : R.IsBase Δ) [Fintype Δ]
    {lam : E} {k : Δ → ℤ} (hlam : lam = ∑ α : Δ, (k α : ℝ) • α.1)
    (_hsign : (∀ α : Δ, 0 ≤ k α) ∨ (∀ α : Δ, k α ≤ 0)) :
    (lam = 0 ∨ ∃ c : ℝ, ∃ α ∈ R.Φ, lam = c • α) ∨
    ∃ σ : R.weylGroup, ∃ k' : Δ → ℤ,
      σ.1 lam = ∑ α : Δ, (k' α : ℝ) • α.1 ∧ (∃ α : Δ, 0 < k' α) ∧ (∃ β : Δ, k' β < 0) := by
  classical
  by_cases hlam0 : lam = 0
  · exact Or.inl (Or.inl hlam0)
  by_cases hmult : ∃ c : ℝ, ∃ α ∈ R.Φ, lam = c • α
  · exact Or.inl (Or.inr hmult)
  right
  -- Now `lam ≠ 0`, and for every `α ∈ R.Φ`, `¬ reflectingHyperplane lam ≤ reflectingHyperplane α`!
  have hnot_le : ∀ α ∈ R.Φ, ¬ reflectingHyperplane lam ≤ reflectingHyperplane α := by
    intro α hα hle
    -- Both are hyperplanes (`finrank = finrank E - 1`), so `reflectingHyperplane lam = reflectingHyperplane α`.
    have hdim1 := finrank_reflectingHyperplane hlam0
    have hdim2 := finrank_reflectingHyperplane (R.ne_zero hα)
    have heq : reflectingHyperplane lam = reflectingHyperplane α :=
      Submodule.eq_of_le_of_finrank_eq hle (by omega)
    -- Taking orthogonal complements: `ℝ • lam = (P_lam)ᗮ = (P_α)ᗮ = ℝ • α`, so `lam = c • α`!
    have hspan_eq : Submodule.span ℝ ({lam} : Set E) = Submodule.span ℝ ({α} : Set E) := by
      have hP : ∀ v : E, reflectingHyperplane v = (Submodule.span ℝ ({v} : Set E))ᗮ := by
        intro v; ext x
        simp only [mem_reflectingHyperplane_iff, Submodule.mem_orthogonal_singleton_iff_inner_left]
      have horth : (Submodule.span ℝ ({lam} : Set E))ᗮ = (Submodule.span ℝ ({α} : Set E))ᗮ := by
        rw [← hP, ← hP, heq]
      have h1 := congrArg Submodule.orthogonal horth
      simpa only [Submodule.orthogonal_orthogonal] using h1
    have hmem : lam ∈ Submodule.span ℝ ({α} : Set E) := hspan_eq ▸ Submodule.subset_span rfl
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    exact hmult ⟨c, α, hα, hc.symm⟩
  -- Apply `exists_mem_subspace_not_mem_finset` to `H = reflectingHyperplane lam` and `{P_α | α ∈ Φ}`.
  let T : Finset (Submodule ℝ E) := R.finite.toFinset.image reflectingHyperplane
  have hT_not : ∀ U ∈ T, ¬ reflectingHyperplane lam ≤ U := by
    intro U hU
    rcases Finset.mem_image.mp hU with ⟨α, hα, rfl⟩
    exact hnot_le α (R.finite.mem_toFinset.mp hα)
  obtain ⟨μ, hμP, hμnot⟩ := exists_mem_subspace_not_mem_finset (reflectingHyperplane lam) T hT_not
  have hμreg : R.IsRegular μ := by
    intro α hα
    have hnot : μ ∉ reflectingHyperplane α :=
      hμnot (reflectingHyperplane α) (Finset.mem_image.mpr ⟨α, R.finite.mem_toFinset.mpr hα, rfl⟩)
    rwa [mem_reflectingHyperplane_iff] at hnot
  -- Conjugate `μ` into `C(Δ)` by `theorem_10_3(a)`.
  obtain ⟨σ, hσμ, _⟩ := (R.theorem_10_3 hΔ).1 μ hμreg
  -- `W` preserves the root lattice `AddSubgroup.closure Δ`.
  have hW_pres_both : ∀ w ∈ R.weylGroup,
      (∀ y ∈ AddSubgroup.closure Δ, w y ∈ AddSubgroup.closure Δ) ∧
      (∀ y ∈ AddSubgroup.closure Δ, w⁻¹ y ∈ AddSubgroup.closure Δ) := by
    intro w hw
    have hrefl_pres : ∀ γ ∈ R.Φ, ∀ y ∈ AddSubgroup.closure Δ, reflectionEquiv γ y ∈ AddSubgroup.closure Δ := by
      intro γ hγ y hy
      have hγZ : γ ∈ AddSubgroup.closure Δ := by
        rcases hΔ.2.2.2 γ hγ with h | h
        · exact AddSubmonoid.closure_le.mpr (fun z hz => AddSubgroup.subset_closure hz) h
        · have h1 := AddSubmonoid.closure_le.mpr (fun z hz => AddSubgroup.subset_closure hz) h
          simpa using AddSubgroup.neg_mem _ h1
      refine AddSubgroup.closure_induction (fun δ hδ => ?_) (by simp)
        (fun a b _ _ ha hb => by rw [map_add]; exact AddSubgroup.add_mem _ ha hb)
        (fun a _ ha => by rw [map_neg]; exact AddSubgroup.neg_mem _ ha) hy
      rw [reflectionEquiv_apply, reflection_apply]
      obtain ⟨m, hm⟩ := R.pairing_int γ hγ δ (hΔ.1 hδ)
      rw [hm, Int.cast_smul_eq_zsmul]
      exact AddSubgroup.sub_mem _ (AddSubgroup.subset_closure hδ) (AddSubgroup.zsmul_mem _ hγZ m)
    induction hw using Subgroup.closure_induction with
    | mem g hg =>
      rcases hg with ⟨γ, hγ, rfl⟩
      refine ⟨hrefl_pres γ hγ, fun y hy => ?_⟩
      have hinv : (reflectionEquiv γ)⁻¹ = reflectionEquiv γ :=
        LinearEquiv.ext fun x => (reflectionEquiv γ).symm_apply_eq.mpr (reflection_involutive γ x).symm
      rw [hinv]; exact hrefl_pres γ hγ y hy
    | one => exact ⟨fun _ hy => hy, fun _ hy => hy⟩
    | mul a b _ _ ha hb =>
      refine ⟨fun y hy => ha.1 _ (hb.1 _ hy), fun y hy => ?_⟩
      rw [mul_inv_rev]; exact hb.2 _ (ha.2 _ hy)
    | inv a _ ha => exact ⟨ha.2, by simpa using ha.1⟩
  have hlamZ : lam ∈ AddSubgroup.closure Δ := by
    rw [hlam]
    refine sum_mem fun α _ => ?_
    rw [Int.cast_smul_eq_zsmul]
    exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure α.2) (k α)
  have hσlamZ : σ.1 lam ∈ AddSubgroup.closure Δ := (hW_pres_both σ.1 σ.2).1 lam hlamZ
  -- Express `σ.1 lam = ∑ α : Δ, (k' α : ℝ) • α.1` for `k' : Δ → ℤ`.
  have hex_k' : ∃ k' : Δ → ℤ, σ.1 lam = ∑ α : Δ, (k' α : ℝ) • α.1 := by
    refine AddSubgroup.closure_induction
      (fun δ hδ => ⟨fun α => if α = ⟨δ, hδ⟩ then 1 else 0, by
        rw [Finset.sum_eq_single ⟨δ, hδ⟩]
        · simp
        · intro α _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h⟩)
      ⟨fun _ => 0, by simp⟩
      (fun _ _ _ _ ⟨k₁, h1⟩ ⟨k₂, h2⟩ => ⟨fun α => k₁ α + k₂ α, by
        rw [h1, h2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ => by push_cast; rw [add_smul]⟩)
      (fun _ _ ⟨k₁, h1⟩ => ⟨fun α => -k₁ α, by
        rw [h1, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun α _ => by push_cast; rw [neg_smul]⟩) hσlamZ
  obtain ⟨k', hk'⟩ := hex_k'
  -- Now `0 = ⟪lam, μ⟫ = ⟪σ lam, σ μ⟫ = ∑ α, (k' α : ℝ) * ⟪α, σ μ⟫`, with `⟪α, σ μ⟫ > 0` and `σ lam ≠ 0`!
  have hinner0 : ∑ α : Δ, (k' α : ℝ) * ⟪α.1, σ.1 μ⟫ = 0 := by
    have h1 : ⟪σ.1 lam, σ.1 μ⟫ = 0 := by
      rw [R.weylGroup_inner σ.2, real_inner_comm]
      exact mem_reflectingHyperplane_iff.mp hμP
    rw [hk', sum_inner] at h1
    simpa only [real_inner_smul_left] using h1
  have hσlam0 : σ.1 lam ≠ 0 := fun h => hlam0 (σ.1.injective (h.trans (map_zero σ.1).symm))
  have hnotall0 : ∃ α : Δ, k' α ≠ 0 := by
    by_contra hall; push Not at hall
    apply hσlam0; rw [hk']; simp [hall]
  have hpos_inner : ∀ α : Δ, 0 < ⟪α.1, σ.1 μ⟫ := fun α => by
    rw [real_inner_comm]; exact hσμ α.1 α.2
  refine ⟨σ, k', hk', ?_, ?_⟩
  · by_contra hall; push Not at hall
    rcases hnotall0 with ⟨α₀, hα₀⟩
    have hlt0 : k' α₀ < 0 := lt_of_le_of_ne (hall α₀) hα₀
    have hsum_neg : ∑ α : Δ, (k' α : ℝ) * ⟪α.1, σ.1 μ⟫ < 0 := by
      have : 0 < ∑ α : Δ, (-(k' α : ℝ)) * ⟪α.1, σ.1 μ⟫ := by
        refine Finset.sum_pos' (fun α _ => ?_) ⟨α₀, Finset.mem_univ _, ?_⟩
        · have : (k' α : ℝ) ≤ 0 := by exact_mod_cast hall α
          exact mul_nonneg (by linarith) (hpos_inner α).le
        · have : (k' α₀ : ℝ) < 0 := by exact_mod_cast hlt0
          exact mul_pos (by linarith) (hpos_inner α₀)
      have hneg : ∑ α : Δ, (-(k' α : ℝ)) * ⟪α.1, σ.1 μ⟫ = -(∑ α : Δ, (k' α : ℝ) * ⟪α.1, σ.1 μ⟫) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      linarith
    linarith
  · by_contra hall; push Not at hall
    rcases hnotall0 with ⟨α₀, hα₀⟩
    have hgt0 : 0 < k' α₀ := lt_of_le_of_ne (hall α₀) hα₀.symm
    have hsum_pos : 0 < ∑ α : Δ, (k' α : ℝ) * ⟪α.1, σ.1 μ⟫ := by
      refine Finset.sum_pos' (fun α _ => ?_) ⟨α₀, Finset.mem_univ _, ?_⟩
      · have : (0 : ℝ) ≤ (k' α : ℝ) := by exact_mod_cast hall α
        exact mul_nonneg this (hpos_inner α).le
      · have : (0 : ℝ) < (k' α₀ : ℝ) := by exact_mod_cast hgt0
        exact mul_pos this (hpos_inner α₀)
    linarith

/-! ## Exercise 10.11 (p. 55): Duality of irreducible root systems and unique maximal short root -/

/-- **Exercise 10.11** (Humphreys §10, p. 55):
Let `Φ` be irreducible and `Δ` a base of `Φ`:
1. `Φ^∨` is irreducible.
2. If all roots of `Φ` have equal length, then all roots of `Φ^∨` have equal length and `Φ^∨ ≃ Φ`.
3. If `Φ` has two root lengths, then so does `Φ^∨`, and `α` is long in `Φ` iff `α^∨` is short in
   `Φ^∨` (and vice versa).
4. `Φ` has a unique maximal short root `β_s` (relative to the partial order `≺` defined by `Δ`). -/
theorem exercise_10_11 (hirr : R.IsIrreducible) {Δ : Set E} (hΔ : R.IsBase Δ) :
    R.dual.IsIrreducible ∧
    ((∀ α ∈ R.Φ, ∀ β ∈ R.Φ, ‖α‖ = ‖β‖) →
      (∀ α' ∈ R.dual.Φ, ∀ β' ∈ R.dual.Φ, ‖α'‖ = ‖β'‖) ∧ Nonempty (RootSystemIso R R.dual)) ∧
    (((fun α : E => ‖α‖) '' R.Φ).ncard = 2 →
      ((fun α' : E => ‖α'‖) '' R.dual.Φ).ncard = 2 ∧
      ∀ α ∈ R.Φ,
        ((∀ β ∈ R.Φ, ‖β‖ ≤ ‖α‖) ↔ (∀ β' ∈ R.dual.Φ, ‖corootVec α‖ ≤ ‖β'‖)) ∧
        ((∀ β ∈ R.Φ, ‖α‖ ≤ ‖β‖) ↔ (∀ β' ∈ R.dual.Φ, ‖β'‖ ≤ ‖corootVec α‖))) ∧
    ∃! β_s : E, β_s ∈ R.Φ ∧ (∀ γ ∈ R.Φ, ‖β_s‖ ≤ ‖γ‖) ∧
      ∀ γ ∈ R.Φ, (∀ δ ∈ R.Φ, ‖γ‖ ≤ ‖δ‖) → R.rootOrder Δ γ β_s := by
  have hnorm_coroot : ∀ α ∈ R.Φ, ‖corootVec α‖ = 2 / ‖α‖ := by
    intro α hα
    have hαpos : 0 < ‖α‖ := norm_pos_iff.mpr (R.ne_zero hα)
    rw [corootVec, norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_two real_inner_self_nonneg),
      real_inner_self_eq_norm_sq]
    field_simp [hαpos.ne']
  -- Part 1: `R.dual.IsIrreducible`
  have hdual_irr : R.dual.IsIrreducible := by
    refine ⟨hirr.1.image corootVec, fun Ψ₁ Ψ₂ h1ne h2ne hunion horth => ?_⟩
    let Φ₁ : Set E := {α ∈ R.Φ | corootVec α ∈ Ψ₁}
    let Φ₂ : Set E := {α ∈ R.Φ | corootVec α ∈ Ψ₂}
    have hΦ1_ne : Φ₁.Nonempty := by
      rcases h1ne with ⟨v, hv⟩
      have hvΦ : v ∈ R.dual.Φ := hunion.symm ▸ Or.inl hv
      rcases hvΦ with ⟨α, hα, rfl⟩
      exact ⟨α, hα, hv⟩
    have hΦ2_ne : Φ₂.Nonempty := by
      rcases h2ne with ⟨v, hv⟩
      have hvΦ : v ∈ R.dual.Φ := hunion.symm ▸ Or.inr hv
      rcases hvΦ with ⟨α, hα, rfl⟩
      exact ⟨α, hα, hv⟩
    refine hirr.2 Φ₁ Φ₂ hΦ1_ne hΦ2_ne ?_ ?_
    · ext α
      simp only [Set.mem_union, Φ₁, Φ₂, Set.mem_ofPred_eq]
      constructor
      · intro hα
        have hmem : corootVec α ∈ Ψ₁ ∪ Ψ₂ := by rw [← hunion]; exact ⟨α, hα, rfl⟩
        rcases hmem with h1 | h2
        · exact Or.inl ⟨hα, h1⟩
        · exact Or.inr ⟨hα, h2⟩
      · rintro (⟨hα, _⟩ | ⟨hα, _⟩) <;> exact hα
    · intro α hα β hβ
      have h0 := horth (corootVec α) hα.2 (corootVec β) hβ.2
      rw [corootVec, corootVec, real_inner_smul_left, real_inner_smul_right] at h0
      have hca : 2 / ⟪α, α⟫ ≠ 0 := (div_pos two_pos (real_inner_self_pos.mpr (R.ne_zero hα.1))).ne'
      have hcb : 2 / ⟪β, β⟫ ≠ 0 := (div_pos two_pos (real_inner_self_pos.mpr (R.ne_zero hβ.1))).ne'
      exact mul_eq_zero.mp (mul_eq_zero.mp h0 |>.resolve_left hca) |>.resolve_left hcb
  -- Part 2: Single root length implies `Φ^∨` single length and `Φ ≃ Φ^∨`.
  have hsingle : (∀ α ∈ R.Φ, ∀ β ∈ R.Φ, ‖α‖ = ‖β‖) →
      (∀ α' ∈ R.dual.Φ, ∀ β' ∈ R.dual.Φ, ‖α'‖ = ‖β'‖) ∧ Nonempty (RootSystemIso R R.dual) := by
    intro heq
    refine ⟨by rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩; rw [hnorm_coroot α hα, hnorm_coroot β hβ, heq α hα β hβ], ?_⟩
    rcases hirr.1 with ⟨α₀, hα₀⟩
    let c : ℝ := 2 / ⟪α₀, α₀⟫
    have hc : c ≠ 0 := (div_pos two_pos (real_inner_self_pos.mpr (R.ne_zero hα₀))).ne'
    have hcor_eq : ∀ α ∈ R.Φ, corootVec α = c • α := by
      intro α hα
      have hsq : ⟪α, α⟫ = ⟪α₀, α₀⟫ := by
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, heq α hα α₀ hα₀]
      simp only [corootVec, c, hsq]
    refine ⟨{
      toLinearEquiv := LinearEquiv.smulOfNeZero ℝ E c hc
      image_roots := by
        ext v; simp only [Set.mem_image, LinearEquiv.smulOfNeZero_apply]
        change (∃ x ∈ R.Φ, c • x = v) ↔ ∃ x ∈ R.Φ, corootVec x = v
        exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, (hcor_eq x hx).trans h⟩,
          fun ⟨x, hx, h⟩ => ⟨x, hx, (hcor_eq x hx).symm.trans h⟩⟩
      map_cartanBracket := fun α hα β hβ => by
        simp only [LinearEquiv.smulOfNeZero_apply, cartanBracket, real_inner_smul_left,
          real_inner_smul_right]
        have hα0 : ⟪α, α⟫ ≠ 0 := (real_inner_self_pos.mpr (R.ne_zero hα)).ne'
        field_simp [hc, hα0] }⟩
  -- Part 3: Two root lengths swap long ↔ short.
  have htwo : ((fun α : E => ‖α‖) '' R.Φ).ncard = 2 →
      ((fun α' : E => ‖α'‖) '' R.dual.Φ).ncard = 2 ∧
      ∀ α ∈ R.Φ,
        ((∀ β ∈ R.Φ, ‖β‖ ≤ ‖α‖) ↔ (∀ β' ∈ R.dual.Φ, ‖corootVec α‖ ≤ ‖β'‖)) ∧
        ((∀ β ∈ R.Φ, ‖α‖ ≤ ‖β‖) ↔ (∀ β' ∈ R.dual.Φ, ‖β'‖ ≤ ‖corootVec α‖)) := by
    intro hcard
    have himg : (fun α' : E => ‖α'‖) '' R.dual.Φ = (fun r : ℝ => 2 / r) '' ((fun α : E => ‖α‖) '' R.Φ) := by
      ext r
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩
        exact ⟨‖α‖, ⟨α, hα, rfl⟩, (hnorm_coroot α hα).symm⟩
      · rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩
        exact ⟨corootVec α, ⟨α, hα, rfl⟩, hnorm_coroot α hα⟩
    have hinj : Set.InjOn (fun r : ℝ => 2 / r) ((fun α : E => ‖α‖) '' R.Φ) := by
      rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ heq
      have hαp : 0 < ‖α‖ := norm_pos_iff.mpr (R.ne_zero hα)
      have hβp : 0 < ‖β‖ := norm_pos_iff.mpr (R.ne_zero hβ)
      have : 2 * ‖β‖ = 2 * ‖α‖ := by field_simp [hαp.ne', hβp.ne'] at heq; linarith
      linarith
    refine ⟨by rw [himg, hinj.ncard_image, hcard], fun α hα => ?_⟩
    have hαp : 0 < ‖α‖ := norm_pos_iff.mpr (R.ne_zero hα)
    constructor
    · constructor
      · rintro h _ ⟨β, hβ, rfl⟩
        rw [hnorm_coroot α hα, hnorm_coroot β hβ]
        exact div_le_div_of_nonneg_left zero_le_two (norm_pos_iff.mpr (R.ne_zero hβ)) (h β hβ)
      · intro h β hβ
        have h1 := h (corootVec β) ⟨β, hβ, rfl⟩
        rw [hnorm_coroot α hα, hnorm_coroot β hβ] at h1
        have hβp : 0 < ‖β‖ := norm_pos_iff.mpr (R.ne_zero hβ)
        have h2 := (div_le_div_iff₀ hαp hβp).mp h1
        linarith
    · constructor
      · rintro h _ ⟨β, hβ, rfl⟩
        rw [hnorm_coroot α hα, hnorm_coroot β hβ]
        exact div_le_div_of_nonneg_left zero_le_two hαp (h β hβ)
      · intro h β hβ
        have h1 := h (corootVec β) ⟨β, hβ, rfl⟩
        rw [hnorm_coroot α hα, hnorm_coroot β hβ] at h1
        have hβp : 0 < ‖β‖ := norm_pos_iff.mpr (R.ne_zero hβ)
        have h2 := (div_le_div_iff₀ hβp hαp).mp h1
        linarith
  -- Part 4: Unique maximal short root `β_s` (whose coroot is the highest root of `Φ^∨`!).
  have hshort : ∃! β_s : E, β_s ∈ R.Φ ∧ (∀ γ ∈ R.Φ, ‖β_s‖ ≤ ‖γ‖) ∧
      ∀ γ ∈ R.Φ, (∀ δ ∈ R.Φ, ‖γ‖ ≤ ‖δ‖) → R.rootOrder Δ γ β_s := by
    classical
    have hΔdual : R.dual.IsBase (corootVec '' Δ) := (R.exercise_10_1 hΔ).1
    haveI : Fintype Δ := hΔ.finite.fintype
    haveI : Fintype (corootVec '' Δ) := hΔdual.finite.fintype
    obtain ⟨β', ⟨hβ'Φ, hβ'max, -⟩, _⟩ := R.dual.lemma_10_4A hdual_irr hΔdual
    have hβ'long : ∀ α' ∈ R.dual.Φ, ‖α'‖ ≤ ‖β'‖ :=
      R.dual.lemma_10_4D hdual_irr hΔdual hβ'Φ hβ'max
    rcases hβ'Φ with ⟨β_s, hβsΦ, rfl⟩
    have hβs_short : ∀ γ ∈ R.Φ, ‖β_s‖ ≤ ‖γ‖ := by
      intro γ hγ
      have h1 := hβ'long (corootVec γ) ⟨γ, hγ, rfl⟩
      rw [hnorm_coroot γ hγ, hnorm_coroot β_s hβsΦ] at h1
      have hγp : 0 < ‖γ‖ := norm_pos_iff.mpr (R.ne_zero hγ)
      have hβp : 0 < ‖β_s‖ := norm_pos_iff.mpr (R.ne_zero hβsΦ)
      have h2 := (div_le_div_iff₀ hγp hβp).mp h1
      linarith
    have hβs_max : ∀ γ ∈ R.Φ, (∀ δ ∈ R.Φ, ‖γ‖ ≤ ‖δ‖) → R.rootOrder Δ γ β_s := by
      intro γ hγ hγshort
      -- `‖γ‖ = ‖β_s‖`, so `corootVec β_s - corootVec γ = (2 / ‖β_s‖²) • (β_s - γ)`!
      have hnorm_eq : ‖γ‖ = ‖β_s‖ := le_antisymm (hγshort β_s hβsΦ) (hβs_short γ hγ)
      have hsq_eq : ⟪γ, γ⟫ = ⟪β_s, β_s⟫ := by
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnorm_eq]
      -- From `corootVec γ ≺_{Δ^∨} corootVec β_s`, `corootVec β_s - corootVec γ = ∑ m_α • corootVec α` (`m_α : ℕ`).
      have hord_dual : corootVec β_s - corootVec γ ∈ AddSubmonoid.closure (corootVec '' Δ) :=
        (R.dual.rootOrder_iff hΔdual).mp (hβ'max (corootVec γ) ⟨γ, hγ, rfl⟩)
      have hex_m : ∃ m : Δ → ℕ, corootVec β_s - corootVec γ = ∑ α : Δ, (m α : ℝ) • corootVec α.1 := by
        refine AddSubmonoid.closure_induction
          (fun y hy => by
            rcases hy with ⟨α, hαΔ, rfl⟩
            refine ⟨fun x => if x = ⟨α, hαΔ⟩ then 1 else 0, ?_⟩
            rw [Finset.sum_eq_single ⟨α, hαΔ⟩]
            · simp
            · intro x _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h)
          ⟨fun _ => 0, by simp⟩
          (fun _ _ _ _ ⟨m₁, h1⟩ ⟨m₂, h2⟩ => ⟨fun α => m₁ α + m₂ α, by
            rw [h1, h2, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun α _ => by push_cast; rw [add_smul]⟩) hord_dual
      obtain ⟨m, hm⟩ := hex_m
      -- Multiply by `⟪β_s, β_s⟫ / 2`: `β_s - γ = ∑ α, (m α * ⟪β_s, β_s⟫ / ⟪α, α⟫) • α`!
      have hβs_pos : 0 < ⟪β_s, β_s⟫ := real_inner_self_pos.mpr (R.ne_zero hβsΦ)
      have hsub_real : β_s - γ = ∑ α : Δ, ((m α : ℝ) * (⟪β_s, β_s⟫ / ⟪α.1, α.1⟫)) • α.1 := by
        have h1 : (⟪β_s, β_s⟫ / 2) • (corootVec β_s - corootVec γ) = β_s - γ := by
          rw [corootVec, corootVec, hsq_eq, ← smul_sub, smul_smul]
          have : ⟪β_s, β_s⟫ / 2 * (2 / ⟪β_s, β_s⟫) = 1 := by field_simp [hβs_pos.ne']
          rw [this, one_smul]
        rw [← h1, hm, Finset.smul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [corootVec, smul_smul, smul_smul]
        congr 1
        have hαp : ⟪α.1, α.1⟫ ≠ 0 := (real_inner_self_pos.mpr (R.ne_zero (hΔ.1 α.2))).ne'
        field_simp [hαp]
      -- Meanwhile `β_s - γ = ∑ (k₁ α - k₂ α) • α` with `k₁ α - k₂ α ∈ ℤ`!
      obtain ⟨k₁, hk₁, _⟩ := hΔ.coords_int_of_mem R hβsΦ
      obtain ⟨k₂, hk₂, _⟩ := hΔ.coords_int_of_mem R hγ
      have hsub_int : β_s - γ = ∑ α : Δ, ((k₁ α - k₂ α : ℤ) : ℝ) • α.1 := by
        rw [hk₁, hk₂, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ => by push_cast; rw [sub_smul]
      -- Compare coordinates in `hΔ.toBasis`!
      have hnonneg : ∀ α : Δ, 0 ≤ k₁ α - k₂ α := by
        intro α
        have heval : ∀ f : Δ → ℝ,
            (IsBase.toBasis R hΔ).coord α (∑ δ : Δ, f δ • δ.1) = f α := by
          intro f
          rw [map_sum]
          rw [Finset.sum_eq_single α]
          · rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, ← IsBase.toBasis_apply R hΔ α,
              Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
          · intro δ _ hne
            rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, ← IsBase.toBasis_apply R hΔ δ,
              Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm, mul_zero]
          · intro h; exact absurd (Finset.mem_univ α) h
        have hco : ((k₁ α - k₂ α : ℤ) : ℝ) = (m α : ℝ) * (⟪β_s, β_s⟫ / ⟪α.1, α.1⟫) := by
          rw [← heval (fun δ => ((k₁ δ - k₂ δ : ℤ) : ℝ)), ← hsub_int, hsub_real, heval]
        have hposR : 0 ≤ ((k₁ α - k₂ α : ℤ) : ℝ) := by
          rw [hco]
          exact mul_nonneg (Nat.cast_nonneg _)
            (div_nonneg hβs_pos.le (real_inner_self_pos.mpr (R.ne_zero (hΔ.1 α.2))).le)
        exact_mod_cast hposR
      rw [R.rootOrder_iff hΔ, hsub_int]
      refine sum_mem fun α _ => ?_
      rw [Int.cast_smul_eq_zsmul, ← Int.toNat_of_nonneg (hnonneg α), natCast_zsmul]
      exact nsmul_mem (AddSubmonoid.subset_closure α.2) _
    refine ⟨β_s, ⟨hβsΦ, hβs_short, hβs_max⟩, fun γ ⟨hγΦ, hγshort, hγmax⟩ => ?_⟩
    exact R.rootOrder_antisymm hΔ (hβs_max γ hγΦ hγshort) (hγmax β_s hβsΦ hβs_short)
  exact ⟨hdual_irr, hsingle, htwo, hshort⟩

/-! ## Exercises 10.12, 10.13, 10.14 (p. 55): Chamber stabilizers, reflections in `W`, and closed chamber -/

/-- **Exercise 10.12** (Humphreys §10, p. 55):
If `λ ∈ C(Δ)` and `σ ∈ W` satisfies `σ λ = λ`, then `σ = 1`. -/
theorem exercise_10_12 {Δ : Set E} (hΔ : R.IsBase Δ) {lam : E}
    (hlam : lam ∈ R.fundamentalWeylChamber Δ) {σ : R.weylGroup} (hfix : σ.1 lam = lam) :
    σ = 1 := by
  have hcl : lam ∈ R.closedFundamentalWeylChamber Δ := fun α hα => le_of_lt (hlam α hα)
  have hmem := (R.lemma_10_3B hΔ hcl hcl hfix).1
  have hemp : {s : R.weylGroup | ∃ (α : E) (hα : α ∈ Δ), s.1 lam = lam ∧
      s = ⟨reflectionEquiv α, R.reflectionEquiv_mem_weylGroup (hΔ.1 hα)⟩} = ∅ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨α, hα, hsfix, rfl⟩
    have h1 : reflection α lam = lam := hsfix
    rw [reflection_apply, sub_eq_self, smul_eq_zero] at h1
    rcases h1 with hbr | hα0
    · have h0 := (cartanBracket_eq_zero_iff (R.ne_zero (hΔ.1 hα))).mp hbr
      linarith [hlam α hα]
    · exact R.ne_zero (hΔ.1 hα) hα0
  rw [hemp, Subgroup.closure_empty, Subgroup.mem_bot] at hmem
  exact hmem

/-- **Exercise 10.13** (Humphreys §10, p. 55):
The only reflections in `W` are those of the form `σ_α` (`α ∈ Φ`).
(Stated in the strong form: any nontrivial `σ ∈ W` fixing a hyperplane `H` pointwise equals
`reflectionEquiv α` for some `α ∈ Φ`; in particular any `σ ∈ W` of the form `reflectionEquiv v`
for `v ≠ 0` equals `reflectionEquiv α` for some `α ∈ Φ`.) -/
theorem exercise_10_13 :
    (∀ (σ : R.weylGroup) (H : Submodule ℝ E),
      IsHyperplane H → σ ≠ 1 → (∀ x ∈ H, σ.1 x = x) →
      ∃ α ∈ R.Φ, σ.1 = reflectionEquiv α) ∧
    (∀ (σ : R.weylGroup) (v : E), v ≠ 0 → σ.1 = reflectionEquiv v →
      ∃ α ∈ R.Φ, σ.1 = reflectionEquiv α) := by
  classical
  have hstrong : ∀ (σ : R.weylGroup) (H : Submodule ℝ E),
      IsHyperplane H → σ ≠ 1 → (∀ x ∈ H, σ.1 x = x) →
      ∃ α ∈ R.Φ, σ.1 = reflectionEquiv α := by
    intro σ H hH hσne hfix
    -- Suppose `H` is not contained in any `P_α` (`α ∈ Φ`): then `H` contains a regular vector `γ`!
    have hex_le : ∃ α ∈ R.Φ, H ≤ reflectingHyperplane α := by
      by_contra hnot
      push Not at hnot
      let T : Finset (Submodule ℝ E) := R.finite.toFinset.image reflectingHyperplane
      have hT : ∀ U ∈ T, ¬ H ≤ U := by
        intro U hU
        rcases Finset.mem_image.mp hU with ⟨α, hα, rfl⟩
        exact hnot α (R.finite.mem_toFinset.mp hα)
      obtain ⟨γ, hγH, hγnot⟩ := exists_mem_subspace_not_mem_finset H T hT
      have hγreg : R.IsRegular γ := by
        intro α hα
        have hn : γ ∉ reflectingHyperplane α :=
          hγnot (reflectingHyperplane α) (Finset.mem_image.mpr ⟨α, R.finite.mem_toFinset.mpr hα, rfl⟩)
        rwa [mem_reflectingHyperplane_iff] at hn
      obtain ⟨Δ, hΔ⟩ := R.theorem_10_1
      obtain ⟨τ, hτγ, _⟩ := (R.theorem_10_3 hΔ).1 γ hγreg
      have hconj_fix : (τ * σ * τ⁻¹).1 (τ.1 γ) = τ.1 γ := by
        change τ.1 (σ.1 (τ.1.symm (τ.1 γ))) = τ.1 γ
        rw [τ.1.symm_apply_apply, hfix γ hγH]
      have hconj1 : τ * σ * τ⁻¹ = 1 := R.exercise_10_12 hΔ hτγ hconj_fix
      have hσ1 : σ = 1 := by
        have := congrArg (fun g => τ⁻¹ * g * τ) hconj1
        simpa [mul_assoc] using this
      exact hσne hσ1
    obtain ⟨α, hα, hHle⟩ := hex_le
    have hdimH : Module.finrank ℝ H + 1 = Module.finrank ℝ E := finrank_of_isHyperplane hH
    have hdimP : Module.finrank ℝ (reflectingHyperplane α) + 1 = Module.finrank ℝ E :=
      finrank_reflectingHyperplane (R.ne_zero hα)
    have hHeq : H = reflectingHyperplane α :=
      Submodule.eq_of_le_of_finrank_eq hHle (by omega)
    -- Now `σ.1` fixes `P_α` pointwise and is orthogonal; so `σ.1` preserves `(P_α)ᗮ = ℝα`!
    have hσα_orth : ∀ x ∈ reflectingHyperplane α, ⟪σ.1 α, x⟫ = 0 := by
      intro x hx
      rw [← hfix x (hHeq.symm ▸ hx), R.weylGroup_inner σ.2, real_inner_comm]
      exact mem_reflectingHyperplane_iff.mp hx
    have hσα_span : σ.1 α ∈ Submodule.span ℝ ({α} : Set E) := by
      have hP : reflectingHyperplane α = (Submodule.span ℝ ({α} : Set E))ᗮ := by
        ext x
        simp only [mem_reflectingHyperplane_iff, Submodule.mem_orthogonal_singleton_iff_inner_left]
      have hmem : σ.1 α ∈ (Submodule.span ℝ ({α} : Set E))ᗮᗮ := by
        rw [← hP, Submodule.mem_orthogonal]
        intro x hx; rw [real_inner_comm]; exact hσα_orth x hx
      rwa [Submodule.orthogonal_orthogonal] at hmem
    rcases Submodule.mem_span_singleton.mp hσα_span with ⟨c, hc⟩
    -- Since `σ` preserves norm and `α ≠ 0`, `c = 1` or `c = -1`.
    have hcsq : c ^ 2 = 1 := by
      have h1 : ⟪σ.1 α, σ.1 α⟫ = ⟪α, α⟫ := R.weylGroup_inner σ.2 α α
      rw [← hc, real_inner_smul_left, real_inner_smul_right] at h1
      have hαp : ⟪α, α⟫ ≠ 0 := (real_inner_self_pos.mpr (R.ne_zero hα)).ne'
      have h2 : (c ^ 2 - 1) * ⟪α, α⟫ = 0 := by linarith
      have h3 : c ^ 2 - 1 = 0 := (mul_eq_zero.mp h2).resolve_right hαp
      linarith
    have hc_cases : c = 1 ∨ c = -1 := sq_eq_one_iff.mp hcsq
    rcases hc_cases with rfl | rfl
    · -- `c = 1` forces `σ = 1` on `E = P_α ⊕ ℝα`, contradiction!
      exfalso
      apply hσne
      apply Subtype.ext; apply LinearEquiv.ext; intro x
      have hx : x = (x - (⟪x, α⟫ / ⟪α, α⟫) • α) + (⟪x, α⟫ / ⟪α, α⟫) • α := by abel
      have hxP : x - (⟪x, α⟫ / ⟪α, α⟫) • α ∈ reflectingHyperplane α := by
        rw [mem_reflectingHyperplane_iff, inner_sub_left, real_inner_smul_left]
        have hαp : ⟪α, α⟫ ≠ 0 := (real_inner_self_pos.mpr (R.ne_zero hα)).ne'
        field_simp [hαp]; ring
      conv_lhs => rw [hx]
      rw [map_add, map_smul, hfix _ (hHeq.symm ▸ hxP), ← hc, one_smul]
      exact hx.symm
    · -- `c = -1`, so `σ.1 α = -α` and `σ.1` fixes `P_α` pointwise → `σ.1 = reflectionEquiv α`!
      refine ⟨α, hα, ?_⟩
      apply LinearEquiv.ext; intro x
      have hx : x = (x - (⟪x, α⟫ / ⟪α, α⟫) • α) + (⟪x, α⟫ / ⟪α, α⟫) • α := by abel
      have hxP : x - (⟪x, α⟫ / ⟪α, α⟫) • α ∈ reflectingHyperplane α := by
        rw [mem_reflectingHyperplane_iff, inner_sub_left, real_inner_smul_left]
        have hαp : ⟪α, α⟫ ≠ 0 := (real_inner_self_pos.mpr (R.ne_zero hα)).ne'
        field_simp [hαp]; ring
      conv_lhs => rw [hx]
      rw [map_add, map_smul, hfix _ (hHeq.symm ▸ hxP), ← hc, neg_one_smul, smul_neg,
        reflectionEquiv_apply, reflection_apply, cartanBracket]
      module
  refine ⟨hstrong, fun σ v hv hσv => hstrong σ (reflectingHyperplane v)
    (isHyperplane_reflectingHyperplane hv) ?_ ?_⟩
  · intro h1
    have hv1 : σ.1 v = v := by rw [h1]; rfl
    rw [hσv, reflectionEquiv_apply, reflection_self hv] at hv1
    have : (2 : ℝ) • v = 0 := by
      have := congrArg (fun x => x + v) hv1
      rw [neg_add_cancel, show v + v = (2 : ℝ) • v by module] at this
      exact this.symm
    exact hv ((smul_eq_zero.mp this).resolve_left two_ne_zero)
  · intro x hx
    rw [hσv, reflectionEquiv_apply]
    exact reflection_of_mem_reflectingHyperplane hx

/-- **Exercise 10.14** (Humphreys §10, p. 55):
Every point `x ∈ E` is `W`-conjugate to a point in `\overline{C(Δ)}`. -/
theorem exercise_10_14 {Δ : Set E} (hΔ : R.IsBase Δ) (x : E) :
    ∃ σ : R.weylGroup, σ.1 x ∈ R.closedFundamentalWeylChamber Δ := by
  have : Finite R.Φ := R.finite.to_subtype
  obtain ⟨w, hw⟩ := RootPairing.exists_mem_dominantChamber R.toRootPairing (R.toMathlibBase hΔ) x
  refine ⟨R.weylGroupEquivMathlib.symm w, ?_⟩
  rw [← R.toMathlibBase_dominantChamber hΔ]
  have heq : (R.weylGroupEquivMathlib.symm w).1 x = w • x := by
    rw [← R.weylGroupEquivMathlib_smul, MulEquiv.apply_symm_apply]
  rw [heq]
  exact hw

end HumphreysRootSystem

end HumphreysCh3
