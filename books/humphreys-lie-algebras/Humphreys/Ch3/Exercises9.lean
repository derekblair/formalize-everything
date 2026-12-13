/-
Copyright (c) 2026 Formalize-Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Humphreys.Ch3.Axiomatics9
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.IntegralDomain

/-!
# Humphreys, Chapter III, §9 Exercises (`Ex. 9.1` – `Ex. 9.11`, pp. 45–47)

Formalization of all 11 exercises of §9 from J. E. Humphreys, *Introduction to Lie Algebras
and Representation Theory* (GTM 9, 1972; 3rd printing, revised, 1980), pp. 45–47:

* `exercise_9_1`: `σ_α`-invariant subspace `E' ≤ E` satisfies `α ∈ E'` or `E' ≤ P_α`.
* `exercise_9_2`: Dual root system `Φ^∨`, canonical Weyl group isomorphism, `⟨α^∨, β^∨⟩ = ⟨β, α⟩`,
  and explicit self-duality isomorphisms for `A₁`, `A₂`, `B₂`, `G₂`.
* `exercise_9_3`: Order of `σ_α σ_β ∈ W` is `2, 3, 4, 6` across Table 1 angles.
* `exercise_9_4`: Weyl groups of `A₁ × A₁`, `A₂`, `B₂`, `G₂` are dihedral of orders `4, 6, 8, 12`;
  every rank-2 root system has Weyl group isomorphic to one of `DihedralGroup 2, 3, 4, 6`.
* `exercise_9_5`: Examples in `B₂` (`(α, β) = 0`) and `G₂` (`(α, β) < 0`) with `α - β ∈ Φ`.
* `exercise_9_6`: `W ◁ Aut Φ`.
* `exercise_9_7`: Subsystems `E' ∩ Φ`, `(ℤα + ℤβ) ∩ Φ`, `B₂` counterexample showing they need
  not coincide, and general closed symmetric nonempty subsets `Φ' ⊆ Φ`.
* `exercise_9_8`: Complete root-string computation for all nonproportional pairs in `G₂`
  verifying `r - q = ⟨β, α⟩`.
* `exercise_9_9`: Non-reduced `(R1), (R3), (R4)` sets: only multiples `±(1/2)α, ±α, ±2α` occur,
  `{α ∈ Φ | 2α ∉ Φ}` is a reduced root system, and Figure 2 (`BC₂`) example.
* `exercise_9_10`: Root-string symmetry identity `q(r + 1)/(β, β) = q'(r' + 1)/(α, α)`.
* `exercise_9_11`: Roots of fixed squared length `c > 0` form a root system in their span, plus
  exact classification of fixed-length subsystems occurring in Figure 1 (`A₁ × A₁`, `A₂`, `B₂`, `G₂`).
-/

open scoped RealInnerProductSpace BigOperators
open Set Function Submodule Module

noncomputable section

namespace HumphreysCh3

/-! ## Helper: Subspace root systems -/

section SubspaceHelper

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma inner_subtype (E' : Submodule ℝ E) (x y : E') : ⟪x, y⟫ = ⟪(x : E), (y : E)⟫ := rfl

lemma cartanBracket_subtype (E' : Submodule ℝ E) (x y : E') :
    cartanBracket x y = cartanBracket (x : E) (y : E) := rfl

lemma coe_reflection_subtype (E' : Submodule ℝ E) (α β : E') :
    ((reflection α β : E') : E) = reflection (α : E) (β : E) := by
  simp [reflection_apply, cartanBracket_subtype]

/-- Construct a `HumphreysRootSystem` on a subspace `E' : Submodule ℝ E` from a subset
`Φ' ⊆ R.Φ` spanning `E'` and closed under reflections `σ_α` (`α ∈ Φ'`). -/
def mkSubspaceRootSystem (R : HumphreysRootSystem E) (Φ' : Set E)
    (hsub : Φ' ⊆ R.Φ) (E' : Submodule ℝ E) (hspan : Submodule.span ℝ Φ' = E')
    (hrefl : ∀ α ∈ Φ', ∀ β ∈ Φ', reflection α β ∈ Φ') :
    HumphreysRootSystem E' where
  Φ := (E'.subtype) ⁻¹' Φ'
  finite := R.finite.subset hsub |>.preimage Subtype.coe_injective.injOn
  span_eq_top := by
    rw [eq_top_iff]
    intro x _
    have hx : (x : E) ∈ Submodule.span ℝ Φ' := hspan.symm ▸ x.2
    have hmap : (Submodule.span ℝ ((E'.subtype) ⁻¹' Φ')).map E'.subtype = Submodule.span ℝ Φ' := by
      rw [Submodule.map_span]
      congr 1
      ext y
      simp only [Set.mem_image, Set.mem_preimage, Submodule.coe_subtype]
      constructor
      · rintro ⟨z, hz, rfl⟩; exact hz
      · intro hy
        have hyE' : y ∈ E' := hspan ▸ Submodule.subset_span hy
        exact ⟨⟨y, hyE'⟩, hy, rfl⟩
    rw [← hmap] at hx
    rcases Submodule.mem_map.mp hx with ⟨y, hy, hyx⟩
    have : y = x := Subtype.ext hyx
    rwa [← this]
  zero_notMem := fun h0 => R.zero_notMem (hsub h0)
  reduced := fun α hα c hc => R.reduced (α : E) (hsub hα) c (hsub hc)
  reflection_mapsTo := fun α hα β hβ => by
    change ((reflection α β : E') : E) ∈ Φ'
    rw [coe_reflection_subtype]
    exact hrefl α.1 hα β.1 hβ
  pairing_int := fun α hα β hβ => by
    rw [cartanBracket_subtype]
    exact R.pairing_int α.1 (hsub hα) β.1 (hsub hβ)

end SubspaceHelper

/-! ## Exercise 9.1 (p. 45) -/

/-- **Exercise 9.1** (Humphreys §9, p. 45):
Let `E'` be a subspace of `E`. If a reflection `σ_α` leaves `E'` invariant, then either
`α ∈ E'` or `E' ≤ P_α`. -/
theorem exercise_9_1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α : E) (E' : Submodule ℝ E) (hinv : ∀ x ∈ E', reflection α x ∈ E') :
    α ∈ E' ∨ E' ≤ reflectingHyperplane α := by
  by_cases hle : E' ≤ reflectingHyperplane α
  · exact Or.inr hle
  · left
    rw [SetLike.not_le_iff_exists] at hle
    rcases hle with ⟨x, hxE', hxnotP⟩
    rw [mem_reflectingHyperplane_iff] at hxnotP
    have hα0 : α ≠ 0 := by
      intro h0; subst h0; simp at hxnotP
    have hbr : cartanBracket x α ≠ 0 := mt (cartanBracket_eq_zero_iff hα0).mp hxnotP
    have hsub : x - reflection α x ∈ E' := E'.sub_mem hxE' (hinv x hxE')
    have hsmul : x - reflection α x = cartanBracket x α • α := by
      simp [reflection_apply]
    rw [hsmul] at hsub
    have hmem := E'.smul_mem (cartanBracket x α)⁻¹ hsub
    rwa [smul_smul, inv_mul_cancel₀ hbr, one_smul] at hmem

/-! ## Exercise 9.2 (p. 46) -/

/-- Similarity isomorphism helper: a linear equiv `ϕ` satisfying `⟪ϕ x, ϕ y⟫ = c * ⟪x, y⟫`
for some `c > 0` preserves all Cartan brackets. -/
private def mkSimilarityIso {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (R₁ : HumphreysRootSystem E₁) (R₂ : HumphreysRootSystem E₂)
    (ϕ : E₁ ≃ₗ[ℝ] E₂) (c : ℝ) (hc : c ≠ 0)
    (hinner : ∀ x y : E₁, ⟪ϕ x, ϕ y⟫ = c * ⟪x, y⟫)
    (himg : (ϕ : E₁ → E₂) '' R₁.Φ = R₂.Φ) :
    RootSystemIso R₁ R₂ where
  toLinearEquiv := ϕ
  image_roots := himg
  map_cartanBracket α _ β _ := by
    simp only [cartanBracket, hinner]
    rw [mul_left_comm 2 c, mul_div_mul_left _ _ hc]

/-- **Exercise 9.2** (Humphreys §9, p. 46):
1. `Φ^∨` is a root system in `E` whose Weyl group is naturally isomorphic to `W`;
2. `⟨α^∨, β^∨⟩ = ⟨β, α⟩` for all `α, β ∈ Φ`;
3. For `A₁`, `A₂`, `B₂`, `G₂`, the dual `Φ^∨` is explicitly isomorphic to `Φ`. -/
theorem exercise_9_2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : HumphreysRootSystem E) :
    (Nonempty (R.dual.weylGroup ≃* R.weylGroup) ∧ R.dual.weylGroup = R.weylGroup) ∧
    (∀ α ∈ R.Φ, ∀ β ∈ R.Φ, cartanBracket (corootVec α) (corootVec β) = cartanBracket β α) ∧
    Nonempty (RootSystemIso rootSystemA1 rootSystemA1.dual) ∧
    Nonempty (RootSystemIso rootSystemA2 rootSystemA2.dual) ∧
    Nonempty (RootSystemIso rootSystemB2 rootSystemB2.dual) ∧
    Nonempty (RootSystemIso rootSystemG2 rootSystemG2.dual) := by
  refine ⟨⟨⟨MulEquiv.subgroupCongr R.dual_weylGroup⟩, R.dual_weylGroup⟩,
    fun α hα β hβ => cartanBracket_corootVec (R.ne_zero hα) (R.ne_zero hβ), ?_, ?_, ?_, ?_⟩
  · -- `A₁ ≃ A₁^∨`: scaling by `2`
    let ϕ : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
      LinearEquiv.smulOfNeZero ℝ _ (2 : ℝ) two_ne_zero
    refine ⟨mkSimilarityIso rootSystemA1 rootSystemA1.dual ϕ 4 (by norm_num)
      (fun x y => by simp [ϕ, real_inner_smul_left, real_inner_smul_right]; ring) ?_⟩
    ext v
    simp only [HumphreysRootSystem.dual, Set.mem_image, rootSystemA1, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl | rfl, rfl⟩
      · refine ⟨vec1 1, Or.inl rfl, ?_⟩
        simp only [corootVec, inner_vec1, ϕ, LinearEquiv.smulOfNeZero_apply]; norm_num
      · refine ⟨vec1 (-1), Or.inr rfl, ?_⟩
        simp only [corootVec, inner_vec1, ϕ, LinearEquiv.smulOfNeZero_apply]; norm_num
    · rintro ⟨x, rfl | rfl, rfl⟩
      · refine ⟨vec1 1, Or.inl rfl, ?_⟩
        simp only [corootVec, inner_vec1, ϕ, LinearEquiv.smulOfNeZero_apply]; norm_num
      · refine ⟨vec1 (-1), Or.inr rfl, ?_⟩
        simp only [corootVec, inner_vec1, ϕ, LinearEquiv.smulOfNeZero_apply]; norm_num
  · -- `A₂ ≃ A₂^∨`: all roots have norm² = 1, so scaling by `2` maps `A₂` onto `A₂^∨`
    let ϕ : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearEquiv.smulOfNeZero ℝ _ (2 : ℝ) two_ne_zero
    have ha2_norm : ∀ p ∈ a2Coords, p.1 * p.1 + 3 * p.2 * p.2 = 4 := by decide
    have hcor : ∀ p ∈ a2Coords, corootVec (g2Vec p.1 p.2) = (2 : ℝ) • g2Vec p.1 p.2 := by
      intro p hp
      rw [corootVec, inner_g2Vec, ha2_norm p hp]; norm_num
    refine ⟨mkSimilarityIso rootSystemA2 rootSystemA2.dual ϕ 4 (by norm_num)
      (fun x y => by simp [ϕ, real_inner_smul_left, real_inner_smul_right]; ring) ?_⟩
    ext v
    simp only [HumphreysRootSystem.dual, rootSystemA2, mkG2LatRootSystem, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨g2Vec p.1 p.2, ⟨p, hp, rfl⟩, by rw [LinearEquiv.smulOfNeZero_apply]; exact hcor p hp⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨g2Vec p.1 p.2, ⟨p, hp, rfl⟩, by rw [LinearEquiv.smulOfNeZero_apply]; exact (hcor p hp).symm⟩
  · -- `B₂ ≃ B₂^∨`: `ϕ(x, y) = (x + y, x - y)` satisfies `⟪ϕ u, ϕ v⟫ = 2 ⟪u, v⟫`
    let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun u => vec2 (u 0 + u 1) (u 0 - u 1)
        map_add' := fun u v => vec2_ext (by simp; ring) (by simp; ring)
        map_smul' := fun r u => vec2_ext (by simp; ring) (by simp; ring) }
    let g : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun u => vec2 ((u 0 + u 1) / 2) ((u 0 - u 1) / 2)
        map_add' := fun u v => vec2_ext (by simp; ring) (by simp; ring)
        map_smul' := fun r u => vec2_ext (by simp; ring) (by simp; ring) }
    let ϕ : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearEquiv.ofLinearMap f g
        (by ext u i; fin_cases i <;> simp [f, g] <;> ring)
        (by ext u i; fin_cases i <;> simp [f, g] <;> ring)
    have hinner : ∀ u v, ⟪ϕ u, ϕ v⟫ = 2 * ⟪u, v⟫ := fun u v => by
      change ⟪vec2 (u 0 + u 1) (u 0 - u 1), vec2 (v 0 + v 1) (v 0 - v 1)⟫ = 2 * ⟪u, v⟫
      rw [inner_vec2, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]; ring
    -- Check `ϕ` maps `b2Coords` bijectively onto `corootVec '' b2Coords`:
    have hb2_img : ∀ p ∈ b2Coords, ∃ q ∈ b2Coords,
        ϕ (vec2 p.1 p.2) = corootVec (vec2 q.1 q.2) := by
      intro p hp
      have hmap : ∀ u ∈ b2Coords, ∃ v ∈ b2Coords,
            (u.1 + u.2) * (v.1 * v.1 + v.2 * v.2) = 2 * v.1 ∧
            (u.1 - u.2) * (v.1 * v.1 + v.2 * v.2) = 2 * v.2 ∧
            v.1 * v.1 + v.2 * v.2 ≠ 0 := by decide
      rcases hmap p hp with ⟨q, hq, h1, h2, hnz⟩
      refine ⟨q, hq, ?_⟩
      change vec2 ((p.1 : ℝ) + (p.2 : ℝ)) ((p.1 : ℝ) - (p.2 : ℝ)) = corootVec (vec2 (q.1 : ℝ) (q.2 : ℝ))
      rw [corootVec, inner_vec2, vec2_smul]
      have hnzR : (q.1 : ℝ) * (q.1 : ℝ) + (q.2 : ℝ) * (q.2 : ℝ) ≠ 0 := by exact_mod_cast hnz
      have h1R : ((p.1 : ℝ) + (p.2 : ℝ)) * ((q.1 : ℝ) * (q.1 : ℝ) + (q.2 : ℝ) * (q.2 : ℝ)) = 2 * (q.1 : ℝ) := by
        exact_mod_cast h1
      have h2R : ((p.1 : ℝ) - (p.2 : ℝ)) * ((q.1 : ℝ) * (q.1 : ℝ) + (q.2 : ℝ) * (q.2 : ℝ)) = 2 * (q.2 : ℝ) := by
        exact_mod_cast h2
      apply vec2_ext
      · change (p.1 : ℝ) + (p.2 : ℝ) = 2 / ((q.1 : ℝ) * (q.1 : ℝ) + (q.2 : ℝ) * (q.2 : ℝ)) * (q.1 : ℝ)
        rw [div_mul_eq_mul_div, eq_div_iff hnzR]; exact h1R
      · change (p.1 : ℝ) - (p.2 : ℝ) = 2 / ((q.1 : ℝ) * (q.1 : ℝ) + (q.2 : ℝ) * (q.2 : ℝ)) * (q.2 : ℝ)
        rw [div_mul_eq_mul_div, eq_div_iff hnzR]; exact h2R
    have hb2_pre : ∀ q ∈ b2Coords, ∃ p ∈ b2Coords,
        ϕ (vec2 p.1 p.2) = corootVec (vec2 q.1 q.2) := by
      intro q hq
      have hmap : ∀ v ∈ b2Coords, ∃ u ∈ b2Coords,
            (u.1 + u.2) * (v.1 * v.1 + v.2 * v.2) = 2 * v.1 ∧
            (u.1 - u.2) * (v.1 * v.1 + v.2 * v.2) = 2 * v.2 ∧
            v.1 * v.1 + v.2 * v.2 ≠ 0 := by decide
      rcases hmap q hq with ⟨p, hp, h1, h2, hnz⟩
      refine ⟨p, hp, ?_⟩
      change vec2 ((p.1 : ℝ) + (p.2 : ℝ)) ((p.1 : ℝ) - (p.2 : ℝ)) = corootVec (vec2 (q.1 : ℝ) (q.2 : ℝ))
      rw [corootVec, inner_vec2, vec2_smul]
      have hnzR : (q.1 : ℝ) * (q.1 : ℝ) + (q.2 : ℝ) * (q.2 : ℝ) ≠ 0 := by exact_mod_cast hnz
      have h1R : ((p.1 : ℝ) + (p.2 : ℝ)) * ((q.1 : ℝ) * (q.1 : ℝ) + (q.2 : ℝ) * (q.2 : ℝ)) = 2 * (q.1 : ℝ) := by
        exact_mod_cast h1
      have h2R : ((p.1 : ℝ) - (p.2 : ℝ)) * ((q.1 : ℝ) * (q.1 : ℝ) + (q.2 : ℝ) * (q.2 : ℝ)) = 2 * (q.2 : ℝ) := by
        exact_mod_cast h2
      apply vec2_ext
      · change (p.1 : ℝ) + (p.2 : ℝ) = 2 / ((q.1 : ℝ) * (q.1 : ℝ) + (q.2 : ℝ) * (q.2 : ℝ)) * (q.1 : ℝ)
        rw [div_mul_eq_mul_div, eq_div_iff hnzR]; exact h1R
      · change (p.1 : ℝ) - (p.2 : ℝ) = 2 / ((q.1 : ℝ) * (q.1 : ℝ) + (q.2 : ℝ) * (q.2 : ℝ)) * (q.2 : ℝ)
        rw [div_mul_eq_mul_div, eq_div_iff hnzR]; exact h2R
    refine ⟨mkSimilarityIso rootSystemB2 rootSystemB2.dual ϕ 2 two_ne_zero hinner ?_⟩
    ext v
    simp only [HumphreysRootSystem.dual, rootSystemB2, mkInt2RootSystem, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      rcases hb2_img p hp with ⟨q, hq, hEq⟩
      exact ⟨vec2 q.1 q.2, ⟨q, hq, rfl⟩, hEq.symm⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      rcases hb2_pre q hq with ⟨p, hp, hEq⟩
      exact ⟨vec2 p.1 p.2, ⟨p, hp, rfl⟩, hEq⟩
  · -- `G₂ ≃ G₂^∨`: `ϕ(x, y) = (x - y / √3, x / √3 + y)` satisfies `⟪ϕ u, ϕ v⟫ = (4/3) ⟪u, v⟫`
    have hs : Real.sqrt 3 ≠ 0 := by positivity
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    let c := (Real.sqrt 3)⁻¹
    have hc2 : c * c = 1 / 3 := by
      dsimp only [c]; rw [← mul_inv, hsq]; norm_num
    let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun u => vec2 (u 0 - c * u 1) (c * u 0 + u 1)
        map_add' := fun u v => vec2_ext (by simp; ring) (by simp; ring)
        map_smul' := fun r u => vec2_ext (by simp; ring) (by simp; ring) }
    let g : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun u => vec2 ((3 / 4) * (u 0 + c * u 1)) ((3 / 4) * (-c * u 0 + u 1))
        map_add' := fun u v => vec2_ext (by simp; ring) (by simp; ring)
        map_smul' := fun r u => vec2_ext (by simp; ring) (by simp; ring) }
    let ϕ : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearEquiv.ofLinearMap f g
        (by
          ext u i; fin_cases i
          · change (3 / 4) * (u 0 + c * u 1) - c * ((3 / 4) * (-c * u 0 + u 1)) = u 0
            calc (3 / 4) * (u 0 + c * u 1) - c * ((3 / 4) * (-c * u 0 + u 1))
                = (3 / 4) * (1 + c * c) * u 0 := by ring
              _ = u 0 := by rw [hc2]; ring
          · change c * ((3 / 4) * (u 0 + c * u 1)) + (3 / 4) * (-c * u 0 + u 1) = u 1
            calc c * ((3 / 4) * (u 0 + c * u 1)) + (3 / 4) * (-c * u 0 + u 1)
                = (3 / 4) * (1 + c * c) * u 1 := by ring
              _ = u 1 := by rw [hc2]; ring)
        (by
          ext u i; fin_cases i
          · change (3 / 4) * ((u 0 - c * u 1) + c * (c * u 0 + u 1)) = u 0
            calc (3 / 4) * ((u 0 - c * u 1) + c * (c * u 0 + u 1))
                = (3 / 4) * (1 + c * c) * u 0 := by ring
              _ = u 0 := by rw [hc2]; ring
          · change (3 / 4) * (-c * (u 0 - c * u 1) + (c * u 0 + u 1)) = u 1
            calc (3 / 4) * (-c * (u 0 - c * u 1) + (c * u 0 + u 1))
                = (3 / 4) * (1 + c * c) * u 1 := by ring
              _ = u 1 := by rw [hc2]; ring)
    have hinner : ∀ u v, ⟪ϕ u, ϕ v⟫ = (4 / 3) * ⟪u, v⟫ := fun u v => by
      change ⟪vec2 (u 0 - c * u 1) (c * u 0 + u 1), vec2 (v 0 - c * v 1) (c * v 0 + v 1)⟫ =
        (4 / 3) * ⟪u, v⟫
      rw [inner_vec2, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]
      calc (u 0 - c * u 1) * (v 0 - c * v 1) + (c * u 0 + u 1) * (c * v 0 + v 1)
          = (1 + c * c) * (v 0 * u 0 + v 1 * u 1) := by ring
        _ = (4 / 3) * (v 0 * u 0 + v 1 * u 1) := by rw [hc2]; ring
    -- `ϕ (g2Vec a b) = vec2 ((a - b)/2) ((a + 3b) √3 / 6)`
    -- Comparing with `corootVec (g2Vec p q) = (8 / (p² + 3q²)) • g2Vec p q`:
    -- equality holds iff `(a - b) * (p² + 3q²) = 8 * p` and `(a + 3b) * (p² + 3q²) = 24 * q`!
    have hϕ_eq : ∀ a b p q : ℤ, p * p + 3 * q * q ≠ 0 →
        (a - b) * (p * p + 3 * q * q) = 8 * p →
        (a + 3 * b) * (p * p + 3 * q * q) = 24 * q →
        ϕ (g2Vec a b) = corootVec (g2Vec p q) := by
      intro a b p q hnz h1 h2
      have hnzR : ((p * p + 3 * q * q : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hnz
      have h1R : ((a : ℝ) - (b : ℝ)) * ((p * p + 3 * q * q : ℤ) : ℝ) = 8 * (p : ℝ) := by
        exact_mod_cast h1
      have h2R : ((a : ℝ) + 3 * (b : ℝ)) * ((p * p + 3 * q * q : ℤ) : ℝ) = 24 * (q : ℝ) := by
        exact_mod_cast h2
      change vec2 ((a : ℝ) / 2 - c * ((b : ℝ) * Real.sqrt 3 / 2))
        (c * ((a : ℝ) / 2) + (b : ℝ) * Real.sqrt 3 / 2) = corootVec (g2Vec p q)
      rw [corootVec, inner_g2Vec, g2Vec, vec2_smul]
      apply vec2_ext
      · change (a : ℝ) / 2 - c * ((b : ℝ) * Real.sqrt 3 / 2) =
          2 / (((p * p + 3 * q * q : ℤ) : ℝ) / 4) * ((p : ℝ) / 2)
        have hcs : c * Real.sqrt 3 = 1 := inv_mul_cancel₀ hs
        have hL : (a : ℝ) / 2 - c * ((b : ℝ) * Real.sqrt 3 / 2) = ((a : ℝ) - (b : ℝ)) / 2 := by
          calc (a : ℝ) / 2 - c * ((b : ℝ) * Real.sqrt 3 / 2)
              = (a : ℝ) / 2 - (c * Real.sqrt 3) * (b : ℝ) / 2 := by ring
            _ = ((a : ℝ) - (b : ℝ)) / 2 := by rw [hcs]; ring
        rw [hL]
        field_simp [hnzR]; linarith
      · change c * ((a : ℝ) / 2) + (b : ℝ) * Real.sqrt 3 / 2 =
          2 / (((p * p + 3 * q * q : ℤ) : ℝ) / 4) * ((q : ℝ) * Real.sqrt 3 / 2)
        have hc_eq : c = Real.sqrt 3 / 3 := by
          dsimp only [c]; field_simp [hs]; rw [Real.sq_sqrt (by norm_num)]
        have hL : c * ((a : ℝ) / 2) + (b : ℝ) * Real.sqrt 3 / 2 =
            ((a : ℝ) + 3 * (b : ℝ)) * Real.sqrt 3 / 6 := by
          rw [hc_eq]; ring
        rw [hL]
        field_simp [hnzR]
        have hmul := congrArg (· * Real.sqrt 3) h2R
        linarith
    have hg2_img : ∀ u ∈ g2Coords, ∃ v ∈ g2Coords,
        v.1 * v.1 + 3 * v.2 * v.2 ≠ 0 ∧
        (u.1 - u.2) * (v.1 * v.1 + 3 * v.2 * v.2) = 8 * v.1 ∧
        (u.1 + 3 * u.2) * (v.1 * v.1 + 3 * v.2 * v.2) = 24 * v.2 := by decide
    have hg2_pre : ∀ v ∈ g2Coords, ∃ u ∈ g2Coords,
        v.1 * v.1 + 3 * v.2 * v.2 ≠ 0 ∧
        (u.1 - u.2) * (v.1 * v.1 + 3 * v.2 * v.2) = 8 * v.1 ∧
        (u.1 + 3 * u.2) * (v.1 * v.1 + 3 * v.2 * v.2) = 24 * v.2 := by decide
    refine ⟨mkSimilarityIso rootSystemG2 rootSystemG2.dual ϕ (4 / 3) (by norm_num) hinner ?_⟩
    ext w
    simp only [HumphreysRootSystem.dual, rootSystemG2, mkG2LatRootSystem, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      rcases hg2_img u hu with ⟨v, hv, hnz, h1, h2⟩
      exact ⟨g2Vec v.1 v.2, ⟨v, hv, rfl⟩, (hϕ_eq u.1 u.2 v.1 v.2 hnz h1 h2).symm⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      rcases hg2_pre v hv with ⟨u, hu, hnz, h1, h2⟩
      exact ⟨g2Vec u.1 u.2, ⟨u, hu, rfl⟩, hϕ_eq u.1 u.2 v.1 v.2 hnz h1 h2⟩

/-! ## Exercise 9.3 (p. 46) -/

/-- **Exercise 9.3** (Humphreys §9, p. 46):
In Table 1, for nonproportional roots `α, β ∈ Φ`, the order of `σ_α σ_β` in `W` is
`2, 3, 4, 6` when `⟨α, β⟩ ⟨β, α⟩ = 0, 1, 2, 3` (i.e., `θ = π/2`, `π/3 or 2π/3`, `π/4 or 3π/4`,
`π/6 or 5π/6`). -/
theorem exercise_9_3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : HumphreysRootSystem E) {α β : E}
    (hα : α ∈ R.Φ) (hβ : β ∈ R.Φ) (hne : β ≠ α) (hneg : β ≠ -α) :
    let g : R.weylGroup :=
      ⟨reflectionEquiv α, R.reflectionEquiv_mem_weylGroup hα⟩ *
      ⟨reflectionEquiv β, R.reflectionEquiv_mem_weylGroup hβ⟩
    (cartanBracket α β * cartanBracket β α = 0 → orderOf g = 2) ∧
    (cartanBracket α β * cartanBracket β α = 1 → orderOf g = 3) ∧
    (cartanBracket α β * cartanBracket β α = 2 → orderOf g = 4) ∧
    (cartanBracket α β * cartanBracket β α = 3 → orderOf g = 6) := by
  intro g
  set m : ℝ := cartanBracket α β
  set n : ℝ := cartanBracket β α
  have hα0 := R.ne_zero hα
  have hβ0 := R.ne_zero hβ
  have hnp : ∀ c : ℝ, β ≠ c • α := (R.nonproportional_iff hα hβ).mpr ⟨hne, hneg⟩
  -- Action of `g` on `α`, `β`, and `(span {α, β})ᗮ`:
  have hgα : g.1 α = (m * n - 1) • α - m • β := by
    change reflection α (reflection β α) = _
    rw [reflection_apply β α, map_sub, map_smul, reflection_self hα0, reflection_apply α β]
    module
  have hgβ : g.1 β = n • α - β := by
    change reflection α (reflection β β) = _
    rw [reflection_self hβ0, map_neg, reflection_apply α β]
    module
  have hg_orth : ∀ x ∈ (Submodule.span ℝ ({α, β} : Set E))ᗮ, g.1 x = x := by
    intro x hx
    have hxα : ⟪x, α⟫ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hx α (Submodule.subset_span (by simp)) |> fun h => by
        rwa [real_inner_comm]
    have hxβ : ⟪x, β⟫ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hx β (Submodule.subset_span (by simp)) |> fun h => by
        rwa [real_inner_comm]
    change reflection α (reflection β x) = x
    rw [reflection_of_mem_reflectingHyperplane (mem_reflectingHyperplane_iff.mpr hxβ),
      reflection_of_mem_reflectingHyperplane (mem_reflectingHyperplane_iff.mpr hxα)]
  -- Helper: to prove `g ^ k = 1`, it suffices to check `(g ^ k).1 α = α` and `(g ^ k).1 β = β`!
  have hpow_orth : ∀ k : ℕ, ∀ x ∈ (Submodule.span ℝ ({α, β} : Set E))ᗮ, (g ^ k).1 x = x := by
    intro k x hx
    induction k with
    | zero => rfl
    | succ d ih =>
      rw [pow_succ']
      change g.1 ((g ^ d).1 x) = x
      rw [ih, hg_orth x hx]
  have hpow_eq_one : ∀ k : ℕ, (g ^ k).1 α = α → (g ^ k).1 β = β → g ^ k = 1 := by
    intro k hka hkb
    apply Subtype.ext; apply LinearEquiv.toLinearMap_injective
    have htop : Submodule.span ℝ ({α, β} : Set E) ⊔ (Submodule.span ℝ ({α, β} : Set E))ᗮ = ⊤ :=
      Submodule.sup_orthogonal_of_hasOrthogonalProjection
    refine LinearMap.ext fun v => ?_
    have hv : v ∈ Submodule.span ℝ ({α, β} : Set E) ⊔ (Submodule.span ℝ ({α, β} : Set E))ᗮ :=
      htop.symm ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hv with ⟨u, hu, w, hw, rfl⟩
    change (g ^ k).1 (u + w) = u + w
    rw [map_add, hpow_orth k w hw]
    congr 1
    -- `u ∈ span {α, β}`
    have hspan_eq : ∀ z ∈ Submodule.span ℝ ({α, β} : Set E), (g ^ k).1 z = z := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem y hy =>
        rcases hy with rfl | rfl
        · exact hka
        · exact hkb
      | zero => exact map_zero _
      | add x y _ _ hx hy => rw [map_add, hx, hy]
      | smul r x _ hx => rw [map_smul, hx]
    exact hspan_eq u hu
  -- Characteristic polynomial on `span {α, β}`: `g² v = (mn - 2) g v - v` for `v ∈ {α, β}`.
  have hg2α : (g ^ 2).1 α = (m * n - 2) • g.1 α - α := by
    rw [sq]; change g.1 (g.1 α) = _
    rw [hgα, map_sub, map_smul, map_smul, hgα, hgβ]; module
  have hg2β : (g ^ 2).1 β = (m * n - 2) • g.1 β - β := by
    rw [sq]; change g.1 (g.1 β) = _
    rw [hgβ, map_sub, map_smul, hgα, hgβ]; module
  have hg_ne_one : g ≠ 1 := by
    intro h
    have h1 : g.1 β = β := by rw [h]; rfl
    rw [hgβ] at h1
    have h2 : (2 : ℝ) • β = n • α := by
      have := congrArg (fun v => v + β) h1
      simp only [sub_add_cancel] at this
      rw [two_smul]; exact this.symm
    have h3 : β = (n / 2) • α := by
      have := congrArg ((2 : ℝ)⁻¹ • ·) h2
      simp only [smul_smul] at this
      norm_num at this
      rw [this]; congr 1; ring
    exact hnp (n / 2) h3
  have hlinind : ∀ a b : ℝ, a • α + b • β = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    by_cases hb : b = 0
    · subst hb; simp only [zero_smul, add_zero, smul_eq_zero, hα0, or_false] at hab
      exact ⟨hab, rfl⟩
    · exfalso
      have : β = (-(b⁻¹ * a)) • α := by
        have h1 : b • β = (-a) • α := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hab
        have h2 := congrArg (b⁻¹ • ·) h1
        simp only [smul_smul, inv_mul_cancel₀ hb, one_smul] at h2
        rw [h2]; congr 1; ring
      exact hnp _ this
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `mn = 0`: `g² = 1`, `g ≠ 1`, so `orderOf g = 2`.
    intro hmn
    have hm0 : m = 0 := by
      by_contra hm
      have hn0 : n = 0 := (mul_eq_zero.mp hmn).resolve_left hm
      have := (cartanBracket_eq_zero_iff hα0).mp hn0
      rw [real_inner_comm] at this
      exact hm ((cartanBracket_eq_zero_iff hβ0).mpr this)
    have hn0 : n = 0 := by
      have := (cartanBracket_eq_zero_iff hβ0).mp hm0
      rw [real_inner_comm] at this
      exact (cartanBracket_eq_zero_iff hα0).mpr this
    have hg2 : g ^ 2 = 1 := hpow_eq_one 2
      (by rw [hg2α, hgα, hm0, hn0]; module)
      (by rw [hg2β, hgβ, hn0]; module)
    have hdvd : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one hg2
    have hpos : 0 < orderOf g := orderOf_pos g
    have hne1 : orderOf g ≠ 1 := fun h => hg_ne_one (orderOf_eq_one_iff.mp h)
    have hle : orderOf g ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  · -- `mn = 1`: `g² + g + 1 = 0`, so `g³ = 1`, `g ≠ 1`, hence `orderOf g = 3`.
    intro hmn
    have hg3_vec : ∀ v : E, (g ^ 2).1 v = (-1 : ℝ) • g.1 v - v → (g ^ 3).1 v = v := by
      intro v hv
      rw [pow_succ']
      change g.1 ((g ^ 2).1 v) = v
      rw [hv, map_sub, map_smul]
      change (-1 : ℝ) • (g ^ 2).1 v - g.1 v = v
      rw [hv]; module
    have hg3 : g ^ 3 = 1 := hpow_eq_one 3
      (hg3_vec α (by rw [hg2α, hmn]; module))
      (hg3_vec β (by rw [hg2β, hmn]; module))
    have hdvd : orderOf g ∣ 3 := orderOf_dvd_of_pow_eq_one hg3
    have hne1 : orderOf g ≠ 1 := fun h => hg_ne_one (orderOf_eq_one_iff.mp h)
    have hprime : Nat.Prime 3 := by decide
    rcases (Nat.dvd_prime hprime).mp hdvd with h1 | h3
    · exact absurd h1 hne1
    · exact h3
  · -- `mn = 2`: `g² = -1` on `span {α, β}`, so `g² ≠ 1`, `g⁴ = 1`, hence `orderOf g = 4`.
    intro hmn
    have hg2α' : (g ^ 2).1 α = -α := by rw [hg2α, hmn]; module
    have hg2β' : (g ^ 2).1 β = -β := by rw [hg2β, hmn]; module
    have hg2_ne : g ^ 2 ≠ 1 := by
      intro h
      have h1 : (g ^ 2).1 α = α := by rw [h]; rfl
      rw [hg2α'] at h1
      have := hlinind 2 0 (by rw [zero_smul, add_zero, two_smul]; calc α + α = (-α) + α := by rw [h1]
        _ = 0 := neg_add_cancel α)
      norm_num at this
    have hg4 : g ^ 4 = 1 := hpow_eq_one 4
      (by rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add]; change (g ^ 2).1 ((g ^ 2).1 α) = α; rw [hg2α', map_neg, hg2α', neg_neg])
      (by rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add]; change (g ^ 2).1 ((g ^ 2).1 β) = β; rw [hg2β', map_neg, hg2β', neg_neg])
    have hdvd : orderOf g ∣ 4 := orderOf_dvd_of_pow_eq_one hg4
    have hnot2 : ¬ orderOf g ∣ 2 := fun h => hg2_ne (orderOf_dvd_iff_pow_eq_one.mp h)
    have hpos : 0 < orderOf g := orderOf_pos g
    have hle : orderOf g ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases h : orderOf g
    · exact absurd (by norm_num) hnot2
    · exact absurd (by norm_num) hnot2
    · norm_num at hdvd
    · rfl
  · -- `mn = 3`: `g² = g - 1` on `span {α, β}`, so `g³ = -1`, `g² ≠ 1`, `g³ ≠ 1`, `g⁶ = 1`.
    intro hmn
    have hg2α' : (g ^ 2).1 α = g.1 α - α := by rw [hg2α, hmn]; module
    have hg2β' : (g ^ 2).1 β = g.1 β - β := by rw [hg2β, hmn]; module
    have hg3_vec : ∀ v : E, (g ^ 2).1 v = g.1 v - v → (g ^ 3).1 v = -v := by
      intro v hv
      rw [pow_succ']; change g.1 ((g ^ 2).1 v) = -v
      rw [hv, map_sub]; change (g ^ 2).1 v - g.1 v = -v
      rw [hv]; module
    have hg3α' : (g ^ 3).1 α = -α := hg3_vec α hg2α'
    have hg3β' : (g ^ 3).1 β = -β := hg3_vec β hg2β'
    have hg2_ne : g ^ 2 ≠ 1 := by
      intro h
      have h1 : (g ^ 2).1 β = β := by rw [h]; rfl
      rw [hg2β', hgβ] at h1
      have h2 : n • α + (-3 : ℝ) • β = 0 := by
        have := sub_eq_zero.mpr h1
        have heq : n • α - β - β - β = n • α + (-3 : ℝ) • β := by module
        rwa [← heq]
      have := (hlinind n (-3) h2).2
      norm_num at this
    have hg3_ne : g ^ 3 ≠ 1 := by
      intro h
      have h1 : (g ^ 3).1 α = α := by rw [h]; rfl
      rw [hg3α'] at h1
      have := (hlinind 2 0 (by rw [zero_smul, add_zero, two_smul]; calc α + α = (-α) + α := by rw [h1]
        _ = 0 := neg_add_cancel α)).1
      norm_num at this
    have hg6 : g ^ 6 = 1 := hpow_eq_one 6
      (by rw [show (6 : ℕ) = 3 + 3 from rfl, pow_add]; change (g ^ 3).1 ((g ^ 3).1 α) = α; rw [hg3α', map_neg, hg3α', neg_neg])
      (by rw [show (6 : ℕ) = 3 + 3 from rfl, pow_add]; change (g ^ 3).1 ((g ^ 3).1 β) = β; rw [hg3β', map_neg, hg3β', neg_neg])
    have hdvd : orderOf g ∣ 6 := orderOf_dvd_of_pow_eq_one hg6
    have hnot2 : ¬ orderOf g ∣ 2 := fun h => hg2_ne (orderOf_dvd_iff_pow_eq_one.mp h)
    have hnot3 : ¬ orderOf g ∣ 3 := fun h => hg3_ne (orderOf_dvd_iff_pow_eq_one.mp h)
    have hpos : 0 < orderOf g := orderOf_pos g
    have hle : orderOf g ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases h : orderOf g
    · exact absurd (by norm_num) hnot2
    · exact absurd (by norm_num) hnot2
    · exact absurd (by norm_num) hnot3
    · norm_num at hdvd
    · norm_num at hdvd
    · rfl

/-! ## Exercise 9.4 (p. 46) -/

section Ex9_4

/-- A reflection on a finite-dimensional Euclidean space has determinant `-1`. -/
lemma det_reflectionEquiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {α : E} (hα : α ≠ 0) :
    LinearMap.det (reflection α) = -1 := by
  let P := reflectingHyperplane α
  -- Extend an orthonormal basis of `P` with `α / ‖α‖`, or decompose `E = P ⊕ ℝα` via `LinearMap.det`.
  have hαn : 0 < ‖α‖ := norm_pos_iff.mpr hα
  let e : E := ‖α‖⁻¹ • α
  have he_norm : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ hαn.ne']
  have hP_ortho : P = (ℝ ∙ e)ᗮ := by
    ext x
    simp only [P, reflectingHyperplane, Submodule.mem_orthogonal_singleton_iff_inner_left, e,
      real_inner_smul_right, mul_eq_zero, inv_eq_zero, norm_eq_zero, hα, false_or]
  -- Pick an orthonormal basis of `P`, and build a basis of `E` indexed by `Option (Fin (finrank ℝ P))`.
  let bP := stdOrthonormalBasis ℝ P
  let bE : Module.Basis (Option (Fin (Module.finrank ℝ P))) ℝ E :=
    Module.Basis.mk (v := Option.elim' e (fun i => (bP i : E)))
      (by
        rw [Fintype.linearIndependent_iff]
        intro f hf
        rw [Fintype.sum_option] at hf
        change f none • e + ∑ i, f (some i) • (bP i : E) = 0 at hf
        -- Split into `e`-component and `P`-component (orthogonal!).
        have hvP : ∑ i, f (some i) • (bP i : E) ∈ P :=
          Submodule.sum_mem P fun i _ => P.smul_mem _ (bP i).2
        have hvP' : ∑ i, f (some i) • (bP i : E) ∈ (ℝ ∙ e)ᗮ := by rwa [← hP_ortho]
        have horth : ⟪f none • e, ∑ i, f (some i) • (bP i : E)⟫ = 0 := by
          rw [real_inner_smul_left, real_inner_comm]
          have := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hvP'
          rw [this, mul_zero]
        have horth' : ⟪∑ i, f (some i) • (bP i : E), f none • e⟫ = 0 := by
          rw [real_inner_comm]; exact horth
        have hzero : ⟪f none • e + ∑ i, f (some i) • (bP i : E),
            f none • e + ∑ i, f (some i) • (bP i : E)⟫ = 0 := by
          rw [hf, inner_zero_left]
        rw [inner_add_left, inner_add_right, inner_add_right, horth, horth', add_zero, zero_add] at hzero
        have h1 : ⟪f none • e, f none • e⟫ = 0 := by
          have ha : 0 ≤ ⟪f none • e, f none • e⟫ := real_inner_self_nonneg
          have hb : 0 ≤ ⟪∑ i, f (some i) • (bP i : E), ∑ i, f (some i) • (bP i : E)⟫ :=
            real_inner_self_nonneg
          linarith
        have hfnone : f none = 0 := by
          have hfe : f none • e = 0 := inner_self_eq_zero.mp h1
          exact (smul_eq_zero.mp hfe).resolve_right (by intro h; simp [h] at he_norm)
        have hsum0 : ∑ i, f (some i) • (bP i : P) = 0 := by
          apply Subtype.ext
          simpa [hfnone] using hf
        intro j
        cases j with
        | none => exact hfnone
        | some i =>
          exact (Fintype.linearIndependent_iff.mp bP.toBasis.linearIndependent)
            (fun k => f (some k)) hsum0 i)
      (by
        intro v _
        have hv : v ∈ (ℝ ∙ e) ⊔ (ℝ ∙ e)ᗮ :=
          (Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := ℝ ∙ e)).symm ▸ Submodule.mem_top
        rcases Submodule.mem_sup.mp hv with ⟨u, hu, w, hw, rfl⟩
        rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
        have hwP : w ∈ P := hP_ortho.symm ▸ hw
        have hw_span : (⟨w, hwP⟩ : P) ∈ Submodule.span ℝ (Set.range (fun i => bP i)) := by
          have h1 : (⟨w, hwP⟩ : P) ∈ Submodule.span ℝ (Set.range bP.toBasis) := by
            rw [bP.toBasis.span_eq]; trivial
          simpa [OrthonormalBasis.coe_toBasis] using h1
        have hmem_e : c • e ∈ Submodule.span ℝ (Set.range (Option.elim' e (fun i => (bP i : E)))) :=
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨none, rfl⟩)
        have hmem_w : w ∈ Submodule.span ℝ (Set.range (Option.elim' e (fun i => (bP i : E)))) := by
          have hsub : Submodule.span ℝ (Set.range (fun i => (bP i : E))) ≤
              Submodule.span ℝ (Set.range (Option.elim' e (fun i => (bP i : E)))) :=
            Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨some i, rfl⟩)
          apply hsub
          have hmap : (Submodule.span ℝ (Set.range (fun i => bP i))).map P.subtype =
              Submodule.span ℝ (Set.range (fun i => (bP i : E))) := by
            rw [Submodule.map_span, ← Set.range_comp]; rfl
          rw [← hmap]
          exact ⟨⟨w, hwP⟩, hw_span, rfl⟩
        exact Submodule.add_mem _ hmem_e hmem_w)
  -- In basis `bE`, `reflection α` is diagonal with `-1` at `none` and `1` at `some i`!
  rw [← LinearMap.det_toMatrix bE]
  have hdiag : LinearMap.toMatrix bE bE (reflection α) =
      Matrix.diagonal (Option.elim' (-1 : ℝ) (fun _ => 1)) := by
    ext j k
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    have hb_none : bE none = e := by simp only [bE, Module.Basis.mk_apply]; rfl
    have hb_some : ∀ i, bE (some i) = (bP i : E) := fun i => by simp only [bE, Module.Basis.mk_apply]; rfl
    cases k with
    | none =>
      rw [hb_none]
      have hre : reflection α e = -e := by
        simp only [e, map_smul, reflection_self hα, smul_neg]
      rw [hre, ← hb_none, map_neg, bE.repr_self]
      cases j <;> simp
    | some i =>
      rw [hb_some i]
      have hrp : reflection α (bP i : E) = (bP i : E) :=
        reflection_of_mem_reflectingHyperplane (bP i).2
      rw [hrp, ← hb_some i, bE.repr_self]
      cases j with
      | none => simp
      | some j' => simp [Finsupp.single_apply, eq_comm]
  rw [hdiag, Matrix.det_diagonal, Fintype.prod_option]
  simp

/-- Helper: the determinant-1 subgroup `W⁺ = W ∩ SL(E)` of a subgroup `W ≤ GL(E)`. -/
private def detOneSubgroup {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (W : Subgroup (E ≃ₗ[ℝ] E)) : Subgroup W where
  carrier := {w : W | LinearMap.det (w.1 : E →ₗ[ℝ] E) = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change LinearMap.det ((a.1 : E →ₗ[ℝ] E) ∘ₗ (b.1 : E →ₗ[ℝ] E)) = 1
    rw [LinearMap.det_comp, ha, hb, mul_one]
  inv_mem' {a} ha := by
    have h1 : LinearMap.det ((a.1 : E →ₗ[ℝ] E) ∘ₗ a.1.symm.toLinearMap) = 1 := by
      have : (a.1 : E →ₗ[ℝ] E) ∘ₗ a.1.symm.toLinearMap = LinearMap.id := by
        ext x; exact a.1.apply_symm_apply x
      rw [this, LinearMap.det_id]
    rw [LinearMap.det_comp, ha, one_mul] at h1
    exact h1

/-- Helper: matrix form of any 2D orthogonal orientation-preserving map in an orthonormal basis. -/
private lemma rotation_matrix_2d {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (b : OrthonormalBasis (Fin 2) ℝ E)
    {W : Subgroup (E ≃ₗ[ℝ] E)}
    (h_orth : ∀ w ∈ W, ∀ x y : E, ⟪w x, w y⟫ = ⟪x, y⟫)
    (w : detOneSubgroup W) :
    ⟪w.1.1 (b 0), b 0⟫ ^ 2 + ⟪w.1.1 (b 0), b 1⟫ ^ 2 = 1 ∧
    w.1.1 (b 0) = ⟪w.1.1 (b 0), b 0⟫ • b 0 + ⟪w.1.1 (b 0), b 1⟫ • b 1 ∧
    w.1.1 (b 1) = (-⟪w.1.1 (b 0), b 1⟫) • b 0 + ⟪w.1.1 (b 0), b 0⟫ • b 1 := by
  let c := ⟪w.1.1 (b 0), b 0⟫
  let s := ⟪w.1.1 (b 0), b 1⟫
  let c' := ⟪w.1.1 (b 1), b 0⟫
  let s' := ⟪w.1.1 (b 1), b 1⟫
  have hw0 : w.1.1 (b 0) = c • b 0 + s • b 1 := by
    have := b.sum_repr' (w.1.1 (b 0))
    rw [Fin.sum_univ_two] at this
    simpa [c, s, real_inner_comm] using this.symm
  have hw1 : w.1.1 (b 1) = c' • b 0 + s' • b 1 := by
    have := b.sum_repr' (w.1.1 (b 1))
    rw [Fin.sum_univ_two] at this
    simpa [c', s', real_inner_comm] using this.symm
  have h00 : ⟪b 0, b 0⟫ = 1 := by simp [b.orthonormal.1]
  have h11 : ⟪b 1, b 1⟫ = 1 := by simp [b.orthonormal.1]
  have h01 : ⟪b 0, b 1⟫ = 0 := b.orthonormal.2 (by decide)
  have h10 : ⟪b 1, b 0⟫ = 0 := b.orthonormal.2 (by decide)
  have hn0 : c ^ 2 + s ^ 2 = 1 := by
    have h1 := h_orth w.1.1 w.1.2 (b 0) (b 0)
    rw [hw0, h00, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      h00, h11, h01, h10] at h1
    nlinarith
  have horth01 : c * c' + s * s' = 0 := by
    have h1 := h_orth w.1.1 w.1.2 (b 0) (b 1)
    rw [hw0, hw1, h01, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      h00, h11, h01, h10] at h1
    linarith
  have hdet : c * s' - s * c' = 1 := by
    have hd : LinearMap.det (w.1.1 : E →ₗ[ℝ] E) = 1 := w.2
    rw [← LinearMap.det_toMatrix b.toBasis, Matrix.det_fin_two] at hd
    have h00' : LinearMap.toMatrix b.toBasis b.toBasis (w.1.1 : E →ₗ[ℝ] E) 0 0 = c := by
      rw [LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
      exact real_inner_comm _ _
    have h10' : LinearMap.toMatrix b.toBasis b.toBasis (w.1.1 : E →ₗ[ℝ] E) 1 0 = s := by
      rw [LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
      exact real_inner_comm _ _
    have h01' : LinearMap.toMatrix b.toBasis b.toBasis (w.1.1 : E →ₗ[ℝ] E) 0 1 = c' := by
      rw [LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
      exact real_inner_comm _ _
    have h11' : LinearMap.toMatrix b.toBasis b.toBasis (w.1.1 : E →ₗ[ℝ] E) 1 1 = s' := by
      rw [LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
      exact real_inner_comm _ _
    rw [h00', h10', h01', h11'] at hd
    linarith
  have hc' : c' = -s := by
    calc c' = c' * (c ^ 2 + s ^ 2) := by rw [hn0, mul_one]
      _ = c * (c * c' + s * s') - s * (c * s' - s * c') := by ring
      _ = -s := by rw [horth01, hdet]; ring
  have hs' : s' = c := by
    calc s' = s' * (c ^ 2 + s ^ 2) := by rw [hn0, mul_one]
      _ = s * (c * c' + s * s') + c * (c * s' - s * c') := by ring
      _ = c := by rw [horth01, hdet]; ring
  exact ⟨hn0, hw0, by rw [hw1, hc', hs']⟩

/-- Helper: every element of `SO(2)` on a 2D real Euclidean space is determined by a unit complex
number `z ∈ Circle`, giving an injective group homomorphism `detOneSubgroup W →* Circle`! -/
private def rotationToCircleHom {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (b : OrthonormalBasis (Fin 2) ℝ E)
    (W : Subgroup (E ≃ₗ[ℝ] E))
    (h_orth : ∀ w ∈ W, ∀ x y : E, ⟪w x, w y⟫ = ⟪x, y⟫) :
    detOneSubgroup W →* Circle where
  toFun w :=
    ⟨⟨⟪w.1.1 (b 0), b 0⟫, ⟪w.1.1 (b 0), b 1⟫⟩, by
      change (⟨⟪w.1.1 (b 0), b 0⟫, ⟪w.1.1 (b 0), b 1⟫⟩ : ℂ) ∈ Metric.sphere 0 1
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num),
        Complex.sq_norm, Complex.normSq_apply]
      simpa [sq] using (rotation_matrix_2d b h_orth w).1⟩
  map_one' := by
    apply Subtype.ext; apply Complex.ext
    · change ⟪b 0, b 0⟫ = 1; simp [b.orthonormal.1]
    · change ⟪b 0, b 1⟫ = 0; exact b.orthonormal.2 (by decide)
  map_mul' w₁ w₂ := by
    have hm1 := rotation_matrix_2d b h_orth w₁
    have hm2 := rotation_matrix_2d b h_orth w₂
    have h00 : ⟪b 0, b 0⟫ = 1 := by simp [b.orthonormal.1]
    have h11 : ⟪b 1, b 1⟫ = 1 := by simp [b.orthonormal.1]
    have h01 : ⟪b 0, b 1⟫ = 0 := b.orthonormal.2 (by decide)
    have h10 : ⟪b 1, b 0⟫ = 0 := b.orthonormal.2 (by decide)
    have hprod : (w₁ * w₂).1.1 (b 0) =
        (⟪w₁.1.1 (b 0), b 0⟫ * ⟪w₂.1.1 (b 0), b 0⟫ - ⟪w₁.1.1 (b 0), b 1⟫ * ⟪w₂.1.1 (b 0), b 1⟫) • b 0 +
        (⟪w₁.1.1 (b 0), b 1⟫ * ⟪w₂.1.1 (b 0), b 0⟫ + ⟪w₁.1.1 (b 0), b 0⟫ * ⟪w₂.1.1 (b 0), b 1⟫) • b 1 := by
      change w₁.1.1 (w₂.1.1 (b 0)) = _
      conv_lhs => rw [hm2.2.1, map_add, map_smul, map_smul, hm1.2.1, hm1.2.2]
      module
    apply Subtype.ext; apply Complex.ext
    · change ⟪(w₁ * w₂).1.1 (b 0), b 0⟫ =
        ⟪w₁.1.1 (b 0), b 0⟫ * ⟪w₂.1.1 (b 0), b 0⟫ - ⟪w₁.1.1 (b 0), b 1⟫ * ⟪w₂.1.1 (b 0), b 1⟫
      rw [hprod, inner_add_left, real_inner_smul_left, real_inner_smul_left, h00, h10]; ring
    · change ⟪(w₁ * w₂).1.1 (b 0), b 1⟫ =
        ⟪w₁.1.1 (b 0), b 0⟫ * ⟪w₂.1.1 (b 0), b 1⟫ + ⟪w₁.1.1 (b 0), b 1⟫ * ⟪w₂.1.1 (b 0), b 0⟫
      rw [hprod, inner_add_left, real_inner_smul_left, real_inner_smul_left, h01, h11]; ring

private lemma rotationToCircleHom_injective {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (b : OrthonormalBasis (Fin 2) ℝ E)
    (W : Subgroup (E ≃ₗ[ℝ] E)) (h_orth : ∀ w ∈ W, ∀ x y : E, ⟪w x, w y⟫ = ⟪x, y⟫) :
    Function.Injective (rotationToCircleHom b W h_orth) := by
  intro w₁ w₂ h
  have hc : ⟪w₁.1.1 (b 0), b 0⟫ = ⟪w₂.1.1 (b 0), b 0⟫ := congrArg (fun z : Circle => (z : ℂ).re) h
  have hs : ⟪w₁.1.1 (b 0), b 1⟫ = ⟪w₂.1.1 (b 0), b 1⟫ := congrArg (fun z : Circle => (z : ℂ).im) h
  apply Subtype.ext; apply Subtype.ext; apply LinearEquiv.toLinearMap_injective
  apply b.toBasis.ext
  intro i; fin_cases i
  · change w₁.1.1 (b 0) = w₂.1.1 (b 0)
    rw [(rotation_matrix_2d b h_orth w₁).2.1, (rotation_matrix_2d b h_orth w₂).2.1, hc, hs]
  · change w₁.1.1 (b 1) = w₂.1.1 (b 1)
    rw [(rotation_matrix_2d b h_orth w₁).2.2, (rotation_matrix_2d b h_orth w₂).2.2, hc, hs]

private lemma rotationToCircleHom_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (b : OrthonormalBasis (Fin 2) ℝ E)
    (W : Subgroup (E ≃ₗ[ℝ] E)) (h_orth : ∀ w ∈ W, ∀ x y : E, ⟪w x, w y⟫ = ⟪x, y⟫)
    (w : detOneSubgroup W) (x : E) :
    ⟪w.1.1 x, x⟫ = ((rotationToCircleHom b W h_orth w : ℂ).re) * ⟪x, x⟫ := by
  have hx : x = ⟪b 0, x⟫ • b 0 + ⟪b 1, x⟫ • b 1 := by
    have := b.sum_repr' x
    rw [Fin.sum_univ_two] at this
    exact this.symm
  have h00 : ⟪b 0, b 0⟫ = 1 := by simp [b.orthonormal.1]
  have h11 : ⟪b 1, b 1⟫ = 1 := by simp [b.orthonormal.1]
  have h01 : ⟪b 0, b 1⟫ = 0 := b.orthonormal.2 (by decide)
  have h10 : ⟪b 1, b 0⟫ = 0 := b.orthonormal.2 (by decide)
  have hm := rotation_matrix_2d b h_orth w
  have hwx : w.1.1 x = (⟪b 0, x⟫ * ⟪w.1.1 (b 0), b 0⟫ - ⟪b 1, x⟫ * ⟪w.1.1 (b 0), b 1⟫) • b 0 +
      (⟪b 0, x⟫ * ⟪w.1.1 (b 0), b 1⟫ + ⟪b 1, x⟫ * ⟪w.1.1 (b 0), b 0⟫) • b 1 := by
    conv_lhs => rw [hx, map_add, map_smul, map_smul, hm.2.1, hm.2.2]
    module
  have hL : ⟪w.1.1 x, x⟫ =
      ⟪w.1.1 (b 0), b 0⟫ * (⟪b 0, x⟫ ^ 2 + ⟪b 1, x⟫ ^ 2) := by
    conv_lhs => rw [hwx, hx]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      h00, h11, h01, h10]
    ring
  have hR : ⟪x, x⟫ = ⟪b 0, x⟫ ^ 2 + ⟪b 1, x⟫ ^ 2 := by
    conv_lhs => rw [hx]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      h00, h11, h01, h10]
    ring
  rw [hL, hR]; rfl

/-- Helper: crystallographic restriction for a finite cyclic rotation subgroup `Wplus` of `R.weylGroup`
embedding into `Circle` with `⟪w x, x⟫ = Re(f w) * ⟪x, x⟫` and order `≥ 2`. -/
private lemma rank_two_rotation_order_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : HumphreysRootSystem E) {α : E} (hα : α ∈ R.Φ)
    {Wplus : Subgroup R.weylGroup} [Fintype Wplus]
    (f : Wplus →* Circle) (hf_inj : Function.Injective f)
    (hf_re : ∀ w : Wplus, ∀ x : E, ⟪w.1.1 x, x⟫ = ((f w : ℂ).re) * ⟪x, x⟫)
    (hn_ge2 : 2 ≤ Fintype.card Wplus) :
    let n := Fintype.card Wplus
    n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 := by
  intro n
  have hn_pos : 0 < n := by omega
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
  have hζ_pow : ζ ^ n = 1 := by
    rw [← Complex.exp_nat_mul]
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have : (n : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [hnC]
    rw [this, Complex.exp_two_pi_mul_I]
  let P : Polynomial ℂ := Polynomial.X ^ n - 1
  have hP_deg : P.natDegree = n := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow n
    · rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; omega
  have hP_ne : P ≠ 0 := by
    intro h0
    have hdeg := congrArg Polynomial.natDegree h0
    rw [Polynomial.natDegree_zero, hP_deg] at hdeg
    omega
  let S : Finset ℂ := Finset.univ.image (fun w : Wplus => (f w : ℂ))
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injective _ (fun a b h => hf_inj (Subtype.ext h)), Finset.card_univ]
  have hS_roots : ∀ z ∈ S, z ∈ P.roots.toFinset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨w, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    have hw : w ^ n = 1 := pow_card_eq_one
    have hfpow : ((f w : ℂ)) ^ n = 1 := by
      have h1 := congrArg (fun u : Circle => (u : ℂ)) (map_pow f w n)
      rw [hw, map_one] at h1
      simpa using h1.symm
    rw [hfpow, sub_self]
  have hζ_root : ζ ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      hζ_pow, sub_self]
  have hcard_le : P.roots.toFinset.card ≤ n :=
    le_trans (Multiset.toFinset_card_le _) (hP_deg ▸ Polynomial.card_roots' P)
  have hS_eq : S = P.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hS_roots (by rw [hS_card]; exact hcard_le)
  rw [← hS_eq] at hζ_root
  rcases Finset.mem_image.mp hζ_root with ⟨w, _, hwζ⟩
  have hbr_cos : cartanBracket (w.1.1 α) α = 2 * Real.cos (2 * Real.pi / (n : ℝ)) := by
    rw [cartanBracket, hf_re w α, hwζ]
    have hre : ζ.re = Real.cos (2 * Real.pi / (n : ℝ)) := by
      dsimp only [ζ]
      have harg : (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ)) =
          ((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
        rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
        ring
      rw [harg, Complex.exp_ofReal_mul_I_re]
    rw [hre]
    have hαp : ⟪α, α⟫ ≠ 0 := (real_inner_self_pos.mpr (R.ne_zero hα)).ne'
    field_simp [hαp]
  rcases R.pairing_int α hα (w.1.1 α) (R.weylGroup_mapsTo w.1.2 α hα) with ⟨k, hk⟩
  rw [hbr_cos] at hk
  by_cases hn7 : 7 ≤ n
  · exfalso
    have hpi : 0 < Real.pi := Real.pi_pos
    have hnR : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn7
    have hlt_pi3 : 2 * Real.pi / (n : ℝ) < Real.pi / 3 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    have hpos_ang : 0 < 2 * Real.pi / (n : ℝ) := by positivity
    have hcos_gt : Real.cos (Real.pi / 3) < Real.cos (2 * Real.pi / (n : ℝ)) :=
      Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_of_lt hpos_ang, by linarith⟩)
        (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩) hlt_pi3
    have hcos_lt : Real.cos (2 * Real.pi / (n : ℝ)) < Real.cos 0 :=
      Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_refl 0, le_of_lt hpi⟩)
        (Set.mem_Icc.mpr ⟨le_of_lt hpos_ang, by linarith⟩) hpos_ang
    rw [Real.cos_pi_div_three] at hcos_gt
    rw [Real.cos_zero] at hcos_lt
    have hk1 : (1 : ℝ) < (k : ℝ) := by linarith
    have hk2 : (k : ℝ) < (2 : ℝ) := by linarith
    have hk1Z : (1 : ℤ) < k := by exact_mod_cast hk1
    have hk2Z : k < (2 : ℤ) := by exact_mod_cast hk2
    omega
  · have hn_ge2' : 2 ≤ n := hn_ge2
    have hn_le6 : n ≤ 6 := by omega
    interval_cases n
    · left; rfl
    · right; left; rfl
    · right; right; left; rfl
    · exfalso
      have hpi : 0 < Real.pi := Real.pi_pos
      have hgt : Real.pi / 3 < 2 * Real.pi / 5 := by linarith
      have hlt : 2 * Real.pi / 5 < Real.pi / 2 := by linarith
      have hcos_gt : Real.cos (Real.pi / 2) < Real.cos (2 * Real.pi / 5) :=
        Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩)
          (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩) hlt
      have hcos_lt : Real.cos (2 * Real.pi / 5) < Real.cos (Real.pi / 3) :=
        Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩)
          (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩) hgt
      rw [Real.cos_pi_div_two] at hcos_gt
      rw [Real.cos_pi_div_three] at hcos_lt
      norm_num at hk
      have hk0 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < (k : ℝ) by linarith)
      have hk1 : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < (1 : ℝ) by linarith)
      omega
    · right; right; right; rfl

/-- General rank-2 Weyl group structure theorem: for ANY root system `R` of rank `2`,
`R.weylGroup ≃* DihedralGroup n` where `n = |W⁺| ∈ {2, 3, 4, 6}`! -/
theorem rank_two_weylGroup_dihedral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : HumphreysRootSystem E) (hrank : R.rank = 2) :
    ∃ n : ℕ, (n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6) ∧
      Nonempty (R.weylGroup ≃* DihedralGroup n) := by
  have hdim : Module.finrank ℝ E = 2 := hrank
  let b : OrthonormalBasis (Fin 2) ℝ E := stdOrthonormalBasis ℝ E |>.reindex (finCongr hdim)
  let Wplus : Subgroup R.weylGroup := detOneSubgroup R.weylGroup
  -- Every `w ∈ R.weylGroup` has `det w = 1` or `det w = -1` (since it's generated by reflections of det -1).
  have hdet_pm : ∀ w : R.weylGroup,
      LinearMap.det (w.1 : E →ₗ[ℝ] E) = 1 ∨ LinearMap.det (w.1 : E →ₗ[ℝ] E) = -1 := by
    rintro ⟨w, hw⟩
    induction hw using Subgroup.closure_induction with
    | mem g hg =>
      rcases hg with ⟨α, hα, rfl⟩
      right; exact det_reflectionEquiv (R.ne_zero hα)
    | one => left; exact LinearMap.det_id
    | mul a b _ _ ha hb =>
      change LinearMap.det ((a : E →ₗ[ℝ] E) ∘ₗ (b : E →ₗ[ℝ] E)) = 1 ∨
        LinearMap.det ((a : E →ₗ[ℝ] E) ∘ₗ (b : E →ₗ[ℝ] E)) = -1
      rw [LinearMap.det_comp]
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
      · left; norm_num
      · right; norm_num
      · right; norm_num
      · left; norm_num
    | inv a _ ha =>
      have h1 : LinearMap.det ((a : E →ₗ[ℝ] E) ∘ₗ a.symm.toLinearMap) = 1 := by
        have : (a : E →ₗ[ℝ] E) ∘ₗ a.symm.toLinearMap = LinearMap.id := by
          ext x; exact a.apply_symm_apply x
        rw [this, LinearMap.det_id]
      rw [LinearMap.det_comp] at h1
      change LinearMap.det a.symm.toLinearMap = 1 ∨ LinearMap.det a.symm.toLinearMap = -1
      rcases ha with ha | ha
      · left; rw [ha] at h1; linarith
      · right; rw [ha] at h1; linarith
  -- Embed `Wplus ↪ Circle` to get that `Wplus` is cyclic!
  let f : Wplus →* Circle := rotationToCircleHom b R.weylGroup (fun w hw => R.weylGroup_inner hw)
  have hf_inj : Function.Injective f := rotationToCircleHom_injective b R.weylGroup (fun w hw => R.weylGroup_inner hw)
  have hf_re : ∀ w : Wplus, ∀ x : E, ⟪w.1.1 x, x⟫ = ((f w : ℂ).re) * ⟪x, x⟫ :=
    rotationToCircleHom_inner b R.weylGroup (fun w hw => R.weylGroup_inner hw)
  have : Finite Wplus := Subtype.finite
  let _ : Fintype Wplus := Fintype.ofFinite _
  -- Any finite subgroup of `Circle` (hence of `ℂ`, an integral domain) is cyclic!
  let fC : Wplus →* ℂ :=
    { toFun := fun w => (f w : ℂ)
      map_one' := by simp
      map_mul' := fun x y => by simp }
  have hfC_inj : Function.Injective fC := fun x y h => hf_inj (Subtype.ext h)
  have : IsCyclic Wplus := isCyclic_of_injective_ringHom fC hfC_inj
  -- Pick a generator `g` of `Wplus` of order `n = Fintype.card Wplus`.
  let n : ℕ := Fintype.card Wplus
  obtain ⟨g, hg_gen⟩ := IsCyclic.exists_generator (α := Wplus)
  have hord_g : orderOf g = n := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg_gen, Nat.card_eq_fintype_card]
  have hn_pos : 0 < n := Fintype.card_pos
  -- Pick two nonproportional roots `α, β ∈ Φ` (since `Φ` spans 2D space `E`).
  have hex_np : ∃ α ∈ R.Φ, ∃ β ∈ R.Φ, β ≠ α ∧ β ≠ -α := by
    have hne : R.Φ.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have h0 := R.span_eq_top
      rw [hemp, Submodule.span_empty] at h0
      have : Module.finrank ℝ E = 0 := by rw [← finrank_top ℝ E, ← h0]; exact finrank_bot ℝ E
      omega
    rcases hne with ⟨α, hα⟩
    have hnot_sub : ¬ R.Φ ⊆ (ℝ ∙ α : Set E) := by
      intro hsub
      have htop : (ℝ ∙ α) = ⊤ := by
        rw [eq_top_iff, ← R.span_eq_top, Submodule.span_le]; exact hsub
      have h1 : Module.finrank ℝ E = 1 := by
        rw [← finrank_top ℝ E, ← htop, finrank_span_singleton (R.ne_zero hα)]
      omega
    rw [Set.not_subset] at hnot_sub
    rcases hnot_sub with ⟨β, hβ, hβnot⟩
    refine ⟨α, hα, β, hβ, ?_, ?_⟩
    · intro h; rw [h] at hβnot; exact hβnot (Submodule.mem_span_singleton_self α)
    · intro h; rw [h] at hβnot; exact hβnot (Submodule.neg_mem _ (Submodule.mem_span_singleton_self α))
  rcases hex_np with ⟨α, hα, β, hβ, hβα, hβneg⟩
  -- Pick a reflection `s = σ_α ∈ W \ Wplus`.
  let s : R.weylGroup := ⟨reflectionEquiv α, R.reflectionEquiv_mem_weylGroup hα⟩
  have hs_det : LinearMap.det (s.1 : E →ₗ[ℝ] E) = -1 := det_reflectionEquiv (R.ne_zero hα)
  have hs_not_Wplus : s ∉ Wplus := fun h => by
    change LinearMap.det (s.1 : E →ₗ[ℝ] E) = 1 at h; linarith
  have hs_sq : s * s = 1 := by apply Subtype.ext; exact reflectionEquiv_mul_self α
  -- Check `s * w * s = w⁻¹` for every `w ∈ Wplus`!
  -- Proof: `s` is an involution of det `-1` fixing `P_α` and negating `α`; in any 2D orthogonal
  -- group, conjugation by a reflection inverts every rotation!
  have hconj_inv : ∀ w : Wplus, s * w.1 * s = w.1⁻¹ := by
    intro w
    -- Since `s * w.1 * s ∈ Wplus`, both `s * w.1 * s` and `w.1⁻¹` lie in `Wplus`!
    have hsws_mem : s * w.1 * s ∈ Wplus := by
      change LinearMap.det (((s.1 : E →ₗ[ℝ] E) ∘ₗ (w.1.1 : E →ₗ[ℝ] E)) ∘ₗ (s.1 : E →ₗ[ℝ] E)) = 1
      rw [LinearMap.det_comp, LinearMap.det_comp, hs_det, w.2]; norm_num
    -- Evaluate both on `α` and an orthogonal nonzero vector `u ∈ P_α`:
    -- Note `⟪(s w s) α, α⟫ = ⟪w (-α), -α⟫ = ⟪w α, α⟫ = ⟪w⁻¹ α, α⟫`,
    -- and `s` fixes `u ∈ P_α`, so `⟪(s w s) α, u⟫ = -⟪w α, u⟫ = ⟪α, w u⟫`... even simpler:
    -- `f(s w s)` and `f(w⁻¹) = conj(f w)` have the SAME real part AND opposite imaginary part!
    -- Wait: check directly on the orthogonal basis `{α, u}`!
    have hα0 := R.ne_zero hα
    have hP_pos : 0 < Module.finrank ℝ (reflectingHyperplane α) := by
      have h1 := Submodule.finrank_quotient_add_finrank (reflectingHyperplane α)
      have h2 := isHyperplane_reflectingHyperplane hα0
      rw [IsHyperplane] at h2; omega
    obtain ⟨u, huP, hu0⟩ : ∃ u ∈ reflectingHyperplane α, u ≠ 0 := by
      have hnt : Nontrivial (reflectingHyperplane α) :=
        Module.nontrivial_of_finrank_pos hP_pos
      rcases exists_ne (0 : reflectingHyperplane α) with ⟨u, hu⟩
      exact ⟨u.1, u.2, fun h => hu (Subtype.ext h)⟩
    have hαu : ⟪α, u⟫ = 0 := by
      rw [real_inner_comm]; exact mem_reflectingHyperplane_iff.mp huP
    have hsu : s.1 u = u := reflection_of_mem_reflectingHyperplane huP
    have hsα : s.1 α = -α := reflection_self hα0
    -- Write `w α = c α + d u`: then `⟪w α, α⟫ = c ⟪α, α⟫`, `⟪w α, u⟫ = d ⟪u, u⟫`.
    -- Meanwhile `⟪w⁻¹ α, α⟫ = ⟪α, w α⟫ = c ⟪α, α⟫` and `⟪w⁻¹ α, u⟫ = ⟪α, w u⟫ = -⟪w α, u⟫`
    -- (since `⟪w α, u⟫ + ⟪α, w u⟫ = ⟪w α, u⟫ + ⟪w α, w² u⟫`? Wait: check with `f` directly!).
    -- Even better: `⟪(s w s) x, x⟫ = ⟪w (s x), s x⟫ = Re(f w) ⟪s x, s x⟫ = Re(f w) ⟪x, x⟫`!
    -- So `Re(f(s w s)) = Re(f w) = Re((f w)⁻¹)`. Thus `f(s w s) = f w` or `f(s w s) = (f w)⁻¹`!
    -- If `f(s w s) = f w` (i.e. `s w s = w`), then `s (w α) = w (s α) = -w α`, so `w α ∈ ℝ α`!
    -- Since `‖w α‖ = ‖α‖`, `w α = ±α`, so `w = 1` or `w = -1`, in BOTH cases `w = w⁻¹`!
    have hre_eq : ((f ⟨s * w.1 * s, hsws_mem⟩ : ℂ).re) = ((f w : ℂ).re) := by
      have h1 := hf_re ⟨s * w.1 * s, hsws_mem⟩ α
      have h2 := hf_re w α
      have h3 : ⟪(s * w.1 * s).1 α, α⟫ = ⟪w.1.1 α, α⟫ := by
        change ⟪s.1 (w.1.1 (s.1 α)), α⟫ = ⟪w.1.1 α, α⟫
        calc ⟪s.1 (w.1.1 (s.1 α)), α⟫
            = ⟪s.1 (s.1 (w.1.1 (s.1 α))), s.1 α⟫ := (reflection_inner α _ _).symm
          _ = ⟪w.1.1 (-α), -α⟫ := by rw [hsα]; exact congrArg (⟪·, -α⟫) (reflection_involutive α _)
          _ = ⟪w.1.1 α, α⟫ := by rw [map_neg, inner_neg_left, inner_neg_right, neg_neg]
      rw [h3, h2] at h1
      exact mul_right_cancel₀ (real_inner_self_pos.mpr hα0).ne' h1.symm
    have hre_inv : ((f w⁻¹ : ℂ).re) = ((f w : ℂ).re) := by
      rw [map_inv, Circle.coe_inv_eq_conj, Complex.conj_re]
    have him_sq : ((f ⟨s * w.1 * s, hsws_mem⟩ : ℂ).im) ^ 2 = ((f w : ℂ).im) ^ 2 := by
      have h1 : ((f ⟨s * w.1 * s, hsws_mem⟩ : ℂ).re) ^ 2 +
          ((f ⟨s * w.1 * s, hsws_mem⟩ : ℂ).im) ^ 2 = 1 := by
        have hns := Circle.normSq_coe (f ⟨s * w.1 * s, hsws_mem⟩)
        rw [Complex.normSq_apply] at hns
        simpa [sq] using hns
      have h2 : ((f w : ℂ).re) ^ 2 + ((f w : ℂ).im) ^ 2 = 1 := by
        have hns := Circle.normSq_coe (f w)
        rw [Complex.normSq_apply] at hns
        simpa [sq] using hns
      rw [hre_eq] at h1
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him_eq | him_neg
    · -- Case `f(s w s) = f w`, hence `s * w * s = w`, so `w` commutes with `s` and fixes/negates `α`!
      have hsws_eq : s * w.1 * s = w.1 := by
        have hEq : (⟨s * w.1 * s, hsws_mem⟩ : Wplus) = w :=
          hf_inj (Subtype.ext (Complex.ext hre_eq him_eq))
        exact congrArg Subtype.val hEq
      have hsw_comm : s.1 (w.1.1 α) = -(w.1.1 α) := by
        have h1 : (s * w.1 * s).1 α = w.1.1 α := congrArg (fun g : R.weylGroup => g.1 α) hsws_eq
        change s.1 (w.1.1 (s.1 α)) = w.1.1 α at h1
        rw [hsα, map_neg, map_neg] at h1
        exact neg_eq_iff_eq_neg.mp h1
      -- Since `s(w α) = -(w α)`, `w α` is orthogonal to `P_α`, so `w α ∈ ℝ α`, hence `Im(f w) = 0`!
      have hwu0 : ⟪w.1.1 α, u⟫ = 0 := by
        have h1 : ⟪s.1 (w.1.1 α), s.1 u⟫ = ⟪w.1.1 α, u⟫ := reflection_inner α _ _
        rw [hsw_comm, hsu, inner_neg_left] at h1
        linarith
      -- Thus `w α = c • α` with `c = ±1`, hence `w² = 1` so `w = w⁻¹`!
      have hre_pm : ((f w : ℂ).re) = 1 ∨ ((f w : ℂ).re) = -1 := by
        -- Write `w α` in orthogonal basis `{α, u}`: `⟪w α, u⟫ = 0`, so `w α = (⟪w α, α⟫ / ⟪α, α⟫) • α`!
        have hwα_sq : ⟪w.1.1 α, w.1.1 α⟫ = ⟪α, α⟫ := R.weylGroup_inner w.1.2 α α
        -- Also `span {α, u} = ⊤`:
        have hspan_au : Submodule.span ℝ ({α, u} : Set E) = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          have hlin : LinearIndependent ℝ ![α, u] := by
            rw [Fintype.linearIndependent_iff]
            intro c hc i
            rw [Fin.sum_univ_two] at hc
            have hc0 : c 0 = 0 := by
              have h1 := congrArg (fun v => ⟪v, α⟫) hc
              have huα : ⟪u, α⟫ = 0 := by rw [real_inner_comm]; exact hαu
              simp only [inner_add_left, real_inner_smul_left, Matrix.cons_val_zero,
                Matrix.cons_val_one, inner_zero_left, huα, mul_zero,
                add_zero, mul_eq_zero] at h1
              exact h1.resolve_right (real_inner_self_pos.mpr hα0).ne'
            have hc1 : c 1 = 0 := by
              have h1 := congrArg (fun v => ⟪v, u⟫) hc
              simp only [inner_add_left, real_inner_smul_left, Matrix.cons_val_zero,
                Matrix.cons_val_one, inner_zero_left, hαu, mul_zero, zero_add,
                mul_eq_zero] at h1
              exact h1.resolve_right (real_inner_self_pos.mpr hu0).ne'
            fin_cases i
            · exact hc0
            · exact hc1
          have hrange : Set.range ![α, u] = ({α, u} : Set E) := by
            ext x; simp [eq_comm]; tauto
          rw [← hrange, finrank_span_eq_card hlin, Fintype.card_fin, hdim]
        -- Decompose `w α` in `{α, u}`:
        have hmem : w.1.1 α ∈ Submodule.span ℝ ({α, u} : Set E) := hspan_au.symm ▸ Submodule.mem_top
        rw [Submodule.mem_span_pair] at hmem
        rcases hmem with ⟨c, d, hcd⟩
        have hd0 : d = 0 := by
          have h1 := congrArg (fun v => ⟪v, u⟫) hcd
          simp only [inner_add_left, real_inner_smul_left, hαu, mul_zero, zero_add, hwu0] at h1
          exact (mul_eq_zero.mp h1).resolve_right (real_inner_self_pos.mpr hu0).ne'
        rw [hd0, zero_smul, add_zero] at hcd
        have hc_eq : c = (f w : ℂ).re := by
          have h1 := hf_re w α
          rw [← hcd, real_inner_smul_left] at h1
          exact mul_right_cancel₀ (real_inner_self_pos.mpr hα0).ne' h1
        have hc_sq : c ^ 2 = 1 := by
          rw [← hcd, real_inner_smul_left, real_inner_smul_right] at hwα_sq
          have h1 : c * c * ⟪α, α⟫ = 1 * ⟪α, α⟫ := by linarith
          have := mul_right_cancel₀ (real_inner_self_pos.mpr hα0).ne' h1
          linarith
        rw [← hc_eq]
        exact sq_eq_one_iff.mp hc_sq
      have him0 : (f w : ℂ).im = 0 := by
        have h2 : ((f w : ℂ).re) ^ 2 + ((f w : ℂ).im) ^ 2 = 1 := by
          have hns := Circle.normSq_coe (f w)
          rw [Complex.normSq_apply] at hns
          simpa [sq] using hns
        rcases hre_pm with hr | hr <;> rw [hr] at h2 <;> nlinarith
      have hwinv : w = w⁻¹ := hf_inj (Subtype.ext (Complex.ext hre_inv.symm (by
        rw [map_inv, Circle.coe_inv_eq_conj, Complex.conj_im, him0, neg_zero])))
      rw [hsws_eq]; exact congrArg Subtype.val hwinv
    · -- Case `f(s w s) = conj(f w) = f(w⁻¹)`!
      have hEq : (⟨s * w.1 * s, hsws_mem⟩ : Wplus) = w⁻¹ :=
        hf_inj (Subtype.ext (Complex.ext (hre_eq.trans hre_inv.symm) (by
          rw [map_inv, Circle.coe_inv_eq_conj, Complex.conj_im]; exact him_neg)))
      exact congrArg Subtype.val hEq
  -- Step 3: Now build `DihedralGroup n ≃* R.weylGroup`!
  -- Every `w ∈ R.weylGroup` is either in `Wplus` (`g.1 ^ k`) or `s * g.1 ^ k`!
  let toW : DihedralGroup n →* R.weylGroup :=
    { toFun := fun d => match d with
        | .r i => g.1 ^ i.val
        | .sr i => s * g.1 ^ i.val
      map_one' := by
        change g.1 ^ (0 : ZMod n).val = 1
        simp
      map_mul' := by
        have : NeZero n := ⟨hn_pos.ne'⟩
        have hg_pow_n : g.1 ^ n = 1 := by
          have h1 : g ^ n = 1 := hord_g ▸ pow_orderOf_eq_one g
          exact congrArg Subtype.val h1
        have hpow_zmod : ∀ i j : ZMod n, g.1 ^ (i + j).val = g.1 ^ i.val * g.1 ^ j.val := by
          intro i j
          rw [ZMod.val_add, ← pow_add]
          conv_rhs => rw [← Nat.div_add_mod (i.val + j.val) n]
          rw [pow_add, pow_mul, hg_pow_n, one_pow, one_mul]
        have hpow_sub : ∀ i j : ZMod n, g.1 ^ (j - i).val = (g.1 ^ i.val)⁻¹ * g.1 ^ j.val := by
          intro i j
          rw [eq_inv_mul_iff_mul_eq, ← hpow_zmod, add_sub_cancel]
        have hs_conj_pow : ∀ k : ℕ, s * g.1 ^ k * s = (g.1 ^ k)⁻¹ := fun k => by
          have hk : g.1 ^ k = (g ^ k).1 := rfl
          rw [hk]
          exact hconj_inv (g ^ k)
        intro x y
        cases x with
        | r i =>
          cases y with
          | r j => exact hpow_zmod i j
          | sr j =>
            change s * g.1 ^ (j - i).val = g.1 ^ i.val * (s * g.1 ^ j.val)
            rw [hpow_sub i j]
            have h1 : s * (g.1 ^ i.val)⁻¹ = g.1 ^ i.val * s := by
              have h2 := hs_conj_pow i.val
              calc s * (g.1 ^ i.val)⁻¹ = s * (s * g.1 ^ i.val * s) := by rw [h2]
                _ = (s * s) * g.1 ^ i.val * s := by rw [mul_assoc, mul_assoc, mul_assoc]
                _ = g.1 ^ i.val * s := by rw [hs_sq, one_mul]
            calc s * ((g.1 ^ i.val)⁻¹ * g.1 ^ j.val) = (s * (g.1 ^ i.val)⁻¹) * g.1 ^ j.val :=
                  (mul_assoc _ _ _).symm
              _ = (g.1 ^ i.val * s) * g.1 ^ j.val := by rw [h1]
              _ = g.1 ^ i.val * (s * g.1 ^ j.val) := mul_assoc _ _ _
        | sr i =>
          cases y with
          | r j =>
            change s * g.1 ^ (i + j).val = s * g.1 ^ i.val * g.1 ^ j.val
            rw [hpow_zmod i j, mul_assoc]
          | sr j =>
            change g.1 ^ (j - i).val = s * g.1 ^ i.val * (s * g.1 ^ j.val)
            rw [hpow_sub i j, ← hs_conj_pow i.val, mul_assoc] }
  have htoW_bij : Function.Bijective toW := by
    have : NeZero n := ⟨hn_pos.ne'⟩
    have hgn : g ^ n = 1 := by rw [← hord_g]; exact pow_orderOf_eq_one g
    constructor
    · -- Injective
      intro x y h
      have hpow_inj : ∀ i j : ZMod n, g.1 ^ i.val = g.1 ^ j.val → i = j := by
        intro i j hij
        have hij' : g ^ i.val = g ^ j.val := Subtype.ext hij
        have heq : i.val = j.val := by
          have h1 : g ^ i.val * (g ^ j.val)⁻¹ = 1 := by rw [hij', mul_inv_cancel]
          rcases le_total i.val j.val with hle | hle
          · have h2 : g ^ (j.val - i.val) = 1 := by
              have := congrArg (fun z => z * (g ^ i.val)⁻¹) hij'.symm
              rw [mul_inv_cancel, ← zpow_natCast, ← zpow_natCast, ← zpow_sub,
                ← Int.ofNat_sub hle, zpow_natCast] at this
              exact this
            have hdvd : n ∣ (j.val - i.val) := by
              have h := orderOf_dvd_of_pow_eq_one h2; rwa [hord_g] at h
            have hlt : j.val - i.val < n := lt_of_le_of_lt (Nat.sub_le _ _) j.val_lt
            have h0 : j.val - i.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
            omega
          · have h2 : g ^ (i.val - j.val) = 1 := by
              have := congrArg (fun z => z * (g ^ j.val)⁻¹) hij'
              rw [mul_inv_cancel, ← zpow_natCast, ← zpow_natCast, ← zpow_sub,
                ← Int.ofNat_sub hle, zpow_natCast] at this
              exact this
            have hdvd : n ∣ (i.val - j.val) := by
              have h := orderOf_dvd_of_pow_eq_one h2; rwa [hord_g] at h
            have hlt : i.val - j.val < n := lt_of_le_of_lt (Nat.sub_le _ _) i.val_lt
            have h0 : i.val - j.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
            omega
        exact (ZMod.val_injective n) heq
      cases x with
      | r i =>
        cases y with
        | r j => exact congrArg DihedralGroup.r (hpow_inj i j h)
        | sr j =>
          exfalso
          have h' : g.1 ^ i.val = s * g.1 ^ j.val := h
          have hmem : g.1 ^ i.val ∈ Wplus := (g ^ i.val).2
          rw [h'] at hmem
          have hdet1 : LinearMap.det ((s * g.1 ^ j.val).1 : E →ₗ[ℝ] E) = 1 := hmem
          change LinearMap.det ((s.1 : E →ₗ[ℝ] E) ∘ₗ ((g ^ j.val).1.1 : E →ₗ[ℝ] E)) = 1 at hdet1
          rw [LinearMap.det_comp, hs_det, (g ^ j.val).2] at hdet1
          norm_num at hdet1
      | sr i =>
        cases y with
        | r j =>
          exfalso
          have h' : s * g.1 ^ i.val = g.1 ^ j.val := h
          have hmem : g.1 ^ j.val ∈ Wplus := (g ^ j.val).2
          rw [← h'] at hmem
          have hdet1 : LinearMap.det ((s * g.1 ^ i.val).1 : E →ₗ[ℝ] E) = 1 := hmem
          change LinearMap.det ((s.1 : E →ₗ[ℝ] E) ∘ₗ ((g ^ i.val).1.1 : E →ₗ[ℝ] E)) = 1 at hdet1
          rw [LinearMap.det_comp, hs_det, (g ^ i.val).2] at hdet1
          norm_num at hdet1
        | sr j =>
          have h' : g.1 ^ i.val = g.1 ^ j.val := mul_left_cancel h
          exact congrArg DihedralGroup.sr (hpow_inj i j h')
    · -- Surjective
      intro w
      rcases hdet_pm w with h1 | hneg1
      · have hw : w ∈ Wplus := h1
        rcases hg_gen ⟨w, hw⟩ with ⟨k, hk⟩
        let i : ZMod n := (k : ZMod n)
        refine ⟨.r i, ?_⟩
        change g.1 ^ i.val = w
        have hEq : g ^ i.val = ⟨w, hw⟩ := by
          have hk' : g ^ k = ⟨w, hw⟩ := hk
          rw [← hk', ← zpow_natCast]
          have hmod : (i.val : ℤ) ≡ k [ZMOD (n : ℤ)] := by
            rw [← ZMod.intCast_eq_intCast_iff]; simp [i]
          rcases Int.modEq_iff_dvd.mp hmod.symm with ⟨q, hq⟩
          have hk'' : k = (i.val : ℤ) - (n : ℤ) * q := by linarith
          rw [hk'', zpow_sub, zpow_mul, zpow_natCast, zpow_natCast, hgn, one_zpow, inv_one, mul_one]
        exact congrArg Subtype.val hEq
      · have hsw : s * w ∈ Wplus := by
          change LinearMap.det ((s.1 : E →ₗ[ℝ] E) ∘ₗ (w.1 : E →ₗ[ℝ] E)) = 1
          rw [LinearMap.det_comp, hs_det, hneg1]; norm_num
        rcases hg_gen ⟨s * w, hsw⟩ with ⟨k, hk⟩
        let i : ZMod n := (k : ZMod n)
        refine ⟨.sr i, ?_⟩
        change s * g.1 ^ i.val = w
        have hEq : g ^ i.val = ⟨s * w, hsw⟩ := by
          have hk' : g ^ k = ⟨s * w, hsw⟩ := hk
          rw [← hk', ← zpow_natCast]
          have hmod : (i.val : ℤ) ≡ k [ZMOD (n : ℤ)] := by
            rw [← ZMod.intCast_eq_intCast_iff]; simp [i]
          rcases Int.modEq_iff_dvd.mp hmod.symm with ⟨q, hq⟩
          have hk'' : k = (i.val : ℤ) - (n : ℤ) * q := by linarith
          rw [hk'', zpow_sub, zpow_mul, zpow_natCast, zpow_natCast, hgn, one_zpow, inv_one, mul_one]
        have hEq' : g.1 ^ i.val = s * w := congrArg Subtype.val hEq
        rw [hEq', ← mul_assoc, hs_sq, one_mul]
  -- Step 4: Show `n ∈ {2, 3, 4, 6}` via the crystallographic restriction!
  have hn_ge2 : 2 ≤ n := by
    let hαβ : Wplus := ⟨⟨reflectionEquiv α, R.reflectionEquiv_mem_weylGroup hα⟩ *
      ⟨reflectionEquiv β, R.reflectionEquiv_mem_weylGroup hβ⟩, by
      change LinearMap.det ((reflection α).comp (reflection β)) = 1
      rw [LinearMap.det_comp, det_reflectionEquiv (R.ne_zero hα),
        det_reflectionEquiv (R.ne_zero hβ)]; norm_num⟩
    have hord_dvd : orderOf hαβ ∣ n := orderOf_dvd_card
    have hord_eq : orderOf hαβ = orderOf hαβ.1 := (Subgroup.orderOf_coe hαβ).symm
    have h93 := exercise_9_3 R hα hβ hβα hβneg
    obtain ⟨hlo, hhi⟩ := R.cartanBracket_mul_lt_four hα hβ hβα hβneg
    rcases R.pairing_int β hβ α hα with ⟨p, hp⟩
    rcases R.pairing_int α hα β hβ with ⟨q, hq⟩
    have hpq0 : 0 ≤ p * q := by
      have : (0 : ℝ) ≤ ((p * q : ℤ) : ℝ) := by push_cast; rw [← hp, ← hq]; exact hlo
      exact_mod_cast this
    have hpq4 : p * q < 4 := by
      have : ((p * q : ℤ) : ℝ) < (4 : ℝ) := by push_cast; rw [← hp, ← hq]; exact hhi
      exact_mod_cast this
    have hge2 : 2 ≤ orderOf hαβ := by
      rw [hord_eq]
      interval_cases h : p * q
      · rw [h93.1 (by rw [hp, hq]; exact_mod_cast h)]
      · rw [h93.2.1 (by rw [hp, hq]; exact_mod_cast h)]; norm_num
      · rw [h93.2.2.1 (by rw [hp, hq]; exact_mod_cast h)]; norm_num
      · rw [h93.2.2.2 (by rw [hp, hq]; exact_mod_cast h)]; norm_num
    exact le_trans hge2 (Nat.le_of_dvd hn_pos hord_dvd)
  have hn_mem : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 :=
    rank_two_rotation_order_mem R hα f hf_inj hf_re hn_ge2
  exact ⟨n, hn_mem, ⟨(MulEquiv.ofBijective toW htoW_bij).symm⟩⟩

/-- Helper: if `W ≃* DihedralGroup n` (`n ≥ 2`), `W` has an element of order `m`, and
`Nat.card W ≤ 2 * m`, then `n = m` and `W ≃* DihedralGroup m`! -/
private lemma dihedral_eq_of_order_and_card_le {G : Type*} [Group G] [Finite G]
    {n m : ℕ} (e : G ≃* DihedralGroup n) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hord : ∃ g : G, orderOf g = m) (hcard : Nat.card G ≤ 2 * m) :
    n = m ∧ Nonempty (G ≃* DihedralGroup m) := by
  have : NeZero n := ⟨by omega⟩
  have hcardG : Nat.card G = 2 * n := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, DihedralGroup.card]
  have hn_le : n ≤ m := by omega
  have hm_le : m ≤ n := by
    by_cases hm2 : m = 2
    · omega
    · rcases hord with ⟨g, hg⟩
      have hord_e : orderOf (e g) = m := by rw [MulEquiv.orderOf_eq, hg]
      cases heg : e g with
      | sr i =>
        exfalso
        have hsq : (DihedralGroup.sr i : DihedralGroup n) ^ 2 = 1 := by
          rw [sq]; exact DihedralGroup.sr_mul_sr i i |> fun h => by simp [h]
        have hdvd : orderOf (DihedralGroup.sr i : DihedralGroup n) ∣ 2 :=
          orderOf_dvd_of_pow_eq_one hsq
        rw [← heg, hord_e] at hdvd
        have := Nat.le_of_dvd (by norm_num) hdvd
        omega
      | r i =>
        have hpow : (DihedralGroup.r i : DihedralGroup n) ^ n = 1 := by
          have hpow_m : ∀ m : ℕ, (DihedralGroup.r i : DihedralGroup n) ^ m =
              DihedralGroup.r ((m : ZMod n) * i) := by
            intro m; induction m with
            | zero => simp
            | succ k ih =>
              rw [pow_succ, ih]; change DihedralGroup.r ((k : ZMod n) * i + i) = _; congr 1; push_cast; ring
          rw [hpow_m n, ZMod.natCast_self, zero_mul]; rfl
        have hdvd : orderOf (DihedralGroup.r i : DihedralGroup n) ∣ n :=
          orderOf_dvd_of_pow_eq_one hpow
        rw [← heg, hord_e] at hdvd
        exact Nat.le_of_dvd (by omega) hdvd
  have heq : n = m := le_antisymm hn_le hm_le
  exact ⟨heq, ⟨heq ▸ e⟩⟩

/-- Helper: in any 2D orthogonal group `W ≤ O(E)`, the map `w ↦ (w v₀, det w)` is injective for
every nonzero vector `v₀ ∈ E`! -/
private lemma card_weylGroup_le_two_mul_orbit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (R : HumphreysRootSystem E)
    (hrank : R.rank = 2) {v₀ : E} (hv0 : v₀ ≠ 0) (S : Finset E)
    (hS : ∀ w : R.weylGroup, w.1 v₀ ∈ S) :
    Nat.card R.weylGroup ≤ 2 * S.card := by
  have hdim : Module.finrank ℝ E = 2 := hrank
  let b : OrthonormalBasis (Fin 2) ℝ E := stdOrthonormalBasis ℝ E |>.reindex (finCongr hdim)
  let f := rotationToCircleHom b R.weylGroup (fun w hw => R.weylGroup_inner hw)
  have hf_inj := rotationToCircleHom_injective b R.weylGroup (fun w hw => R.weylGroup_inner hw)
  have hf_re := rotationToCircleHom_inner b R.weylGroup (fun w hw => R.weylGroup_inner hw)
  have hdet_pm : ∀ w : R.weylGroup,
      LinearMap.det (w.1 : E →ₗ[ℝ] E) = 1 ∨ LinearMap.det (w.1 : E →ₗ[ℝ] E) = -1 := by
    rintro ⟨w, hw⟩
    induction hw using Subgroup.closure_induction with
    | mem g hg => rcases hg with ⟨α, hα, rfl⟩; right; exact det_reflectionEquiv (R.ne_zero hα)
    | one => left; exact LinearMap.det_id
    | mul a b _ _ ha hb =>
      change LinearMap.det ((a : E →ₗ[ℝ] E) ∘ₗ (b : E →ₗ[ℝ] E)) = 1 ∨
        LinearMap.det ((a : E →ₗ[ℝ] E) ∘ₗ (b : E →ₗ[ℝ] E)) = -1
      rw [LinearMap.det_comp]
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
      · left; norm_num
      · right; norm_num
      · right; norm_num
      · left; norm_num
    | inv a _ ha =>
      have h1 : LinearMap.det ((a : E →ₗ[ℝ] E) ∘ₗ a.symm.toLinearMap) = 1 := by
        have : (a : E →ₗ[ℝ] E) ∘ₗ a.symm.toLinearMap = LinearMap.id := by
          ext x; exact a.apply_symm_apply x
        rw [this, LinearMap.det_id]
      rw [LinearMap.det_comp] at h1
      change LinearMap.det a.symm.toLinearMap = 1 ∨ LinearMap.det a.symm.toLinearMap = -1
      rcases ha with ha | ha
      · left; rw [ha] at h1; linarith
      · right; rw [ha] at h1; linarith
  open Classical in
  let φ : R.weylGroup → (↥S × Bool) :=
    fun w => (⟨w.1 v₀, hS w⟩, decide (LinearMap.det (w.1 : E →ₗ[ℝ] E) = 1))
  have hφ_inj : Function.Injective φ := by
    intro w₁ w₂ h
    have hv_eq : w₁.1 v₀ = w₂.1 v₀ := congrArg (fun p => p.1.1) h
    have hdet_eq : LinearMap.det (w₁.1 : E →ₗ[ℝ] E) = LinearMap.det (w₂.1 : E →ₗ[ℝ] E) := by
      have hb := congrArg Prod.snd h
      simp only [φ, decide_eq_decide] at hb
      rcases hdet_pm w₁ with h1 | h1 <;> rcases hdet_pm w₂ with h2 | h2
      · rw [h1, h2]
      · exfalso; have := hb.mp h1; linarith
      · exfalso; have := hb.mpr h2; linarith
      · rw [h1, h2]
    -- Then `u = w₁⁻¹ * w₂` has `det u = 1` and `u v₀ = v₀`, hence `u = 1`!
    let u : R.weylGroup := w₁⁻¹ * w₂
    have hu_det : LinearMap.det (u.1 : E →ₗ[ℝ] E) = 1 := by
      change LinearMap.det (w₁.1.symm.toLinearMap ∘ₗ (w₂.1 : E →ₗ[ℝ] E)) = 1
      rw [LinearMap.det_comp, ← hdet_eq]
      have h1 : LinearMap.det (w₁.1.symm.toLinearMap ∘ₗ (w₁.1 : E →ₗ[ℝ] E)) = 1 := by
        have : w₁.1.symm.toLinearMap ∘ₗ (w₁.1 : E →ₗ[ℝ] E) = LinearMap.id := by
          ext x; exact w₁.1.symm_apply_apply x
        rw [this, LinearMap.det_id]
      rwa [LinearMap.det_comp] at h1
    have hu_fix : u.1 v₀ = v₀ := by
      change w₁.1.symm (w₂.1 v₀) = v₀
      rw [← hv_eq, w₁.1.symm_apply_apply]
    have hre1 : ((f ⟨u, hu_det⟩ : ℂ).re) = 1 := by
      have h1 := hf_re ⟨u, hu_det⟩ v₀
      rw [hu_fix] at h1
      have h2 : (1 : ℝ) * ⟪v₀, v₀⟫ = ((f ⟨u, hu_det⟩ : ℂ).re) * ⟪v₀, v₀⟫ := by linarith
      exact (mul_right_cancel₀ (real_inner_self_pos.mpr hv0).ne' h2).symm
    have him0 : ((f ⟨u, hu_det⟩ : ℂ).im) = 0 := by
      have h2 : ((f ⟨u, hu_det⟩ : ℂ).re) ^ 2 + ((f ⟨u, hu_det⟩ : ℂ).im) ^ 2 = 1 := by
        have hns := Circle.normSq_coe (f ⟨u, hu_det⟩)
        rw [Complex.normSq_apply] at hns
        simpa [sq] using hns
      rw [hre1] at h2; nlinarith
    have hu1 := hf_inj (a₁ := ⟨u, hu_det⟩) (a₂ := 1)
      (by rw [map_one]; exact Subtype.ext (Complex.ext hre1 him0))
    have hu1' : w₁⁻¹ * w₂ = 1 := congrArg Subtype.val hu1
    exact inv_mul_eq_one.mp hu1'
  have : Fintype R.weylGroup := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  calc Fintype.card R.weylGroup ≤ Fintype.card (↥S × Bool) := Fintype.card_le_of_injective φ hφ_inj
    _ = S.card * 2 := by simp
    _ = 2 * S.card := mul_comm _ _

/-- **Exercise 9.4** (Humphreys §9, p. 46):
The respective Weyl groups of `A₁ × A₁`, `A₂`, `B₂`, `G₂` are dihedral of order `4, 6, 8, 12`
(`DihedralGroup 2, 3, 4, 6`), and the Weyl group of ANY rank-2 root system is isomorphic to
one of these four dihedral groups. -/
theorem exercise_9_4 :
    (Nonempty (rootSystemA1xA1.weylGroup ≃* DihedralGroup 2) ∧
      Nat.card rootSystemA1xA1.weylGroup = 4) ∧
    (Nonempty (rootSystemA2.weylGroup ≃* DihedralGroup 3) ∧
      Nat.card rootSystemA2.weylGroup = 6) ∧
    (Nonempty (rootSystemB2.weylGroup ≃* DihedralGroup 4) ∧
      Nat.card rootSystemB2.weylGroup = 8) ∧
    (Nonempty (rootSystemG2.weylGroup ≃* DihedralGroup 6) ∧
      Nat.card rootSystemG2.weylGroup = 12) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (R : HumphreysRootSystem E), R.rank = 2 →
      Nonempty (R.weylGroup ≃* DihedralGroup 2) ∨
      Nonempty (R.weylGroup ≃* DihedralGroup 3) ∨
      Nonempty (R.weylGroup ≃* DihedralGroup 4) ∨
      Nonempty (R.weylGroup ≃* DihedralGroup 6)) := by
  have hrank2 : ∀ (R : HumphreysRootSystem (EuclideanSpace ℝ (Fin 2))), R.rank = 2 := fun _ => by
    simp [HumphreysRootSystem.rank]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `A₁ × A₁`: `W ≃* D₂`, order 4
    rcases rank_two_weylGroup_dihedral rootSystemA1xA1 (hrank2 _) with ⟨n, hn_mem, ⟨e⟩⟩
    have hn2 : 2 ≤ n := by rcases hn_mem with rfl | rfl | rfl | rfl <;> omega
    have hcard : Nat.card rootSystemA1xA1.weylGroup ≤ 4 := by
      -- Every `w ∈ W(A₁ × A₁)` maps `vec2 1 0` to `±vec2 1 0`!
      refine le_trans (card_weylGroup_le_two_mul_orbit rootSystemA1xA1 (hrank2 _)
        (v₀ := vec2 1 0) (by intro h; have := congrArg (fun v => v 0) h; norm_num at this)
        {vec2 1 0, vec2 (-1) 0} ?_) (by
          have : ({vec2 1 0, vec2 (-1) 0} : Finset _).card ≤ 2 := Finset.card_le_two
          omega)
      rintro ⟨w, hw⟩
      induction hw using Subgroup.closure_induction with
      | mem g hg =>
        rcases hg with ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        have hcases : ∀ q ∈ a1xA1Coords, q = (1, 0) ∨ q = (-1, 0) ∨ q = (0, 1) ∨ q = (0, -1) := by
          decide
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hcases p hp with rfl | rfl | rfl | rfl
        · right; apply vec2_ext <;>
            simp only [reflectionEquiv_apply, reflection_apply, cartanBracket, inner_vec2,
              PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vec2_apply_0, vec2_apply_1,
              Int.cast_one, Int.cast_zero] <;> norm_num
        · right; apply vec2_ext <;>
            simp only [reflectionEquiv_apply, reflection_apply, cartanBracket, inner_vec2,
              PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vec2_apply_0, vec2_apply_1,
              Int.cast_one, Int.cast_zero, Int.cast_neg] <;> norm_num
        · left; apply vec2_ext <;>
            simp only [reflectionEquiv_apply, reflection_apply, cartanBracket, inner_vec2,
              PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vec2_apply_0, vec2_apply_1,
              Int.cast_one, Int.cast_zero] <;> norm_num
        · left; apply vec2_ext <;>
            simp only [reflectionEquiv_apply, reflection_apply, cartanBracket, inner_vec2,
              PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vec2_apply_0, vec2_apply_1,
              Int.cast_one, Int.cast_zero, Int.cast_neg] <;> norm_num
      | one => simp
      | mul a b _ _ ha hb =>
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb ⊢
        rcases hb with hb | hb
        · change a (b (vec2 1 0)) = _ ∨ a (b (vec2 1 0)) = _
          rw [hb]; exact ha
        · change a (b (vec2 1 0)) = _ ∨ a (b (vec2 1 0)) = _
          rw [hb, show vec2 (-1) 0 = -vec2 1 0 from vec2_ext (by simp) (by simp), map_neg]
          rcases ha with ha | ha
          · right; rw [ha]
          · left; rw [ha]; exact vec2_ext (by simp) (by simp)
      | inv a _ ha =>
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
        rcases ha with ha | ha
        · left; exact (a.symm_apply_eq).mpr ha.symm
        · right
          have hneg : a (vec2 (-1) 0) = vec2 1 0 := by
            rw [show vec2 (-1) 0 = -vec2 1 0 from vec2_ext (by norm_num) (by norm_num), map_neg, ha]
            exact vec2_ext (by norm_num) (by norm_num)
          exact (a.symm_apply_eq).mpr hneg.symm
    have hα : vec2 (1 : ℤ) (0 : ℤ) ∈ rootSystemA1xA1.Φ := ⟨(1, 0), by decide, rfl⟩
    have hβ : vec2 (0 : ℤ) (1 : ℤ) ∈ rootSystemA1xA1.Φ := ⟨(0, 1), by decide, rfl⟩
    have hord2 : ∃ g : rootSystemA1xA1.weylGroup, orderOf g = 2 := by
      refine ⟨⟨reflectionEquiv _, rootSystemA1xA1.reflectionEquiv_mem_weylGroup hα⟩ *
        ⟨reflectionEquiv _, rootSystemA1xA1.reflectionEquiv_mem_weylGroup hβ⟩, ?_⟩
      exact (exercise_9_3 rootSystemA1xA1 hα hβ
        (by intro h; have := congrArg (fun v => v 0) h; norm_num at this)
        (by intro h; have := congrArg (fun v => v 0) h; norm_num at this)).1
        (by simp only [cartanBracket, inner_vec2]; norm_num)
    obtain ⟨rfl, ⟨e'⟩⟩ := dihedral_eq_of_order_and_card_le e hn2 (by norm_num) hord2 hcard
    exact ⟨⟨e'⟩, by rw [Nat.card_congr e'.toEquiv, Nat.card_eq_fintype_card, DihedralGroup.card]⟩
  · -- `A₂`: `W ≃* D₃`, order 6 (every `w ∈ W(A₂)` permutes the 3 weight vectors `w₀, w₁, w₂`!)
    rcases rank_two_weylGroup_dihedral rootSystemA2 (hrank2 _) with ⟨n, hn_mem, ⟨e⟩⟩
    have hn2 : 2 ≤ n := by rcases hn_mem with rfl | rfl | rfl | rfl <;> omega
    -- The 3 fundamental-orbit weights in `ℝ²` permuted faithfully by `W(A₂)`:
    -- `u₀ = (1/2, √3/6)`, `u₁ = (-1/2, √3/6)`, `u₂ = (0, -√3/3)` (represented as `g2Vec a b / 3`
    -- for `(a, b) ∈ {(3, 1), (-3, 1), (0, -2)}`)!
    have hcard : Nat.card rootSystemA2.weylGroup ≤ 6 := by
      let U : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![g2Vec 3 1, g2Vec (-3) 1, g2Vec 0 (-2)]
      have hU_inj : Function.Injective U := by
        intro i j hij; fin_cases i <;> fin_cases j <;> try rfl
        all_goals
          exfalso
          have hEq := g2Vec_eq_iff.mp (by simpa [U] using hij)
          omega
      have hU_span : Submodule.span ℝ (Set.range U) = ⊤ := by
        rw [eq_top_iff, ← vec2_span_top (u := g2Vec 3 1) (v := g2Vec (-3) 1) (by
          have hs : Real.sqrt 3 ≠ 0 := by positivity
          simp only [g2Vec, vec2_apply_0, vec2_apply_1]; push_cast
          have : (3 : ℝ) / 2 * (1 * Real.sqrt 3 / 2) - 1 * Real.sqrt 3 / 2 * (-3 / 2) =
              3 * Real.sqrt 3 / 2 := by ring
          rw [this]; positivity)]
        apply Submodule.span_mono
        intro x hx; rcases hx with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
      have hU_pres : ∀ w : rootSystemA2.weylGroup, ∀ i : Fin 3, ∃ j : Fin 3, w.1 (U i) = U j := by
        rintro ⟨w, hw⟩
        induction hw using Subgroup.closure_induction with
        | mem g hg =>
          rcases hg with ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          intro i
          -- Check on integer coordinates `(3, 1), (-3, 1), (0, -2)`!
          let Ucoord : Fin 3 → ℤ × ℤ := ![(3, 1), (-3, 1), (0, -2)]
          have hcheck : ∀ p ∈ a2Coords, ∀ i : Fin 3,
              let q := Ucoord i
              let k := (2 * (q.1 * p.1 + 3 * q.2 * p.2)) / 4
              4 ∣ 2 * (q.1 * p.1 + 3 * q.2 * p.2) ∧
              ∃ j : Fin 3, (q.1 - k * p.1, q.2 - k * p.2) = Ucoord j := by decide
          rcases hcheck p hp i with ⟨hdvd, j, hj⟩
          refine ⟨j, ?_⟩
          have hp_norm : p.1 * p.1 + 3 * p.2 * p.2 = 4 := by
            have : ∀ p ∈ a2Coords, p.1 * p.1 + 3 * p.2 * p.2 = 4 := by decide
            exact this p hp
          have hUi : U i = g2Vec (Ucoord i).1 (Ucoord i).2 := by fin_cases i <;> rfl
          have hUj : U j = g2Vec (Ucoord j).1 (Ucoord j).2 := by fin_cases j <;> rfl
          rw [hUi, hUj, reflectionEquiv_apply, reflection_apply]
          let q := Ucoord i
          let k : ℤ := (2 * (q.1 * p.1 + 3 * q.2 * p.2)) / 4
          have hk_cast : cartanBracket (g2Vec q.1 q.2) (g2Vec p.1 p.2) = (k : ℝ) := by
            rw [cartanBracket, inner_g2Vec, inner_g2Vec, hp_norm]
            have hmul : k * 4 = 2 * (q.1 * p.1 + 3 * q.2 * p.2) := Int.ediv_mul_cancel hdvd
            have hmulR : (k : ℝ) * 4 = 2 * ((q.1 * p.1 + 3 * q.2 * p.2 : ℤ) : ℝ) := by
              exact_mod_cast hmul
            push_cast at hmulR ⊢; linarith
          rw [hk_cast, ← hj]
          apply vec2_ext
          · simp only [g2Vec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vec2_apply_0]
            push_cast; ring
          · simp only [g2Vec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vec2_apply_1]
            push_cast; ring
        | one => intro i; exact ⟨i, rfl⟩
        | mul a b _ _ ha hb =>
          intro i; rcases hb i with ⟨j, hj⟩; rcases ha j with ⟨k, hk⟩
          exact ⟨k, by change a (b (U i)) = U k; rw [hj, hk]⟩
        | inv a _ ha =>
          intro i
          -- `a` induces a bijection on `Fin 3`, hence surjective!
          let σ : Fin 3 → Fin 3 := fun j => (ha j).choose
          have hσ_spec : ∀ j, a (U j) = U (σ j) := fun j => (ha j).choose_spec
          have hσ_inj : Function.Injective σ := fun j₁ j₂ h =>
            hU_inj (a.injective (by rw [hσ_spec, hσ_spec, h]))
          rcases (Finite.injective_iff_bijective.mp hσ_inj).2 i with ⟨j, hj⟩
          exact ⟨j, by change a.symm (U i) = U j; rw [← hj, ← hσ_spec, a.symm_apply_apply]⟩
      -- Injection `rootSystemA2.weylGroup → Equiv.Perm (Fin 3)` (Wait: `Fin 3 → Fin 3` suffices,
      -- better `Equiv.Perm (Fin 3)` which has card `3! = 6`!)
      let φ : rootSystemA2.weylGroup → Equiv.Perm (Fin 3) := fun w =>
        Equiv.ofBijective (fun i => (hU_pres w i).choose)
          (Finite.injective_iff_bijective.mp fun i j h =>
            hU_inj (w.1.injective (by rw [(hU_pres w i).choose_spec, (hU_pres w j).choose_spec, h])))
      have hφ_inj : Function.Injective φ := by
        intro w₁ w₂ h
        apply Subtype.ext; apply LinearEquiv.toLinearMap_injective
        refine LinearMap.ext_on (s := Set.range U) hU_span ?_
        rintro _ ⟨i, rfl⟩
        have hi : (φ w₁) i = (φ w₂) i := congrArg (fun p => p i) h
        change w₁.1 (U i) = w₂.1 (U i)
        rw [(hU_pres w₁ i).choose_spec, (hU_pres w₂ i).choose_spec]
        exact congrArg U hi
      have : Fintype rootSystemA2.weylGroup := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      calc Fintype.card rootSystemA2.weylGroup ≤ Fintype.card (Equiv.Perm (Fin 3)) :=
            Fintype.card_le_of_injective φ hφ_inj
        _ = 6 := by decide
    have hα : g2Vec 2 0 ∈ rootSystemA2.Φ := ⟨(2, 0), by decide, rfl⟩
    have hβ : g2Vec (-1) 1 ∈ rootSystemA2.Φ := ⟨(-1, 1), by decide, rfl⟩
    have hord3 : ∃ g : rootSystemA2.weylGroup, orderOf g = 3 := by
      refine ⟨⟨reflectionEquiv _, rootSystemA2.reflectionEquiv_mem_weylGroup hα⟩ *
        ⟨reflectionEquiv _, rootSystemA2.reflectionEquiv_mem_weylGroup hβ⟩, ?_⟩
      exact (exercise_9_3 rootSystemA2 hα hβ
        (by intro h; have := (g2Vec_eq_iff.mp h).1; omega)
        (by intro h; have hneg : -g2Vec 2 0 = g2Vec (-2) 0 := by simp [g2Vec, vec2_neg]
            rw [hneg] at h; have := (g2Vec_eq_iff.mp h).1; omega)).2.1
        (by simp only [cartanBracket, inner_g2Vec]; norm_num)
    obtain ⟨rfl, ⟨e'⟩⟩ := dihedral_eq_of_order_and_card_le e hn2 (by norm_num) hord3 hcard
    exact ⟨⟨e'⟩, by rw [Nat.card_congr e'.toEquiv, Nat.card_eq_fintype_card, DihedralGroup.card]⟩
  · -- `B₂`: `W ≃* D₄`, order 8 (4 short roots of norm² = 1!)
    rcases rank_two_weylGroup_dihedral rootSystemB2 (hrank2 _) with ⟨n, hn_mem, ⟨e⟩⟩
    have hn2 : 2 ≤ n := by rcases hn_mem with rfl | rfl | rfl | rfl <;> omega
    let S : Finset (EuclideanSpace ℝ (Fin 2)) :=
      {vec2 1 0, vec2 (-1) 0, vec2 0 1, vec2 0 (-1)}
    have hcard : Nat.card rootSystemB2.weylGroup ≤ 8 := by
      refine le_trans (card_weylGroup_le_two_mul_orbit rootSystemB2 (hrank2 _)
        (v₀ := vec2 1 0) (by intro h; have := congrArg (fun v => v 0) h; norm_num at this) S ?_) ?_
      · intro w
        have hmem : w.1 (vec2 (1 : ℤ) (0 : ℤ)) ∈ rootSystemB2.Φ :=
          rootSystemB2.weylGroup_mapsTo w.2 _ ⟨(1, 0), by decide, rfl⟩
        rcases hmem with ⟨p, hp, hp_eq⟩
        dsimp only at hp_eq
        have hnorm : ⟪vec2 (p.1 : ℝ) (p.2 : ℝ), vec2 (p.1 : ℝ) (p.2 : ℝ)⟫ = 1 := by
          rw [hp_eq, rootSystemB2.weylGroup_inner w.2]; simp only [inner_vec2]; norm_num
        rw [inner_vec2] at hnorm
        have hnormZ : p.1 * p.1 + p.2 * p.2 = 1 := by exact_mod_cast hnorm
        have hcases : ∀ p ∈ b2Coords, p.1 * p.1 + p.2 * p.2 = 1 →
            p = (1, 0) ∨ p = (-1, 0) ∨ p = (0, 1) ∨ p = (0, -1) := by decide
        have hEq : w.1 (vec2 1 0) = vec2 (p.1 : ℝ) (p.2 : ℝ) := by
          simpa using hp_eq.symm
        rw [hEq]
        rcases hcases p hp hnormZ with rfl | rfl | rfl | rfl <;> simp [S]
      · have : S.card ≤ 4 := by
          calc S.card ≤ ({vec2 (-1) 0, vec2 0 1, vec2 0 (-1)} : Finset _).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({vec2 0 1, vec2 0 (-1)} : Finset _).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
            _ ≤ 2 + 1 + 1 := by gcongr; exact Finset.card_le_two
            _ = 4 := rfl
        omega
    have hα : vec2 (1 : ℤ) (0 : ℤ) ∈ rootSystemB2.Φ := ⟨(1, 0), by decide, rfl⟩
    have hβ : vec2 (-1 : ℤ) (1 : ℤ) ∈ rootSystemB2.Φ := ⟨(-1, 1), by decide, rfl⟩
    have hord4 : ∃ g : rootSystemB2.weylGroup, orderOf g = 4 := by
      refine ⟨⟨reflectionEquiv _, rootSystemB2.reflectionEquiv_mem_weylGroup hα⟩ *
        ⟨reflectionEquiv _, rootSystemB2.reflectionEquiv_mem_weylGroup hβ⟩, ?_⟩
      exact (exercise_9_3 rootSystemB2 hα hβ
        (by intro h; have := congrArg (fun v => v 1) h; norm_num at this)
        (by intro h; have := congrArg (fun v => v 1) h; norm_num at this)).2.2.1
        (by simp only [cartanBracket, inner_vec2]; norm_num)
    obtain ⟨rfl, ⟨e'⟩⟩ := dihedral_eq_of_order_and_card_le e hn2 (by norm_num) hord4 hcard
    exact ⟨⟨e'⟩, by rw [Nat.card_congr e'.toEquiv, Nat.card_eq_fintype_card, DihedralGroup.card]⟩
  · -- `G₂`: `W ≃* D₆`, order 12 (6 short roots of norm² = 1!)
    rcases rank_two_weylGroup_dihedral rootSystemG2 (hrank2 _) with ⟨n, hn_mem, ⟨e⟩⟩
    have hn2 : 2 ≤ n := by rcases hn_mem with rfl | rfl | rfl | rfl <;> omega
    let S : Finset (EuclideanSpace ℝ (Fin 2)) :=
      a2Coords.image (fun p => g2Vec p.1 p.2)
    have hcard : Nat.card rootSystemG2.weylGroup ≤ 12 := by
      refine le_trans (card_weylGroup_le_two_mul_orbit rootSystemG2 (hrank2 _)
        (v₀ := g2Vec 2 0) (by intro h; have := congrArg (fun v => v 0) h; simp [g2Vec] at this) S ?_) ?_
      · intro w
        have hmem : w.1 (g2Vec 2 0) ∈ rootSystemG2.Φ :=
          rootSystemG2.weylGroup_mapsTo w.2 _ ⟨(2, 0), by decide, rfl⟩
        rcases hmem with ⟨p, hp, hp_eq⟩
        dsimp only at hp_eq
        have hnorm : ⟪g2Vec p.1 p.2, g2Vec p.1 p.2⟫ = 1 := by
          rw [hp_eq, rootSystemG2.weylGroup_inner w.2]; simp only [inner_g2Vec]; norm_num
        rw [inner_g2Vec] at hnorm
        have hnormZ : p.1 * p.1 + 3 * p.2 * p.2 = 4 := by
          have : ((p.1 * p.1 + 3 * p.2 * p.2 : ℤ) : ℝ) = 4 := by linarith
          exact_mod_cast this
        have hshort : ∀ p ∈ g2Coords, p.1 * p.1 + 3 * p.2 * p.2 = 4 → p ∈ a2Coords := by decide
        rw [← hp_eq]
        exact Finset.mem_image.mpr ⟨p, hshort p hp hnormZ, rfl⟩
      · have hScard : S.card ≤ 6 := le_trans Finset.card_image_le (by decide)
        omega
    have hα : g2Vec 2 0 ∈ rootSystemG2.Φ := ⟨(2, 0), by decide, rfl⟩
    have hβ : g2Vec (-3) 1 ∈ rootSystemG2.Φ := ⟨(-3, 1), by decide, rfl⟩
    have hord6 : ∃ g : rootSystemG2.weylGroup, orderOf g = 6 := by
      refine ⟨⟨reflectionEquiv _, rootSystemG2.reflectionEquiv_mem_weylGroup hα⟩ *
        ⟨reflectionEquiv _, rootSystemG2.reflectionEquiv_mem_weylGroup hβ⟩, ?_⟩
      exact (exercise_9_3 rootSystemG2 hα hβ
        (by intro h; have := (g2Vec_eq_iff.mp h).1; omega)
        (by intro h; have hneg : -g2Vec 2 0 = g2Vec (-2) 0 := by simp [g2Vec, vec2_neg]
            rw [hneg] at h; have := (g2Vec_eq_iff.mp h).1; omega)).2.2.2
        (by simp only [cartanBracket, inner_g2Vec]; norm_num)
    obtain ⟨rfl, ⟨e'⟩⟩ := dihedral_eq_of_order_and_card_le e hn2 (by norm_num) hord6 hcard
    exact ⟨⟨e'⟩, by rw [Nat.card_congr e'.toEquiv, Nat.card_eq_fintype_card, DihedralGroup.card]⟩
  · -- Any rank-2 root system has Weyl group `D₂, D₃, D₄,` or `D₆`.
    intro E _ _ _ R hrank
    rcases rank_two_weylGroup_dihedral R hrank with ⟨n, hn, he⟩
    rcases hn with rfl | rfl | rfl | rfl
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (Or.inl he))
    · exact Or.inr (Or.inr (Or.inr he))

end Ex9_4

/-! ## Exercise 9.5 (p. 46) -/

/-- **Exercise 9.5** (Humphreys §9, p. 46):
Examples where `α - β ∈ Φ` even though `(α, β) ≤ 0`:
1. In `B₂` with `(α, β) = 0`: `α = (1, 0)`, `β = (0, -1)`, `α - β = (1, 1) ∈ B₂`.
2. In `G₂` with `(α, β) < 0`: `α = g2Vec 2 0`, `β = g2Vec (-1) 1`, `α - β = g2Vec 3 (-1) ∈ G₂`. -/
theorem exercise_9_5 :
    (∃ α ∈ rootSystemB2.Φ, ∃ β ∈ rootSystemB2.Φ, ⟪α, β⟫ = 0 ∧ α - β ∈ rootSystemB2.Φ) ∧
    (∃ α ∈ rootSystemG2.Φ, ∃ β ∈ rootSystemG2.Φ, ⟪α, β⟫ < 0 ∧ α - β ∈ rootSystemG2.Φ) := by
  constructor
  · refine ⟨vec2 (1 : ℤ) (0 : ℤ), ⟨(1, 0), by decide, rfl⟩,
      vec2 (0 : ℤ) (-1 : ℤ), ⟨(0, -1), by decide, rfl⟩,
      by simp only [inner_vec2]; norm_num, ?_⟩
    refine ⟨(1, 1), by decide, ?_⟩
    apply vec2_ext <;> simp [vec2_sub]
  · refine ⟨g2Vec 2 0, ⟨(2, 0), by decide, rfl⟩,
      g2Vec (-1) 1, ⟨(-1, 1), by decide, rfl⟩,
      by simp only [inner_g2Vec]; norm_num, ?_⟩
    refine ⟨(3, -1), by decide, ?_⟩
    apply vec2_ext <;> simp [g2Vec, vec2_sub] <;> ring

/-! ## Exercise 9.6 (p. 46) -/

/-- **Exercise 9.6** (Humphreys §9, p. 46):
`W` is a normal subgroup of `Aut Φ`. -/
theorem exercise_9_6 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : HumphreysRootSystem E) :
    (∀ τ ∈ R.autGroup, ∀ w ∈ R.weylGroup, τ * w * τ⁻¹ ∈ R.weylGroup) ∧
    (R.weylGroup.subgroupOf R.autGroup).Normal := by
  have hconj : ∀ τ ∈ R.autGroup, ∀ w ∈ R.weylGroup, τ * w * τ⁻¹ ∈ R.weylGroup := by
    intro τ hτ w hw
    induction hw using Subgroup.closure_induction with
    | mem g hg =>
      rcases hg with ⟨α, hα, rfl⟩
      rw [(R.lemma_9_2 τ hτ).1 α hα]
      exact R.reflectionEquiv_mem_weylGroup (hτ α hα)
    | one => simp [R.weylGroup.one_mem]
    | mul a b _ _ ha hb =>
      have : τ * (a * b) * τ⁻¹ = (τ * a * τ⁻¹) * (τ * b * τ⁻¹) := by group
      rw [this]; exact R.weylGroup.mul_mem ha hb
    | inv a _ ha =>
      have : τ * a⁻¹ * τ⁻¹ = (τ * a * τ⁻¹)⁻¹ := by group
      rw [this]; exact R.weylGroup.inv_mem ha
  refine ⟨hconj, ⟨?_⟩⟩
  intro w hw τ
  exact hconj τ.1 τ.2 w.1 hw

/-! ## Exercise 9.7 (p. 46) -/

/-- **Exercise 9.7** (Humphreys §9, p. 46):
1. For `α, β ∈ Φ` spanning `E' = span ℝ {α, β}`, `E' ∩ Φ` is a root system in `E'`;
2. `(ℤα + ℤβ) ∩ Φ` is a root system in `E'`;
3. These need NOT coincide (witnessed in `B₂` by `α = (1, 1), β = (1, -1)` and `(1, 0)`);
4. More generally, any nonempty subset `Φ' ⊆ Φ` with `Φ' = -Φ'` and closed under root sums
   (`α, β ∈ Φ', α + β ∈ Φ → α + β ∈ Φ'`) is a root system in `span ℝ Φ'`. -/
theorem exercise_9_7 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : HumphreysRootSystem E) :
    (∀ α ∈ R.Φ, ∀ β ∈ R.Φ,
      let E' : Submodule ℝ E := Submodule.span ℝ ({α, β} : Set E)
      Nonempty { R' : HumphreysRootSystem E' // R'.Φ = (E'.subtype) ⁻¹' (E' ∩ R.Φ) }) ∧
    (∀ α ∈ R.Φ, ∀ β ∈ R.Φ,
      let E' : Submodule ℝ E := Submodule.span ℝ ({α, β} : Set E)
      let L : Set E := {v | ∃ a b : ℤ, v = (a : ℝ) • α + (b : ℝ) • β}
      Nonempty { R' : HumphreysRootSystem E' // R'.Φ = (E'.subtype) ⁻¹' (R.Φ ∩ L) }) ∧
    (∃ α ∈ rootSystemB2.Φ, ∃ β ∈ rootSystemB2.Φ,
      let E' : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ ({α, β} : Set _)
      let L : Set (EuclideanSpace ℝ (Fin 2)) := {v | ∃ a b : ℤ, v = (a : ℝ) • α + (b : ℝ) • β}
      (rootSystemB2.Φ ∩ L) ≠ ((E' : Set _) ∩ rootSystemB2.Φ)) ∧
    (∀ (Φ' : Set E), Φ' ⊆ R.Φ → Φ'.Nonempty → (∀ x ∈ Φ', -x ∈ Φ') →
      (∀ x ∈ Φ', ∀ y ∈ Φ', x + y ∈ R.Φ → x + y ∈ Φ') →
      let E' : Submodule ℝ E := Submodule.span ℝ Φ'
      Nonempty { R' : HumphreysRootSystem E' // R'.Φ = (E'.subtype) ⁻¹' Φ' }) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: `E' ∩ Φ`
    intro α hα β hβ E'
    refine ⟨⟨mkSubspaceRootSystem R ((E' : Set E) ∩ R.Φ) Set.inter_subset_right E' ?_ ?_, rfl⟩⟩
    · apply le_antisymm
      · exact Submodule.span_le.mpr Set.inter_subset_left
      · refine Submodule.span_le.mpr ?_
        rintro x (rfl | rfl)
        · exact Submodule.subset_span ⟨Submodule.subset_span (by simp), hα⟩
        · exact Submodule.subset_span ⟨Submodule.subset_span (by simp), hβ⟩
    · rintro u ⟨huE', huΦ⟩ v ⟨hvE', hvΦ⟩
      refine ⟨?_, R.reflection_mapsTo u huΦ v hvΦ⟩
      rw [reflection_apply]
      exact E'.sub_mem hvE' (E'.smul_mem _ huE')
  · -- Part 2: `(ℤα + ℤβ) ∩ Φ`
    intro α hα β hβ E' L
    refine ⟨⟨mkSubspaceRootSystem R (R.Φ ∩ L) Set.inter_subset_left E' ?_ ?_, rfl⟩⟩
    · apply le_antisymm
      · refine Submodule.span_le.mpr ?_
        rintro v ⟨_, a, b, rfl⟩
        exact E'.add_mem (E'.smul_mem _ (Submodule.subset_span (by simp)))
          (E'.smul_mem _ (Submodule.subset_span (by simp)))
      · refine Submodule.span_le.mpr ?_
        rintro x (rfl | rfl)
        · exact Submodule.subset_span ⟨hα, 1, 0, by simp⟩
        · exact Submodule.subset_span ⟨hβ, 0, 1, by simp⟩
    · rintro u ⟨huΦ, a₁, b₁, rfl⟩ v ⟨hvΦ, a₂, b₂, rfl⟩
      refine ⟨R.reflection_mapsTo _ huΦ _ hvΦ, ?_⟩
      rcases R.pairing_int _ huΦ _ hvΦ with ⟨m, hm⟩
      refine ⟨a₂ - m * a₁, b₂ - m * b₁, ?_⟩
      rw [reflection_apply, hm]
      push_cast; module
  · -- Part 3: Counterexample in `B₂` (`α = (1, 1), β = (1, -1)`): `(1, 0) ∈ E' ∩ B₂ \ (ℤα + ℤβ)`!
    refine ⟨vec2 (1 : ℤ) (1 : ℤ), ⟨(1, 1), by decide, rfl⟩,
      vec2 (1 : ℤ) (-1 : ℤ), ⟨(1, -1), by decide, rfl⟩, ?_⟩
    intro E' L hEq
    have hv : vec2 (1 : ℤ) (0 : ℤ) ∈ (E' : Set _) ∩ rootSystemB2.Φ := by
      refine ⟨?_, ⟨(1, 0), by decide, rfl⟩⟩
      have htop : E' = ⊤ := vec2_span_top (by simp; norm_num)
      rw [htop]; trivial
    rw [← hEq] at hv
    rcases hv.2 with ⟨a, b, hab⟩
    have h0 := congrArg (fun v => v 0) hab
    have h1 := congrArg (fun v => v 1) hab
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_apply_0, vec2_apply_1,
      Int.cast_one, Int.cast_zero, Int.cast_neg] at h0 h1
    have hsum : ((a + b : ℤ) : ℝ) = 1 := by push_cast; linarith
    have hdiff : ((a - b : ℤ) : ℝ) = 0 := by push_cast; linarith
    have hsumZ : a + b = 1 := by exact_mod_cast hsum
    have hdiffZ : a - b = 0 := by exact_mod_cast hdiff
    omega
  · -- Part 4: Closed symmetric nonempty subset `Φ' ⊆ Φ`
    intro Φ' hsub _ hneg hadd E'
    refine ⟨⟨mkSubspaceRootSystem R Φ' hsub E' rfl ?_, rfl⟩⟩
    intro α hα β hβ
    have hαΦ := hsub hα
    have hβΦ := hsub hβ
    by_cases h1 : β = α
    · rw [h1, reflection_self (R.ne_zero hαΦ)]; exact hneg α hα
    by_cases h2 : β = -α
    · rw [h2, map_neg, reflection_self (R.ne_zero hαΦ), neg_neg]; exact hα
    -- Nonproportional: step along the unbroken `α`-string from `β` to `σ_α(β) = β - m α`!
    rcases R.pairing_int α hαΦ β hβΦ with ⟨m, hm⟩
    have hstr := R.rootString_sub_eq_cartanBracket hαΦ hβΦ h1 h2
    have hstep_pos : ∀ {u v : E} (hu : u ∈ Φ') (hv : v ∈ Φ') (hvu : v ≠ u) (hvneg : v ≠ -u)
        (k : ℕ), (k : ℝ) = cartanBracket v u → reflection u v ∈ Φ' := by
      intro u v hu hv hvu hvneg k hk
      have huΦ := hsub hu
      have hvΦ := hsub hv
      have hstr' := (R.rootString_sub_eq_cartanBracket huΦ hvΦ hvu hvneg).1
      rw [← hk] at hstr'
      have hk_le_r : k ≤ R.rootStringR u v := by
        have : (R.rootStringR u v : ℤ) - (R.rootStringQ u v : ℤ) = (k : ℤ) := by
          exact_mod_cast hstr'
        omega
      -- Prove by induction on `j ≤ k` that `v - j • u ∈ Φ'`:
      have hind : ∀ j : ℕ, j ≤ k → v - (j : ℝ) • u ∈ Φ' := by
        intro j hj
        induction j with
        | zero => simpa using hv
        | succ d ih =>
          have hd_mem : v - (d : ℝ) • u ∈ Φ' := ih (by omega)
          have hnext_Φ : (v - (d : ℝ) • u) + (-u) ∈ R.Φ := by
            have heq : (v - (d : ℝ) • u) + (-u) = v + ((-(d + 1 : ℕ) : ℤ) : ℝ) • u := by
              push_cast; module
            rw [heq]
            exact R.rootString_unbroken huΦ hvΦ hvu hvneg (by omega) (by omega)
          have hnext := hadd _ hd_mem (-u) (hneg u hu) hnext_Φ
          have heq : (v - (d : ℝ) • u) + (-u) = v - ((d + 1 : ℕ) : ℝ) • u := by push_cast; module
          rwa [heq] at hnext
      rw [reflection_apply, ← hk]
      exact hind k (le_refl k)
    rcases le_or_gt 0 m with hm0 | hm0
    · lift m to ℕ using hm0
      exact hstep_pos hα hβ h1 h2 m (by simpa using hm.symm)
    · have hm' : 0 ≤ -m := by omega
      lift -m to ℕ using hm' with k hk
      have hbr_neg : (k : ℝ) = cartanBracket β (-α) := by
        rw [cartanBracket_neg_right, hm]
        exact_mod_cast hk
      have hres := hstep_pos (hneg α hα) hβ h2 (by simpa using h1) k hbr_neg
      rwa [reflection_neg] at hres

/-! ## Exercise 9.8 (p. 46) -/

/-- **Exercise 9.8** (Humphreys §9, p. 46):
Compute all root strings in `G₂` (for every nonproportional pair `p, q ∈ g2Coords`) and verify
`r - q = ⟨β, α⟩` along with exact string lengths `r + q + 1 ∈ {1, 2, 3, 4}`. -/
theorem exercise_9_8 :
    ∀ p ∈ g2Coords, ∀ q ∈ g2Coords, q ≠ p → q ≠ (-p.1, -p.2) →
      let α := g2Vec p.1 p.2
      let β := g2Vec q.1 q.2
      let r := rootSystemG2.rootStringR α β
      let s := rootSystemG2.rootStringQ α β
      ((r : ℤ) - (s : ℤ) : ℝ) = cartanBracket β α ∧
      r + s + 1 ≤ 4 ∧
      (∀ i : ℤ, -(r : ℤ) ≤ i → i ≤ (s : ℤ) → β + (i : ℝ) • α ∈ rootSystemG2.Φ) := by
  intro p hp q hq hqp hqneg
  have hα : g2Vec p.1 p.2 ∈ rootSystemG2.Φ := ⟨p, hp, rfl⟩
  have hβ : g2Vec q.1 q.2 ∈ rootSystemG2.Φ := ⟨q, hq, rfl⟩
  have hne : g2Vec q.1 q.2 ≠ g2Vec p.1 p.2 := fun h =>
    hqp (Prod.ext (g2Vec_eq_iff.mp h).1 (g2Vec_eq_iff.mp h).2)
  have hneg : g2Vec q.1 q.2 ≠ -g2Vec p.1 p.2 := by
    intro h
    have hn : -g2Vec p.1 p.2 = g2Vec (-p.1) (-p.2) := by
      apply vec2_ext <;> simp [g2Vec, vec2_neg, neg_div]
    rw [hn] at h
    exact hqneg (Prod.ext (g2Vec_eq_iff.mp h).1 (g2Vec_eq_iff.mp h).2)
  exact ⟨(rootSystemG2.rootString_sub_eq_cartanBracket hα hβ hne hneg).1,
    rootSystemG2.rootString_length_le_four hα hβ hne hneg,
    fun i hlo hhi => rootSystemG2.rootString_unbroken hα hβ hne hneg hlo hhi⟩

/-! ## Exercise 9.9 (p. 46) -/

/-- Coordinates of Figure 2 (`BC₂`) in `ℤ²`: 12 roots `{±e₀, ±e₁, ±2e₀, ±2e₁, ±(e₀ ± e₁)}`. -/
def bc2Coords : Finset (ℤ × ℤ) :=
  {(1, 0), (-1, 0), (0, 1), (0, -1), (2, 0), (-2, 0), (0, 2), (0, -2),
   (1, 1), (-1, -1), (-1, 1), (1, -1)}

/-- Figure 2 (p. 46): the rank-2 non-reduced root system `BC₂` satisfying `(R1), (R3), (R4)`
and failing `(R2)` (since both `e₀` and `2e₀` are roots). -/
def nonReducedBC2 : NonReducedRootSystem (EuclideanSpace ℝ (Fin 2)) where
  Φ := (fun p : ℤ × ℤ => vec2 (p.1 : ℝ) (p.2 : ℝ)) '' (bc2Coords : Set (ℤ × ℤ))
  finite := bc2Coords.finite_toSet.image _
  span_eq_top := by
    rw [eq_top_iff, ← vec2_span_top (u := vec2 1 0) (v := vec2 0 1) (by norm_num)]
    apply Submodule.span_mono
    rintro x (rfl | rfl)
    · exact ⟨(1, 0), by decide, by simp⟩
    · exact ⟨(0, 1), by decide, by simp⟩
  zero_notMem := by
    rintro ⟨p, hp, hzero⟩
    dsimp only at hzero
    rw [vec2_zero, vec2_eq_iff] at hzero
    have h1 : p.1 = 0 := by exact_mod_cast hzero.1
    have h2 : p.2 = 0 := by exact_mod_cast hzero.2
    have hnz : ∀ q ∈ bc2Coords, q.1 * q.1 + q.2 * q.2 ≠ 0 := by decide
    exact hnz p hp (by rw [h1, h2]; norm_num)
  reflection_mapsTo := by
    have hnz : ∀ p ∈ bc2Coords, p.1 * p.1 + p.2 * p.2 ≠ 0 := by decide
    have hdvd : ∀ p ∈ bc2Coords, ∀ q ∈ bc2Coords,
        (p.1 * p.1 + p.2 * p.2) ∣ 2 * (q.1 * p.1 + q.2 * p.2) := by decide
    have hrefl : ∀ p ∈ bc2Coords, ∀ q ∈ bc2Coords,
        let k := (2 * (q.1 * p.1 + q.2 * p.2)) / (p.1 * p.1 + p.2 * p.2)
        (q.1 - k * p.1, q.2 - k * p.2) ∈ bc2Coords := by decide
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    let k : ℤ := (2 * (q.1 * p.1 + q.2 * p.2)) / (p.1 * p.1 + p.2 * p.2)
    have hposR : ((p.1 * p.1 + p.2 * p.2 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (hnz p hp)
    have hk_mulR : (k : ℝ) * ((p.1 * p.1 + p.2 * p.2 : ℤ) : ℝ) =
        2 * ((q.1 * p.1 + q.2 * p.2 : ℤ) : ℝ) := by
      exact_mod_cast Int.ediv_mul_cancel (hdvd p hp q hq)
    have hk_cast : cartanBracket (vec2 q.1 q.2) (vec2 p.1 p.2) = (k : ℝ) := by
      rw [cartanBracket, inner_vec2, inner_vec2]
      push_cast at hk_mulR hposR
      rw [div_eq_iff hposR]; linarith
    refine ⟨(q.1 - k * p.1, q.2 - k * p.2), hrefl p hp q hq, ?_⟩
    rw [reflection_apply, hk_cast]
    apply vec2_ext <;> simp [vec2_smul, vec2_sub]
  pairing_int := by
    have hnz : ∀ p ∈ bc2Coords, p.1 * p.1 + p.2 * p.2 ≠ 0 := by decide
    have hdvd : ∀ p ∈ bc2Coords, ∀ q ∈ bc2Coords,
        (p.1 * p.1 + p.2 * p.2) ∣ 2 * (q.1 * p.1 + q.2 * p.2) := by decide
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    let k : ℤ := (2 * (q.1 * p.1 + q.2 * p.2)) / (p.1 * p.1 + p.2 * p.2)
    refine ⟨k, ?_⟩
    have hposR : ((p.1 * p.1 + p.2 * p.2 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (hnz p hp)
    have hk_mulR : (k : ℝ) * ((p.1 * p.1 + p.2 * p.2 : ℤ) : ℝ) =
        2 * ((q.1 * p.1 + q.2 * p.2 : ℤ) : ℝ) := by
      exact_mod_cast Int.ediv_mul_cancel (hdvd p hp q hq)
    rw [cartanBracket, inner_vec2, inner_vec2]
    push_cast at hk_mulR hposR
    rw [div_eq_iff hposR]; linarith

/-- **Exercise 9.9** (Humphreys §9, p. 46):
Let `Φ` satisfy `(R1), (R3), (R4)` (a `NonReducedRootSystem E`).
1. The only possible multiples of `α ∈ Φ` in `Φ` are `±(1/2)α, ±α, ±2α`.
2. `{α ∈ Φ | 2 • α ∉ Φ}` is a (reduced) `HumphreysRootSystem E`.
3. `BC₂` (`nonReducedBC2`, Figure 2) satisfies `(R1), (R3), (R4)` and contains both `e₀` and `2e₀`. -/
theorem exercise_9_9 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : NonReducedRootSystem E) :
    (∀ α ∈ R.Φ, ∀ c : ℝ, c • α ∈ R.Φ →
      c = 1 / 2 ∨ c = -(1 / 2) ∨ c = 1 ∨ c = -1 ∨ c = 2 ∨ c = -2) ∧
    Nonempty { Rred : HumphreysRootSystem E // Rred.Φ = {α ∈ R.Φ | (2 : ℝ) • α ∉ R.Φ} } ∧
    (vec2 1 0 ∈ nonReducedBC2.Φ ∧ (2 : ℝ) • vec2 1 0 ∈ nonReducedBC2.Φ) := by
  have hmult : ∀ α ∈ R.Φ, ∀ c : ℝ, c • α ∈ R.Φ →
      c = 1 / 2 ∨ c = -(1 / 2) ∨ c = 1 ∨ c = -1 ∨ c = 2 ∨ c = -2 := by
    intro α hα c hc
    have hα0 := R.ne_zero hα
    have hc0 : c ≠ 0 := by intro h0; subst h0; rw [zero_smul] at hc; exact R.zero_notMem hc
    rcases R.pairing_int α hα (c • α) hc with ⟨m, hm⟩
    rcases R.pairing_int (c • α) hc α hα with ⟨n, hn⟩
    rw [cartanBracket_smul_left, cartanBracket_self hα0] at hm
    rw [cartanBracket_smul_right hc0, cartanBracket_self hα0] at hn
    have hmn : m * n = 4 := by
      have : (m : ℝ) * (n : ℝ) = 4 := by
        rw [← hm, ← hn]; field_simp [hc0]; ring
      exact_mod_cast this
    have hm_cases : m = 1 ∨ m = -1 ∨ m = 2 ∨ m = -2 ∨ m = 4 ∨ m = -4 := by
      have hm_dvd : m ∣ 4 := ⟨n, hmn.symm⟩
      have hnat : m.natAbs ∣ 4 := Int.natAbs_dvd_natAbs.mpr hm_dvd
      have hle : m.natAbs ≤ 4 := Nat.le_of_dvd (by norm_num) hnat
      have hpos : m.natAbs ≠ 0 := by
        intro h0
        have hm0 : m = 0 := Int.natAbs_eq_zero.mp h0
        rw [hm0, zero_mul] at hmn; omega
      interval_cases ha : m.natAbs
      · exact absurd rfl hpos
      · rcases Int.natAbs_eq m with h | h <;> rw [ha] at h <;> omega
      · rcases Int.natAbs_eq m with h | h <;> rw [ha] at h <;> omega
      · omega
      · rcases Int.natAbs_eq m with h | h <;> rw [ha] at h <;> omega
    rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · left; norm_num at hm; linarith
    · right; left; norm_num at hm; linarith
    · right; right; left; norm_num at hm; linarith
    · right; right; right; left; norm_num at hm; linarith
    · right; right; right; right; left; norm_num at hm; linarith
    · right; right; right; right; right; norm_num at hm; linarith
  refine ⟨hmult, ⟨⟨{
    Φ := {α ∈ R.Φ | (2 : ℝ) • α ∉ R.Φ}
    finite := R.finite.subset (fun _ h => h.1)
    span_eq_top := by
      rw [eq_top_iff, ← R.span_eq_top, Submodule.span_le]
      intro α hα
      by_cases h2 : (2 : ℝ) • α ∈ R.Φ
      · have h4 : (2 : ℝ) • ((2 : ℝ) • α) ∉ R.Φ := by
          intro hmem
          rw [smul_smul] at hmem
          rcases hmult α hα 4 (by simpa [show (2 : ℝ) * 2 = 4 by norm_num] using hmem) with
              h | h | h | h | h | h <;> norm_num at h
        have hmem : (2 : ℝ) • α ∈ Submodule.span ℝ {α ∈ R.Φ | (2 : ℝ) • α ∉ R.Φ} :=
          Submodule.subset_span ⟨h2, h4⟩
        have hα_eq : α = (2 : ℝ)⁻¹ • ((2 : ℝ) • α) := by rw [smul_smul]; norm_num
        rw [hα_eq]
        exact Submodule.smul_mem _ _ hmem
      · exact Submodule.subset_span ⟨hα, h2⟩
    zero_notMem := fun h => R.zero_notMem h.1
    reduced := by
      rintro α ⟨hα, h2α⟩ c ⟨hc, h2c⟩
      rcases hmult α hα c hc with rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; apply h2c; rw [smul_smul]; norm_num; exact hα
      · exfalso; apply h2c; rw [smul_smul]; norm_num; exact R.neg_mem hα
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hc h2α
      · exfalso; apply h2α
        have := R.neg_mem hc
        simpa [neg_smul] using this
    reflection_mapsTo := by
      rintro α ⟨hα, _⟩ β ⟨hβ, h2β⟩
      refine ⟨R.reflection_mapsTo α hα β hβ, fun h2 => h2β ?_⟩
      have h1 := R.reflection_mapsTo α hα _ h2
      rw [map_smul, reflection_involutive] at h1
      exact h1
    pairing_int := fun α hα β hβ => R.pairing_int α hα.1 β hβ.1 }, rfl⟩⟩, ?_⟩
  exact ⟨⟨(1, 0), by decide, by simp⟩,
    ⟨(2, 0), by decide, by apply vec2_ext <;> simp [vec2_smul]⟩⟩

/-! ## Exercise 9.10 (p. 47) -/

/-- Helper for Exercise 9.10: for nonproportional `α, β ∈ Φ`, if `α + β ∈ Φ` and `‖α‖ = ‖β‖`,
then the upward string lengths coincide (`rootStringQ α β = rootStringQ β α`) and
`rootStringR α β = rootStringR β α`. -/
private lemma rootString_symm_of_norm_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : HumphreysRootSystem E) {α β : E}
    (hα : α ∈ R.Φ) (hβ : β ∈ R.Φ) (hne : β ≠ α) (hneg : β ≠ -α)
    (hnorm : ⟪α, α⟫ = ⟪β, β⟫) :
    R.rootStringQ α β = R.rootStringQ β α ∧ R.rootStringR α β = R.rootStringR β α := by
  have hα0 := R.ne_zero hα
  have hβ0 := R.ne_zero hβ
  have hαp : 0 < ⟪α, α⟫ := real_inner_self_pos.mpr hα0
  have hbr_eq : cartanBracket β α = cartanBracket α β := by
    simp only [cartanBracket, hnorm, real_inner_comm]
  have hlen : ‖α‖ ≤ ‖β‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, hnorm]
  -- Helper: show `q₁ = q₂` implies `r₁ = r₂` via `r - q = ⟨β, α⟩ = ⟨α, β⟩ = r' - q'`!
  have hr_of_hq : R.rootStringQ α β = R.rootStringQ β α →
      R.rootStringR α β = R.rootStringR β α := by
    intro hq
    have h1 := (R.rootString_sub_eq_cartanBracket hα hβ hne hneg).1
    have h2 := (R.rootString_sub_eq_cartanBracket hβ hα hne.symm (fun h => hneg (by rw [h, neg_neg]))).1
    rw [hbr_eq, ← h2] at h1
    have hZ : (R.rootStringR α β : ℤ) - (R.rootStringQ α β : ℤ) =
        (R.rootStringR β α : ℤ) - (R.rootStringQ β α : ℤ) := by exact_mod_cast h1
    omega
  -- Check `q(α, β) = q(β, α)` across the 3 equal-length rows of Table 1 (`m ∈ {0, 1, -1}`):
  have hq_eq : R.rootStringQ α β = R.rootStringQ β α := by
    have hq_iff_mem : ∀ {u v : E} (hu : u ∈ R.Φ) (hv : v ∈ R.Φ) (hvu : v ≠ u) (hvneg : v ≠ -u)
        (k : ℕ), (∀ j : ℕ, j ≤ k → v + (j : ℝ) • u ∈ R.Φ) →
        v + ((k + 1 : ℕ) : ℝ) • u ∉ R.Φ → R.rootStringQ u v = k := by
      intro u v hu hv hvu hvneg k hmem hnot
      have hge : k ≤ R.rootStringQ u v := by
        have := R.le_rootStringQ_of_mem hu hv (i := (k : ℤ)) (by simpa using hmem k (le_refl k))
        omega
      have hle : R.rootStringQ u v ≤ k := by
        by_contra hgt
        push Not at hgt
        have := R.rootString_unbroken hu hv hvu hvneg (i := ((k + 1 : ℕ) : ℤ)) (by omega) (by omega)
        exact hnot (by simpa using this)
      omega
    rcases R.table_9_4 hα hβ hne hneg hlen with h | h | h | h | h | h | h
    · -- `⟨α, β⟩ = 0`, `⟨β, α⟩ = 0`: `⟪α, β⟫ = 0`.
      have h0 : ⟪α, β⟫ = 0 := (cartanBracket_eq_zero_iff hβ0).mp h.1
      have hnot2 : ∀ {u v : E}, u ∈ R.Φ → v ∈ R.Φ → ⟪u, u⟫ = ⟪v, v⟫ → ⟪u, v⟫ = 0 →
          v + (2 : ℝ) • u ∉ R.Φ := by
        intro u v hu hv huv_n huv0 hmem
        have hvu0 : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact huv0
        have hinner : ⟪v + (2 : ℝ) • u, u⟫ = 2 * ⟪u, u⟫ := by
          simp only [inner_add_left, real_inner_smul_left, hvu0]; ring
        have hsq : ⟪v + (2 : ℝ) • u, v + (2 : ℝ) • u⟫ = 5 * ⟪u, u⟫ := by
          simp only [inner_add_left, inner_add_right, real_inner_smul_left,
            real_inner_smul_right, hvu0, huv0, ← huv_n]; ring
        have hup : 0 < ⟪u, u⟫ := real_inner_self_pos.mpr (R.ne_zero hu)
        -- `⟨v + 2u, u⟩ = 4`! Impossible since `v + 2u ≠ ±u` (otherwise `v` proportional to `u`).
        have hbr : cartanBracket (v + (2 : ℝ) • u) u = 4 := by
          rw [cartanBracket, hinner]; field_simp [hup.ne']; ring
        have hnp1 : v + (2 : ℝ) • u ≠ u := by
          intro heq
          have hv_eq : v = (-1 : ℝ) • u := by
            have := congrArg (fun x => x - (2 : ℝ) • u) heq
            simp only [add_sub_cancel_right] at this; rw [this]; module
          rw [hv_eq, real_inner_smul_right] at huv0; linarith
        have hnp2 : v + (2 : ℝ) • u ≠ -u := by
          intro heq
          have hv_eq : v = (-3 : ℝ) • u := by
            have := congrArg (fun x => x - (2 : ℝ) • u) heq
            simp only [add_sub_cancel_right] at this; rw [this]; module
          rw [hv_eq, real_inner_smul_right] at huv0; linarith
        rcases le_total ‖u‖ ‖v + (2 : ℝ) • u‖ with hle' | hle'
        · rcases R.table_9_4 hu hmem hnp1 hnp2 hle' with t | t | t | t | t | t | t <;> linarith [t.2.1]
        · rcases R.table_9_4 hmem hu hnp1.symm (fun h => hnp2 (neg_eq_iff_eq_neg.mp h.symm)) hle' with
              t | t | t | t | t | t | t <;> linarith [t.1]
      by_cases hab : α + β ∈ R.Φ
      · have hq1 : R.rootStringQ α β = 1 :=
          hq_iff_mem hα hβ hne hneg 1 (fun j hj => by
            interval_cases j
            · simpa using hβ
            · simpa [add_comm] using hab)
            (by simpa using hnot2 hα hβ hnorm h0)
        have hq2 : R.rootStringQ β α = 1 :=
          hq_iff_mem hβ hα hne.symm (fun h => hneg (by rw [h, neg_neg])) 1 (fun j hj => by
            interval_cases j
            · simpa using hα
            · simpa using hab)
            (by simpa using hnot2 hβ hα hnorm.symm (by rwa [real_inner_comm]))
        rw [hq1, hq2]
      · have hq1 : R.rootStringQ α β = 0 :=
          hq_iff_mem hα hβ hne hneg 0 (fun j hj => by interval_cases j; simpa using hβ)
            (by simpa [add_comm] using hab)
        have hq2 : R.rootStringQ β α = 0 :=
          hq_iff_mem hβ hα hne.symm (fun h => hneg (by rw [h, neg_neg])) 0
            (fun j hj => by interval_cases j; simpa using hα)
            (by simpa using hab)
        rw [hq1, hq2]
    · -- `⟨α, β⟩ = 1, ⟨β, α⟩ = 1`: `2 ⟪α, β⟫ = ⟪α, α⟫`. Then `⟪v + 2u, u⟫ = 5/2 ⟪u, u⟫`, so `⟨v + 2u, u⟩ = 5`, impossible!
      have h1 : 2 * ⟪α, β⟫ = ⟪α, α⟫ := by
        have := h.2.1
        rw [cartanBracket, real_inner_comm] at this
        rw [div_eq_iff hαp.ne'] at this; linarith
      have hnot2 : ∀ {u v : E}, u ∈ R.Φ → v ∈ R.Φ → ⟪u, u⟫ = ⟪v, v⟫ → 2 * ⟪u, v⟫ = ⟪u, u⟫ →
          v + (2 : ℝ) • u ∉ R.Φ := by
        intro u v hu hv _ huv hmem
        have hup : 0 < ⟪u, u⟫ := real_inner_self_pos.mpr (R.ne_zero hu)
        have hvu_in : ⟪v, u⟫ = ⟪u, v⟫ := real_inner_comm u v
        have hbr : cartanBracket (v + (2 : ℝ) • u) u = 5 := by
          rw [cartanBracket, inner_add_left, real_inner_smul_left, hvu_in]
          field_simp [hup.ne']; linarith
        have hnp1 : v + (2 : ℝ) • u ≠ u := by
          intro heq
          have hv_eq : v = (-1 : ℝ) • u := by
            have := congrArg (fun x => x - (2 : ℝ) • u) heq
            simp only [add_sub_cancel_right] at this; rw [this]; module
          rw [hv_eq, real_inner_smul_right] at huv; linarith
        have hnp2 : v + (2 : ℝ) • u ≠ -u := by
          intro heq
          have hv_eq : v = (-3 : ℝ) • u := by
            have := congrArg (fun x => x - (2 : ℝ) • u) heq
            simp only [add_sub_cancel_right] at this; rw [this]; module
          rw [hv_eq, real_inner_smul_right] at huv; linarith
        rcases le_total ‖u‖ ‖v + (2 : ℝ) • u‖ with hle' | hle'
        · rcases R.table_9_4 hu hmem hnp1 hnp2 hle' with t | t | t | t | t | t | t <;> linarith [t.2.1]
        · rcases R.table_9_4 hmem hu hnp1.symm (fun h => hnp2 (neg_eq_iff_eq_neg.mp h.symm)) hle' with
              t | t | t | t | t | t | t <;> linarith [t.1]
      by_cases hab : α + β ∈ R.Φ
      · have hq1 : R.rootStringQ α β = 1 :=
          hq_iff_mem hα hβ hne hneg 1 (fun j hj => by
            interval_cases j
            · simpa using hβ
            · simpa [add_comm] using hab)
            (by simpa using hnot2 hα hβ hnorm h1)
        have hq2 : R.rootStringQ β α = 1 :=
          hq_iff_mem hβ hα hne.symm (fun h => hneg (by rw [h, neg_neg])) 1 (fun j hj => by
            interval_cases j
            · simpa using hα
            · simpa using hab)
            (by simpa using hnot2 hβ hα hnorm.symm (by rw [real_inner_comm, ← hnorm]; exact h1))
        rw [hq1, hq2]
      · have hq1 : R.rootStringQ α β = 0 :=
          hq_iff_mem hα hβ hne hneg 0 (fun j hj => by interval_cases j; simpa using hβ)
            (by simpa [add_comm] using hab)
        have hq2 : R.rootStringQ β α = 0 :=
          hq_iff_mem hβ hα hne.symm (fun h => hneg (by rw [h, neg_neg])) 0
            (fun j hj => by interval_cases j; simpa using hα) (by simpa using hab)
        rw [hq1, hq2]
    · -- `⟨α, β⟩ = -1, ⟨β, α⟩ = -1`: `α + β ∈ Φ` by Lemma 9.4, and `σ_{α + β}` swaps `α ↔ -β`!
      have hneg1 : 2 * ⟪α, β⟫ = -⟪α, α⟫ := by
        have := h.2.1
        rw [cartanBracket, real_inner_comm, div_eq_iff hαp.ne'] at this; linarith
      have hba_in : ⟪β, α⟫ = ⟪α, β⟫ := real_inner_comm α β
      have hab : α + β ∈ R.Φ := (R.lemma_9_4 hα hβ hne hneg).2 (by linarith)
      have hab_norm : ⟪α + β, α + β⟫ = ⟪α, α⟫ := by
        simp only [inner_add_left, inner_add_right, hba_in, ← hnorm]; linarith
      have hrefl_α : reflection (α + β) α = -β := by
        rw [reflection_apply, cartanBracket, inner_add_right, hab_norm]
        have : 2 * (⟪α, α⟫ + ⟪α, β⟫) / ⟪α, α⟫ = 1 := by field_simp [hαp.ne']; linarith
        rw [this, one_smul]; abel
      have hrefl_β : reflection (α + β) β = -α := by
        rw [reflection_apply, cartanBracket, inner_add_right, hab_norm, hba_in, ← hnorm]
        have : 2 * (⟪α, β⟫ + ⟪α, α⟫) / ⟪α, α⟫ = 1 := by field_simp [hαp.ne']; linarith
        rw [this, one_smul]; abel
      -- Thus `β + k α ∈ Φ ↔ α + k β ∈ Φ` for EVERY `k : ℤ`!
      have hiff : ∀ i : ℤ, β + (i : ℝ) • α ∈ R.Φ ↔ α + (i : ℝ) • β ∈ R.Φ := by
        intro i
        have hmap : reflection (α + β) (β + (i : ℝ) • α) = -(α + (i : ℝ) • β) := by
          rw [map_add, map_smul, hrefl_β, hrefl_α]; module
        constructor
        · intro hm
          have := R.reflection_mapsTo _ hab _ hm
          rw [hmap] at this
          exact R.neg_mem_iff.mp this
        · intro hm
          have h1 := R.neg_mem hm
          rw [← hmap] at h1
          have := R.reflection_mapsTo _ hab _ h1
          rwa [reflection_involutive] at this
      apply le_antisymm
      · have hmem := (hiff (R.rootStringQ α β : ℤ)).mp (by simpa using R.add_rootStringQ_mem hα hβ)
        have := R.le_rootStringQ_of_mem hβ hα hmem; omega
      · have hmem := (hiff (R.rootStringQ β α : ℤ)).mpr (by simpa using R.add_rootStringQ_mem hβ hα)
        have := R.le_rootStringQ_of_mem hα hβ hmem; omega
    -- Remaining 4 rows of Table 1 have `‖β‖² / ‖α‖² ∈ {2, 3}`, contradicting `⟪α, α⟫ = ⟪β, β⟫`!
    · exfalso
      have := h.2.2.2
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hnorm,
        div_self (real_inner_self_pos.mpr hβ0).ne'] at this
      norm_num at this
    · exfalso
      have := h.2.2.2
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hnorm,
        div_self (real_inner_self_pos.mpr hβ0).ne'] at this
      norm_num at this
    · exfalso
      have := h.2.2.2
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hnorm,
        div_self (real_inner_self_pos.mpr hβ0).ne'] at this
      norm_num at this
    · exfalso
      have := h.2.2.2
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hnorm,
        div_self (real_inner_self_pos.mpr hβ0).ne'] at this
      norm_num at this
  exact ⟨hq_eq, hr_of_hq hq_eq⟩

/-- **Exercise 9.10** (Humphreys §9, p. 47):
For any roots `α, β ∈ Φ`, let the `α`-string through `β` be `β - r α, …, β + q α` and the
`β`-string through `α` be `α - r' β, …, α + q' β`. Then
`q (r + 1) / (β, β) = q' (r' + 1) / (α, α)`. -/
theorem exercise_9_10 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : HumphreysRootSystem E) {α β : E}
    (hα : α ∈ R.Φ) (hβ : β ∈ R.Φ) :
    ((R.rootStringQ α β : ℝ) * ((R.rootStringR α β : ℝ) + 1)) / ⟪β, β⟫ =
    ((R.rootStringQ β α : ℝ) * ((R.rootStringR β α : ℝ) + 1)) / ⟪α, α⟫ := by
  by_cases h1 : β = α
  · subst h1; rfl
  by_cases h2 : β = -α
  · subst h2
    have hiff : ∀ i : ℤ, -α + (i : ℝ) • α ∈ R.Φ ↔ α + (i : ℝ) • (-α) ∈ R.Φ := by
      intro i
      rw [← R.neg_mem_iff]
      have : -(-α + (i : ℝ) • α) = α + (i : ℝ) • (-α) := by module
      rw [this]
    have hq : R.rootStringQ α (-α) = R.rootStringQ (-α) α := by
      apply le_antisymm
      · have hmem := (hiff (R.rootStringQ α (-α) : ℤ)).mp (by simpa using R.add_rootStringQ_mem hα hβ)
        have := R.le_rootStringQ_of_mem hβ hα hmem; omega
      · have hmem := (hiff (R.rootStringQ (-α) α : ℤ)).mpr (by simpa using R.add_rootStringQ_mem hβ hα)
        have := R.le_rootStringQ_of_mem hα hβ hmem; omega
    have hr : R.rootStringR α (-α) = R.rootStringR (-α) α := by
      apply le_antisymm
      · have hmem := (hiff (-(R.rootStringR α (-α) : ℤ))).mp
          (by simpa [neg_smul, sub_eq_add_neg] using R.sub_rootStringR_mem hα hβ)
        have := R.neg_rootStringR_le_of_mem hβ hα hmem; omega
      · have hmem := (hiff (-(R.rootStringR (-α) α : ℤ))).mpr
          (by simpa [neg_smul, sub_eq_add_neg] using R.sub_rootStringR_mem hβ hα)
        have := R.neg_rootStringR_le_of_mem hα hβ hmem; omega
    simp only [hq, hr, inner_neg_left, inner_neg_right, neg_neg]
  -- Now `α, β` are nonproportional! WLOG `‖α‖ ≤ ‖β‖` by symmetry of the identity!
  have hmain : ∀ {u v : E} (hu : u ∈ R.Φ) (hv : v ∈ R.Φ) (hvu : v ≠ u) (hvneg : v ≠ -u),
      ‖u‖ ≤ ‖v‖ →
      ((R.rootStringQ u v : ℝ) * ((R.rootStringR u v : ℝ) + 1)) / ⟪v, v⟫ =
      ((R.rootStringQ v u : ℝ) * ((R.rootStringR v u : ℝ) + 1)) / ⟪u, u⟫ := by
    intro u v hu hv hvu hvneg hle
    have hu0 := R.ne_zero hu
    have hv0 := R.ne_zero hv
    have hup : 0 < ⟪u, u⟫ := real_inner_self_pos.mpr hu0
    have hvp : 0 < ⟪v, v⟫ := real_inner_self_pos.mpr hv0
    by_cases hnorm : ⟪u, u⟫ = ⟪v, v⟫
    · obtain ⟨hq, hr⟩ := rootString_symm_of_norm_eq R hu hv hvu hvneg hnorm
      rw [hq, hr, hnorm]
    -- Now `‖u‖ < ‖v‖` (strictly!), so Table 1 gives `‖v‖² / ‖u‖² ∈ {2, 3}` (or orthogonal).
    -- Helper: if `u + v ∉ Φ`, then `q = q' = 0` so `0 = 0`!
    by_cases huv : u + v ∈ R.Φ
    · -- `u + v ∈ Φ` and `⟪u, u⟫ ≠ ⟪v, v⟫`! Check all rows of Table 1!
      have hq_pos : 1 ≤ R.rootStringQ u v := by
        have := R.le_rootStringQ_of_mem hu hv (i := 1) (by simpa [add_comm] using huv)
        omega
      have hq'_pos : 1 ≤ R.rootStringQ v u := by
        have := R.le_rootStringQ_of_mem hv hu (i := 1) (by simpa using huv)
        omega
      have hstr := (R.rootString_sub_eq_cartanBracket hu hv hvu hvneg).1
      have hstr' := (R.rootString_sub_eq_cartanBracket hv hu hvu.symm (fun h => hvneg (by rw [h, neg_neg]))).1
      have hlen_u := R.rootString_length_le_four hu hv hvu hvneg
      have hlen_v := R.rootString_length_le_four hv hu hvu.symm (fun h => hvneg (by rw [h, neg_neg]))
      -- Helper: if `‖w‖² / ‖u‖² ∉ {1, 2, 3, 1/2, 1/3}` for `w ∈ Φ` with `⟪w, u⟫ ≠ 0`, contradiction!
      have hratio_ok : ∀ {a b : E}, a ∈ R.Φ → b ∈ R.Φ → ⟪a, b⟫ ≠ 0 →
          ⟪b, b⟫ = ⟪a, a⟫ ∨ ⟪b, b⟫ = 2 * ⟪a, a⟫ ∨ ⟪b, b⟫ = 3 * ⟪a, a⟫ ∨
          ⟪a, a⟫ = 2 * ⟪b, b⟫ ∨ ⟪a, a⟫ = 3 * ⟪b, b⟫ := by
        intro a b ha hb hab0
        by_cases hba : b = a
        · subst hba; exact Or.inl rfl
        by_cases hban : b = -a
        · subst hban; left; simp
        have ha0 := R.ne_zero ha
        have hb0 := R.ne_zero hb
        have hasq : ⟪a, a⟫ = ‖a‖ ^ 2 := real_inner_self_eq_norm_sq a
        have hbsq : ⟪b, b⟫ = ‖b‖ ^ 2 := real_inner_self_eq_norm_sq b
        have hane : ‖a‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr ha0)).ne'
        have hbne : ‖b‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hb0)).ne'
        rcases le_total ‖a‖ ‖b‖ with hle' | hle'
        · rcases R.table_9_4 ha hb hba hban hle' with t | t | t | t | t | t | t
          · exfalso; exact hab0 ((cartanBracket_eq_zero_iff hb0).mp t.1)
          · left; rw [hasq, hbsq]; have := t.2.2.2; rw [div_eq_iff hane] at this; linarith
          · left; rw [hasq, hbsq]; have := t.2.2.2; rw [div_eq_iff hane] at this; linarith
          · right; left; rw [hasq, hbsq]; have := t.2.2.2; rw [div_eq_iff hane] at this; linarith
          · right; left; rw [hasq, hbsq]; have := t.2.2.2; rw [div_eq_iff hane] at this; linarith
          · right; right; left; rw [hasq, hbsq]; have := t.2.2.2; rw [div_eq_iff hane] at this; linarith
          · right; right; left; rw [hasq, hbsq]; have := t.2.2.2; rw [div_eq_iff hane] at this; linarith
        · rcases R.table_9_4 hb ha (Ne.symm hba) (fun h => hban (by rw [h, neg_neg])) hle' with
              t | t | t | t | t | t | t
          · exfalso; exact hab0 (by rw [real_inner_comm]; exact (cartanBracket_eq_zero_iff ha0).mp t.1)
          · left; rw [hasq, hbsq]; have := t.2.2.2; rw [div_eq_iff hbne] at this; linarith
          · left; rw [hasq, hbsq]; have := t.2.2.2; rw [div_eq_iff hbne] at this; linarith
          · right; right; right; left; rw [hasq, hbsq]; have := t.2.2.2; rw [div_eq_iff hbne] at this; linarith
          · right; right; right; left; rw [hasq, hbsq]; have := t.2.2.2; rw [div_eq_iff hbne] at this; linarith
          · right; right; right; right; rw [hasq, hbsq]; have := t.2.2.2; rw [div_eq_iff hbne] at this; linarith
          · right; right; right; right; rw [hasq, hbsq]; have := t.2.2.2; rw [div_eq_iff hbne] at this; linarith
      have hvu_comm : ⟪v, u⟫ = ⟪u, v⟫ := real_inner_comm u v
      rcases R.table_9_4 hu hv hvu hvneg hle with h | h | h | h | h | h | h
      · -- `⟪u, v⟫ = 0`: then `⟪u + v, u⟫ = ⟪u, u⟫ ≠ 0` and `⟪u + v, v⟫ = ⟪v, v⟫ ≠ 0`,
        -- and `⟪u + v, u + v⟫ = ⟪u, u⟫ + ⟪v, v⟫`!
        -- Since `⟪u, u⟫ < ⟪v, v⟫`, `⟪u + v, u + v⟫ > 2 ⟪u, u⟫` and `⟪v, v⟫ < ⟪u + v, u + v⟫ < 2 ⟪v, v⟫`,
        -- contradicting `hratio_ok hv huv`!
        exfalso
        have h0 : ⟪u, v⟫ = 0 := (cartanBracket_eq_zero_iff hv0).mp h.1
        have hlt : ⟪u, u⟫ < ⟪v, v⟫ := lt_of_le_of_ne
          (by rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
              exact sq_le_sq' (by linarith [norm_nonneg u, norm_nonneg v]) hle) hnorm
        have hsum_sq : ⟪u + v, u + v⟫ = ⟪u, u⟫ + ⟪v, v⟫ := by
          simp only [inner_add_left, inner_add_right, hvu_comm, h0]; ring
        have hinner_v : ⟪v, u + v⟫ ≠ 0 := by
          simp only [inner_add_right, hvu_comm, h0, zero_add]; exact hvp.ne'
        rcases hratio_ok hv huv hinner_v with hr | hr | hr | hr | hr <;> linarith
      · -- Equal length rows contradict `hnorm`!
        exfalso; apply hnorm
        have := h.2.2.2; rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          div_eq_iff hup.ne'] at this; linarith
      · exfalso; apply hnorm
        have := h.2.2.2; rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          div_eq_iff hup.ne'] at this; linarith
      · -- `(1, 2)` with `‖v‖² = 2 ‖u‖²`: `⟪u + v, u + v⟫ = 5 ⟪u, u⟫`, `⟪u + v, u⟫ = 2 ⟪u, u⟫ ≠ 0`, impossible!
        exfalso
        have hv2 : ⟪v, v⟫ = 2 * ⟪u, u⟫ := by
          have := h.2.2.2; rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
            div_eq_iff hup.ne'] at this; linarith
        have huv_in : ⟪u, v⟫ = ⟪u, u⟫ := by
          have := h.2.1; rw [cartanBracket, real_inner_comm, div_eq_iff hup.ne'] at this; linarith
        have hsum_sq : ⟪u + v, u + v⟫ = 5 * ⟪u, u⟫ := by
          simp only [inner_add_left, inner_add_right, hvu_comm, huv_in, hv2]; ring
        have hinner_u : ⟪u, u + v⟫ ≠ 0 := by
          rw [inner_add_right, huv_in]; linarith
        rcases hratio_ok hu huv hinner_u with hr | hr | hr | hr | hr <;> linarith
      · -- `(-1, -2)` with `‖v‖² = 2 ‖u‖²`:
        -- `r - q = -2` and `r + q ≤ 3` gives `(r, q) = (0, 2)`!
        -- `r' - q' = -1` and `u + 2v` has norm² `5 ‖u‖²` (`∉ Φ`), so `q' = 1`, `r' = 0`!
        have hv2 : ⟪v, v⟫ = 2 * ⟪u, u⟫ := by
          have := h.2.2.2; rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
            div_eq_iff hup.ne'] at this; linarith
        have huv_in : ⟪u, v⟫ = -⟪u, u⟫ := by
          have := h.2.1; rw [cartanBracket, real_inner_comm, div_eq_iff hup.ne'] at this; linarith
        have hrq : (R.rootStringR u v : ℤ) - (R.rootStringQ u v : ℤ) = -2 := by
          rw [h.2.1] at hstr; exact_mod_cast hstr
        have hrq' : (R.rootStringR v u : ℤ) - (R.rootStringQ v u : ℤ) = -1 := by
          rw [h.1] at hstr'; exact_mod_cast hstr'
        have hq_eq : R.rootStringQ u v = 2 ∧ R.rootStringR u v = 0 := by omega
        have hnot2v : u + (2 : ℝ) • v ∉ R.Φ := by
          intro hmem
          have hsq : ⟪u + (2 : ℝ) • v, u + (2 : ℝ) • v⟫ = 5 * ⟪u, u⟫ := by
            simp only [inner_add_left, inner_add_right, real_inner_smul_left,
              real_inner_smul_right, hvu_comm, huv_in, hv2]; ring
          have hinv : ⟪v, u + (2 : ℝ) • v⟫ ≠ 0 := by
            simp only [inner_add_right, real_inner_smul_right, hvu_comm, huv_in, hv2]; linarith
          rcases hratio_ok hv hmem hinv with hr | hr | hr | hr | hr <;> linarith
        have hq'_le : R.rootStringQ v u ≤ 1 := by
          by_contra hgt; push Not at hgt
          have := R.rootString_unbroken hv hu hvu.symm (fun h => hvneg (by rw [h, neg_neg]))
            (i := 2) (by omega) (by omega)
          exact hnot2v (by simpa using this)
        have hq'_eq : R.rootStringQ v u = 1 ∧ R.rootStringR v u = 0 := by omega
        rw [hq_eq.1, hq_eq.2, hq'_eq.1, hq'_eq.2, hv2]
        field_simp [hup.ne']; ring
      · -- `(1, 3)` with `‖v‖² = 3 ‖u‖²`: `⟪u + v, u + v⟫ = 7 ⟪u, u⟫`, impossible!
        exfalso
        have hv3 : ⟪v, v⟫ = 3 * ⟪u, u⟫ := by
          have := h.2.2.2; rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
            div_eq_iff hup.ne'] at this; linarith
        have huv_in : 2 * ⟪u, v⟫ = 3 * ⟪u, u⟫ := by
          have := h.2.1; rw [cartanBracket, real_inner_comm, div_eq_iff hup.ne'] at this; linarith
        have hsum_sq : ⟪u + v, u + v⟫ = 7 * ⟪u, u⟫ := by
          simp only [inner_add_left, inner_add_right, hvu_comm, hv3]; linarith
        have hinner_u : ⟪u, u + v⟫ ≠ 0 := by
          rw [inner_add_right]; linarith
        rcases hratio_ok hu huv hinner_u with hr | hr | hr | hr | hr <;> linarith
      · -- `(-1, -3)` with `‖v‖² = 3 ‖u‖²`:
        -- `r - q = -3` and `r + q ≤ 3` forces `(r, q) = (0, 3)`!
        -- `r' - q' = -1` and `u + 2v` has norm² `7 ‖u‖²` (`∉ Φ`), so `(r', q') = (0, 1)`!
        have hv3 : ⟪v, v⟫ = 3 * ⟪u, u⟫ := by
          have := h.2.2.2; rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
            div_eq_iff hup.ne'] at this; linarith
        have huv_in : 2 * ⟪u, v⟫ = -3 * ⟪u, u⟫ := by
          have := h.2.1; rw [cartanBracket, real_inner_comm, div_eq_iff hup.ne'] at this; linarith
        have hrq : (R.rootStringR u v : ℤ) - (R.rootStringQ u v : ℤ) = -3 := by
          rw [h.2.1] at hstr; exact_mod_cast hstr
        have hrq' : (R.rootStringR v u : ℤ) - (R.rootStringQ v u : ℤ) = -1 := by
          rw [h.1] at hstr'; exact_mod_cast hstr'
        have hq_eq : R.rootStringQ u v = 3 ∧ R.rootStringR u v = 0 := by omega
        have hnot2v : u + (2 : ℝ) • v ∉ R.Φ := by
          intro hmem
          have hsq : ⟪u + (2 : ℝ) • v, u + (2 : ℝ) • v⟫ = 7 * ⟪u, u⟫ := by
            simp only [inner_add_left, inner_add_right, real_inner_smul_left,
              real_inner_smul_right, hvu_comm, hv3]; linarith
          have hinv : ⟪v, u + (2 : ℝ) • v⟫ ≠ 0 := by
            simp only [inner_add_right, real_inner_smul_right, hvu_comm, hv3]; linarith
          rcases hratio_ok hv hmem hinv with hr | hr | hr | hr | hr <;> linarith
        have hq'_le : R.rootStringQ v u ≤ 1 := by
          by_contra hgt; push Not at hgt
          have := R.rootString_unbroken hv hu hvu.symm (fun h => hvneg (by rw [h, neg_neg]))
            (i := 2) (by omega) (by omega)
          exact hnot2v (by simpa using this)
        have hq'_eq : R.rootStringQ v u = 1 ∧ R.rootStringR v u = 0 := by omega
        rw [hq_eq.1, hq_eq.2, hq'_eq.1, hq'_eq.2, hv3]
        field_simp [hup.ne']; ring
    · -- `u + v ∉ Φ`: both `q = 0` and `q' = 0`!
      have hq0 : R.rootStringQ u v = 0 := by
        by_contra hne0
        have := R.rootString_unbroken hu hv hvu hvneg (i := 1) (by omega) (by omega)
        exact huv (by simpa [add_comm] using this)
      have hq'0 : R.rootStringQ v u = 0 := by
        by_contra hne0
        have := R.rootString_unbroken hv hu hvu.symm (fun h => hvneg (by rw [h, neg_neg]))
          (i := 1) (by omega) (by omega)
        exact huv (by simpa using this)
      simp [hq0, hq'0]
  rcases le_total ‖α‖ ‖β‖ with hle | hle
  · exact hmain hα hβ h1 h2 hle
  · exact (hmain hβ hα (Ne.symm h1) (fun h => h2 (by rw [h, neg_neg])) hle).symm

/-! ## Exercise 9.11 (p. 47) -/

/-- **Exercise 9.11** (Humphreys §9, p. 47):
1. For any `c > 0`, if `Φ_c = {α ∈ Φ | (α, α) = c}` is nonempty, then `Φ_c` is a root system
   in the subspace `E' = span ℝ Φ_c`.
2. In Figure 1:
   - `A₁ × A₁` (`c = 1`): `Φ₁ ≃ A₁ × A₁`;
   - `A₂` (`c = 1`): `Φ₁ ≃ A₂`;
   - `B₂` (`c = 1` short roots and `c = 2` long roots): both `≃ A₁ × A₁`;
   - `G₂` (`c = 1` short roots and `c = 3` long roots): both `≃ A₂`. -/
theorem exercise_9_11 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : HumphreysRootSystem E) :
    (∀ c : ℝ, 0 < c → let Φc := {α ∈ R.Φ | ⟪α, α⟫ = c}
      Φc.Nonempty →
      let E' : Submodule ℝ E := Submodule.span ℝ Φc
      Nonempty { Rc : HumphreysRootSystem E' // Rc.Φ = (E'.subtype) ⁻¹' Φc }) ∧
    -- Figure 1 possibilities:
    ({α ∈ rootSystemA1xA1.Φ | ⟪α, α⟫ = 1} = rootSystemA1xA1.Φ) ∧
    ({α ∈ rootSystemA2.Φ | ⟪α, α⟫ = 1} = rootSystemA2.Φ) ∧
    ({α ∈ rootSystemB2.Φ | ⟪α, α⟫ = 1} = rootSystemA1xA1.Φ) ∧
    (∃ ϕ : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ u v, ⟪ϕ u, ϕ v⟫ = 2 * ⟪u, v⟫) ∧
      (ϕ : EuclideanSpace ℝ (Fin 2) → _) '' rootSystemA1xA1.Φ =
        {α ∈ rootSystemB2.Φ | ⟪α, α⟫ = 2}) ∧
    ({α ∈ rootSystemG2.Φ | ⟪α, α⟫ = 1} = rootSystemA2.Φ) ∧
    (∃ ϕ : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ u v, ⟪ϕ u, ϕ v⟫ = 3 * ⟪u, v⟫) ∧
      (ϕ : EuclideanSpace ℝ (Fin 2) → _) '' rootSystemA2.Φ =
        {α ∈ rootSystemG2.Φ | ⟪α, α⟫ = 3}) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- General fixed-length root system
    intro c _ Φc _ E'
    refine ⟨⟨mkSubspaceRootSystem R Φc (fun _ h => h.1) E' rfl ?_, rfl⟩⟩
    rintro α ⟨hα, _⟩ β ⟨hβ, hβc⟩
    exact ⟨R.reflection_mapsTo α hα β hβ, by rw [reflection_inner, hβc]⟩
  · -- `A₁ × A₁`, `c = 1`
    ext x
    simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
    rintro ⟨p, hp, rfl⟩
    have h1 : ∀ p ∈ a1xA1Coords, p.1 * p.1 + p.2 * p.2 = 1 := by decide
    rw [inner_vec2]; exact_mod_cast h1 p hp
  · -- `A₂`, `c = 1`
    ext x
    simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
    rintro ⟨p, hp, rfl⟩
    have h4 : ∀ p ∈ a2Coords, p.1 * p.1 + 3 * p.2 * p.2 = 4 := by decide
    rw [inner_g2Vec, h4 p hp]; norm_num
  · -- `B₂` short roots (`c = 1`) = `A₁ × A₁`
    ext x
    simp only [Set.mem_ofPred_eq, rootSystemB2, rootSystemA1xA1, mkInt2RootSystem, Set.mem_image]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hnorm⟩
      rw [inner_vec2] at hnorm
      have h1 : p.1 * p.1 + p.2 * p.2 = 1 := by exact_mod_cast hnorm
      have hmem : ∀ p ∈ b2Coords, p.1 * p.1 + p.2 * p.2 = 1 → p ∈ a1xA1Coords := by decide
      exact ⟨p, hmem p hp h1, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      have hsub : ∀ p ∈ a1xA1Coords, p ∈ b2Coords ∧ p.1 * p.1 + p.2 * p.2 = 1 := by decide
      refine ⟨⟨p, (hsub p hp).1, rfl⟩, ?_⟩
      rw [inner_vec2]; exact_mod_cast (hsub p hp).2
  · -- `B₂` long roots (`c = 2`) ≃ `A₁ × A₁` via `ϕ(x, y) = (x + y, x - y)`
    let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun u => vec2 (u 0 + u 1) (u 0 - u 1)
        map_add' := fun u v => vec2_ext (by simp; ring) (by simp; ring)
        map_smul' := fun r u => vec2_ext (by simp; ring) (by simp; ring) }
    let g : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun u => vec2 ((u 0 + u 1) / 2) ((u 0 - u 1) / 2)
        map_add' := fun u v => vec2_ext (by simp; ring) (by simp; ring)
        map_smul' := fun r u => vec2_ext (by simp; ring) (by simp; ring) }
    let ϕ : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearEquiv.ofLinearMap f g
        (by ext u i; fin_cases i <;> simp [f, g] <;> ring)
        (by ext u i; fin_cases i <;> simp [f, g])
    refine ⟨ϕ, fun u v => by
      change ⟪vec2 (u 0 + u 1) (u 0 - u 1), vec2 (v 0 + v 1) (v 0 - v 1)⟫ = 2 * ⟪u, v⟫
      rw [inner_vec2, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]; ring, ?_⟩
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, rootSystemA1xA1, rootSystemB2, mkInt2RootSystem]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      have hchk : ∀ p ∈ a1xA1Coords,
          (p.1 + p.2, p.1 - p.2) ∈ b2Coords ∧ (p.1 + p.2) * (p.1 + p.2) + (p.1 - p.2) * (p.1 - p.2) = 2 := by
        decide
      have hEq : ϕ (vec2 p.1 p.2) = vec2 ((p.1 + p.2 : ℤ) : ℝ) ((p.1 - p.2 : ℤ) : ℝ) := by
        apply vec2_ext <;> simp [ϕ, f]
      rw [hEq]
      refine ⟨⟨(p.1 + p.2, p.1 - p.2), (hchk p hp).1, rfl⟩, ?_⟩
      rw [inner_vec2]; exact_mod_cast (hchk p hp).2
    · rintro ⟨⟨q, hq, rfl⟩, hnorm⟩
      rw [inner_vec2] at hnorm
      have h2 : q.1 * q.1 + q.2 * q.2 = 2 := by exact_mod_cast hnorm
      have hpre : ∀ q ∈ b2Coords, q.1 * q.1 + q.2 * q.2 = 2 →
          ∃ p ∈ a1xA1Coords, p.1 + p.2 = q.1 ∧ p.1 - p.2 = q.2 := by decide
      rcases hpre q hq h2 with ⟨p, hp, h1, h2'⟩
      refine ⟨vec2 p.1 p.2, ⟨p, hp, rfl⟩, ?_⟩
      apply vec2_ext
      · change (p.1 : ℝ) + (p.2 : ℝ) = (q.1 : ℝ); exact_mod_cast h1
      · change (p.1 : ℝ) - (p.2 : ℝ) = (q.2 : ℝ); exact_mod_cast h2'
  · -- `G₂` short roots (`c = 1`) = `A₂`
    ext x
    simp only [Set.mem_ofPred_eq, rootSystemG2, rootSystemA2, mkG2LatRootSystem, Set.mem_image]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hnorm⟩
      rw [inner_g2Vec] at hnorm
      have h4 : p.1 * p.1 + 3 * p.2 * p.2 = 4 := by
        have : ((p.1 * p.1 + 3 * p.2 * p.2 : ℤ) : ℝ) = 4 := by linarith
        exact_mod_cast this
      have hmem : ∀ p ∈ g2Coords, p.1 * p.1 + 3 * p.2 * p.2 = 4 → p ∈ a2Coords := by decide
      exact ⟨p, hmem p hp h4, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      have hsub : ∀ p ∈ a2Coords, p ∈ g2Coords ∧ p.1 * p.1 + 3 * p.2 * p.2 = 4 := by decide
      refine ⟨⟨p, (hsub p hp).1, rfl⟩, ?_⟩
      rw [inner_g2Vec, (hsub p hp).2]; norm_num
  · -- `G₂` long roots (`c = 3`) ≃ `A₂` via rotation by `π/2` scaled by `√3`: `ϕ(x, y) = (-√3 y, √3 x)`!
    have hs : Real.sqrt 3 ≠ 0 := by positivity
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun u => vec2 (-Real.sqrt 3 * u 1) (Real.sqrt 3 * u 0)
        map_add' := fun u v => vec2_ext (by simp; ring) (by simp; ring)
        map_smul' := fun r u => vec2_ext (by simp; ring) (by simp; ring) }
    let g : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun u => vec2 (u 1 / Real.sqrt 3) (-u 0 / Real.sqrt 3)
        map_add' := fun u v => vec2_ext (by simp; ring) (by simp; ring)
        map_smul' := fun r u => vec2_ext (by simp; ring) (by simp; ring) }
    let ϕ : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearEquiv.ofLinearMap f g
        (by
          ext u i; fin_cases i
          · change -Real.sqrt 3 * (-u 0 / Real.sqrt 3) = u 0; field_simp [hs]
          · change Real.sqrt 3 * (u 1 / Real.sqrt 3) = u 1; field_simp [hs])
        (by
          ext u i; fin_cases i
          · change Real.sqrt 3 * u 0 / Real.sqrt 3 = u 0; field_simp [hs]
          · change -(-Real.sqrt 3 * u 1) / Real.sqrt 3 = u 1; field_simp [hs])
    have hϕ_g2 : ∀ a b : ℤ, ϕ (g2Vec a b) = g2Vec (-3 * b) a := by
      intro a b
      apply vec2_ext
      · change -Real.sqrt 3 * ((b : ℝ) * Real.sqrt 3 / 2) = ((-3 * b : ℤ) : ℝ) / 2
        push_cast
        calc -Real.sqrt 3 * ((b : ℝ) * Real.sqrt 3 / 2)
            = -(Real.sqrt 3 * Real.sqrt 3) * (b : ℝ) / 2 := by ring
          _ = -3 * (b : ℝ) / 2 := by rw [hsq]
      · change Real.sqrt 3 * ((a : ℝ) / 2) = (a : ℝ) * Real.sqrt 3 / 2; ring
    refine ⟨ϕ, fun u v => by
      change ⟪vec2 (-Real.sqrt 3 * u 1) (Real.sqrt 3 * u 0),
        vec2 (-Real.sqrt 3 * v 1) (Real.sqrt 3 * v 0)⟫ = 3 * ⟪u, v⟫
      rw [inner_vec2, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]
      calc (-Real.sqrt 3 * u 1) * (-Real.sqrt 3 * v 1) + (Real.sqrt 3 * u 0) * (Real.sqrt 3 * v 0)
          = (Real.sqrt 3 * Real.sqrt 3) * (v 0 * u 0 + v 1 * u 1) := by ring
        _ = 3 * (v 0 * u 0 + v 1 * u 1) := by rw [hsq], ?_⟩
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, rootSystemA2, rootSystemG2, mkG2LatRootSystem]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      rw [hϕ_g2]
      have hchk : ∀ p ∈ a2Coords, (-3 * p.2, p.1) ∈ g2Coords ∧
          (-3 * p.2) * (-3 * p.2) + 3 * p.1 * p.1 = 12 := by decide
      refine ⟨⟨(-3 * p.2, p.1), (hchk p hp).1, rfl⟩, ?_⟩
      rw [inner_g2Vec, (hchk p hp).2]; norm_num
    · rintro ⟨⟨q, hq, rfl⟩, hnorm⟩
      rw [inner_g2Vec] at hnorm
      have h12 : q.1 * q.1 + 3 * q.2 * q.2 = 12 := by
        have : ((q.1 * q.1 + 3 * q.2 * q.2 : ℤ) : ℝ) = 12 := by linarith
        exact_mod_cast this
      have hpre : ∀ q ∈ g2Coords, q.1 * q.1 + 3 * q.2 * q.2 = 12 →
          ∃ p ∈ a2Coords, -3 * p.2 = q.1 ∧ p.1 = q.2 := by decide
      rcases hpre q hq h12 with ⟨p, hp, h1, h2⟩
      refine ⟨g2Vec p.1 p.2, ⟨p, hp, rfl⟩, ?_⟩
      rw [hϕ_g2, h1, h2]

end HumphreysCh3
