/-
Copyright (c) 2026 Formalize-Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate
import Mathlib.LinearAlgebra.RootSystem.Reduced
import Mathlib.LinearAlgebra.RootSystem.RootPositive
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group
import Humphreys.Ch2.RootSpaceDecomposition8

/-!
# Humphreys, Chapter III, §9: Axiomatics (pp. 42–47)

Formalization of J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*
(GTM 9, 1972; 3rd printing, revised, 1980), Chapter III, §9:

* §9.1 Reflections in a euclidean space: `cartanBracket`, `reflectingHyperplane`, `reflection`,
  `reflectionEquiv`, `reflectionLinearIsometryEquiv`, `IsHyperplane`, and **Lemma 9.1**
  (`lemma_9_1`).
* §9.2 Root systems: `HumphreysRootSystem` (`(R1)`–`(R4)`), `NonReducedRootSystem` (`(R1)`,
  `(R3)`, `(R4)`), `weylGroup`, `weylGroupToPerm`, **Lemma 9.2** (`lemma_9_2`),
  `RootSystemIso`, `autGroup`, `corootVec`, `HumphreysRootSystem.dual`, plus canonical bridges
  to Mathlib's `RootPairing` (`toRootPairing`, `weylGroupEquivMathlib`, `autGroupEquivMathlib`)
  and from Chapter II Theorem 8.5 (`ofSemisimpleLieAlgebra`).
* §9.3 Examples: rank `ℓ = dim E`, rank-1 `rootSystemA1` (and uniqueness up to isomorphism),
  and the four Figure 1 rank-2 root systems `rootSystemA1xA1`, `rootSystemA2`, `rootSystemB2`,
  `rootSystemG2`.
* §9.4 Pairs of roots: **Table 1** (`table_9_4`), **Lemma 9.4** (`lemma_9_4`), and unbroken
  `α`-root strings through `β` (`rootStringR`, `rootStringQ`, `rootString_unbroken`,
  `rootString_sub_eq_cartanBracket`, `rootString_length_le_four`).
-/

open scoped RealInnerProductSpace BigOperators
open Set Function Submodule Module

noncomputable section

namespace HumphreysCh3

/-! ## §9.1 Reflections in a euclidean space (p. 42) -/

section Sec9_1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Humphreys §9.1 (p. 42): the Cartan bracket `⟨β, α⟩ = 2(β, α) / (α, α)`.
Linear in the first argument `β`, and invariant under positive scaling of the inner product. -/
def cartanBracket (β α : E) : ℝ :=
  2 * ⟪β, α⟫ / ⟪α, α⟫

@[simp]
lemma cartanBracket_zero_left (α : E) : cartanBracket (0 : E) α = 0 := by
  simp [cartanBracket]

lemma cartanBracket_add_left (β₁ β₂ α : E) :
    cartanBracket (β₁ + β₂) α = cartanBracket β₁ α + cartanBracket β₂ α := by
  simp only [cartanBracket, inner_add_left, mul_add, add_div]

lemma cartanBracket_sub_left (β₁ β₂ α : E) :
    cartanBracket (β₁ - β₂) α = cartanBracket β₁ α - cartanBracket β₂ α := by
  simp only [cartanBracket, inner_sub_left, mul_sub, sub_div]

lemma cartanBracket_neg_left (β α : E) :
    cartanBracket (-β) α = -cartanBracket β α := by
  simp only [cartanBracket, inner_neg_left, mul_neg, neg_div]

lemma cartanBracket_smul_left (c : ℝ) (β α : E) :
    cartanBracket (c • β) α = c * cartanBracket β α := by
  simp only [cartanBracket, real_inner_smul_left]
  ring

lemma cartanBracket_neg_right (β α : E) :
    cartanBracket β (-α) = -cartanBracket β α := by
  simp only [cartanBracket, inner_neg_right, inner_neg_left, neg_neg, mul_neg, neg_div]

lemma cartanBracket_smul_right {c : ℝ} (hc : c ≠ 0) (β α : E) :
    cartanBracket β (c • α) = c⁻¹ * cartanBracket β α := by
  simp only [cartanBracket, real_inner_smul_right, real_inner_smul_left]
  field_simp [hc]

lemma cartanBracket_self {α : E} (hα : α ≠ 0) : cartanBracket α α = 2 := by
  have hpos : ⟪α, α⟫ ≠ 0 := (real_inner_self_pos.mpr hα).ne'
  unfold cartanBracket
  rw [mul_div_cancel_right₀ _ hpos]

lemma cartanBracket_eq_zero_iff {β α : E} (hα : α ≠ 0) :
    cartanBracket β α = 0 ↔ ⟪β, α⟫ = 0 := by
  have hpos : ⟪α, α⟫ ≠ 0 := (real_inner_self_pos.mpr hα).ne'
  unfold cartanBracket
  rw [div_eq_zero_iff, mul_eq_zero]
  simp only [OfNat.ofNat_ne_zero, false_or, hpos, or_false]

lemma cartanBracket_pos_iff {β α : E} (hα : α ≠ 0) :
    0 < cartanBracket β α ↔ 0 < ⟪β, α⟫ := by
  have hpos : 0 < ⟪α, α⟫ := real_inner_self_pos.mpr hα
  unfold cartanBracket
  rw [div_pos_iff_of_pos_right hpos]
  constructor <;> intro h <;> linarith

lemma cartanBracket_neg_iff {β α : E} (hα : α ≠ 0) :
    cartanBracket β α < 0 ↔ ⟪β, α⟫ < 0 := by
  have hpos : 0 < ⟪α, α⟫ := real_inner_self_pos.mpr hα
  unfold cartanBracket
  rw [div_neg_iff]
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · linarith
    · linarith
  · intro h
    right
    exact ⟨by linarith, hpos⟩

lemma cartanBracket_mul_comm_ratio {α β : E} (hα : α ≠ 0) (hβ : β ≠ 0) :
    cartanBracket β α * ⟪α, α⟫ = cartanBracket α β * ⟪β, β⟫ := by
  have hα' : ⟪α, α⟫ ≠ 0 := (real_inner_self_pos.mpr hα).ne'
  have hβ' : ⟪β, β⟫ ≠ 0 := (real_inner_self_pos.mpr hβ).ne'
  simp only [cartanBracket]
  rw [div_mul_cancel₀ _ hα', div_mul_cancel₀ _ hβ', real_inner_comm]

lemma cartanBracket_mul_self_eq {α β : E} (hα : α ≠ 0) (hβ : β ≠ 0) :
    cartanBracket α β * cartanBracket β α = 4 * ⟪α, β⟫ ^ 2 / (⟪α, α⟫ * ⟪β, β⟫) := by
  simp only [cartanBracket, real_inner_comm β α]
  ring

/-- The reflecting hyperplane `P_α = {β ∈ E | (β, α) = 0}` (§9.1, p. 42). -/
def reflectingHyperplane (α : E) : Submodule ℝ E :=
  (ℝ ∙ α)ᗮ

lemma mem_reflectingHyperplane_iff {α β : E} :
    β ∈ reflectingHyperplane α ↔ ⟪β, α⟫ = 0 := by
  rw [reflectingHyperplane, Submodule.mem_orthogonal_singleton_iff_inner_left]

/-- A hyperplane in `E` is a subspace of codimension `1` (§9.1, p. 42). -/
def IsHyperplane (P : Submodule ℝ E) : Prop :=
  Module.finrank ℝ (E ⧸ P) = 1

lemma isHyperplane_reflectingHyperplane [FiniteDimensional ℝ E] {α : E} (hα : α ≠ 0) :
    IsHyperplane (reflectingHyperplane α) := by
  rw [IsHyperplane, reflectingHyperplane]
  have h1 := Submodule.finrank_quotient_add_finrank ((ℝ ∙ α)ᗮ)
  have h2 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ α)
  have h3 : Module.finrank ℝ (ℝ ∙ α) = 1 := finrank_span_singleton hα
  omega

/-- Humphreys §9.1 (p. 42): the reflection `σ_α(β) = β - ⟨β, α⟩ α` through `P_α`. -/
def reflection (α : E) : E →ₗ[ℝ] E where
  toFun β := β - cartanBracket β α • α
  map_add' β₁ β₂ := by
    simp only [cartanBracket_add_left, add_smul]
    abel
  map_smul' c β := by
    simp only [cartanBracket_smul_left, RingHom.id_apply, smul_sub, mul_smul]

@[simp]
lemma reflection_apply (α β : E) :
    reflection α β = β - cartanBracket β α • α :=
  rfl

lemma reflection_self {α : E} (hα : α ≠ 0) :
    reflection α α = -α := by
  rw [reflection_apply, cartanBracket_self hα, two_smul, sub_add_eq_sub_sub, sub_self, zero_sub]

lemma reflection_of_mem_reflectingHyperplane {α β : E} (hβ : β ∈ reflectingHyperplane α) :
    reflection α β = β := by
  rw [mem_reflectingHyperplane_iff] at hβ
  simp [reflection_apply, cartanBracket, hβ]

lemma reflection_eq_self_iff {α β : E} (hα : α ≠ 0) :
    reflection α β = β ↔ β ∈ reflectingHyperplane α := by
  rw [reflection_apply, sub_eq_self, smul_eq_zero, or_iff_left hα,
    cartanBracket_eq_zero_iff hα, mem_reflectingHyperplane_iff]

lemma reflection_smul_eq {α : E} {c : ℝ} (hc : c ≠ 0) :
    reflection (c • α) = reflection α := by
  ext β
  simp only [reflection_apply, cartanBracket_smul_right hc, smul_smul]
  have h : c⁻¹ * cartanBracket β α * c = cartanBracket β α := by field_simp [hc]
  rw [h]

lemma reflection_neg (α : E) : reflection (-α) = reflection α := by
  simpa using reflection_smul_eq (α := α) (c := -1) (by norm_num)

lemma reflection_inner (α β γ : E) :
    ⟪reflection α β, reflection α γ⟫ = ⟪β, γ⟫ := by
  by_cases hα : α = 0
  · subst hα; simp [reflection_apply]
  · have hpos : ⟪α, α⟫ ≠ 0 := (real_inner_self_pos.mpr hα).ne'
    simp only [reflection_apply, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, cartanBracket]
    have hcomm : ⟪α, γ⟫ = ⟪γ, α⟫ := real_inner_comm γ α
    rw [hcomm]
    field_simp [hpos]
    ring

lemma reflection_comp_self (α : E) :
    (reflection α).comp (reflection α) = LinearMap.id := by
  by_cases hα : α = 0
  · subst hα; ext β; simp [reflection_apply]
  · ext β
    simp only [LinearMap.comp_apply, LinearMap.id_apply, reflection_apply,
      cartanBracket_sub_left, cartanBracket_smul_left, cartanBracket_self hα]
    module

lemma reflection_involutive (α : E) : Function.Involutive (reflection α) := fun β =>
  LinearMap.congr_fun (reflection_comp_self α) β

/-- The reflection `σ_α` as a linear equivalence `E ≃ₗ[ℝ] E`. -/
def reflectionEquiv (α : E) : E ≃ₗ[ℝ] E :=
  LinearEquiv.ofLinear (reflection α) (reflection α)
    (reflection_comp_self α) (reflection_comp_self α)

@[simp]
lemma reflectionEquiv_apply (α β : E) : reflectionEquiv α β = reflection α β :=
  rfl

@[simp]
lemma reflectionEquiv_symm (α : E) : (reflectionEquiv α).symm = reflectionEquiv α :=
  rfl

@[simp]
lemma reflectionEquiv_mul_self (α : E) : reflectionEquiv α * reflectionEquiv α = 1 := by
  ext β; exact reflection_involutive α β

@[simp]
lemma reflectionEquiv_inv (α : E) : (reflectionEquiv α)⁻¹ = reflectionEquiv α :=
  rfl

lemma reflectionEquiv_ne_one {α : E} (hα : α ≠ 0) : reflectionEquiv α ≠ 1 := by
  intro h
  have h1 : reflection α α = α := by
    have := LinearEquiv.congr_fun h α
    simpa using this
  rw [reflection_self hα] at h1
  have h2 : (2 : ℝ) • α = 0 := by
    rw [two_smul]
    calc α + α = (-α) + α := by rw [h1]
      _ = 0 := neg_add_cancel α
  rcases smul_eq_zero.mp h2 with h2 | h0
  · norm_num at h2
  · exact hα h0

/-- The reflection `σ_α` as a linear isometry equivalence `E ≃ₗᵢ[ℝ] E` (orthogonal map). -/
def reflectionLinearIsometryEquiv (α : E) : E ≃ₗᵢ[ℝ] E where
  toLinearEquiv := reflectionEquiv α
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    exact reflection_inner α x x

/-- **Lemma 9.1** (Humphreys §9.1, p. 42).
Let `Φ` be a finite set which spans `E`. Suppose the reflection `σ_α` leaves `Φ` invariant
(in particular if all reflections `σ_β` for nonzero `β ∈ Φ` leave `Φ` invariant).
If `σ ∈ GL(E)` leaves `Φ` invariant, fixes pointwise a hyperplane `P` of `E`, and sends some
nonzero `α ∈ Φ` to `-α`, then `σ = σ_α` and `P = P_α`. -/
theorem lemma_9_1 [FiniteDimensional ℝ E] {Φ : Set E} (hfin : Φ.Finite)
    (hspan : Submodule.span ℝ Φ = ⊤)
    (hrefl : ∀ β ∈ Φ, β ≠ 0 → ∀ γ ∈ Φ, reflection β γ ∈ Φ)
    (σ : E ≃ₗ[ℝ] E) (hσΦ : ∀ γ ∈ Φ, σ γ ∈ Φ)
    {P : Submodule ℝ E} (hP : IsHyperplane P) (hσP : ∀ x ∈ P, σ x = x)
    {α : E} (hαΦ : α ∈ Φ) (hα0 : α ≠ 0) (hσα : σ α = -α) :
    σ = reflectionEquiv α ∧ P = reflectingHyperplane α := by
  -- Step 1: `P ⊕ ℝα = E`, so every `v ∈ E` writes as `p + c • α` with `p ∈ P`.
  have hα_not_P : α ∉ P := by
    intro hmem
    have h1 := hσP α hmem
    rw [hσα] at h1
    have h2 : (2 : ℝ) • α = 0 := by
      rw [two_smul]
      calc α + α = (-α) + α := by rw [h1]
        _ = 0 := neg_add_cancel α
    rcases smul_eq_zero.mp h2 with h2 | h0
    · norm_num at h2
    · exact hα0 h0
  have hsup : P ⊔ (ℝ ∙ α) = ⊤ := by
    let Q : Submodule ℝ E := P ⊔ (ℝ ∙ α)
    have hlt : P < Q := lt_of_le_of_ne le_sup_left fun heq =>
      hα_not_P (heq ▸ (@le_sup_right (Submodule ℝ E) _ P (ℝ ∙ α))
        (Submodule.mem_span_singleton_self α))
    have hfin1 : Module.finrank ℝ P + 1 = Module.finrank ℝ E := by
      have := Submodule.finrank_quotient_add_finrank P
      rw [IsHyperplane] at hP
      omega
    have hfin2 : Module.finrank ℝ P < Module.finrank ℝ Q :=
      Submodule.finrank_lt_finrank_of_lt hlt
    have hfin3 : Module.finrank ℝ Q ≤ Module.finrank ℝ E :=
      Submodule.finrank_le _
    exact Submodule.eq_top_of_finrank_eq (show Module.finrank ℝ Q = Module.finrank ℝ E by omega)
  -- Step 2: Consider `τ = σ * σ_α`. Show `(τ - id)^2 = 0`.
  let τ : E ≃ₗ[ℝ] E := σ * reflectionEquiv α
  have hτα : τ α = α := by
    change σ (reflection α α) = α
    rw [reflection_self hα0, map_neg, hσα, neg_neg]
  have hτ_sub_mem : ∀ v : E, τ v - v ∈ ℝ ∙ α := by
    intro v
    have hv : v ∈ P ⊔ (ℝ ∙ α) := hsup.symm ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hv with ⟨p, hp, q, hq, rfl⟩
    rcases Submodule.mem_span_singleton.mp hq with ⟨c, rfl⟩
    -- Compute `τ (p + c • α) - (p + c • α)`:
    -- First `σ_α (p + c • α) = p + c' • α`, then `σ` fixes `p` and negates `α`.
    have h1 : reflection α (p + c • α) = p + (-c - cartanBracket p α) • α := by
      rw [map_add, map_smul, reflection_apply, reflection_self hα0]
      module
    have h2 : τ (p + c • α) = p + (c + cartanBracket p α) • α := by
      change σ (reflection α (p + c • α)) = _
      rw [h1, map_add, map_smul, hσP p hp, hσα]
      module
    rw [h2]
    have h3 : (p + (c + cartanBracket p α) • α) - (p + c • α) = cartanBracket p α • α := by
      module
    rw [h3]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self α)
  let N : E →ₗ[ℝ] E := (τ : E →ₗ[ℝ] E) - LinearMap.id
  have hN_sq : N ∘ₗ N = 0 := by
    ext v
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, N, LinearMap.sub_apply,
      LinearMap.id_apply]
    rcases Submodule.mem_span_singleton.mp (hτ_sub_mem v) with ⟨c, hc⟩
    change τ (τ v - v) - (τ v - v) = 0
    rw [← hc, map_smul, hτα, sub_self]
  -- Step 3: Since `τ` maps finite spanning `Φ` into itself (and is injective), `τ^k = 1` for some `k ≥ 1`.
  have hτΦ : ∀ γ ∈ Φ, τ γ ∈ Φ := fun γ hγ =>
    hσΦ _ (hrefl α hαΦ hα0 γ hγ)
  haveI : Finite Φ := hfin.to_subtype
  let f : Φ → Φ := fun x => ⟨τ x.1, hτΦ x.1 x.2⟩
  have hf_inj : Function.Injective f := fun x y h =>
    Subtype.ext (τ.injective (congrArg Subtype.val h))
  let e : Equiv.Perm Φ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have he_pos : 0 < orderOf e := orderOf_pos e
  let k : ℕ := orderOf e
  have hk_pow : τ ^ k = 1 := by
    apply LinearEquiv.toLinearMap_injective
    refine LinearMap.ext_on (s := Φ) hspan fun γ hγ => ?_
    have hpow_iter : ∀ n : ℕ, ((τ ^ n : E ≃ₗ[ℝ] E) : E →ₗ[ℝ] E) γ = ((e ^ n) ⟨γ, hγ⟩).1 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', pow_succ']
        change τ (((τ ^ n : E ≃ₗ[ℝ] E) : E →ₗ[ℝ] E) γ) = (e ((e ^ n) ⟨γ, hγ⟩)).1
        rw [ih]
        rfl
    change ((τ ^ k : E ≃ₗ[ℝ] E) : E →ₗ[ℝ] E) γ = γ
    rw [hpow_iter k, pow_orderOf_eq_one e]
    rfl
  -- Step 4: `(id + N)^k = id + k • N` since `N^2 = 0`, forcing `k • N = 0`, hence `N = 0`, `τ = 1`.
  have hτ_eq_add : (τ : E →ₗ[ℝ] E) = LinearMap.id + N := by
    ext v; simp [N]
  have hpow_N : ∀ n : ℕ, ((τ ^ n : E ≃ₗ[ℝ] E) : E →ₗ[ℝ] E) = LinearMap.id + (n : ℝ) • N := by
    intro n
    induction n with
    | zero =>
      ext v; simp
    | succ n ih =>
      have hmul : ((τ ^ (n + 1) : E ≃ₗ[ℝ] E) : E →ₗ[ℝ] E) =
          ((τ : E →ₗ[ℝ] E) ∘ₗ ((τ ^ n : E ≃ₗ[ℝ] E) : E →ₗ[ℝ] E)) := by
        rw [pow_succ']
        rfl
      rw [hmul, ih, hτ_eq_add]
      ext v
      have hNv : N (N v) = 0 := LinearMap.congr_fun hN_sq v
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
        LinearMap.smul_apply, map_add, map_smul, hNv, smul_zero, add_zero, Nat.cast_add,
        Nat.cast_one]
      module
  have hN_zero : N = 0 := by
    have h1 := hpow_N k
    rw [hk_pow] at h1
    have h2 : (k : ℝ) • N = 0 := by
      ext v
      have hv := LinearMap.congr_fun h1 v
      simp only [LinearEquiv.coe_one, LinearMap.id_apply, LinearMap.add_apply,
        LinearMap.smul_apply] at hv
      have : (k : ℝ) • N v = 0 := by
        have := congrArg (fun w => w - v) hv
        simpa using this.symm
      simpa using this
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he_pos.ne'
    ext v
    have hv := LinearMap.congr_fun h2 v
    simp only [LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_zero, hk_ne, false_or] at hv
    exact hv
  have hτ_one : τ = 1 := by
    apply LinearEquiv.toLinearMap_injective
    rw [hτ_eq_add, hN_zero, add_zero]
    rfl
  have hσ_eq : σ = reflectionEquiv α := by
    calc σ = σ * (reflectionEquiv α * reflectionEquiv α) := by simp
      _ = (σ * reflectionEquiv α) * reflectionEquiv α := (mul_assoc _ _ _).symm
      _ = 1 * reflectionEquiv α := by rw [show σ * reflectionEquiv α = τ from rfl, hτ_one]
      _ = reflectionEquiv α := one_mul _
  refine ⟨hσ_eq, ?_⟩
  -- Finally `P = P_α` since `P ≤ P_α` and both have codimension 1.
  have hP_le : P ≤ reflectingHyperplane α := by
    intro x hx
    rw [← reflection_eq_self_iff hα0]
    have := hσP x hx
    rwa [hσ_eq, reflectionEquiv_apply] at this
  have hfin_eq : Module.finrank ℝ P = Module.finrank ℝ (reflectingHyperplane α) := by
    have h1 := Submodule.finrank_quotient_add_finrank P
    have h2 := Submodule.finrank_quotient_add_finrank (reflectingHyperplane α)
    have h3 := isHyperplane_reflectingHyperplane hα0
    rw [IsHyperplane] at hP h3
    omega
  exact Submodule.eq_of_le_of_finrank_eq hP_le hfin_eq

end Sec9_1

/-! ## §9.2 Root systems (pp. 42–43) -/

section Sec9_2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A set of vectors `Φ ⊂ E` satisfying `(R1)`, `(R3)`, `(R4)` (possibly non-reduced),
used in Exercises 9.9 and 12.3 (Humphreys pp. 42, 46, 66). -/
structure NonReducedRootSystem (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] where
  /-- The set of roots `Φ ⊂ E`. -/
  Φ : Set E
  /-- `(R1)` finiteness. -/
  finite : Φ.Finite
  /-- `(R1)` spanning. -/
  span_eq_top : Submodule.span ℝ Φ = ⊤
  /-- `(R1)` does not contain `0`. -/
  zero_notMem : (0 : E) ∉ Φ
  /-- `(R3)` every reflection `σ_α` (`α ∈ Φ`) leaves `Φ` invariant. -/
  reflection_mapsTo : ∀ α ∈ Φ, ∀ β ∈ Φ, reflection α β ∈ Φ
  /-- `(R4)` integrality: `⟨β, α⟩ ∈ ℤ` for all `α, β ∈ Φ`. -/
  pairing_int : ∀ α ∈ Φ, ∀ β ∈ Φ, ∃ n : ℤ, cartanBracket β α = n

/-- Humphreys §9.2 (p. 42): a (reduced) **root system** `Φ` in a euclidean space `E`,
defined literally by axioms `(R1)`–`(R4)`. -/
structure HumphreysRootSystem (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] extends NonReducedRootSystem E where
  /-- `(R2)` if `α ∈ Φ`, the only scalar multiples of `α` in `Φ` are `±α`. -/
  reduced : ∀ α ∈ Φ, ∀ c : ℝ, c • α ∈ Φ → c = 1 ∨ c = -1

namespace NonReducedRootSystem

variable (R : NonReducedRootSystem E)

lemma ne_zero {α : E} (hα : α ∈ R.Φ) : α ≠ 0 := fun h => R.zero_notMem (h ▸ hα)

lemma neg_mem {α : E} (hα : α ∈ R.Φ) : -α ∈ R.Φ := by
  have h := R.reflection_mapsTo α hα α hα
  rwa [reflection_self (R.ne_zero hα)] at h

lemma neg_mem_iff {α : E} : -α ∈ R.Φ ↔ α ∈ R.Φ :=
  ⟨fun h => by simpa using R.neg_mem h, R.neg_mem⟩

lemma neg_image_eq : Neg.neg '' R.Φ = R.Φ := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact R.neg_mem hy
  · intro hx; exact ⟨-x, R.neg_mem hx, neg_neg x⟩

lemma reflection_image_eq {α : E} (hα : α ∈ R.Φ) : reflection α '' R.Φ = R.Φ := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact R.reflection_mapsTo α hα y hy
  · intro hx
    exact ⟨reflection α x, R.reflection_mapsTo α hα x hx, reflection_involutive α x⟩

/-- The integer Cartan pairing `⟨β, α⟩ ∈ ℤ` for `α, β ∈ Φ`. -/
def cartanInt (β α : E) (hβ : β ∈ R.Φ) (hα : α ∈ R.Φ) : ℤ :=
  (R.pairing_int α hα β hβ).choose

@[simp]
lemma cartanInt_cast {β α : E} (hβ : β ∈ R.Φ) (hα : α ∈ R.Φ) :
    (R.cartanInt β α hβ hα : ℝ) = cartanBracket β α :=
  (R.pairing_int α hα β hβ).choose_spec.symm

end NonReducedRootSystem

namespace HumphreysRootSystem

variable (R : HumphreysRootSystem E)

/-- The rank `ℓ = dim E` of the root system `Φ` (§9.3, p. 43). -/
def rank (_R : HumphreysRootSystem E) : ℕ := Module.finrank ℝ E

lemma ne_zero {α : E} (hα : α ∈ R.Φ) : α ≠ 0 := R.toNonReducedRootSystem.ne_zero hα

lemma neg_mem {α : E} (hα : α ∈ R.Φ) : -α ∈ R.Φ := R.toNonReducedRootSystem.neg_mem hα

lemma neg_mem_iff {α : E} : -α ∈ R.Φ ↔ α ∈ R.Φ := R.toNonReducedRootSystem.neg_mem_iff

lemma reflection_image_eq {α : E} (hα : α ∈ R.Φ) : reflection α '' R.Φ = R.Φ :=
  R.toNonReducedRootSystem.reflection_image_eq hα

instance : Finite R.Φ := R.finite.to_subtype

/-- The Weyl group `W` of `Φ`: the subgroup of `GL(E)` generated by `{σ_α | α ∈ Φ}` (§9.2, p. 43). -/
def weylGroup : Subgroup (E ≃ₗ[ℝ] E) :=
  Subgroup.closure {g | ∃ α ∈ R.Φ, g = reflectionEquiv α}

lemma reflectionEquiv_mem_weylGroup {α : E} (hα : α ∈ R.Φ) :
    reflectionEquiv α ∈ R.weylGroup :=
  Subgroup.subset_closure ⟨α, hα, rfl⟩

lemma weylGroup_mapsTo {w : E ≃ₗ[ℝ] E} (hw : w ∈ R.weylGroup) :
    ∀ β ∈ R.Φ, w β ∈ R.Φ := by
  induction hw using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with ⟨α, hα, rfl⟩
    exact R.reflection_mapsTo α hα
  | one => intro β hβ; exact hβ
  | mul x y _ _ hx hy => intro β hβ; exact hx _ (hy β hβ)
  | inv x _ hx =>
    -- Since `x` maps finite `Φ` injectively into `Φ`, it is surjective on `Φ`.
    intro β hβ
    haveI : Finite R.Φ := R.finite.to_subtype
    let f : R.Φ → R.Φ := fun y => ⟨x y.1, hx y.1 y.2⟩
    have hf : Function.Bijective f :=
      Finite.injective_iff_bijective.mp fun a b h =>
        Subtype.ext (x.injective (congrArg Subtype.val h))
    rcases hf.2 ⟨β, hβ⟩ with ⟨y, hy⟩
    have hxy : x y.1 = β := congrArg Subtype.val hy
    have : x⁻¹ β = y.1 := by rw [← hxy]; exact x.symm_apply_apply y.1
    rw [this]
    exact y.2

lemma weylGroup_image_eq {w : E ≃ₗ[ℝ] E} (hw : w ∈ R.weylGroup) :
    (w : E → E) '' R.Φ = R.Φ := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact R.weylGroup_mapsTo hw y hy
  · intro hx
    refine ⟨w⁻¹ x, R.weylGroup_mapsTo (R.weylGroup.inv_mem hw) x hx, ?_⟩
    exact w.apply_symm_apply x

lemma weylGroup_inner {w : E ≃ₗ[ℝ] E} (hw : w ∈ R.weylGroup) (x y : E) :
    ⟪w x, w y⟫ = ⟪x, y⟫ := by
  induction hw using Subgroup.closure_induction generalizing x y with
  | mem g hg =>
    rcases hg with ⟨α, _, rfl⟩
    exact reflection_inner α x y
  | one => rfl
  | mul a b _ _ ha hb =>
    change ⟪a (b x), a (b y)⟫ = ⟪x, y⟫
    rw [ha, hb]
  | inv a _ ha =>
    have := ha (a⁻¹ x) (a⁻¹ y)
    simpa using this.symm

/-- Every `w ∈ W` restricts to a permutation of `Φ`, giving a group homomorphism `W →* Perm Φ`
(§9.2, p. 43). -/
def weylGroupToPerm : R.weylGroup →* Equiv.Perm R.Φ where
  toFun w :=
    { toFun := fun α => ⟨w.1 α.1, R.weylGroup_mapsTo w.2 α.1 α.2⟩
      invFun := fun α => ⟨w.1⁻¹ α.1, R.weylGroup_mapsTo (R.weylGroup.inv_mem w.2) α.1 α.2⟩
      left_inv := fun α => Subtype.ext (w.1.symm_apply_apply α.1)
      right_inv := fun α => Subtype.ext (w.1.apply_symm_apply α.1) }
  map_one' := by ext α; rfl
  map_mul' w₁ w₂ := by ext α; rfl

lemma weylGroupToPerm_injective : Function.Injective R.weylGroupToPerm := by
  intro w₁ w₂ h
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  refine LinearMap.ext_on (s := R.Φ) R.span_eq_top fun α hα => ?_
  have := congrArg (fun e : Equiv.Perm R.Φ => (e ⟨α, hα⟩).1) h
  exact this

/-- The Weyl group `W` is finite (§9.2, p. 43). -/
instance finite_weylGroup : Finite R.weylGroup :=
  Finite.of_injective R.weylGroupToPerm R.weylGroupToPerm_injective

/-- **Lemma 9.2** (Humphreys §9.2, p. 43).
If `σ ∈ GL(E)` leaves `Φ` invariant, then `σ σ_α σ⁻¹ = σ_{σ(α)}` for all `α ∈ Φ`, and
`⟨σ(β), σ(α)⟩ = ⟨β, α⟩` for all `α, β ∈ Φ`. -/
theorem lemma_9_2 (σ : E ≃ₗ[ℝ] E) (hσ : ∀ γ ∈ R.Φ, σ γ ∈ R.Φ) :
    (∀ α ∈ R.Φ, σ * reflectionEquiv α * σ⁻¹ = reflectionEquiv (σ α)) ∧
    (∀ α ∈ R.Φ, ∀ β ∈ R.Φ, cartanBracket (σ β) (σ α) = cartanBracket β α) := by
  have hσ_img : (σ : E → E) '' R.Φ = R.Φ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hσ y hy
    · intro hx
      haveI : Finite R.Φ := R.finite.to_subtype
      let f : R.Φ → R.Φ := fun y => ⟨σ y.1, hσ y.1 y.2⟩
      have hf : Function.Bijective f :=
        Finite.injective_iff_bijective.mp fun a b h =>
          Subtype.ext (σ.injective (congrArg Subtype.val h))
      rcases hf.2 ⟨x, hx⟩ with ⟨y, hy⟩
      exact ⟨y.1, y.2, congrArg Subtype.val hy⟩
  have hconj : ∀ α ∈ R.Φ, σ * reflectionEquiv α * σ⁻¹ = reflectionEquiv (σ α) := by
    intro α hα
    let τ : E ≃ₗ[ℝ] E := σ * reflectionEquiv α * σ⁻¹
    have hτΦ : ∀ γ ∈ R.Φ, τ γ ∈ R.Φ := by
      intro γ hγ
      have hγ' : σ⁻¹ γ ∈ R.Φ := by
        rw [← hσ_img] at hγ
        rcases hγ with ⟨y, hy, rfl⟩
        simpa using hy
      exact hσ _ (R.reflection_mapsTo α hα _ hγ')
    let P : Submodule ℝ E := (reflectingHyperplane α).map (σ : E →ₗ[ℝ] E)
    have hP : IsHyperplane P := by
      rw [IsHyperplane]
      have h1 := Submodule.finrank_quotient_add_finrank P
      have h2 := Submodule.finrank_quotient_add_finrank (reflectingHyperplane α)
      have h3 : Module.finrank ℝ P = Module.finrank ℝ (reflectingHyperplane α) :=
        LinearEquiv.finrank_eq (σ.submoduleMap (reflectingHyperplane α)).symm
      have h4 := isHyperplane_reflectingHyperplane (R.ne_zero hα)
      rw [IsHyperplane] at h4
      omega
    have hτP : ∀ x ∈ P, τ x = x := by
      rintro x ⟨y, hy, rfl⟩
      change σ (reflection α (σ.symm (σ y))) = σ y
      rw [σ.symm_apply_apply, reflection_of_mem_reflectingHyperplane hy]
    have hτα : τ (σ α) = -(σ α) := by
      change σ (reflection α (σ.symm (σ α))) = -σ α
      rw [σ.symm_apply_apply, reflection_self (R.ne_zero hα), map_neg]
    exact (lemma_9_1 R.finite R.span_eq_top (fun β hβ _ => R.reflection_mapsTo β hβ)
      τ hτΦ hP hτP (hσ α hα) (R.ne_zero (hσ α hα)) hτα).1
  refine ⟨hconj, ?_⟩
  intro α hα β hβ
  have h1 := LinearEquiv.congr_fun (hconj α hα) (σ β)
  change σ (reflection α (σ.symm (σ β))) = reflection (σ α) (σ β) at h1
  rw [σ.symm_apply_apply, reflection_apply, map_sub, map_smul, reflection_apply] at h1
  have h2 : (cartanBracket (σ β) (σ α) - cartanBracket β α) • (σ α) = 0 := by
    rw [sub_smul]
    have hsub := congrArg (fun v => σ β - v) h1
    simp only [sub_sub_cancel] at hsub
    exact sub_eq_zero.mpr hsub.symm
  rcases smul_eq_zero.mp h2 with hzero | hα0
  · linarith
  · exact absurd hα0 (R.ne_zero (hσ α hα))

/-- The automorphism group `Aut Φ = {σ ∈ GL(E) | σ(Φ) = Φ}` (§9.2, p. 43). -/
def autGroup : Subgroup (E ≃ₗ[ℝ] E) where
  carrier := {σ | ∀ α ∈ R.Φ, σ α ∈ R.Φ}
  one_mem' _ hα := hα
  mul_mem' {σ τ} hσ hτ α hα := hσ _ (hτ α hα)
  inv_mem' {σ} hσ α hα := by
    haveI : Finite R.Φ := R.finite.to_subtype
    let f : R.Φ → R.Φ := fun y => ⟨σ y.1, hσ y.1 y.2⟩
    have hf : Function.Bijective f :=
      Finite.injective_iff_bijective.mp fun a b h =>
        Subtype.ext (σ.injective (congrArg Subtype.val h))
    rcases hf.2 ⟨α, hα⟩ with ⟨y, hy⟩
    have hxy : σ y.1 = α := congrArg Subtype.val hy
    have : σ⁻¹ α = y.1 := by rw [← hxy]; exact σ.symm_apply_apply y.1
    rw [this]
    exact y.2

lemma mem_autGroup_iff {σ : E ≃ₗ[ℝ] E} :
    σ ∈ R.autGroup ↔ (σ : E → E) '' R.Φ = R.Φ := by
  constructor
  · intro hσ
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hσ y hy
    · intro hx
      refine ⟨σ⁻¹ x, R.autGroup.inv_mem hσ x hx, σ.apply_symm_apply x⟩
  · intro himg α hα
    rw [← himg]
    exact ⟨α, hα, rfl⟩

lemma weylGroup_le_autGroup : R.weylGroup ≤ R.autGroup :=
  fun _ hw => R.weylGroup_mapsTo hw

end HumphreysRootSystem

/-- Humphreys §9.2 (p. 43): an **isomorphism of root systems** `(Φ, E) ≃ (Φ', E')` is a
vector space isomorphism `ϕ : E ≃ₗ[ℝ] E'` (not necessarily an isometry) sending `Φ` onto `Φ'`
and preserving Cartan brackets `⟨ϕ(β), ϕ(α)⟩ = ⟨β, α⟩` for all `α, β ∈ Φ`. -/
structure RootSystemIso {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (R₁ : HumphreysRootSystem E₁) (R₂ : HumphreysRootSystem E₂) where
  /-- The underlying linear isomorphism `E₁ ≃ₗ[ℝ] E₂`. -/
  toLinearEquiv : E₁ ≃ₗ[ℝ] E₂
  /-- `ϕ(Φ₁) = Φ₂`. -/
  image_roots : (toLinearEquiv : E₁ → E₂) '' R₁.Φ = R₂.Φ
  /-- Preservation of Cartan brackets `⟨ϕ(β), ϕ(α)⟩ = ⟨β, α⟩`. -/
  map_cartanBracket : ∀ α ∈ R₁.Φ, ∀ β ∈ R₁.Φ,
    cartanBracket (toLinearEquiv β) (toLinearEquiv α) = cartanBracket β α

namespace RootSystemIso

variable {E₁ E₂ E₃ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃] [FiniteDimensional ℝ E₃]
  {R₁ : HumphreysRootSystem E₁} {R₂ : HumphreysRootSystem E₂} {R₃ : HumphreysRootSystem E₃}

lemma map_mem (ϕ : RootSystemIso R₁ R₂) {α : E₁} (hα : α ∈ R₁.Φ) :
    ϕ.toLinearEquiv α ∈ R₂.Φ := by
  rw [← ϕ.image_roots]; exact ⟨α, hα, rfl⟩

lemma symm_map_mem (ϕ : RootSystemIso R₁ R₂) {β : E₂} (hβ : β ∈ R₂.Φ) :
    ϕ.toLinearEquiv.symm β ∈ R₁.Φ := by
  rw [← ϕ.image_roots] at hβ
  rcases hβ with ⟨α, hα, rfl⟩
  simpa using hα

/-- Identity isomorphism. -/
def refl (R : HumphreysRootSystem E₁) : RootSystemIso R R where
  toLinearEquiv := LinearEquiv.refl ℝ E₁
  image_roots := by ext x; simp
  map_cartanBracket _ _ _ _ := rfl

/-- Inverse of a root system isomorphism. -/
def symm (ϕ : RootSystemIso R₁ R₂) : RootSystemIso R₂ R₁ where
  toLinearEquiv := ϕ.toLinearEquiv.symm
  image_roots := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ϕ.symm_map_mem hy
    · intro hx; exact ⟨ϕ.toLinearEquiv x, ϕ.map_mem hx, ϕ.toLinearEquiv.symm_apply_apply x⟩
  map_cartanBracket α hα β hβ := by
    have h := ϕ.map_cartanBracket _ (ϕ.symm_map_mem hα) _ (ϕ.symm_map_mem hβ)
    simpa using h.symm

/-- Composition of root system isomorphisms. -/
def trans (ϕ : RootSystemIso R₁ R₂) (ψ : RootSystemIso R₂ R₃) : RootSystemIso R₁ R₃ where
  toLinearEquiv := ϕ.toLinearEquiv.trans ψ.toLinearEquiv
  image_roots := by
    change (ψ.toLinearEquiv ∘ ϕ.toLinearEquiv) '' R₁.Φ = R₃.Φ
    rw [Set.image_comp, ϕ.image_roots, ψ.image_roots]
  map_cartanBracket α hα β hβ := by
    change cartanBracket (ψ.toLinearEquiv (ϕ.toLinearEquiv β))
      (ψ.toLinearEquiv (ϕ.toLinearEquiv α)) = _
    rw [ψ.map_cartanBracket _ (ϕ.map_mem hα) _ (ϕ.map_mem hβ),
      ϕ.map_cartanBracket α hα β hβ]

lemma map_reflection (ϕ : RootSystemIso R₁ R₂) {α : E₁} (hα : α ∈ R₁.Φ) (x : E₁) :
    reflection (ϕ.toLinearEquiv α) (ϕ.toLinearEquiv x) = ϕ.toLinearEquiv (reflection α x) := by
  -- Both sides are linear in `x` and agree on the spanning set `R₁.Φ`.
  have hlin : (reflection (ϕ.toLinearEquiv α)).comp (ϕ.toLinearEquiv : E₁ →ₗ[ℝ] E₂) =
      (ϕ.toLinearEquiv : E₁ →ₗ[ℝ] E₂).comp (reflection α) := by
    refine LinearMap.ext_on (s := R₁.Φ) R₁.span_eq_top fun β hβ => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, reflection_apply, map_sub, map_smul,
      ϕ.map_cartanBracket α hα β hβ]
  exact LinearMap.congr_fun hlin x

/-- An isomorphism `ϕ : R₁ ≃ R₂` induces a natural isomorphism of Weyl groups
`σ ↦ ϕ ∘ σ ∘ ϕ⁻¹` (§9.2, p. 43). -/
def weylGroupEquiv (ϕ : RootSystemIso R₁ R₂) : R₁.weylGroup ≃* R₂.weylGroup := by
  have hconj : ∀ w ∈ R₁.weylGroup,
      ϕ.toLinearEquiv.symm.trans (w.trans ϕ.toLinearEquiv) ∈ R₂.weylGroup := by
    intro w hw
    induction hw using Subgroup.closure_induction with
    | mem g hg =>
      rcases hg with ⟨α, hα, rfl⟩
      have heq : ϕ.toLinearEquiv.symm.trans ((reflectionEquiv α).trans ϕ.toLinearEquiv) =
          reflectionEquiv (ϕ.toLinearEquiv α) := by
        ext y
        change ϕ.toLinearEquiv (reflection α (ϕ.toLinearEquiv.symm y)) =
          reflection (ϕ.toLinearEquiv α) y
        rw [← ϕ.map_reflection hα, ϕ.toLinearEquiv.apply_symm_apply]
      rw [heq]
      exact R₂.reflectionEquiv_mem_weylGroup (ϕ.map_mem hα)
    | one =>
      have : ϕ.toLinearEquiv.symm.trans ((1 : E₁ ≃ₗ[ℝ] E₁).trans ϕ.toLinearEquiv) = 1 := by
        ext y; simp
      rw [this]; exact R₂.weylGroup.one_mem
    | mul a b _ _ ha hb =>
      have : ϕ.toLinearEquiv.symm.trans ((a * b).trans ϕ.toLinearEquiv) =
          (ϕ.toLinearEquiv.symm.trans (a.trans ϕ.toLinearEquiv)) *
          (ϕ.toLinearEquiv.symm.trans (b.trans ϕ.toLinearEquiv)) := by
        ext y; simp [mul_apply_eq_comp]
      rw [this]; exact R₂.weylGroup.mul_mem ha hb
    | inv a _ ha =>
      have : ϕ.toLinearEquiv.symm.trans (a⁻¹.trans ϕ.toLinearEquiv) =
          (ϕ.toLinearEquiv.symm.trans (a.trans ϕ.toLinearEquiv))⁻¹ := by
        ext y; rfl
      rw [this]; exact R₂.weylGroup.inv_mem ha
  have hconj_symm : ∀ w ∈ R₂.weylGroup,
      ϕ.toLinearEquiv.trans (w.trans ϕ.toLinearEquiv.symm) ∈ R₁.weylGroup := by
    intro w hw
    have hψ : ∀ w ∈ R₂.weylGroup,
        ϕ.symm.toLinearEquiv.symm.trans (w.trans ϕ.symm.toLinearEquiv) ∈ R₁.weylGroup := by
      intro w' hw'
      induction hw' using Subgroup.closure_induction with
      | mem g hg =>
        rcases hg with ⟨β, hβ, rfl⟩
        have heq : ϕ.symm.toLinearEquiv.symm.trans
            ((reflectionEquiv β).trans ϕ.symm.toLinearEquiv) =
            reflectionEquiv (ϕ.symm.toLinearEquiv β) := by
          ext y
          change ϕ.symm.toLinearEquiv (reflection β (ϕ.symm.toLinearEquiv.symm y)) =
            reflection (ϕ.symm.toLinearEquiv β) y
          rw [← ϕ.symm.map_reflection hβ, ϕ.symm.toLinearEquiv.apply_symm_apply]
        rw [heq]
        exact R₁.reflectionEquiv_mem_weylGroup (ϕ.symm.map_mem hβ)
      | one =>
        have : ϕ.symm.toLinearEquiv.symm.trans
            ((1 : E₂ ≃ₗ[ℝ] E₂).trans ϕ.symm.toLinearEquiv) = 1 := by ext y; simp
        rw [this]; exact R₁.weylGroup.one_mem
      | mul a b _ _ ha hb =>
        have : ϕ.symm.toLinearEquiv.symm.trans ((a * b).trans ϕ.symm.toLinearEquiv) =
            (ϕ.symm.toLinearEquiv.symm.trans (a.trans ϕ.symm.toLinearEquiv)) *
            (ϕ.symm.toLinearEquiv.symm.trans (b.trans ϕ.symm.toLinearEquiv)) := by
          ext y; simp [mul_apply_eq_comp]
        rw [this]; exact R₁.weylGroup.mul_mem ha hb
      | inv a _ ha =>
        have : ϕ.symm.toLinearEquiv.symm.trans (a⁻¹.trans ϕ.symm.toLinearEquiv) =
            (ϕ.symm.toLinearEquiv.symm.trans (a.trans ϕ.symm.toLinearEquiv))⁻¹ := by
          ext y; rfl
        rw [this]; exact R₁.weylGroup.inv_mem ha
    exact hψ w hw
  exact
    { toFun := fun w => ⟨ϕ.toLinearEquiv.symm.trans (w.1.trans ϕ.toLinearEquiv), hconj w.1 w.2⟩
      invFun := fun w => ⟨ϕ.toLinearEquiv.trans (w.1.trans ϕ.toLinearEquiv.symm), hconj_symm w.1 w.2⟩
      left_inv := fun w => by apply Subtype.ext; ext x; simp
      right_inv := fun w => by apply Subtype.ext; ext y; simp
      map_mul' := fun w₁ w₂ => by apply Subtype.ext; ext x; simp [mul_apply_eq_comp] }

/-- Construct a `RootSystemIso` from an isometry preserving the root set (since isometries
automatically preserve Cartan brackets). -/
def ofLinearIsometryEquiv (ϕ : E₁ ≃ₗᵢ[ℝ] E₂) (himg : (ϕ : E₁ → E₂) '' R₁.Φ = R₂.Φ) :
    RootSystemIso R₁ R₂ where
  toLinearEquiv := ϕ.toLinearEquiv
  image_roots := himg
  map_cartanBracket α _ β _ := by
    simp [cartanBracket, ϕ.inner_map_map]

/-- By Lemma 9.2, elements of `R.autGroup` are literally the self-isomorphisms `RootSystemIso R R`
(§9.2, p. 43). -/
def autGroupEquivIso (R : HumphreysRootSystem E₁) : R.autGroup ≃ RootSystemIso R R where
  toFun σ :=
    { toLinearEquiv := σ.1
      image_roots := (R.mem_autGroup_iff).mp σ.2
      map_cartanBracket := (R.lemma_9_2 σ.1 σ.2).2 }
  invFun ϕ := ⟨ϕ.toLinearEquiv, (R.mem_autGroup_iff).mpr ϕ.image_roots⟩
  left_inv σ := by apply Subtype.ext; rfl
  right_inv ϕ := by cases ϕ; rfl

end RootSystemIso

/-! ### Dual (inverse) root system `Φ^∨` (§9.2, p. 43) -/

/-- The coroot vector `α^∨ = 2α / (α, α)` (§9.2, p. 43). -/
def corootVec (α : E) : E :=
  (2 / ⟪α, α⟫) • α

lemma corootVec_ne_zero {α : E} (hα : α ≠ 0) : corootVec α ≠ 0 := by
  have hpos : (2 : ℝ) / ⟪α, α⟫ ≠ 0 := div_ne_zero two_ne_zero (real_inner_self_pos.mpr hα).ne'
  exact smul_ne_zero hpos hα

lemma inner_corootVec_self {α : E} (hα : α ≠ 0) :
    ⟪corootVec α, corootVec α⟫ = 4 / ⟪α, α⟫ := by
  have hpos : ⟪α, α⟫ ≠ 0 := (real_inner_self_pos.mpr hα).ne'
  simp only [corootVec, real_inner_smul_left, real_inner_smul_right]
  field_simp [hpos]
  ring

lemma corootVec_involutive {α : E} (hα : α ≠ 0) : corootVec (corootVec α) = α := by
  have hpos : ⟪α, α⟫ ≠ 0 := (real_inner_self_pos.mpr hα).ne'
  rw [corootVec, inner_corootVec_self hα, corootVec, smul_smul]
  have h1 : 2 / (4 / ⟪α, α⟫) * (2 / ⟪α, α⟫) = 1 := by field_simp [hpos]; ring
  rw [h1, one_smul]

lemma corootVec_inj {α β : E} (hα : α ≠ 0) (hβ : β ≠ 0) (h : corootVec α = corootVec β) :
    α = β := by
  rw [← corootVec_involutive hα, ← corootVec_involutive hβ, h]

lemma cartanBracket_corootVec {α β : E} (hα : α ≠ 0) (hβ : β ≠ 0) :
    cartanBracket (corootVec α) (corootVec β) = cartanBracket β α := by
  have hα' : ⟪α, α⟫ ≠ 0 := (real_inner_self_pos.mpr hα).ne'
  have hβ' : ⟪β, β⟫ ≠ 0 := (real_inner_self_pos.mpr hβ).ne'
  rw [cartanBracket, inner_corootVec_self hβ]
  simp only [corootVec, real_inner_smul_left, real_inner_smul_right, cartanBracket,
    real_inner_comm α β]
  field_simp [hα', hβ']
  ring

lemma reflection_corootVec {α : E} (hα : α ≠ 0) :
    reflection (corootVec α) = reflection α :=
  reflection_smul_eq (div_ne_zero two_ne_zero (real_inner_self_pos.mpr hα).ne')

lemma reflection_apply_corootVec {α β : E} (hβ : β ≠ 0) :
    reflection α (corootVec β) = corootVec (reflection α β) := by
  simp only [corootVec, map_smul, reflection_inner]

/-- Humphreys §9.2 (p. 43) & Exercise 9.2 (p. 46): the dual (inverse) root system `Φ^∨`. -/
def HumphreysRootSystem.dual (R : HumphreysRootSystem E) : HumphreysRootSystem E where
  Φ := corootVec '' R.Φ
  finite := R.finite.image corootVec
  span_eq_top := by
    rw [eq_top_iff, ← R.span_eq_top, Submodule.span_le]
    intro α hα
    have hmem : corootVec α ∈ Submodule.span ℝ (corootVec '' R.Φ) :=
      Submodule.subset_span ⟨α, hα, rfl⟩
    have hα_eq : α = (⟪α, α⟫ / 2) • corootVec α := by
      have hpos : ⟪α, α⟫ ≠ 0 := (real_inner_self_pos.mpr (R.ne_zero hα)).ne'
      simp only [corootVec, smul_smul]
      have : ⟪α, α⟫ / 2 * (2 / ⟪α, α⟫) = 1 := by field_simp [hpos]
      rw [this, one_smul]
    rw [hα_eq]
    exact Submodule.smul_mem _ _ hmem
  zero_notMem := by
    rintro ⟨α, hα, h0⟩
    exact corootVec_ne_zero (R.ne_zero hα) h0
  reduced := by
    rintro _ ⟨α, hα, rfl⟩ c ⟨β, hβ, hEq⟩
    have hα0 := R.ne_zero hα
    have hβ0 := R.ne_zero hβ
    have hc : (c * (⟪β, β⟫ / ⟪α, α⟫)) • α = β := by
      have hαp : ⟪α, α⟫ ≠ 0 := (real_inner_self_pos.mpr hα0).ne'
      have hβp : ⟪β, β⟫ ≠ 0 := (real_inner_self_pos.mpr hβ0).ne'
      have h1 : (⟪β, β⟫ / 2) • corootVec β = (⟪β, β⟫ / 2) • (c • corootVec α) :=
        congrArg ((⟪β, β⟫ / 2) • ·) hEq
      simp only [corootVec, smul_smul] at h1
      have hL : ⟪β, β⟫ / 2 * (2 / ⟪β, β⟫) = 1 := by field_simp [hβp]
      have hR : ⟪β, β⟫ / 2 * (c * (2 / ⟪α, α⟫)) = c * (⟪β, β⟫ / ⟪α, α⟫) := by
        field_simp [hαp]
      rw [hL, one_smul, hR] at h1
      exact h1.symm
    rcases R.reduced α hα _ (hc ▸ hβ) with h1 | h1
    · left
      have h2 : β = α := by rw [← hc, h1, one_smul]
      rw [h2] at h1
      have hαp : ⟪α, α⟫ ≠ 0 := (real_inner_self_pos.mpr hα0).ne'
      rw [div_self hαp, mul_one] at h1
      exact h1
    · right
      have h2 : β = -α := by rw [← hc, h1, neg_one_smul]
      rw [h2] at h1
      have hαp : ⟪α, α⟫ ≠ 0 := (real_inner_self_pos.mpr hα0).ne'
      simp only [inner_neg_left, inner_neg_right, neg_neg, div_self hαp, mul_one] at h1
      exact h1
  reflection_mapsTo := by
    rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩
    rw [reflection_corootVec (R.ne_zero hα), reflection_apply_corootVec (R.ne_zero hβ)]
    exact ⟨reflection α β, R.reflection_mapsTo α hα β hβ, rfl⟩
  pairing_int := by
    rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩
    rw [cartanBracket_corootVec (R.ne_zero hβ) (R.ne_zero hα)]
    exact R.pairing_int β hβ α hα

lemma HumphreysRootSystem.dual_weylGroup (R : HumphreysRootSystem E) :
    R.dual.weylGroup = R.weylGroup := by
  apply le_antisymm
  · rw [HumphreysRootSystem.weylGroup, Subgroup.closure_le]
    rintro _ ⟨_, ⟨α, hα, rfl⟩, rfl⟩
    have : reflectionEquiv (corootVec α) = reflectionEquiv α := by
      ext x; exact LinearMap.congr_fun (reflection_corootVec (R.ne_zero hα)) x
    rw [this]
    exact R.reflectionEquiv_mem_weylGroup hα
  · rw [HumphreysRootSystem.weylGroup, Subgroup.closure_le]
    rintro _ ⟨α, hα, rfl⟩
    have : reflectionEquiv α = reflectionEquiv (corootVec α) := by
      ext x; exact (LinearMap.congr_fun (reflection_corootVec (R.ne_zero hα)) x).symm
    rw [this]
    exact R.dual.reflectionEquiv_mem_weylGroup ⟨α, hα, rfl⟩

lemma HumphreysRootSystem.dual_dual (R : HumphreysRootSystem E) :
    R.dual.dual = R := by
  have hΦ : R.dual.dual.Φ = R.Φ := by
    ext x
    constructor
    · rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩
      rwa [corootVec_involutive (R.ne_zero hα)]
    · intro hx
      exact ⟨corootVec x, ⟨x, hx, rfl⟩, corootVec_involutive (R.ne_zero hx)⟩
  cases R with
  | mk toNR hred =>
    cases toNR
    simp only [HumphreysRootSystem.dual, HumphreysRootSystem.mk.injEq,
      NonReducedRootSystem.mk.injEq] at hΦ ⊢
    exact hΦ

end Sec9_2

/-! ## Canonical bridges: Mathlib `RootPairing` and Ch. II Theorem 8.5 -/

section Bridges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a finite-dimensional real inner product space, `innerₗ E : E →ₗ[ℝ] E →ₗ[ℝ] ℝ` is a
perfect pairing. -/
instance innerₗ_isPerfPair : (innerₗ E).IsPerfPair := by
  let e : E ≃ₗ[ℝ] Module.Dual ℝ E :=
    LinearEquiv.ofBijective (innerₗ E) <| by
      have hinj : Function.Injective (innerₗ E) := by
        intro x y h
        have h0 : innerₗ E (x - y) = 0 := by rw [map_sub, h, sub_self]
        have h1 : ⟪x - y, x - y⟫ = 0 := LinearMap.congr_fun h0 (x - y)
        exact sub_eq_zero.mp (inner_self_eq_zero.mp h1)
      have hfin : Module.finrank ℝ E = Module.finrank ℝ (Module.Dual ℝ E) :=
        Subspace.dual_finrank_eq.symm
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
  have hbij : Function.Bijective (innerₗ E) := e.bijective
  have hflip : (innerₗ E).flip = innerₗ E := by
    ext x y; exact real_inner_comm x y
  exact ⟨hbij, hflip.symm ▸ hbij⟩

namespace HumphreysRootSystem

variable (R : HumphreysRootSystem E)

/-- Canonical Mathlib `RootPairing R.Φ ℝ E E` associated to a Humphreys Euclidean root system `R`,
with `toLinearMap = innerₗ E`, `root α = α`, and `coroot α = α^∨`. -/
def toRootPairing : RootPairing R.Φ ℝ E E where
  toLinearMap := innerₗ E
  isPerfPair_toLinearMap := innerₗ_isPerfPair
  root := Function.Embedding.subtype (· ∈ R.Φ)
  coroot :=
    { toFun := fun α => corootVec α.1
      inj' := fun α β h => Subtype.ext (corootVec_inj (R.ne_zero α.2) (R.ne_zero β.2) h) }
  root_coroot_two α := by
    change ⟪α.1, corootVec α.1⟫ = 2
    have hpos : ⟪α.1, α.1⟫ ≠ 0 := (real_inner_self_pos.mpr (R.ne_zero α.2)).ne'
    simp only [corootVec, real_inner_smul_right]
    field_simp [hpos]
  reflectionPerm α :=
    { toFun := fun β => ⟨reflection α.1 β.1, R.reflection_mapsTo α.1 α.2 β.1 β.2⟩
      invFun := fun β => ⟨reflection α.1 β.1, R.reflection_mapsTo α.1 α.2 β.1 β.2⟩
      left_inv := fun β => Subtype.ext (reflection_involutive α.1 β.1)
      right_inv := fun β => Subtype.ext (reflection_involutive α.1 β.1) }
  reflectionPerm_root α β := by
    change β.1 - ⟪β.1, corootVec α.1⟫ • α.1 = reflection α.1 β.1
    simp only [corootVec, real_inner_smul_right, reflection_apply, cartanBracket]
    congr 2; ring
  reflectionPerm_coroot α β := by
    change corootVec β.1 - ⟪α.1, corootVec β.1⟫ • corootVec α.1 =
      corootVec (reflection α.1 β.1)
    rw [← reflection_apply_corootVec (R.ne_zero β.2), reflection_apply]
    have hα : ⟪α.1, α.1⟫ ≠ 0 := (real_inner_self_pos.mpr (R.ne_zero α.2)).ne'
    have hβ : ⟪β.1, β.1⟫ ≠ 0 := (real_inner_self_pos.mpr (R.ne_zero β.2)).ne'
    have hcoeff : ⟪α.1, corootVec β.1⟫ • corootVec α.1 =
        cartanBracket (corootVec β.1) α.1 • α.1 := by
      simp only [cartanBracket, corootVec, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm α.1 β.1, smul_smul]
      congr 1
      field_simp [hα, hβ]
    rw [hcoeff]

@[simp]
lemma toRootPairing_root (α : R.Φ) : R.toRootPairing.root α = α.1 := rfl

@[simp]
lemma toRootPairing_coroot (α : R.Φ) : R.toRootPairing.coroot α = corootVec α.1 := rfl

@[simp]
lemma toRootPairing_pairing (β α : R.Φ) :
    R.toRootPairing.pairing β α = cartanBracket β.1 α.1 := by
  change ⟪β.1, corootVec α.1⟫ = 2 * ⟪β.1, α.1⟫ / ⟪α.1, α.1⟫
  simp only [corootVec, real_inner_smul_right]
  ring

@[simp]
lemma toRootPairing_coroot' (α : R.Φ) (v : E) :
    R.toRootPairing.coroot' α v = cartanBracket v α.1 := by
  change ⟪v, corootVec α.1⟫ = 2 * ⟪v, α.1⟫ / ⟪α.1, α.1⟫
  simp only [corootVec, real_inner_smul_right]
  ring

@[simp]
lemma toRootPairing_reflection (α : R.Φ) :
    R.toRootPairing.reflection α = reflectionEquiv α.1 := by
  ext v
  simp only [RootPairing.reflection_apply, toRootPairing_coroot', toRootPairing_root,
    reflectionEquiv_apply, reflection_apply]

instance toRootPairing_isRootSystem : R.toRootPairing.IsRootSystem where
  span_root_eq_top := by
    have : Set.range R.toRootPairing.root = R.Φ := Subtype.range_coe
    rw [this, R.span_eq_top]
  span_coroot_eq_top := by
    have : Set.range R.toRootPairing.coroot = corootVec '' R.Φ := by
      ext x
      simp only [Set.mem_range, Set.mem_image, toRootPairing_coroot]
      exact ⟨fun ⟨α, h⟩ => ⟨α.1, α.2, h⟩, fun ⟨α, hα, h⟩ => ⟨⟨α, hα⟩, h⟩⟩
    rw [this]
    exact R.dual.span_eq_top

instance toRootPairing_isCrystallographic : R.toRootPairing.IsCrystallographic where
  exists_value β α := by
    rw [toRootPairing_pairing]
    rcases R.pairing_int α.1 α.2 β.1 β.2 with ⟨n, hn⟩
    exact ⟨n, hn.symm⟩

instance toRootPairing_isReduced : R.toRootPairing.IsReduced where
  eq_or_eq_neg α β hdep := by
    have hα0 : α.1 ≠ 0 := R.ne_zero α.2
    have hβ0 : β.1 ≠ 0 := R.ne_zero β.2
    rw [Fintype.linearIndependent_iff] at hdep
    push_neg at hdep
    rcases hdep with ⟨f, hf, i, hi⟩
    rw [Fin.sum_univ_two] at hf
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, toRootPairing_root] at hf
    have ha : f 0 ≠ 0 := by
      intro h0
      rw [h0, zero_smul, zero_add] at hf
      rcases smul_eq_zero.mp hf with h1 | hβ0'
      · fin_cases i
        · exact hi h0
        · exact hi h1
      · exact hβ0 hβ0'
    have hβ_eq : (-(f 0)⁻¹ * f 1) • β.1 = α.1 := by
      have h1 : f 0 • α.1 = (-f 1) • β.1 := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hf
      have h2 := congrArg ((f 0)⁻¹ • ·) h1
      simp only [smul_smul, inv_mul_cancel₀ ha, one_smul] at h2
      rw [h2]; congr 1; ring
    rcases R.reduced β.1 β.2 (-(f 0)⁻¹ * f 1) (hβ_eq ▸ α.2) with h1 | h1
    · left; simp only [toRootPairing_root]; rw [← hβ_eq, h1, one_smul]
    · right; simp only [toRootPairing_root]; rw [← hβ_eq, h1, neg_one_smul]

/-- The Euclidean inner product `innerₗ E` is a `RootPositiveForm ℝ` for `R.toRootPairing`. -/
def toRootPositiveForm : R.toRootPairing.RootPositiveForm ℝ where
  form := innerₗ E
  symm := ⟨fun x y => real_inner_comm y x⟩
  isOrthogonal_reflection α := by
    intro x y
    change ⟪R.toRootPairing.reflection α x, R.toRootPairing.reflection α y⟫ = ⟪x, y⟫
    rw [toRootPairing_reflection]
    exact reflection_inner α.1 x y
  exists_eq α β := ⟨⟪α.1, β.1⟫, rfl⟩
  exists_pos_eq α := ⟨⟪α.1, α.1⟫, real_inner_self_pos.mpr (R.ne_zero α.2), rfl⟩

/-- Canonical isomorphism between `R.autGroup` and Mathlib's `R.toRootPairing.Aut`. -/
def autGroupEquivMathlib : R.autGroup ≃* R.toRootPairing.Aut where
  toFun σ :=
    let e : Equiv.Perm R.Φ :=
      { toFun := fun α => ⟨σ.1 α.1, σ.2 α.1 α.2⟩
        invFun := fun α => ⟨σ.1⁻¹ α.1, R.autGroup.inv_mem σ.2 α.1 α.2⟩
        left_inv := fun α => Subtype.ext (σ.1.symm_apply_apply α.1)
        right_inv := fun α => Subtype.ext (σ.1.apply_symm_apply α.1) }
    let cwEquiv : E ≃ₗ[ℝ] E :=
      (innerₗ E).toPerfPair.trans (σ.1.dualMap.trans (innerₗ E).toPerfPair.symm)
    have hcoroot : ∀ β : R.Φ, cwEquiv (corootVec β.1) = corootVec (e.symm β).1 := by
      intro β
      apply (innerₗ E).toPerfPair.injective
      change (innerₗ E).toPerfPair ((innerₗ E).toPerfPair.symm
        (σ.1.dualMap ((innerₗ E).toPerfPair (corootVec β.1)))) =
        (innerₗ E).toPerfPair (corootVec (e.symm β).1)
      rw [LinearEquiv.apply_symm_apply]
      refine LinearMap.ext_on (s := R.Φ) R.span_eq_top fun α hα => ?_
      change ⟪corootVec β.1, σ.1 α⟫ = ⟪corootVec (σ.1⁻¹ β.1), α⟫
      rw [real_inner_comm (σ.1 α) (corootVec β.1), real_inner_comm α (corootVec (σ.1⁻¹ β.1))]
      have h1 : ⟪σ.1 α, corootVec β.1⟫ = cartanBracket (σ.1 α) β.1 := by
        simp only [corootVec, real_inner_smul_right, cartanBracket]; ring
      have h2 : ⟪α, corootVec (σ.1⁻¹ β.1)⟫ = cartanBracket α (σ.1⁻¹ β.1) := by
        simp only [corootVec, real_inner_smul_right, cartanBracket]; ring
      rw [h1, h2]
      have h3 := (R.lemma_9_2 σ.1 σ.2).2 (σ.1⁻¹ β.1) (R.autGroup.inv_mem σ.2 β.1 β.2) α hα
      simpa using h3
    { weightMap := σ.1.toLinearMap
      coweightMap := cwEquiv.toLinearMap
      indexEquiv := e
      bijective_weightMap := σ.1.bijective
      bijective_coweightMap := cwEquiv.bijective
      weight_coweight_transpose := by
        ext x y
        change ⟪σ.1 y, x⟫ = ⟪y, cwEquiv x⟫
        have hflip : ⟪y, cwEquiv x⟫ = ⟪cwEquiv x, y⟫ := real_inner_comm _ _
        rw [hflip]
        change ⟪σ.1 y, x⟫ = (innerₗ E).toPerfPair (cwEquiv x) y
        change ⟪σ.1 y, x⟫ = (innerₗ E).toPerfPair ((innerₗ E).toPerfPair.symm
          (σ.1.dualMap ((innerₗ E).toPerfPair x))) y
        rw [LinearEquiv.apply_symm_apply]
        change ⟪σ.1 y, x⟫ = ⟪x, σ.1 y⟫
        exact real_inner_comm _ _
      root_weightMap := by ext α; rfl
      coroot_coweightMap := by ext β; exact hcoroot β }
  invFun u :=
    ⟨u.weightEquiv, fun α hα => by
      have h := congrFun u.root_weightMap ⟨α, hα⟩
      change u.weightEquiv α = (u.indexEquiv ⟨α, hα⟩).1 at h
      rw [h]
      exact (u.indexEquiv ⟨α, hα⟩).2⟩
  left_inv σ := by apply Subtype.ext; ext x; rfl
  right_inv u := by
    apply RootPairing.Equiv.weightHom_injective R.toRootPairing
    ext x; rfl
  map_mul' σ τ := by
    apply RootPairing.Equiv.weightHom_injective R.toRootPairing
    ext x; rfl

lemma autGroupEquivMathlib_reflection (α : R.Φ) :
    R.autGroupEquivMathlib ⟨reflectionEquiv α.1, R.reflection_mapsTo α.1 α.2⟩ =
      RootPairing.Equiv.reflection R.toRootPairing α := by
  apply RootPairing.Equiv.weightHom_injective R.toRootPairing
  ext x
  change reflection α.1 x = R.toRootPairing.reflection α x
  rw [toRootPairing_reflection, reflectionEquiv_apply]

/-- Canonical isomorphism between Humphreys's `R.weylGroup` and Mathlib's
`R.toRootPairing.weylGroup`. -/
def weylGroupEquivMathlib : R.weylGroup ≃* R.toRootPairing.weylGroup := by
  let f : R.weylGroup →* R.toRootPairing.Aut :=
    R.autGroupEquivMathlib.toMonoidHom.comp (Subgroup.inclusion R.weylGroup_le_autGroup)
  have hf_inj : Function.Injective f :=
    R.autGroupEquivMathlib.injective.comp (Subgroup.inclusion_injective R.weylGroup_le_autGroup)
  have hf_range : f.range = R.toRootPairing.weylGroup := by
    apply le_antisymm
    · rintro u ⟨⟨w, hw⟩, rfl⟩
      induction hw using Subgroup.closure_induction with
      | mem g hg =>
        rcases hg with ⟨α, hα, rfl⟩
        have h1 : f ⟨reflectionEquiv α, R.reflectionEquiv_mem_weylGroup hα⟩ =
            RootPairing.Equiv.reflection R.toRootPairing ⟨α, hα⟩ :=
          R.autGroupEquivMathlib_reflection ⟨α, hα⟩
        rw [h1]
        exact R.toRootPairing.reflection_mem_weylGroup ⟨α, hα⟩
      | one =>
        have : f ⟨1, R.weylGroup.one_mem⟩ = 1 := f.map_one
        rw [this]; exact R.toRootPairing.weylGroup.one_mem
      | mul a b ha hb iha ihb =>
        have : f ⟨a * b, R.weylGroup.mul_mem ha hb⟩ = f ⟨a, ha⟩ * f ⟨b, hb⟩ :=
          f.map_mul ⟨a, ha⟩ ⟨b, hb⟩
        rw [this]; exact R.toRootPairing.weylGroup.mul_mem iha ihb
      | inv a ha iha =>
        have : f ⟨a⁻¹, R.weylGroup.inv_mem ha⟩ = (f ⟨a, ha⟩)⁻¹ :=
          f.map_inv ⟨a, ha⟩
        rw [this]; exact R.toRootPairing.weylGroup.inv_mem iha
    · rw [RootPairing.weylGroup, Subgroup.closure_le]
      rintro _ ⟨α, rfl⟩
      exact ⟨⟨reflectionEquiv α.1, R.reflectionEquiv_mem_weylGroup α.2⟩,
        R.autGroupEquivMathlib_reflection α⟩
  exact (MulEquiv.ofBijective f.rangeRestrict
    ⟨fun x y h => hf_inj (congrArg Subtype.val h), f.rangeRestrict_surjective⟩).trans
    (MulEquiv.subgroupCongr hf_range)

end HumphreysRootSystem

/-! ### Bridge from Chapter II Theorem 8.5 (`HumphreysCh2.theorem_8_5`) -/

section Ch2Bridge

variable {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]
variable {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
variable [LieAlgebra.HasTrivialRadical F L] [Nontrivial L]
variable (H : LieSubalgebra F L)

/-- Equip `HumphreysCh2.rootRealSpace H` with a `Core` real inner product from `realInvForm H`
(Ch. II §8.5, p. 40). -/
def rootRealSpaceInnerCore [H.IsCartanSubalgebra] :
    InnerProductSpace.Core ℝ (HumphreysCh2.rootRealSpace H) where
  inner x y := HumphreysCh2.realInvForm H x y
  conj_inner_symm x y := by
    simp only [starRingEnd_apply, star_trivial]
    exact (HumphreysCh2.realInvForm_euclidean H).1.eq y x
  re_inner_nonneg x := by
    by_cases hx : x = 0
    · simp [hx]
    · exact le_of_lt ((HumphreysCh2.realInvForm_euclidean H).2.2.1 x hx)
  add_left x y z := map_add (HumphreysCh2.realInvForm H) x y |> fun h => LinearMap.congr_fun h z
  smul_left x y r := by
    simp only [starRingEnd_apply, star_trivial]
    exact LinearMap.congr_fun (map_smul (HumphreysCh2.realInvForm H) r x) y
  definite x hx := by
    by_contra hne
    exact ((HumphreysCh2.realInvForm_euclidean H).2.2.1 x hne).ne' hx

/-- Bridge from Chapter II Theorem 8.5 (p. 40) to Chapter III §9.2 (`HumphreysRootSystem`):
the roots `Φ = Set.range (rootToReal H)` in `E = rootRealSpace H` with the Euclidean form
`realInvForm H` literally form a `HumphreysRootSystem`! -/
theorem ofSemisimpleLieAlgebra (hH : HumphreysCh2.IsMaximalToral H) :
    letI : H.IsCartanSubalgebra := HumphreysCh2.isCartanSubalgebra_of_isMaximalToral H hH
    letI : LieModule.IsTriangularizable F H L := HumphreysCh2.isTriangularizable_of_isToral H hH.1
    letI : NormedAddCommGroup (HumphreysCh2.rootRealSpace H) :=
      @InnerProductSpace.Core.toNormedAddCommGroup ℝ _ _ _ _ (rootRealSpaceInnerCore H)
    letI : InnerProductSpace ℝ (HumphreysCh2.rootRealSpace H) :=
      InnerProductSpace.ofCore (rootRealSpaceInnerCore H).toCore
    letI : FiniteDimensional ℝ (HumphreysCh2.rootRealSpace H) :=
      Module.Finite.of_fg_top ⟨(Set.finite_range (HumphreysCh2.rootToReal H)).toFinset, by
        rw [Set.Finite.coe_toFinset]
        exact (HumphreysCh2.theorem_8_5 H hH).1.1⟩
    Nonempty { R : HumphreysRootSystem (HumphreysCh2.rootRealSpace H) //
      R.Φ = Set.range (HumphreysCh2.rootToReal H) } := by
  letI : H.IsCartanSubalgebra := HumphreysCh2.isCartanSubalgebra_of_isMaximalToral H hH
  letI : LieModule.IsTriangularizable F H L := HumphreysCh2.isTriangularizable_of_isToral H hH.1
  letI : NormedAddCommGroup (HumphreysCh2.rootRealSpace H) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ _ _ _ _ (rootRealSpaceInnerCore H)
  letI : InnerProductSpace ℝ (HumphreysCh2.rootRealSpace H) :=
    InnerProductSpace.ofCore (rootRealSpaceInnerCore H).toCore
  letI : FiniteDimensional ℝ (HumphreysCh2.rootRealSpace H) :=
    Module.Finite.of_fg_top ⟨(Set.finite_range (HumphreysCh2.rootToReal H)).toFinset, by
      rw [Set.Finite.coe_toFinset]
      exact (HumphreysCh2.theorem_8_5 H hH).1.1⟩
  have h85 := HumphreysCh2.theorem_8_5 H hH
  refine ⟨⟨{
    Φ := Set.range (HumphreysCh2.rootToReal H)
    finite := Set.finite_range _
    span_eq_top := h85.1.1
    zero_notMem := h85.1.2
    reduced := by
      rintro _ ⟨α, rfl⟩ c hc
      exact (h85.2.1 α).2 c hc
    reflection_mapsTo := by
      rintro _ ⟨α, rfl⟩ _ ⟨β, rfl⟩
      exact h85.2.2.1 α β
    pairing_int := by
      rintro _ ⟨α, rfl⟩ _ ⟨β, rfl⟩
      exact h85.2.2.2 α β }, rfl⟩⟩

end Ch2Bridge

end Bridges

/-! ## §9.3 Examples: Rank 1 (`A₁`) and Figure 1 Rank 2 (`A₁ × A₁`, `A₂`, `B₂`, `G₂`) -/

section Sec9_3

/-- Helper: build a concrete Euclidean vector in `EuclideanSpace ℝ (Fin 2)`. -/
def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

@[simp]
lemma vec2_apply_0 (x y : ℝ) : vec2 x y 0 = x := rfl

@[simp]
lemma vec2_apply_1 (x y : ℝ) : vec2 x y 1 = y := rfl

lemma vec2_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> assumption

lemma inner_vec2 (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪vec2 x₁ y₁, vec2 x₂ y₂⟫ = x₁ * x₂ + y₁ * y₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [vec2_apply_0, vec2_apply_1, RCLike.inner_apply, conj_trivial]
  ring

lemma vec2_add (x₁ y₁ x₂ y₂ : ℝ) : vec2 x₁ y₁ + vec2 x₂ y₂ = vec2 (x₁ + x₂) (y₁ + y₂) :=
  vec2_ext rfl rfl

lemma vec2_sub (x₁ y₁ x₂ y₂ : ℝ) : vec2 x₁ y₁ - vec2 x₂ y₂ = vec2 (x₁ - x₂) (y₁ - y₂) :=
  vec2_ext rfl rfl

lemma vec2_neg (x y : ℝ) : -vec2 x y = vec2 (-x) (-y) :=
  vec2_ext rfl rfl

lemma vec2_smul (c x y : ℝ) : c • vec2 x y = vec2 (c * x) (c * y) :=
  vec2_ext rfl rfl

lemma vec2_zero : (0 : EuclideanSpace ℝ (Fin 2)) = vec2 0 0 :=
  vec2_ext rfl rfl

lemma vec2_eq_iff (x₁ y₁ x₂ y₂ : ℝ) : vec2 x₁ y₁ = vec2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h => ⟨congrArg (fun v => v 0) h, congrArg (fun v => v 1) h⟩,
   fun ⟨h0, h1⟩ => vec2_ext h0 h1⟩

lemma vec2_span_top {u v : EuclideanSpace ℝ (Fin 2)} (hdet : u 0 * v 1 - u 1 * v 0 ≠ 0) :
    Submodule.span ℝ ({u, v} : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  let d := u 0 * v 1 - u 1 * v 0
  let a := (w 0 * v 1 - w 1 * v 0) / d
  let b := (u 0 * w 1 - u 1 * w 0) / d
  have hw : w = a • u + b • v := by
    apply vec2_ext
    · change w.ofLp 0 = a * u.ofLp 0 + b * v.ofLp 0
      dsimp only [a, b, d]
      have hd : u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0 ≠ 0 := hdet
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]
      ring
    · change w.ofLp 1 = a * u.ofLp 1 + b * v.ofLp 1
      dsimp only [a, b, d]
      have hd : u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0 ≠ 0 := hdet
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]
      ring
  rw [hw]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- Helper: build a concrete Euclidean vector in `EuclideanSpace ℝ (Fin 1)`. -/
def vec1 (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm ![x]

@[simp]
lemma vec1_apply_0 (x : ℝ) : vec1 x 0 = x := rfl

lemma inner_vec1 (x y : ℝ) : ⟪vec1 x, vec1 y⟫ = x * y := by
  rw [PiLp.inner_apply, Fin.sum_univ_one]
  simp only [vec1_apply_0, RCLike.inner_apply, conj_trivial]
  ring

/-- The rank-1 root system `A₁ = {±1}` in `ℝ¹` (§9.3, p. 43). -/
def rootSystemA1 : HumphreysRootSystem (EuclideanSpace ℝ (Fin 1)) where
  Φ := {vec1 1, vec1 (-1)}
  finite := Set.toFinite _
  span_eq_top := by
    rw [eq_top_iff]
    intro v _
    have hv : v = (v 0) • vec1 1 := by ext i; fin_cases i; simp
    rw [hv]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  zero_notMem := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor <;> intro h <;> have h0 := congrArg (fun v => v 0) h <;> norm_num at h0
  reduced := by
    intro α hα c hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hα hc
    rcases hα with rfl | rfl <;> rcases hc with hc | hc <;>
      have h0 := congrArg (fun v => v 0) hc <;> simp at h0 <;>
      [left; right; right; left] <;> linarith
  reflection_mapsTo := by
    intro α hα β hβ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hα hβ ⊢
    rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl
    · right; ext i; fin_cases i
      simp only [reflection_apply, cartanBracket, inner_vec1, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, vec1_apply_0]; norm_num
    · left; ext i; fin_cases i
      simp only [reflection_apply, cartanBracket, inner_vec1, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, vec1_apply_0]; norm_num
    · right; ext i; fin_cases i
      simp only [reflection_apply, cartanBracket, inner_vec1, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, vec1_apply_0]; norm_num
    · left; ext i; fin_cases i
      simp only [reflection_apply, cartanBracket, inner_vec1, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, vec1_apply_0]; norm_num
  pairing_int := by
    intro α hα β hβ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hα hβ
    rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl
    · exact ⟨2, by simp only [cartanBracket, inner_vec1]; norm_num⟩
    · exact ⟨-2, by simp only [cartanBracket, inner_vec1]; norm_num⟩
    · exact ⟨-2, by simp only [cartanBracket, inner_vec1]; norm_num⟩
    · exact ⟨2, by simp only [cartanBracket, inner_vec1]; norm_num⟩

/-- §9.3 (p. 43): every rank-1 root system is isomorphic to `A₁`, and `W(A₁)` has order `2`. -/
theorem rank_one_iso_A1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : HumphreysRootSystem E) (hrank : R.rank = 1) :
    Nonempty (RootSystemIso R rootSystemA1) := by
  have hne : R.Φ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 := R.span_eq_top
    rw [hemp, Submodule.span_empty] at h0
    have hfin : Module.finrank ℝ E = 0 := by
      rw [← finrank_top ℝ E, ← h0]; exact finrank_bot ℝ E
    rw [HumphreysRootSystem.rank] at hrank
    omega
  rcases hne with ⟨α, hα⟩
  have hα0 : α ≠ 0 := R.ne_zero hα
  have hspanα : ℝ ∙ α = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton hα0]
    exact hrank.symm
  have hΦ_eq : R.Φ = {α, -α} := by
    ext β
    constructor
    · intro hβ
      have hmem : β ∈ ℝ ∙ α := hspanα.symm ▸ Submodule.mem_top
      rcases Submodule.mem_span_singleton.mp hmem with ⟨c, rfl⟩
      rcases R.reduced α hα c hβ with rfl | rfl
      · simp
      · simp
    · rintro (rfl | rfl)
      · exact hα
      · exact R.neg_mem hα
  -- Direct linear equiv `v ↦ vec1 (⟪v, α⟫ / ⟪α, α⟫)` with inverse `x ↦ (x 0) • α`.
  have hαp : ⟪α, α⟫ ≠ 0 := (real_inner_self_pos.mpr hα0).ne'
  have hv10 : vec1 1 ≠ 0 := fun h => by
    have := congrArg (fun v => v 0) h; norm_num at this
  let fwd : E →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun v => vec1 (⟪v, α⟫ / ⟪α, α⟫)
      map_add' := fun u v => by
        ext i; fin_cases i
        change ⟪u + v, α⟫ / ⟪α, α⟫ = ⟪u, α⟫ / ⟪α, α⟫ + ⟪v, α⟫ / ⟪α, α⟫
        rw [inner_add_left, add_div]
      map_smul' := fun r v => by
        ext i; fin_cases i
        change ⟪r • v, α⟫ / ⟪α, α⟫ = r * (⟪v, α⟫ / ⟪α, α⟫)
        rw [real_inner_smul_left, mul_div_assoc] }
  let inv : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] E :=
    { toFun := fun x => (x 0) • α
      map_add' := fun x y => by simp [PiLp.add_apply, add_smul]
      map_smul' := fun r x => by simp [PiLp.smul_apply, mul_smul] }
  let ϕ : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    LinearEquiv.ofLinear fwd inv
      (by
        ext x i; fin_cases i
        change ⟪x 0 • α, α⟫ / ⟪α, α⟫ = x 0
        rw [real_inner_smul_left, mul_div_cancel_right₀ _ hαp])
      (by
        refine LinearMap.ext_on (s := {α}) hspanα fun v hv => ?_
        rw [Set.mem_singleton_iff.mp hv]
        change (⟪α, α⟫ / ⟪α, α⟫) • α = α
        rw [div_self hαp, one_smul])
  have hϕα : ϕ α = vec1 1 := by
    ext i; fin_cases i
    change ⟪α, α⟫ / ⟪α, α⟫ = 1
    exact div_self hαp
  have hϕneg : ϕ (-α) = vec1 (-1) := by
    rw [map_neg, hϕα]; ext i; fin_cases i; simp
  refine ⟨⟨ϕ, ?_, ?_⟩⟩
  · rw [hΦ_eq]
    ext y
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, rootSystemA1]
    constructor
    · rintro ⟨x, rfl | rfl, rfl⟩
      · left; exact hϕα
      · right; exact hϕneg
    · rintro (rfl | rfl)
      · exact ⟨α, Or.inl rfl, hϕα⟩
      · exact ⟨-α, Or.inr rfl, hϕneg⟩
  · intro x hx y hy
    rw [hΦ_eq] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rw [hϕα, cartanBracket_self hα0, cartanBracket_self hv10]
    · rw [hϕα, hϕneg, cartanBracket_neg_left, cartanBracket_self hα0]
      simp only [cartanBracket, inner_vec1]; norm_num
    · rw [hϕα, hϕneg, cartanBracket_neg_right, cartanBracket_self hα0]
      simp only [cartanBracket, inner_vec1]; norm_num
    · rw [hϕneg, cartanBracket_neg_left, cartanBracket_neg_right, neg_neg,
        cartanBracket_self hα0]
      simp only [cartanBracket, inner_vec1]; norm_num

lemma card_weylGroup_A1 : Nat.card rootSystemA1.weylGroup = 2 := by
  classical
  let s : rootSystemA1.weylGroup := ⟨reflectionEquiv (vec1 1),
    rootSystemA1.reflectionEquiv_mem_weylGroup (by simp [rootSystemA1])⟩
  have hs_ne : s ≠ 1 := by
    intro h
    have h1 := congrArg Subtype.val h
    exact reflectionEquiv_ne_one (α := vec1 1) (by
      intro h0; have := congrArg (fun v => v 0) h0; norm_num at this) h1
  have hW_eq : (Set.univ : Set rootSystemA1.weylGroup) = {1, s} := by
    ext w
    simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
    have hmem : w.1 (vec1 1) ∈ rootSystemA1.Φ :=
      rootSystemA1.weylGroup_mapsTo w.2 (vec1 1) (by simp [rootSystemA1])
    simp only [rootSystemA1, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h1 | h2
    · left
      apply Subtype.ext; apply LinearEquiv.toLinearMap_injective
      refine LinearMap.ext_on (s := rootSystemA1.Φ) rootSystemA1.span_eq_top fun x hx => ?_
      simp only [rootSystemA1, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact h1
      · have hneg : vec1 (-1) = -vec1 1 := by ext i; fin_cases i; simp
        rw [hneg, map_neg]; simpa using congrArg Neg.neg h1
    · right
      apply Subtype.ext; apply LinearEquiv.toLinearMap_injective
      refine LinearMap.ext_on (s := rootSystemA1.Φ) rootSystemA1.span_eq_top fun x hx => ?_
      simp only [rootSystemA1, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      have hs1 : s.1 (vec1 1) = vec1 (-1) := by
        ext i; fin_cases i
        simp only [s, reflectionEquiv_apply, reflection_apply, cartanBracket, inner_vec1,
          PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vec1_apply_0]; norm_num
      rcases hx with rfl | rfl
      · exact h2.trans hs1.symm
      · have hneg : vec1 (-1) = -vec1 1 := by ext i; fin_cases i; simp
        rw [hneg, map_neg, map_neg]
        exact congrArg Neg.neg (h2.trans hs1.symm)
  haveI : Fintype rootSystemA1.weylGroup := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have hcard : Fintype.card rootSystemA1.weylGroup = ({1, s} : Finset rootSystemA1.weylGroup).card := by
    change Finset.univ.card = _
    congr 1; ext w
    have hw : w ∈ (Set.univ : Set rootSystemA1.weylGroup) := Set.mem_univ w
    rw [hW_eq] at hw
    simpa using hw
  rw [hcard, Finset.card_pair hs_ne.symm]

/-- Helper to check `(R1)–(R4)` for explicit finite subsets of `ℝ²` given as a `Finset`. -/
private lemma reduced_of_finset_norm_check {S : Set (EuclideanSpace ℝ (Fin 2))}
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∉ S)
    (hcheck : ∀ α ∈ S, ∀ β ∈ S, α 0 * β 1 = α 1 * β 0 → β = α ∨ β = -α) :
    ∀ α ∈ S, ∀ c : ℝ, c • α ∈ S → c = 1 ∨ c = -1 := by
  intro α hα c hc
  have hα0 : α ≠ 0 := fun h => h0 (h ▸ hα)
  have hcol : α 0 * (c • α) 1 = α 1 * (c • α) 0 := by simp [PiLp.smul_apply]; ring
  rcases hcheck α hα (c • α) hc hcol with h1 | h1
  · left
    have : (c - 1) • α = 0 := by rw [sub_smul, one_smul, h1, sub_self]
    rcases smul_eq_zero.mp this with h2 | h2
    · linarith
    · exact absurd h2 hα0
  · right
    have : (c + 1) • α = 0 := by rw [add_smul, one_smul, h1, neg_add_cancel]
    rcases smul_eq_zero.mp this with h2 | h2
    · linarith
    · exact absurd h2 hα0

/-- Generic constructor for a rank-2 root system on `ℝ²` specified by a finite set of integer
coordinate pairs `S : Finset (ℤ × ℤ)` embedded via `(a, b) ↦ vec2 a b`. -/
def mkInt2RootSystem (S : Finset (ℤ × ℤ))
    (h0 : ∀ p ∈ S, p.1 * p.1 + p.2 * p.2 ≠ 0)
    (hspan : ∃ u ∈ S, ∃ v ∈ S, u.1 * v.2 - u.2 * v.1 ≠ 0)
    (hcol : ∀ p ∈ S, ∀ q ∈ S, p.1 * q.2 = p.2 * q.1 → q = p ∨ q = (-p.1, -p.2))
    (hdvd : ∀ p ∈ S, ∀ q ∈ S, (p.1 * p.1 + p.2 * p.2) ∣ 2 * (q.1 * p.1 + q.2 * p.2))
    (hrefl : ∀ p ∈ S, ∀ q ∈ S,
      let k := (2 * (q.1 * p.1 + q.2 * p.2)) / (p.1 * p.1 + p.2 * p.2)
      (q.1 - k * p.1, q.2 - k * p.2) ∈ S) :
    HumphreysRootSystem (EuclideanSpace ℝ (Fin 2)) where
  Φ := (fun p : ℤ × ℤ => vec2 (p.1 : ℝ) (p.2 : ℝ)) '' (S : Set (ℤ × ℤ))
  finite := S.finite_toSet.image _
  span_eq_top := by
    rcases hspan with ⟨u, hu, v, hv, hdet⟩
    have hdetR : (u.1 : ℝ) * (v.2 : ℝ) - (u.2 : ℝ) * (v.1 : ℝ) ≠ 0 := by
      exact_mod_cast hdet
    rw [eq_top_iff, ← vec2_span_top (u := vec2 u.1 u.2) (v := vec2 v.1 v.2) hdetR]
    apply Submodule.span_mono
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨u, hu, rfl⟩
    · exact ⟨v, hv, rfl⟩
  zero_notMem := by
    rintro ⟨p, hp, hzero⟩
    dsimp only at hzero
    rw [vec2_zero, vec2_eq_iff] at hzero
    have h1 : p.1 = 0 := by exact_mod_cast hzero.1
    have h2 : p.2 = 0 := by exact_mod_cast hzero.2
    exact h0 p hp (by rw [h1, h2]; norm_num)
  reduced := reduced_of_finset_norm_check
    (by
      rintro ⟨p, hp, hzero⟩
      dsimp only at hzero
      rw [vec2_zero, vec2_eq_iff] at hzero
      have h1 : p.1 = 0 := by exact_mod_cast hzero.1
      have h2 : p.2 = 0 := by exact_mod_cast hzero.2
      exact h0 p hp (by rw [h1, h2]; norm_num))
    (by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hc
      simp only [vec2_apply_0, vec2_apply_1] at hc
      have hcZ : p.1 * q.2 = p.2 * q.1 := by exact_mod_cast hc
      rcases hcol p hp q hq hcZ with rfl | hneg
      · left; rfl
      · right; rw [hneg]; simp [vec2_neg])
  reflection_mapsTo := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    let k : ℤ := (2 * (q.1 * p.1 + q.2 * p.2)) / (p.1 * p.1 + p.2 * p.2)
    have hposR : ((p.1 * p.1 + p.2 * p.2 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (h0 p hp)
    have hk_mul : k * (p.1 * p.1 + p.2 * p.2) = 2 * (q.1 * p.1 + q.2 * p.2) :=
      Int.ediv_mul_cancel (hdvd p hp q hq)
    have hk_mulR : (k : ℝ) * ((p.1 * p.1 + p.2 * p.2 : ℤ) : ℝ) =
        2 * ((q.1 * p.1 + q.2 * p.2 : ℤ) : ℝ) := by exact_mod_cast hk_mul
    have hk_cast : cartanBracket (vec2 q.1 q.2) (vec2 p.1 p.2) = (k : ℝ) := by
      rw [cartanBracket, inner_vec2, inner_vec2]
      push_cast at hk_mulR hposR
      rw [div_eq_iff hposR]; linarith
    refine ⟨(q.1 - k * p.1, q.2 - k * p.2), hrefl p hp q hq, ?_⟩
    rw [reflection_apply, hk_cast]
    apply vec2_ext <;> simp [vec2_smul, vec2_sub] <;> push_cast <;> ring
  pairing_int := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    let k : ℤ := (2 * (q.1 * p.1 + q.2 * p.2)) / (p.1 * p.1 + p.2 * p.2)
    refine ⟨k, ?_⟩
    have hposR : ((p.1 * p.1 + p.2 * p.2 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (h0 p hp)
    have hk_mul : k * (p.1 * p.1 + p.2 * p.2) = 2 * (q.1 * p.1 + q.2 * p.2) :=
      Int.ediv_mul_cancel (hdvd p hp q hq)
    have hk_mulR : (k : ℝ) * ((p.1 * p.1 + p.2 * p.2 : ℤ) : ℝ) =
        2 * ((q.1 * p.1 + q.2 * p.2 : ℤ) : ℝ) := by exact_mod_cast hk_mul
    rw [cartanBracket, inner_vec2, inner_vec2]
    push_cast at hk_mulR hposR
    rw [div_eq_iff hposR]; linarith

/-- Coordinates of `A₁ × A₁` in `ℤ²` (4 roots). -/
def a1xA1Coords : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}

/-- Figure 1 (p. 44): the rank-2 root system `A₁ × A₁ = {±e₀, ±e₁}` in `ℝ²` (4 roots). -/
def rootSystemA1xA1 : HumphreysRootSystem (EuclideanSpace ℝ (Fin 2)) :=
  mkInt2RootSystem a1xA1Coords
    (by decide)
    ⟨(1, 0), by decide, (0, 1), by decide, by decide⟩
    (by decide) (by decide) (by decide)

/-- Coordinates of `B₂` in `ℤ²` (8 roots). -/
def b2Coords : Finset (ℤ × ℤ) :=
  {(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1), (-1, 1), (1, -1)}

/-- Figure 1 (p. 44): the rank-2 root system `B₂` in `ℝ²` (8 roots: `±e₀, ±e₁` of length² 1 and
`±(e₀ ± e₁)` of length² 2, with base `α = (1, 0)`, `β = (-1, 1)`). -/
def rootSystemB2 : HumphreysRootSystem (EuclideanSpace ℝ (Fin 2)) :=
  mkInt2RootSystem b2Coords
    (by decide)
    ⟨(1, 0), by decide, (0, 1), by decide, by decide⟩
    (by decide) (by decide) (by decide)

/-- Helper representation of the hexagonal lattice `ℤ[(1/2, √3/2)]` in `ℝ²` via integer pairs
`(a, b) ↦ vec2 (a / 2) (b * √3 / 2)` (used for `A₂` and `G₂`, Figure 1, p. 44). -/
def g2Vec (a b : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 ((a : ℝ) / 2) ((b : ℝ) * Real.sqrt 3 / 2)

lemma g2Vec_eq_iff {a₁ b₁ a₂ b₂ : ℤ} :
    g2Vec a₁ b₁ = g2Vec a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  simp only [g2Vec, vec2_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have ha : (a₁ : ℝ) = (a₂ : ℝ) := by linarith
    have hb : (b₁ : ℝ) * Real.sqrt 3 = (b₂ : ℝ) * Real.sqrt 3 := by linarith
    exact ⟨Int.cast_injective ha, Int.cast_injective (mul_right_cancel₀ hs hb)⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

lemma inner_g2Vec (a₁ b₁ a₂ b₂ : ℤ) :
    ⟪g2Vec a₁ b₁, g2Vec a₂ b₂⟫ = ((a₁ * a₂ + 3 * b₁ * b₂ : ℤ) : ℝ) / 4 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [g2Vec, g2Vec, inner_vec2]
  push_cast
  have hmul : (b₁ : ℝ) * Real.sqrt 3 / 2 * ((b₂ : ℝ) * Real.sqrt 3 / 2) =
      3 * (b₁ : ℝ) * (b₂ : ℝ) / 4 := by
    calc (b₁ : ℝ) * Real.sqrt 3 / 2 * ((b₂ : ℝ) * Real.sqrt 3 / 2)
        = (b₁ : ℝ) * (b₂ : ℝ) * (Real.sqrt 3 * Real.sqrt 3) / 4 := by ring
      _ = (b₁ : ℝ) * (b₂ : ℝ) * 3 / 4 := by rw [hsq]
      _ = 3 * (b₁ : ℝ) * (b₂ : ℝ) / 4 := by ring
  rw [hmul]; ring

/-- Generic constructor for a rank-2 root system in the hexagonal lattice `g2Vec` (used for
`A₂` and `G₂`). -/
def mkG2LatRootSystem (S : Finset (ℤ × ℤ))
    (h0 : ∀ p ∈ S, p.1 * p.1 + 3 * p.2 * p.2 ≠ 0)
    (hspan : ∃ u ∈ S, ∃ v ∈ S, u.1 * v.2 - u.2 * v.1 ≠ 0)
    (hcol : ∀ p ∈ S, ∀ q ∈ S, p.1 * q.2 = p.2 * q.1 → q = p ∨ q = (-p.1, -p.2))
    (hdvd : ∀ p ∈ S, ∀ q ∈ S, (p.1 * p.1 + 3 * p.2 * p.2) ∣ 2 * (q.1 * p.1 + 3 * q.2 * p.2))
    (hrefl : ∀ p ∈ S, ∀ q ∈ S,
      let k := (2 * (q.1 * p.1 + 3 * q.2 * p.2)) / (p.1 * p.1 + 3 * p.2 * p.2)
      (q.1 - k * p.1, q.2 - k * p.2) ∈ S) :
    HumphreysRootSystem (EuclideanSpace ℝ (Fin 2)) where
  Φ := (fun p : ℤ × ℤ => g2Vec p.1 p.2) '' (S : Set (ℤ × ℤ))
  finite := S.finite_toSet.image _
  span_eq_top := by
    have hs : Real.sqrt 3 ≠ 0 := by positivity
    rcases hspan with ⟨u, hu, v, hv, hdet⟩
    have hdetZ : ((u.1 * v.2 - u.2 * v.1 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hdet
    have hdetR : g2Vec u.1 u.2 0 * g2Vec v.1 v.2 1 - g2Vec u.1 u.2 1 * g2Vec v.1 v.2 0 ≠ 0 := by
      simp only [g2Vec, vec2_apply_0, vec2_apply_1]
      have : (u.1 : ℝ) / 2 * ((v.2 : ℝ) * Real.sqrt 3 / 2) -
          (u.2 : ℝ) * Real.sqrt 3 / 2 * ((v.1 : ℝ) / 2) =
          ((u.1 * v.2 - u.2 * v.1 : ℤ) : ℝ) * (Real.sqrt 3 / 4) := by push_cast; ring
      rw [this]
      exact mul_ne_zero hdetZ (by positivity)
    rw [eq_top_iff, ← vec2_span_top hdetR]
    apply Submodule.span_mono
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨u, hu, rfl⟩
    · exact ⟨v, hv, rfl⟩
  zero_notMem := by
    rintro ⟨p, hp, hzero⟩
    dsimp only at hzero
    have h0' : g2Vec p.1 p.2 = g2Vec 0 0 := by rw [hzero]; simp [g2Vec, vec2_zero]
    rcases g2Vec_eq_iff.mp h0' with ⟨h1, h2⟩
    exact h0 p hp (by rw [h1, h2]; norm_num)
  reduced := reduced_of_finset_norm_check
    (by
      rintro ⟨p, hp, hzero⟩
      dsimp only at hzero
      have h0' : g2Vec p.1 p.2 = g2Vec 0 0 := by rw [hzero]; simp [g2Vec, vec2_zero]
      rcases g2Vec_eq_iff.mp h0' with ⟨h1, h2⟩
      exact h0 p hp (by rw [h1, h2]; norm_num))
    (by
      have hs : Real.sqrt 3 ≠ 0 := by positivity
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hc
      simp only [g2Vec, vec2_apply_0, vec2_apply_1] at hc
      have hc' : ((p.1 * q.2 : ℤ) : ℝ) * Real.sqrt 3 = ((p.2 * q.1 : ℤ) : ℝ) * Real.sqrt 3 := by
        push_cast; linarith
      have hcZ : p.1 * q.2 = p.2 * q.1 := Int.cast_injective (mul_right_cancel₀ hs hc')
      rcases hcol p hp q hq hcZ with rfl | hneg
      · left; rfl
      · right; rw [hneg]; simp [g2Vec, vec2_neg, neg_div])
  reflection_mapsTo := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    let k : ℤ := (2 * (q.1 * p.1 + 3 * q.2 * p.2)) / (p.1 * p.1 + 3 * p.2 * p.2)
    have hposR : ((p.1 * p.1 + 3 * p.2 * p.2 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (h0 p hp)
    have hk_mul : k * (p.1 * p.1 + 3 * p.2 * p.2) = 2 * (q.1 * p.1 + 3 * q.2 * p.2) :=
      Int.ediv_mul_cancel (hdvd p hp q hq)
    have hk_mulR : (k : ℝ) * ((p.1 * p.1 + 3 * p.2 * p.2 : ℤ) : ℝ) =
        2 * ((q.1 * p.1 + 3 * q.2 * p.2 : ℤ) : ℝ) := by exact_mod_cast hk_mul
    have hk_cast : cartanBracket (g2Vec q.1 q.2) (g2Vec p.1 p.2) = (k : ℝ) := by
      rw [cartanBracket, inner_g2Vec, inner_g2Vec]
      field_simp [hposR]; linarith
    refine ⟨(q.1 - k * p.1, q.2 - k * p.2), hrefl p hp q hq, ?_⟩
    rw [reflection_apply, hk_cast]
    apply vec2_ext
    · simp only [g2Vec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vec2_apply_0]
      push_cast; ring
    · simp only [g2Vec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vec2_apply_1]
      push_cast; ring
  pairing_int := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    let k : ℤ := (2 * (q.1 * p.1 + 3 * q.2 * p.2)) / (p.1 * p.1 + 3 * p.2 * p.2)
    refine ⟨k, ?_⟩
    have hposR : ((p.1 * p.1 + 3 * p.2 * p.2 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (h0 p hp)
    have hk_mul : k * (p.1 * p.1 + 3 * p.2 * p.2) = 2 * (q.1 * p.1 + 3 * q.2 * p.2) :=
      Int.ediv_mul_cancel (hdvd p hp q hq)
    have hk_mulR : (k : ℝ) * ((p.1 * p.1 + 3 * p.2 * p.2 : ℤ) : ℝ) =
        2 * ((q.1 * p.1 + 3 * q.2 * p.2 : ℤ) : ℝ) := by exact_mod_cast hk_mul
    rw [cartanBracket, inner_g2Vec, inner_g2Vec]
    field_simp [hposR]; linarith

/-- The 6 hexagonal-lattice coordinate pairs of `A₂` (all of squared length `1`). -/
def a2Coords : Finset (ℤ × ℤ) :=
  {(2, 0), (-2, 0), (1, 1), (-1, -1), (-1, 1), (1, -1)}

/-- Figure 1 (p. 44): the rank-2 root system `A₂` in `ℝ²` (6 roots of unit length, with base
`α = g2Vec 2 0 = (1, 0)`, `β = g2Vec (-1) 1 = (-1/2, √3/2)`). -/
def rootSystemA2 : HumphreysRootSystem (EuclideanSpace ℝ (Fin 2)) :=
  mkG2LatRootSystem a2Coords
    (by decide)
    ⟨(2, 0), by decide, (-1, 1), by decide, by decide⟩
    (by decide) (by decide) (by decide)

/-- The 12 integer coordinate pairs of `G₂` (6 short roots `a² + 3b² = 4` and 6 long roots
`a² + 3b² = 12`). -/
def g2Coords : Finset (ℤ × ℤ) :=
  {(2, 0), (-2, 0), (1, 1), (-1, -1), (-1, 1), (1, -1),
   (0, 2), (0, -2), (3, 1), (-3, -1), (-3, 1), (3, -1)}

/-- Figure 1 (p. 44): the rank-2 root system `G₂` in `ℝ²` (12 roots: 6 short of length² 1 and
6 long of length² 3, with base `α = (1, 0) = g2Vec 2 0`, `β = (-3/2, √3/2) = g2Vec (-3) 1`). -/
def rootSystemG2 : HumphreysRootSystem (EuclideanSpace ℝ (Fin 2)) :=
  mkG2LatRootSystem g2Coords
    (by decide)
    ⟨(2, 0), by decide, (-3, 1), by decide, by decide⟩
    (by decide) (by decide) (by decide)

end Sec9_3

/-! ## §9.4 Pairs of roots: Table 1, Lemma 9.4, and Root Strings (pp. 44–45) -/

section Sec9_4

namespace HumphreysRootSystem

attribute [local instance] Classical.propDecidable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (R : HumphreysRootSystem E)

/-- Two roots `α, β ∈ Φ` are nonproportional iff `β ≠ α ∧ β ≠ -α`. -/
lemma nonproportional_iff {α β : E} (hα : α ∈ R.Φ) (hβ : β ∈ R.Φ) :
    (∀ c : ℝ, β ≠ c • α) ↔ β ≠ α ∧ β ≠ -α := by
  constructor
  · intro h
    exact ⟨by simpa using h 1, by simpa using h (-1)⟩
  · rintro ⟨h1, h2⟩ c hc
    rcases R.reduced α hα c (hc ▸ hβ) with rfl | rfl
    · exact h1 (by simpa using hc)
    · exact h2 (by simpa using hc)

/-- Strict Cauchy–Schwarz inequality for nonproportional roots `α, β ∈ Φ`:
`⟨α, β⟩ * ⟨β, α⟩ ∈ {0, 1, 2, 3}`. -/
lemma cartanBracket_mul_lt_four {α β : E} (hα : α ∈ R.Φ) (hβ : β ∈ R.Φ)
    (hne : β ≠ α) (hneg : β ≠ -α) :
    0 ≤ cartanBracket α β * cartanBracket β α ∧
    cartanBracket α β * cartanBracket β α < 4 := by
  have hα0 := R.ne_zero hα
  have hβ0 := R.ne_zero hβ
  have hαp : 0 < ⟪α, α⟫ := real_inner_self_pos.mpr hα0
  have hβp : 0 < ⟪β, β⟫ := real_inner_self_pos.mpr hβ0
  rw [cartanBracket_mul_self_eq hα0 hβ0]
  constructor
  · positivity
  · rw [div_lt_iff₀ (mul_pos hαp hβp)]
    -- Strict Cauchy–Schwarz: `⟪α, β⟫^2 < ⟪α, α⟫ * ⟪β, β⟫` since `α, β` are not proportional.
    have hne_col : ∀ c : ℝ, β ≠ c • α := (R.nonproportional_iff hα hβ).mpr ⟨hne, hneg⟩
    let c : ℝ := ⟪β, α⟫ / ⟪α, α⟫
    have hdiff : β - c • α ≠ 0 := fun h => hne_col c (sub_eq_zero.mp h)
    have hpos : 0 < ⟪β - c • α, β - c • α⟫ := real_inner_self_pos.mpr hdiff
    have hexp : ⟪β - c • α, β - c • α⟫ = ⟪β, β⟫ - ⟪α, β⟫ ^ 2 / ⟪α, α⟫ := by
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm α β, c]
      have hαne := hαp.ne'
      field_simp [hαne]
      ring
    rw [hexp] at hpos
    have hlt : ⟪α, β⟫ ^ 2 / ⟪α, α⟫ < ⟪β, β⟫ := sub_pos.mp hpos
    have hlt' : ⟪α, β⟫ ^ 2 < ⟪α, α⟫ * ⟪β, β⟫ := by
      have := (div_lt_iff₀ hαp).mp hlt; linarith
    linarith

/-- **Table 1** (Humphreys §9.4, p. 45): for nonproportional roots `α, β ∈ Φ` with `‖α‖ ≤ ‖β‖`,
the pair `(⟨α, β⟩, ⟨β, α⟩)` along with the angle `θ` (`cos θ = (α, β) / (‖α‖ ‖β‖)`) and squared
length ratio `‖β‖² / ‖α‖²` belongs to one of the exact 7 rows of Table 1. -/
theorem table_9_4 {α β : E} (hα : α ∈ R.Φ) (hβ : β ∈ R.Φ)
    (hne : β ≠ α) (hneg : β ≠ -α) (hlen : ‖α‖ ≤ ‖β‖) :
    (cartanBracket α β = 0 ∧ cartanBracket β α = 0 ∧
      ⟪α, β⟫ / (‖α‖ * ‖β‖) = Real.cos (Real.pi / 2)) ∨
    (cartanBracket α β = 1 ∧ cartanBracket β α = 1 ∧
      ⟪α, β⟫ / (‖α‖ * ‖β‖) = Real.cos (Real.pi / 3) ∧ ‖β‖ ^ 2 / ‖α‖ ^ 2 = 1) ∨
    (cartanBracket α β = -1 ∧ cartanBracket β α = -1 ∧
      ⟪α, β⟫ / (‖α‖ * ‖β‖) = Real.cos (2 * Real.pi / 3) ∧ ‖β‖ ^ 2 / ‖α‖ ^ 2 = 1) ∨
    (cartanBracket α β = 1 ∧ cartanBracket β α = 2 ∧
      ⟪α, β⟫ / (‖α‖ * ‖β‖) = Real.cos (Real.pi / 4) ∧ ‖β‖ ^ 2 / ‖α‖ ^ 2 = 2) ∨
    (cartanBracket α β = -1 ∧ cartanBracket β α = -2 ∧
      ⟪α, β⟫ / (‖α‖ * ‖β‖) = Real.cos (3 * Real.pi / 4) ∧ ‖β‖ ^ 2 / ‖α‖ ^ 2 = 2) ∨
    (cartanBracket α β = 1 ∧ cartanBracket β α = 3 ∧
      ⟪α, β⟫ / (‖α‖ * ‖β‖) = Real.cos (Real.pi / 6) ∧ ‖β‖ ^ 2 / ‖α‖ ^ 2 = 3) ∨
    (cartanBracket α β = -1 ∧ cartanBracket β α = -3 ∧
      ⟪α, β⟫ / (‖α‖ * ‖β‖) = Real.cos (5 * Real.pi / 6) ∧ ‖β‖ ^ 2 / ‖α‖ ^ 2 = 3) := by
  have hα0 := R.ne_zero hα
  have hβ0 := R.ne_zero hβ
  have hαn : 0 < ‖α‖ := norm_pos_iff.mpr hα0
  have hβn : 0 < ‖β‖ := norm_pos_iff.mpr hβ0
  have hαsq : ⟪α, α⟫ = ‖α‖ ^ 2 := real_inner_self_eq_norm_sq α
  have hβsq : ⟪β, β⟫ = ‖β‖ ^ 2 := real_inner_self_eq_norm_sq β
  rcases R.pairing_int β hβ α hα with ⟨m, hm⟩
  rcases R.pairing_int α hα β hβ with ⟨n, hn⟩
  obtain ⟨hprod_nonneg, hprod_lt⟩ := R.cartanBracket_mul_lt_four hα hβ hne hneg
  rw [hm, hn] at hprod_nonneg hprod_lt
  have hmn_nonneg : 0 ≤ m * n := by exact_mod_cast hprod_nonneg
  have hmn_lt : m * n < 4 := by exact_mod_cast hprod_lt
  -- `|m| ≤ |n|` because `n * ‖α‖² = m * ‖β‖²` and `‖α‖ ≤ ‖β‖`.
  have hratio : (n : ℝ) * ‖α‖ ^ 2 = (m : ℝ) * ‖β‖ ^ 2 := by
    have := cartanBracket_mul_comm_ratio hα0 hβ0
    rwa [hm, hn, hαsq, hβsq] at this
  have hsq_le : ‖α‖ ^ 2 ≤ ‖β‖ ^ 2 := sq_le_sq' (by linarith) hlen
  have habs_le : |m| ≤ |n| := by
    have h1 : |(m : ℝ)| * ‖β‖ ^ 2 = |(n : ℝ)| * ‖α‖ ^ 2 := by
      have := congrArg abs hratio
      simp only [abs_mul, abs_of_pos (sq_pos_of_pos hαn), abs_of_pos (sq_pos_of_pos hβn)] at this
      exact this.symm
    have h2 : |(m : ℝ)| * ‖α‖ ^ 2 ≤ |(n : ℝ)| * ‖α‖ ^ 2 := by
      calc |(m : ℝ)| * ‖α‖ ^ 2 ≤ |(m : ℝ)| * ‖β‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_le (abs_nonneg _)
        _ = |(n : ℝ)| * ‖α‖ ^ 2 := h1
    have h3 : |(m : ℝ)| ≤ |(n : ℝ)| := le_of_mul_le_mul_right h2 (sq_pos_of_pos hαn)
    exact_mod_cast h3
  -- Like sign: `m = 0 ↔ n = 0`.
  have hzero_iff : m = 0 ↔ n = 0 := by
    constructor <;> intro h
    · have : (n : ℝ) * ‖α‖ ^ 2 = 0 := by rw [hratio, h]; simp
      have hn0 : (n : ℝ) = 0 := (mul_eq_zero.mp this).resolve_right (sq_pos_of_pos hαn).ne'
      exact_mod_cast hn0
    · have : (m : ℝ) * ‖β‖ ^ 2 = 0 := by rw [← hratio, h]; simp
      have hm0 : (m : ℝ) = 0 := (mul_eq_zero.mp this).resolve_right (sq_pos_of_pos hβn).ne'
      exact_mod_cast hm0
  -- Helper for `cos θ = ⟪α, β⟫ / (‖α‖ ‖β‖)`:
  have hcos_sq : (⟪α, β⟫ / (‖α‖ * ‖β‖)) ^ 2 = ((m * n : ℤ) : ℝ) / 4 := by
    have h1 := cartanBracket_mul_self_eq hα0 hβ0
    rw [hm, hn, hαsq, hβsq] at h1
    have hαne : ‖α‖ ≠ 0 := hαn.ne'
    have hβne : ‖β‖ ≠ 0 := hβn.ne'
    push_cast
    field_simp [hαne, hβne] at h1 ⊢
    linarith
  have hcos_sign : 0 < ⟪α, β⟫ ↔ 0 < m := by
    have := (cartanBracket_pos_iff (β := α) hβ0).symm
    rw [hm] at this
    exact this.trans (by exact_mod_cast Iff.rfl)
  -- Enumerate the exact integer pairs `(m, n)` with `0 ≤ m * n < 4`, `|m| ≤ |n|`, `m = 0 ↔ n = 0`:
  have hcases : (m = 0 ∧ n = 0) ∨ (m = 1 ∧ n = 1) ∨ (m = -1 ∧ n = -1) ∨
      (m = 1 ∧ n = 2) ∨ (m = -1 ∧ n = -2) ∨ (m = 1 ∧ n = 3) ∨ (m = -1 ∧ n = -3) := by
    by_cases hm0 : m = 0
    · exact Or.inl ⟨hm0, hzero_iff.mp hm0⟩
    · have hn0 : n ≠ 0 := fun h => hm0 (hzero_iff.mpr h)
      have hm_le : m * m ≤ m * n := by
        have h1 : |m| * |m| ≤ |m| * |n| := mul_le_mul_of_nonneg_left habs_le (abs_nonneg m)
        rw [← abs_mul, ← abs_mul, abs_of_nonneg (mul_self_nonneg m), abs_of_nonneg hmn_nonneg] at h1
        exact h1
      have hm_sq_lt : m * m < 4 := lt_of_le_of_lt hm_le hmn_lt
      have hm_ge : -1 ≤ m := by nlinarith
      have hm_le1 : m ≤ 1 := by nlinarith
      have hm_cases : m = 1 ∨ m = -1 := by omega
      rcases hm_cases with rfl | rfl
      · have : n = 1 ∨ n = 2 ∨ n = 3 := by omega
        rcases this with rfl | rfl | rfl
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
      · have : n = -1 ∨ n = -2 ∨ n = -3 := by omega
        rcases this with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
  have hαsq_ne : ‖α‖ ^ 2 ≠ 0 := (sq_pos_of_pos hαn).ne'
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    have h0 : ⟪α, β⟫ = 0 := (cartanBracket_eq_zero_iff hβ0).mp (by simpa using hm)
    exact ⟨by simpa using hm, by simpa using hn, by rw [h0, zero_div, Real.cos_pi_div_two]⟩
  · right; left
    have hpos : 0 < ⟪α, β⟫ / (‖α‖ * ‖β‖) := div_pos (hcos_sign.mpr (by omega)) (mul_pos hαn hβn)
    have hval : ⟪α, β⟫ / (‖α‖ * ‖β‖) = 1 / 2 := by
      have hsq : (⟪α, β⟫ / (‖α‖ * ‖β‖)) ^ 2 = (1 / 2 : ℝ) ^ 2 := by
        rw [hcos_sq]; norm_num
      nlinarith
    refine ⟨by simpa using hm, by simpa using hn, ?_, ?_⟩
    · rw [hval, Real.cos_pi_div_three]
    · push_cast at hratio; field_simp [hαsq_ne]; linarith
  · right; right; left
    have hneg' : ⟪α, β⟫ / (‖α‖ * ‖β‖) < 0 := by
      have : ⟪α, β⟫ < 0 := (cartanBracket_neg_iff hβ0).mp (by rw [hm]; norm_num)
      exact div_neg_of_neg_of_pos this (mul_pos hαn hβn)
    have hval : ⟪α, β⟫ / (‖α‖ * ‖β‖) = -(1 / 2) := by
      have hsq : (⟪α, β⟫ / (‖α‖ * ‖β‖)) ^ 2 = (-(1 / 2) : ℝ) ^ 2 := by
        rw [hcos_sq]; norm_num
      nlinarith
    have hcos23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
    refine ⟨by simpa using hm, by simpa using hn, by rw [hval, hcos23], ?_⟩
    push_cast at hratio; field_simp [hαsq_ne]; linarith
  · right; right; right; left
    have hpos : 0 < ⟪α, β⟫ / (‖α‖ * ‖β‖) := div_pos (hcos_sign.mpr (by omega)) (mul_pos hαn hβn)
    have hval : ⟪α, β⟫ / (‖α‖ * ‖β‖) = Real.sqrt 2 / 2 := by
      have hsq : (⟪α, β⟫ / (‖α‖ * ‖β‖)) ^ 2 = (Real.sqrt 2 / 2) ^ 2 := by
        rw [hcos_sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hpos2 : 0 < Real.sqrt 2 / 2 := by positivity
      nlinarith
    refine ⟨by simpa using hm, by simpa using hn, by rw [hval, Real.cos_pi_div_four], ?_⟩
    push_cast at hratio; field_simp [hαsq_ne]; linarith
  · right; right; right; right; left
    have hneg' : ⟪α, β⟫ / (‖α‖ * ‖β‖) < 0 := by
      have : ⟪α, β⟫ < 0 := (cartanBracket_neg_iff hβ0).mp (by rw [hm]; norm_num)
      exact div_neg_of_neg_of_pos this (mul_pos hαn hβn)
    have hval : ⟪α, β⟫ / (‖α‖ * ‖β‖) = -(Real.sqrt 2 / 2) := by
      have hsq : (⟪α, β⟫ / (‖α‖ * ‖β‖)) ^ 2 = (-(Real.sqrt 2 / 2)) ^ 2 := by
        rw [hcos_sq, neg_sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hpos2 : 0 < Real.sqrt 2 / 2 := by positivity
      nlinarith
    have hcos34 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_four]
    refine ⟨by simpa using hm, by simpa using hn, by rw [hval, hcos34], ?_⟩
    push_cast at hratio; field_simp [hαsq_ne]; linarith
  · right; right; right; right; right; left
    have hpos : 0 < ⟪α, β⟫ / (‖α‖ * ‖β‖) := div_pos (hcos_sign.mpr (by omega)) (mul_pos hαn hβn)
    have hval : ⟪α, β⟫ / (‖α‖ * ‖β‖) = Real.sqrt 3 / 2 := by
      have hsq : (⟪α, β⟫ / (‖α‖ * ‖β‖)) ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
        rw [hcos_sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hpos3 : 0 < Real.sqrt 3 / 2 := by positivity
      nlinarith
    refine ⟨by simpa using hm, by simpa using hn, by rw [hval, Real.cos_pi_div_six], ?_⟩
    push_cast at hratio; field_simp [hαsq_ne]; linarith
  · right; right; right; right; right; right
    have hneg' : ⟪α, β⟫ / (‖α‖ * ‖β‖) < 0 := by
      have : ⟪α, β⟫ < 0 := (cartanBracket_neg_iff hβ0).mp (by rw [hm]; norm_num)
      exact div_neg_of_neg_of_pos this (mul_pos hαn hβn)
    have hval : ⟪α, β⟫ / (‖α‖ * ‖β‖) = -(Real.sqrt 3 / 2) := by
      have hsq : (⟪α, β⟫ / (‖α‖ * ‖β‖)) ^ 2 = (-(Real.sqrt 3 / 2)) ^ 2 := by
        rw [hcos_sq, neg_sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hpos3 : 0 < Real.sqrt 3 / 2 := by positivity
      nlinarith
    have hcos56 : Real.cos (5 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
      have : 5 * Real.pi / 6 = Real.pi - Real.pi / 6 := by ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_six]
    refine ⟨by simpa using hm, by simpa using hn, by rw [hval, hcos56], ?_⟩
    push_cast at hratio; field_simp [hαsq_ne]; linarith

/-- **Lemma 9.4** (Humphreys §9.4, p. 45).
Let `α, β ∈ Φ` be nonproportional roots. If `(α, β) > 0`, then `α - β ∈ Φ`.
If `(α, β) < 0`, then `α + β ∈ Φ`. -/
theorem lemma_9_4 {α β : E} (hα : α ∈ R.Φ) (hβ : β ∈ R.Φ)
    (hne : β ≠ α) (hneg : β ≠ -α) :
    (0 < ⟪α, β⟫ → α - β ∈ R.Φ) ∧ (⟪α, β⟫ < 0 → α + β ∈ R.Φ) := by
  have hsub : ∀ {u v : E}, u ∈ R.Φ → v ∈ R.Φ → v ≠ u → v ≠ -u →
      0 < ⟪u, v⟫ → u - v ∈ R.Φ := by
    intro u v hu hv hvu hvneg hpos
    have hor : cartanBracket u v = 1 ∨ cartanBracket v u = 1 := by
      rcases le_total ‖u‖ ‖v‖ with hle | hle
      · rcases R.table_9_4 hu hv hvu hvneg hle with h | h | h | h | h | h | h
        · exfalso; have := (cartanBracket_pos_iff (R.ne_zero hv)).mpr hpos; linarith [h.1]
        · exact Or.inl h.1
        · exfalso; have := (cartanBracket_pos_iff (R.ne_zero hv)).mpr hpos; linarith [h.1]
        · exact Or.inl h.1
        · exfalso; have := (cartanBracket_pos_iff (R.ne_zero hv)).mpr hpos; linarith [h.1]
        · exact Or.inl h.1
        · exfalso; have := (cartanBracket_pos_iff (R.ne_zero hv)).mpr hpos; linarith [h.1]
      · have hpos' : 0 < ⟪v, u⟫ := by rwa [real_inner_comm]
        rcases R.table_9_4 hv hu hvu.symm (fun h => hvneg (by rw [h, neg_neg])) hle with
            h | h | h | h | h | h | h
        · exfalso; have := (cartanBracket_pos_iff (R.ne_zero hu)).mpr hpos'; linarith [h.1]
        · exact Or.inr h.1
        · exfalso; have := (cartanBracket_pos_iff (R.ne_zero hu)).mpr hpos'; linarith [h.1]
        · exact Or.inr h.1
        · exfalso; have := (cartanBracket_pos_iff (R.ne_zero hu)).mpr hpos'; linarith [h.1]
        · exact Or.inr h.1
        · exfalso; have := (cartanBracket_pos_iff (R.ne_zero hu)).mpr hpos'; linarith [h.1]
    rcases hor with h1 | h1
    · have hm := R.reflection_mapsTo v hv u hu
      rwa [reflection_apply, h1, one_smul] at hm
    · have hm := R.reflection_mapsTo u hu v hv
      rw [reflection_apply, h1, one_smul] at hm
      have hnegm := R.neg_mem hm
      simpa [neg_sub] using hnegm
  refine ⟨hsub hα hβ hne hneg, fun hlt => ?_⟩
  have h1 := hsub hα (R.neg_mem hβ) (fun h => hneg (neg_eq_iff_eq_neg.mp h))
    (fun h => hne (neg_inj.mp h)) (by simpa [inner_neg_right] using hlt)
  simpa [sub_neg_eq_add] using h1

/-! ### Root strings (§9.4, p. 45) -/

/-- The finite set of integers `i ∈ ℤ` such that `β + i • α ∈ Φ`. -/
def rootStringIndices (α β : E) : Set ℤ :=
  {i : ℤ | β + (i : ℝ) • α ∈ R.Φ}

lemma finite_rootStringIndices {α : E} (hα : α ∈ R.Φ) (β : E) :
    (R.rootStringIndices α β).Finite := by
  have hinj : Function.Injective (fun i : ℤ => β + (i : ℝ) • α) := by
    intro i j h
    have h1 : ((i - j : ℤ) : ℝ) • α = 0 := by
      push_cast
      rw [sub_smul]
      have := congrArg (fun x => x - β) h
      simp only [add_sub_cancel_left] at this
      exact sub_eq_zero.mpr this
    rcases smul_eq_zero.mp h1 with h0 | hα0
    · exact sub_eq_zero.mp (Int.cast_injective (α := ℝ) (by simpa using h0))
    · exact absurd hα0 (R.ne_zero hα)
  exact R.finite.preimage hinj.injOn

open Classical in
/-- The downward length `r ∈ ℕ` of the `α`-string through `β`: largest `r ≥ 0` with `β - r α ∈ Φ`
(for `β ∈ Φ`; defaults to `0` otherwise). -/
def rootStringR (α β : E) : ℕ :=
  if h : α ∈ R.Φ ∧ β ∈ R.Φ then
    let S : Finset ℕ :=
      ((R.finite_rootStringIndices h.1 β).toFinset.filter (· ≤ 0)).image Int.natAbs
    S.max' ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr
      ⟨(R.finite_rootStringIndices h.1 β).mem_toFinset.mpr (by simpa [rootStringIndices] using h.2),
        le_refl 0⟩, rfl⟩⟩
  else 0

open Classical in
/-- The upward length `q ∈ ℕ` of the `α`-string through `β`: largest `q ≥ 0` with `β + q α ∈ Φ`. -/
def rootStringQ (α β : E) : ℕ :=
  if h : α ∈ R.Φ ∧ β ∈ R.Φ then
    let S : Finset ℕ :=
      ((R.finite_rootStringIndices h.1 β).toFinset.filter (0 ≤ ·)).image Int.natAbs
    S.max' ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr
      ⟨(R.finite_rootStringIndices h.1 β).mem_toFinset.mpr (by simpa [rootStringIndices] using h.2),
        le_refl 0⟩, rfl⟩⟩
  else 0

lemma sub_rootStringR_mem {α β : E} (hα : α ∈ R.Φ) (hβ : β ∈ R.Φ) :
    β - (R.rootStringR α β : ℝ) • α ∈ R.Φ := by
  have hmem := Finset.max'_mem
    (((R.finite_rootStringIndices hα β).toFinset.filter (· ≤ 0)).image Int.natAbs)
    ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr
      ⟨(R.finite_rootStringIndices hα β).mem_toFinset.mpr (by simpa [rootStringIndices] using hβ),
        le_refl 0⟩, rfl⟩⟩
  unfold rootStringR
  rw [dif_pos (And.intro hα hβ)]
  dsimp only
  rcases Finset.mem_image.mp hmem with ⟨i, hi, hi_abs⟩
  rcases Finset.mem_filter.mp hi with ⟨hi_mem, hi_le⟩
  rw [Set.Finite.mem_toFinset] at hi_mem
  have hiZ : i = -((i.natAbs : ℕ) : ℤ) := by omega
  have hiR : (i : ℝ) = -((i.natAbs : ℕ) : ℝ) := by
    calc (i : ℝ) = ((-((i.natAbs : ℕ) : ℤ) : ℤ) : ℝ) := by rw [← hiZ]
      _ = -((i.natAbs : ℕ) : ℝ) := by rw [Int.cast_neg, Int.cast_natCast]
  rw [← hi_abs]
  rw [rootStringIndices, Set.mem_setOf_eq, hiR, neg_smul, ← sub_eq_add_neg] at hi_mem
  exact hi_mem

lemma add_rootStringQ_mem {α β : E} (hα : α ∈ R.Φ) (hβ : β ∈ R.Φ) :
    β + (R.rootStringQ α β : ℝ) • α ∈ R.Φ := by
  have hmem := Finset.max'_mem
    (((R.finite_rootStringIndices hα β).toFinset.filter (0 ≤ ·)).image Int.natAbs)
    ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr
      ⟨(R.finite_rootStringIndices hα β).mem_toFinset.mpr (by simpa [rootStringIndices] using hβ),
        le_refl 0⟩, rfl⟩⟩
  unfold rootStringQ
  rw [dif_pos (And.intro hα hβ)]
  dsimp only
  rcases Finset.mem_image.mp hmem with ⟨i, hi, hi_abs⟩
  rcases Finset.mem_filter.mp hi with ⟨hi_mem, hi_ge⟩
  rw [Set.Finite.mem_toFinset] at hi_mem
  have hiZ : i = ((i.natAbs : ℕ) : ℤ) := by omega
  have hiR : (i : ℝ) = ((i.natAbs : ℕ) : ℝ) := by
    calc (i : ℝ) = ((((i.natAbs : ℕ) : ℤ) : ℤ) : ℝ) := by rw [← hiZ]
      _ = ((i.natAbs : ℕ) : ℝ) := by rw [Int.cast_natCast]
  rw [← hi_abs]
  rw [rootStringIndices, Set.mem_setOf_eq, hiR] at hi_mem
  exact hi_mem

lemma neg_rootStringR_le_of_mem {α β : E} (hα : α ∈ R.Φ) (hβ : β ∈ R.Φ) {i : ℤ}
    (hi : β + (i : ℝ) • α ∈ R.Φ) : -(R.rootStringR α β : ℤ) ≤ i := by
  by_cases hi0 : i ≤ 0
  · have hmem : i.natAbs ∈
        ((R.finite_rootStringIndices hα β).toFinset.filter (· ≤ 0)).image Int.natAbs :=
      Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
        ⟨(R.finite_rootStringIndices hα β).mem_toFinset.mpr hi, hi0⟩, rfl⟩
    have hle : i.natAbs ≤ R.rootStringR α β := by
      simp only [rootStringR, dif_pos (And.intro hα hβ)]
      exact Finset.le_max' _ _ hmem
    omega
  · omega

lemma le_rootStringQ_of_mem {α β : E} (hα : α ∈ R.Φ) (hβ : β ∈ R.Φ) {i : ℤ}
    (hi : β + (i : ℝ) • α ∈ R.Φ) : i ≤ (R.rootStringQ α β : ℤ) := by
  by_cases hi0 : 0 ≤ i
  · have hmem : i.natAbs ∈
        ((R.finite_rootStringIndices hα β).toFinset.filter (0 ≤ ·)).image Int.natAbs :=
      Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
        ⟨(R.finite_rootStringIndices hα β).mem_toFinset.mpr hi, hi0⟩, rfl⟩
    have hle : i.natAbs ≤ R.rootStringQ α β := by
      simp only [rootStringQ, dif_pos (And.intro hα hβ)]
      exact Finset.le_max' _ _ hmem
    omega
  · omega

/-- §9.4 (p. 45): for nonproportional roots `α, β ∈ Φ`, the `α`-string through `β` is unbroken
from `β - r α` to `β + q α`. -/
theorem rootString_unbroken {α β : E} (hα : α ∈ R.Φ) (hβ : β ∈ R.Φ)
    (hne : β ≠ α) (hneg : β ≠ -α) {i : ℤ}
    (hlo : -(R.rootStringR α β : ℤ) ≤ i) (hhi : i ≤ (R.rootStringQ α β : ℤ)) :
    β + (i : ℝ) • α ∈ R.Φ := by
  classical
  by_contra hnot
  -- Find the largest `p < i` with `β + p α ∈ Φ`, and smallest `s > i` with `β + s α ∈ Φ`.
  let r : ℤ := -(R.rootStringR α β : ℤ)
  let q : ℤ := (R.rootStringQ α β : ℤ)
  have hr_mem : β + (r : ℝ) • α ∈ R.Φ := by
    simpa [r, neg_smul, sub_eq_add_neg] using R.sub_rootStringR_mem hα hβ
  have hq_mem : β + (q : ℝ) • α ∈ R.Φ := by
    simpa [q] using R.add_rootStringQ_mem hα hβ
  have hr_lt : r < i := lt_of_le_of_ne hlo fun h => hnot (h ▸ hr_mem)
  have hi_lt : i < q := lt_of_le_of_ne hhi fun h => hnot (h.symm ▸ hq_mem)
  -- `p = max {k ∈ [r, i) | β + k α ∈ Φ}`
  let S_lo : Finset ℤ := (Finset.Ico r i).filter (fun k => β + (k : ℝ) • α ∈ R.Φ)
  have hSlo : S_lo.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_refl r, hr_lt⟩, hr_mem⟩⟩
  let p : ℤ := S_lo.max' hSlo
  have hp_mem : β + (p : ℝ) • α ∈ R.Φ := (Finset.mem_filter.mp (Finset.max'_mem S_lo hSlo)).2
  have hp_lt : p < i := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.max'_mem S_lo hSlo)).1).2
  have hp1_not : β + ((p + 1 : ℤ) : ℝ) • α ∉ R.Φ := by
    intro hmem
    by_cases heq : p + 1 = i
    · exact hnot (heq ▸ hmem)
    · have hle : p + 1 ≤ p := Finset.le_max' S_lo (p + 1) (Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp (Finset.mem_filter.mp
            (Finset.max'_mem S_lo hSlo)).1).1; omega, by omega⟩, hmem⟩)
      omega
  -- `s = min {k ∈ (i, q] | β + k α ∈ Φ}`
  let S_hi : Finset ℤ := (Finset.Ioc i q).filter (fun k => β + (k : ℝ) • α ∈ R.Φ)
  have hShi : S_hi.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hi_lt, le_refl q⟩, hq_mem⟩⟩
  let s : ℤ := S_hi.min' hShi
  have hs_mem : β + (s : ℝ) • α ∈ R.Φ := (Finset.mem_filter.mp (Finset.min'_mem S_hi hShi)).2
  have hi_lt_s : i < s := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.min'_mem S_hi hShi)).1).1
  have hs1_not : β + ((s - 1 : ℤ) : ℝ) • α ∉ R.Φ := by
    intro hmem
    by_cases heq : s - 1 = i
    · exact hnot (heq ▸ hmem)
    · have hge : s ≤ s - 1 := Finset.min'_le S_hi (s - 1) (Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨by omega, by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp
            (Finset.min'_mem S_hi hShi)).1).2; omega⟩, hmem⟩)
      omega
  -- Neither `β + p α` nor `β + s α` is proportional to `α` (since `β` is not).
  have hnonprop : ∀ k : ℤ, β + (k : ℝ) • α ≠ α ∧ β + (k : ℝ) • α ≠ -α := by
    intro k
    have hnp := (R.nonproportional_iff hα hβ).mpr ⟨hne, hneg⟩
    constructor
    · intro h
      exact hnp (1 - (k : ℝ)) (by
        have := eq_sub_of_add_eq h
        rw [this, sub_smul, one_smul])
    · intro h
      exact hnp (-1 - (k : ℝ)) (by
        have := eq_sub_of_add_eq h
        rw [this, sub_smul, neg_one_smul])
  -- By Lemma 9.4, `(α, β + p α) ≥ 0` and `(α, β + s α) ≤ 0`, contradicting `p < s` and `(α, α) > 0`.
  have hge0 : 0 ≤ ⟪α, β + (p : ℝ) • α⟫ := by
    by_contra hlt
    push_neg at hlt
    have hadd := (R.lemma_9_4 hα hp_mem (hnonprop p).1 (hnonprop p).2).2 hlt
    have heq : α + (β + (p : ℝ) • α) = β + ((p + 1 : ℤ) : ℝ) • α := by push_cast; module
    exact hp1_not (heq ▸ hadd)
  have hle0 : ⟪α, β + (s : ℝ) • α⟫ ≤ 0 := by
    by_contra hgt
    push_neg at hgt
    have hsub := (R.lemma_9_4 hα hs_mem (hnonprop s).1 (hnonprop s).2).1 hgt
    have hneg_mem := R.neg_mem hsub
    have heq : -(α - (β + (s : ℝ) • α)) = β + ((s - 1 : ℤ) : ℝ) • α := by push_cast; module
    exact hs1_not (heq ▸ hneg_mem)
  have hdiff : ⟪α, β + (s : ℝ) • α⟫ - ⟪α, β + (p : ℝ) • α⟫ =
      ((s - p : ℤ) : ℝ) * ⟪α, α⟫ := by
    simp only [inner_add_right, real_inner_smul_right, Int.cast_sub]
    ring
  have hps : (0 : ℝ) < ((s - p : ℤ) : ℝ) := by exact_mod_cast (show (0 : ℤ) < s - p by omega)
  have hαpos : 0 < ⟪α, α⟫ := real_inner_self_pos.mpr (R.ne_zero hα)
  linarith [mul_pos hps hαpos]

/-- §9.4 (p. 45): `σ_α` reverses the `α`-string through `β`, and `r - q = ⟨β, α⟩`. -/
theorem rootString_sub_eq_cartanBracket {α β : E} (hα : α ∈ R.Φ) (hβ : β ∈ R.Φ)
    (hne : β ≠ α) (hneg : β ≠ -α) :
    ((R.rootStringR α β : ℤ) - (R.rootStringQ α β : ℤ) : ℝ) = cartanBracket β α ∧
    reflection α (β + (R.rootStringQ α β : ℝ) • α) = β - (R.rootStringR α β : ℝ) • α := by
  rcases R.pairing_int α hα β hβ with ⟨m, hm⟩
  have hα0 := R.ne_zero hα
  -- `σ_α(β + i α) = β - (m + i) α`
  have hrefl : ∀ i : ℤ,
      reflection α (β + (i : ℝ) • α) = β + ((-(m + i) : ℤ) : ℝ) • α := by
    intro i
    rw [map_add, map_smul, reflection_apply, reflection_self hα0, hm]
    push_cast; module
  -- Applying `σ_α` to `β + q α` shows `-(m + q) ≥ -r`, i.e., `m + q ≤ r`.
  have h1 : -(R.rootStringR α β : ℤ) ≤ -(m + (R.rootStringQ α β : ℤ)) := by
    have hmem := R.reflection_mapsTo α hα _ (R.add_rootStringQ_mem hα hβ)
    have hq_eq := hrefl (R.rootStringQ α β)
    simp only [Int.cast_natCast] at hq_eq
    rw [hq_eq] at hmem
    exact R.neg_rootStringR_le_of_mem hα hβ hmem
  -- Applying `σ_α` to `β - r α` shows `-(m - r) ≤ q`, i.e., `r - q ≤ m`.
  have h2 : -(m + (-(R.rootStringR α β : ℤ))) ≤ (R.rootStringQ α β : ℤ) := by
    have hmem := R.reflection_mapsTo α hα _ (R.sub_rootStringR_mem hα hβ)
    have hr_eq : reflection α (β - (R.rootStringR α β : ℝ) • α) =
        β + ((-(m + -(R.rootStringR α β : ℤ)) : ℤ) : ℝ) • α := by
      have h0 := hrefl (-(R.rootStringR α β : ℤ))
      have harg : β + ((-(R.rootStringR α β : ℤ) : ℤ) : ℝ) • α =
          β - (R.rootStringR α β : ℝ) • α := by
        push_cast; rw [neg_smul, sub_eq_add_neg]
      rwa [harg] at h0
    rw [hr_eq] at hmem
    exact R.le_rootStringQ_of_mem hα hβ hmem
  have hm_eq : m = (R.rootStringR α β : ℤ) - (R.rootStringQ α β : ℤ) := by omega
  refine ⟨by rw [hm, hm_eq]; push_cast; rfl, ?_⟩
  have hq_eq := hrefl (R.rootStringQ α β)
  simp only [Int.cast_natCast] at hq_eq
  rw [hq_eq, hm_eq]
  push_cast; module

/-- §9.4 (p. 45): root strings have length `r + q + 1 ≤ 4`. -/
theorem rootString_length_le_four {α β : E} (hα : α ∈ R.Φ) (hβ : β ∈ R.Φ)
    (hne : β ≠ α) (hneg : β ≠ -α) :
    R.rootStringR α β + R.rootStringQ α β + 1 ≤ 4 := by
  -- Apply `r - q = ⟨γ, α⟩` at the bottom of the string `γ = β - r α`:
  -- its downward length is `0`, its upward length is `r + q`, so `-(r + q) = ⟨γ, α⟩`.
  -- By Table 1, `|⟨γ, α⟩| ≤ 3`, so `r + q ≤ 3`!
  let γ : E := β - (R.rootStringR α β : ℝ) • α
  have hγ : γ ∈ R.Φ := R.sub_rootStringR_mem hα hβ
  have hnp : γ ≠ α ∧ γ ≠ -α := by
    have hnpβ := (R.nonproportional_iff hα hβ).mpr ⟨hne, hneg⟩
    constructor
    · intro h
      refine hnpβ (1 + (R.rootStringR α β : ℝ)) ?_
      calc β = α + (R.rootStringR α β : ℝ) • α := eq_add_of_sub_eq h
        _ = (1 + (R.rootStringR α β : ℝ)) • α := by rw [add_smul, one_smul]
    · intro h
      refine hnpβ (-1 + (R.rootStringR α β : ℝ)) ?_
      calc β = -α + (R.rootStringR α β : ℝ) • α := eq_add_of_sub_eq h
        _ = (-1 + (R.rootStringR α β : ℝ)) • α := by rw [add_smul, neg_one_smul]
  -- Show `cartanBracket γ α = -(r + q)`.
  have hbr_γ : cartanBracket γ α = -((R.rootStringR α β + R.rootStringQ α β : ℕ) : ℝ) := by
    have h1 := (R.rootString_sub_eq_cartanBracket hα hβ hne hneg).1
    simp only [γ, cartanBracket_sub_left, cartanBracket_smul_left,
      cartanBracket_self (R.ne_zero hα), ← h1]
    push_cast; ring
  -- By Table 1, `|cartanBracket γ α| ≤ 3`.
  have hbound : |cartanBracket γ α| ≤ 3 := by
    rcases le_total ‖α‖ ‖γ‖ with hle | hle
    · rcases R.table_9_4 hα hγ hnp.1 hnp.2 hle with h | h | h | h | h | h | h <;>
        rw [h.2.1] <;> norm_num
    · rcases R.table_9_4 hγ hα hnp.1.symm (fun h => hnp.2 (by rw [h, neg_neg])) hle with
          h | h | h | h | h | h | h <;>
        rw [h.1] <;> norm_num
  rw [hbr_γ, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)] at hbound
  have hle3 : R.rootStringR α β + R.rootStringQ α β ≤ 3 := by exact_mod_cast hbound
  omega

end HumphreysRootSystem

end Sec9_4

end HumphreysCh3
