/-
Copyright (c) 2026 Formalize-Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Humphreys.Ch3.Exercises10
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import TauCeti.LinearAlgebra.RootSystem.Duality
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classification

/-!
# Humphreys, Chapter III, §11 — Classification (pp. 55–63)

Formalization of all main-text definitions, propositions, theorems, and exercises of §11 from
J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory* (GTM 9, 1972;
3rd printing, revised, 1980), pp. 55–63:

* §11.1 Cartan matrix of `Φ`:
  - `orderedCartanMatrix`, `proposition_11_1`: the Cartan matrix determines `Φ` up to unique
    isomorphism extending the bijection of ordered bases.
* §11.2 Coxeter graphs and Dynkin diagrams:
  - `coxeterEdgeCount`, `coxeterGraph`, `dynkinArrow`, `dynkinDiagram_determines_cartanBracket`.
* §11.3 Irreducible components:
  - `isIrreducible_iff_coxeterGraph_connected`, `componentBase`, `componentRootSystem`,
    `proposition_11_3`: unique orthogonal decomposition of `Φ` into irreducible components
    `Φ_c` in subspaces `E_c` with `E = ⨁_c E_c`.
* §11.4 Classification theorem & Table 1:
  - `theorem_11_4`: Cartan–Killing classification of irreducible root systems into the unique
    valid `TauCeti.DynkinType` (`A_ℓ (ℓ ≥ 1)`, `B_ℓ (ℓ ≥ 2)`, `C_ℓ (ℓ ≥ 3)`, `D_ℓ (ℓ ≥ 4)`,
    `E₆`, `E₇`, `E₈`, `F₄`, `G₂`) with Table 1 Cartan matrix.
* §11 Exercises (p. 63):
  - `exercise_11_1`: verification of all 9 Table 1 Cartan matrices against the Dynkin diagrams.
  - `exercise_11_2`: determinants of all 9 Cartan matrices (`ℓ + 1, 2, 2, 4, 3, 2, 1, 1, 1`).
  - `exercise_11_3`: §11.1 root-string enumeration of `G₂` (12 roots) and `C₃` (18 roots).
  - `exercise_11_4`: `W(Φ) ≃* Π_c W(Φ_c)`.
  - `exercise_11_5`: every irreducible root system is self-dual except `B_ℓ` and `C_ℓ` (`ℓ ≥ 3`),
    which are dual to each other and non-isomorphic.
  - `exercise_11_6`: a Dynkin-diagram inclusion induces a root system inclusion (with explicit
    `E₆ ↪ E₇ ↪ E₈` matrix embeddings).
-/

open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace HumphreysCh3

namespace HumphreysRootSystem

variable {E E₁ E₂ : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

/-! ## §11.1 Cartan matrix of `Φ` (pp. 55–56) -/

section Sec11_1

/-- The integer Cartan matrix `(⟨α_i, α_j⟩)` of a root system `R` relative to an ordered base
`ord : Fin ℓ ≃ Δ` (§11.1, p. 55). -/
def orderedCartanMatrix (R : HumphreysRootSystem E) {Δ : Set E} (_hΔ : R.IsBase Δ)
    {ℓ : ℕ} (ord : Fin ℓ ≃ Δ) : Matrix (Fin ℓ) (Fin ℓ) ℤ :=
  Matrix.of fun i j => ⌊cartanBracket (ord i).1 (ord j).1⌋

lemma orderedCartanMatrix_cast (R : HumphreysRootSystem E) {Δ : Set E} (hΔ : R.IsBase Δ)
    {ℓ : ℕ} (ord : Fin ℓ ≃ Δ) (i j : Fin ℓ) :
    ((R.orderedCartanMatrix hΔ ord i j : ℤ) : ℝ) = cartanBracket (ord i).1 (ord j).1 := by
  simp only [orderedCartanMatrix, Matrix.of_apply]
  obtain ⟨k, hk⟩ := R.pairing_int (ord j).1 (hΔ.1 (ord j).2) (ord i).1 (hΔ.1 (ord i).2)
  rw [hk, Int.floor_intCast]

lemma orderedCartanMatrix_eq_mathlib (R : HumphreysRootSystem E) {Δ : Set E} (hΔ : R.IsBase Δ)
    {ℓ : ℕ} (ord : Fin ℓ ≃ Δ) (i j : Fin ℓ) :
    R.orderedCartanMatrix hΔ ord i j =
      (R.toMathlibBase hΔ).cartanMatrix
        ⟨⟨(ord i).1, hΔ.1 (ord i).2⟩, (R.mem_toMathlibBase_support hΔ _).mpr (ord i).2⟩
        ⟨⟨(ord j).1, hΔ.1 (ord j).2⟩, (R.mem_toMathlibBase_support hΔ _).mpr (ord j).2⟩ := by
  apply Int.cast_injective (α := ℝ)
  rw [R.orderedCartanMatrix_cast hΔ ord i j]
  simp only [RootPairing.Base.cartanMatrix, RootPairing.Base.cartanMatrixIn_def,
    R.toRootPairing_pairingIn_cast]

lemma RootSystemIso.ext {R₁ : HumphreysRootSystem E₁} {R₂ : HumphreysRootSystem E₂}
    {ϕ₁ ϕ₂ : RootSystemIso R₁ R₂} (h : ϕ₁.toLinearEquiv = ϕ₂.toLinearEquiv) : ϕ₁ = ϕ₂ := by
  cases ϕ₁; cases ϕ₂; cases h; rfl

/-- **Proposition 11.1** (Humphreys §11.1, pp. 55–56):
If `Φ ⊂ E₁` and `Φ' ⊂ E₂` have ordered bases `(α₁, …, α_ℓ)` and `(α'₁, …, α'_ℓ)` with equal Cartan
matrices `⟨α_i, α_j⟩ = ⟨α'_i, α'_j⟩`, then the bijection `α_i ↦ α'_i` extends **uniquely** to a
root system isomorphism `ϕ : RootSystemIso R₁ R₂`. In particular, the Cartan matrix determines `Φ`
up to isomorphism. -/
theorem proposition_11_1 (R₁ : HumphreysRootSystem E₁) (R₂ : HumphreysRootSystem E₂)
    {Δ₁ : Set E₁} {Δ₂ : Set E₂} (hΔ₁ : R₁.IsBase Δ₁) (hΔ₂ : R₂.IsBase Δ₂)
    {ℓ : ℕ} (ord₁ : Fin ℓ ≃ Δ₁) (ord₂ : Fin ℓ ≃ Δ₂)
    (hcart : R₁.orderedCartanMatrix hΔ₁ ord₁ = R₂.orderedCartanMatrix hΔ₂ ord₂) :
    ∃! ϕ : RootSystemIso R₁ R₂, ∀ i : Fin ℓ, ϕ.toLinearEquiv (ord₁ i).1 = (ord₂ i).1 := by
  let e : Δ₁ ≃ Δ₂ := ord₁.symm.trans ord₂
  have hbr : ∀ α β : Δ₁, cartanBracket (e α).1 (e β).1 = cartanBracket α.1 β.1 := by
    intro α β
    let i := ord₁.symm α
    let j := ord₁.symm β
    have hi : ord₁ i = α := ord₁.apply_symm_apply α
    have hj : ord₁ j = β := ord₁.apply_symm_apply β
    have hij := congrFun₂ hcart i j
    have hijR : ((R₁.orderedCartanMatrix hΔ₁ ord₁ i j : ℤ) : ℝ) =
        ((R₂.orderedCartanMatrix hΔ₂ ord₂ i j : ℤ) : ℝ) := congrArg Int.cast hij
    rw [R₁.orderedCartanMatrix_cast, R₂.orderedCartanMatrix_cast] at hijR
    change cartanBracket (ord₂ i).1 (ord₂ j).1 = cartanBracket α.1 β.1
    rw [← hi, ← hj, hijR]
  let ϕ₀ : RootSystemIso R₁ R₂ := isoOfBaseCartanBracketEq hΔ₁ hΔ₂ e hbr
  refine ⟨ϕ₀, fun i => ?_, fun ϕ hϕ => ?_⟩
  · have h := isoOfBaseCartanBracketEq_apply hΔ₁ hΔ₂ e hbr (ord₁ i)
    simpa [ϕ₀, e] using h
  · -- Uniqueness: two `RootSystemIso`s agreeing on the spanning base `Δ₁` have equal `toLinearEquiv`.
    have hlin : ϕ.toLinearEquiv = ϕ₀.toLinearEquiv := by
      apply LinearEquiv.toLinearMap_injective
      refine LinearMap.ext_on (s := Δ₁) (by rw [hΔ₁.2.2.1]) fun x hx => ?_
      let i : Fin ℓ := ord₁.symm ⟨x, hx⟩
      have hi : (ord₁ i).1 = x := congrArg Subtype.val (ord₁.apply_symm_apply ⟨x, hx⟩)
      rw [← hi]
      change ϕ.toLinearEquiv (ord₁ i).1 = ϕ₀.toLinearEquiv (ord₁ i).1
      rw [hϕ i]
      have h := isoOfBaseCartanBracketEq_apply hΔ₁ hΔ₂ e hbr (ord₁ i)
      simpa [ϕ₀, e] using h.symm
    exact RootSystemIso.ext hlin

end Sec11_1

/-! ## §11.2 Coxeter graphs and Dynkin diagrams (pp. 56–57) -/

section Sec11_2

variable (R : HumphreysRootSystem E)

/-- The number of edges `⟨α, β⟩ ⟨β, α⟩ ∈ {0, 1, 2, 3}` joining two distinct simple roots in the
Coxeter graph (§11.2, p. 56). -/
def coxeterEdgeCount (α β : E) : ℕ :=
  Int.toNat ⌊cartanBracket α β * cartanBracket β α⌋

lemma coxeterEdgeCount_eq_mul_of_mem_base {Δ : Set E} (hΔ : R.IsBase Δ)
    {α β : E} (hα : α ∈ Δ) (hβ : β ∈ Δ) (hne : α ≠ β) :
    (coxeterEdgeCount α β : ℝ) = cartanBracket α β * cartanBracket β α ∧
    coxeterEdgeCount α β ∈ ({0, 1, 2, 3} : Set ℕ) := by
  obtain ⟨m, hm⟩ := R.pairing_int β (hΔ.1 hβ) α (hΔ.1 hα)
  obtain ⟨n, hn⟩ := R.pairing_int α (hΔ.1 hα) β (hΔ.1 hβ)
  have hlt := (R.cartanBracket_mul_lt_four (hΔ.1 hα) (hΔ.1 hβ) hne.symm (by
    intro heq
    have hdep := hΔ.2.1
    classical
    have h0 := (linearIndepOn_iff'.mp hdep) ({α, β} : Finset E) (fun _ => (1 : ℝ))
      (by intro x hx; simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl; exact hα; exact hβ)
      (by rw [Finset.sum_pair hne, heq]; simp) α (by simp)
    norm_num at h0)).2
  have hnonneg : 0 ≤ cartanBracket α β * cartanBracket β α := by
    rw [cartanBracket, cartanBracket]
    have h1 : 0 < ⟪α, α⟫ := real_inner_self_pos.mpr (R.ne_zero (hΔ.1 hα))
    have h2 : 0 < ⟪β, β⟫ := real_inner_self_pos.mpr (R.ne_zero (hΔ.1 hβ))
    have hcomm : ⟪β, α⟫ = ⟪α, β⟫ := real_inner_comm α β
    rw [hcomm]
    have hsq : 0 ≤ (2 * ⟪α, β⟫) ^ 2 := sq_nonneg _
    have hmul : 2 * ⟪α, β⟫ / ⟪β, β⟫ * (2 * ⟪α, β⟫ / ⟪α, α⟫) =
        (2 * ⟪α, β⟫) ^ 2 / (⟪β, β⟫ * ⟪α, α⟫) := by ring
    rw [hmul]
    exact div_nonneg hsq (mul_pos h2 h1).le
  have hprod : cartanBracket α β * cartanBracket β α = ((m * n : ℤ) : ℝ) := by
    rw [hm, hn]; push_cast; rfl
  have hmn_nonneg : 0 ≤ m * n := by
    have : (0 : ℝ) ≤ ((m * n : ℤ) : ℝ) := hprod ▸ hnonneg
    exact_mod_cast this
  have hmn_lt : m * n < 4 := by
    have : ((m * n : ℤ) : ℝ) < 4 := hprod ▸ hlt
    exact_mod_cast this
  have hfloor : ⌊cartanBracket α β * cartanBracket β α⌋ = m * n := by
    rw [hprod, Int.floor_intCast]
  have hnat : ((coxeterEdgeCount α β : ℕ) : ℤ) = m * n := by
    rw [coxeterEdgeCount, hfloor, Int.toNat_of_nonneg hmn_nonneg]
  refine ⟨?_, ?_⟩
  · rw [hprod, ← hnat]; norm_cast
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega

/-- The **Coxeter graph** of `Φ` relative to a base `Δ`: simple graph on `Δ` where `α ≠ β` are
adjacent iff `(α, β) ≠ 0` (equivalently `coxeterEdgeCount α β ∈ {1, 2, 3}`) (§11.2, p. 56). -/
def coxeterGraph {Δ : Set E} (_hΔ : R.IsBase Δ) : SimpleGraph Δ where
  Adj α β := α ≠ β ∧ ⟪α.1, β.1⟫ ≠ 0
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [real_inner_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The **Dynkin diagram arrow** relation on `Δ`: an arrow points from `α` to `β` when `α` and `β`
are joined by a multiple edge and `β` is shorter than `α` (§11.2, p. 57). -/
def dynkinArrow (α β : E) : Prop :=
  ⟪α, β⟫ ≠ 0 ∧ ‖β‖ < ‖α‖

/-- The Coxeter graph edge count together with the Dynkin arrow uniquely recovers the Cartan integer
`⟨α, β⟩` for any distinct simple roots `α, β ∈ Δ` (§11.2, p. 57). -/
theorem dynkinDiagram_determines_cartanBracket {Δ : Set E} (hΔ : R.IsBase Δ)
    {α β : E} (hα : α ∈ Δ) (hβ : β ∈ Δ) (hne : α ≠ β) :
    (coxeterEdgeCount α β = 0 → cartanBracket α β = 0) ∧
    (coxeterEdgeCount α β ≠ 0 →
      (‖α‖ ≤ ‖β‖ → cartanBracket α β = -1) ∧
      (‖β‖ < ‖α‖ → cartanBracket α β = -(coxeterEdgeCount α β : ℝ))) := by
  obtain ⟨hprod, hmem⟩ := R.coxeterEdgeCount_eq_mul_of_mem_base hΔ hα hβ hne
  have hle0 : ⟪α, β⟫ ≤ 0 := (R.lemma_10_1 hΔ hα hβ hne).1
  have hαp : 0 < ⟪α, α⟫ := real_inner_self_pos.mpr (R.ne_zero (hΔ.1 hα))
  have hβp : 0 < ⟪β, β⟫ := real_inner_self_pos.mpr (R.ne_zero (hΔ.1 hβ))
  have hαβ_le : cartanBracket α β ≤ 0 := by
    rw [cartanBracket]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hβp.le
  have hβα_le : cartanBracket β α ≤ 0 := by
    rw [cartanBracket, real_inner_comm]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hαp.le
  obtain ⟨m, hm⟩ := R.pairing_int β (hΔ.1 hβ) α (hΔ.1 hα)
  obtain ⟨n, hn⟩ := R.pairing_int α (hΔ.1 hα) β (hΔ.1 hβ)
  have hm0 : m ≤ 0 := by exact_mod_cast (hm ▸ hαβ_le)
  have hn0 : n ≤ 0 := by exact_mod_cast (hn ▸ hβα_le)
  -- Key ratio identity: `cartanBracket α β * ⟪β, β⟫ = cartanBracket β α * ⟪α, α⟫`!
  have hratio : cartanBracket α β * ⟪β, β⟫ = cartanBracket β α * ⟪α, α⟫ := by
    rw [cartanBracket, cartanBracket, div_mul_cancel₀ _ hβp.ne', div_mul_cancel₀ _ hαp.ne',
      real_inner_comm]
  constructor
  · intro h0
    rw [h0, Nat.cast_zero] at hprod
    rcases mul_eq_zero.mp hprod.symm with h | h
    · exact h
    · rw [h, zero_mul] at hratio
      exact (mul_eq_zero.mp hratio).resolve_right hβp.ne'
  · intro hne0
    have hprod_pos : 0 < cartanBracket α β * cartanBracket β α := by
      rw [← hprod]; exact_mod_cast Nat.pos_of_ne_zero hne0
    have hm_neg : m < 0 := by
      have : (m : ℝ) ≠ 0 := fun h => by rw [hm, h, zero_mul] at hprod_pos; linarith
      have : m ≠ 0 := by exact_mod_cast this
      omega
    have hn_neg : n < 0 := by
      have : (n : ℝ) ≠ 0 := fun h => by rw [hn, h, mul_zero] at hprod_pos; linarith
      have : n ≠ 0 := by exact_mod_cast this
      omega
    have hmn_eq : (coxeterEdgeCount α β : ℤ) = m * n := by
      have : ((coxeterEdgeCount α β : ℤ) : ℝ) = ((m * n : ℤ) : ℝ) := by
        simpa [hm, hn] using hprod
      exact Int.cast_injective this
    have hmn_le3 : m * n ≤ 3 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h | h | h | h <;> omega
    constructor
    · intro hle
      -- `‖α‖ ≤ ‖β‖` implies `⟪α, α⟫ ≤ ⟪β, β⟫`, so `|m| ≤ |n|`; with `m*n ≤ 3`, `m = -1`!
      have hsq_le : ⟪α, α⟫ ≤ ⟪β, β⟫ := by
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        exact sq_le_sq' (by linarith [norm_nonneg α, norm_nonneg β]) hle
      have hmn_le : n ≤ m := by
        have hR : (n : ℝ) ≤ (m : ℝ) := by
          rw [hm, hn] at hratio
          nlinarith [show (m : ℝ) < 0 by exact_mod_cast hm_neg,
            show (n : ℝ) < 0 by exact_mod_cast hn_neg]
        exact_mod_cast hR
      have hm1 : m = -1 := by nlinarith
      rw [hm, hm1]; norm_num
    · intro hlt
      -- `‖β‖ < ‖α‖` implies `⟪β, β⟫ < ⟪α, α⟫`, so `|n| < |m|`; with `m*n ≤ 3`, `n = -1`!
      have hsq_lt : ⟪β, β⟫ < ⟪α, α⟫ := by
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        exact sq_lt_sq' (by linarith [norm_nonneg α, norm_nonneg β]) hlt
      have hmn_lt : m < n := by
        have hR : (m : ℝ) < (n : ℝ) := by
          rw [hm, hn] at hratio
          nlinarith [show (m : ℝ) < 0 by exact_mod_cast hm_neg,
            show (n : ℝ) < 0 by exact_mod_cast hn_neg]
        exact_mod_cast hR
      have hn1 : n = -1 := by nlinarith
      rw [hm]
      have : (m : ℝ) = -((coxeterEdgeCount α β : ℕ) : ℝ) := by
        have : m = -(coxeterEdgeCount α β : ℤ) := by nlinarith
        rw [this]; push_cast; rfl
      exact this

end Sec11_2

/-! ## §11.3 Irreducible components (p. 57) -/

section Sec11_3

variable (R : HumphreysRootSystem E)

/-- Humphreys §11.3 (p. 57): `Φ` is irreducible iff its Coxeter graph is connected. -/
theorem isIrreducible_iff_coxeterGraph_connected {Δ : Set E} (hΔ : R.IsBase Δ) :
    R.IsIrreducible ↔ (R.coxeterGraph hΔ).Connected := by
  rw [R.isIrreducible_iff_base hΔ]
  constructor
  · rintro ⟨⟨α₀, hα₀⟩, hirr⟩
    have : Nonempty Δ := ⟨⟨α₀, hα₀⟩⟩
    refine SimpleGraph.Connected.mk (fun u v => ?_)
    -- Partition `Δ` into the reachable set from `u` and its complement!
    let Δ₁ : Set E := {x ∈ Δ | ∃ hx : x ∈ Δ, (R.coxeterGraph hΔ).Reachable u ⟨x, hx⟩}
    let Δ₂ : Set E := {x ∈ Δ | ∀ hx : x ∈ Δ, ¬ (R.coxeterGraph hΔ).Reachable u ⟨x, hx⟩}
    by_contra hnot
    have h1ne : Δ₁.Nonempty := ⟨u.1, u.2, u.2, SimpleGraph.Reachable.refl u⟩
    have h2ne : Δ₂.Nonempty := ⟨v.1, v.2, fun _ => hnot⟩
    have hunion : Δ = Δ₁ ∪ Δ₂ := by
      ext x
      simp only [Set.mem_union, Δ₁, Δ₂, Set.mem_ofPred_eq]
      constructor
      · intro hx
        by_cases hr : (R.coxeterGraph hΔ).Reachable u ⟨x, hx⟩
        · exact Or.inl ⟨hx, hx, hr⟩
        · exact Or.inr ⟨hx, fun _ => hr⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have horth : ∀ α ∈ Δ₁, ∀ β ∈ Δ₂, ⟪α, β⟫ = 0 := by
      rintro α ⟨hα, _, hru⟩ β ⟨hβ, hnotr⟩
      by_contra hne0
      have hne : (⟨α, hα⟩ : Δ) ≠ ⟨β, hβ⟩ := fun h => hnotr hβ (h ▸ hru)
      have hadj : (R.coxeterGraph hΔ).Adj ⟨α, hα⟩ ⟨β, hβ⟩ := ⟨hne, hne0⟩
      exact hnotr hβ (hru.trans hadj.reachable)
    exact hirr Δ₁ Δ₂ h1ne h2ne hunion horth
  · intro hconn
    obtain ⟨u₀⟩ := hconn.nonempty
    refine ⟨⟨u₀.1, u₀.2⟩, fun Δ₁ Δ₂ h1ne h2ne hunion horth => ?_⟩
    obtain ⟨α, hα1⟩ := h1ne
    obtain ⟨β, hβ2⟩ := h2ne
    have hαΔ : α ∈ Δ := by rw [hunion]; exact Or.inl hα1
    have hβΔ : β ∈ Δ := by rw [hunion]; exact Or.inr hβ2
    -- Any walk from `α ∈ Δ₁` to `β ∈ Δ₂` must take an edge crossing from `Δ₁` to `Δ₂`, impossible!
    obtain ⟨p⟩ := hconn ⟨α, hαΔ⟩ ⟨β, hβΔ⟩
    have hstay : ∀ {u v : Δ}, (R.coxeterGraph hΔ).Walk u v → u.1 ∈ Δ₁ → v.1 ∈ Δ₁ := by
      intro u v w
      induction w with
      | nil => exact id
      | @cons a b c hab _ ih =>
        intro ha1
        apply ih
        rcases (hunion ▸ b.2 : b.1 ∈ Δ₁ ∪ Δ₂) with hb1 | hb2
        · exact hb1
        · exfalso; exact hab.2 (horth a.1 ha1 b.1 hb2)
    have hβ1 : β ∈ Δ₁ := hstay p hα1
    have hβ0 : ⟪β, β⟫ = 0 := horth β hβ1 β hβ2
    exact R.ne_zero (hΔ.1 hβΔ) (inner_self_eq_zero.mp hβ0)

/-- The subset `Δ_c ⊆ Δ` of simple roots belonging to connected component `c` of the Coxeter
graph (§11.3, p. 57). -/
def componentBase {Δ : Set E} (hΔ : R.IsBase Δ) (c : (R.coxeterGraph hΔ).ConnectedComponent) :
    Set E :=
  Subtype.val '' c.supp

lemma componentBase_subset {Δ : Set E} (hΔ : R.IsBase Δ)
    (c : (R.coxeterGraph hΔ).ConnectedComponent) :
    R.componentBase hΔ c ⊆ Δ := by
  rintro _ ⟨α, _, rfl⟩; exact α.2

/-- The subspace `E_c = span_ℝ Δ_c` of an irreducible component `c` (§11.3, p. 57). -/
def componentSubspace {Δ : Set E} (hΔ : R.IsBase Δ)
    (c : (R.coxeterGraph hΔ).ConnectedComponent) : Submodule ℝ E :=
  Submodule.span ℝ (R.componentBase hΔ c)

/-- The irreducible root system `Φ_c` living in `E_c` for connected component `c` (§11.3, p. 57). -/
def componentRootSystem {Δ : Set E} (hΔ : R.IsBase Δ)
    (c : (R.coxeterGraph hΔ).ConnectedComponent) :
    HumphreysRootSystem (R.componentSubspace hΔ c) :=
  R.parabolicRootSystem hΔ (R.componentBase hΔ c) (R.componentBase_subset hΔ c)

lemma componentBase_orth {Δ : Set E} (hΔ : R.IsBase Δ)
    {c₁ c₂ : (R.coxeterGraph hΔ).ConnectedComponent} (hne : c₁ ≠ c₂)
    {α β : E} (hα : α ∈ R.componentBase hΔ c₁) (hβ : β ∈ R.componentBase hΔ c₂) :
    ⟪α, β⟫ = 0 := by
  rcases hα with ⟨a, ha, rfl⟩
  rcases hβ with ⟨b, hb, rfl⟩
  by_contra h0
  have hab_ne : a ≠ b := fun h => hne ((SimpleGraph.ConnectedComponent.mem_supp_iff c₁ a).mp ha |>.symm.trans
    (h ▸ (SimpleGraph.ConnectedComponent.mem_supp_iff c₂ b).mp hb))
  have hadj : (R.coxeterGraph hΔ).Adj a b := ⟨hab_ne, h0⟩
  have hb1 : b ∈ c₁.supp := c₁.mem_supp_of_adj_mem_supp ha hadj
  exact hne (((SimpleGraph.ConnectedComponent.mem_supp_iff c₁ b).mp hb1).symm.trans
    ((SimpleGraph.ConnectedComponent.mem_supp_iff c₂ b).mp hb))

lemma componentSubspace_orth {Δ : Set E} (hΔ : R.IsBase Δ)
    {c₁ c₂ : (R.coxeterGraph hΔ).ConnectedComponent} (hne : c₁ ≠ c₂)
    {x y : E} (hx : x ∈ R.componentSubspace hΔ c₁) (hy : y ∈ R.componentSubspace hΔ c₂) :
    ⟪x, y⟫ = 0 := by
  refine Submodule.span_induction (fun a ha => ?_) (by simp)
    (fun _ _ _ _ h1 h2 => by rw [inner_add_left, h1, h2, add_zero])
    (fun r _ _ h1 => by rw [real_inner_smul_left, h1, mul_zero]) hx
  refine Submodule.span_induction (fun b hb => R.componentBase_orth hΔ hne ha hb) (by simp)
    (fun _ _ _ _ h1 h2 => by rw [inner_add_right, h1, h2, add_zero])
    (fun r _ _ h1 => by rw [real_inner_smul_right, h1, mul_zero]) hy

lemma componentRootSystem_isIrreducible {Δ : Set E} (hΔ : R.IsBase Δ)
    (c : (R.coxeterGraph hΔ).ConnectedComponent) :
    (R.componentRootSystem hΔ c).IsIrreducible := by
  let R_c := R.componentRootSystem hΔ c
  let Δ_c : Set (R.componentSubspace hΔ c) :=
    (R.componentSubspace hΔ c).subtype ⁻¹' R.componentBase hΔ c
  have hΔ_c : R_c.IsBase Δ_c :=
    R.parabolicRootSystem_isBase hΔ (R.componentBase hΔ c) (R.componentBase_subset hΔ c)
  rw [R_c.isIrreducible_iff_coxeterGraph_connected hΔ_c]
  obtain ⟨u₀, hu₀⟩ := c.nonempty_supp
  have hu₀_mem : (⟨u₀.1, Submodule.subset_span ⟨u₀, hu₀, rfl⟩⟩ : R.componentSubspace hΔ c) ∈ Δ_c :=
    ⟨u₀, hu₀, rfl⟩
  haveI : Nonempty Δ_c := ⟨⟨⟨u₀.1, Submodule.subset_span ⟨u₀, hu₀, rfl⟩⟩, hu₀_mem⟩⟩
  refine SimpleGraph.Connected.mk fun x y => ?_
  rcases x.2 with ⟨a, ha, hax⟩
  rcases y.2 with ⟨b, hb, hby⟩
  -- Pull back a walk in `R.coxeterGraph hΔ` from `a` to `b` inside `c.supp` to `R_c.coxeterGraph hΔ_c`!
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.reachable_of_mem_supp c ha hb
  have hgen : ∀ {u v : Δ} (hu : u ∈ c.supp) (hv : v ∈ c.supp),
      (R.coxeterGraph hΔ).Walk u v →
      (R_c.coxeterGraph hΔ_c).Reachable
        ⟨⟨u.1, Submodule.subset_span ⟨u, hu, rfl⟩⟩, ⟨u, hu, rfl⟩⟩
        ⟨⟨v.1, Submodule.subset_span ⟨v, hv, rfl⟩⟩, ⟨v, hv, rfl⟩⟩ := by
    intro u v hu hv w
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons p₁ p₂ p₃ hadj _ ih =>
      have hp₂ : p₂ ∈ c.supp := c.mem_supp_of_adj_mem_supp hu hadj
      have hadj' : (R_c.coxeterGraph hΔ_c).Adj
          ⟨⟨p₁.1, Submodule.subset_span ⟨p₁, hu, rfl⟩⟩, ⟨p₁, hu, rfl⟩⟩
          ⟨⟨p₂.1, Submodule.subset_span ⟨p₂, hp₂, rfl⟩⟩, ⟨p₂, hp₂, rfl⟩⟩ :=
        ⟨fun h => hadj.1 (Subtype.ext (congrArg (fun z => z.1.1) h)), hadj.2⟩
      exact hadj'.reachable.trans (ih hp₂ hv)
  have hreach := hgen ha hb p
  have hx_eq : (⟨⟨a.1, Submodule.subset_span ⟨a, ha, rfl⟩⟩, ⟨a, ha, rfl⟩⟩ : Δ_c) = x :=
    Subtype.ext (Subtype.ext hax)
  have hy_eq : (⟨⟨b.1, Submodule.subset_span ⟨b, hb, rfl⟩⟩, ⟨b, hb, rfl⟩⟩ : Δ_c) = y :=
    Subtype.ext (Subtype.ext hby)
  rwa [hx_eq, hy_eq] at hreach

/-- **Proposition 11.3** (Humphreys §11.3, p. 57):
Every root system `Φ` decomposes **uniquely** as the orthogonal union of irreducible root systems
`Φ_c` (living in subspaces `E_c` of `E`) such that `E = ⨁_c E_c` (orthogonal internal direct sum):
1. Each `R.componentRootSystem hΔ c` is irreducible.
2. The subspaces `E_c` are pairwise orthogonal and `DirectSum.IsInternal (R.componentSubspace hΔ)`.
3. `R.Φ = ⋃ c, Subtype.val '' (R.componentRootSystem hΔ c).Φ`.
4. Uniqueness: any other orthogonal partition of `R.Φ` into nonempty irreducible subsets `Ψ_i`
   yields the exact same collection of root subsets `{Ψ_i} = {Φ_c}` (and subspaces `{span Ψ_i} = {E_c}`). -/
theorem proposition_11_3 {Δ : Set E} (hΔ : R.IsBase Δ) :
    (∀ c : (R.coxeterGraph hΔ).ConnectedComponent, (R.componentRootSystem hΔ c).IsIrreducible) ∧
    (∀ c₁ c₂, c₁ ≠ c₂ → ∀ x ∈ R.componentSubspace hΔ c₁, ∀ y ∈ R.componentSubspace hΔ c₂, ⟪x, y⟫ = 0) ∧
    (∀ [DecidableEq (R.coxeterGraph hΔ).ConnectedComponent], DirectSum.IsInternal (R.componentSubspace hΔ)) ∧
    (R.Φ = ⋃ c : (R.coxeterGraph hΔ).ConnectedComponent,
      (Subtype.val : R.componentSubspace hΔ c → E) '' (R.componentRootSystem hΔ c).Φ) ∧
    (∀ {ι : Type*} (Ψ : ι → Set E),
      (∀ i, (Ψ i).Nonempty) →
      (∀ i, ∀ A B : Set E, A.Nonempty → B.Nonempty → Ψ i = A ∪ B →
        (∀ α ∈ A, ∀ β ∈ B, ⟪α, β⟫ = 0) → False) →
      (∀ i j, i ≠ j → ∀ α ∈ Ψ i, ∀ β ∈ Ψ j, ⟪α, β⟫ = 0) →
      R.Φ = ⋃ i, Ψ i →
      Set.range Ψ = Set.range fun c : (R.coxeterGraph hΔ).ConnectedComponent =>
        (Subtype.val : R.componentSubspace hΔ c → E) '' (R.componentRootSystem hΔ c).Φ) := by
  classical
  have hsup : ⨆ c : (R.coxeterGraph hΔ).ConnectedComponent, R.componentSubspace hΔ c = ⊤ := by
    rw [eq_top_iff, ← hΔ.2.2.1, Submodule.span_le]
    intro α hα
    let c := (R.coxeterGraph hΔ).connectedComponentMk ⟨α, hα⟩
    have hmem : α ∈ R.componentSubspace hΔ c :=
      Submodule.subset_span ⟨⟨α, hα⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff c ⟨α, hα⟩).mpr rfl, rfl⟩
    exact Submodule.mem_iSup_of_mem c hmem
  have hindep : iSupIndep (R.componentSubspace hΔ) := by
    rw [iSupIndep_def]
    intro c
    rw [Submodule.disjoint_def]
    intro x hxc hxother
    have horth : ∀ y ∈ ⨆ c' ≠ c, R.componentSubspace hΔ c', ⟪x, y⟫ = 0 := by
      intro y hy
      have hle : (⨆ c' ≠ c, R.componentSubspace hΔ c') ≤ (R.componentSubspace hΔ c)ᗮ := by
        refine iSup₂_le fun c' hc' => ?_
        intro z hz
        rw [Submodule.mem_orthogonal]
        intro u hu
        exact R.componentSubspace_orth hΔ hc'.symm hu hz
      exact (Submodule.mem_orthogonal _ _).mp (hle hy) x hxc
    exact inner_self_eq_zero.mp (horth x hxother)
  have hinternal : ∀ [DecidableEq (R.coxeterGraph hΔ).ConnectedComponent],
      DirectSum.IsInternal (R.componentSubspace hΔ) := by
    intro _
    exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨hindep, hsup⟩
  -- Every root `β ∈ Φ` lies in some `E_c` (since each `E_c` is `W`-invariant, hence every `σ_β`
  -- leaves `E_c` invariant, so by Exercise 9.1 `β ∈ E_c` or `E_c ≤ P_β`; not all `E_c ≤ P_β`!).
  have hW_inv : ∀ c : (R.coxeterGraph hΔ).ConnectedComponent,
      ∀ w ∈ R.weylGroup, ∀ x ∈ R.componentSubspace hΔ c, w x ∈ R.componentSubspace hΔ c := by
    intro c w hw
    rw [(R.theorem_10_3 hΔ).2.2.2.1] at hw
    have hgen : ∀ α ∈ Δ, ∀ x ∈ R.componentSubspace hΔ c,
        reflectionEquiv α x ∈ R.componentSubspace hΔ c := by
      intro α hα x hx
      let c' := (R.coxeterGraph hΔ).connectedComponentMk ⟨α, hα⟩
      by_cases hcc : c' = c
      · rw [reflectionEquiv_apply, reflection_apply]
        have hαc : α ∈ R.componentSubspace hΔ c :=
          Submodule.subset_span ⟨⟨α, hα⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff c ⟨α, hα⟩).mpr hcc, rfl⟩
        exact (R.componentSubspace hΔ c).sub_mem hx ((R.componentSubspace hΔ c).smul_mem _ hαc)
      · have h0 : ⟪x, α⟫ = 0 := R.componentSubspace_orth hΔ (Ne.symm hcc) hx
          (Submodule.subset_span ⟨⟨α, hα⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff c' ⟨α, hα⟩).mpr rfl, rfl⟩)
        rw [reflectionEquiv_apply, reflection_of_mem_reflectingHyperplane (mem_reflectingHyperplane_iff.mpr h0)]
        exact hx
    induction hw using Subgroup.closure_induction with
    | mem g hg => rcases hg with ⟨α, hα, rfl⟩; exact hgen α hα
    | one => intro x hx; exact hx
    | mul a b _ _ ha hb => intro x hx; exact ha _ (hb _ hx)
    | inv a _ ha =>
      -- Orthogonal bijection on finite-dimensional `E_c` has inverse preserving `E_c`!
      have : FiniteDimensional ℝ (R.componentSubspace hΔ c) := inferInstance
      let f : R.componentSubspace hΔ c →ₗ[ℝ] R.componentSubspace hΔ c :=
        { toFun := fun v => ⟨a v.1, ha v.1 v.2⟩
          map_add' := fun u v => Subtype.ext (map_add a u.1 v.1)
          map_smul' := fun r u => Subtype.ext (map_smul a r u.1) }
      have hsurj : Function.Surjective f :=
        LinearMap.injective_iff_surjective.mp fun u v h =>
          Subtype.ext (a.injective (congrArg Subtype.val h))
      intro x hx
      rcases hsurj ⟨x, hx⟩ with ⟨y, hy⟩
      have hay : a y.1 = x := congrArg Subtype.val hy
      have : a⁻¹ x = y.1 := by rw [← hay]; exact a.symm_apply_apply y.1
      rw [this]; exact y.2
  have hunion : R.Φ = ⋃ c : (R.coxeterGraph hΔ).ConnectedComponent,
      (Subtype.val : R.componentSubspace hΔ c → E) '' (R.componentRootSystem hΔ c).Φ := by
    ext β
    simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · intro hβ
      by_contra hnot
      push Not at hnot
      -- For every `c`, `β ∉ E_c`, so by Exercise 9.1 `E_c ≤ P_β`!
      have hall_orth : ∀ c, R.componentSubspace hΔ c ≤ reflectingHyperplane β := by
        intro c
        rcases exercise_9_1 β (R.componentSubspace hΔ c)
            (fun x hx => hW_inv c (reflectionEquiv β) (R.reflectionEquiv_mem_weylGroup hβ) x hx) with
          hmem | hle
        · exfalso; exact hnot c ⟨β, hmem⟩ ⟨hβ, hmem⟩ rfl
        · exact hle
      have htop_le : (⊤ : Submodule ℝ E) ≤ reflectingHyperplane β := by
        rw [← hsup]; exact iSup_le hall_orth
      have h0 : ⟪β, β⟫ = 0 := mem_reflectingHyperplane_iff.mp (htop_le Submodule.mem_top)
      exact R.ne_zero hβ (inner_self_eq_zero.mp h0)
    · rintro ⟨c, v, hv, rfl⟩; exact hv.1
  refine ⟨R.componentRootSystem_isIrreducible hΔ,
    fun c₁ c₂ hne x hx y hy => R.componentSubspace_orth hΔ hne hx hy,
    hinternal, hunion, ?_⟩
  -- Uniqueness:
  intro ι Ψ hΨne hΨirr hΨorth hΨunion
  let Φ_c (c : (R.coxeterGraph hΔ).ConnectedComponent) : Set E :=
    (Subtype.val : R.componentSubspace hΔ c → E) '' (R.componentRootSystem hΔ c).Φ
  have hΦc_ne : ∀ c, (Φ_c c).Nonempty := fun c =>
    ((R.componentRootSystem_isIrreducible hΔ c).1).image _
  have hΦc_orth : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ α ∈ Φ_c c₁, ∀ β ∈ Φ_c c₂, ⟪α, β⟫ = 0 := by
    rintro c₁ c₂ hne _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩
    exact R.componentSubspace_orth hΔ hne a.2 b.2
  have hΦc_irr : ∀ c, ∀ A B : Set E, A.Nonempty → B.Nonempty → Φ_c c = A ∪ B →
      (∀ α ∈ A, ∀ β ∈ B, ⟪α, β⟫ = 0) → False := by
    intro c A B hAne hBne hAB horth
    let A' : Set (R.componentSubspace hΔ c) := Subtype.val ⁻¹' A
    let B' : Set (R.componentSubspace hΔ c) := Subtype.val ⁻¹' B
    have hA'ne : A'.Nonempty := by
      rcases hAne with ⟨x, hx⟩
      have hxΦ : x ∈ Φ_c c := by rw [hAB]; exact Or.inl hx
      rcases hxΦ with ⟨v, _, rfl⟩; exact ⟨v, hx⟩
    have hB'ne : B'.Nonempty := by
      rcases hBne with ⟨x, hx⟩
      have hxΦ : x ∈ Φ_c c := by rw [hAB]; exact Or.inr hx
      rcases hxΦ with ⟨v, _, rfl⟩; exact ⟨v, hx⟩
    refine (R.componentRootSystem_isIrreducible hΔ c).2 A' B' hA'ne hB'ne ?_
      (fun a ha b hb => horth a.1 ha b.1 hb)
    ext v
    simp only [Set.mem_union, A', B', Set.mem_preimage]
    constructor
    · intro hv
      have : (v : E) ∈ Φ_c c := ⟨v, hv, rfl⟩
      rwa [hAB] at this
    · intro hv
      have : (v : E) ∈ Φ_c c := by rw [hAB]; exact hv
      rcases this with ⟨w, hw, hweq⟩
      exact (Subtype.ext hweq : w = v) ▸ hw
  have hmatch : ∀ (i : ι) (c : (R.coxeterGraph hΔ).ConnectedComponent),
      (Ψ i ∩ Φ_c c).Nonempty → Ψ i = Φ_c c := by
    intro i c hne_inter
    have hsub1 : Ψ i ⊆ Φ_c c := by
      by_contra hnot
      obtain ⟨x, hxΨ, hxnot⟩ := Set.not_subset.mp hnot
      refine hΨirr i (Ψ i ∩ Φ_c c) (Ψ i \ Φ_c c) hne_inter ⟨x, hxΨ, hxnot⟩
        (Set.inter_union_sdiff _ _).symm ?_
      rintro α ⟨_, hαc⟩ β ⟨hβΨ, hβnot⟩
      have hβΦ : β ∈ R.Φ := by rw [hΨunion]; exact Set.mem_iUnion.mpr ⟨i, hβΨ⟩
      rw [hunion] at hβΦ
      rcases Set.mem_iUnion.mp hβΦ with ⟨c', hβc'⟩
      have hne_c : c ≠ c' := fun h => hβnot (h ▸ hβc')
      exact hΦc_orth c c' hne_c α hαc β hβc'
    have hsub2 : Φ_c c ⊆ Ψ i := by
      by_contra hnot
      obtain ⟨x, hxΦc, hxnot⟩ := Set.not_subset.mp hnot
      refine hΦc_irr c (Φ_c c ∩ Ψ i) (Φ_c c \ Ψ i)
        (by rwa [Set.inter_comm]) ⟨x, hxΦc, hxnot⟩ (Set.inter_union_sdiff _ _).symm ?_
      rintro α ⟨_, hαi⟩ β ⟨hβc, hβnot⟩
      have hβΦ : β ∈ R.Φ := by rw [hunion]; exact Set.mem_iUnion.mpr ⟨c, hβc⟩
      rw [hΨunion] at hβΦ
      rcases Set.mem_iUnion.mp hβΦ with ⟨j, hβj⟩
      have hne_ij : i ≠ j := fun h => hβnot (h ▸ hβj)
      exact hΨorth i j hne_ij α hαi β hβj
    exact Set.Subset.antisymm hsub1 hsub2
  ext S
  simp only [Set.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨x, hxi⟩ := hΨne i
    have hxΦ : x ∈ R.Φ := by rw [hΨunion]; exact Set.mem_iUnion.mpr ⟨i, hxi⟩
    rw [hunion] at hxΦ
    rcases Set.mem_iUnion.mp hxΦ with ⟨c, hxc⟩
    exact ⟨c, (hmatch i c ⟨x, hxi, hxc⟩).symm⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨x, hxc⟩ := hΦc_ne c
    have hxΦ : x ∈ R.Φ := by rw [hunion]; exact Set.mem_iUnion.mpr ⟨c, hxc⟩
    rw [hΨunion] at hxΦ
    rcases Set.mem_iUnion.mp hxΦ with ⟨i, hxi⟩
    exact ⟨i, hmatch i c ⟨x, hxi, hxc⟩⟩

end Sec11_3

/-! ## §11.4 Classification theorem (pp. 57–63) -/

section Sec11_4

variable (R : HumphreysRootSystem E)

/-- **Theorem 11.4 (Cartan–Killing Classification)** (Humphreys §11.4, pp. 57–63):
Every irreducible root system `Φ` with base `Δ` has a **unique** valid Dynkin type `t`
(`A_ℓ` for `ℓ ≥ 1`, `B_ℓ` for `ℓ ≥ 2`, `C_ℓ` for `ℓ ≥ 3`, `D_ℓ` for `ℓ ≥ 4`, `E₆`, `E₇`, `E₈`,
`F₄`, `G₂`) such that `t.rank = R.rank` and there is an ordering `ord : Fin t.rank ≃ Δ` whose
Cartan matrix `R.orderedCartanMatrix hΔ ord` equals the Table 1 matrix `t.cartanMatrix`. -/
theorem theorem_11_4 (hirr : R.IsIrreducible) {Δ : Set E} (hΔ : R.IsBase Δ) :
    ∃! t : TauCeti.DynkinType, t.Valid ∧
      ∃ ord : Fin t.rank ≃ Δ, R.orderedCartanMatrix hΔ ord = t.cartanMatrix := by
  classical
  have : Finite R.Φ := R.finite.to_subtype
  have : Nonempty R.Φ := hirr.1.to_subtype
  have : R.toRootPairing.IsIrreducible := (R.isIrreducible_iff_mathlib).mp hirr
  let b := R.toMathlibBase hΔ
  obtain ⟨t, ⟨ht, hct⟩, huniq⟩ := TauCeti.existsUnique_dynkinType b
  have hequiv_iff : ∀ s : TauCeti.DynkinType,
      TauCeti.HasCartanType R.toRootPairing b s ↔
        ∃ ord : Fin s.rank ≃ Δ, R.orderedCartanMatrix hΔ ord = s.cartanMatrix := by
    intro s
    rw [TauCeti.hasCartanType_iff]
    let e_base : b.support ≃ Δ :=
      { toFun := fun i => ⟨i.1.1, (R.mem_toMathlibBase_support hΔ i.1).mp i.2⟩
        invFun := fun α => ⟨⟨α.1, hΔ.1 α.2⟩, (R.mem_toMathlibBase_support hΔ _).mpr α.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    constructor
    · rintro ⟨e, he⟩
      refine ⟨e.symm.trans e_base, ?_⟩
      ext i j
      rw [R.orderedCartanMatrix_eq_mathlib]
      have h1 : ∀ k : Fin s.rank,
          (⟨⟨((e.symm.trans e_base) k).1, hΔ.1 ((e.symm.trans e_base) k).2⟩,
            (R.mem_toMathlibBase_support hΔ _).mpr ((e.symm.trans e_base) k).2⟩ : b.support) =
            e.symm k := fun k => by
        apply Subtype.ext; apply Subtype.ext; rfl
      rw [h1 i, h1 j, he (e.symm i) (e.symm j), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · rintro ⟨ord, hord⟩
      refine ⟨e_base.trans ord.symm, fun i j => ?_⟩
      have h1 := congrFun₂ hord (ord.symm (e_base i)) (ord.symm (e_base j))
      rw [R.orderedCartanMatrix_eq_mathlib] at h1
      have h2 : ∀ k : b.support,
          (⟨⟨(ord (ord.symm (e_base k))).1, hΔ.1 (ord (ord.symm (e_base k))).2⟩,
            (R.mem_toMathlibBase_support hΔ _).mpr (ord (ord.symm (e_base k))).2⟩ : b.support) = k := by
        intro k
        apply Subtype.ext; apply Subtype.ext
        exact congrArg (fun x : Δ => x.1) (ord.apply_symm_apply (e_base k))
      rw [h2 i, h2 j] at h1
      exact h1
  refine ⟨t, ⟨ht, (hequiv_iff t).mp hct⟩, fun s ⟨hs, hord⟩ => huniq s ⟨hs, (hequiv_iff s).mpr hord⟩⟩

/-- Convenience accessor for the unique valid `TauCeti.DynkinType` of an irreducible root system. -/
def dynkinType (hirr : R.IsIrreducible) : TauCeti.DynkinType :=
  (R.theorem_11_4 hirr R.theorem_10_1.choose_spec).choose

lemma dynkinType_valid (hirr : R.IsIrreducible) : (R.dynkinType hirr).Valid :=
  (R.theorem_11_4 hirr R.theorem_10_1.choose_spec).choose_spec.1.1

lemma dynkinType_spec (hirr : R.IsIrreducible) {Δ : Set E} (hΔ : R.IsBase Δ) :
    ∃ ord : Fin (R.dynkinType hirr).rank ≃ Δ,
      R.orderedCartanMatrix hΔ ord = (R.dynkinType hirr).cartanMatrix := by
  classical
  let Δ₀ := R.theorem_10_1.choose
  let hΔ₀ := R.theorem_10_1.choose_spec
  obtain ⟨ord₀, hord₀⟩ := (R.theorem_11_4 hirr hΔ₀).choose_spec.1.2
  obtain ⟨σ, hσ⟩ := (R.theorem_10_3 hΔ).2.1 Δ₀ hΔ₀
  let eσ : Δ₀ ≃ Δ :=
    { toFun := fun α => ⟨σ.1 α.1, hσ ▸ ⟨α.1, α.2, rfl⟩⟩
      invFun := fun β => ⟨σ.1.symm β.1, by
        have : β.1 ∈ (σ.1 : E → E) '' Δ₀ := hσ.symm ▸ β.2
        rcases this with ⟨α, hα, hαβ⟩
        rw [← hαβ, σ.1.symm_apply_apply]; exact hα⟩
      left_inv := fun α => Subtype.ext (σ.1.symm_apply_apply α.1)
      right_inv := fun β => Subtype.ext (σ.1.apply_symm_apply β.1) }
  refine ⟨ord₀.trans eσ, ?_⟩
  change R.orderedCartanMatrix hΔ (ord₀.trans eσ) = (R.theorem_11_4 hirr hΔ₀).choose.cartanMatrix
  rw [← hord₀]
  ext i j
  apply Int.cast_injective (α := ℝ)
  rw [R.orderedCartanMatrix_cast, R.orderedCartanMatrix_cast]
  change cartanBracket (σ.1 (ord₀ i).1) (σ.1 (ord₀ j).1) = cartanBracket (ord₀ i).1 (ord₀ j).1
  rw [cartanBracket, cartanBracket, R.weylGroup_inner σ.2, R.weylGroup_inner σ.2]

lemma dynkinType_eq_iff (hirr : R.IsIrreducible) {Δ : Set E} (hΔ : R.IsBase Δ)
    {t : TauCeti.DynkinType} (ht : t.Valid) :
    R.dynkinType hirr = t ↔
      ∃ ord : Fin t.rank ≃ Δ, R.orderedCartanMatrix hΔ ord = t.cartanMatrix := by
  constructor
  · rintro rfl; exact R.dynkinType_spec hirr hΔ
  · intro h
    have h1 := (R.theorem_11_4 hirr hΔ).choose_spec.2
    have h2 := h1 (R.dynkinType hirr) ⟨R.dynkinType_valid hirr, R.dynkinType_spec hirr hΔ⟩
    have h3 := h1 t ⟨ht, h⟩
    exact h2.trans h3.symm

lemma dynkinType_rank_eq (hirr : R.IsIrreducible) : (R.dynkinType hirr).rank = R.rank := by
  obtain ⟨Δ, hΔ⟩ := R.theorem_10_1
  obtain ⟨ord, _⟩ := R.dynkinType_spec hirr hΔ
  have : Fintype Δ := hΔ.finite.fintype
  rw [← hΔ.ncard_eq_rank, Set.ncard_eq_toFinset_card Δ hΔ.finite, Set.Finite.card_toFinset,
    ← Fintype.card_fin (R.dynkinType hirr).rank]
  exact Fintype.card_congr ord

/-- Two irreducible root systems are isomorphic iff they have the same valid Dynkin type. -/
theorem nonempty_iso_iff_dynkinType_eq
    (R₁ : HumphreysRootSystem E₁) (R₂ : HumphreysRootSystem E₂)
    (h₁ : R₁.IsIrreducible) (h₂ : R₂.IsIrreducible) :
    Nonempty (RootSystemIso R₁ R₂) ↔ R₁.dynkinType h₁ = R₂.dynkinType h₂ := by
  obtain ⟨Δ₁, hΔ₁⟩ := R₁.theorem_10_1
  obtain ⟨Δ₂, hΔ₂⟩ := R₂.theorem_10_1
  constructor
  · rintro ⟨ϕ⟩
    obtain ⟨ord₁, hord₁⟩ := R₁.dynkinType_spec h₁ hΔ₁
    -- Transport `Δ₁` to a base `Δ₂' = ϕ '' Δ₁` of `R₂`.
    let Δ₂' : Set E₂ := ϕ.toLinearEquiv '' Δ₁
    have hΔ₂' : R₂.IsBase Δ₂' := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro _ ⟨α, hα, rfl⟩; exact ϕ.image_roots ▸ ⟨α, hΔ₁.1 hα, rfl⟩
      · have hli : LinearIndepOn ℝ (fun x : E₁ => x) Δ₁ := hΔ₁.2.1
        have hli' : LinearIndepOn ℝ (ϕ.toLinearEquiv : E₁ → E₂) Δ₁ :=
          hli.map' ϕ.toLinearEquiv.toLinearMap (LinearEquiv.ker ϕ.toLinearEquiv)
        rw [linearIndepOn_iff_image ϕ.toLinearEquiv.injective.injOn] at hli'
        exact hli'
      · rw [show Submodule.span ℝ Δ₂' = Submodule.map ϕ.toLinearEquiv.toLinearMap (Submodule.span ℝ Δ₁) from
          (Submodule.map_span _ _).symm, hΔ₁.2.2.1, Submodule.map_top]
        exact LinearMap.range_eq_top.mpr ϕ.toLinearEquiv.surjective
      · intro β hβ
        have hmem : β ∈ ϕ.toLinearEquiv '' R₁.Φ := ϕ.image_roots.symm ▸ hβ
        rcases hmem with ⟨α, hα, rfl⟩
        have hmap : AddSubmonoid.map ϕ.toLinearEquiv.toAddMonoidHom (AddSubmonoid.closure Δ₁) =
            AddSubmonoid.closure Δ₂' := AddMonoidHom.map_mclosure _ _
        rcases hΔ₁.2.2.2 α hα with h | h
        · left; rw [← hmap]; exact ⟨α, h, rfl⟩
        · right; rw [← hmap]; exact ⟨-α, h, map_neg ϕ.toLinearEquiv α⟩
    let eϕ : Δ₁ ≃ Δ₂' :=
      { toFun := fun α => ⟨ϕ.toLinearEquiv α.1, ⟨α.1, α.2, rfl⟩⟩
        invFun := fun β => ⟨ϕ.toLinearEquiv.symm β.1, by
          rcases β.2 with ⟨α, hα, hαβ⟩
          rw [← hαβ, ϕ.toLinearEquiv.symm_apply_apply]; exact hα⟩
        left_inv := fun α => Subtype.ext (ϕ.toLinearEquiv.symm_apply_apply α.1)
        right_inv := fun β => Subtype.ext (ϕ.toLinearEquiv.apply_symm_apply β.1) }
    have hord₂' : R₂.orderedCartanMatrix hΔ₂' (ord₁.trans eϕ) = (R₁.dynkinType h₁).cartanMatrix := by
      rw [← hord₁]
      ext i j
      apply Int.cast_injective (α := ℝ)
      rw [R₂.orderedCartanMatrix_cast, R₁.orderedCartanMatrix_cast]
      exact ϕ.map_cartanBracket (ord₁ j).1 (hΔ₁.1 (ord₁ j).2) (ord₁ i).1 (hΔ₁.1 (ord₁ i).2)
    exact ((R₂.dynkinType_eq_iff h₂ hΔ₂' (R₁.dynkinType_valid h₁)).mpr ⟨ord₁.trans eϕ, hord₂'⟩).symm
  · intro heq
    obtain ⟨ord₁, hord₁⟩ := R₁.dynkinType_spec h₁ hΔ₁
    have hspec₂ := R₂.dynkinType_spec h₂ hΔ₂
    rw [← heq] at hspec₂
    obtain ⟨ord₂, hord₂⟩ := hspec₂
    obtain ⟨ϕ, _, _⟩ := proposition_11_1 R₁ R₂ hΔ₁ hΔ₂ ord₁ ord₂ (hord₁.trans hord₂.symm)
    exact ⟨ϕ⟩

end Sec11_4

end HumphreysRootSystem

/-! ## §11 Exercises (p. 63) -/

section Exercises11

open Matrix

/-! ### Exercise 11.1 (p. 63): Verification of Table 1 Cartan matrices -/

/-- **Exercise 11.1** (Humphreys §11, p. 63):
Verification of all 9 families/types of Cartan matrices in Table 1 (p. 59) against the Dynkin
diagrams (p. 58): diagonal `2`, nonpositive off-diagonal entries, exact entry formulas for
`A_ℓ, B_ℓ, C_ℓ, D_ℓ`, and exact explicit matrices for `E₆, E₇, E₈, F₄, G₂`. -/
theorem exercise_11_1 :
    (∀ (t : TauCeti.DynkinType) (i : Fin t.rank), t.cartanMatrix i i = 2) ∧
    (∀ (t : TauCeti.DynkinType) (i j : Fin t.rank), i ≠ j → t.cartanMatrix i j ≤ 0) ∧
    (∀ (ℓ : ℕ) (i j : Fin ℓ),
      (TauCeti.DynkinType.A ℓ).cartanMatrix i j =
        if i = j then 2 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0) ∧
    (∀ (ℓ : ℕ) (i j : Fin ℓ),
      (TauCeti.DynkinType.B ℓ).cartanMatrix i j =
        if i = j then 2
        else if i.1 + 1 = j.1 then (if j.1 = ℓ - 1 then -2 else -1)
        else if j.1 + 1 = i.1 then -1 else 0) ∧
    (∀ (ℓ : ℕ) (i j : Fin ℓ),
      (TauCeti.DynkinType.C ℓ).cartanMatrix i j =
        (TauCeti.DynkinType.B ℓ).cartanMatrix j i) ∧
    (TauCeti.DynkinType.E6.cartanMatrix =
      !![ 2,  0, -1,  0,  0,  0;
          0,  2,  0, -1,  0,  0;
         -1,  0,  2, -1,  0,  0;
          0, -1, -1,  2, -1,  0;
          0,  0,  0, -1,  2, -1;
          0,  0,  0,  0, -1,  2]) ∧
    (TauCeti.DynkinType.E7.cartanMatrix =
      !![ 2,  0, -1,  0,  0,  0,  0;
          0,  2,  0, -1,  0,  0,  0;
         -1,  0,  2, -1,  0,  0,  0;
          0, -1, -1,  2, -1,  0,  0;
          0,  0,  0, -1,  2, -1,  0;
          0,  0,  0,  0, -1,  2, -1;
          0,  0,  0,  0,  0, -1,  2]) ∧
    (TauCeti.DynkinType.E8.cartanMatrix =
      !![ 2,  0, -1,  0,  0,  0,  0,  0;
          0,  2,  0, -1,  0,  0,  0,  0;
         -1,  0,  2, -1,  0,  0,  0,  0;
          0, -1, -1,  2, -1,  0,  0,  0;
          0,  0,  0, -1,  2, -1,  0,  0;
          0,  0,  0,  0, -1,  2, -1,  0;
          0,  0,  0,  0,  0, -1,  2, -1;
          0,  0,  0,  0,  0,  0, -1,  2]) ∧
    (TauCeti.DynkinType.F4.cartanMatrix =
      !![ 2, -1,  0,  0;
         -1,  2, -2,  0;
          0, -1,  2, -1;
          0,  0, -1,  2]) ∧
    (TauCeti.DynkinType.G2.cartanMatrix = !![2, -1; -3, 2]) := by
  refine ⟨fun t i => t.cartanMatrix_apply_same i,
    fun t i j hij => t.cartanMatrix_apply_le_zero_of_ne hij,
    fun ℓ i j => rfl,
    fun ℓ i j => rfl,
    fun ℓ i j => ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · simp only [TauCeti.DynkinType.cartanMatrix_C, TauCeti.DynkinType.cartanMatrix_B,
      CartanMatrix.C, CartanMatrix.B, Matrix.of_apply]
    split_ifs <;> omega
  · rw [TauCeti.DynkinType.cartanMatrix_E6]; exact CartanMatrix.E_six_eq
  · rw [TauCeti.DynkinType.cartanMatrix_E7]; exact CartanMatrix.E_seven_eq
  · rw [TauCeti.DynkinType.cartanMatrix_E8]; exact CartanMatrix.E_eight_eq
  · rw [TauCeti.DynkinType.cartanMatrix_F4]; rfl
  · rw [TauCeti.DynkinType.cartanMatrix_G2]
    ext i j; fin_cases i <;> fin_cases j <;> rfl

/-! ### Exercise 11.2 (p. 63): Determinants of Cartan matrices -/

/-- Unified Laplace expansion along row 0 for any `(n+2) × (n+2)` matrix whose top-left `2 × 2`
corner has `M 0 0 = 2`, `M 0 1 = -1`, `M 1 0 = -1` and all other entries in row 0 and col 0 are `0`:
`det M = 2 * det (M.submatrix Fin.succ Fin.succ) - det (M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ))`. -/
lemma det_prependPath {n : ℕ} (M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ)
    (h00 : M 0 0 = 2)
    (h01 : M 0 ⟨1, by omega⟩ = -1)
    (h10 : M ⟨1, by omega⟩ 0 = -1)
    (hrow0 : ∀ j : Fin (n + 2), 2 ≤ j.1 → M 0 j = 0)
    (hcol0 : ∀ i : Fin (n + 2), 2 ≤ i.1 → M i 0 = 0) :
    M.det = 2 * (M.submatrix Fin.succ Fin.succ).det -
      (M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have htail : ∑ j : Fin n, (-1 : ℤ) ^ (j.succ.succ : ℕ) * M 0 j.succ.succ *
      (M.submatrix Fin.succ (Fin.succAbove j.succ.succ)).det = 0 :=
    Finset.sum_eq_zero fun j _ => by
      rw [hrow0 j.succ.succ (by simp), mul_zero, zero_mul]
  rw [htail, add_zero]
  have h1 : (-1 : ℤ) ^ (0 : ℕ) * M 0 0 * (M.submatrix Fin.succ (Fin.succAbove 0)).det =
      2 * (M.submatrix Fin.succ Fin.succ).det := by
    simp [h00, Fin.succAbove_zero]
  -- For column `1 = (0 : Fin (n+1)).succ`, expand the `(n+1) × (n+1)` minor along column `0`!
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := M.submatrix Fin.succ (Fin.succAbove (0 : Fin (n + 1)).succ)
  have hBdet : B.det = -(M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hBtail : ∑ i : Fin n, (-1 : ℤ) ^ (i.succ : ℕ) * B i.succ 0 *
        (B.submatrix (Fin.succAbove i.succ) Fin.succ).det = 0 :=
      Finset.sum_eq_zero fun i _ => by
        have h0' : B i.succ 0 = 0 := by
          simp only [B, Matrix.submatrix_apply]
          have hsa : Fin.succAbove ((0 : Fin (n + 1)).succ) 0 = 0 := by
            apply Fin.ext; simp [Fin.succAbove]
          rw [hsa]
          exact hcol0 i.succ.succ (by simp)
        rw [h0', mul_zero, zero_mul]
    rw [hBtail, add_zero]
    have hB00 : B 0 0 = -1 := by
      simp only [B, Matrix.submatrix_apply]
      have hsa : Fin.succAbove ((0 : Fin (n + 1)).succ) 0 = 0 := by
        apply Fin.ext; simp [Fin.succAbove]
      rw [hsa]
      exact h10
    have hBsub : B.submatrix (Fin.succAbove 0) Fin.succ =
        M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ) := by
      have hsa_succ : ∀ j : Fin n, Fin.succAbove ((0 : Fin (n + 1)).succ) j.succ = j.succ.succ :=
        fun j => Fin.ext (by simp [Fin.succAbove])
      ext i j
      simp [B, Matrix.submatrix_apply, Fin.succAbove_zero, hsa_succ]
    rw [hB00, hBsub]
    simp
  have h2 : (-1 : ℤ) ^ ((0 : Fin (n + 1)).succ : ℕ) * M 0 (0 : Fin (n + 1)).succ * B.det =
      -(M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det := by
    have h01' : M 0 (0 : Fin (n + 1)).succ = -1 := h01
    rw [h01', hBdet]
    simp
  change (-1 : ℤ) ^ (0 : ℕ) * M 0 0 * (M.submatrix Fin.succ (Fin.succAbove 0)).det +
    (-1 : ℤ) ^ ((0 : Fin (n + 1)).succ : ℕ) * M 0 (0 : Fin (n + 1)).succ * B.det = _
  rw [h1, h2]
  ring

lemma det_cartanMatrix_A : ∀ ℓ : ℕ, (CartanMatrix.A ℓ).det = (ℓ : ℤ) + 1 := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 => decide
    | m + 2 =>
      have hsub1 : (CartanMatrix.A (m + 2)).submatrix Fin.succ Fin.succ = CartanMatrix.A (m + 1) := by
        ext i j
        simp only [Matrix.submatrix_apply, CartanMatrix.A, Matrix.of_apply, Fin.ext_iff, Fin.val_succ]
        split_ifs <;> omega
      have hsub2 : (CartanMatrix.A (m + 2)).submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ) =
          CartanMatrix.A m := by
        ext i j
        simp only [Matrix.submatrix_apply, Function.comp_apply, CartanMatrix.A,
          Matrix.of_apply, Fin.ext_iff, Fin.val_succ]
        split_ifs <;> omega
      rw [det_prependPath (CartanMatrix.A (m + 2)) (by simp [CartanMatrix.A])
        (by simp [CartanMatrix.A])
        (by simp [CartanMatrix.A])
        (fun j hj => by simp [CartanMatrix.A]; split_ifs <;> (try simp only [Fin.ext_iff, Fin.val_zero] at *) <;> omega)
        (fun i hi => by simp [CartanMatrix.A]; split_ifs <;> (try simp only [Fin.ext_iff, Fin.val_zero] at *) <;> omega),
        hsub1, hsub2, ih (m + 1) (by omega), ih m (by omega)]
      push_cast; ring

lemma det_cartanMatrix_B : ∀ ℓ : ℕ, 2 ≤ ℓ → (CartanMatrix.B ℓ).det = 2 := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    match k with
    | 0 | 1 => omega
    | 2 => decide
    | 3 => decide
    | m + 4 =>
      have hsub1 : (CartanMatrix.B (m + 4)).submatrix Fin.succ Fin.succ = CartanMatrix.B (m + 3) := by
        ext i j
        simp only [Matrix.submatrix_apply, CartanMatrix.B, Matrix.of_apply, Fin.ext_iff, Fin.val_succ]
        split_ifs <;> omega
      have hsub2 : (CartanMatrix.B (m + 4)).submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ) =
          CartanMatrix.B (m + 2) := by
        ext i j
        simp only [Matrix.submatrix_apply, Function.comp_apply, CartanMatrix.B,
          Matrix.of_apply, Fin.ext_iff, Fin.val_succ]
        split_ifs <;> omega
      rw [det_prependPath (CartanMatrix.B (m + 4))
        (by simp [CartanMatrix.B])
        (by simp [CartanMatrix.B])
        (by simp [CartanMatrix.B])
        (fun j hj => by simp [CartanMatrix.B]; split_ifs <;> (try simp only [Fin.ext_iff, Fin.val_zero] at *) <;> omega)
        (fun i hi => by simp [CartanMatrix.B]; split_ifs <;> (try simp only [Fin.ext_iff, Fin.val_zero] at *) <;> omega),
        hsub1, hsub2, ih (m + 3) (by omega) (by omega), ih (m + 2) (by omega) (by omega)]
      norm_num

lemma det_cartanMatrix_C (ℓ : ℕ) (hℓ : 2 ≤ ℓ) : (CartanMatrix.C ℓ).det = 2 := by
  have htr : CartanMatrix.C ℓ = (CartanMatrix.B ℓ)ᵀ := by
    ext i j; simp only [CartanMatrix.C, CartanMatrix.B, Matrix.transpose_apply, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> omega
  rw [htr, Matrix.det_transpose]
  exact det_cartanMatrix_B ℓ hℓ

lemma det_cartanMatrix_D : ∀ ℓ : ℕ, 3 ≤ ℓ → (CartanMatrix.D ℓ).det = 4 := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    match k with
    | 0 | 1 | 2 => omega
    | 3 => decide
    | 4 => decide
    | m + 5 =>
      have hsub1 : (CartanMatrix.D (m + 5)).submatrix Fin.succ Fin.succ = CartanMatrix.D (m + 4) := by
        ext i j
        simp only [Matrix.submatrix_apply, CartanMatrix.D, Matrix.of_apply, Fin.ext_iff, Fin.val_succ]
        split_ifs <;> omega
      have hsub2 : (CartanMatrix.D (m + 5)).submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ) =
          CartanMatrix.D (m + 3) := by
        ext i j
        simp only [Matrix.submatrix_apply, Function.comp_apply, CartanMatrix.D,
          Matrix.of_apply, Fin.ext_iff, Fin.val_succ]
        split_ifs <;> omega
      rw [det_prependPath (CartanMatrix.D (m + 5))
        (by simp [CartanMatrix.D])
        (by simp [CartanMatrix.D])
        (by simp [CartanMatrix.D])
        (fun j hj => by simp [CartanMatrix.D]; split_ifs <;> (try simp only [Fin.ext_iff, Fin.val_zero] at *) <;> omega)
        (fun i hi => by simp [CartanMatrix.D]; split_ifs <;> (try simp only [Fin.ext_iff, Fin.val_zero] at *) <;> omega),
        hsub1, hsub2, ih (m + 4) (by omega) (by omega), ih (m + 3) (by omega) (by omega)]
      norm_num

/-- **Exercise 11.2** (Humphreys §11, p. 63):
The determinants of all 9 Table 1 Cartan matrices are:
`A_ℓ: ℓ + 1`, `B_ℓ: 2`, `C_ℓ: 2`, `D_ℓ: 4`, `E₆: 3`, `E₇: 2`, `E₈: 1`, `F₄: 1`, `G₂: 1`. -/
theorem exercise_11_2 :
    (∀ ℓ : ℕ, 1 ≤ ℓ → (TauCeti.DynkinType.A ℓ).cartanMatrix.det = (ℓ : ℤ) + 1) ∧
    (∀ ℓ : ℕ, 2 ≤ ℓ → (TauCeti.DynkinType.B ℓ).cartanMatrix.det = 2) ∧
    (∀ ℓ : ℕ, 3 ≤ ℓ → (TauCeti.DynkinType.C ℓ).cartanMatrix.det = 2) ∧
    (∀ ℓ : ℕ, 4 ≤ ℓ → (TauCeti.DynkinType.D ℓ).cartanMatrix.det = 4) ∧
    (TauCeti.DynkinType.E6.cartanMatrix.det = 3) ∧
    (TauCeti.DynkinType.E7.cartanMatrix.det = 2) ∧
    (TauCeti.DynkinType.E8.cartanMatrix.det = 1) ∧
    (TauCeti.DynkinType.F4.cartanMatrix.det = 1) ∧
    (TauCeti.DynkinType.G2.cartanMatrix.det = 1) := by
  refine ⟨fun ℓ _ => det_cartanMatrix_A ℓ,
    fun ℓ hℓ => det_cartanMatrix_B ℓ hℓ,
    fun ℓ hℓ => det_cartanMatrix_C ℓ (by omega),
    fun ℓ hℓ => det_cartanMatrix_D ℓ (by omega),
    CartanMatrix.E₆_det, CartanMatrix.E₇_det, CartanMatrix.E₈_det, CartanMatrix.F₄_det, ?_⟩
  change CartanMatrix.G₂ᵀ.det = 1
  rw [Matrix.det_transpose]
  exact CartanMatrix.G₂_det

/-! ### Exercise 11.3 (p. 63): Root-string enumeration of `G₂` and `C₃` -/

/-- Explicit Euclidean helper vector `(a, b, c)` in `ℝ³` for `C₃` (Exercise 11.3, p. 63). -/
def vec3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![a, b, c]

@[simp] lemma vec3_apply_0 (a b c : ℝ) : vec3 a b c 0 = a := rfl
@[simp] lemma vec3_apply_1 (a b c : ℝ) : vec3 a b c 1 = b := rfl
@[simp] lemma vec3_apply_2 (a b c : ℝ) : vec3 a b c 2 = c := rfl

lemma vec3_ext {x y : EuclideanSpace ℝ (Fin 3)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> assumption

lemma inner_vec3 (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    ⟪vec3 a₁ b₁ c₁, vec3 a₂ b₂ c₂⟫ = a₁ * a₂ + b₁ * b₂ + c₁ * c₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [vec3, dotProduct, Fin.sum_univ_three]
  ring

/-- The 18 integer coordinate triples of `C₃` in `ℝ³`: `±2ε_i` (6 long) and `±ε_i ± ε_j` (12 short). -/
def c3Coords : Finset (ℤ × ℤ × ℤ) :=
  {(2, 0, 0), (-2, 0, 0), (0, 2, 0), (0, -2, 0), (0, 0, 2), (0, 0, -2),
   (1, 1, 0), (-1, -1, 0), (1, -1, 0), (-1, 1, 0),
   (1, 0, 1), (-1, 0, -1), (1, 0, -1), (-1, 0, 1),
   (0, 1, 1), (0, -1, -1), (0, 1, -1), (0, -1, 1)}

/-- Explicit root system of type `C₃` in `ℝ³` (18 roots, Cartan matrix `!![2, -1, 0; -1, 2, -1; 0, -2, 2]`). -/
def rootSystemC3 : HumphreysRootSystem (EuclideanSpace ℝ (Fin 3)) where
  Φ := (fun p : ℤ × ℤ × ℤ => vec3 (p.1 : ℝ) (p.2.1 : ℝ) (p.2.2 : ℝ)) '' (c3Coords : Set (ℤ × ℤ × ℤ))
  finite := c3Coords.finite_toSet.image _
  span_eq_top := by
    rw [eq_top_iff]
    intro x _
    let S : Set (EuclideanSpace ℝ (Fin 3)) :=
      (fun p : ℤ × ℤ × ℤ => vec3 (p.1 : ℝ) (p.2.1 : ℝ) (p.2.2 : ℝ)) '' (c3Coords : Set (ℤ × ℤ × ℤ))
    change x ∈ Submodule.span ℝ S
    have h0 : vec3 2 0 0 ∈ Submodule.span ℝ S := Submodule.subset_span ⟨(2, 0, 0), by decide, by simp [vec3]⟩
    have h1 : vec3 0 2 0 ∈ Submodule.span ℝ S := Submodule.subset_span ⟨(0, 2, 0), by decide, by simp [vec3]⟩
    have h2 : vec3 0 0 2 ∈ Submodule.span ℝ S := Submodule.subset_span ⟨(0, 0, 2), by decide, by simp [vec3]⟩
    have hx : x = (x 0 / 2) • vec3 2 0 0 + (x 1 / 2) • vec3 0 2 0 + (x 2 / 2) • vec3 0 0 2 := by
      apply vec3_ext <;> simp [vec3_apply_0, vec3_apply_1, vec3_apply_2]
    rw [hx]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ h0)
      (Submodule.smul_mem _ _ h1)) (Submodule.smul_mem _ _ h2)
  zero_notMem := by
    rintro ⟨p, hp, h0⟩
    have h0' : (p.1 : ℝ) = 0 ∧ (p.2.1 : ℝ) = 0 ∧ (p.2.2 : ℝ) = 0 :=
      ⟨congrArg (fun v => v 0) h0, congrArg (fun v => v 1) h0, congrArg (fun v => v 2) h0⟩
    have hp0 : p = (0, 0, 0) := by
      rcases p with ⟨a, b, c⟩
      exact Prod.ext (Int.cast_injective h0'.1) (Prod.ext (Int.cast_injective h0'.2.1) (Int.cast_injective h0'.2.2))
    rw [hp0] at hp
    exact absurd hp (by decide)
  reduced := by
    rintro _ ⟨p, hp, rfl⟩ c ⟨q, hq, hcq⟩
    have h0 : (q.1 : ℝ) = c * (p.1 : ℝ) := congrArg (fun v => v 0) hcq
    have h1 : (q.2.1 : ℝ) = c * (p.2.1 : ℝ) := congrArg (fun v => v 1) hcq
    have h2 : (q.2.2 : ℝ) = c * (p.2.2 : ℝ) := congrArg (fun v => v 2) hcq
    have hcross : p.1 * q.2.1 = p.2.1 * q.1 ∧ p.1 * q.2.2 = p.2.2 * q.1 ∧
        p.2.1 * q.2.2 = p.2.2 * q.2.1 := by
      refine ⟨Int.cast_injective (α := ℝ) (by push_cast; rw [h1, h0]; ring),
        Int.cast_injective (α := ℝ) (by push_cast; rw [h2, h0]; ring),
        Int.cast_injective (α := ℝ) (by push_cast; rw [h2, h1]; ring)⟩
    have hcol : ∀ a ∈ c3Coords, ∀ b ∈ c3Coords,
        a.1 * b.2.1 = a.2.1 * b.1 ∧ a.1 * b.2.2 = a.2.2 * b.1 ∧ a.2.1 * b.2.2 = a.2.2 * b.2.1 →
        b = a ∨ b = (-a.1, -a.2.1, -a.2.2) := by decide
    have hne0 : ∀ a ∈ c3Coords, a.1 * a.1 + a.2.1 * a.2.1 + a.2.2 * a.2.2 ≠ 0 := by decide
    have hsqR : ((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2) ≠ 0 := by
      have := hne0 p hp
      have hcast : ((p.1 * p.1 + p.2.1 * p.2.1 + p.2.2 * p.2.2 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr this
      push_cast at hcast
      convert hcast using 1; ring
    rcases hcol p hp q hq hcross with hpq | hneg
    · left
      rw [hpq] at h0 h1 h2
      have hlin : (c - 1) * ((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2) = 0 := by
        have hcalc : (c - 1) * ((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2) =
            (c * (p.1 : ℝ) - (p.1 : ℝ)) * (p.1 : ℝ) + (c * (p.2.1 : ℝ) - (p.2.1 : ℝ)) * (p.2.1 : ℝ) +
            (c * (p.2.2 : ℝ) - (p.2.2 : ℝ)) * (p.2.2 : ℝ) := by ring
        rw [hcalc, ← h0, ← h1, ← h2]; ring
      linarith [(mul_eq_zero.mp hlin).resolve_right hsqR]
    · right
      rw [hneg] at h0 h1 h2; dsimp only at h0 h1 h2; push_cast at h0 h1 h2
      have hlin : (c + 1) * ((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2) = 0 := by
        have hcalc : (c + 1) * ((p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2) =
            (c * (p.1 : ℝ) + (p.1 : ℝ)) * (p.1 : ℝ) + (c * (p.2.1 : ℝ) + (p.2.1 : ℝ)) * (p.2.1 : ℝ) +
            (c * (p.2.2 : ℝ) + (p.2.2 : ℝ)) * (p.2.2 : ℝ) := by ring
        rw [hcalc, ← h0, ← h1, ← h2]; ring
      linarith [(mul_eq_zero.mp hlin).resolve_right hsqR]
  reflection_mapsTo := by
    have hdvd : ∀ a ∈ c3Coords, ∀ b ∈ c3Coords,
        (a.1 * a.1 + a.2.1 * a.2.1 + a.2.2 * a.2.2) ∣
          2 * (b.1 * a.1 + b.2.1 * a.2.1 + b.2.2 * a.2.2) := by decide
    have hrefl : ∀ a ∈ c3Coords, ∀ b ∈ c3Coords,
        let k := (2 * (b.1 * a.1 + b.2.1 * a.2.1 + b.2.2 * a.2.2)) /
          (a.1 * a.1 + a.2.1 * a.2.1 + a.2.2 * a.2.2)
        (b.1 - k * a.1, b.2.1 - k * a.2.1, b.2.2 - k * a.2.2) ∈ c3Coords := by decide
    have h0 : ∀ a ∈ c3Coords, a.1 * a.1 + a.2.1 * a.2.1 + a.2.2 * a.2.2 ≠ 0 := by decide
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    let k : ℤ := (2 * (q.1 * p.1 + q.2.1 * p.2.1 + q.2.2 * p.2.2)) /
      (p.1 * p.1 + p.2.1 * p.2.1 + p.2.2 * p.2.2)
    have hposR : ((p.1 * p.1 + p.2.1 * p.2.1 + p.2.2 * p.2.2 : ℤ) : ℝ) ≠ 0 :=
      Int.cast_ne_zero.mpr (h0 p hp)
    have hkmul : (k : ℝ) * ((p.1 * p.1 + p.2.1 * p.2.1 + p.2.2 * p.2.2 : ℤ) : ℝ) =
        2 * ((q.1 * p.1 + q.2.1 * p.2.1 + q.2.2 * p.2.2 : ℤ) : ℝ) := by
      exact_mod_cast Int.ediv_mul_cancel (hdvd p hp q hq)
    have hk_eq : cartanBracket (vec3 (q.1 : ℝ) (q.2.1 : ℝ) (q.2.2 : ℝ))
        (vec3 (p.1 : ℝ) (p.2.1 : ℝ) (p.2.2 : ℝ)) = (k : ℝ) := by
      rw [cartanBracket, inner_vec3, inner_vec3]
      push_cast at hkmul hposR
      rw [div_eq_iff hposR]; linarith
    refine ⟨(q.1 - k * p.1, q.2.1 - k * p.2.1, q.2.2 - k * p.2.2), hrefl p hp q hq, ?_⟩
    rw [reflection_apply, hk_eq]
    apply vec3_ext <;> simp [vec3_apply_0, vec3_apply_1, vec3_apply_2] <;> push_cast <;> ring
  pairing_int := by
    have hdvd : ∀ a ∈ c3Coords, ∀ b ∈ c3Coords,
        (a.1 * a.1 + a.2.1 * a.2.1 + a.2.2 * a.2.2) ∣
          2 * (b.1 * a.1 + b.2.1 * a.2.1 + b.2.2 * a.2.2) := by decide
    have h0 : ∀ a ∈ c3Coords, a.1 * a.1 + a.2.1 * a.2.1 + a.2.2 * a.2.2 ≠ 0 := by decide
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    let k : ℤ := (2 * (q.1 * p.1 + q.2.1 * p.2.1 + q.2.2 * p.2.2)) /
      (p.1 * p.1 + p.2.1 * p.2.1 + p.2.2 * p.2.2)
    refine ⟨k, ?_⟩
    have hposR : ((p.1 * p.1 + p.2.1 * p.2.1 + p.2.2 * p.2.2 : ℤ) : ℝ) ≠ 0 :=
      Int.cast_ne_zero.mpr (h0 p hp)
    have hkmul : (k : ℝ) * ((p.1 * p.1 + p.2.1 * p.2.1 + p.2.2 * p.2.2 : ℤ) : ℝ) =
        2 * ((q.1 * p.1 + q.2.1 * p.2.1 + q.2.2 * p.2.2 : ℤ) : ℝ) := by
      exact_mod_cast Int.ediv_mul_cancel (hdvd p hp q hq)
    rw [cartanBracket, inner_vec3, inner_vec3]
    push_cast at hkmul hposR
    rw [div_eq_iff hposR]; linarith

/-- **Exercise 11.3** (Humphreys §11, p. 63):
Explicit positive-root and full-root enumeration (following the §11.1 root-string algorithm) for:
1. `G₂` (6 positive roots, 12 roots total: `α₁, α₂, α₁+α₂, 2α₁+α₂, 3α₁+α₂, 3α₁+2α₂`);
2. `C₃` with Cartan matrix `!![2, -1, 0; -1, 2, -1; 0, -2, 2]` (9 positive roots, 18 roots total:
   `α₁, α₂, α₃`, `α₁+α₂, α₂+α₃`, `α₁+α₂+α₃, 2α₂+α₃`, `α₁+2α₂+α₃`, `2α₁+2α₂+α₃`). -/
theorem exercise_11_3 :
    (let α₁ := g2Vec 2 0
     let α₂ := g2Vec (-3) 1
     let Δ : Set (EuclideanSpace ℝ (Fin 2)) := {α₁, α₂}
     rootSystemG2.IsBase Δ ∧
     rootSystemG2.posRoots Δ =
       {α₁, α₂, α₁ + α₂, (2 : ℝ) • α₁ + α₂, (3 : ℝ) • α₁ + α₂, (3 : ℝ) • α₁ + (2 : ℝ) • α₂} ∧
     rootSystemG2.Φ.ncard = 12) ∧
    (let β₁ := vec3 1 (-1) 0
     let β₂ := vec3 0 1 (-1)
     let β₃ := vec3 0 0 2
     let Δ₃ : Set (EuclideanSpace ℝ (Fin 3)) := {β₁, β₂, β₃}
     ∃ (hΔ₃ : rootSystemC3.IsBase Δ₃) (ord : Fin 3 ≃ Δ₃),
       rootSystemC3.orderedCartanMatrix hΔ₃ ord = !![2, -1, 0; -1, 2, -1; 0, -2, 2] ∧
       rootSystemC3.posRoots Δ₃ =
         {β₁, β₂, β₃, β₁ + β₂, β₂ + β₃, β₁ + β₂ + β₃, (2 : ℝ) • β₂ + β₃,
          β₁ + (2 : ℝ) • β₂ + β₃, (2 : ℝ) • β₁ + (2 : ℝ) • β₂ + β₃} ∧
       rootSystemC3.Φ.ncard = 18) := by
  constructor
  · dsimp only
    obtain ⟨hΔ, hpos, _⟩ := HumphreysRootSystem.exercise_10_4
    refine ⟨hΔ, hpos, ?_⟩
    have hinj : Function.Injective (fun p : ℤ × ℤ => g2Vec p.1 p.2) := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      rcases g2Vec_eq_iff.mp h with ⟨rfl, rfl⟩; rfl
    change ((fun p : ℤ × ℤ => g2Vec p.1 p.2) '' (g2Coords : Set (ℤ × ℤ))).ncard = 12
    rw [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
    decide
  · dsimp only
    set β₁ := vec3 1 (-1) 0
    set β₂ := vec3 0 1 (-1)
    set β₃ := vec3 0 0 2
    set Δ₃ : Set (EuclideanSpace ℝ (Fin 3)) := {β₁, β₂, β₃}
    have hβ₁Φ : β₁ ∈ rootSystemC3.Φ := ⟨(1, -1, 0), by decide, by simp [β₁, vec3]⟩
    have hβ₂Φ : β₂ ∈ rootSystemC3.Φ := ⟨(0, 1, -1), by decide, by simp [β₂, vec3]⟩
    have hβ₃Φ : β₃ ∈ rootSystemC3.Φ := ⟨(0, 0, 2), by decide, by simp [β₃, vec3]⟩
    have hspan : Submodule.span ℝ Δ₃ = ⊤ := by
      rw [eq_top_iff]; intro x _
      have hm1 : β₁ ∈ Submodule.span ℝ Δ₃ := Submodule.subset_span (Set.mem_insert _ _)
      have hm2 : β₂ ∈ Submodule.span ℝ Δ₃ := Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      have hm3 : β₃ ∈ Submodule.span ℝ Δ₃ :=
        Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      have hx : x = x 0 • β₁ + (x 0 + x 1) • β₂ + ((x 0 + x 1 + x 2) / 2) • β₃ := by
        apply vec3_ext <;> simp [β₁, β₂, β₃, vec3_apply_0, vec3_apply_1, vec3_apply_2] <;> ring
      rw [hx]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hm1)
        (Submodule.smul_mem _ _ hm2)) (Submodule.smul_mem _ _ hm3)
    have hne12 : β₁ ≠ β₂ := by intro h; have := congrArg (fun v => v 0) h; simp [β₁, β₂] at this
    have hne13 : β₁ ≠ β₃ := by intro h; have := congrArg (fun v => v 0) h; simp [β₁, β₃] at this
    have hne23 : β₂ ≠ β₃ := by intro h; have := congrArg (fun v => v 1) h; simp [β₂, β₃] at this
    have hli : LinearIndepOn ℝ (fun x : EuclideanSpace ℝ (Fin 3) => x) Δ₃ := by
      have hfin : Δ₃.Finite := by simp [Δ₃]
      let _ : Fintype Δ₃ := hfin.fintype
      have hcard : Δ₃.ncard = 3 := by
        rw [Set.ncard_insert_of_notMem, Set.ncard_pair hne23]
        simp [hne12, hne13]
      have hcard' : Fintype.card Δ₃ = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
        rw [← Set.Finite.card_toFinset hfin, ← Set.ncard_eq_toFinset_card _ hfin, hcard,
          finrank_euclideanSpace_fin]
      change LinearIndependent ℝ (Subtype.val : Δ₃ → _)
      have htop : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) ≤
          Submodule.span ℝ (Set.range (Subtype.val : Δ₃ → _)) := by
        rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hspan]
      exact linearIndependent_of_top_le_span_of_card_eq_finrank htop hcard'
    have hm1 : β₁ ∈ AddSubmonoid.closure Δ₃ := AddSubmonoid.subset_closure (Set.mem_insert _ _)
    have hm2 : β₂ ∈ AddSubmonoid.closure Δ₃ :=
      AddSubmonoid.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have hm3 : β₃ ∈ AddSubmonoid.closure Δ₃ :=
      AddSubmonoid.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have h12 : β₁ + β₂ = vec3 1 0 (-1) := by apply vec3_ext <;> simp [β₁, β₂]
    have h23 : β₂ + β₃ = vec3 0 1 1 := by apply vec3_ext <;> simp [β₂, β₃] <;> norm_num
    have h123 : β₁ + β₂ + β₃ = vec3 1 0 1 := by apply vec3_ext <;> simp [β₁, β₂, β₃] <;> norm_num
    have h223 : (2 : ℝ) • β₂ + β₃ = vec3 0 2 0 := by apply vec3_ext <;> simp [β₂, β₃] <;> norm_num
    have h1223 : β₁ + (2 : ℝ) • β₂ + β₃ = vec3 1 1 0 := by apply vec3_ext <;> simp [β₁, β₂, β₃] <;> norm_num
    have h21223 : (2 : ℝ) • β₁ + (2 : ℝ) • β₂ + β₃ = vec3 2 0 0 := by apply vec3_ext <;> simp [β₁, β₂, β₃] <;> norm_num
    have hm12 : vec3 1 0 (-1) ∈ AddSubmonoid.closure Δ₃ := h12 ▸ AddSubmonoid.add_mem _ hm1 hm2
    have hm23 : vec3 0 1 1 ∈ AddSubmonoid.closure Δ₃ := h23 ▸ AddSubmonoid.add_mem _ hm2 hm3
    have hm123 : vec3 1 0 1 ∈ AddSubmonoid.closure Δ₃ := h123 ▸ AddSubmonoid.add_mem _ (h12 ▸ hm12) hm3
    have hm223 : vec3 0 2 0 ∈ AddSubmonoid.closure Δ₃ := by
      have : vec3 0 2 0 = β₂ + vec3 0 1 1 := by apply vec3_ext <;> (simp [β₂]; try norm_num)
      rw [this]; exact AddSubmonoid.add_mem _ hm2 hm23
    have hm1223 : vec3 1 1 0 ∈ AddSubmonoid.closure Δ₃ := by
      have : vec3 1 1 0 = β₁ + vec3 0 2 0 := by apply vec3_ext <;> (simp [β₁]; try norm_num)
      rw [this]; exact AddSubmonoid.add_mem _ hm1 hm223
    have hm21223 : vec3 2 0 0 ∈ AddSubmonoid.closure Δ₃ := by
      have : vec3 2 0 0 = β₁ + vec3 1 1 0 := by apply vec3_ext <;> (simp [β₁]; try norm_num)
      rw [this]; exact AddSubmonoid.add_mem _ hm1 hm1223
    have hΔ₃ : rootSystemC3.IsBase Δ₃ := by
      refine ⟨?_, hli, hspan, ?_⟩
      · intro x hx
        simp only [Δ₃, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rintro _ ⟨p, hp, rfl⟩
        simp only [Finset.mem_coe, c3Coords, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · left; simpa using hm21223
        · right; convert hm21223 using 1; apply vec3_ext <;> simp [vec3]
        · left; simpa using hm223
        · right; convert hm223 using 1; apply vec3_ext <;> simp [vec3]
        · left; simpa [β₃] using hm3
        · right; convert hm3 using 1; apply vec3_ext <;> simp [β₃, vec3]
        · left; simpa using hm1223
        · right; convert hm1223 using 1; apply vec3_ext <;> simp [vec3]
        · left; simpa [β₁] using hm1
        · right; convert hm1 using 1; apply vec3_ext <;> simp [β₁, vec3]
        · left; simpa using hm123
        · right; convert hm123 using 1; apply vec3_ext <;> simp [vec3]
        · left; simpa using hm12
        · right; convert hm12 using 1; apply vec3_ext <;> simp [vec3]
        · left; simpa using hm23
        · right; convert hm23 using 1; apply vec3_ext <;> simp [vec3]
        · left; simpa [β₂] using hm2
        · right; convert hm2 using 1; apply vec3_ext <;> simp [β₂, vec3]
    let ord : Fin 3 ≃ Δ₃ :=
      open Classical in
      { toFun := fun i => match i with
          | 0 => ⟨β₁, Set.mem_insert _ _⟩
          | 1 => ⟨β₂, Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩
          | 2 => ⟨β₃, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
        invFun := fun x => if x.1 = β₁ then 0 else if x.1 = β₂ then 1 else 2
        left_inv := fun i => by fin_cases i <;> simp [hne12.symm, hne13.symm, hne23.symm]
        right_inv := fun ⟨x, hx⟩ => by
          rcases Set.mem_insert_iff.mp hx with rfl | hx'
          · simp
          · rcases Set.mem_insert_iff.mp hx' with rfl | hx''
            · simp [hne12.symm]
            · obtain rfl : x = β₃ := Set.mem_singleton_iff.mp hx''
              simp [hne13.symm, hne23.symm] }
    refine ⟨hΔ₃, ord, ?_, ?_, ?_⟩
    · ext i j
      apply Int.cast_injective (α := ℝ)
      rw [rootSystemC3.orderedCartanMatrix_cast]
      fin_cases i <;> fin_cases j <;>
        (simp only [ord, Equiv.coe_fn_mk, β₁, β₂, β₃, cartanBracket, inner_vec3, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, Fin.isValue]; norm_num)
    · have hp1 : β₁ ∈ rootSystemC3.posRoots Δ₃ := ⟨hβ₁Φ, hm1⟩
      have hp2 : β₂ ∈ rootSystemC3.posRoots Δ₃ := ⟨hβ₂Φ, hm2⟩
      have hp3 : β₃ ∈ rootSystemC3.posRoots Δ₃ := ⟨hβ₃Φ, hm3⟩
      have hp12 : β₁ + β₂ ∈ rootSystemC3.posRoots Δ₃ := ⟨⟨(1, 0, -1), by decide, by simpa [h12]⟩, h12 ▸ hm12⟩
      have hp23 : β₂ + β₃ ∈ rootSystemC3.posRoots Δ₃ := ⟨⟨(0, 1, 1), by decide, by simpa [h23]⟩, h23 ▸ hm23⟩
      have hp123 : β₁ + β₂ + β₃ ∈ rootSystemC3.posRoots Δ₃ := ⟨⟨(1, 0, 1), by decide, by simpa [h123]⟩, h123 ▸ hm123⟩
      have hp223 : (2 : ℝ) • β₂ + β₃ ∈ rootSystemC3.posRoots Δ₃ := ⟨⟨(0, 2, 0), by decide, by simpa [h223]⟩, h223 ▸ hm223⟩
      have hp1223 : β₁ + (2 : ℝ) • β₂ + β₃ ∈ rootSystemC3.posRoots Δ₃ :=
        ⟨⟨(1, 1, 0), by decide, by simpa [h1223]⟩, h1223 ▸ hm1223⟩
      have hp21223 : (2 : ℝ) • β₁ + (2 : ℝ) • β₂ + β₃ ∈ rootSystemC3.posRoots Δ₃ :=
        ⟨⟨(2, 0, 0), by decide, by simpa [h21223]⟩, h21223 ▸ hm21223⟩
      ext x
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hxcl⟩
        have hnotneg : ∀ y ∈ rootSystemC3.posRoots Δ₃,
            vec3 (p.1 : ℝ) (p.2.1 : ℝ) (p.2.2 : ℝ) ≠ -y := by
          intro y hy heq
          exact Set.disjoint_left.mp (rootSystemC3.posRoots_disjoint_negRoots hΔ₃)
            ⟨⟨p, hp, rfl⟩, hxcl⟩ ⟨⟨p, hp, rfl⟩, by dsimp only; rw [heq, neg_neg]; exact hy.2⟩
        simp only [Finset.mem_coe, c3Coords, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp [h21223]
        · exfalso; refine hnotneg _ hp21223 ?_; rw [h21223]; apply vec3_ext <;> simp [vec3]
        · simp [h223]
        · exfalso; refine hnotneg _ hp223 ?_; rw [h223]; apply vec3_ext <;> simp [vec3]
        · simp [β₃]
        · exfalso; refine hnotneg _ hp3 ?_; apply vec3_ext <;> simp [β₃, vec3]
        · simp [h1223]
        · exfalso; refine hnotneg _ hp1223 ?_; rw [h1223]; apply vec3_ext <;> simp [vec3]
        · simp [β₁]
        · exfalso; refine hnotneg _ hp1 ?_; apply vec3_ext <;> simp [β₁, vec3]
        · simp [h123]
        · exfalso; refine hnotneg _ hp123 ?_; rw [h123]; apply vec3_ext <;> simp [vec3]
        · simp [h12]
        · exfalso; refine hnotneg _ hp12 ?_; rw [h12]; apply vec3_ext <;> simp [vec3]
        · simp [h23]
        · exfalso; refine hnotneg _ hp23 ?_; rw [h23]; apply vec3_ext <;> simp [vec3]
        · simp [β₂]
        · exfalso; refine hnotneg _ hp2 ?_; apply vec3_ext <;> simp [β₂, vec3]
      · intro hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [hp1, hp2, hp3, hp12, hp23, hp123, hp223, hp1223, hp21223]
    · have hinj : Function.Injective (fun p : ℤ × ℤ × ℤ => vec3 (p.1 : ℝ) (p.2.1 : ℝ) (p.2.2 : ℝ)) := by
        rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
        exact Prod.ext (Int.cast_injective (congrArg (fun v => v 0) h))
          (Prod.ext (Int.cast_injective (congrArg (fun v => v 1) h))
            (Int.cast_injective (congrArg (fun v => v 2) h)))
      change ((fun p : ℤ × ℤ × ℤ => vec3 (p.1 : ℝ) (p.2.1 : ℝ) (p.2.2 : ℝ)) '' (c3Coords : Set _)).ncard = 18
      rw [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
      decide

/-! ### Exercise 11.4 (p. 63): Weyl group decomposes as direct product of component Weyl groups -/

/-- **Exercise 11.4** (Humphreys §11, p. 63):
The Weyl group `W(Φ)` is isomorphic to the direct product of the Weyl groups `W(Φ_c)` of its
irreducible components. -/
theorem exercise_11_4 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : HumphreysRootSystem E) {Δ : Set E} (hΔ : R.IsBase Δ) :
    Nonempty (R.weylGroup ≃*
      ∀ c : (R.coxeterGraph hΔ).ConnectedComponent, (R.componentRootSystem hΔ c).weylGroup) := by
  classical
  -- Each `E_c` is invariant under `R.weylGroup`, and restriction to `E_c` maps into `W(Φ_c)`!
  have hinv_c : ∀ (c : (R.coxeterGraph hΔ).ConnectedComponent) (g : E ≃ₗ[ℝ] E),
      g ∈ R.weylGroup → ∀ x ∈ R.componentSubspace hΔ c, g x ∈ R.componentSubspace hΔ c := by
    intro c g hg
    rw [(R.theorem_10_3 hΔ).2.2.2.1] at hg
    have hgen : ∀ α ∈ Δ, ∀ x ∈ R.componentSubspace hΔ c,
        reflectionEquiv α x ∈ R.componentSubspace hΔ c := by
      intro α hα x hx
      let c' := (R.coxeterGraph hΔ).connectedComponentMk ⟨α, hα⟩
      by_cases hcc : c' = c
      · rw [reflectionEquiv_apply, reflection_apply]
        have hαc : α ∈ R.componentSubspace hΔ c :=
          Submodule.subset_span ⟨⟨α, hα⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff c ⟨α, hα⟩).mpr hcc, rfl⟩
        exact (R.componentSubspace hΔ c).sub_mem hx ((R.componentSubspace hΔ c).smul_mem _ hαc)
      · have h0 : ⟪x, α⟫ = 0 := R.componentSubspace_orth hΔ (Ne.symm hcc) hx
          (Submodule.subset_span ⟨⟨α, hα⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff c' ⟨α, hα⟩).mpr rfl, rfl⟩)
        rw [reflectionEquiv_apply, reflection_of_mem_reflectingHyperplane (mem_reflectingHyperplane_iff.mpr h0)]
        exact hx
    induction hg using Subgroup.closure_induction with
    | mem f hf => rcases hf with ⟨α, hα, rfl⟩; exact hgen α hα
    | one => intro x hx; exact hx
    | mul a b _ _ ha hb => intro x hx; exact ha _ (hb _ hx)
    | inv a _ ha =>
      have : FiniteDimensional ℝ (R.componentSubspace hΔ c) := inferInstance
      let f : R.componentSubspace hΔ c →ₗ[ℝ] R.componentSubspace hΔ c :=
        { toFun := fun v => ⟨a v.1, ha v.1 v.2⟩
          map_add' := fun u v => Subtype.ext (map_add a u.1 v.1)
          map_smul' := fun r u => Subtype.ext (map_smul a r u.1) }
      have hsurj := LinearMap.injective_iff_surjective.mp (show Function.Injective f from
        fun u v h => Subtype.ext (a.injective (congrArg Subtype.val h)))
      intro x hx
      rcases hsurj ⟨x, hx⟩ with ⟨y, hy⟩
      have hay : a y.1 = x := congrArg Subtype.val hy
      have : a⁻¹ x = y.1 := by rw [← hay]; exact a.symm_apply_apply y.1
      rw [this]; exact y.2
  let restrictEquiv (c : (R.coxeterGraph hΔ).ConnectedComponent) (w : R.weylGroup) :
      R.componentSubspace hΔ c ≃ₗ[ℝ] R.componentSubspace hΔ c :=
    { toFun := fun v => ⟨w.1 v.1, hinv_c c w.1 w.2 v.1 v.2⟩
      invFun := fun v => ⟨w⁻¹.1 v.1, hinv_c c w⁻¹.1 w⁻¹.2 v.1 v.2⟩
      map_add' := fun u v => Subtype.ext (map_add w.1 u.1 v.1)
      map_smul' := fun r u => Subtype.ext (map_smul w.1 r u.1)
      left_inv := fun v => Subtype.ext (w.1.symm_apply_apply v.1)
      right_inv := fun v => Subtype.ext (w.1.apply_symm_apply v.1) }
  have hrestrict_one (c : (R.coxeterGraph hΔ).ConnectedComponent) : restrictEquiv c 1 = 1 :=
    LinearEquiv.ext fun _ => Subtype.ext rfl
  have hrestrict_mul (c : (R.coxeterGraph hΔ).ConnectedComponent) (w₁ w₂ : R.weylGroup) :
      restrictEquiv c (w₁ * w₂) = restrictEquiv c w₁ * restrictEquiv c w₂ :=
    LinearEquiv.ext fun _ => Subtype.ext rfl
  have hrestrict_mem : ∀ (c : (R.coxeterGraph hΔ).ConnectedComponent) (g : E ≃ₗ[ℝ] E)
      (hg : g ∈ R.weylGroup), restrictEquiv c ⟨g, hg⟩ ∈ (R.componentRootSystem hΔ c).weylGroup := by
    intro c g hg
    have hg' : g ∈ Subgroup.closure {f : E ≃ₗ[ℝ] E | ∃ α ∈ Δ, f = reflectionEquiv α} := by
      rw [← (R.theorem_10_3 hΔ).2.2.2.1]; exact hg
    induction hg' using Subgroup.closure_induction with
    | mem f hf =>
      rcases hf with ⟨α, hα, rfl⟩
      let c' := (R.coxeterGraph hΔ).connectedComponentMk ⟨α, hα⟩
      by_cases hcc : c' = c
      · have hαc : α ∈ R.componentSubspace hΔ c :=
          Submodule.subset_span ⟨⟨α, hα⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff c ⟨α, hα⟩).mpr hcc, rfl⟩
        have hαΦ : (⟨α, hαc⟩ : R.componentSubspace hΔ c) ∈ (R.componentRootSystem hΔ c).Φ :=
          ⟨hΔ.1 hα, hαc⟩
        have heq : restrictEquiv c ⟨reflectionEquiv α, R.reflectionEquiv_mem_weylGroup (hΔ.1 hα)⟩ =
            reflectionEquiv ⟨α, hαc⟩ := by
          apply LinearEquiv.ext; intro v; apply Subtype.ext
          change reflection α v.1 = (reflection (⟨α, hαc⟩ : R.componentSubspace hΔ c) v : E)
          rw [coe_reflection_subtype]
        rw [heq]
        exact (R.componentRootSystem hΔ c).reflectionEquiv_mem_weylGroup hαΦ
      · have heq : restrictEquiv c ⟨reflectionEquiv α, R.reflectionEquiv_mem_weylGroup (hΔ.1 hα)⟩ = 1 := by
          apply LinearEquiv.ext; intro v; apply Subtype.ext
          have h0 : ⟪v.1, α⟫ = 0 := R.componentSubspace_orth hΔ (Ne.symm hcc) v.2
            (Submodule.subset_span ⟨⟨α, hα⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff c' ⟨α, hα⟩).mpr rfl, rfl⟩)
          exact reflection_of_mem_reflectingHyperplane (mem_reflectingHyperplane_iff.mpr h0)
        rw [heq]; exact Subgroup.one_mem _
    | one =>
      change restrictEquiv c 1 ∈ _
      rw [hrestrict_one]; exact Subgroup.one_mem _
    | mul a b ha hb iha ihb =>
      have haW : a ∈ R.weylGroup := by rw [(R.theorem_10_3 hΔ).2.2.2.1]; exact ha
      have hbW : b ∈ R.weylGroup := by rw [(R.theorem_10_3 hΔ).2.2.2.1]; exact hb
      exact (hrestrict_mul c ⟨a, haW⟩ ⟨b, hbW⟩) ▸ Subgroup.mul_mem _ (iha haW) (ihb hbW)
    | inv a ha iha =>
      have haW : a ∈ R.weylGroup := by rw [(R.theorem_10_3 hΔ).2.2.2.1]; exact ha
      have hinv : restrictEquiv c (⟨a, haW⟩ : R.weylGroup)⁻¹ = (restrictEquiv c ⟨a, haW⟩)⁻¹ := by
        apply mul_right_cancel (b := restrictEquiv c ⟨a, haW⟩)
        rw [← hrestrict_mul, inv_mul_cancel, hrestrict_one, inv_mul_cancel]
      exact hinv ▸ Subgroup.inv_mem _ (iha haW)
  let φ : R.weylGroup →*
      ∀ c : (R.coxeterGraph hΔ).ConnectedComponent, (R.componentRootSystem hΔ c).weylGroup :=
    { toFun := fun w c => ⟨restrictEquiv c w, hrestrict_mem c w.1 w.2⟩
      map_one' := funext fun c => Subtype.ext (hrestrict_one c)
      map_mul' := fun w₁ w₂ => funext fun c => Subtype.ext (hrestrict_mul c w₁ w₂) }
  -- `φ` is injective because `span ℝ Δ = ⊤` and every `α ∈ Δ` lies in its component subspace `E_c`!
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro w hw
    apply Subtype.ext; apply LinearEquiv.toLinearMap_injective
    refine LinearMap.ext_on (s := Δ) (by rw [hΔ.2.2.1]) fun α hα => ?_
    let c := (R.coxeterGraph hΔ).connectedComponentMk ⟨α, hα⟩
    have hαc : α ∈ R.componentSubspace hΔ c :=
      Submodule.subset_span ⟨⟨α, hα⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff c ⟨α, hα⟩).mpr rfl, rfl⟩
    have hc := congrArg (fun f => (f c).1 ⟨α, hαc⟩) hw
    exact congrArg Subtype.val hc
  -- `φ` is surjective because every simple reflection of `Φ_c` lifts to the corresponding simple
  -- reflection in `R.weylGroup` (which acts trivially on all `E_{c'}` for `c' ≠ c`)!
  have hφ_surj : Function.Surjective φ := by
    -- Show each coordinate factor `Pi.mulSingle c w_c` is in `φ.range`, then take the finite product!
    have hsingle : ∀ (c : (R.coxeterGraph hΔ).ConnectedComponent)
        (g : R.componentSubspace hΔ c ≃ₗ[ℝ] R.componentSubspace hΔ c)
        (hg : g ∈ (R.componentRootSystem hΔ c).weylGroup),
        Pi.mulSingle c (⟨g, hg⟩ : (R.componentRootSystem hΔ c).weylGroup) ∈ φ.range := by
      intro c g hg
      induction hg using Subgroup.closure_induction with
      | mem f hf =>
        rcases hf with ⟨v, hv, rfl⟩
        refine ⟨⟨reflectionEquiv v.1, R.reflectionEquiv_mem_weylGroup hv.1⟩, ?_⟩
        funext c'
        by_cases hcc : c' = c
        · subst hcc
          simp only [Pi.mulSingle_eq_same]
          apply Subtype.ext; apply LinearEquiv.ext; intro u; apply Subtype.ext
          change reflection v.1 u.1 = (reflection v u : E)
          rw [coe_reflection_subtype]
        · simp only [Pi.mulSingle_eq_of_ne hcc]
          apply Subtype.ext; apply LinearEquiv.ext; intro u; apply Subtype.ext
          have h0 : ⟪u.1, v.1⟫ = 0 := R.componentSubspace_orth hΔ hcc u.2 v.2
          exact reflection_of_mem_reflectingHyperplane (mem_reflectingHyperplane_iff.mpr h0)
      | one =>
        change Pi.mulSingle (M := fun c => (R.componentRootSystem hΔ c).weylGroup) c 1 ∈ φ.range
        rw [Pi.mulSingle_one]
        exact Subgroup.one_mem _
      | mul a b ha hb iha ihb =>
        change Pi.mulSingle (M := fun c => (R.componentRootSystem hΔ c).weylGroup) c
          (⟨a, ha⟩ * ⟨b, hb⟩) ∈ φ.range
        rw [Pi.mulSingle_mul]
        exact Subgroup.mul_mem _ iha ihb
      | inv a ha iha =>
        change Pi.mulSingle (M := fun c => (R.componentRootSystem hΔ c).weylGroup) c
          (⟨a, ha⟩⁻¹) ∈ φ.range
        rw [Pi.mulSingle_inv]
        exact Subgroup.inv_mem _ iha
    -- Since `Δ` is finite, `(R.coxeterGraph hΔ).ConnectedComponent` is finite!
    have : Finite Δ := hΔ.finite.to_subtype
    have : Finite (R.coxeterGraph hΔ).ConnectedComponent :=
      Finite.of_surjective (R.coxeterGraph hΔ).connectedComponentMk Quot.exists_rep
    let _ : Fintype (R.coxeterGraph hΔ).ConnectedComponent := Fintype.ofFinite _
    intro f
    -- `f = ∏ c, Pi.mulSingle c (f c)` (commuting factors on disjoint coordinates!)
    have hprod : ∀ s : Finset (R.coxeterGraph hΔ).ConnectedComponent,
        (fun c => if c ∈ s then f c else 1) ∈ φ.range := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have : (fun c => if c ∈ (∅ : Finset _) then f c else 1) = 1 := by ext c; simp
        rw [this]; exact Subgroup.one_mem _
      | @insert c s hc ih =>
        have heq : (fun c' => if c' ∈ insert c s then f c' else 1) =
            Pi.mulSingle c (f c) * (fun c' => if c' ∈ s then f c' else 1) := by
          funext c'
          by_cases h : c' = c
          · subst h; simp [hc]
          · simp [h]
        rw [heq]
        exact Subgroup.mul_mem _ (hsingle c (f c).1 (f c).2) ih
    have hmem := hprod Finset.univ
    have hfun : (fun c => if c ∈ (Finset.univ : Finset _) then f c else 1) = f := by
      funext c; simp
    rw [hfun] at hmem
    exact hmem
  exact ⟨MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩⟩

/-! ### Exercise 11.5 (p. 63): Duality of irreducible root systems -/

/-- **Exercise 11.5** (Humphreys §11, p. 63):
Every irreducible root system `Φ` is isomorphic to its dual `Φ^∨`, EXCEPT `B_ℓ` and `C_ℓ`
(`ℓ ≥ 3`), which are dual to each other and non-isomorphic. -/
theorem exercise_11_5 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : HumphreysRootSystem E) (hirr : R.IsIrreducible) :
    let hirr_dual : R.dual.IsIrreducible := by
      obtain ⟨Δ, hΔ⟩ := R.theorem_10_1
      exact (R.exercise_10_11 hirr hΔ).1
    (match R.dynkinType hirr with
      | .B ℓ => 3 ≤ ℓ → R.dual.dynkinType hirr_dual = .C ℓ ∧ IsEmpty (RootSystemIso R R.dual)
      | .C ℓ => 3 ≤ ℓ → R.dual.dynkinType hirr_dual = .B ℓ ∧ IsEmpty (RootSystemIso R R.dual)
      | _ => Nonempty (RootSystemIso R R.dual)) ∧
    (R.dynkinType hirr = .B 2 → Nonempty (RootSystemIso R R.dual)) := by
  classical
  obtain ⟨Δ, hΔ⟩ := R.theorem_10_1
  have hirr_dual : R.dual.IsIrreducible := (R.exercise_10_11 hirr hΔ).1
  have hΔdual : R.dual.IsBase (corootVec '' Δ) := (R.exercise_10_1 hΔ).1
  dsimp only
  -- The Cartan matrix of `R.dual` in `Δ^∨` is the TRANSPOSE of the Cartan matrix of `R` in `Δ`!
  have hdual_trans : ∀ {ℓ : ℕ} (ord : Fin ℓ ≃ Δ),
      let e_cor : Δ ≃ (corootVec '' Δ : Set E) :=
        { toFun := fun α => ⟨corootVec α.1, ⟨α.1, α.2, rfl⟩⟩
          invFun := fun β => ⟨corootVec β.1, by
            rcases β.2 with ⟨α, hα, hαβ⟩
            rw [← hαβ, corootVec_involutive (R.ne_zero (hΔ.1 hα))]; exact hα⟩
          left_inv := fun α => Subtype.ext (corootVec_involutive (R.ne_zero (hΔ.1 α.2)))
          right_inv := fun β => Subtype.ext (by
            rcases β.2 with ⟨α, hα, hαβ⟩
            dsimp only
            rw [← hαβ, corootVec_involutive (R.ne_zero (hΔ.1 hα))]) }
      R.dual.orderedCartanMatrix hΔdual (ord.trans e_cor) = (R.orderedCartanMatrix hΔ ord)ᵀ := by
    intro ℓ ord e_cor
    ext i j
    apply Int.cast_injective (α := ℝ)
    rw [R.dual.orderedCartanMatrix_cast, Matrix.transpose_apply, R.orderedCartanMatrix_cast]
    change cartanBracket (corootVec (ord i).1) (corootVec (ord j).1) =
      cartanBracket (ord j).1 (ord i).1
    exact cartanBracket_corootVec (R.ne_zero (hΔ.1 (ord i).2)) (R.ne_zero (hΔ.1 (ord j).2))
  -- For any valid `t`, `R.dual` realizes `t.dual.cartanMatrix` via `t.dualNodeEquiv`!
  set t := R.dynkinType hirr
  obtain ⟨ord, hord⟩ := R.dynkinType_spec hirr hΔ
  change R.orderedCartanMatrix hΔ ord = t.cartanMatrix at hord
  have ht_valid : t.Valid := R.dynkinType_valid hirr
  have hdual_has_type : ∃ ord' : Fin t.dual.rank ≃ (corootVec '' Δ : Set E),
      R.dual.orderedCartanMatrix hΔdual ord' = t.dual.cartanMatrix := by
    let e_cor : Δ ≃ (corootVec '' Δ : Set E) :=
      { toFun := fun α => ⟨corootVec α.1, ⟨α.1, α.2, rfl⟩⟩
        invFun := fun β => ⟨corootVec β.1, by
          rcases β.2 with ⟨α, hα, hαβ⟩
          rw [← hαβ, corootVec_involutive (R.ne_zero (hΔ.1 hα))]; exact hα⟩
        left_inv := fun α => Subtype.ext (corootVec_involutive (R.ne_zero (hΔ.1 α.2)))
        right_inv := fun β => Subtype.ext (by
          rcases β.2 with ⟨α, hα, hαβ⟩
          dsimp only
          rw [← hαβ, corootVec_involutive (R.ne_zero (hΔ.1 hα))]) }
    refine ⟨t.dualNodeEquiv.symm.trans (ord.trans e_cor), ?_⟩
    ext i j
    have h1 := congrFun₂ (hdual_trans ord) (t.dualNodeEquiv.symm i) (t.dualNodeEquiv.symm j)
    have h2 : R.dual.orderedCartanMatrix hΔdual (t.dualNodeEquiv.symm.trans (ord.trans e_cor)) i j =
        R.dual.orderedCartanMatrix hΔdual (ord.trans e_cor) (t.dualNodeEquiv.symm i) (t.dualNodeEquiv.symm j) := rfl
    rw [h2, h1, Matrix.transpose_apply]
    have hord_ij := congrFun₂ hord (t.dualNodeEquiv.symm j) (t.dualNodeEquiv.symm i)
    rw [hord_ij]
    have h3 := TauCeti.DynkinType.cartanMatrix_dual t (t.dualNodeEquiv.symm i) (t.dualNodeEquiv.symm j)
    simpa only [Equiv.apply_symm_apply] using h3.symm
  have hB2 : t = .B 2 → Nonempty (RootSystemIso R R.dual) := by
    intro htB2
    rw [R.nonempty_iso_iff_dynkinType_eq R.dual hirr hirr_dual]
    have hdt := hdual_has_type
    rw [htB2] at hdt
    change ∃ ord' : Fin 2 ≃ (corootVec '' Δ : Set E),
      R.dual.orderedCartanMatrix hΔdual ord' = (TauCeti.DynkinType.C 2).cartanMatrix at hdt
    obtain ⟨ord', hord'⟩ := hdt
    -- `C 2` reindexes to `B 2` via `Equiv.swap 0 1`!
    have hB2_dual : R.dual.dynkinType hirr_dual = .B 2 := by
      rw [R.dual.dynkinType_eq_iff hirr_dual hΔdual (by simp)]
      refine ⟨(Equiv.swap (0 : Fin 2) 1).trans ord', ?_⟩
      ext i j
      change R.dual.orderedCartanMatrix hΔdual ord' (Equiv.swap (0 : Fin 2) 1 i) (Equiv.swap (0 : Fin 2) 1 j) =
        (TauCeti.DynkinType.B 2).cartanMatrix i j
      rw [congrFun₂ hord']
      fin_cases i <;> fin_cases j <;> decide
    exact htB2.trans hB2_dual.symm
  refine ⟨?_, hB2⟩
  cases ht_eq : t with
  | B ℓ =>
    dsimp only
    intro hℓ3
    have hC_valid : (TauCeti.DynkinType.C ℓ).Valid := hℓ3
    have hdual_eq : R.dual.dynkinType hirr_dual = .C ℓ := by
      rw [R.dual.dynkinType_eq_iff hirr_dual hΔdual hC_valid]
      have hdt := hdual_has_type
      rw [ht_eq] at hdt
      exact hdt
    refine ⟨hdual_eq, ⟨fun ϕ => ?_⟩⟩
    have heq := (R.nonempty_iso_iff_dynkinType_eq R.dual hirr hirr_dual).mp ⟨ϕ⟩
    change t = R.dual.dynkinType hirr_dual at heq
    rw [ht_eq, hdual_eq] at heq
    exact TauCeti.DynkinType.noConfusion heq
  | C ℓ =>
    dsimp only
    intro hℓ3
    have hB_valid : (TauCeti.DynkinType.B ℓ).Valid := by simp; omega
    have hdual_eq : R.dual.dynkinType hirr_dual = .B ℓ := by
      rw [R.dual.dynkinType_eq_iff hirr_dual hΔdual hB_valid]
      have hdt := hdual_has_type
      rw [ht_eq] at hdt
      exact hdt
    refine ⟨hdual_eq, ⟨fun ϕ => ?_⟩⟩
    have heq := (R.nonempty_iso_iff_dynkinType_eq R.dual hirr hirr_dual).mp ⟨ϕ⟩
    change t = R.dual.dynkinType hirr_dual at heq
    rw [ht_eq, hdual_eq] at heq
    exact TauCeti.DynkinType.noConfusion heq
  | A ℓ | D ℓ | E6 | E7 | E8 | F4 | G2 =>
    dsimp only
    rw [R.nonempty_iso_iff_dynkinType_eq R.dual hirr hirr_dual]
    change t = R.dual.dynkinType hirr_dual
    have hvalid : t.Valid := ht_valid
    have hdt := hdual_has_type
    rw [ht_eq] at hvalid hdt ⊢
    exact ((R.dual.dynkinType_eq_iff hirr_dual hΔdual hvalid).mpr hdt).symm

/-! ### Exercise 11.6 (p. 63): Dynkin-diagram inclusions induce root system inclusions -/

/-- **Exercise 11.6** (Humphreys §11, p. 63):
1. Any inclusion of one Dynkin diagram into another — an injective map `f : Δ₁ → Δ₂` between bases
   of `R₁` and `R₂` preserving all Cartan brackets `⟨f α, f β⟩ = ⟨α, β⟩` — induces an injective
   linear map `ϕ : E₁ →ₗ[ℝ] E₂` mapping `Φ₁` onto `Φ₂ ∩ range ϕ` and preserving all Cartan brackets
   (indeed an isomorphism of `R₁` with the parabolic root system of `R₂` spanned by `range f`).
2. Explicitly, `E₆ ↪ E₇ ↪ E₈` as principal submatrices of the Table 1 Cartan matrices. -/
theorem exercise_11_6
    {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (R₁ : HumphreysRootSystem E₁) (R₂ : HumphreysRootSystem E₂)
    {Δ₁ : Set E₁} {Δ₂ : Set E₂} (hΔ₁ : R₁.IsBase Δ₁) (hΔ₂ : R₂.IsBase Δ₂)
    (f : Δ₁ → Δ₂) (hf_inj : Function.Injective f)
    (hf_cart : ∀ α β : Δ₁, cartanBracket (f α).1 (f β).1 = cartanBracket α.1 β.1) :
    (∃ ϕ : E₁ →ₗ[ℝ] E₂,
      Function.Injective ϕ ∧
      (∀ α : Δ₁, ϕ α.1 = (f α).1) ∧
      (ϕ '' R₁.Φ = R₂.Φ ∩ Set.range ϕ) ∧
      (∀ α ∈ R₁.Φ, ∀ β ∈ R₁.Φ, cartanBracket (ϕ β) (ϕ α) = cartanBracket β α)) ∧
    (∀ i j : Fin 6,
      TauCeti.DynkinType.E7.cartanMatrix i.castSucc j.castSucc =
        TauCeti.DynkinType.E6.cartanMatrix i j) ∧
    (∀ i j : Fin 7,
      TauCeti.DynkinType.E8.cartanMatrix i.castSucc j.castSucc =
        TauCeti.DynkinType.E7.cartanMatrix i j) := by
  refine ⟨?_, ?_, ?_⟩
  · let Δ' : Set E₂ := (fun α : Δ₁ => (f α).1) '' Set.univ
    have hsub : Δ' ⊆ Δ₂ := by rintro _ ⟨α, _, rfl⟩; exact (f α).2
    let R' := R₂.parabolicRootSystem hΔ₂ Δ' hsub
    let E' := Submodule.span ℝ Δ'
    let Δ'_sub : Set E' := E'.subtype ⁻¹' Δ'
    have hΔ' : R'.IsBase Δ'_sub := R₂.parabolicRootSystem_isBase hΔ₂ Δ' hsub
    let e : Δ₁ ≃ Δ'_sub :=
      Equiv.ofBijective
        (fun α => ⟨⟨(f α).1, Submodule.subset_span ⟨α, Set.mem_univ _, rfl⟩⟩, ⟨α, Set.mem_univ _, rfl⟩⟩)
        ⟨fun α β h => hf_inj (Subtype.ext (congrArg (fun x => x.1.1) h)),
         fun ⟨⟨_, _⟩, α, _, hα⟩ => ⟨α, Subtype.ext (Subtype.ext hα)⟩⟩
    have hbr : ∀ α β : Δ₁, cartanBracket (e α).1 (e β).1 = cartanBracket α.1 β.1 := by
      intro α β
      rw [cartanBracket_subtype]
      exact hf_cart α β
    let iso : RootSystemIso R₁ R' := isoOfBaseCartanBracketEq hΔ₁ hΔ' e hbr
    let ϕ : E₁ →ₗ[ℝ] E₂ := E'.subtype.comp iso.toLinearEquiv.toLinearMap
    have hϕ_inj : Function.Injective ϕ := Subtype.val_injective.comp iso.toLinearEquiv.injective
    have hrange : Set.range ϕ = (E' : Set E₂) := by
      ext y
      simp only [Set.mem_range, ϕ, LinearMap.comp_apply, LinearEquiv.coe_coe,
        Submodule.coe_subtype, SetLike.mem_coe]
      constructor
      · rintro ⟨x, rfl⟩; exact (iso.toLinearEquiv x).2
      · intro hy
        exact ⟨iso.toLinearEquiv.symm ⟨y, hy⟩, congrArg Subtype.val (iso.toLinearEquiv.apply_symm_apply ⟨y, hy⟩)⟩
    refine ⟨ϕ, hϕ_inj, fun α => ?_, ?_, fun α hα β hβ => ?_⟩
    · change (iso.toLinearEquiv α.1 : E₂) = (f α).1
      rw [isoOfBaseCartanBracketEq_apply]; rfl
    · rw [hrange]
      ext y
      simp only [Set.mem_image, Set.mem_inter_iff, SetLike.mem_coe, ϕ, LinearMap.comp_apply,
        LinearEquiv.coe_coe, Submodule.coe_subtype]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hmem : iso.toLinearEquiv x ∈ R'.Φ := iso.image_roots ▸ ⟨x, hx, rfl⟩
        exact ⟨hmem.1, (iso.toLinearEquiv x).2⟩
      · rintro ⟨hyΦ, hyE'⟩
        have hmem : (⟨y, hyE'⟩ : E') ∈ R'.Φ := ⟨hyΦ, hyE'⟩
        have hpre : (⟨y, hyE'⟩ : E') ∈ iso.toLinearEquiv '' R₁.Φ := iso.image_roots.symm ▸ hmem
        rcases hpre with ⟨x, hx, hxy⟩
        exact ⟨x, hx, congrArg Subtype.val hxy⟩
    · change cartanBracket (iso.toLinearEquiv β : E₂) (iso.toLinearEquiv α : E₂) = _
      rw [← cartanBracket_subtype]
      exact iso.map_cartanBracket α hα β hβ
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide

end Exercises11

end HumphreysCh3
