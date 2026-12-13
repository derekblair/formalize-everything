/-
Copyright (c) 2026 Formalize-Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Humphreys.Ch3.Classification11
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Humphreys, Chapter III, §12.1 — Explicit Construction of Root Systems (pp. 63–65)

Formalization of all nine Euclidean root system constructions of §12.1 (`A_ℓ, B_ℓ, C_ℓ, D_ℓ, E₈,
E₇, E₆, F₄, G₂`), the Existence Theorem (`theorem_12_1`), and Exercise 12.1 (verification of all
details of the §12.1 constructions, including bases, Cartan matrices, positive-root counts, and
classical Weyl group structures).

* Shared Euclidean lattice infrastructure:
  - `stdVec`, `intLatticeVec`, `finite_int_sq_sum_le`
* Explicit Euclidean root systems (§12.1, pp. 64–65):
  - `subspaceA`, `rootSystemA` (`A_ℓ`, `ℓ ≥ 1`), `rootSystemA_isBase`, `rootSystemA_dynkinType`,
    `rootSystemA_posRoots_ncard`, `rootSystemA_weylGroup_equiv` (`W(A_ℓ) ≃* S_{ℓ+1}`)
  - `rootSystemB` (`B_ℓ`, `ℓ ≥ 2`), `rootSystemB_isBase`, `rootSystemB_dynkinType`,
    `rootSystemB_posRoots_ncard`, `rootSystemB_weylGroup_equiv` (`W(B_ℓ) ≃* (ℤˣ)^ℓ ⋊ S_ℓ`)
  - `rootSystemC` (`C_ℓ = B_ℓ^∨`, `ℓ ≥ 2`), `rootSystemC_roots_eq`, `rootSystemC_isBase`,
    `rootSystemC_dynkinType`, `rootSystemC_posRoots_ncard`, `rootSystemC_weylGroup_equiv`
  - `rootSystemD` (`D_ℓ`, `ℓ ≥ 4`), `rootSystemD_isBase`, `rootSystemD_dynkinType`,
    `rootSystemD_posRoots_ncard`, `rootSystemD_weylGroup_equiv` (`W(D_ℓ) ≃* (ℤˣ)_+^ℓ ⋊ S_ℓ`)
  - `rootSystemE8`, `rootSystemE7`, `rootSystemE6`, with bases, Cartan matrices, `dynkinType`,
    and exact positive-root counts (`120`, `63`, `36`)
  - `rootSystemF4`, with base, Cartan matrix, `dynkinType`, and `|Φ⁺| = 24` (24 long, 24 short)
  - `rootSystemG2_R3` (in `ℝ³ ⊥ (ε₁ + ε₂ + ε₃)`) alongside `rootSystemG2` (`|Φ⁺| = 6`, `D₆`)
* **Theorem 12.1** (`theorem_12_1`): existence of an irreducible root system for every valid
  `TauCeti.DynkinType`.
* **Exercise 12.1** (`exercise_12_1`): complete verification of the §12.1 constructions A–G.
-/

open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace HumphreysCh3

/-! ## Shared Euclidean Lattice Infrastructure -/

section LatticeHelpers

/-- The `i`-th standard orthonormal basis vector `ε_i` of `EuclideanSpace ℝ (Fin n)`. -/
def stdVec (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single i (1 : ℝ)

@[simp] lemma stdVec_apply (n : ℕ) (i j : Fin n) :
    stdVec n i j = if j = i then 1 else 0 := by
  simp [stdVec, PiLp.single_apply]

@[simp] lemma inner_stdVec_left (n : ℕ) (i : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪stdVec n i, v⟫ = v i := by
  simp [stdVec, EuclideanSpace.inner_single_left]

@[simp] lemma inner_stdVec_right (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ⟪v, stdVec n i⟫ = v i := by
  simp [stdVec, EuclideanSpace.inner_single_right]

lemma inner_stdVec (n : ℕ) (i j : Fin n) :
    ⟪stdVec n i, stdVec n j⟫ = if i = j then 1 else 0 := by
  rw [inner_stdVec_left, stdVec_apply]

@[simp] lemma euclideanSpace_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

lemma reflectionEquiv_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (α : E) :
    reflectionEquiv (-α) = reflectionEquiv α :=
  LinearEquiv.ext fun x => by simp [reflectionEquiv_apply, reflection_neg]

def mulEquivRangeOfInjective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Injective f) : G ≃* f.range :=
  MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩

lemma int_sq_eq_two_mul_sq_zero {p q : ℤ} (h : p ^ 2 = 2 * q ^ 2) : p = 0 ∧ q = 0 := by
  suffices ∀ n : ℕ, ∀ a b : ℤ, a.natAbs ≤ n → a ^ 2 = 2 * b ^ 2 → a = 0 ∧ b = 0 from
    this p.natAbs p q le_rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b han hab
    by_cases ha0 : a = 0
    · subst ha0; exact ⟨rfl, by nlinarith⟩
    · have ha2 : a % 2 = 0 := by
        rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with h1 | h1
        · exact h1
        · exfalso
          have h1' : a = 2 * (a / 2) + 1 := by omega
          have hsq : a ^ 2 = 4 * (a / 2) ^ 2 + 4 * (a / 2) + 1 := by nlinarith
          omega
      have ha_eq : a = 2 * (a / 2) := by omega
      have hb_sq : b ^ 2 = 2 * (a / 2) ^ 2 := by rw [ha_eq] at hab; linarith
      have hb2 : b % 2 = 0 := by
        rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with h1 | h1
        · exact h1
        · exfalso
          have h1' : b = 2 * (b / 2) + 1 := by omega
          have hsq : b ^ 2 = 4 * (b / 2) ^ 2 + 4 * (b / 2) + 1 := by nlinarith
          omega
      have hb_eq : b = 2 * (b / 2) := by omega
      have hsub : (a / 2) ^ 2 = 2 * (b / 2) ^ 2 := by rw [hb_eq] at hb_sq; linarith
      have hlt : (a / 2).natAbs < n := by omega
      obtain ⟨h1, h2⟩ := ih (a / 2).natAbs hlt (a / 2) (b / 2) le_rfl hsub
      exact ⟨by omega, by omega⟩

lemma int_sq_eq_three_mul_sq_zero {p q : ℤ} (h : p ^ 2 = 3 * q ^ 2) : p = 0 ∧ q = 0 := by
  suffices ∀ n : ℕ, ∀ a b : ℤ, a.natAbs ≤ n → a ^ 2 = 3 * b ^ 2 → a = 0 ∧ b = 0 from
    this p.natAbs p q le_rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b han hab
    by_cases ha0 : a = 0
    · subst ha0; exact ⟨rfl, by nlinarith⟩
    · have ha3 : a % 3 = 0 := by
        rcases (by omega : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2) with h1 | h1 | h1
        · exact h1
        · exfalso; have h1' : a = 3 * (a / 3) + 1 := by omega
          have hsq : a ^ 2 = 9 * (a / 3) ^ 2 + 6 * (a / 3) + 1 := by nlinarith
          omega
        · exfalso; have h1' : a = 3 * (a / 3) + 2 := by omega
          have hsq : a ^ 2 = 9 * (a / 3) ^ 2 + 12 * (a / 3) + 4 := by nlinarith
          omega
      have ha_eq : a = 3 * (a / 3) := by omega
      have hb_sq : b ^ 2 = 3 * (a / 3) ^ 2 := by rw [ha_eq] at hab; linarith
      have hb3 : b % 3 = 0 := by
        rcases (by omega : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2) with h1 | h1 | h1
        · exact h1
        · exfalso; have h1' : b = 3 * (b / 3) + 1 := by omega
          have hsq : b ^ 2 = 9 * (b / 3) ^ 2 + 6 * (b / 3) + 1 := by nlinarith
          omega
        · exfalso; have h1' : b = 3 * (b / 3) + 2 := by omega
          have hsq : b ^ 2 = 9 * (b / 3) ^ 2 + 12 * (b / 3) + 4 := by nlinarith
          omega
      have hb_eq : b = 3 * (b / 3) := by omega
      have hsub : (a / 3) ^ 2 = 3 * (b / 3) ^ 2 := by rw [hb_eq] at hb_sq; linarith
      have hlt : (a / 3).natAbs < n := by omega
      obtain ⟨h1, h2⟩ := ih (a / 3).natAbs hlt (a / 3) (b / 3) le_rfl hsub
      exact ⟨by omega, by omega⟩

/-- Embed an integer tuple `v : Fin n → ℤ` into `EuclideanSpace ℝ (Fin n)`. -/
def intLatticeVec {n : ℕ} (v : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => (v i : ℝ))

@[simp] lemma intLatticeVec_apply {n : ℕ} (v : Fin n → ℤ) (i : Fin n) :
    intLatticeVec v i = (v i : ℝ) := rfl

lemma intLatticeVec_injective (n : ℕ) : Function.Injective (intLatticeVec (n := n)) := by
  intro v w h
  funext i
  exact Int.cast_injective (congrArg (fun x : EuclideanSpace ℝ (Fin n) => x i) h)

lemma intLatticeVec_zero (n : ℕ) : intLatticeVec (0 : Fin n → ℤ) = 0 := by
  ext i; simp

lemma intLatticeVec_add {n : ℕ} (v w : Fin n → ℤ) :
    intLatticeVec (v + w) = intLatticeVec v + intLatticeVec w := by
  ext i; simp

lemma intLatticeVec_sub {n : ℕ} (v w : Fin n → ℤ) :
    intLatticeVec (v - w) = intLatticeVec v - intLatticeVec w := by
  ext i; simp

lemma intLatticeVec_neg {n : ℕ} (v : Fin n → ℤ) :
    intLatticeVec (-v) = -intLatticeVec v := by
  ext i; simp

lemma intLatticeVec_smul {n : ℕ} (k : ℤ) (v : Fin n → ℤ) :
    intLatticeVec (k • v) = (k : ℝ) • intLatticeVec v := by
  ext i; simp

lemma inner_intLatticeVec {n : ℕ} (v w : Fin n → ℤ) :
    ⟪intLatticeVec v, intLatticeVec w⟫ = ((∑ i : Fin n, v i * w i : ℤ) : ℝ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, intLatticeVec, mul_comm]

lemma inner_intLatticeVec_self {n : ℕ} (v : Fin n → ℤ) :
    ⟪intLatticeVec v, intLatticeVec v⟫ = ((∑ i : Fin n, v i ^ 2 : ℤ) : ℝ) := by
  rw [inner_intLatticeVec]
  congr 1; simp [sq]

/-- For any integer bound `B`, the set of integer tuples in `ℤ^n` with `∑ v_i^2 ≤ B` is finite. -/
lemma finite_int_sq_sum_le (n : ℕ) (B : ℤ) :
    ({v : Fin n → ℤ | ∑ i : Fin n, v i ^ 2 ≤ B}).Finite := by
  have hsub : {v : Fin n → ℤ | ∑ i : Fin n, v i ^ 2 ≤ B} ⊆
      Set.pi Set.univ fun _ : Fin n => (Finset.Icc (-B) B : Set ℤ) := by
    intro v hv i _
    simp only [Finset.mem_coe, Finset.mem_Icc]
    have hle : v i ^ 2 ≤ ∑ j : Fin n, v j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
    have hsq : v i ^ 2 ≤ B := le_trans hle hv
    constructor <;> nlinarith
  exact (Set.Finite.pi fun _ => (Finset.Icc (-B) B).finite_toSet).subset hsub

/-- Characterization of integer tuples `v : Fin n → ℤ` with `∑ v_i^2 = 1`: `v = ±e_i`. -/
lemma int_sq_sum_eq_one_iff {n : ℕ} {v : Fin n → ℤ} :
    ∑ i : Fin n, v i ^ 2 = 1 ↔
      ∃ (i : Fin n) (s : ℤ), (s = 1 ∨ s = -1) ∧ v = fun k => if k = i then s else 0 := by
  constructor
  · intro hsum
    have hex : ∃ i : Fin n, v i ≠ 0 := by
      by_contra h; push Not at h
      have : ∑ i : Fin n, v i ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by simp [h i]
      omega
    obtain ⟨i, hi⟩ := hex
    have hrest : ∑ j ∈ Finset.univ.erase i, v j ^ 2 = 0 := by
      have h1 := Finset.add_sum_erase Finset.univ (fun j => v j ^ 2) (Finset.mem_univ i)
      have hi1 : 1 ≤ v i ^ 2 := by
        rcases (by omega : v i ≤ -1 ∨ 1 ≤ v i) with h | h <;> nlinarith
      have hr0 : 0 ≤ ∑ j ∈ Finset.univ.erase i, v j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
      omega
    have hvi : v i ^ 2 = 1 := by
      have h1 := Finset.add_sum_erase Finset.univ (fun j => v j ^ 2) (Finset.mem_univ i)
      omega
    have hs : v i = 1 ∨ v i = -1 := by
      rcases sq_eq_one_iff.mp hvi with h | h <;> simp [h]
    refine ⟨i, v i, hs, ?_⟩
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · simp only [hk, ↓reduceIte]
      have hmem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩
      have hle : v k ^ 2 ≤ ∑ j ∈ Finset.univ.erase i, v j ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg _) hmem
      nlinarith
  · rintro ⟨i, s, hs, rfl⟩
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]; rcases hs with rfl | rfl <;> norm_num
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ i) h

/-- Characterization of integer tuples `v : Fin n → ℤ` with `∑ v_i^2 = 2`: `v = s₁ e_i + s₂ e_j`
with `i ≠ j` and `s₁, s₂ ∈ {±1}`. -/
lemma int_sq_sum_eq_two_iff {n : ℕ} {v : Fin n → ℤ} :
    ∑ i : Fin n, v i ^ 2 = 2 ↔
      ∃ (i j : Fin n) (s₁ s₂ : ℤ), i ≠ j ∧ (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
        v = fun k => (if k = i then s₁ else 0) + (if k = j then s₂ else 0) := by
  constructor
  · intro hsum
    have hall : ∀ k : Fin n, v k = 0 ∨ v k = 1 ∨ v k = -1 := by
      intro k
      have hle : v k ^ 2 ≤ 2 := le_trans
        (Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ k)) hsum.le
      have hlt : v k ^ 2 ≤ 1 := by
        by_contra h
        have : 2 ≤ |v k| := by
          rcases le_or_gt 0 (v k) with h0 | h0
          · rw [abs_of_nonneg h0]; nlinarith
          · rw [abs_of_neg h0]; nlinarith
        nlinarith [sq_abs (v k)]
      have hbnd : -1 ≤ v k ∧ v k ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      omega
    have hsq01 : ∀ k : Fin n, v k ^ 2 = if v k = 0 then 0 else 1 := by
      intro k; rcases hall k with h | h | h <;> simp [h]
    let S := Finset.univ.filter fun k : Fin n => v k ≠ 0
    have hcard : S.card = 2 := by
      have h1 : ∑ k : Fin n, v k ^ 2 = (S.card : ℤ) := by
        simp_rw [hsq01]
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const]
        simp [S]
      omega
    obtain ⟨i, j, hij, hSij⟩ := Finset.card_eq_two.mp hcard
    have hi : v i ≠ 0 := (Finset.mem_filter.mp (show i ∈ S by rw [hSij]; exact Finset.mem_insert_self i {j})).2
    have hj : v j ≠ 0 := (Finset.mem_filter.mp (show j ∈ S by rw [hSij]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j))).2
    have hsi : v i = 1 ∨ v i = -1 := (hall i).resolve_left hi
    have hsj : v j = 1 ∨ v j = -1 := (hall j).resolve_left hj
    refine ⟨i, j, v i, v j, hij, hsi, hsj, ?_⟩
    funext k
    by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hij.symm]
      · simp only [hki, hkj, ↓reduceIte, add_zero]
        by_contra hk0
        have hmem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk0⟩
        rw [hSij, Finset.mem_insert, Finset.mem_singleton] at hmem
        exact hmem.elim hki hkj
  · rintro ⟨i, j, s₁, s₂, hij, hs₁, hs₂, rfl⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase i).erase j,
        ((if x = i then s₁ else 0) + (if x = j then s₂ else 0)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk => by
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [hki, hkj]
    rw [hrest, add_zero]
    simp only [↓reduceIte, hij, hij.symm, add_zero, zero_add]
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> norm_num

/-- Helper: `intLatticeVec` of a 1-nonzero vector `k ↦ if k = i then s else 0`. -/
lemma intLatticeVec_single {n : ℕ} (i : Fin n) (s : ℤ) :
    intLatticeVec (fun k => if k = i then s else 0) = (s : ℝ) • stdVec n i := by
  ext k; by_cases h : k = i <;> simp [h]

/-- Helper: `intLatticeVec` of a 2-term vector. -/
lemma intLatticeVec_pair {n : ℕ} (i j : Fin n) (s₁ s₂ : ℤ) :
    intLatticeVec (fun k => (if k = i then s₁ else 0) + (if k = j then s₂ else 0)) =
      (s₁ : ℝ) • stdVec n i + (s₂ : ℝ) • stdVec n j := by
  ext k; by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp [h1, h2]

end LatticeHelpers

/-! ## Type `A_ℓ` (`ℓ ≥ 1`, Humphreys §12.1, p. 64) -/

section TypeA

/-- The `ℓ`-dimensional hyperplane `E = {x ∈ ℝ^{ℓ+1} | ∑ x_i = 0}` orthogonal to `ε_0 + … + ε_ℓ`
(Humphreys §12.1, p. 64). -/
def subspaceA (ℓ : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin (ℓ + 1))) :=
  (Submodule.span ℝ {∑ i : Fin (ℓ + 1), stdVec (ℓ + 1) i})ᗮ

lemma mem_subspaceA_iff {ℓ : ℕ} (x : EuclideanSpace ℝ (Fin (ℓ + 1))) :
    x ∈ subspaceA ℓ ↔ ∑ i : Fin (ℓ + 1), x i = 0 := by
  rw [subspaceA, Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sum]
  simp only [inner_stdVec_right]

lemma stdVec_sub_mem_subspaceA {ℓ : ℕ} (i j : Fin (ℓ + 1)) :
    stdVec (ℓ + 1) i - stdVec (ℓ + 1) j ∈ subspaceA ℓ := by
  rw [mem_subspaceA_iff]
  simp [Finset.sum_sub_distrib]

/-- The `A_ℓ` root vector `ε_i - ε_j` in `subspaceA ℓ`. -/
def rootVecA (ℓ : ℕ) (i j : Fin (ℓ + 1)) : subspaceA ℓ :=
  ⟨stdVec (ℓ + 1) i - stdVec (ℓ + 1) j, stdVec_sub_mem_subspaceA i j⟩

lemma inner_rootVecA {ℓ : ℕ} (i₁ j₁ i₂ j₂ : Fin (ℓ + 1)) :
    ⟪rootVecA ℓ i₁ j₁, rootVecA ℓ i₂ j₂⟫ =
      (if i₁ = i₂ then 1 else 0) - (if i₁ = j₂ then 1 else 0) -
      (if j₁ = i₂ then 1 else 0) + (if j₁ = j₂ then 1 else 0) := by
  change ⟪stdVec (ℓ + 1) i₁ - stdVec (ℓ + 1) j₁, stdVec (ℓ + 1) i₂ - stdVec (ℓ + 1) j₂⟫ = _
  rw [inner_sub_left, inner_sub_right, inner_sub_right,
    inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec]
  ring

lemma inner_rootVecA_self {ℓ : ℕ} {i j : Fin (ℓ + 1)} (hij : i ≠ j) :
    ⟪rootVecA ℓ i j, rootVecA ℓ i j⟫ = 2 := by
  rw [inner_rootVecA]; simp [hij, hij.symm]; norm_num

/-- **Type `A_ℓ` (`ℓ ≥ 1`)** (Humphreys §12.1, p. 64):
`Φ = {α ∈ I ∩ E | (α, α) = 2} = {ε_i - ε_j | i ≠ j}` in `E = (ε_0 + … + ε_ℓ)ᗮ ⊂ ℝ^{ℓ+1}`. -/
def rootSystemA (ℓ : ℕ) : HumphreysRootSystem (subspaceA ℓ) where
  Φ := {v : subspaceA ℓ | ∃ i j : Fin (ℓ + 1), i ≠ j ∧ v = rootVecA ℓ i j}
  finite := by
    have hsub : {v : subspaceA ℓ | ∃ i j : Fin (ℓ + 1), i ≠ j ∧ v = rootVecA ℓ i j} ⊆
        Set.range (fun p : Fin (ℓ + 1) × Fin (ℓ + 1) => rootVecA ℓ p.1 p.2) := by
      rintro v ⟨i, j, _, rfl⟩; exact ⟨(i, j), rfl⟩
    exact (Set.finite_range _).subset hsub
  span_eq_top := by
    rw [eq_top_iff]
    intro x _
    -- `x = ∑_{i=0}^{ℓ-1} x_i (ε_i - ε_ℓ)` since `x_ℓ = -∑_{i<ℓ} x_i`!
    have hsum0 : ∑ i : Fin (ℓ + 1), x.1 i = 0 := (mem_subspaceA_iff x.1).mp x.2
    have hx : x = ∑ i : Fin (ℓ + 1), (x.1 i) • rootVecA ℓ i (Fin.last ℓ) := by
      apply Subtype.ext; ext k
      simp only [Submodule.coe_sum, SetLike.val_smul, rootVecA,
        euclideanSpace_sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, stdVec_apply]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ i : Fin (ℓ + 1), x.1 i * (if k = i then (1 : ℝ) else 0) = x.1 k := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hik; simp [hik.symm]
        · intro h; exact absurd (Finset.mem_univ k) h
      have h2 : ∑ i : Fin (ℓ + 1), x.1 i * (if k = Fin.last ℓ then (1 : ℝ) else 0) = 0 := by
        rw [← Finset.sum_mul, hsum0, zero_mul]
      rw [h1, h2, sub_zero]
    rw [hx]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : i = Fin.last ℓ
    · subst hi
      have : rootVecA ℓ (Fin.last ℓ) (Fin.last ℓ) = 0 := by apply Subtype.ext; simp [rootVecA]
      rw [this, smul_zero]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Fin.last ℓ, hi, rfl⟩)
  zero_notMem := by
    rintro ⟨i, j, hij, h0⟩
    have := congrArg (fun v : subspaceA ℓ => v.1 i) h0
    simp [rootVecA, hij] at this
  reduced := by
    rintro _ ⟨i, j, hij, rfl⟩ c ⟨a, b, hab, hc⟩
    have h1 := inner_rootVecA_self hij
    have h2 := inner_rootVecA_self hab
    rw [← hc, real_inner_smul_left, real_inner_smul_right, h1] at h2
    have hcsq : c ^ 2 = 1 := by nlinarith
    exact sq_eq_one_iff.mp hcsq
  reflection_mapsTo := by
    rintro _ ⟨i, j, hij, rfl⟩ _ ⟨a, b, hab, rfl⟩
    let τ : Equiv.Perm (Fin (ℓ + 1)) := Equiv.swap i j
    refine ⟨τ a, τ b, τ.injective.ne hab, ?_⟩
    rw [reflection_apply, cartanBracket, inner_rootVecA_self hij, inner_rootVecA]
    apply Subtype.ext; ext k
    simp only [rootVecA, Submodule.coe_sub, SetLike.val_smul, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, stdVec_apply, τ]
    by_cases hai : a = i <;> by_cases haj : a = j <;>
      by_cases hbi : b = i <;> by_cases hbj : b = j <;>
      by_cases hki : k = i <;> by_cases hkj : k = j <;>
      simp_all [Equiv.swap_apply_def] <;> ring
  pairing_int := by
    rintro _ ⟨i, j, hij, rfl⟩ _ ⟨a, b, hab, rfl⟩
    rw [cartanBracket, inner_rootVecA_self hij, inner_rootVecA]
    refine ⟨(if a = i then 1 else 0) - (if a = j then 1 else 0) -
      (if b = i then 1 else 0) + (if b = j then 1 else 0), ?_⟩
    push_cast; split_ifs <;> norm_num

/-- Literal §12.1 lattice characterization of `A_ℓ`: `Φ = {v ∈ I ∩ E | (v, v) = 2}`. -/
theorem rootSystemA_roots_eq_lattice (ℓ : ℕ) :
    (rootSystemA ℓ).Φ =
      {v : subspaceA ℓ | (∃ z : Fin (ℓ + 1) → ℤ, v.1 = intLatticeVec z) ∧ ⟪v, v⟫ = 2} := by
  ext v
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    refine ⟨⟨fun k => (if k = i then 1 else 0) + (if k = j then -1 else 0), ?_⟩,
      inner_rootVecA_self hij⟩
    rw [intLatticeVec_pair]; simp [rootVecA, sub_eq_add_neg]
  · rintro ⟨⟨z, hz⟩, hnorm⟩
    have hsq : ∑ k : Fin (ℓ + 1), z k ^ 2 = 2 := by
      have : ⟪intLatticeVec z, intLatticeVec z⟫ = 2 := hz ▸ hnorm
      rw [inner_intLatticeVec_self] at this
      exact_mod_cast this
    have hsum0 : ∑ k : Fin (ℓ + 1), z k = 0 := by
      have : ∑ k : Fin (ℓ + 1), (z k : ℝ) = 0 := by
        simpa [hz] using (mem_subspaceA_iff v.1).mp v.2
      exact_mod_cast this
    obtain ⟨i, j, s₁, s₂, hij, hs₁, hs₂, rfl⟩ := int_sq_sum_eq_two_iff.mp hsq
    have hs12 : s₁ + s₂ = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)] at hsum0
      have hrest : ∑ x ∈ (Finset.univ.erase i).erase j,
          ((if x = i then s₁ else 0) + (if x = j then s₂ else 0)) = 0 :=
        Finset.sum_eq_zero fun k hk => by
          simp [(Finset.mem_erase.mp hk).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
      rw [hrest, add_zero] at hsum0
      simpa [hij, hij.symm] using hsum0
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
    · omega
    · refine ⟨i, j, hij, Subtype.ext ?_⟩
      rw [hz, intLatticeVec_pair]; simp [rootVecA, sub_eq_add_neg]
    · refine ⟨j, i, hij.symm, Subtype.ext ?_⟩
      rw [hz, intLatticeVec_pair]; simp [rootVecA, sub_eq_add_neg, add_comm]
    · omega

/-- The ordered simple roots of `A_ℓ`: `α_i = ε_i - ε_{i+1}` (`0 ≤ i < ℓ`). -/
def simpleRootA (ℓ : ℕ) (i : Fin ℓ) : subspaceA ℓ :=
  rootVecA ℓ i.castSucc i.succ

def baseA (ℓ : ℕ) : Set (subspaceA ℓ) :=
  Set.range (simpleRootA ℓ)

lemma simpleRootA_injective (ℓ : ℕ) : Function.Injective (simpleRootA ℓ) := by
  intro i j h
  have h0 := congrArg (fun v : subspaceA ℓ => v.1 i.castSucc) h
  simp only [simpleRootA, rootVecA, PiLp.sub_apply, stdVec_apply, ↓reduceIte] at h0
  have hne : i.castSucc ≠ i.succ := Fin.ne_of_lt Fin.castSucc_lt_succ
  simp only [hne, ↓reduceIte, sub_zero] at h0
  by_contra hij
  have h1 : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_injective _ h)
  simp only [h1, ↓reduceIte, zero_sub] at h0
  split_ifs at h0 <;> norm_num at h0

lemma rootVecA_mem_closure_baseA {ℓ : ℕ} {i j : Fin (ℓ + 1)} (hij : i < j) :
    rootVecA ℓ i j ∈ AddSubmonoid.closure (baseA ℓ) := by
  have htel : ∀ d : ℕ, ∀ (a b : Fin (ℓ + 1)), b.1 = a.1 + d + 1 →
      rootVecA ℓ a b ∈ AddSubmonoid.closure (baseA ℓ) := by
    intro d
    induction d with
    | zero =>
      intro a b hab
      have ha : a.1 < ℓ := by omega
      let k : Fin ℓ := ⟨a.1, ha⟩
      have heq : rootVecA ℓ a b = simpleRootA ℓ k := by
        have ha' : a = k.castSucc := Fin.ext rfl
        have hb' : b = k.succ := Fin.ext (by simp [k]; omega)
        rw [ha', hb']; rfl
      rw [heq]; exact AddSubmonoid.subset_closure ⟨k, rfl⟩
    | succ d ih =>
      intro a b hab
      let m : Fin (ℓ + 1) := ⟨a.1 + d + 1, by omega⟩
      have h1 : rootVecA ℓ a m ∈ AddSubmonoid.closure (baseA ℓ) := ih a m rfl
      have h2 : rootVecA ℓ m b ∈ AddSubmonoid.closure (baseA ℓ) := by
        let k : Fin ℓ := ⟨m.1, by simp [m]; omega⟩
        have heq : rootVecA ℓ m b = simpleRootA ℓ k := by
          have hm' : m = k.castSucc := Fin.ext rfl
          have hb' : b = k.succ := Fin.ext (by simp [k, m]; omega)
          rw [hm', hb']; rfl
        rw [heq]; exact AddSubmonoid.subset_closure ⟨k, rfl⟩
      have hadd : rootVecA ℓ a b = rootVecA ℓ a m + rootVecA ℓ m b := by
        apply Subtype.ext; simp [rootVecA]
      rw [hadd]; exact AddSubmonoid.add_mem _ h1 h2
  exact htel (j.1 - i.1 - 1) i j (by have : i.1 < j.1 := hij; omega)

lemma rootSystemA_isBase (ℓ : ℕ) : (rootSystemA ℓ).IsBase (baseA ℓ) := by
  have hsub : baseA ℓ ⊆ (rootSystemA ℓ).Φ := by
    rintro _ ⟨i, rfl⟩
    exact ⟨i.castSucc, i.succ, Fin.ne_of_lt Fin.castSucc_lt_succ, rfl⟩
  have hcomb : ∀ β ∈ (rootSystemA ℓ).Φ,
      β ∈ AddSubmonoid.closure (baseA ℓ) ∨ -β ∈ AddSubmonoid.closure (baseA ℓ) := by
    rintro _ ⟨i, j, hij, rfl⟩
    rcases lt_or_gt_of_ne hij with h | h
    · exact Or.inl (rootVecA_mem_closure_baseA h)
    · right
      have hneg : -rootVecA ℓ i j = rootVecA ℓ j i := by apply Subtype.ext; simp [rootVecA]
      rw [hneg]; exact rootVecA_mem_closure_baseA h
  have hspan : Submodule.span ℝ (baseA ℓ) = ⊤ := by
    rw [eq_top_iff, ← (rootSystemA ℓ).span_eq_top, Submodule.span_le]
    intro β hβ
    have hle : AddSubmonoid.closure (baseA ℓ) ≤ (Submodule.span ℝ (baseA ℓ)).toAddSubmonoid :=
      AddSubmonoid.closure_le.mpr Submodule.subset_span
    rcases hcomb β hβ with h | h
    · exact hle h
    · simpa using (Submodule.span ℝ (baseA ℓ)).neg_mem (hle h)
  have hli : LinearIndepOn ℝ (fun x : subspaceA ℓ => x) (baseA ℓ) := by
    have hli_f : LinearIndependent ℝ (simpleRootA ℓ) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hcoord : ∀ k : Fin (ℓ + 1), (∑ i : Fin ℓ, g i • simpleRootA ℓ i).1 k = 0 := fun k => by
        rw [hg]; rfl
      -- Prove `g i = 0` by strong induction on `i.1`!
      have hzero : ∀ m : ℕ, ∀ (hm : m < ℓ), g ⟨m, hm⟩ = 0 := by
        intro m
        induction m with
        | zero =>
          intro h0
          have hc := hcoord 0
          simp only [Submodule.coe_sum, SetLike.val_smul, simpleRootA, rootVecA,
            euclideanSpace_sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, stdVec_apply] at hc
          rw [Finset.sum_eq_single (⟨0, h0⟩ : Fin ℓ)] at hc
          · have h1 : (0 : Fin (ℓ + 1)) = (⟨0, h0⟩ : Fin ℓ).castSucc := rfl
            have h2 : (0 : Fin (ℓ + 1)) ≠ (⟨0, h0⟩ : Fin ℓ).succ := (Fin.succ_ne_zero _).symm
            rw [if_pos h1, if_neg h2] at hc; linarith
          · intro j _ hj
            have h1 : (0 : Fin (ℓ + 1)) ≠ j.castSucc := fun h => hj (Fin.ext (congrArg Fin.val h).symm)
            have h2 : (0 : Fin (ℓ + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
            simp [h1, h2]
          · intro h; exact absurd (Finset.mem_univ _) h
        | succ m ih =>
          intro hm
          have hc := hcoord ⟨m + 1, by omega⟩
          simp only [Submodule.coe_sum, SetLike.val_smul, simpleRootA, rootVecA,
            euclideanSpace_sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, stdVec_apply] at hc
          have hprev : g ⟨m, by omega⟩ = 0 := ih (by omega)
          rw [Finset.sum_eq_single (⟨m + 1, hm⟩ : Fin ℓ)] at hc
          · have hne : (⟨m + 1, by omega⟩ : Fin (ℓ + 1)) ≠ (⟨m + 1, hm⟩ : Fin ℓ).succ :=
              fun h => by have := congrArg Fin.val h; simp at this
            have heq : (⟨m + 1, by omega⟩ : Fin (ℓ + 1)) = (⟨m + 1, hm⟩ : Fin ℓ).castSucc := rfl
            rw [if_pos heq, if_neg hne] at hc; linarith
          · intro j _ hj
            by_cases hj' : j = ⟨m, by omega⟩
            · subst hj'; simp [hprev]
            · have h1 : (⟨m + 1, by omega⟩ : Fin (ℓ + 1)) ≠ j.castSucc :=
                fun h => hj (Fin.ext (congrArg Fin.val h).symm)
              have h2 : (⟨m + 1, by omega⟩ : Fin (ℓ + 1)) ≠ j.succ :=
                fun h => hj' (Fin.ext (by
                  have h' := congrArg Fin.val h
                  simp only [Fin.val_mk, Fin.val_succ] at h' ⊢
                  omega))
              simp [h1, h2]
          · intro h; exact absurd (Finset.mem_univ _) h
      intro i; exact hzero i.1 i.2
    rw [baseA]
    exact linearIndepOn_id_range_iff (simpleRootA_injective ℓ) |>.mpr hli_f
  exact ⟨hsub, hli, hspan, hcomb⟩

/-- Canonical ordering `Fin ℓ ≃ baseA ℓ`. -/
def baseAOrd (ℓ : ℕ) : Fin ℓ ≃ baseA ℓ :=
  Equiv.ofBijective (fun i => ⟨simpleRootA ℓ i, ⟨i, rfl⟩⟩)
    ⟨fun i j h => simpleRootA_injective ℓ (congrArg Subtype.val h),
     fun ⟨_, i, hi⟩ => ⟨i, Subtype.ext hi⟩⟩

lemma rootSystemA_orderedCartanMatrix (ℓ : ℕ) :
    (rootSystemA ℓ).orderedCartanMatrix (rootSystemA_isBase ℓ) (baseAOrd ℓ) =
      (TauCeti.DynkinType.A ℓ).cartanMatrix := by
  ext i j
  apply Int.cast_injective (α := ℝ)
  rw [(rootSystemA ℓ).orderedCartanMatrix_cast]
  change cartanBracket (simpleRootA ℓ i) (simpleRootA ℓ j) = ((CartanMatrix.A ℓ i j : ℤ) : ℝ)
  rw [cartanBracket, simpleRootA, simpleRootA, inner_rootVecA_self (Fin.ne_of_lt Fin.castSucc_lt_succ),
    inner_rootVecA]
  simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> (try omega) <;> norm_num

lemma rootSystemA_isIrreducible {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : (rootSystemA ℓ).IsIrreducible := by
  rw [(rootSystemA ℓ).isIrreducible_iff_coxeterGraph_connected (rootSystemA_isBase ℓ)]
  have : Nonempty (baseA ℓ) := ⟨⟨simpleRootA ℓ ⟨0, hℓ⟩, ⟨⟨0, hℓ⟩, rfl⟩⟩⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  let ord := baseAOrd ℓ
  have hstep : ∀ (a b : Fin ℓ), a.1 + 1 = b.1 →
      ((rootSystemA ℓ).coxeterGraph (rootSystemA_isBase ℓ)).Adj (ord a) (ord b) := by
    intro a b hab
    refine ⟨ord.injective.ne (fun h => by subst h; omega), ?_⟩
    change ⟪simpleRootA ℓ a, simpleRootA ℓ b⟫ ≠ 0
    rw [simpleRootA, simpleRootA, inner_rootVecA]
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> (try omega) <;> norm_num
  have hreach_le : ∀ d : ℕ, ∀ (a b : Fin ℓ), b.1 = a.1 + d →
      ((rootSystemA ℓ).coxeterGraph (rootSystemA_isBase ℓ)).Reachable (ord a) (ord b) := by
    intro d
    induction d with
    | zero =>
      intro a b hab; have : a = b := Fin.ext (by omega); subst this; exact SimpleGraph.Reachable.refl _
    | succ d ih =>
      intro a b hab
      let m : Fin ℓ := ⟨a.1 + d, by omega⟩
      exact (ih a m rfl).trans (hstep m b (by simp [m]; omega)).reachable
  rcases le_total (ord.symm u).1 (ord.symm v).1 with h | h
  · simpa using hreach_le ((ord.symm v).1 - (ord.symm u).1) (ord.symm u) (ord.symm v) (by omega)
  · have hrev : ((rootSystemA ℓ).coxeterGraph (rootSystemA_isBase ℓ)).Reachable v u := by
      simpa using hreach_le ((ord.symm u).1 - (ord.symm v).1) (ord.symm v) (ord.symm u) (by omega)
    exact hrev.symm

theorem rootSystemA_dynkinType {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (rootSystemA ℓ).dynkinType (rootSystemA_isIrreducible hℓ) = .A ℓ :=
  ((rootSystemA ℓ).dynkinType_eq_iff (rootSystemA_isIrreducible hℓ) (rootSystemA_isBase ℓ)
    (show (TauCeti.DynkinType.A ℓ).Valid from hℓ)).mpr
    ⟨baseAOrd ℓ, rootSystemA_orderedCartanMatrix ℓ⟩

theorem rootSystemA_posRoots_eq (ℓ : ℕ) :
    (rootSystemA ℓ).posRoots (baseA ℓ) =
      {v : subspaceA ℓ | ∃ i j : Fin (ℓ + 1), i < j ∧ v = rootVecA ℓ i j} := by
  ext v
  constructor
  · rintro ⟨⟨i, j, hij, rfl⟩, hcl⟩
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, h, rfl⟩
    · exfalso
      have hneg : -rootVecA ℓ i j = rootVecA ℓ j i := by apply Subtype.ext; simp [rootVecA]
      exact Set.disjoint_left.mp ((rootSystemA ℓ).posRoots_disjoint_negRoots (rootSystemA_isBase ℓ))
        ⟨⟨i, j, hij, rfl⟩, hcl⟩ ⟨⟨i, j, hij, rfl⟩, hneg ▸ rootVecA_mem_closure_baseA h⟩
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨⟨i, j, Fin.ne_of_lt hij, rfl⟩, rootVecA_mem_closure_baseA hij⟩

theorem rootSystemA_posRoots_ncard (ℓ : ℕ) :
    ((rootSystemA ℓ).posRoots (baseA ℓ)).ncard = Nat.choose (ℓ + 1) 2 := by
  rw [rootSystemA_posRoots_eq]
  let S : Finset (Fin (ℓ + 1) × Fin (ℓ + 1)) := Finset.univ.filter fun p => p.1 < p.2
  have heq : {v : subspaceA ℓ | ∃ i j : Fin (ℓ + 1), i < j ∧ v = rootVecA ℓ i j} =
      (fun p : Fin (ℓ + 1) × Fin (ℓ + 1) => rootVecA ℓ p.1 p.2) '' (S : Set _) := by
    ext v; simp [S, eq_comm]
  rw [heq]
  have hinj : Set.InjOn (fun p : Fin (ℓ + 1) × Fin (ℓ + 1) => rootVecA ℓ p.1 p.2) (S : Set _) := by
    rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ h
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    have h' : rootVecA ℓ i₁ j₁ = rootVecA ℓ i₂ j₂ := h
    have h1 : (rootVecA ℓ i₁ j₁).1 i₁ = 1 := by simp [rootVecA, Fin.ne_of_lt h₁]
    have h2 : (rootVecA ℓ i₂ j₂).1 i₁ = 1 := by rw [← h']; exact h1
    simp only [rootVecA, PiLp.sub_apply, stdVec_apply] at h2
    have hi : i₁ = i₂ := by by_contra hne; simp only [hne, ↓reduceIte, zero_sub] at h2; split_ifs at h2 <;> norm_num at h2
    subst hi
    have h3 : (rootVecA ℓ i₁ j₁).1 j₁ = -1 := by simp [rootVecA, (Fin.ne_of_lt h₁).symm]
    have h4 : (rootVecA ℓ i₁ j₂).1 j₁ = -1 := by rw [← h']; exact h3
    simp only [rootVecA, PiLp.sub_apply, stdVec_apply] at h4
    have hj : j₁ = j₂ := by
      by_contra hne; simp only [hne, ↓reduceIte, sub_zero] at h4; split_ifs at h4 <;> norm_num at h4
    subst hj; rfl
  rw [Set.InjOn.ncard_image hinj, Set.ncard_coe_finset]
  -- Count `|{ (i, j) : Fin (ℓ+1) × Fin (ℓ+1) | i < j }| = choose (ℓ+1) 2`:
  have hbij : S.card = (Finset.powersetCard 2 (Finset.univ : Finset (Fin (ℓ + 1)))).card := by
    refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin (ℓ + 1)))) ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [Finset.mem_powersetCard, Finset.card_pair (Fin.ne_of_lt hp)]
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset _) := heq ▸ Finset.mem_insert_self _ _
      have h2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset _) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exfalso; exact Fin.ne_of_lt hp₁ (h1.trans h2.symm)
      · exact Prod.ext h1 h2
      · exfalso; have := hp₁.trans (h2.symm ▸ hp₂); rw [h1] at this; exact lt_irrefl _ this
      · exfalso; exact Fin.ne_of_lt hp₁ (h1.trans h2.symm)
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Coordinate permutation linear equivalence on `subspaceA ℓ`. -/
def permEquivA (ℓ : ℕ) (π : Equiv.Perm (Fin (ℓ + 1))) : subspaceA ℓ ≃ₗ[ℝ] subspaceA ℓ where
  toFun x := ⟨WithLp.toLp 2 (fun i => x.1 (π.symm i)), by
    rw [mem_subspaceA_iff]
    change ∑ i : Fin (ℓ + 1), x.1 (π.symm i) = 0
    rw [Equiv.sum_comp π.symm (fun i => x.1 i)]
    exact (mem_subspaceA_iff x.1).mp x.2⟩
  invFun x := ⟨WithLp.toLp 2 (fun i => x.1 (π i)), by
    rw [mem_subspaceA_iff]
    change ∑ i : Fin (ℓ + 1), x.1 (π i) = 0
    rw [Equiv.sum_comp π (fun i => x.1 i)]
    exact (mem_subspaceA_iff x.1).mp x.2⟩
  map_add' x y := by apply Subtype.ext; ext i; rfl
  map_smul' c x := by apply Subtype.ext; ext i; rfl
  left_inv x := by apply Subtype.ext; ext i; simp
  right_inv x := by apply Subtype.ext; ext i; simp

lemma permEquivA_rootVecA (ℓ : ℕ) (π : Equiv.Perm (Fin (ℓ + 1))) (i j : Fin (ℓ + 1)) :
    permEquivA ℓ π (rootVecA ℓ i j) = rootVecA ℓ (π i) (π j) := by
  apply Subtype.ext; ext k
  change (stdVec (ℓ + 1) i (π.symm k) - stdVec (ℓ + 1) j (π.symm k)) =
    stdVec (ℓ + 1) (π i) k - stdVec (ℓ + 1) (π j) k
  simp only [stdVec_apply, Equiv.symm_apply_eq]

lemma permEquivA_swap (ℓ : ℕ) {i j : Fin (ℓ + 1)} (hij : i ≠ j) :
    permEquivA ℓ (Equiv.swap i j) = reflectionEquiv (rootVecA ℓ i j) := by
  apply LinearEquiv.ext; intro x
  apply Subtype.ext; ext k
  rw [reflectionEquiv_apply, reflection_apply, cartanBracket, inner_rootVecA_self hij]
  have hin : ⟪x, rootVecA ℓ i j⟫ = x.1 i - x.1 j := by
    change ⟪x.1, stdVec (ℓ + 1) i - stdVec (ℓ + 1) j⟫ = _
    rw [inner_sub_right, inner_stdVec_right, inner_stdVec_right]
  rw [hin]
  change x.1 (Equiv.swap i j k) = x.1 k - (2 * (x.1 i - x.1 j) / 2) * (stdVec (ℓ + 1) i k - stdVec (ℓ + 1) j k)
  by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [hij.symm]
    · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]

/-- **Table 1 / §12.1**: `W(A_ℓ) ≃* S_{ℓ+1}` (and `|W(A_ℓ)| = (ℓ + 1)!`). -/
theorem rootSystemA_weylGroup_equiv (ℓ : ℕ) :
    Nonempty ((rootSystemA ℓ).weylGroup ≃* Equiv.Perm (Fin (ℓ + 1))) := by
  let ψ : Equiv.Perm (Fin (ℓ + 1)) →* (subspaceA ℓ ≃ₗ[ℝ] subspaceA ℓ) :=
    { toFun := permEquivA ℓ
      map_one' := LinearEquiv.ext fun x => Subtype.ext (by ext i; rfl)
      map_mul' := fun π₁ π₂ => LinearEquiv.ext fun x => Subtype.ext (by ext i; rfl) }
  have hψ_inj : Function.Injective ψ := by
    intro π₁ π₂ h
    apply Equiv.ext; intro i
    by_cases hℓ : ℓ = 0
    · subst hℓ; exact Fin.ext (by omega)
    · have hex : ∃ j : Fin (ℓ + 1), j ≠ i := by
        by_cases hi : i = 0
        · exact ⟨⟨1, by omega⟩, by subst hi; simp [Fin.ext_iff]⟩
        · exact ⟨0, Ne.symm hi⟩
      obtain ⟨j, hji⟩ := hex
      have hroot := congrArg (fun f : subspaceA ℓ ≃ₗ[ℝ] subspaceA ℓ => f (rootVecA ℓ i j)) h
      change permEquivA ℓ π₁ (rootVecA ℓ i j) = permEquivA ℓ π₂ (rootVecA ℓ i j) at hroot
      rw [permEquivA_rootVecA, permEquivA_rootVecA] at hroot
      have hval := congrArg (fun v : subspaceA ℓ => v.1 (π₁ i)) hroot
      simp only [rootVecA, PiLp.sub_apply, stdVec_apply, ↓reduceIte,
        show π₁ i ≠ π₁ j from π₁.injective.ne hji.symm, sub_zero] at hval
      by_contra hne
      simp only [hne, ↓reduceIte, zero_sub] at hval
      split_ifs at hval <;> norm_num at hval
  have hrange : ψ.range = (rootSystemA ℓ).weylGroup := by
    apply le_antisymm
    · rintro _ ⟨π, rfl⟩
      -- Every permutation is a product of transpositions `Equiv.swap i j` (`i ≠ j`), each in `W(A_ℓ)`!
      induction π using Equiv.Perm.swap_induction_on with
      | one => rw [map_one]; exact Subgroup.one_mem _
      | swap_mul f x y hxy ih =>
        rw [map_mul]
        refine Subgroup.mul_mem _ ?_ ih
        change permEquivA ℓ (Equiv.swap x y) ∈ (rootSystemA ℓ).weylGroup
        rw [permEquivA_swap ℓ hxy]
        exact (rootSystemA ℓ).reflectionEquiv_mem_weylGroup ⟨x, y, hxy, rfl⟩
    · rw [HumphreysRootSystem.weylGroup, Subgroup.closure_le]
      rintro _ ⟨_, ⟨i, j, hij, rfl⟩, rfl⟩
      exact ⟨Equiv.swap i j, permEquivA_swap ℓ hij⟩
  exact ⟨((mulEquivRangeOfInjective ψ hψ_inj).trans (MulEquiv.subgroupCongr hrange)).symm⟩

theorem rootSystemA_weylGroup_card (ℓ : ℕ) :
    Nat.card (rootSystemA ℓ).weylGroup = (ℓ + 1).factorial := by
  obtain ⟨e⟩ := rootSystemA_weylGroup_equiv ℓ
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

end TypeA

/-! ## Type `B_ℓ` (`ℓ ≥ 2`, Humphreys §12.1, p. 64) and `C_ℓ = B_ℓ^∨` -/

section TypeBC

/-- **Type `B_ℓ` (`ℓ ≥ 2`)** (Humphreys §12.1, p. 64):
`Φ = {α ∈ I | (α, α) = 1 or 2} = {±ε_i} ∪ {±(ε_i ± ε_j) | i ≠ j}` in `ℝ^ℓ`. -/
def rootSystemB (ℓ : ℕ) : HumphreysRootSystem (EuclideanSpace ℝ (Fin ℓ)) where
  Φ := {x : EuclideanSpace ℝ (Fin ℓ) |
    (∃ z : Fin ℓ → ℤ, x = intLatticeVec z) ∧ (⟪x, x⟫ = 1 ∨ ⟪x, x⟫ = 2)}
  finite := by
    have hsub : {x : EuclideanSpace ℝ (Fin ℓ) |
        (∃ z : Fin ℓ → ℤ, x = intLatticeVec z) ∧ (⟪x, x⟫ = 1 ∨ ⟪x, x⟫ = 2)} ⊆
        intLatticeVec '' {z : Fin ℓ → ℤ | ∑ i : Fin ℓ, z i ^ 2 ≤ 2} := by
      rintro x ⟨⟨z, rfl⟩, hnorm⟩
      refine ⟨z, ?_, rfl⟩
      rw [inner_intLatticeVec_self] at hnorm
      rcases hnorm with h | h
      · have : ∑ i : Fin ℓ, z i ^ 2 = 1 := by exact_mod_cast h
        show ∑ i : Fin ℓ, z i ^ 2 ≤ 2; omega
      · have : ∑ i : Fin ℓ, z i ^ 2 = 2 := by exact_mod_cast h
        show ∑ i : Fin ℓ, z i ^ 2 ≤ 2; omega
    exact ((finite_int_sq_sum_le ℓ 2).image intLatticeVec).subset hsub
  span_eq_top := by
    rw [eq_top_iff]
    intro x _
    have hstd : ∀ i : Fin ℓ, stdVec ℓ i ∈ Submodule.span ℝ
        {x : EuclideanSpace ℝ (Fin ℓ) |
          (∃ z : Fin ℓ → ℤ, x = intLatticeVec z) ∧ (⟪x, x⟫ = 1 ∨ ⟪x, x⟫ = 2)} := by
      intro i
      refine Submodule.subset_span ⟨⟨fun k => if k = i then 1 else 0, ?_⟩, Or.inl ?_⟩
      · rw [intLatticeVec_single]; simp
      · rw [inner_stdVec]; simp
    have hx : x = ∑ i : Fin ℓ, x i • stdVec ℓ i := by
      ext k
      simp only [euclideanSpace_sum_apply, PiLp.smul_apply, smul_eq_mul, stdVec_apply]
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [hik.symm]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hx]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hstd i)
  zero_notMem := by
    rintro ⟨_, hnorm⟩; simp at hnorm
  reduced := by
    rintro x ⟨⟨z, rfl⟩, hx⟩ c ⟨⟨w, hw⟩, hcx⟩
    have hsq : ⟪c • intLatticeVec z, c • intLatticeVec z⟫ = c ^ 2 * ⟪intLatticeVec z, intLatticeVec z⟫ := by
      rw [real_inner_smul_left, real_inner_smul_right]; ring
    rw [hsq] at hcx
    -- `c^2 ∈ {1, 2, 1/2}`, and since `w = c • z` with `z, w ∈ ℤ^ℓ`, `c ∈ ℚ` forces `c^2 = 1`!
    have hc_rat : ∃ p q : ℤ, q ≠ 0 ∧ c = (p : ℝ) / (q : ℝ) := by
      have hex : ∃ i : Fin ℓ, z i ≠ 0 := by
        by_contra h; push Not at h
        have : intLatticeVec z = 0 := by ext i; simp [h i]
        rw [this, inner_zero_left] at hx; norm_num at hx
      obtain ⟨i, hi⟩ := hex
      have hwi : (w i : ℝ) = c * (z i : ℝ) := congrArg (fun v : EuclideanSpace ℝ (Fin ℓ) => v i) hw.symm
      refine ⟨w i, z i, hi, ?_⟩
      have hzi : (z i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hi
      field_simp [hzi]; linarith
    obtain ⟨p, q, hq, rfl⟩ := hc_rat
    have hqR : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
    rcases hx with h1 | h1 <;> rcases hcx with h2 | h2
    · have : ((p : ℝ) / (q : ℝ)) ^ 2 = 1 := by rw [h1, mul_one] at h2; exact h2
      exact sq_eq_one_iff.mp this
    · exfalso
      have hpq : p ^ 2 = 2 * q ^ 2 := by
        rw [h1, mul_one, div_pow, div_eq_iff (pow_ne_zero 2 hqR)] at h2
        exact_mod_cast h2
      exact hq (int_sq_eq_two_mul_sq_zero hpq).2
    · exfalso
      have hpq : q ^ 2 = 2 * p ^ 2 := by
        rw [h1, div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hqR)] at h2
        exact_mod_cast (by linarith : (q : ℝ) ^ 2 = 2 * (p : ℝ) ^ 2)
      exact hq (int_sq_eq_two_mul_sq_zero hpq).1
    · have : ((p : ℝ) / (q : ℝ)) ^ 2 = 1 := by rw [h1] at h2; linarith
      exact sq_eq_one_iff.mp this
  reflection_mapsTo := by
    rintro _ ⟨⟨z, rfl⟩, hz⟩ _ ⟨⟨w, rfl⟩, hw⟩
    refine ⟨?_, ?_⟩
    · -- `cartanBracket (intLatticeVec w) (intLatticeVec z) ∈ ℤ` since `⟪z, z⟫ ∈ {1, 2}`!
      rw [reflection_apply, cartanBracket, inner_intLatticeVec]
      rcases hz with h1 | h2
      · rw [h1, div_one]
        refine ⟨w - (2 * ∑ i, w i * z i) • z, ?_⟩
        rw [intLatticeVec_sub, intLatticeVec_smul]; push_cast; rfl
      · rw [h2, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
        refine ⟨w - (∑ i, w i * z i) • z, ?_⟩
        rw [intLatticeVec_sub, intLatticeVec_smul]
    · rw [reflection_inner]; exact hw
  pairing_int := by
    rintro _ ⟨⟨z, rfl⟩, hz⟩ _ ⟨⟨w, rfl⟩, _⟩
    rw [cartanBracket, inner_intLatticeVec]
    rcases hz with h1 | h2
    · exact ⟨2 * ∑ i, w i * z i, by rw [h1, div_one]; push_cast; rfl⟩
    · exact ⟨∑ i, w i * z i, by rw [h2, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]⟩

/-- Explicit root description of `B_ℓ`: `{±ε_i} ∪ {±(ε_i ± ε_j) | i ≠ j}`. -/
theorem rootSystemB_roots_eq (ℓ : ℕ) :
    (rootSystemB ℓ).Φ =
      {x : EuclideanSpace ℝ (Fin ℓ) |
        (∃ (i : Fin ℓ) (s : ℤ), (s = 1 ∨ s = -1) ∧ x = (s : ℝ) • stdVec ℓ i) ∨
        (∃ (i j : Fin ℓ) (s₁ s₂ : ℤ), i ≠ j ∧ (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
          x = (s₁ : ℝ) • stdVec ℓ i + (s₂ : ℝ) • stdVec ℓ j)} := by
  ext x
  constructor
  · rintro ⟨⟨z, rfl⟩, h1 | h2⟩
    · left
      have hsq : ∑ i : Fin ℓ, z i ^ 2 = 1 := by
        rw [inner_intLatticeVec_self] at h1; exact_mod_cast h1
      obtain ⟨i, s, hs, rfl⟩ := int_sq_sum_eq_one_iff.mp hsq
      exact ⟨i, s, hs, intLatticeVec_single i s⟩
    · right
      have hsq : ∑ i : Fin ℓ, z i ^ 2 = 2 := by
        rw [inner_intLatticeVec_self] at h2; exact_mod_cast h2
      obtain ⟨i, j, s₁, s₂, hij, hs₁, hs₂, rfl⟩ := int_sq_sum_eq_two_iff.mp hsq
      exact ⟨i, j, s₁, s₂, hij, hs₁, hs₂, intLatticeVec_pair i j s₁ s₂⟩
  · rintro (⟨i, s, hs, rfl⟩ | ⟨i, j, s₁, s₂, hij, hs₁, hs₂, rfl⟩)
    · refine ⟨⟨fun k => if k = i then s else 0, (intLatticeVec_single i s).symm⟩, Or.inl ?_⟩
      rw [real_inner_smul_left, real_inner_smul_right, inner_stdVec]
      simp only [↓reduceIte, mul_one]; rcases hs with rfl | rfl <;> norm_num
    · refine ⟨⟨fun k => (if k = i then s₁ else 0) + (if k = j then s₂ else 0),
        (intLatticeVec_pair i j s₁ s₂).symm⟩, Or.inr ?_⟩
      rw [inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec]
      simp only [↓reduceIte, hij, hij.symm]
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> norm_num

/-- Simple roots of `B_ℓ` (`ℓ ≥ 1`): `α_i = ε_i - ε_{i+1}` (`i < ℓ - 1`), `α_{ℓ-1} = ε_{ℓ-1}`. -/
def simpleRootB (ℓ : ℕ) (i : Fin ℓ) : EuclideanSpace ℝ (Fin ℓ) :=
  if h : i.1 + 1 < ℓ then stdVec ℓ i - stdVec ℓ ⟨i.1 + 1, h⟩ else stdVec ℓ i

def baseB (ℓ : ℕ) : Set (EuclideanSpace ℝ (Fin ℓ)) :=
  Set.range (simpleRootB ℓ)

lemma simpleRootB_injective (ℓ : ℕ) : Function.Injective (simpleRootB ℓ) := by
  intro i j h
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin ℓ) => v i) h
  have h1 : simpleRootB ℓ i i = 1 := by
    unfold simpleRootB; split_ifs with hlt
    · simp [show i ≠ ⟨i.1 + 1, hlt⟩ from fun h => by have := congrArg Fin.val h; simp at this]
    · simp
  rw [h1] at hi
  by_contra hij
  unfold simpleRootB at hi
  split_ifs at hi with hlt
  · simp [hij] at hi; split_ifs at hi <;> norm_num at hi
  · simp [hij] at hi

lemma stdVec_mem_closure_baseB {ℓ : ℕ} (i : Fin ℓ) :
    stdVec ℓ i ∈ AddSubmonoid.closure (baseB ℓ) := by
  have hdown : ∀ d : ℕ, ∀ (k : Fin ℓ), k.1 + d + 1 = ℓ →
      stdVec ℓ k ∈ AddSubmonoid.closure (baseB ℓ) := by
    intro d
    induction d with
    | zero =>
      intro k hk
      have heq : stdVec ℓ k = simpleRootB ℓ k := by
        unfold simpleRootB; rw [dif_neg (by omega)]
      rw [heq]; exact AddSubmonoid.subset_closure ⟨k, rfl⟩
    | succ d ih =>
      intro k hk
      let k' : Fin ℓ := ⟨k.1 + 1, by omega⟩
      have h1 : stdVec ℓ k' ∈ AddSubmonoid.closure (baseB ℓ) := ih k' (by simp [k']; omega)
      have h2 : stdVec ℓ k - stdVec ℓ k' ∈ AddSubmonoid.closure (baseB ℓ) := by
        have heq : stdVec ℓ k - stdVec ℓ k' = simpleRootB ℓ k := by
          unfold simpleRootB; rw [dif_pos (by omega : k.1 + 1 < ℓ)]
        rw [heq]; exact AddSubmonoid.subset_closure ⟨k, rfl⟩
      have hadd : stdVec ℓ k = (stdVec ℓ k - stdVec ℓ k') + stdVec ℓ k' := by abel
      rw [hadd]; exact AddSubmonoid.add_mem _ h2 h1
  exact hdown (ℓ - 1 - i.1) i (by omega)

lemma stdVec_sub_mem_closure_baseB {ℓ : ℕ} {i j : Fin ℓ} (hij : i < j) :
    stdVec ℓ i - stdVec ℓ j ∈ AddSubmonoid.closure (baseB ℓ) := by
  have htel : ∀ d : ℕ, ∀ (a b : Fin ℓ), b.1 = a.1 + d + 1 →
      stdVec ℓ a - stdVec ℓ b ∈ AddSubmonoid.closure (baseB ℓ) := by
    intro d
    induction d with
    | zero =>
      intro a b hab
      have heq : stdVec ℓ a - stdVec ℓ b = simpleRootB ℓ a := by
        unfold simpleRootB; rw [dif_pos (by omega : a.1 + 1 < ℓ)]
        congr 1; congr 1; exact Fin.ext (by simp; omega)
      rw [heq]; exact AddSubmonoid.subset_closure ⟨a, rfl⟩
    | succ d ih =>
      intro a b hab
      let m : Fin ℓ := ⟨a.1 + d + 1, by omega⟩
      have h1 := ih a m rfl
      have h2 : stdVec ℓ m - stdVec ℓ b ∈ AddSubmonoid.closure (baseB ℓ) := by
        have heq : stdVec ℓ m - stdVec ℓ b = simpleRootB ℓ m := by
          unfold simpleRootB; rw [dif_pos (by simp [m]; omega)]
          congr 1; congr 1; exact Fin.ext (by simp [m]; omega)
        rw [heq]; exact AddSubmonoid.subset_closure ⟨m, rfl⟩
      have hadd : stdVec ℓ a - stdVec ℓ b = (stdVec ℓ a - stdVec ℓ m) + (stdVec ℓ m - stdVec ℓ b) := by abel
      rw [hadd]; exact AddSubmonoid.add_mem _ h1 h2
  exact htel (j.1 - i.1 - 1) i j (by have : i.1 < j.1 := hij; omega)

lemma rootSystemB_isBase (ℓ : ℕ) : (rootSystemB ℓ).IsBase (baseB ℓ) := by
  have hsub : baseB ℓ ⊆ (rootSystemB ℓ).Φ := by
    rintro _ ⟨i, rfl⟩
    rw [rootSystemB_roots_eq]
    unfold simpleRootB; split_ifs with hlt
    · right
      refine ⟨i, ⟨i.1 + 1, hlt⟩, 1, -1, fun h => by have := congrArg Fin.val h; simp at this,
        Or.inl rfl, Or.inr rfl, ?_⟩
      simp [sub_eq_add_neg]
    · left; exact ⟨i, 1, Or.inl rfl, by simp⟩
  have hcomb : ∀ β ∈ (rootSystemB ℓ).Φ,
      β ∈ AddSubmonoid.closure (baseB ℓ) ∨ -β ∈ AddSubmonoid.closure (baseB ℓ) := by
    intro β hβ
    rw [rootSystemB_roots_eq] at hβ
    rcases hβ with ⟨i, s, hs, rfl⟩ | ⟨i, j, s₁, s₂, hij, hs₁, hs₂, rfl⟩
    · rcases hs with rfl | rfl
      · left; simpa using stdVec_mem_closure_baseB i
      · right; simpa using stdVec_mem_closure_baseB i
    · rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
      · left; simpa using AddSubmonoid.add_mem _ (stdVec_mem_closure_baseB i) (stdVec_mem_closure_baseB j)
      · rcases lt_or_gt_of_ne hij with h | h
        · left; simpa [sub_eq_add_neg] using stdVec_sub_mem_closure_baseB h
        · right; simpa [sub_eq_add_neg, add_comm] using stdVec_sub_mem_closure_baseB h
      · rcases lt_or_gt_of_ne hij with h | h
        · right; simpa [sub_eq_add_neg, add_comm] using stdVec_sub_mem_closure_baseB h
        · left; simpa [sub_eq_add_neg, add_comm] using stdVec_sub_mem_closure_baseB h
      · right
        simpa [add_comm] using AddSubmonoid.add_mem _ (stdVec_mem_closure_baseB i) (stdVec_mem_closure_baseB j)
  have hspan : Submodule.span ℝ (baseB ℓ) = ⊤ := by
    rw [eq_top_iff, ← (rootSystemB ℓ).span_eq_top, Submodule.span_le]
    intro β hβ
    have hle : AddSubmonoid.closure (baseB ℓ) ≤ (Submodule.span ℝ (baseB ℓ)).toAddSubmonoid :=
      AddSubmonoid.closure_le.mpr Submodule.subset_span
    rcases hcomb β hβ with h | h
    · exact hle h
    · simpa using (Submodule.span ℝ (baseB ℓ)).neg_mem (hle h)
  have hli : LinearIndepOn ℝ (fun x : EuclideanSpace ℝ (Fin ℓ) => x) (baseB ℓ) := by
    have htop : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin ℓ))) ≤ Submodule.span ℝ (Set.range (simpleRootB ℓ)) := by
      rw [← baseB, hspan]
    have hcard : Fintype.card (Fin ℓ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin ℓ)) := by
      rw [finrank_euclideanSpace_fin, Fintype.card_fin]
    have hli_f : LinearIndependent ℝ (simpleRootB ℓ) :=
      linearIndependent_of_top_le_span_of_card_eq_finrank htop hcard
    rw [baseB]
    exact (linearIndepOn_id_range_iff (simpleRootB_injective ℓ)).mpr hli_f
  exact ⟨hsub, hli, hspan, hcomb⟩

def baseBOrd (ℓ : ℕ) : Fin ℓ ≃ baseB ℓ :=
  Equiv.ofBijective (fun i => ⟨simpleRootB ℓ i, ⟨i, rfl⟩⟩)
    ⟨fun i j h => simpleRootB_injective ℓ (congrArg Subtype.val h),
     fun ⟨_, i, hi⟩ => ⟨i, Subtype.ext hi⟩⟩

lemma rootSystemB_orderedCartanMatrix (ℓ : ℕ) :
    (rootSystemB ℓ).orderedCartanMatrix (rootSystemB_isBase ℓ) (baseBOrd ℓ) =
      (TauCeti.DynkinType.B ℓ).cartanMatrix := by
  ext i j
  apply Int.cast_injective (α := ℝ)
  rw [(rootSystemB ℓ).orderedCartanMatrix_cast]
  change cartanBracket (simpleRootB ℓ i) (simpleRootB ℓ j) = ((CartanMatrix.B ℓ i j : ℤ) : ℝ)
  rw [cartanBracket]
  unfold simpleRootB
  split_ifs with hi hj
  · rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec]
    simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> (try omega) <;> norm_num
  · rw [inner_sub_left, inner_stdVec, inner_stdVec, inner_stdVec]
    simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> (try omega) <;> norm_num
  · rw [inner_sub_right, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec]
    simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> (try omega) <;> norm_num
  · rw [inner_stdVec, inner_stdVec]
    simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> (try omega) <;> norm_num

lemma rootSystemB_isIrreducible {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : (rootSystemB ℓ).IsIrreducible := by
  rw [(rootSystemB ℓ).isIrreducible_iff_coxeterGraph_connected (rootSystemB_isBase ℓ)]
  have : Nonempty (baseB ℓ) := ⟨⟨simpleRootB ℓ ⟨0, hℓ⟩, ⟨⟨0, hℓ⟩, rfl⟩⟩⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  let ord := baseBOrd ℓ
  have hstep : ∀ (a b : Fin ℓ), a.1 + 1 = b.1 →
      ((rootSystemB ℓ).coxeterGraph (rootSystemB_isBase ℓ)).Adj (ord a) (ord b) := by
    intro a b hab
    refine ⟨ord.injective.ne (fun h => by subst h; omega), ?_⟩
    change ⟪simpleRootB ℓ a, simpleRootB ℓ b⟫ ≠ 0
    unfold simpleRootB
    have ha : a.1 + 1 < ℓ := by omega
    rw [dif_pos ha]
    split_ifs with hb
    · rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec]
      simp only [Fin.ext_iff]; split_ifs <;> (try omega) <;> norm_num
    · rw [inner_sub_left, inner_stdVec, inner_stdVec]
      simp only [Fin.ext_iff]; split_ifs <;> (try omega) <;> norm_num
  have hreach_le : ∀ d : ℕ, ∀ (a b : Fin ℓ), b.1 = a.1 + d →
      ((rootSystemB ℓ).coxeterGraph (rootSystemB_isBase ℓ)).Reachable (ord a) (ord b) := by
    intro d
    induction d with
    | zero => intro a b hab; have : a = b := Fin.ext (by omega); subst this; exact SimpleGraph.Reachable.refl _
    | succ d ih =>
      intro a b hab
      let m : Fin ℓ := ⟨a.1 + d, by omega⟩
      exact (ih a m rfl).trans (hstep m b (by simp [m]; omega)).reachable
  rcases le_total (ord.symm u).1 (ord.symm v).1 with h | h
  · simpa using hreach_le ((ord.symm v).1 - (ord.symm u).1) (ord.symm u) (ord.symm v) (by omega)
  · have hrev : ((rootSystemB ℓ).coxeterGraph (rootSystemB_isBase ℓ)).Reachable v u := by
      simpa using hreach_le ((ord.symm u).1 - (ord.symm v).1) (ord.symm v) (ord.symm u) (by omega)
    exact hrev.symm

theorem rootSystemB_dynkinType {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (rootSystemB ℓ).dynkinType (rootSystemB_isIrreducible (by omega)) = .B ℓ :=
  ((rootSystemB ℓ).dynkinType_eq_iff (rootSystemB_isIrreducible (by omega)) (rootSystemB_isBase ℓ)
    (show (TauCeti.DynkinType.B ℓ).Valid from hℓ)).mpr
    ⟨baseBOrd ℓ, rootSystemB_orderedCartanMatrix ℓ⟩

theorem rootSystemB_posRoots_eq (ℓ : ℕ) :
    (rootSystemB ℓ).posRoots (baseB ℓ) =
      {x : EuclideanSpace ℝ (Fin ℓ) |
        (∃ i : Fin ℓ, x = stdVec ℓ i) ∨
        (∃ i j : Fin ℓ, i < j ∧ (x = stdVec ℓ i - stdVec ℓ j ∨ x = stdVec ℓ i + stdVec ℓ j))} := by
  ext x
  have hdisj := (rootSystemB ℓ).posRoots_disjoint_negRoots (rootSystemB_isBase ℓ)
  constructor
  · rintro ⟨hxΦ, hcl⟩
    have hx := (rootSystemB_roots_eq ℓ) ▸ hxΦ
    rcases hx with ⟨i, s, hs, rfl⟩ | ⟨i, j, s₁, s₂, hij, hs₁, hs₂, rfl⟩
    · rcases hs with rfl | rfl
      · left; exact ⟨i, by simp⟩
      · exfalso
        exact Set.disjoint_left.mp hdisj ⟨hxΦ, hcl⟩
          ⟨hxΦ, by simpa using stdVec_mem_closure_baseB i⟩
    · rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
      · right
        rcases lt_or_gt_of_ne hij with h | h
        · exact ⟨i, j, h, Or.inr (by simp)⟩
        · exact ⟨j, i, h, Or.inr (by simp [add_comm])⟩
      · rcases lt_or_gt_of_ne hij with h | h
        · right; exact ⟨i, j, h, Or.inl (by simp [sub_eq_add_neg])⟩
        · exfalso
          exact Set.disjoint_left.mp hdisj ⟨hxΦ, hcl⟩
            ⟨hxΦ, by simpa [sub_eq_add_neg, add_comm] using stdVec_sub_mem_closure_baseB h⟩
      · rcases lt_or_gt_of_ne hij with h | h
        · exfalso
          exact Set.disjoint_left.mp hdisj ⟨hxΦ, hcl⟩
            ⟨hxΦ, by simpa [sub_eq_add_neg, add_comm] using stdVec_sub_mem_closure_baseB h⟩
        · right; exact ⟨j, i, h, Or.inl (by simp [sub_eq_add_neg, add_comm])⟩
      · exfalso
        exact Set.disjoint_left.mp hdisj ⟨hxΦ, hcl⟩
          ⟨hxΦ, by simpa [add_comm] using AddSubmonoid.add_mem _ (stdVec_mem_closure_baseB i) (stdVec_mem_closure_baseB j)⟩
  · rintro (⟨i, rfl⟩ | ⟨i, j, hij, rfl | rfl⟩)
    · exact ⟨(rootSystemB_roots_eq ℓ).symm ▸ Or.inl ⟨i, 1, Or.inl rfl, by simp⟩,
        stdVec_mem_closure_baseB i⟩
    · exact ⟨(rootSystemB_roots_eq ℓ).symm ▸ Or.inr ⟨i, j, 1, -1, Fin.ne_of_lt hij, Or.inl rfl, Or.inr rfl, by simp [sub_eq_add_neg]⟩,
        stdVec_sub_mem_closure_baseB hij⟩
    · exact ⟨(rootSystemB_roots_eq ℓ).symm ▸ Or.inr ⟨i, j, 1, 1, Fin.ne_of_lt hij, Or.inl rfl, Or.inl rfl, by simp⟩,
        AddSubmonoid.add_mem _ (stdVec_mem_closure_baseB i) (stdVec_mem_closure_baseB j)⟩

theorem rootSystemB_posRoots_ncard (ℓ : ℕ) :
    ((rootSystemB ℓ).posRoots (baseB ℓ)).ncard = ℓ ^ 2 := by
  rw [rootSystemB_posRoots_eq]
  -- Disjoint union of `S_1` (`ε_i`, size `ℓ`), `S_2` (`ε_i - ε_j`, `i < j`, size `C(ℓ,2)`), `S_3` (`ε_i + ε_j`, `i < j`, size `C(ℓ,2)`):
  let S₁ : Set (EuclideanSpace ℝ (Fin ℓ)) := Set.range (stdVec ℓ)
  let P : Finset (Fin ℓ × Fin ℓ) := Finset.univ.filter fun p => p.1 < p.2
  let S₂ : Set (EuclideanSpace ℝ (Fin ℓ)) := (fun p : Fin ℓ × Fin ℓ => stdVec ℓ p.1 - stdVec ℓ p.2) '' (P : Set _)
  let S₃ : Set (EuclideanSpace ℝ (Fin ℓ)) := (fun p : Fin ℓ × Fin ℓ => stdVec ℓ p.1 + stdVec ℓ p.2) '' (P : Set _)
  have hunion : {x : EuclideanSpace ℝ (Fin ℓ) |
      (∃ i : Fin ℓ, x = stdVec ℓ i) ∨
      (∃ i j : Fin ℓ, i < j ∧ (x = stdVec ℓ i - stdVec ℓ j ∨ x = stdVec ℓ i + stdVec ℓ j))} =
      S₁ ∪ (S₂ ∪ S₃) := by
    ext x
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, j, hij, rfl | rfl⟩)
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr (Or.inl ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩)
    · rintro (⟨i, rfl⟩ | ⟨⟨i, j⟩, hij, rfl⟩ | ⟨⟨i, j⟩, hij, rfl⟩)
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨i, j, (Finset.mem_filter.mp hij).2, Or.inl rfl⟩
      · exact Or.inr ⟨i, j, (Finset.mem_filter.mp hij).2, Or.inr rfl⟩
  rw [hunion]
  have hcardP : P.card = Nat.choose ℓ 2 := by
    have hbij : P.card = (Finset.powersetCard 2 (Finset.univ : Finset (Fin ℓ))).card := by
      refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin ℓ))) ?_ ?_ ?_
      · intro p hp
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp [Finset.mem_powersetCard, Finset.card_pair (Fin.ne_of_lt hp)]
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset _) := heq ▸ Finset.mem_insert_self _ _
        have h2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset _) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exfalso; exact Fin.ne_of_lt hp₁ (h1.trans h2.symm)
        · exact Prod.ext h1 h2
        · exfalso; have := hp₁.trans (h2.symm ▸ hp₂); rw [h1] at this; exact lt_irrefl _ this
        · exfalso; exact Fin.ne_of_lt hp₁ (h1.trans h2.symm)
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
        rcases lt_or_gt_of_ne hab with h | h
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, Finset.pair_comm b a⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have h1 : S₁.ncard = ℓ := by
    have hinj : Function.Injective (stdVec ℓ) := fun i j h => by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin ℓ) => v i) h
      simp at this; by_contra hij; simp [hij] at this
    dsimp only [S₁]
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin]
  have h2 : S₂.ncard = Nat.choose ℓ 2 := by
    have hinj : Set.InjOn (fun p : Fin ℓ × Fin ℓ => stdVec ℓ p.1 - stdVec ℓ p.2) (P : Set _) := by
      rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ h
      simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      have hv1 := congrArg (fun v : EuclideanSpace ℝ (Fin ℓ) => v i₁) h
      simp only [PiLp.sub_apply, stdVec_apply, ↓reduceIte, Fin.ne_of_lt h₁, sub_zero] at hv1
      have hi : i₁ = i₂ := by by_contra hne; simp [hne] at hv1; split_ifs at hv1 <;> norm_num at hv1
      subst hi
      have hv2 := congrArg (fun v : EuclideanSpace ℝ (Fin ℓ) => v j₁) h
      simp only [PiLp.sub_apply, stdVec_apply, ↓reduceIte, (Fin.ne_of_lt h₁).symm, zero_sub] at hv2
      have hj : j₁ = j₂ := by by_contra hne; simp [hne] at hv2
      subst hj; rfl
    dsimp only [S₂]
    rw [Set.InjOn.ncard_image hinj, Set.ncard_coe_finset, hcardP]
  have h3 : S₃.ncard = Nat.choose ℓ 2 := by
    have hinj : Set.InjOn (fun p : Fin ℓ × Fin ℓ => stdVec ℓ p.1 + stdVec ℓ p.2) (P : Set _) := by
      rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ h
      simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      have hv1 := congrArg (fun v : EuclideanSpace ℝ (Fin ℓ) => v i₁) h
      have hv2 := congrArg (fun v : EuclideanSpace ℝ (Fin ℓ) => v j₁) h
      simp only [PiLp.add_apply, stdVec_apply, ↓reduceIte, Fin.ne_of_lt h₁, (Fin.ne_of_lt h₁).symm,
        add_zero, zero_add] at hv1 hv2
      have hm1 : i₁ = i₂ ∨ i₁ = j₂ := by by_contra hc; push Not at hc; simp [hc.1, hc.2] at hv1
      have hm2 : j₁ = i₂ ∨ j₁ = j₂ := by by_contra hc; push Not at hc; simp [hc.1, hc.2] at hv2
      rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
      · exact absurd rfl (Fin.ne_of_lt h₁)
      · rfl
      · exfalso; exact lt_asymm h₁ h₂
      · exact absurd rfl (Fin.ne_of_lt h₁)
    dsimp only [S₃]
    rw [Set.InjOn.ncard_image hinj, Set.ncard_coe_finset, hcardP]
  have hd23 : Disjoint S₂ S₃ := Set.disjoint_left.mpr fun x hx2 hx3 => by
    rcases hx2 with ⟨⟨i₁, j₁⟩, h₁, rfl⟩
    rcases hx3 with ⟨⟨i₂, j₂⟩, h₂, heq⟩
    simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    have hv := congrArg (fun v : EuclideanSpace ℝ (Fin ℓ) => v j₁) heq
    simp only [PiLp.add_apply, PiLp.sub_apply, stdVec_apply, ↓reduceIte, (Fin.ne_of_lt h₁).symm, zero_sub] at hv
    split_ifs at hv <;> norm_num at hv
  have hd1 : Disjoint S₁ (S₂ ∪ S₃) := Set.disjoint_left.mpr fun x hx1 hx23 => by
    rcases hx1 with ⟨i, rfl⟩
    have hnorm1 : ⟪stdVec ℓ i, stdVec ℓ i⟫ = 1 := by rw [inner_stdVec]; simp
    rcases hx23 with ⟨⟨a, b⟩, hab, heq⟩ | ⟨⟨a, b⟩, hab, heq⟩
    · simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_univ, true_and] at hab
      change stdVec ℓ a - stdVec ℓ b = stdVec ℓ i at heq
      have hnorm2 : ⟪stdVec ℓ a - stdVec ℓ b, stdVec ℓ a - stdVec ℓ b⟫ = 2 := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec]
        simp [Fin.ne_of_lt hab, (Fin.ne_of_lt hab).symm]; norm_num
      rw [heq, hnorm1] at hnorm2; norm_num at hnorm2
    · simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_univ, true_and] at hab
      change stdVec ℓ a + stdVec ℓ b = stdVec ℓ i at heq
      have hnorm2 : ⟪stdVec ℓ a + stdVec ℓ b, stdVec ℓ a + stdVec ℓ b⟫ = 2 := by
        rw [inner_add_left, inner_add_right, inner_add_right, inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec]
        simp [Fin.ne_of_lt hab, (Fin.ne_of_lt hab).symm]; norm_num
      rw [heq, hnorm1] at hnorm2; norm_num at hnorm2
  rw [Set.ncard_union_eq hd1 (Set.finite_range _)
    ((P.finite_toSet.image _).union (P.finite_toSet.image _)),
    Set.ncard_union_eq hd23 (P.finite_toSet.image _) (P.finite_toSet.image _), h1, h2, h3]
  have hch : 2 * Nat.choose ℓ 2 = ℓ * (ℓ - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self ℓ).two_dvd
  cases ℓ with
  | zero => simp
  | succ m =>
    have hsq : (m + 1) ^ 2 = (m + 1) + (m + 1) * m := by ring
    have hm : m + 1 - 1 = m := by omega
    rw [hm] at hch
    omega

/-- Action of `S_ℓ` on `(Fin ℓ → ℤˣ)` by permuting coordinates: `(π · ε)_i = ε (π⁻¹ i)`. -/
def permSignAction (ℓ : ℕ) : Equiv.Perm (Fin ℓ) →* MulAut (Fin ℓ → ℤˣ) where
  toFun π :=
    { toFun := fun ε i => ε (π.symm i)
      invFun := fun ε i => ε (π i)
      left_inv := fun ε => funext fun i => by simp
      right_inv := fun ε => funext fun i => by simp
      map_mul' := fun _ _ => funext fun _ => rfl }
  map_one' := MulEquiv.ext fun _ => funext fun _ => rfl
  map_mul' π₁ π₂ := MulEquiv.ext fun _ => funext fun _ => rfl

/-- Linear action of `(Fin ℓ → ℤˣ) ⋊ S_ℓ` on `ℝ^ℓ` by signed coordinate permutations:
`⟨ε, π⟩ · x = (i ↦ ε_i * x_{π⁻¹ i})`. -/
def signedPermEquiv (ℓ : ℕ) (g : (Fin ℓ → ℤˣ) ⋊[permSignAction ℓ] Equiv.Perm (Fin ℓ)) :
    EuclideanSpace ℝ (Fin ℓ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin ℓ) where
  toFun x := WithLp.toLp 2 fun i => ((g.left i : ℤ) : ℝ) * x (g.right.symm i)
  invFun x := WithLp.toLp 2 fun i => ((g.left (g.right i) : ℤ) : ℝ) * x (g.right i)
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp; ring
  left_inv x := by
    ext i
    change ((g.left (g.right i) : ℤ) : ℝ) * (((g.left (g.right i) : ℤ) : ℝ) * x (g.right.symm (g.right i))) = x i
    rw [Equiv.symm_apply_apply]
    have hsq : ((g.left (g.right i) : ℤ) : ℝ) * ((g.left (g.right i) : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (g.left (g.right i)) with h | h <;> simp [h]
    calc _ = (((g.left (g.right i) : ℤ) : ℝ) * ((g.left (g.right i) : ℤ) : ℝ)) * x i := by ring
      _ = x i := by rw [hsq, one_mul]
  right_inv x := by
    ext i
    change ((g.left i : ℤ) : ℝ) * (((g.left (g.right (g.right.symm i)) : ℤ) : ℝ) * x (g.right (g.right.symm i))) = x i
    rw [Equiv.apply_symm_apply]
    have hsq : ((g.left i : ℤ) : ℝ) * ((g.left i : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (g.left i) with h | h <;> simp [h]
    calc _ = (((g.left i : ℤ) : ℝ) * ((g.left i : ℤ) : ℝ)) * x i := by ring
      _ = x i := by rw [hsq, one_mul]

/-- The group homomorphism `(Fin ℓ → ℤˣ) ⋊ S_ℓ →* GL(ℝ^ℓ)`. -/
def signedPermHom (ℓ : ℕ) :
    ((Fin ℓ → ℤˣ) ⋊[permSignAction ℓ] Equiv.Perm (Fin ℓ)) →*
      (EuclideanSpace ℝ (Fin ℓ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin ℓ)) where
  toFun := signedPermEquiv ℓ
  map_one' := LinearEquiv.ext fun x => by ext i; change ((1 : ℤ) : ℝ) * x i = x i; simp
  map_mul' g₁ g₂ := LinearEquiv.ext fun x => by
    ext i
    change (((g₁.left i * g₂.left (g₁.right.symm i) : ℤˣ) : ℤ) : ℝ) * x (g₂.right.symm (g₁.right.symm i)) =
      ((g₁.left i : ℤ) : ℝ) * (((g₂.left (g₁.right.symm i) : ℤ) : ℝ) * x (g₂.right.symm (g₁.right.symm i)))
    push_cast; ring

lemma signedPermHom_injective (ℓ : ℕ) : Function.Injective (signedPermHom ℓ) := by
  intro g₁ g₂ h
  have hstd : ∀ i : Fin ℓ, signedPermEquiv ℓ g₁ (stdVec ℓ i) = signedPermEquiv ℓ g₂ (stdVec ℓ i) :=
    fun i => congrArg (fun f : EuclideanSpace ℝ (Fin ℓ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin ℓ) => f (stdVec ℓ i)) h
  have hright : g₁.right = g₂.right := by
    ext i
    have hv := congrArg (fun v : EuclideanSpace ℝ (Fin ℓ) => v (g₁.right i)) (hstd i)
    change ((g₁.left (g₁.right i) : ℤ) : ℝ) * stdVec ℓ i (g₁.right.symm (g₁.right i)) =
      ((g₂.left (g₁.right i) : ℤ) : ℝ) * stdVec ℓ i (g₂.right.symm (g₁.right i)) at hv
    simp only [Equiv.symm_apply_apply, stdVec_apply, ↓reduceIte, mul_one] at hv
    by_contra hne
    have hne' : g₂.right.symm (g₁.right i) ≠ i := fun h' =>
      hne (congrArg Fin.val ((Equiv.symm_apply_eq _).mp h'))
    simp only [hne', ↓reduceIte, mul_zero] at hv
    rcases Int.units_eq_one_or (g₁.left (g₁.right i)) with h1 | h1 <;> simp [h1] at hv
  have hleft : g₁.left = g₂.left := by
    funext k
    have hv := congrArg (fun v : EuclideanSpace ℝ (Fin ℓ) => v k) (hstd (g₁.right.symm k))
    change ((g₁.left k : ℤ) : ℝ) * stdVec ℓ (g₁.right.symm k) (g₁.right.symm k) =
      ((g₂.left k : ℤ) : ℝ) * stdVec ℓ (g₁.right.symm k) (g₂.right.symm k) at hv
    rw [hright] at hv
    simp only [stdVec_apply, ↓reduceIte, mul_one] at hv
    exact Units.ext (Int.cast_injective hv)
  exact SemidirectProduct.ext hleft hright

/-- **Table 1 / §12.1**: `W(B_ℓ) ≃* (ℤ/2ℤ)^ℓ ⋊ S_ℓ` (`(Fin ℓ → ℤˣ) ⋊ S_ℓ`), of order `2^ℓ · ℓ!`. -/
theorem rootSystemB_weylGroup_equiv (ℓ : ℕ) :
    Nonempty ((rootSystemB ℓ).weylGroup ≃* ((Fin ℓ → ℤˣ) ⋊[permSignAction ℓ] Equiv.Perm (Fin ℓ))) := by
  have hsign_refl : ∀ i : Fin ℓ,
      signedPermHom ℓ (SemidirectProduct.inl (Function.update (1 : Fin ℓ → ℤˣ) i (-1))) =
        reflectionEquiv (stdVec ℓ i) := by
    intro i
    apply LinearEquiv.ext; intro x; ext k
    rw [reflectionEquiv_apply, reflection_apply, cartanBracket, inner_stdVec, inner_stdVec_right]
    simp only [↓reduceIte, div_one]
    change (((Function.update (1 : Fin ℓ → ℤˣ) i (-1) k : ℤˣ) : ℤ) : ℝ) * x k =
      x k - (2 * x i) * stdVec ℓ i k
    by_cases hki : k = i
    · subst hki; simp; ring
    · simp [hki]
  have hswap_refl : ∀ {i j : Fin ℓ}, i ≠ j →
      signedPermHom ℓ (SemidirectProduct.inr (Equiv.swap i j)) =
        reflectionEquiv (stdVec ℓ i - stdVec ℓ j) := by
    intro i j hij
    apply LinearEquiv.ext; intro x; ext k
    rw [reflectionEquiv_apply, reflection_apply, cartanBracket]
    have hnorm : ⟪stdVec ℓ i - stdVec ℓ j, stdVec ℓ i - stdVec ℓ j⟫ = 2 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec]
      simp [hij, hij.symm]; norm_num
    rw [hnorm, inner_sub_right, inner_stdVec_right, inner_stdVec_right]
    change ((1 : ℤ) : ℝ) * x (Equiv.swap i j k) =
      x k - (2 * (x i - x j) / 2) * (stdVec ℓ i k - stdVec ℓ j k)
    by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hij.symm]
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]
  have hswap_neg_refl : ∀ {i j : Fin ℓ}, i ≠ j →
      signedPermHom ℓ ⟨Function.update (Function.update 1 i (-1)) j (-1), Equiv.swap i j⟩ =
        reflectionEquiv (stdVec ℓ i + stdVec ℓ j) := by
    intro i j hij
    apply LinearEquiv.ext; intro x; ext k
    rw [reflectionEquiv_apply, reflection_apply, cartanBracket]
    have hnorm : ⟪stdVec ℓ i + stdVec ℓ j, stdVec ℓ i + stdVec ℓ j⟫ = 2 := by
      rw [inner_add_left, inner_add_right, inner_add_right, inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec]
      simp [hij, hij.symm]; norm_num
    rw [hnorm, inner_add_right, inner_stdVec_right, inner_stdVec_right]
    change (((Function.update (Function.update (1 : Fin ℓ → ℤˣ) i (-1)) j (-1) k : ℤˣ) : ℤ) : ℝ) *
      x (Equiv.swap i j k) = x k - (2 * (x i + x j) / 2) * (stdVec ℓ i k + stdVec ℓ j k)
    by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hij.symm]
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]
  have hrange : (signedPermHom ℓ).range = (rootSystemB ℓ).weylGroup := by
    apply le_antisymm
    · rintro _ ⟨⟨ε, π⟩, rfl⟩
      have hdecomp : (⟨ε, π⟩ : (Fin ℓ → ℤˣ) ⋊[permSignAction ℓ] Equiv.Perm (Fin ℓ)) =
          SemidirectProduct.inl ε * SemidirectProduct.inr π := by
        ext <;> simp
      rw [hdecomp, map_mul]
      refine Subgroup.mul_mem _ ?_ ?_
      · -- Every sign vector `ε` is a finite product of single-coordinate sign flips `Function.update 1 i (-1)`!
        let S : Finset (Fin ℓ) := Finset.univ.filter fun i => ε i = -1
        have hS : ∀ T : Finset (Fin ℓ),
            signedPermHom ℓ (SemidirectProduct.inl (fun i => if i ∈ T then (-1 : ℤˣ) else 1)) ∈
              (rootSystemB ℓ).weylGroup := by
          intro T
          induction T using Finset.induction_on with
          | empty =>
            have : (fun k : Fin ℓ => if k ∈ (∅ : Finset (Fin ℓ)) then (-1 : ℤˣ) else 1) = 1 := by
              funext k; simp
            rw [this, map_one, map_one]; exact Subgroup.one_mem _
          | @insert i T hi ih =>
            have hmul : (fun k => if k ∈ insert i T then (-1 : ℤˣ) else 1) =
                Function.update (1 : Fin ℓ → ℤˣ) i (-1) * (fun k => if k ∈ T then (-1 : ℤˣ) else 1) := by
              funext k; by_cases hki : k = i
              · subst hki; simp [hi]
              · simp [hki]
            rw [hmul, map_mul, map_mul]
            refine Subgroup.mul_mem _ ?_ ih
            rw [hsign_refl i]
            exact (rootSystemB ℓ).reflectionEquiv_mem_weylGroup
              ((rootSystemB_roots_eq ℓ).symm ▸ Or.inl ⟨i, 1, Or.inl rfl, by simp⟩)
        have hεeq : ε = fun i => if i ∈ S then (-1 : ℤˣ) else 1 := by
          funext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
        rw [hεeq]; exact hS S
      · clear hdecomp
        induction π using Equiv.Perm.swap_induction_on with
        | one => rw [map_one, map_one]; exact Subgroup.one_mem _
        | swap_mul f x y hxy ih =>
          rw [map_mul, map_mul]
          refine Subgroup.mul_mem _ ?_ ih
          rw [hswap_refl hxy]
          exact (rootSystemB ℓ).reflectionEquiv_mem_weylGroup
            ((rootSystemB_roots_eq ℓ).symm ▸ Or.inr ⟨x, y, 1, -1, hxy, Or.inl rfl, Or.inr rfl, by simp [sub_eq_add_neg]⟩)
    · rw [HumphreysRootSystem.weylGroup, Subgroup.closure_le]
      rintro _ ⟨α, hα, rfl⟩
      rw [rootSystemB_roots_eq] at hα
      rcases hα with ⟨i, s, hs, rfl⟩ | ⟨i, j, s₁, s₂, hij, hs₁, hs₂, rfl⟩
      · rcases hs with rfl | rfl
        · refine ⟨SemidirectProduct.inl (Function.update 1 i (-1)), ?_⟩
          simpa using hsign_refl i
        · refine ⟨SemidirectProduct.inl (Function.update 1 i (-1)), ?_⟩
          have : reflectionEquiv ((-1 : ℤ) • stdVec ℓ i) = reflectionEquiv (stdVec ℓ i) := by
            apply LinearEquiv.ext; intro x; simp [reflectionEquiv_apply, reflection_neg]
          simpa [Int.cast_neg, Int.cast_one, neg_smul, one_smul, reflectionEquiv_neg] using hsign_refl i
      · rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
        · exact ⟨⟨Function.update (Function.update 1 i (-1)) j (-1), Equiv.swap i j⟩,
            by simpa using hswap_neg_refl hij⟩
        · exact ⟨SemidirectProduct.inr (Equiv.swap i j), by simpa [sub_eq_add_neg] using hswap_refl hij⟩
        · refine ⟨SemidirectProduct.inr (Equiv.swap i j), ?_⟩
          have : ((-1 : ℤ) : ℝ) • stdVec ℓ i + ((1 : ℤ) : ℝ) • stdVec ℓ j = -(stdVec ℓ i - stdVec ℓ j) := by
            simp; abel
          rw [this, reflectionEquiv_neg]; exact hswap_refl hij
        · refine ⟨⟨Function.update (Function.update 1 i (-1)) j (-1), Equiv.swap i j⟩, ?_⟩
          have : ((-1 : ℤ) : ℝ) • stdVec ℓ i + ((-1 : ℤ) : ℝ) • stdVec ℓ j = -(stdVec ℓ i + stdVec ℓ j) := by
            simp; abel
          rw [this, reflectionEquiv_neg]; exact hswap_neg_refl hij
  exact ⟨((mulEquivRangeOfInjective (signedPermHom ℓ) (signedPermHom_injective ℓ)).trans
    (MulEquiv.subgroupCongr hrange)).symm⟩

theorem rootSystemB_weylGroup_card (ℓ : ℕ) :
    Nat.card (rootSystemB ℓ).weylGroup = 2 ^ ℓ * ℓ.factorial := by
  obtain ⟨e⟩ := rootSystemB_weylGroup_equiv ℓ
  rw [Nat.card_congr e.toEquiv]
  have heq : ((Fin ℓ → ℤˣ) ⋊[permSignAction ℓ] Equiv.Perm (Fin ℓ)) ≃
      (Fin ℓ → ℤˣ) × Equiv.Perm (Fin ℓ) :=
    { toFun := fun g => (g.left, g.right)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr heq, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_perm, Fintype.card_fin]
  have hcardU : Fintype.card ℤˣ = 2 := by decide
  rw [hcardU]

/-- **Type `C_ℓ` (`ℓ ≥ 2`)** (Humphreys §12.1, p. 64):
defined directly as the dual root system `B_ℓ^∨`, with roots `{±2ε_i} ∪ {±(ε_i ± ε_j) | i ≠ j}`! -/
def rootSystemC (ℓ : ℕ) : HumphreysRootSystem (EuclideanSpace ℝ (Fin ℓ)) :=
  (rootSystemB ℓ).dual

/-- Literal §12.1 root list of `C_ℓ`: `{±2ε_i} ∪ {±(ε_i ± ε_j) | i ≠ j}`. -/
theorem rootSystemC_roots_eq (ℓ : ℕ) :
    (rootSystemC ℓ).Φ =
      {x : EuclideanSpace ℝ (Fin ℓ) |
        (∃ (i : Fin ℓ) (s : ℤ), (s = 2 ∨ s = -2) ∧ x = (s : ℝ) • stdVec ℓ i) ∨
        (∃ (i j : Fin ℓ) (s₁ s₂ : ℤ), i ≠ j ∧ (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
          x = (s₁ : ℝ) • stdVec ℓ i + (s₂ : ℝ) • stdVec ℓ j)} := by
  ext x
  change x ∈ corootVec '' (rootSystemB ℓ).Φ ↔ _
  rw [rootSystemB_roots_eq]
  constructor
  · rintro ⟨y, (⟨i, s, hs, rfl⟩ | ⟨i, j, s₁, s₂, hij, hs₁, hs₂, rfl⟩), rfl⟩
    · left
      have hnorm : ⟪(s : ℝ) • stdVec ℓ i, (s : ℝ) • stdVec ℓ i⟫ = 1 := by
        rw [real_inner_smul_left, real_inner_smul_right, inner_stdVec]
        simp only [↓reduceIte, mul_one]; rcases hs with rfl | rfl <;> norm_num
      refine ⟨i, 2 * s, by rcases hs with rfl | rfl <;> simp, ?_⟩
      rw [corootVec, hnorm, div_one, smul_smul]; push_cast; rfl
    · right
      have hnorm : ⟪(s₁ : ℝ) • stdVec ℓ i + (s₂ : ℝ) • stdVec ℓ j,
          (s₁ : ℝ) • stdVec ℓ i + (s₂ : ℝ) • stdVec ℓ j⟫ = 2 := by
        rw [inner_add_left, inner_add_right, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec]
        simp only [↓reduceIte, hij, hij.symm]
        rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> norm_num
      exact ⟨i, j, s₁, s₂, hij, hs₁, hs₂, by rw [corootVec, hnorm, div_self (by norm_num), one_smul]⟩
  · rintro (⟨i, s, hs, rfl⟩ | ⟨i, j, s₁, s₂, hij, hs₁, hs₂, rfl⟩)
    · rcases hs with rfl | rfl
      · refine ⟨((1 : ℤ) : ℝ) • stdVec ℓ i, Or.inl ⟨i, 1, Or.inl rfl, rfl⟩, ?_⟩
        rw [corootVec, real_inner_smul_left, real_inner_smul_right, inner_stdVec]
        simp
      · refine ⟨((-1 : ℤ) : ℝ) • stdVec ℓ i, Or.inl ⟨i, -1, Or.inr rfl, rfl⟩, ?_⟩
        rw [corootVec, real_inner_smul_left, real_inner_smul_right, inner_stdVec]
        simp
    · refine ⟨(s₁ : ℝ) • stdVec ℓ i + (s₂ : ℝ) • stdVec ℓ j,
        Or.inr ⟨i, j, s₁, s₂, hij, hs₁, hs₂, rfl⟩, ?_⟩
      have hnorm : ⟪(s₁ : ℝ) • stdVec ℓ i + (s₂ : ℝ) • stdVec ℓ j,
          (s₁ : ℝ) • stdVec ℓ i + (s₂ : ℝ) • stdVec ℓ j⟫ = 2 := by
        rw [inner_add_left, inner_add_right, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec]
        simp only [↓reduceIte, hij, hij.symm]
        rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> norm_num
      rw [corootVec, hnorm, div_self (by norm_num), one_smul]

def baseC (ℓ : ℕ) : Set (EuclideanSpace ℝ (Fin ℓ)) :=
  corootVec '' baseB ℓ

lemma rootSystemC_isBase (ℓ : ℕ) : (rootSystemC ℓ).IsBase (baseC ℓ) :=
  ((rootSystemB ℓ).exercise_10_1 (rootSystemB_isBase ℓ)).1

def simpleRootC (ℓ : ℕ) (i : Fin ℓ) : EuclideanSpace ℝ (Fin ℓ) :=
  corootVec (simpleRootB ℓ i)

lemma simpleRootC_eq (ℓ : ℕ) (i : Fin ℓ) :
    simpleRootC ℓ i =
      if h : i.1 + 1 < ℓ then stdVec ℓ i - stdVec ℓ ⟨i.1 + 1, h⟩ else (2 : ℝ) • stdVec ℓ i := by
  unfold simpleRootC simpleRootB
  split_ifs with hlt
  · have hnorm : ⟪stdVec ℓ i - stdVec ℓ ⟨i.1 + 1, hlt⟩, stdVec ℓ i - stdVec ℓ ⟨i.1 + 1, hlt⟩⟫ = 2 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec]
      have hne : i ≠ ⟨i.1 + 1, hlt⟩ := fun h => by have := congrArg Fin.val h; simp at this
      simp [hne, hne.symm]; norm_num
    rw [corootVec, hnorm, div_self (by norm_num), one_smul]
  · rw [corootVec, inner_stdVec]; simp

def baseCOrd (ℓ : ℕ) : Fin ℓ ≃ baseC ℓ :=
  (baseBOrd ℓ).trans
    { toFun := fun α => ⟨corootVec α.1, ⟨α.1, α.2, rfl⟩⟩
      invFun := fun β => ⟨corootVec β.1, by
        rcases β.2 with ⟨α, hα, hαβ⟩
        rw [← hαβ, corootVec_involutive ((rootSystemB ℓ).ne_zero ((rootSystemB_isBase ℓ).1 hα))]
        exact hα⟩
      left_inv := fun α => Subtype.ext (corootVec_involutive ((rootSystemB ℓ).ne_zero ((rootSystemB_isBase ℓ).1 α.2)))
      right_inv := fun β => Subtype.ext (by
        rcases β.2 with ⟨α, hα, hαβ⟩
        dsimp only
        rw [← hαβ, corootVec_involutive ((rootSystemB ℓ).ne_zero ((rootSystemB_isBase ℓ).1 hα))]) }

lemma rootSystemC_orderedCartanMatrix (ℓ : ℕ) :
    (rootSystemC ℓ).orderedCartanMatrix (rootSystemC_isBase ℓ) (baseCOrd ℓ) =
      (TauCeti.DynkinType.C ℓ).cartanMatrix := by
  ext i j
  apply Int.cast_injective (α := ℝ)
  rw [(rootSystemC ℓ).orderedCartanMatrix_cast]
  change cartanBracket (corootVec (simpleRootB ℓ i)) (corootVec (simpleRootB ℓ j)) =
    ((CartanMatrix.C ℓ i j : ℤ) : ℝ)
  rw [cartanBracket_corootVec
    ((rootSystemB ℓ).ne_zero ((rootSystemB_isBase ℓ).1 ⟨i, rfl⟩))
    ((rootSystemB ℓ).ne_zero ((rootSystemB_isBase ℓ).1 ⟨j, rfl⟩))]
  have hB := congrFun₂ (rootSystemB_orderedCartanMatrix ℓ) j i
  have hBR : (((rootSystemB ℓ).orderedCartanMatrix (rootSystemB_isBase ℓ) (baseBOrd ℓ) j i : ℤ) : ℝ) =
      ((CartanMatrix.B ℓ j i : ℤ) : ℝ) := congrArg Int.cast hB
  rw [(rootSystemB ℓ).orderedCartanMatrix_cast] at hBR
  change cartanBracket (simpleRootB ℓ j) (simpleRootB ℓ i) = _ at hBR
  rw [hBR]
  congr 1
  simp only [CartanMatrix.B, CartanMatrix.C, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> omega

lemma rootSystemC_isIrreducible {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : (rootSystemC ℓ).IsIrreducible :=
  ((rootSystemB ℓ).exercise_10_11 (rootSystemB_isIrreducible hℓ) (rootSystemB_isBase ℓ)).1

theorem rootSystemC_dynkinType {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    (rootSystemC ℓ).dynkinType (rootSystemC_isIrreducible (by omega)) = .C ℓ :=
  ((rootSystemC ℓ).dynkinType_eq_iff (rootSystemC_isIrreducible (by omega)) (rootSystemC_isBase ℓ)
    (show (TauCeti.DynkinType.C ℓ).Valid from hℓ)).mpr
    ⟨baseCOrd ℓ, rootSystemC_orderedCartanMatrix ℓ⟩

theorem rootSystemC_posRoots_ncard (ℓ : ℕ) :
    ((rootSystemC ℓ).posRoots (baseC ℓ)).ncard = ℓ ^ 2 := by
  have hcardB : (rootSystemB ℓ).Φ.ncard = 2 * ℓ ^ 2 := by
    have hdisj := (rootSystemB ℓ).posRoots_disjoint_negRoots (rootSystemB_isBase ℓ)
    have hunion := (rootSystemB ℓ).posRoots_union_negRoots (rootSystemB_isBase ℓ)
    have hneg : ((rootSystemB ℓ).negRoots (baseB ℓ)).ncard = ((rootSystemB ℓ).posRoots (baseB ℓ)).ncard := by
      have hnegeq : (rootSystemB ℓ).negRoots (baseB ℓ) = Neg.neg '' (rootSystemB ℓ).posRoots (baseB ℓ) := by
        ext x; simp only [HumphreysRootSystem.negRoots, HumphreysRootSystem.posRoots, Set.mem_setOf_eq, Set.mem_image]
        constructor
        · rintro ⟨hx, hcl⟩; exact ⟨-x, ⟨(rootSystemB ℓ).neg_mem hx, hcl⟩, neg_neg x⟩
        · rintro ⟨y, ⟨hy, hcl⟩, rfl⟩; exact ⟨(rootSystemB ℓ).neg_mem hy, by simpa using hcl⟩
      rw [hnegeq, Set.ncard_image_of_injective _ neg_injective]
    rw [← hunion, Set.ncard_union_eq hdisj
      ((rootSystemB ℓ).finite.subset fun _ h => h.1) ((rootSystemB ℓ).finite.subset fun _ h => h.1),
      hneg, rootSystemB_posRoots_ncard]; ring
  have hcardC : (rootSystemC ℓ).Φ.ncard = (rootSystemB ℓ).Φ.ncard := by
    change (corootVec '' (rootSystemB ℓ).Φ).ncard = _
    refine Set.InjOn.ncard_image ?_
    intro α hα β hβ h
    have := congrArg corootVec h
    rwa [corootVec_involutive ((rootSystemB ℓ).ne_zero hα),
      corootVec_involutive ((rootSystemB ℓ).ne_zero hβ)] at this
  have h2C : (rootSystemC ℓ).Φ.ncard = 2 * ((rootSystemC ℓ).posRoots (baseC ℓ)).ncard := by
    have hdisj := (rootSystemC ℓ).posRoots_disjoint_negRoots (rootSystemC_isBase ℓ)
    have hunion := (rootSystemC ℓ).posRoots_union_negRoots (rootSystemC_isBase ℓ)
    have hneg : ((rootSystemC ℓ).negRoots (baseC ℓ)).ncard = ((rootSystemC ℓ).posRoots (baseC ℓ)).ncard := by
      have hnegeq : (rootSystemC ℓ).negRoots (baseC ℓ) = Neg.neg '' (rootSystemC ℓ).posRoots (baseC ℓ) := by
        ext x; simp only [HumphreysRootSystem.negRoots, HumphreysRootSystem.posRoots, Set.mem_setOf_eq, Set.mem_image]
        constructor
        · rintro ⟨hx, hcl⟩; exact ⟨-x, ⟨(rootSystemC ℓ).neg_mem hx, hcl⟩, neg_neg x⟩
        · rintro ⟨y, ⟨hy, hcl⟩, rfl⟩; exact ⟨(rootSystemC ℓ).neg_mem hy, by simpa using hcl⟩
      rw [hnegeq, Set.ncard_image_of_injective _ neg_injective]
    rw [← hunion, Set.ncard_union_eq hdisj
      ((rootSystemC ℓ).finite.subset fun _ h => h.1) ((rootSystemC ℓ).finite.subset fun _ h => h.1), hneg]
    ring
  omega

theorem rootSystemC_weylGroup_equiv (ℓ : ℕ) :
    Nonempty ((rootSystemC ℓ).weylGroup ≃* ((Fin ℓ → ℤˣ) ⋊[permSignAction ℓ] Equiv.Perm (Fin ℓ))) := by
  obtain ⟨e₁⟩ := (exercise_9_2 (rootSystemB ℓ)).1.1
  obtain ⟨e₂⟩ := rootSystemB_weylGroup_equiv ℓ
  exact ⟨e₁.trans e₂⟩

theorem rootSystemC_weylGroup_card (ℓ : ℕ) :
    Nat.card (rootSystemC ℓ).weylGroup = 2 ^ ℓ * ℓ.factorial := by
  obtain ⟨e⟩ := (exercise_9_2 (rootSystemB ℓ)).1.1
  change Nat.card (rootSystemB ℓ).dual.weylGroup = _
  rw [Nat.card_congr e.toEquiv, rootSystemB_weylGroup_card]

end TypeBC

/-! ## Type `D_ℓ` (`ℓ ≥ 4`, Humphreys §12.1, pp. 64–65) -/

section TypeD

/-- **Type `D_ℓ` (`ℓ ≥ 3`)** (Humphreys §12.1, pp. 64–65):
`Φ = {α ∈ I | (α, α) = 2} = {±(ε_i ± ε_j) | i ≠ j}` in `ℝ^ℓ`. -/
def rootSystemD (ℓ : ℕ) (hℓ : 3 ≤ ℓ) : HumphreysRootSystem (EuclideanSpace ℝ (Fin ℓ)) where
  Φ := {x : EuclideanSpace ℝ (Fin ℓ) |
    (∃ z : Fin ℓ → ℤ, x = intLatticeVec z) ∧ ⟪x, x⟫ = 2}
  finite := by
    have hsub : {x : EuclideanSpace ℝ (Fin ℓ) |
        (∃ z : Fin ℓ → ℤ, x = intLatticeVec z) ∧ ⟪x, x⟫ = 2} ⊆
        intLatticeVec '' {z : Fin ℓ → ℤ | ∑ i : Fin ℓ, z i ^ 2 ≤ 2} := by
      rintro x ⟨⟨z, rfl⟩, hnorm⟩
      refine ⟨z, ?_, rfl⟩
      rw [inner_intLatticeVec_self] at hnorm
      have : ∑ i : Fin ℓ, z i ^ 2 = 2 := by exact_mod_cast hnorm
      show ∑ i : Fin ℓ, z i ^ 2 ≤ 2; omega
    exact ((finite_int_sq_sum_le ℓ 2).image intLatticeVec).subset hsub
  span_eq_top := by
    rw [eq_top_iff]
    intro x _
    let S := {x : EuclideanSpace ℝ (Fin ℓ) | (∃ z : Fin ℓ → ℤ, x = intLatticeVec z) ∧ ⟪x, x⟫ = 2}
    have hmem_pair : ∀ (i j : Fin ℓ) (s : ℤ), i ≠ j → (s = 1 ∨ s = -1) →
        stdVec ℓ i + (s : ℝ) • stdVec ℓ j ∈ S := by
      intro i j s hij hs
      refine ⟨⟨fun k => (if k = i then 1 else 0) + (if k = j then s else 0), by
        rw [intLatticeVec_pair]; simp⟩, ?_⟩
      rw [inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec]
      simp only [↓reduceIte, hij, hij.symm]
      rcases hs with rfl | rfl <;> norm_num
    have hstd : ∀ i : Fin ℓ, stdVec ℓ i ∈ Submodule.span ℝ S := by
      intro i
      obtain ⟨j, hji⟩ : ∃ j : Fin ℓ, j ≠ i :=
        if h : i = ⟨0, by omega⟩ then ⟨⟨1, by omega⟩, by subst h; simp [Fin.ext_iff]⟩
        else ⟨⟨0, by omega⟩, Ne.symm h⟩
      have h1 : stdVec ℓ i + stdVec ℓ j ∈ Submodule.span ℝ S := by
        simpa using Submodule.subset_span (hmem_pair i j 1 hji.symm (Or.inl rfl))
      have h2 : stdVec ℓ i - stdVec ℓ j ∈ Submodule.span ℝ S := by
        simpa [sub_eq_add_neg] using Submodule.subset_span (hmem_pair i j (-1) hji.symm (Or.inr rfl))
      have heq : stdVec ℓ i = (1 / 2 : ℝ) • ((stdVec ℓ i + stdVec ℓ j) + (stdVec ℓ i - stdVec ℓ j)) := by
        module
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ h1 h2)
    have hx : x = ∑ i : Fin ℓ, x i • stdVec ℓ i := by
      ext k
      simp only [euclideanSpace_sum_apply, PiLp.smul_apply, smul_eq_mul, stdVec_apply]
      rw [Finset.sum_eq_single k]; · simp
      · intro i _ hik; simp [hik.symm]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hx]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hstd i)
  zero_notMem := by rintro ⟨_, h⟩; simp at h
  reduced := by
    rintro x ⟨_, hx⟩ c ⟨_, hcx⟩
    rw [real_inner_smul_left, real_inner_smul_right, hx] at hcx
    have : c ^ 2 = 1 := by nlinarith
    exact sq_eq_one_iff.mp this
  reflection_mapsTo := by
    rintro _ ⟨⟨z, rfl⟩, hz⟩ _ ⟨⟨w, rfl⟩, hw⟩
    refine ⟨?_, by rw [reflection_inner]; exact hw⟩
    rw [reflection_apply, cartanBracket, inner_intLatticeVec, hz,
      mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact ⟨w - (∑ i, w i * z i) • z, by rw [intLatticeVec_sub, intLatticeVec_smul]⟩
  pairing_int := by
    rintro _ ⟨⟨z, rfl⟩, hz⟩ _ ⟨⟨w, rfl⟩, _⟩
    rw [cartanBracket, inner_intLatticeVec, hz, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact ⟨∑ i, w i * z i, rfl⟩

theorem rootSystemD_roots_eq (ℓ : ℕ) (hℓ : 3 ≤ ℓ) :
    (rootSystemD ℓ hℓ).Φ =
      {x : EuclideanSpace ℝ (Fin ℓ) |
        ∃ (i j : Fin ℓ) (s₁ s₂ : ℤ), i ≠ j ∧ (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
          x = (s₁ : ℝ) • stdVec ℓ i + (s₂ : ℝ) • stdVec ℓ j} := by
  ext x
  constructor
  · rintro ⟨⟨z, rfl⟩, h2⟩
    have hsq : ∑ i : Fin ℓ, z i ^ 2 = 2 := by
      rw [inner_intLatticeVec_self] at h2; exact_mod_cast h2
    obtain ⟨i, j, s₁, s₂, hij, hs₁, hs₂, rfl⟩ := int_sq_sum_eq_two_iff.mp hsq
    exact ⟨i, j, s₁, s₂, hij, hs₁, hs₂, intLatticeVec_pair i j s₁ s₂⟩
  · rintro ⟨i, j, s₁, s₂, hij, hs₁, hs₂, rfl⟩
    refine ⟨⟨fun k => (if k = i then s₁ else 0) + (if k = j then s₂ else 0),
      (intLatticeVec_pair i j s₁ s₂).symm⟩, ?_⟩
    rw [inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec]
    simp only [↓reduceIte, hij, hij.symm]
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> norm_num

/-- Simple roots of `D_ℓ` (`ℓ ≥ 3`): `α_i = ε_i - ε_{i+1}` (`i < ℓ - 1`), `α_{ℓ-1} = ε_{ℓ-2} + ε_{ℓ-1}`. -/
def simpleRootD (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (i : Fin ℓ) : EuclideanSpace ℝ (Fin ℓ) :=
  if h : i.1 + 1 < ℓ then stdVec ℓ i - stdVec ℓ ⟨i.1 + 1, h⟩
  else stdVec ℓ ⟨ℓ - 2, by omega⟩ + stdVec ℓ ⟨ℓ - 1, by omega⟩

def baseD (ℓ : ℕ) (hℓ : 3 ≤ ℓ) : Set (EuclideanSpace ℝ (Fin ℓ)) :=
  Set.range (simpleRootD ℓ hℓ)

lemma simpleRootD_injective (ℓ : ℕ) (hℓ : 3 ≤ ℓ) : Function.Injective (simpleRootD ℓ hℓ) := by
  intro i j h
  by_cases hi : i.1 + 1 < ℓ <;> by_cases hj : j.1 + 1 < ℓ
  · have hv := congrArg (fun v : EuclideanSpace ℝ (Fin ℓ) => v i) h
    simp only [simpleRootD, dif_pos hi, dif_pos hj, PiLp.sub_apply, stdVec_apply, ↓reduceIte,
      show i ≠ ⟨i.1 + 1, hi⟩ from fun h => by have := congrArg Fin.val h; simp at this, sub_zero] at hv
    by_contra hij
    simp only [hij, ↓reduceIte, zero_sub] at hv
    split_ifs at hv <;> norm_num at hv
  · exfalso
    have hv := congrArg (fun v : EuclideanSpace ℝ (Fin ℓ) => v ⟨ℓ - 1, by omega⟩) h
    simp only [simpleRootD, dif_pos hi, dif_neg hj, PiLp.sub_apply, PiLp.add_apply, stdVec_apply, ↓reduceIte] at hv
    have h1 : (⟨ℓ - 1, by omega⟩ : Fin ℓ) ≠ i := fun h => by have := congrArg Fin.val h; simp at this; omega
    have h2 : (⟨ℓ - 1, by omega⟩ : Fin ℓ) ≠ ⟨ℓ - 2, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
    simp only [h1, h2, ↓reduceIte, zero_sub, zero_add] at hv
    split_ifs at hv <;> norm_num at hv
  · exfalso
    have hv := congrArg (fun v : EuclideanSpace ℝ (Fin ℓ) => v ⟨ℓ - 1, by omega⟩) h
    simp only [simpleRootD, dif_neg hi, dif_pos hj, PiLp.sub_apply, PiLp.add_apply, stdVec_apply, ↓reduceIte] at hv
    have h1 : (⟨ℓ - 1, by omega⟩ : Fin ℓ) ≠ j := fun h => by have := congrArg Fin.val h; simp at this; omega
    have h2 : (⟨ℓ - 1, by omega⟩ : Fin ℓ) ≠ ⟨ℓ - 2, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
    simp only [h1, h2, ↓reduceIte, zero_sub, zero_add] at hv
    split_ifs at hv <;> norm_num at hv
  · exact Fin.ext (by omega)

lemma stdVec_sub_mem_closure_baseD {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {i j : Fin ℓ} (hij : i < j) :
    stdVec ℓ i - stdVec ℓ j ∈ AddSubmonoid.closure (baseD ℓ hℓ) := by
  have htel : ∀ d : ℕ, ∀ (a b : Fin ℓ), b.1 = a.1 + d + 1 →
      stdVec ℓ a - stdVec ℓ b ∈ AddSubmonoid.closure (baseD ℓ hℓ) := by
    intro d
    induction d with
    | zero =>
      intro a b hab
      have heq : stdVec ℓ a - stdVec ℓ b = simpleRootD ℓ hℓ a := by
        unfold simpleRootD; rw [dif_pos (by omega : a.1 + 1 < ℓ)]
        congr 1; congr 1; exact Fin.ext (by simp; omega)
      rw [heq]; exact AddSubmonoid.subset_closure ⟨a, rfl⟩
    | succ d ih =>
      intro a b hab
      let m : Fin ℓ := ⟨a.1 + d + 1, by omega⟩
      have h1 := ih a m rfl
      have h2 : stdVec ℓ m - stdVec ℓ b ∈ AddSubmonoid.closure (baseD ℓ hℓ) := by
        have heq : stdVec ℓ m - stdVec ℓ b = simpleRootD ℓ hℓ m := by
          unfold simpleRootD; rw [dif_pos (by simp [m]; omega)]
          congr 1; congr 1; exact Fin.ext (by simp [m]; omega)
        rw [heq]; exact AddSubmonoid.subset_closure ⟨m, rfl⟩
      have hadd : stdVec ℓ a - stdVec ℓ b = (stdVec ℓ a - stdVec ℓ m) + (stdVec ℓ m - stdVec ℓ b) := by abel
      rw [hadd]; exact AddSubmonoid.add_mem _ h1 h2
  exact htel (j.1 - i.1 - 1) i j (by have : i.1 < j.1 := hij; omega)

lemma stdVec_add_mem_closure_baseD {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {i j : Fin ℓ} (hij : i < j) :
    stdVec ℓ i + stdVec ℓ j ∈ AddSubmonoid.closure (baseD ℓ hℓ) := by
  let p : Fin ℓ := ⟨ℓ - 2, by omega⟩
  let q : Fin ℓ := ⟨ℓ - 1, by omega⟩
  have hpq : stdVec ℓ p + stdVec ℓ q ∈ AddSubmonoid.closure (baseD ℓ hℓ) := by
    have heq : stdVec ℓ p + stdVec ℓ q = simpleRootD ℓ hℓ q := by
      unfold simpleRootD; rw [dif_neg (by simp [q]; omega)]
    rw [heq]; exact AddSubmonoid.subset_closure ⟨q, rfl⟩
  have hmem_le : ∀ k : Fin ℓ, k.1 ≤ ℓ - 2 → stdVec ℓ k - stdVec ℓ p ∈ AddSubmonoid.closure (baseD ℓ hℓ) := by
    intro k hk
    by_cases heq : k = p
    · subst heq; rw [sub_self]; exact AddSubmonoid.zero_mem _
    · exact stdVec_sub_mem_closure_baseD hℓ (by show k.1 < p.1; simp [p]; have : k.1 ≠ ℓ - 2 := fun h => heq (Fin.ext h); omega)
  have hmem_q : ∀ k : Fin ℓ, stdVec ℓ k - stdVec ℓ q ∈ AddSubmonoid.closure (baseD ℓ hℓ) := by
    intro k
    by_cases heq : k = q
    · subst heq; rw [sub_self]; exact AddSubmonoid.zero_mem _
    · exact stdVec_sub_mem_closure_baseD hℓ (by show k.1 < q.1; simp [q]; have : k.1 ≠ ℓ - 1 := fun h => heq (Fin.ext h); omega)
  have hi_le : i.1 ≤ ℓ - 2 := by have : i.1 < j.1 := hij; omega
  have hsum : stdVec ℓ i + stdVec ℓ j =
      (stdVec ℓ i - stdVec ℓ p) + (stdVec ℓ j - stdVec ℓ q) + (stdVec ℓ p + stdVec ℓ q) := by abel
  rw [hsum]
  exact AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _ (hmem_le i hi_le) (hmem_q j)) hpq

lemma rootSystemD_isBase (ℓ : ℕ) (hℓ : 3 ≤ ℓ) : (rootSystemD ℓ hℓ).IsBase (baseD ℓ hℓ) := by
  have hsub : baseD ℓ hℓ ⊆ (rootSystemD ℓ hℓ).Φ := by
    rintro _ ⟨i, rfl⟩
    rw [rootSystemD_roots_eq]
    unfold simpleRootD; split_ifs with hlt
    · exact ⟨i, ⟨i.1 + 1, hlt⟩, 1, -1, fun h => by have := congrArg Fin.val h; simp at this,
        Or.inl rfl, Or.inr rfl, by simp [sub_eq_add_neg]⟩
    · exact ⟨⟨ℓ - 2, by omega⟩, ⟨ℓ - 1, by omega⟩, 1, 1,
        fun h => by have := congrArg Fin.val h; simp at this; omega,
        Or.inl rfl, Or.inl rfl, by simp⟩
  have hcomb : ∀ β ∈ (rootSystemD ℓ hℓ).Φ,
      β ∈ AddSubmonoid.closure (baseD ℓ hℓ) ∨ -β ∈ AddSubmonoid.closure (baseD ℓ hℓ) := by
    intro β hβ
    rw [rootSystemD_roots_eq] at hβ
    rcases hβ with ⟨i, j, s₁, s₂, hij, hs₁, hs₂, rfl⟩
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
    · left
      rcases lt_or_gt_of_ne hij with h | h
      · simpa using stdVec_add_mem_closure_baseD hℓ h
      · simpa [add_comm] using stdVec_add_mem_closure_baseD hℓ h
    · rcases lt_or_gt_of_ne hij with h | h
      · left; simpa [sub_eq_add_neg] using stdVec_sub_mem_closure_baseD hℓ h
      · right; simpa [sub_eq_add_neg, add_comm] using stdVec_sub_mem_closure_baseD hℓ h
    · rcases lt_or_gt_of_ne hij with h | h
      · right; simpa [sub_eq_add_neg, add_comm] using stdVec_sub_mem_closure_baseD hℓ h
      · left; simpa [sub_eq_add_neg, add_comm] using stdVec_sub_mem_closure_baseD hℓ h
    · right
      rcases lt_or_gt_of_ne hij with h | h
      · simpa [add_comm] using stdVec_add_mem_closure_baseD hℓ h
      · simpa [add_comm] using stdVec_add_mem_closure_baseD hℓ h
  have hspan : Submodule.span ℝ (baseD ℓ hℓ) = ⊤ := by
    rw [eq_top_iff, ← (rootSystemD ℓ hℓ).span_eq_top, Submodule.span_le]
    intro β hβ
    have hle : AddSubmonoid.closure (baseD ℓ hℓ) ≤ (Submodule.span ℝ (baseD ℓ hℓ)).toAddSubmonoid :=
      AddSubmonoid.closure_le.mpr Submodule.subset_span
    rcases hcomb β hβ with h | h
    · exact hle h
    · simpa using (Submodule.span ℝ (baseD ℓ hℓ)).neg_mem (hle h)
  have hli : LinearIndepOn ℝ (fun x : EuclideanSpace ℝ (Fin ℓ) => x) (baseD ℓ hℓ) := by
    have htop : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin ℓ))) ≤ Submodule.span ℝ (Set.range (simpleRootD ℓ hℓ)) := by
      rw [← baseD, hspan]
    have hcard : Fintype.card (Fin ℓ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin ℓ)) := by
      rw [finrank_euclideanSpace_fin, Fintype.card_fin]
    have hli_f : LinearIndependent ℝ (simpleRootD ℓ hℓ) :=
      linearIndependent_of_top_le_span_of_card_eq_finrank htop hcard
    rw [baseD]
    exact (linearIndepOn_id_range_iff (simpleRootD_injective ℓ hℓ)).mpr hli_f
  exact ⟨hsub, hli, hspan, hcomb⟩

def baseDOrd (ℓ : ℕ) (hℓ : 3 ≤ ℓ) : Fin ℓ ≃ baseD ℓ hℓ :=
  Equiv.ofBijective (fun i => ⟨simpleRootD ℓ hℓ i, ⟨i, rfl⟩⟩)
    ⟨fun i j h => simpleRootD_injective ℓ hℓ (congrArg Subtype.val h),
     fun ⟨_, i, hi⟩ => ⟨i, Subtype.ext hi⟩⟩

private lemma cartanMatrix_D_apply {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (a b : Fin ℓ) :
    (CartanMatrix.D ℓ a b : ℤ) =
      if a.1 = b.1 then 2
      else if (a.1 + 1 = b.1 ∧ b.1 + 2 < ℓ) ∨ (b.1 + 1 = a.1 ∧ a.1 + 2 < ℓ) ∨
              (a.1 + 3 = ℓ ∧ (b.1 + 2 = ℓ ∨ b.1 + 1 = ℓ)) ∨
              (b.1 + 3 = ℓ ∧ (a.1 + 2 = ℓ ∨ a.1 + 1 = ℓ)) then -1 else 0 := by
  simp only [CartanMatrix.D, Matrix.of_apply, Fin.ext_iff, show ¬ (ℓ ≤ 2) by omega, ↓reduceIte]
  split_ifs <;> omega

lemma rootSystemD_orderedCartanMatrix (ℓ : ℕ) (hℓ : 3 ≤ ℓ) :
    (rootSystemD ℓ hℓ).orderedCartanMatrix (rootSystemD_isBase ℓ hℓ) (baseDOrd ℓ hℓ) =
      (TauCeti.DynkinType.D ℓ).cartanMatrix := by
  ext i j
  apply Int.cast_injective (α := ℝ)
  rw [(rootSystemD ℓ hℓ).orderedCartanMatrix_cast]
  change cartanBracket (simpleRootD ℓ hℓ i) (simpleRootD ℓ hℓ j) = ((CartanMatrix.D ℓ i j : ℤ) : ℝ)
  have hnorm : ∀ k : Fin ℓ, ⟪simpleRootD ℓ hℓ k, simpleRootD ℓ hℓ k⟫ = 2 := fun k =>
    ((rootSystemD_isBase ℓ hℓ).1 ⟨k, rfl⟩).2
  rw [cartanBracket, hnorm j, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [cartanMatrix_D_apply hℓ]
  unfold simpleRootD
  by_cases hi : i.1 + 1 < ℓ <;> by_cases hj : j.1 + 1 < ℓ
  · simp only [hi, hj, ↓reduceDIte]
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec]
    have e1 : (i = j) ↔ (i.1 = j.1) := Fin.ext_iff
    have e2 : (i = ⟨j.1 + 1, hj⟩) ↔ (i.1 = j.1 + 1) := Fin.ext_iff
    have e3 : (⟨i.1 + 1, hi⟩ = j) ↔ (i.1 + 1 = j.1) := Fin.ext_iff
    have e4 : ((⟨i.1 + 1, hi⟩ : Fin ℓ) = ⟨j.1 + 1, hj⟩) ↔ (i.1 = j.1) := by simp [Fin.ext_iff]
    simp only [e1, e2, e3, e4]
    by_cases h1 : i.1 = j.1
    · rw [if_pos h1]; simp [h1]; norm_num
    · rw [if_neg h1]
      by_cases h2 : i.1 + 1 = j.1
      · have h2' : (i.1 + 1 = j.1 ∧ j.1 + 2 < ℓ) ∨ (j.1 + 1 = i.1 ∧ i.1 + 2 < ℓ) ∨
            (i.1 + 3 = ℓ ∧ (j.1 + 2 = ℓ ∨ j.1 + 1 = ℓ)) ∨
            (j.1 + 3 = ℓ ∧ (i.1 + 2 = ℓ ∨ i.1 + 1 = ℓ)) := by omega
        rw [if_pos h2']; simp [h1, h2, show ¬ (i.1 = j.1 + 1) by omega]
      · by_cases h3 : i.1 = j.1 + 1
        · have h3' : (i.1 + 1 = j.1 ∧ j.1 + 2 < ℓ) ∨ (j.1 + 1 = i.1 ∧ i.1 + 2 < ℓ) ∨
              (i.1 + 3 = ℓ ∧ (j.1 + 2 = ℓ ∨ j.1 + 1 = ℓ)) ∨
              (j.1 + 3 = ℓ ∧ (i.1 + 2 = ℓ ∨ i.1 + 1 = ℓ)) := by omega
          rw [if_pos h3']; simp [h3]; omega
        · have hf : ¬ ((i.1 + 1 = j.1 ∧ j.1 + 2 < ℓ) ∨ (j.1 + 1 = i.1 ∧ i.1 + 2 < ℓ) ∨
              (i.1 + 3 = ℓ ∧ (j.1 + 2 = ℓ ∨ j.1 + 1 = ℓ)) ∨
              (j.1 + 3 = ℓ ∧ (i.1 + 2 = ℓ ∨ i.1 + 1 = ℓ))) := by omega
          rw [if_neg hf]; simp [h1, h2, h3]
  · simp only [hi, hj, ↓reduceDIte]
    rw [inner_sub_left, inner_add_right, inner_add_right,
      inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec]
    have hj_eq : j.1 = ℓ - 1 := by omega
    have e1 : (i = ⟨ℓ - 2, by omega⟩) ↔ (i.1 = ℓ - 2) := Fin.ext_iff
    have e2 : (i = ⟨ℓ - 1, by omega⟩) ↔ False := by simp [Fin.ext_iff]; omega
    have e3 : ((⟨i.1 + 1, hi⟩ : Fin ℓ) = ⟨ℓ - 2, by omega⟩) ↔ (i.1 + 1 = ℓ - 2) := Fin.ext_iff
    have e4 : ((⟨i.1 + 1, hi⟩ : Fin ℓ) = ⟨ℓ - 1, by omega⟩) ↔ (i.1 = ℓ - 2) := by simp [Fin.ext_iff]; omega
    simp only [e1, e2, e3, e4]
    rw [if_neg (show i.1 ≠ j.1 by omega)]
    by_cases h1 : i.1 = ℓ - 2
    · have hf : ¬ ((i.1 + 1 = j.1 ∧ j.1 + 2 < ℓ) ∨ (j.1 + 1 = i.1 ∧ i.1 + 2 < ℓ) ∨
          (i.1 + 3 = ℓ ∧ (j.1 + 2 = ℓ ∨ j.1 + 1 = ℓ)) ∨
          (j.1 + 3 = ℓ ∧ (i.1 + 2 = ℓ ∨ i.1 + 1 = ℓ))) := by omega
      rw [if_neg hf]; simp [h1, show ¬ (i.1 + 1 = ℓ - 2) by omega]
    · by_cases h2 : i.1 + 1 = ℓ - 2
      · have ht : (i.1 + 1 = j.1 ∧ j.1 + 2 < ℓ) ∨ (j.1 + 1 = i.1 ∧ i.1 + 2 < ℓ) ∨
            (i.1 + 3 = ℓ ∧ (j.1 + 2 = ℓ ∨ j.1 + 1 = ℓ)) ∨
            (j.1 + 3 = ℓ ∧ (i.1 + 2 = ℓ ∨ i.1 + 1 = ℓ)) := by omega
        rw [if_pos ht]; simp [h1, h2]
      · have hf : ¬ ((i.1 + 1 = j.1 ∧ j.1 + 2 < ℓ) ∨ (j.1 + 1 = i.1 ∧ i.1 + 2 < ℓ) ∨
            (i.1 + 3 = ℓ ∧ (j.1 + 2 = ℓ ∨ j.1 + 1 = ℓ)) ∨
            (j.1 + 3 = ℓ ∧ (i.1 + 2 = ℓ ∨ i.1 + 1 = ℓ))) := by omega
        rw [if_neg hf]; simp [h1, h2]
  · simp only [hi, hj, ↓reduceDIte]
    rw [inner_add_left, inner_sub_right, inner_sub_right,
      inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec]
    have hi_eq : i.1 = ℓ - 1 := by omega
    have e1 : ((⟨ℓ - 2, by omega⟩ : Fin ℓ) = j) ↔ (j.1 = ℓ - 2) := by simp [Fin.ext_iff, eq_comm]
    have e2 : ((⟨ℓ - 2, by omega⟩ : Fin ℓ) = ⟨j.1 + 1, hj⟩) ↔ (j.1 + 1 = ℓ - 2) := by simp [Fin.ext_iff, eq_comm]
    have e3 : ((⟨ℓ - 1, by omega⟩ : Fin ℓ) = j) ↔ False := by simp [Fin.ext_iff]; omega
    have e4 : ((⟨ℓ - 1, by omega⟩ : Fin ℓ) = ⟨j.1 + 1, hj⟩) ↔ (j.1 = ℓ - 2) := by simp [Fin.ext_iff]; omega
    simp only [e1, e2, e3, e4]
    rw [if_neg (show i.1 ≠ j.1 by omega)]
    by_cases h1 : j.1 = ℓ - 2
    · have hf : ¬ ((i.1 + 1 = j.1 ∧ j.1 + 2 < ℓ) ∨ (j.1 + 1 = i.1 ∧ i.1 + 2 < ℓ) ∨
          (i.1 + 3 = ℓ ∧ (j.1 + 2 = ℓ ∨ j.1 + 1 = ℓ)) ∨
          (j.1 + 3 = ℓ ∧ (i.1 + 2 = ℓ ∨ i.1 + 1 = ℓ))) := by omega
      rw [if_neg hf]; simp [h1, show ¬ (j.1 + 1 = ℓ - 2) by omega]
    · by_cases h2 : j.1 + 1 = ℓ - 2
      · have ht : (i.1 + 1 = j.1 ∧ j.1 + 2 < ℓ) ∨ (j.1 + 1 = i.1 ∧ i.1 + 2 < ℓ) ∨
            (i.1 + 3 = ℓ ∧ (j.1 + 2 = ℓ ∨ j.1 + 1 = ℓ)) ∨
            (j.1 + 3 = ℓ ∧ (i.1 + 2 = ℓ ∨ i.1 + 1 = ℓ)) := by omega
        rw [if_pos ht]; simp [h1, h2]
      · have hf : ¬ ((i.1 + 1 = j.1 ∧ j.1 + 2 < ℓ) ∨ (j.1 + 1 = i.1 ∧ i.1 + 2 < ℓ) ∨
            (i.1 + 3 = ℓ ∧ (j.1 + 2 = ℓ ∨ j.1 + 1 = ℓ)) ∨
            (j.1 + 3 = ℓ ∧ (i.1 + 2 = ℓ ∨ i.1 + 1 = ℓ))) := by omega
        rw [if_neg hf]; simp [h1, h2]
  · simp only [hi, hj, ↓reduceDIte]
    rw [inner_add_left, inner_add_right, inner_add_right,
      inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec]
    have hij : i.1 = j.1 := by omega
    have hne : (⟨ℓ - 2, by omega⟩ : Fin ℓ) ≠ ⟨ℓ - 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    simp [hij, hne, hne.symm]; norm_num

lemma rootSystemD_isIrreducible {ℓ : ℕ} (hℓ : 3 ≤ ℓ) : (rootSystemD ℓ hℓ).IsIrreducible := by
  rw [(rootSystemD ℓ hℓ).isIrreducible_iff_coxeterGraph_connected (rootSystemD_isBase ℓ hℓ)]
  have : Nonempty (baseD ℓ hℓ) := ⟨⟨simpleRootD ℓ hℓ ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩⟩⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  let ord := baseDOrd ℓ hℓ
  have hadj_of_cart : ∀ a b : Fin ℓ, CartanMatrix.D ℓ a b ≠ 0 → a ≠ b →
      ((rootSystemD ℓ hℓ).coxeterGraph (rootSystemD_isBase ℓ hℓ)).Adj (ord a) (ord b) := by
    intro a b hnz hab
    refine ⟨ord.injective.ne hab, ?_⟩
    have hM := congrFun₂ (rootSystemD_orderedCartanMatrix ℓ hℓ) a b
    have hMR : ((CartanMatrix.D ℓ a b : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hnz
    have hbr := (rootSystemD ℓ hℓ).orderedCartanMatrix_cast (rootSystemD_isBase ℓ hℓ) ord a b
    rw [hM] at hbr
    intro h0
    have : cartanBracket (ord a).1 (ord b).1 = 0 := by rw [cartanBracket, h0]; simp
    exact hMR (hbr.trans this)
  -- Every node `k < ℓ - 1` reaches `⟨0, _⟩` along the chain `0 - 1 - … - (ℓ - 2)`, and `ℓ - 1` is adjacent to `ℓ - 3`!
  have hchain : ∀ m : ℕ, ∀ (hm : m < ℓ - 1),
      ((rootSystemD ℓ hℓ).coxeterGraph (rootSystemD_isBase ℓ hℓ)).Reachable
        (ord ⟨0, by omega⟩) (ord ⟨m, by omega⟩) := by
    intro m
    induction m with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ m ih =>
      intro hm
      refine (ih (by omega)).trans (hadj_of_cart ⟨m, by omega⟩ ⟨m + 1, by omega⟩ ?_
        (fun h => by have := congrArg Fin.val h; simp at this)).reachable
      rw [cartanMatrix_D_apply hℓ]
      have hcond : (m + 1 = m + 1 ∧ m + 1 + 2 < ℓ) ∨ (m + 1 + 1 = m ∧ m + 2 < ℓ) ∨
          (m + 3 = ℓ ∧ (m + 1 + 2 = ℓ ∨ m + 1 + 1 = ℓ)) ∨
          (m + 1 + 3 = ℓ ∧ (m + 2 = ℓ ∨ m + 1 = ℓ)) := by
        by_cases hlt : m + 1 + 2 < ℓ
        · exact Or.inl ⟨rfl, hlt⟩
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, Or.inl (by omega)⟩))
      rw [if_neg (show m ≠ m + 1 by omega), if_pos hcond]
      decide
  have hall0 : ∀ a : Fin ℓ,
      ((rootSystemD ℓ hℓ).coxeterGraph (rootSystemD_isBase ℓ hℓ)).Reachable
        (ord ⟨0, by omega⟩) (ord a) := by
    intro a
    by_cases ha : a.1 < ℓ - 1
    · exact hchain a.1 ha
    · have haeq : a = ⟨ℓ - 1, by omega⟩ := Fin.ext (by change a.1 = ℓ - 1; omega)
      rw [haeq]
      refine (hchain (ℓ - 3) (by omega)).trans (hadj_of_cart ⟨ℓ - 3, by omega⟩ ⟨ℓ - 1, by omega⟩ ?_
        (fun h => by have := congrArg Fin.val h; simp at this; omega)).reachable
      rw [cartanMatrix_D_apply hℓ]
      have hcond : (ℓ - 3 + 1 = ℓ - 1 ∧ ℓ - 1 + 2 < ℓ) ∨ (ℓ - 1 + 1 = ℓ - 3 ∧ ℓ - 3 + 2 < ℓ) ∨
          (ℓ - 3 + 3 = ℓ ∧ (ℓ - 1 + 2 = ℓ ∨ ℓ - 1 + 1 = ℓ)) ∨
          (ℓ - 1 + 3 = ℓ ∧ (ℓ - 3 + 2 = ℓ ∨ ℓ - 3 + 1 = ℓ)) :=
        Or.inr (Or.inr (Or.inl ⟨by omega, Or.inr (by omega)⟩))
      simp only [show ℓ - 3 ≠ ℓ - 1 by omega, hcond, ↓reduceIte]
      decide
  have hu := hall0 (ord.symm u)
  have hv := hall0 (ord.symm v)
  simpa using hu.symm.trans hv

theorem rootSystemD_dynkinType {ℓ : ℕ} (hℓ : 4 ≤ ℓ) :
    (rootSystemD ℓ (by omega)).dynkinType (rootSystemD_isIrreducible (by omega)) = .D ℓ :=
  ((rootSystemD ℓ (by omega)).dynkinType_eq_iff (rootSystemD_isIrreducible (by omega))
    (rootSystemD_isBase ℓ (by omega)) (show (TauCeti.DynkinType.D ℓ).Valid from hℓ)).mpr
    ⟨baseDOrd ℓ (by omega), rootSystemD_orderedCartanMatrix ℓ (by omega)⟩

theorem rootSystemD_posRoots_eq (ℓ : ℕ) (hℓ : 3 ≤ ℓ) :
    (rootSystemD ℓ hℓ).posRoots (baseD ℓ hℓ) =
      {x : EuclideanSpace ℝ (Fin ℓ) |
        ∃ i j : Fin ℓ, i < j ∧ (x = stdVec ℓ i - stdVec ℓ j ∨ x = stdVec ℓ i + stdVec ℓ j)} := by
  ext x
  have hdisj := (rootSystemD ℓ hℓ).posRoots_disjoint_negRoots (rootSystemD_isBase ℓ hℓ)
  constructor
  · rintro ⟨hxΦ, hcl⟩
    have hx := (rootSystemD_roots_eq ℓ hℓ) ▸ hxΦ
    rcases hx with ⟨i, j, s₁, s₂, hij, hs₁, hs₂, rfl⟩
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
    · rcases lt_or_gt_of_ne hij with h | h
      · exact ⟨i, j, h, Or.inr (by simp)⟩
      · exact ⟨j, i, h, Or.inr (by simp [add_comm])⟩
    · rcases lt_or_gt_of_ne hij with h | h
      · exact ⟨i, j, h, Or.inl (by simp [sub_eq_add_neg])⟩
      · exfalso
        exact Set.disjoint_left.mp hdisj ⟨hxΦ, hcl⟩
          ⟨hxΦ, by simpa [sub_eq_add_neg, add_comm] using stdVec_sub_mem_closure_baseD hℓ h⟩
    · rcases lt_or_gt_of_ne hij with h | h
      · exfalso
        exact Set.disjoint_left.mp hdisj ⟨hxΦ, hcl⟩
          ⟨hxΦ, by simpa [sub_eq_add_neg, add_comm] using stdVec_sub_mem_closure_baseD hℓ h⟩
      · exact ⟨j, i, h, Or.inl (by simp [sub_eq_add_neg, add_comm])⟩
    · exfalso
      rcases lt_or_gt_of_ne hij with h | h
      · exact Set.disjoint_left.mp hdisj ⟨hxΦ, hcl⟩
          ⟨hxΦ, by simpa [add_comm] using stdVec_add_mem_closure_baseD hℓ h⟩
      · exact Set.disjoint_left.mp hdisj ⟨hxΦ, hcl⟩
          ⟨hxΦ, by simpa [add_comm] using stdVec_add_mem_closure_baseD hℓ h⟩
  · rintro ⟨i, j, hij, rfl | rfl⟩
    · exact ⟨(rootSystemD_roots_eq ℓ hℓ).symm ▸ ⟨i, j, 1, -1, Fin.ne_of_lt hij, Or.inl rfl, Or.inr rfl, by simp [sub_eq_add_neg]⟩,
        stdVec_sub_mem_closure_baseD hℓ hij⟩
    · exact ⟨(rootSystemD_roots_eq ℓ hℓ).symm ▸ ⟨i, j, 1, 1, Fin.ne_of_lt hij, Or.inl rfl, Or.inl rfl, by simp⟩,
        stdVec_add_mem_closure_baseD hℓ hij⟩

theorem rootSystemD_posRoots_ncard (ℓ : ℕ) (hℓ : 3 ≤ ℓ) :
    ((rootSystemD ℓ hℓ).posRoots (baseD ℓ hℓ)).ncard = ℓ ^ 2 - ℓ := by
  rw [rootSystemD_posRoots_eq]
  -- `Φ⁺(D_ℓ) = Φ⁺(B_ℓ) \ {ε_i}`!
  let S₁ : Set (EuclideanSpace ℝ (Fin ℓ)) := Set.range (stdVec ℓ)
  let S₂₃ : Set (EuclideanSpace ℝ (Fin ℓ)) :=
    {x : EuclideanSpace ℝ (Fin ℓ) |
      ∃ i j : Fin ℓ, i < j ∧ (x = stdVec ℓ i - stdVec ℓ j ∨ x = stdVec ℓ i + stdVec ℓ j)}
  have hunion : (rootSystemB ℓ).posRoots (baseB ℓ) = S₁ ∪ S₂₃ := by
    rw [rootSystemB_posRoots_eq]; ext x; simp [S₁, S₂₃, Set.mem_range, eq_comm]
  have hdisj : Disjoint S₁ S₂₃ := Set.disjoint_left.mpr fun x hx1 hx23 => by
    rcases hx1 with ⟨i, rfl⟩
    have h1 : ⟪stdVec ℓ i, stdVec ℓ i⟫ = 1 := by rw [inner_stdVec]; simp
    rcases hx23 with ⟨a, b, hab, heq | heq⟩
    · have h2 : ⟪stdVec ℓ a - stdVec ℓ b, stdVec ℓ a - stdVec ℓ b⟫ = 2 := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec]
        simp [Fin.ne_of_lt hab, (Fin.ne_of_lt hab).symm]; norm_num
      rw [← heq, h1] at h2; norm_num at h2
    · have h2 : ⟪stdVec ℓ a + stdVec ℓ b, stdVec ℓ a + stdVec ℓ b⟫ = 2 := by
        rw [inner_add_left, inner_add_right, inner_add_right, inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec]
        simp [Fin.ne_of_lt hab, (Fin.ne_of_lt hab).symm]; norm_num
      rw [← heq, h1] at h2; norm_num at h2
  have h1 : S₁.ncard = ℓ := by
    have hinj : Function.Injective (stdVec ℓ) := fun i j h => by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin ℓ) => v i) h
      simp at this; by_contra hij; simp [hij] at this
    dsimp only [S₁]
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin]
  have hfinB : ((rootSystemB ℓ).posRoots (baseB ℓ)).Finite := (rootSystemB ℓ).finite.subset fun _ h => h.1
  have hfin23 : S₂₃.Finite := hfinB.subset (by rw [hunion]; exact Set.subset_union_right)
  have hB := rootSystemB_posRoots_ncard ℓ
  rw [hunion, Set.ncard_union_eq hdisj (Set.finite_range _) hfin23, h1] at hB
  change S₂₃.ncard = ℓ ^ 2 - ℓ
  omega

/-- Subgroup of `(Fin ℓ → ℤˣ)` consisting of even sign changes `∏ ε_i = 1` (isomorphic to `(ℤ/2ℤ)^{ℓ-1}`). -/
def evenSignSubgroup (ℓ : ℕ) : Subgroup (Fin ℓ → ℤˣ) where
  carrier := {ε | ∏ i : Fin ℓ, ε i = 1}
  mul_mem' {a b} ha hb := by
    change ∏ i : Fin ℓ, a i * b i = 1
    rw [Finset.prod_mul_distrib]; change (∏ i, a i) * (∏ i, b i) = 1
    rw [show ∏ i, a i = 1 from ha, show ∏ i, b i = 1 from hb, mul_one]
  one_mem' := by simp
  inv_mem' {a} ha := by
    change ∏ i : Fin ℓ, (a i)⁻¹ = 1
    rw [Finset.prod_inv_distrib, show ∏ i, a i = 1 from ha, inv_one]

/-- Coordinate permutation action of `S_ℓ` on `evenSignSubgroup ℓ`. -/
def permEvenSignAction (ℓ : ℕ) : Equiv.Perm (Fin ℓ) →* MulAut (evenSignSubgroup ℓ) where
  toFun π :=
    { toFun := fun ε => ⟨fun i => ε.1 (π.symm i), by
        change ∏ i : Fin ℓ, ε.1 (π.symm i) = 1
        rw [Equiv.prod_comp π.symm ε.1]; exact ε.2⟩
      invFun := fun ε => ⟨fun i => ε.1 (π i), by
        change ∏ i : Fin ℓ, ε.1 (π i) = 1
        rw [Equiv.prod_comp π ε.1]; exact ε.2⟩
      left_inv := fun ε => Subtype.ext (funext fun i => by simp)
      right_inv := fun ε => Subtype.ext (funext fun i => by simp)
      map_mul' := fun _ _ => Subtype.ext (funext fun _ => rfl) }
  map_one' := MulEquiv.ext fun _ => Subtype.ext (funext fun _ => rfl)
  map_mul' _ _ := MulEquiv.ext fun _ => Subtype.ext (funext fun _ => rfl)

/-- **Table 1 / §12.1**: `W(D_ℓ) ≃* (ℤ/2ℤ)^{ℓ-1} ⋊ S_ℓ` (`evenSignSubgroup ℓ ⋊ S_ℓ`), order `2^{ℓ-1} · ℓ!`. -/
theorem rootSystemD_weylGroup_equiv (ℓ : ℕ) (hℓ : 3 ≤ ℓ) :
    Nonempty ((rootSystemD ℓ hℓ).weylGroup ≃*
      (evenSignSubgroup ℓ ⋊[permEvenSignAction ℓ] Equiv.Perm (Fin ℓ))) := by
  let ι : (evenSignSubgroup ℓ ⋊[permEvenSignAction ℓ] Equiv.Perm (Fin ℓ)) →*
      ((Fin ℓ → ℤˣ) ⋊[permSignAction ℓ] Equiv.Perm (Fin ℓ)) :=
    { toFun := fun g => ⟨g.left.1, g.right⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hι_inj : Function.Injective ι := fun a b h =>
    SemidirectProduct.ext (Subtype.ext (congrArg (fun x => x.left) h))
      (congrArg (fun x => x.right) h)
  let ψ := (signedPermHom ℓ).comp ι
  have hψ_inj : Function.Injective ψ := (signedPermHom_injective ℓ).comp hι_inj
  have hpair_sign : ∀ {i j : Fin ℓ}, i ≠ j →
      Function.update (Function.update (1 : Fin ℓ → ℤˣ) i (-1)) j (-1) ∈ evenSignSubgroup ℓ := by
    intro i j hij
    change ∏ k : Fin ℓ, Function.update (Function.update (1 : Fin ℓ → ℤˣ) i (-1)) j (-1) k = 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
        Function.update (Function.update (1 : Fin ℓ → ℤˣ) i (-1)) j (-1) k = 1 :=
      Finset.prod_eq_one fun k hk => by
        simp [(Finset.mem_erase.mp hk).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
    rw [hrest, mul_one]; simp [hij]
  have hswap_refl : ∀ {i j : Fin ℓ}, i ≠ j →
      ψ (SemidirectProduct.inr (Equiv.swap i j)) = reflectionEquiv (stdVec ℓ i - stdVec ℓ j) := by
    intro i j hij
    apply LinearEquiv.ext; intro x; ext k
    rw [reflectionEquiv_apply, reflection_apply, cartanBracket]
    have hnorm : ⟪stdVec ℓ i - stdVec ℓ j, stdVec ℓ i - stdVec ℓ j⟫ = 2 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec]
      simp [hij, hij.symm]; norm_num
    rw [hnorm, inner_sub_right, inner_stdVec_right, inner_stdVec_right]
    change ((1 : ℤ) : ℝ) * x (Equiv.swap i j k) =
      x k - (2 * (x i - x j) / 2) * (stdVec ℓ i k - stdVec ℓ j k)
    by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hij.symm]
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]
  have hswap_neg_refl : ∀ {i j : Fin ℓ} (hij : i ≠ j),
      ψ ⟨⟨Function.update (Function.update 1 i (-1)) j (-1), hpair_sign hij⟩, Equiv.swap i j⟩ =
        reflectionEquiv (stdVec ℓ i + stdVec ℓ j) := by
    intro i j hij
    apply LinearEquiv.ext; intro x; ext k
    rw [reflectionEquiv_apply, reflection_apply, cartanBracket]
    have hnorm : ⟪stdVec ℓ i + stdVec ℓ j, stdVec ℓ i + stdVec ℓ j⟫ = 2 := by
      rw [inner_add_left, inner_add_right, inner_add_right, inner_stdVec, inner_stdVec, inner_stdVec, inner_stdVec]
      simp [hij, hij.symm]; norm_num
    rw [hnorm, inner_add_right, inner_stdVec_right, inner_stdVec_right]
    change (((Function.update (Function.update (1 : Fin ℓ → ℤˣ) i (-1)) j (-1) k : ℤˣ) : ℤ) : ℝ) *
      x (Equiv.swap i j k) = x k - (2 * (x i + x j) / 2) * (stdVec ℓ i k + stdVec ℓ j k)
    by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hij.symm]
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]
  have hrange : ψ.range = (rootSystemD ℓ hℓ).weylGroup := by
    apply le_antisymm
    · rintro _ ⟨⟨⟨ε, hε⟩, π⟩, rfl⟩
      have hdecomp : (⟨⟨ε, hε⟩, π⟩ : evenSignSubgroup ℓ ⋊[permEvenSignAction ℓ] Equiv.Perm (Fin ℓ)) =
          SemidirectProduct.inl ⟨ε, hε⟩ * SemidirectProduct.inr π := by ext <;> simp
      rw [hdecomp, map_mul]
      refine Subgroup.mul_mem _ ?_ ?_
      · -- Every even sign change is a product of pairwise sign flips `s_{i,j} = σ_{ε_i+ε_j} σ_{ε_i-ε_j}`!
        have hpair_mem : ∀ {i j : Fin ℓ} (hij : i ≠ j),
            ψ (SemidirectProduct.inl ⟨Function.update (Function.update 1 i (-1)) j (-1), hpair_sign hij⟩) ∈
              (rootSystemD ℓ hℓ).weylGroup := by
          intro i j hij
          have hmul : SemidirectProduct.inl (φ := permEvenSignAction ℓ)
              ⟨Function.update (Function.update 1 i (-1)) j (-1), hpair_sign hij⟩ =
              ⟨⟨Function.update (Function.update 1 i (-1)) j (-1), hpair_sign hij⟩, Equiv.swap i j⟩ *
              SemidirectProduct.inr (Equiv.swap i j) := by
            ext k <;> simp
          rw [hmul, map_mul, hswap_neg_refl hij, hswap_refl hij]
          exact Subgroup.mul_mem _
            ((rootSystemD ℓ hℓ).reflectionEquiv_mem_weylGroup
              ((rootSystemD_roots_eq ℓ hℓ).symm ▸ ⟨i, j, 1, 1, hij, Or.inl rfl, Or.inl rfl, by simp⟩))
            ((rootSystemD ℓ hℓ).reflectionEquiv_mem_weylGroup
              ((rootSystemD_roots_eq ℓ hℓ).symm ▸ ⟨i, j, 1, -1, hij, Or.inl rfl, Or.inr rfl, by simp [sub_eq_add_neg]⟩))
        -- Induction on cardinality of `S = {i | ε i = -1}` (which is even since `∏ ε_i = 1`):
        let S : Finset (Fin ℓ) := Finset.univ.filter fun i => ε i = -1
        have hS_even : Even S.card := by
          have hprod : ∏ i : Fin ℓ, ε i = (-1 : ℤˣ) ^ S.card := by
            calc ∏ i : Fin ℓ, ε i = (∏ i ∈ S, ε i) * (∏ i ∈ Sᶜ, ε i) :=
                  (Finset.prod_mul_prod_compl S ε).symm
              _ = (∏ _i ∈ S, (-1 : ℤˣ)) * (∏ _i ∈ Sᶜ, (1 : ℤˣ)) := by
                  congr 1
                  · exact Finset.prod_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
                  · exact Finset.prod_congr rfl fun i hi => by
                      have hne : ε i ≠ -1 := fun h =>
                        (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
                      exact (Int.units_eq_one_or (ε i)).resolve_right hne
              _ = (-1 : ℤˣ) ^ S.card := by simp
          change ∏ i : Fin ℓ, ε i = 1 at hε
          rw [hprod] at hε
          rcases Nat.even_or_odd S.card with h | ⟨k, hk⟩
          · exact h
          · exfalso
            rw [hk, pow_add, pow_mul] at hε
            simp at hε
        have hgen : ∀ n : ℕ, ∀ (T : Finset (Fin ℓ)), T.card = 2 * n →
            ∀ (hT : (fun i => if i ∈ T then (-1 : ℤˣ) else 1) ∈ evenSignSubgroup ℓ),
            ψ (SemidirectProduct.inl ⟨fun i => if i ∈ T then (-1 : ℤˣ) else 1, hT⟩) ∈
              (rootSystemD ℓ hℓ).weylGroup := by
          intro n
          induction n with
          | zero =>
            intro T hTcard hT
            have hTe : T = ∅ := Finset.card_eq_zero.mp (by omega)
            subst hTe
            have : (⟨fun i => if i ∈ (∅ : Finset (Fin ℓ)) then (-1 : ℤˣ) else 1, hT⟩ : evenSignSubgroup ℓ) = 1 :=
              Subtype.ext rfl
            rw [this, map_one, map_one]; exact Subgroup.one_mem _
          | succ n ih =>
            intro T hTcard hT
            have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨i, hiT⟩ := hTne
            have hT1ne : (T.erase i).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hiT]; omega)
            obtain ⟨j, hjT1⟩ := hT1ne
            have hij : i ≠ j := (Finset.mem_erase.mp hjT1).1.symm
            have hjT : j ∈ T := (Finset.mem_erase.mp hjT1).2
            let T' := (T.erase i).erase j
            have hT'card : T'.card = 2 * n := by
              rw [Finset.card_erase_of_mem hjT1, Finset.card_erase_of_mem hiT]; omega
            have hmul : (fun k => if k ∈ T then (-1 : ℤˣ) else 1) =
                Function.update (Function.update (1 : Fin ℓ → ℤˣ) i (-1)) j (-1) *
                (fun k => if k ∈ T' then (-1 : ℤˣ) else 1) := by
              funext k
              by_cases hki : k = i
              · subst hki; simp [hiT, T', hij]
              · by_cases hkj : k = j
                · subst hkj; simp [hjT, T', hij.symm]
                · simp [T', hki, hkj]
            have hT'mem : (fun k => if k ∈ T' then (-1 : ℤˣ) else 1) ∈ evenSignSubgroup ℓ := by
              have h1 := hpair_sign hij
              have h2 : (fun k => if k ∈ T' then (-1 : ℤˣ) else 1) =
                  (Function.update (Function.update (1 : Fin ℓ → ℤˣ) i (-1)) j (-1))⁻¹ *
                    (fun k => if k ∈ T then (-1 : ℤˣ) else 1) := by
                rw [hmul, inv_mul_cancel_left]
              rw [h2]; exact Subgroup.mul_mem _ (Subgroup.inv_mem _ h1) hT
            have heq_sub : (⟨fun k => if k ∈ T then (-1 : ℤˣ) else 1, hT⟩ : evenSignSubgroup ℓ) =
                ⟨Function.update (Function.update 1 i (-1)) j (-1), hpair_sign hij⟩ *
                ⟨fun k => if k ∈ T' then (-1 : ℤˣ) else 1, hT'mem⟩ := Subtype.ext hmul
            rw [heq_sub, map_mul, map_mul]
            exact Subgroup.mul_mem _ (hpair_mem hij) (ih T' hT'card hT'mem)
        obtain ⟨n, hn⟩ := hS_even
        have hεeq : (⟨ε, hε⟩ : evenSignSubgroup ℓ) =
            ⟨fun i => if i ∈ S then (-1 : ℤˣ) else 1, by
              have hfun : ε = fun i => if i ∈ S then (-1 : ℤˣ) else 1 := by
                funext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
                rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
              exact hfun ▸ hε⟩ := by
          apply Subtype.ext; funext i
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
        rw [hεeq]
        exact hgen n S (by omega) _
      · clear hdecomp
        induction π using Equiv.Perm.swap_induction_on with
        | one => rw [map_one, map_one]; exact Subgroup.one_mem _
        | swap_mul f x y hxy ih =>
          rw [map_mul, map_mul]
          refine Subgroup.mul_mem _ ?_ ih
          rw [hswap_refl hxy]
          exact (rootSystemD ℓ hℓ).reflectionEquiv_mem_weylGroup
            ((rootSystemD_roots_eq ℓ hℓ).symm ▸ ⟨x, y, 1, -1, hxy, Or.inl rfl, Or.inr rfl, by simp [sub_eq_add_neg]⟩)
    · rw [HumphreysRootSystem.weylGroup, Subgroup.closure_le]
      rintro _ ⟨α, hα, rfl⟩
      rw [rootSystemD_roots_eq] at hα
      rcases hα with ⟨i, j, s₁, s₂, hij, hs₁, hs₂, rfl⟩
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
      · exact ⟨⟨⟨Function.update (Function.update 1 i (-1)) j (-1), hpair_sign hij⟩, Equiv.swap i j⟩,
          by simpa using hswap_neg_refl hij⟩
      · exact ⟨SemidirectProduct.inr (Equiv.swap i j), by simpa [sub_eq_add_neg] using hswap_refl hij⟩
      · refine ⟨SemidirectProduct.inr (Equiv.swap i j), ?_⟩
        have : ((-1 : ℤ) : ℝ) • stdVec ℓ i + ((1 : ℤ) : ℝ) • stdVec ℓ j = -(stdVec ℓ i - stdVec ℓ j) := by
          simp; abel
        rw [this, reflectionEquiv_neg]; exact hswap_refl hij
      · refine ⟨⟨⟨Function.update (Function.update 1 i (-1)) j (-1), hpair_sign hij⟩, Equiv.swap i j⟩, ?_⟩
        have : ((-1 : ℤ) : ℝ) • stdVec ℓ i + ((-1 : ℤ) : ℝ) • stdVec ℓ j = -(stdVec ℓ i + stdVec ℓ j) := by
          simp; abel
        rw [this, reflectionEquiv_neg]; exact hswap_neg_refl hij
  exact ⟨((mulEquivRangeOfInjective ψ hψ_inj).trans (MulEquiv.subgroupCongr hrange)).symm⟩

theorem rootSystemD_weylGroup_card (ℓ : ℕ) (hℓ : 3 ≤ ℓ) :
    Nat.card (rootSystemD ℓ hℓ).weylGroup = 2 ^ (ℓ - 1) * ℓ.factorial := by
  obtain ⟨e⟩ := rootSystemD_weylGroup_equiv ℓ hℓ
  rw [Nat.card_congr e.toEquiv]
  have heq : (evenSignSubgroup ℓ ⋊[permEvenSignAction ℓ] Equiv.Perm (Fin ℓ)) ≃
      evenSignSubgroup ℓ × Equiv.Perm (Fin ℓ) :=
    { toFun := fun g => (g.left, g.right)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr heq, Nat.card_prod]
  -- `evenSignSubgroup ℓ ≃ (Fin (ℓ - 1) → ℤˣ)` via dropping the last coordinate (determined by the product)!
  have hinv_mem : ∀ f : Fin (ℓ - 1) → ℤˣ,
      (fun i : Fin ℓ => if h : i.1 < ℓ - 1 then f ⟨i.1, h⟩ else ∏ k : Fin (ℓ - 1), f k) ∈
        evenSignSubgroup ℓ := by
    intro f
    show (∏ i : Fin ℓ, (if h : i.1 < ℓ - 1 then f ⟨i.1, h⟩ else ∏ k : Fin (ℓ - 1), f k)) = 1
    let last : Fin ℓ := ⟨ℓ - 1, by omega⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ last)]
    have hlast : (if h : last.1 < ℓ - 1 then f ⟨last.1, h⟩ else ∏ k : Fin (ℓ - 1), f k) =
        ∏ k : Fin (ℓ - 1), f k := by simp [last]
    rw [hlast]
    have hrest : ∏ i ∈ Finset.univ.erase last,
        (if h : i.1 < ℓ - 1 then f ⟨i.1, h⟩ else ∏ k : Fin (ℓ - 1), f k) =
        ∏ k : Fin (ℓ - 1), f k := by
      refine Finset.prod_bij (fun i hi => ⟨i.1, by
        have hne : i ≠ last := (Finset.mem_erase.mp hi).1
        have : i.1 ≠ ℓ - 1 := fun h => hne (Fin.ext h)
        omega⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro a₁ _ a₂ _ h; exact Fin.ext (congrArg (fun x : Fin (ℓ - 1) => x.1) h)
      · intro k _
        exact ⟨⟨k.1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp [last] at this; omega,
          Finset.mem_univ _⟩, Fin.ext rfl⟩
      · intro i hi
        have hlt : i.1 < ℓ - 1 := by
          have hne : i ≠ last := (Finset.mem_erase.mp hi).1
          have : i.1 ≠ ℓ - 1 := fun h => hne (Fin.ext h); omega
        simp [hlt]
    rw [hrest]
    rcases Int.units_eq_one_or (∏ k : Fin (ℓ - 1), f k) with h | h <;> simp [h]
  let dropEquiv : evenSignSubgroup ℓ ≃ (Fin (ℓ - 1) → ℤˣ) :=
    { toFun := fun ε i => ε.1 ⟨i.1, by omega⟩
      invFun := fun f => ⟨fun i => if h : i.1 < ℓ - 1 then f ⟨i.1, h⟩ else ∏ k : Fin (ℓ - 1), f k, hinv_mem f⟩
      left_inv := fun ⟨ε, hε⟩ => by
        apply Subtype.ext; funext i
        dsimp only
        by_cases hi : i.1 < ℓ - 1
        · simp [hi]
        · simp only [hi, ↓reduceDIte]
          have hieq : i = ⟨ℓ - 1, by omega⟩ := Fin.ext (by change i.1 = ℓ - 1; omega)
          have hprod : ∏ j : Fin ℓ, ε j = ε i * ∏ k : Fin (ℓ - 1), ε ⟨k.1, by omega⟩ := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
            congr 1
            refine Finset.prod_bij (fun j hj => ⟨j.1, by
              have hne : j ≠ i := (Finset.mem_erase.mp hj).1
              have : j.1 ≠ ℓ - 1 := fun h => hne (Fin.ext (by rw [hieq]; exact h))
              omega⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
            · intro a₁ _ a₂ _ h; exact Fin.ext (congrArg (fun x : Fin (ℓ - 1) => x.1) h)
            · intro k _
              exact ⟨⟨k.1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by
                have hk : k.1 = i.1 := congrArg Fin.val h
                omega, Finset.mem_univ _⟩, Fin.ext rfl⟩
            · intro j _; rfl
          change ∏ j : Fin ℓ, ε j = 1 at hε
          rw [hprod] at hε
          rcases Int.units_eq_one_or (ε i) with h1 | h1 <;>
            rcases Int.units_eq_one_or (∏ k : Fin (ℓ - 1), ε ⟨k.1, by omega⟩) with h2 | h2 <;>
            simp_all
      right_inv := fun f => funext fun i => by simp [i.2] }
  rw [Nat.card_congr dropEquiv, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
  have hcardU : Fintype.card ℤˣ = 2 := by decide
  rw [hcardU]

end TypeD

end HumphreysCh3
