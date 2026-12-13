/-
Copyright (c) 2026 Formalize-Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Humphreys.Ch3.Classical12
import TauCeti.LinearAlgebra.RootSystem.E8Coordinates

open scoped RealInnerProductSpace BigOperators

noncomputable section

namespace HumphreysCh3


/-! ## Shared integer-lattice norm helpers for exceptional root systems -/

private lemma int_sq_sum_eq_n_of_odd {n : ℕ} {v : Fin n → ℤ}
    (hodd : ∀ i : Fin n, v i % 2 = 1) (hsum : ∑ i : Fin n, v i ^ 2 = n) :
    ∀ i : Fin n, v i = 1 ∨ v i = -1 := by
  intro i
  have hge : ∀ k : Fin n, 1 ≤ v k ^ 2 := fun k => by
    have hk := hodd k
    have hnz : v k ≠ 0 := by omega
    rcases lt_or_gt_of_ne hnz with h | h <;> nlinarith
  have h1 := Finset.add_sum_erase Finset.univ (fun k => v k ^ 2) (Finset.mem_univ i)
  have hcard : (Finset.univ.erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hrest : (n - 1 : ℤ) ≤ ∑ k ∈ Finset.univ.erase i, v k ^ 2 := by
    have hpos : 0 < n := Fin.pos i
    calc (n - 1 : ℤ) = ∑ _k ∈ Finset.univ.erase i, (1 : ℤ) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]; omega
      _ ≤ ∑ k ∈ Finset.univ.erase i, v k ^ 2 := Finset.sum_le_sum fun k _ => hge k
  have hvi_sq : v i ^ 2 = 1 := by linarith [hge i]
  exact sq_eq_one_iff.mp hvi_sq

private lemma f4_odd_sum_sq_ne_eight {v : Fin 4 → ℤ}
    (hodd : ∀ i : Fin 4, v i % 2 = 1) : ∑ i : Fin 4, v i ^ 2 ≠ 8 := by
  have hsq8 : ∀ i : Fin 4, v i ^ 2 % 8 = 1 := fun i => by
    have hvi := hodd i
    have hdiv : v i = 2 * (v i / 2) + 1 := by omega
    have hsq : v i ^ 2 = 4 * ((v i / 2) * (v i / 2 + 1)) + 1 := by
      calc v i ^ 2 = (2 * (v i / 2) + 1) ^ 2 := by rw [← hdiv]
        _ = 4 * ((v i / 2) * (v i / 2 + 1)) + 1 := by ring
    have hev : (v i / 2) * (v i / 2 + 1) % 2 = 0 := by
      rcases (by omega : (v i / 2) % 2 = 0 ∨ (v i / 2) % 2 = 1) with h1 | h1 <;>
        simp [Int.mul_emod, Int.add_emod, h1]
    obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero hev
    omega
  have hsum8 : (∑ i : Fin 4, v i ^ 2) % 8 = 4 := by
    simp [Fin.sum_univ_four, Int.add_emod, hsq8]
  omega

/-! ## Types `E₈`, `E₇`, `E₆` (Humphreys §12.1, p. 65) -/

section TypeE

/-- Doubled `E₈` lattice `2 · I'' = {v ∈ ℤ⁸ | all v_i same parity ∧ 4 ∣ ∑ v_i}`. -/
def e8DoubledSubgroup : AddSubgroup (Fin 8 → ℤ) where
  carrier := {v : Fin 8 → ℤ | (∀ i : Fin 8, v i % 2 = v 0 % 2) ∧ (∑ i : Fin 8, v i) % 4 = 0}
  zero_mem' := ⟨fun _ => rfl, by simp⟩
  add_mem' := by
    rintro v w ⟨hv1, hv2⟩ ⟨hw1, hw2⟩
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Pi.add_apply]; have := hv1 i; have := hw1 i; omega
    · simp only [Pi.add_apply, Finset.sum_add_distrib]; omega
  neg_mem' := by
    rintro v ⟨hv1, hv2⟩
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Pi.neg_apply]; have := hv1 i; omega
    · simp only [Pi.neg_apply, Finset.sum_neg_distrib]; omega

/-- Core algebraic integrality of `E₈`: for any `v, w ∈ 2 · I''`, `4 ∣ ∑ v_i w_i` (so `⟪v/2, w/2⟫ ∈ ℤ`). -/
lemma e8Doubled_four_dvd_dot {v w : Fin 8 → ℤ}
    (hv : v ∈ e8DoubledSubgroup) (hw : w ∈ e8DoubledSubgroup) :
    (4 : ℤ) ∣ ∑ i : Fin 8, v i * w i := by
  rcases hv with ⟨hv1, hv2⟩
  rcases hw with ⟨hw1, hw2⟩
  have hmod2 : ∀ a : ℤ, a % 2 = 0 ∨ a % 2 = 1 := fun a => by omega
  rcases hmod2 (v 0) with hv0 | hv0 <;> rcases hmod2 (w 0) with hw0 | hw0
  · -- Both even: every `v i * w i` is divisible by 4!
    refine Finset.dvd_sum fun i _ => ?_
    have hvi : v i % 2 = 0 := (hv1 i).trans hv0
    have hwi : w i % 2 = 0 := (hw1 i).trans hw0
    have hv' : v i = 2 * (v i / 2) := by omega
    have hw' : w i = 2 * (w i / 2) := by omega
    refine ⟨(v i / 2) * (w i / 2), ?_⟩
    calc v i * w i = (2 * (v i / 2)) * (2 * (w i / 2)) := by rw [← hv', ← hw']
      _ = 4 * ((v i / 2) * (w i / 2)) := by ring
  · -- `v` even, `w` odd: `v i = 2 u_i`, `w i = 2 t_i + 1`, `∑ v_i w_i = 4 ∑ u_i t_i + 2 ∑ u_i`, and `4 ∣ 2 ∑ u_i`!
    have hsum : ∑ i : Fin 8, v i * w i =
        4 * (∑ i : Fin 8, (v i / 2) * (w i / 2)) + ∑ i : Fin 8, v i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hvi : v i = 2 * (v i / 2) := by have := hv1 i; omega
      have hwi : w i = 2 * (w i / 2) + 1 := by have := hw1 i; omega
      calc v i * w i = (2 * (v i / 2)) * (2 * (w i / 2) + 1) := by rw [← hvi, ← hwi]
        _ = 4 * ((v i / 2) * (w i / 2)) + 2 * (v i / 2) := by ring
        _ = 4 * ((v i / 2) * (w i / 2)) + v i := by rw [← hvi]
    rw [hsum]
    exact dvd_add (dvd_mul_right 4 _) (Int.dvd_of_emod_eq_zero hv2)
  · -- `v` odd, `w` even: symmetric!
    have hsum : ∑ i : Fin 8, v i * w i =
        4 * (∑ i : Fin 8, (v i / 2) * (w i / 2)) + ∑ i : Fin 8, w i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hvi : v i = 2 * (v i / 2) + 1 := by have := hv1 i; omega
      have hwi : w i = 2 * (w i / 2) := by have := hw1 i; omega
      calc v i * w i = (2 * (v i / 2) + 1) * (2 * (w i / 2)) := by rw [← hvi, ← hwi]
        _ = 4 * ((v i / 2) * (w i / 2)) + 2 * (w i / 2) := by ring
        _ = 4 * ((v i / 2) * (w i / 2)) + w i := by rw [← hwi]
    rw [hsum]
    exact dvd_add (dvd_mul_right 4 _) (Int.dvd_of_emod_eq_zero hw2)
  · -- Both odd: `∑ v_i w_i = 4 ∑ u_i t_i + ∑ v_i + ∑ w_i - 8`!
    have hsum : ∑ i : Fin 8, v i * w i =
        4 * (∑ i : Fin 8, (v i / 2) * (w i / 2)) + (∑ i : Fin 8, v i) + (∑ i : Fin 8, w i) - 8 := by
      have h8 : (8 : ℤ) = ∑ _i : Fin 8, (1 : ℤ) := by decide
      rw [h8, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hvi : v i = 2 * (v i / 2) + 1 := by have := hv1 i; omega
      have hwi : w i = 2 * (w i / 2) + 1 := by have := hw1 i; omega
      calc v i * w i = (2 * (v i / 2) + 1) * (2 * (w i / 2) + 1) := by rw [← hvi, ← hwi]
        _ = 4 * ((v i / 2) * (w i / 2)) + (2 * (v i / 2) + 1) + (2 * (w i / 2) + 1) - 1 := by ring
        _ = 4 * ((v i / 2) * (w i / 2)) + v i + w i - 1 := by rw [← hvi, ← hwi]
    rw [hsum]
    exact dvd_sub (dvd_add (dvd_add (dvd_mul_right 4 _) (Int.dvd_of_emod_eq_zero hv2))
      (Int.dvd_of_emod_eq_zero hw2)) ⟨2, by norm_num⟩

/-- Map `v ∈ 2 · I''` to `(1/2) • v ∈ ℝ⁸`. -/
def halfIntVec {n : ℕ} (v : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  (1 / 2 : ℝ) • intLatticeVec v

lemma halfIntVec_injective (n : ℕ) : Function.Injective (halfIntVec (n := n)) := by
  intro v w h
  exact intLatticeVec_injective n (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) h)

lemma inner_halfIntVec {n : ℕ} (v w : Fin n → ℤ) :
    ⟪halfIntVec v, halfIntVec w⟫ = ((∑ i : Fin n, v i * w i : ℤ) : ℝ) / 4 := by
  rw [halfIntVec, halfIntVec, real_inner_smul_left, real_inner_smul_right, inner_intLatticeVec]
  ring

lemma inner_halfIntVec_self {n : ℕ} (v : Fin n → ℤ) :
    ⟪halfIntVec v, halfIntVec v⟫ = ((∑ i : Fin n, v i ^ 2 : ℤ) : ℝ) / 4 := by
  rw [inner_halfIntVec]; congr 2; simp [sq]

/-- Equivalence between `halfIntVec '' e8DoubledSubgroup` and the Bourbaki/Humphreys `E₈` lattice
`I'' = {∑ c_i ε_i + (c / 2) ∑ ε_i | Even (∑ c_i)}` (i.e., coordinate sum is an even integer).

*Prose-level erratum note (Humphreys §12.1, p. 65):* The printed text writes `c + ∑ c_i` even,
whereas the immediately following sentences specify half-integer roots `(1/2) ∑ (-1)^{k(i)} ε_i`
with `∑ k(i)` even and simple root `α₁ = (1/2)(ε₁ + ε₈ - (ε₂ + … + ε₇))` (which has `∑ k(i) = 6`,
so `c = 1`, `∑ c_i = -6` even, `c + ∑ c_i = -5` odd). Both parity choices yield isomorphic `E₈`
lattices; `Even (∑ c_i)` is the one matching Humphreys's explicit roots, base, and Bourbaki Plate VII. -/
theorem mem_e8Lattice_iff_even_coord_sum (x : EuclideanSpace ℝ (Fin 8)) :
    x ∈ halfIntVec '' (e8DoubledSubgroup : Set (Fin 8 → ℤ)) ↔
      ∃ (c : ℤ) (cs : Fin 8 → ℤ), Even (∑ i : Fin 8, cs i) ∧
        x = intLatticeVec cs + ((c : ℝ) / 2) • (∑ i : Fin 8, stdVec 8 i) := by
  constructor
  · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩
    let c : ℤ := v 0 % 2
    let cs : Fin 8 → ℤ := fun i => (v i - c) / 2
    have hvi : ∀ i : Fin 8, v i = 2 * cs i + c := fun i => by
      have := hv1 i; dsimp only [c, cs]; omega
    have hsum : ∑ i : Fin 8, v i = 2 * (∑ i : Fin 8, cs i) + 8 * c := by
      calc ∑ i : Fin 8, v i = ∑ i : Fin 8, (2 * cs i + c) := Finset.sum_congr rfl fun i _ => hvi i
        _ = 2 * (∑ i : Fin 8, cs i) + 8 * c := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
    have heven : Even (∑ i : Fin 8, cs i) := by
      rw [hsum] at hv2
      exact ⟨(∑ i : Fin 8, cs i) / 2, by omega⟩
    refine ⟨c, cs, heven, ?_⟩
    ext k
    simp only [halfIntVec, PiLp.smul_apply, PiLp.add_apply, euclideanSpace_sum_apply, intLatticeVec_apply,
      smul_eq_mul, stdVec_apply]
    have hones : ∑ i : Fin 8, (if k = i then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single k]; · simp
      · intro i _ hik; simp [hik.symm]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hones, mul_one, hvi k]; push_cast; ring
  · rintro ⟨c, cs, ⟨m, hm⟩, rfl⟩
    refine ⟨fun i => 2 * cs i + c, ⟨fun i => by dsimp only; omega, ?_⟩, ?_⟩
    · have hsum : ∑ i : Fin 8, (2 * cs i + c) = 2 * (∑ i : Fin 8, cs i) + 8 * c := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
      rw [hsum, hm]; omega
    · ext k
      simp only [halfIntVec, PiLp.smul_apply, PiLp.add_apply, euclideanSpace_sum_apply, intLatticeVec_apply,
        smul_eq_mul, stdVec_apply]
      have hones : ∑ i : Fin 8, (if k = i then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single k]; · simp
        · intro i _ hik; simp [hik.symm]
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [hones, mul_one]; push_cast; ring

/-- **Type `E₈`** (Humphreys §12.1, p. 65):
`Φ = {α ∈ I'' | (α, α) = 2}` in `ℝ⁸` (240 roots: 112 integer `±(ε_i ± ε_j)` and 128 half-integer). -/
def rootSystemE8 : HumphreysRootSystem (EuclideanSpace ℝ (Fin 8)) where
  Φ := {x : EuclideanSpace ℝ (Fin 8) |
    ∃ v ∈ e8DoubledSubgroup, x = halfIntVec v ∧ ∑ i : Fin 8, v i ^ 2 = 8}
  finite := by
    have hsub : {x : EuclideanSpace ℝ (Fin 8) |
        ∃ v ∈ e8DoubledSubgroup, x = halfIntVec v ∧ ∑ i : Fin 8, v i ^ 2 = 8} ⊆
        halfIntVec '' {v : Fin 8 → ℤ | ∑ i : Fin 8, v i ^ 2 ≤ 8} := by
      rintro x ⟨v, _, rfl, h8⟩; exact ⟨v, h8.le, rfl⟩
    exact ((finite_int_sq_sum_le 8 8).image halfIntVec).subset hsub
  span_eq_top := by
    rw [eq_top_iff]; intro x _
    let S := {x : EuclideanSpace ℝ (Fin 8) |
      ∃ v ∈ e8DoubledSubgroup, x = halfIntVec v ∧ ∑ i : Fin 8, v i ^ 2 = 8}
    have hpair : ∀ (i j : Fin 8) (s : ℤ), i ≠ j → (s = 1 ∨ s = -1) →
        stdVec 8 i + (s : ℝ) • stdVec 8 j ∈ S := by
      intro i j s hij hs
      let v : Fin 8 → ℤ := fun k => (if k = i then 2 else 0) + (if k = j then 2 * s else 0)
      have hv_mem : v ∈ e8DoubledSubgroup := by
        refine ⟨fun k => ?_, ?_⟩
        · dsimp only [v]; split_ifs <;> omega
        · have hsum : ∑ k : Fin 8, v k = 2 + 2 * s := by
            dsimp only [v]
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
            simp
          rw [hsum]; rcases hs with rfl | rfl <;> norm_num
      have hv_sq : ∑ k : Fin 8, v k ^ 2 = 8 := by
        have h2 : v = fun k => 2 * ((if k = i then 1 else 0) + (if k = j then s else 0)) := by
          funext k; dsimp only [v]; split_ifs <;> ring
        rw [h2]
        have hsq2 : ∑ k : Fin 8, ((if k = i then (1 : ℤ) else 0) + (if k = j then s else 0)) ^ 2 = 2 :=
          int_sq_sum_eq_two_iff.mpr ⟨i, j, 1, s, hij, Or.inl rfl, hs, rfl⟩
        calc ∑ k : Fin 8, (2 * ((if k = i then (1 : ℤ) else 0) + (if k = j then s else 0))) ^ 2
            = 4 * ∑ k : Fin 8, ((if k = i then (1 : ℤ) else 0) + (if k = j then s else 0)) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ = 8 := by rw [hsq2]; norm_num
      refine ⟨v, hv_mem, ?_, hv_sq⟩
      ext k; simp only [halfIntVec, PiLp.smul_apply, PiLp.add_apply, intLatticeVec_apply, smul_eq_mul,
        stdVec_apply, v]
      by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp [h1, h2, hij, hij.symm] <;> ring
    have hstd : ∀ i : Fin 8, stdVec 8 i ∈ Submodule.span ℝ S := by
      intro i
      obtain ⟨j, hji⟩ : ∃ j : Fin 8, j ≠ i :=
        if h : i = 0 then ⟨1, by subst h; decide⟩ else ⟨0, Ne.symm h⟩
      have h1 : stdVec 8 i + stdVec 8 j ∈ Submodule.span ℝ S := by
        simpa using Submodule.subset_span (hpair i j 1 hji.symm (Or.inl rfl))
      have h2 : stdVec 8 i - stdVec 8 j ∈ Submodule.span ℝ S := by
        simpa [sub_eq_add_neg] using Submodule.subset_span (hpair i j (-1) hji.symm (Or.inr rfl))
      have heq : stdVec 8 i = (1 / 2 : ℝ) • ((stdVec 8 i + stdVec 8 j) + (stdVec 8 i - stdVec 8 j)) := by module
      rw [heq]; exact Submodule.smul_mem _ _ (Submodule.add_mem _ h1 h2)
    have hx : x = ∑ i : Fin 8, x i • stdVec 8 i := by
      ext k; simp only [euclideanSpace_sum_apply, PiLp.smul_apply, smul_eq_mul, stdVec_apply]
      rw [Finset.sum_eq_single k]; · simp
      · intro i _ hik; simp [hik.symm]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hx]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hstd i)
  zero_notMem := by
    rintro ⟨v, _, h0, h8⟩
    have hv0 : v = 0 := halfIntVec_injective 8 (h0.symm.trans (by rw [halfIntVec, intLatticeVec_zero, smul_zero]))
    subst hv0; simp at h8
  reduced := by
    rintro x ⟨v, _, rfl, hv8⟩ c ⟨w, _, hcw, hw8⟩
    have h1 : ⟪halfIntVec v, halfIntVec v⟫ = 2 := by rw [inner_halfIntVec_self, hv8]; norm_num
    have h2 : ⟪halfIntVec w, halfIntVec w⟫ = 2 := by rw [inner_halfIntVec_self, hw8]; norm_num
    rw [← hcw, real_inner_smul_left, real_inner_smul_right, h1] at h2
    exact sq_eq_one_iff.mp (by nlinarith)
  reflection_mapsTo := by
    rintro _ ⟨v, hv, rfl, hv8⟩ _ ⟨w, hw, rfl, hw8⟩
    obtain ⟨k, hk⟩ := e8Doubled_four_dvd_dot hw hv
    have hnormv : ⟪halfIntVec v, halfIntVec v⟫ = 2 := by rw [inner_halfIntVec_self, hv8]; norm_num
    have hbr : cartanBracket (halfIntVec w) (halfIntVec v) = (k : ℝ) := by
      rw [cartanBracket, hnormv, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), inner_halfIntVec, hk]
      push_cast; ring
    have hw' : w - k • v ∈ e8DoubledSubgroup :=
      e8DoubledSubgroup.sub_mem hw (e8DoubledSubgroup.zsmul_mem hv k)
    have hrefl : reflection (halfIntVec v) (halfIntVec w) = halfIntVec (w - k • v) := by
      rw [reflection_apply, hbr, halfIntVec, halfIntVec, halfIntVec, intLatticeVec_sub, intLatticeVec_smul,
        smul_sub, smul_comm]
    refine ⟨w - k • v, hw', hrefl, ?_⟩
    have hnormw : ⟪halfIntVec w, halfIntVec w⟫ = 2 := by rw [inner_halfIntVec_self, hw8]; norm_num
    have hnorm' : ⟪halfIntVec (w - k • v), halfIntVec (w - k • v)⟫ = 2 := by
      rw [← hrefl, reflection_inner, hnormw]
    rw [inner_halfIntVec_self] at hnorm'
    have : ((∑ i : Fin 8, (w - k • v) i ^ 2 : ℤ) : ℝ) = 8 := by linarith
    exact_mod_cast this
  pairing_int := by
    rintro _ ⟨v, hv, rfl, hv8⟩ _ ⟨w, hw, rfl, _⟩
    obtain ⟨k, hk⟩ := e8Doubled_four_dvd_dot hw hv
    have hnormv : ⟪halfIntVec v, halfIntVec v⟫ = 2 := by rw [inner_halfIntVec_self, hv8]; norm_num
    refine ⟨k, ?_⟩
    rw [cartanBracket, hnormv, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), inner_halfIntVec, hk]
    push_cast; ring

/-- The Bourbaki/Humphreys simple roots of `E₈` (p. 65), reusing `TauCeti.DynkinType.e8DoubledSimpleRoot`. -/
def simpleRootE8 (i : Fin 8) : EuclideanSpace ℝ (Fin 8) :=
  halfIntVec (TauCeti.DynkinType.e8DoubledSimpleRoot i)

def baseE8 : Set (EuclideanSpace ℝ (Fin 8)) :=
  Set.range simpleRootE8

lemma inner_simpleRootE8 (i j : Fin 8) :
    ⟪simpleRootE8 i, simpleRootE8 j⟫ = ((CartanMatrix.E 8 i j : ℤ) : ℝ) := by
  rw [simpleRootE8, simpleRootE8, inner_halfIntVec,
    TauCeti.DynkinType.sum_e8DoubledSimpleRoot_mul_e8DoubledSimpleRoot]
  push_cast; ring

lemma simpleRootE8_mem_roots (i : Fin 8) : simpleRootE8 i ∈ rootSystemE8.Φ := by
  refine ⟨TauCeti.DynkinType.e8DoubledSimpleRoot i, ⟨fun j => ?_, ?_⟩, rfl, ?_⟩
  · have h := TauCeti.DynkinType.e8DoubledSimpleRoot_two_dvd_sub i j
    rcases h with ⟨k, hk⟩; omega
  · exact Int.emod_eq_zero_of_dvd (TauCeti.DynkinType.e8DoubledSimpleRoot_four_dvd_sum i)
  · have h := TauCeti.DynkinType.sum_e8DoubledSimpleRoot_mul_e8DoubledSimpleRoot i i
    have h2 : CartanMatrix.E 8 i i = 2 := by fin_cases i <;> decide
    simpa [sq, h2] using h

lemma simpleRootE8_injective : Function.Injective simpleRootE8 := by
  intro i j h
  have hin := congrArg (fun v => ⟪simpleRootE8 i, v⟫) h
  rw [inner_simpleRootE8, inner_simpleRootE8] at hin
  have hZ : CartanMatrix.E 8 i i = CartanMatrix.E 8 i j := Int.cast_injective hin
  fin_cases i <;> fin_cases j <;> simp_all [CartanMatrix.E]

lemma rootSystemE8_isBase : rootSystemE8.IsBase baseE8 := by
  have hsub : baseE8 ⊆ rootSystemE8.Φ := by rintro _ ⟨i, rfl⟩; exact simpleRootE8_mem_roots i
  -- Express `ε_j ± ε_i` (`0 ≤ i < j ≤ 6`), odd roots with `v 7 = 1`, and `ε_7 ± ε_i` in `AddSubmonoid.closure baseE8`:
  have hm : ∀ i : Fin 8, simpleRootE8 i ∈ AddSubmonoid.closure baseE8 := fun i =>
    AddSubmonoid.subset_closure ⟨i, rfl⟩
  have hα1 : stdVec 8 0 + stdVec 8 1 = simpleRootE8 1 := by
    ext k; fin_cases k <;> simp [simpleRootE8, halfIntVec, TauCeti.DynkinType.e8DoubledSimpleRoot] <;> norm_num
  have hα2 : stdVec 8 1 - stdVec 8 0 = simpleRootE8 2 := by
    ext k; fin_cases k <;> simp [simpleRootE8, halfIntVec, TauCeti.DynkinType.e8DoubledSimpleRoot] <;> norm_num
  have hstep : ∀ k : Fin 5, stdVec 8 ⟨k.1 + 2, by omega⟩ - stdVec 8 ⟨k.1 + 1, by omega⟩ =
      simpleRootE8 ⟨k.1 + 3, by omega⟩ := by
    intro k; fin_cases k <;>
      (ext j; fin_cases j <;> simp [simpleRootE8, halfIntVec, TauCeti.DynkinType.e8DoubledSimpleRoot] <;> norm_num)
  have hstep_mem : ∀ k : Fin 5,
      stdVec 8 ⟨k.1 + 2, by omega⟩ - stdVec 8 ⟨k.1 + 1, by omega⟩ ∈ AddSubmonoid.closure baseE8 := fun k =>
    (hstep k).symm ▸ hm ⟨k.1 + 3, by omega⟩
  -- For `1 ≤ a ≤ b ≤ 6`, `ε_b - ε_a ∈ AddSubmonoid.closure baseE8`:
  have hsub_16 : ∀ (a b : Fin 8), 1 ≤ a.1 → a.1 ≤ b.1 → b.1 ≤ 6 →
      stdVec 8 b - stdVec 8 a ∈ AddSubmonoid.closure baseE8 := by
    intro a b ha hab hb
    have htel : ∀ d : ℕ, ∀ (p q : Fin 8), 1 ≤ p.1 → q.1 = p.1 + d → q.1 ≤ 6 →
        stdVec 8 q - stdVec 8 p ∈ AddSubmonoid.closure baseE8 := by
      intro d
      induction d with
      | zero =>
        intro p q _ hpq _
        have : q = p := Fin.ext hpq; subst this; rw [sub_self]; exact AddSubmonoid.zero_mem _
      | succ d ih =>
        intro p q hp hpq hq
        let m : Fin 8 := ⟨p.1 + d, by omega⟩
        have h1 := ih p m hp rfl (by simp [m]; omega)
        have h2 : stdVec 8 q - stdVec 8 m ∈ AddSubmonoid.closure baseE8 := by
          have hs := hstep_mem ⟨p.1 + d - 1, by omega⟩
          have hq' : q = ⟨(⟨p.1 + d - 1, by omega⟩ : Fin 5).1 + 2, by omega⟩ := Fin.ext (by simp; omega)
          have hm' : m = ⟨(⟨p.1 + d - 1, by omega⟩ : Fin 5).1 + 1, by omega⟩ := Fin.ext (by simp [m]; omega)
          rwa [hq', hm']
        have heq : stdVec 8 q - stdVec 8 p = (stdVec 8 q - stdVec 8 m) + (stdVec 8 m - stdVec 8 p) := by abel
        rw [heq]; exact AddSubmonoid.add_mem _ h2 h1
    exact htel (b.1 - a.1) a b ha (by omega) hb
  -- For `1 ≤ a ≤ 6`, `ε_a + ε_0` and `ε_a - ε_0` lie in `AddSubmonoid.closure baseE8`:
  have hadd0 : ∀ a : Fin 8, 1 ≤ a.1 → a.1 ≤ 6 →
      stdVec 8 a + stdVec 8 0 ∈ AddSubmonoid.closure baseE8 := fun a ha1 ha6 => by
    have heq : stdVec 8 a + stdVec 8 0 = (stdVec 8 a - stdVec 8 1) + (stdVec 8 0 + stdVec 8 1) := by abel
    rw [heq]; exact AddSubmonoid.add_mem _ (hsub_16 1 a (by decide) ha1 ha6) (hα1.symm ▸ hm 1)
  have hsub0 : ∀ a : Fin 8, 1 ≤ a.1 → a.1 ≤ 6 →
      stdVec 8 a - stdVec 8 0 ∈ AddSubmonoid.closure baseE8 := fun a ha1 ha6 => by
    have heq : stdVec 8 a - stdVec 8 0 = (stdVec 8 a - stdVec 8 1) + (stdVec 8 1 - stdVec 8 0) := by abel
    rw [heq]; exact AddSubmonoid.add_mem _ (hsub_16 1 a (by decide) ha1 ha6) (hα2.symm ▸ hm 2)
  -- For `1 ≤ a, b ≤ 6`, `ε_a + ε_b ∈ AddSubmonoid.closure baseE8`:
  have hadd_16 : ∀ (a b : Fin 8), 1 ≤ a.1 → a.1 ≤ 6 → 1 ≤ b.1 → b.1 ≤ 6 →
      stdVec 8 a + stdVec 8 b ∈ AddSubmonoid.closure baseE8 := fun a b ha1 ha6 hb1 hb6 => by
    have heq : stdVec 8 a + stdVec 8 b = (stdVec 8 a + stdVec 8 0) + (stdVec 8 b - stdVec 8 0) := by abel
    rw [heq]; exact AddSubmonoid.add_mem _ (hadd0 a ha1 ha6) (hsub0 b hb1 hb6)
  -- Any sum `∑_{k ∈ S} ε_k` over an even-cardinality `S ⊆ {1..6}` lies in `AddSubmonoid.closure baseE8`:
  have heven_sum : ∀ m : ℕ, ∀ S : Finset (Fin 8),
      (∀ k ∈ S, 1 ≤ k.1 ∧ k.1 ≤ 6) → S.card = 2 * m →
      ∑ k ∈ S, stdVec 8 k ∈ AddSubmonoid.closure baseE8 := by
    intro m
    induction m with
    | zero =>
      intro S _ hcard
      have : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst this; simp [AddSubmonoid.zero_mem]
    | succ m ih =>
      intro S hS hcard
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      obtain ⟨b, hb'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega : 0 < (S.erase a).card)
      have hb : b ∈ S := (Finset.mem_erase.mp hb').2
      let S' := (S.erase a).erase b
      have hS' : ∀ k ∈ S', 1 ≤ k.1 ∧ k.1 ≤ 6 := fun k hk =>
        hS k (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))
      have hS'card : S'.card = 2 * m := by
        rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha]; omega
      have hsplit : ∑ k ∈ S, stdVec 8 k = (stdVec 8 a + stdVec 8 b) + ∑ k ∈ S', stdVec 8 k := by
        rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ hb', add_assoc]
      rw [hsplit]
      exact AddSubmonoid.add_mem _ (hadd_16 a b (hS a ha).1 (hS a ha).2 (hS b hb).1 (hS b hb).2)
        (ih S' hS' hS'card)
  -- Every odd root `v` with `v 7 = 1` lies in `AddSubmonoid.closure baseE8`!
  have hodd_pos : ∀ v : Fin 8 → ℤ, v ∈ e8DoubledSubgroup → (∀ i, v i = 1 ∨ v i = -1) → v 7 = 1 →
      halfIntVec v ∈ AddSubmonoid.closure baseE8 := by
    intro v ⟨_, hv4⟩ hpm hv7
    let S : Finset (Fin 8) := Finset.univ.filter fun k : Fin 8 => 1 ≤ k.1 ∧ k.1 ≤ 6 ∧ v k = 1
    have hS_sub : ∀ k ∈ S, 1 ≤ k.1 ∧ k.1 ≤ 6 := fun k hk =>
      ⟨(Finset.mem_filter.mp hk).2.1, (Finset.mem_filter.mp hk).2.2.1⟩
    have hsum_v : ∑ i : Fin 8, v i = v 0 + 2 * (S.card : ℤ) - 6 + 1 := by
      have hmid : ∑ k ∈ Finset.univ.filter (fun k : Fin 8 => 1 ≤ k.1 ∧ k.1 ≤ 6), v k =
          2 * (S.card : ℤ) - 6 := by
        let M := Finset.univ.filter fun k : Fin 8 => 1 ≤ k.1 ∧ k.1 ≤ 6
        have hMcard : M.card = 6 := by decide
        have hSsubM : S ⊆ M := fun k hk => by
          simp only [S, M, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact ⟨hk.1, hk.2.1⟩
        have hsplit : ∑ k ∈ M, v k = ∑ k ∈ S, v k + ∑ k ∈ M \ S, v k := (Finset.sum_sdiff hSsubM).symm.trans (add_comm _ _)
        rw [hsplit]
        have h1 : ∑ k ∈ S, v k = (S.card : ℤ) := by
          trans ∑ _k ∈ S, (1 : ℤ)
          · exact Finset.sum_congr rfl fun k hk => (Finset.mem_filter.mp hk).2.2.2
          · simp
        have h2 : ∑ k ∈ M \ S, v k = -((M \ S).card : ℤ) := by
          trans ∑ _k ∈ M \ S, (-1 : ℤ)
          · refine Finset.sum_congr rfl fun k hk => ?_
            have hkM := (Finset.mem_sdiff.mp hk).1
            have hkS := (Finset.mem_sdiff.mp hk).2
            rcases hpm k with h | h
            · exfalso; exact hkS (Finset.mem_filter.mpr ⟨Finset.mem_univ k,
                (Finset.mem_filter.mp hkM).2.1, (Finset.mem_filter.mp hkM).2.2, h⟩)
            · exact h
          · simp
        rw [h1, h2, Finset.card_sdiff, Finset.inter_eq_left.mpr hSsubM, hMcard]
        have hle : S.card ≤ 6 := hMcard ▸ Finset.card_le_card hSsubM
        omega
      have hall : ∑ i : Fin 8, v i = v 0 + (∑ k ∈ Finset.univ.filter (fun k : Fin 8 => 1 ≤ k.1 ∧ k.1 ≤ 6), v k) + v 7 := by
        have hpart : (Finset.univ : Finset (Fin 8)) =
            insert 0 (insert 7 (Finset.univ.filter fun k : Fin 8 => 1 ≤ k.1 ∧ k.1 ≤ 6)) := by decide
        conv_lhs => rw [hpart]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide)]
        ring
      rw [hall, hmid, hv7]; ring
    rcases hpm 0 with hv0 | hv0
    · -- `v 0 = 1`, so `S.card` is even and `halfIntVec v = simpleRootE8 0 + ∑_{k ∈ S} ε_k`!
      have hev : S.card % 2 = 0 := by rw [hsum_v, hv0] at hv4; omega
      have hdecomp : halfIntVec v = simpleRootE8 0 + ∑ k ∈ S, stdVec 8 k := by
        ext j
        simp only [halfIntVec, simpleRootE8, PiLp.add_apply, PiLp.smul_apply, euclideanSpace_sum_apply,
          intLatticeVec_apply, smul_eq_mul, stdVec_apply]
        have hsumS : ∑ k ∈ S, (if j = k then (1 : ℝ) else 0) = if j ∈ S then 1 else 0 := by
          by_cases hj : j ∈ S
          · simp only [hj, ↓reduceIte]
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hkj; simp [hkj.symm]
            · intro h; exact absurd hj h
          · simp only [hj, ↓reduceIte]
            exact Finset.sum_eq_zero fun k hk => by simp [show j ≠ k from fun h => hj (h ▸ hk)]
        rw [hsumS]
        by_cases hj0 : j = 0
        · subst hj0; have h0not : (0 : Fin 8) ∉ S := by simp [S]
          simp [h0not, hv0, TauCeti.DynkinType.e8DoubledSimpleRoot]
        · by_cases hj7 : j = 7
          · subst hj7; have h7not : (7 : Fin 8) ∉ S := by simp [S]
            simp [h7not, hv7, TauCeti.DynkinType.e8DoubledSimpleRoot]
          · have hj16 : 1 ≤ j.1 ∧ j.1 ≤ 6 := by
              have := j.2; have h1 : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
              have h2 : j.1 ≠ 7 := fun h => hj7 (Fin.ext h); omega
            have hα0 : TauCeti.DynkinType.e8DoubledSimpleRoot 0 j = -1 := by
              fin_cases j <;> simp_all [TauCeti.DynkinType.e8DoubledSimpleRoot]
            rw [hα0]
            rcases hpm j with hjv | hjv
            · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj16.1, hj16.2, hjv⟩
              simp [hjv, hjS]; norm_num
            · have hjS : j ∉ S := fun h => by have := (Finset.mem_filter.mp h).2.2.2; omega
              simp [hjv, hjS]
      rw [hdecomp]
      exact AddSubmonoid.add_mem _ (hm 0) (heven_sum (S.card / 2) S hS_sub (by omega))
    · -- `v 0 = -1`, so `S.card` is odd (`≥ 1`), pick `a ∈ S`, `halfIntVec v = simpleRootE8 0 + (ε_a - ε_0) + ∑_{S.erase a} ε_k`!
      have hodd : S.card % 2 = 1 := by rw [hsum_v, hv0] at hv4; omega
      obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have hdecomp : halfIntVec v = simpleRootE8 0 + (stdVec 8 a - stdVec 8 0) +
          ∑ k ∈ S.erase a, stdVec 8 k := by
        have hsum_eq : (stdVec 8 a - stdVec 8 0) + ∑ k ∈ S.erase a, stdVec 8 k =
            (∑ k ∈ S, stdVec 8 k) - stdVec 8 0 := by
          rw [← Finset.add_sum_erase _ _ haS]; abel
        rw [add_assoc, hsum_eq]
        ext j
        simp only [halfIntVec, simpleRootE8, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
          euclideanSpace_sum_apply, intLatticeVec_apply, smul_eq_mul, stdVec_apply]
        have hsumS : ∑ k ∈ S, (if j = k then (1 : ℝ) else 0) = if j ∈ S then 1 else 0 := by
          by_cases hj : j ∈ S
          · simp only [hj, ↓reduceIte]
            rw [Finset.sum_eq_single j]; · simp
            · intro k _ hkj; simp [hkj.symm]
            · intro h; exact absurd hj h
          · simp only [hj, ↓reduceIte]
            exact Finset.sum_eq_zero fun k hk => by simp [show j ≠ k from fun h => hj (h ▸ hk)]
        rw [hsumS]
        by_cases hj0 : j = 0
        · subst hj0; have h0not : (0 : Fin 8) ∉ S := by simp [S]
          simp [h0not, hv0, TauCeti.DynkinType.e8DoubledSimpleRoot]; norm_num
        · by_cases hj7 : j = 7
          · subst hj7; have h7not : (7 : Fin 8) ∉ S := by simp [S]
            simp [h7not, hv7, TauCeti.DynkinType.e8DoubledSimpleRoot]
          · have hj16 : 1 ≤ j.1 ∧ j.1 ≤ 6 := by
              have := j.2; have h1 : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
              have h2 : j.1 ≠ 7 := fun h => hj7 (Fin.ext h); omega
            have hα0 : TauCeti.DynkinType.e8DoubledSimpleRoot 0 j = -1 := by
              fin_cases j <;> simp_all [TauCeti.DynkinType.e8DoubledSimpleRoot]
            rw [hα0]
            rcases hpm j with hjv | hjv
            · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj16.1, hj16.2, hjv⟩
              simp [hjv, hjS, hj0]; norm_num
            · have hjS : j ∉ S := fun h => by have := (Finset.mem_filter.mp h).2.2.2; omega
              simp [hjv, hjS, hj0]
      rw [hdecomp]
      exact AddSubmonoid.add_mem _
        (AddSubmonoid.add_mem _ (hm 0) (hsub0 a (hS_sub a haS).1 (hS_sub a haS).2))
        (heven_sum ((S.erase a).card / 2) (S.erase a)
          (fun k hk => hS_sub k (Finset.mem_of_mem_erase hk))
          (by rw [Finset.card_erase_of_mem haS]; omega))
  -- `ε_7 - ε_6` and `ε_7 + ε_6` as sums of two odd roots with `v 7 = 1`:
  have h7m6 : stdVec 8 7 - stdVec 8 6 ∈ AddSubmonoid.closure baseE8 := by
    let v₁ : Fin 8 → ℤ := ![1, -1, -1, -1, -1, -1, -1, 1]
    let v₂ : Fin 8 → ℤ := ![-1, 1, 1, 1, 1, 1, -1, 1]
    have h1 : halfIntVec v₁ ∈ AddSubmonoid.closure baseE8 :=
      hodd_pos v₁ ⟨by decide, by decide⟩ (by intro i; fin_cases i <;> decide) rfl
    have h2 : halfIntVec v₂ ∈ AddSubmonoid.closure baseE8 :=
      hodd_pos v₂ ⟨by decide, by decide⟩ (by intro i; fin_cases i <;> decide) rfl
    have heq : stdVec 8 7 - stdVec 8 6 = halfIntVec v₁ + halfIntVec v₂ := by
      ext j; fin_cases j <;> simp [v₁, v₂, halfIntVec] <;> norm_num
    rw [heq]; exact AddSubmonoid.add_mem _ h1 h2
  have h7p6 : stdVec 8 7 + stdVec 8 6 ∈ AddSubmonoid.closure baseE8 := by
    let v₁ : Fin 8 → ℤ := ![1, 1, 1, 1, 1, 1, 1, 1]
    let v₂ : Fin 8 → ℤ := ![-1, -1, -1, -1, -1, -1, 1, 1]
    have h1 : halfIntVec v₁ ∈ AddSubmonoid.closure baseE8 :=
      hodd_pos v₁ ⟨by decide, by decide⟩ (by intro i; fin_cases i <;> decide) rfl
    have h2 : halfIntVec v₂ ∈ AddSubmonoid.closure baseE8 :=
      hodd_pos v₂ ⟨by decide, by decide⟩ (by intro i; fin_cases i <;> decide) rfl
    have heq : stdVec 8 7 + stdVec 8 6 = halfIntVec v₁ + halfIntVec v₂ := by
      ext j; fin_cases j <;> simp [v₁, v₂, halfIntVec] <;> norm_num
    rw [heq]; exact AddSubmonoid.add_mem _ h1 h2
  have hcomb : ∀ β ∈ rootSystemE8.Φ,
      β ∈ AddSubmonoid.closure baseE8 ∨ -β ∈ AddSubmonoid.closure baseE8 := by
    rintro _ ⟨v, hv, rfl, hv8⟩
    rcases hv with ⟨hv1, hv4⟩
    have hmod2 : v 0 % 2 = 0 ∨ v 0 % 2 = 1 := by omega
    rcases hmod2 with h0 | h0
    · -- Even case: `u i = v i / 2` satisfies `∑ u_i^2 = 2`, so `halfIntVec v = s₁ ε_i + s₂ ε_j` (`i ≠ j`)!
      let u : Fin 8 → ℤ := fun i => v i / 2
      have hvu : ∀ i : Fin 8, v i = 2 * u i := fun i => by have := hv1 i; dsimp only [u]; omega
      have hu2 : ∑ i : Fin 8, u i ^ 2 = 2 := by
        have : 4 * ∑ i : Fin 8, u i ^ 2 = 8 := by
          rw [Finset.mul_sum]; convert hv8 using 2 with i _; rw [hvu i]; ring
        omega
      obtain ⟨i, j, s₁, s₂, hij, hs₁, hs₂, hu_eq⟩ := int_sq_sum_eq_two_iff.mp hu2
      have hvec : halfIntVec v = (s₁ : ℝ) • stdVec 8 i + (s₂ : ℝ) • stdVec 8 j := by
        have : halfIntVec v = intLatticeVec u := by
          ext k; simp only [halfIntVec, PiLp.smul_apply, intLatticeVec_apply, smul_eq_mul, hvu k]
          push_cast; ring
        rw [this, hu_eq, intLatticeVec_pair]
      rw [hvec]
      -- Normalize `i < j` (swap if `j < i`) and `s₂ = 1` (negate if `s₂ = -1`)!
      have hpos_pair : ∀ (a b : Fin 8) (s : ℤ), a < b → (s = 1 ∨ s = -1) →
          stdVec 8 b + (s : ℝ) • stdVec 8 a ∈ AddSubmonoid.closure baseE8 := by
        intro a b s hab hs
        by_cases hb7 : b.1 = 7
        · have hb : b = 7 := Fin.ext hb7
          subst hb
          have ha6 : a.1 ≤ 6 := by have : a.1 < 7 := hab; omega
          by_cases ha6' : a.1 = 6
          · have ha : a = 6 := Fin.ext ha6'; subst ha
            rcases hs with rfl | rfl
            · simpa using h7p6
            · simpa [sub_eq_add_neg] using h7m6
          · rcases hs with rfl | rfl
            · have heq : stdVec 8 7 + ((1 : ℤ) : ℝ) • stdVec 8 a =
                  (stdVec 8 7 - stdVec 8 6) + (stdVec 8 6 + stdVec 8 a) := by simp; abel
              rw [heq]
              refine AddSubmonoid.add_mem _ h7m6 ?_
              by_cases ha0 : a.1 = 0
              · have ha : a = 0 := Fin.ext ha0; subst ha; exact hadd0 6 (by decide) (by decide)
              · exact hadd_16 6 a (by decide) (by decide) (by omega) (by omega)
            · have heq : stdVec 8 7 + ((-1 : ℤ) : ℝ) • stdVec 8 a =
                  (stdVec 8 7 - stdVec 8 6) + (stdVec 8 6 - stdVec 8 a) := by simp; abel
              rw [heq]
              refine AddSubmonoid.add_mem _ h7m6 ?_
              by_cases ha0 : a.1 = 0
              · have ha : a = 0 := Fin.ext ha0; subst ha; exact hsub0 6 (by decide) (by decide)
              · exact hsub_16 a 6 (by omega) (by omega) (by decide)
        · have hb6 : b.1 ≤ 6 := by omega
          have hb1 : 1 ≤ b.1 := by have : a.1 < b.1 := hab; omega
          by_cases ha0 : a.1 = 0
          · have ha : a = 0 := Fin.ext ha0; subst ha
            rcases hs with rfl | rfl
            · simpa using hadd0 b hb1 hb6
            · simpa [sub_eq_add_neg] using hsub0 b hb1 hb6
          · rcases hs with rfl | rfl
            · simpa using hadd_16 b a hb1 hb6 (by omega) (by omega)
            · simpa [sub_eq_add_neg] using hsub_16 a b (by omega) (by have : a.1 < b.1 := hab; omega) hb6
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · rcases hs₂ with rfl | rfl
        · left; simpa [add_comm] using hpos_pair i j s₁ hlt hs₁
        · right
          have hs₁' : -s₁ = 1 ∨ -s₁ = -1 := by rcases hs₁ with rfl | rfl <;> simp
          have := hpos_pair i j (-s₁) hlt hs₁'
          convert this using 1; simp
      · rcases hs₁ with rfl | rfl
        · left; simpa using hpos_pair j i s₂ hlt hs₂
        · right
          have hs₂' : -s₂ = 1 ∨ -s₂ = -1 := by rcases hs₂ with rfl | rfl <;> simp
          have := hpos_pair j i (-s₂) hlt hs₂'
          convert this using 1; simp [add_comm]
    · -- Odd case: every `v i` is odd and `∑ v_i^2 = 8` forces every `v i ∈ {1, -1}`!
      have hpm : ∀ i : Fin 8, v i = 1 ∨ v i = -1 :=
        int_sq_sum_eq_n_of_odd (fun k => (hv1 k).trans h0) hv8
      rcases hpm 7 with hv7 | hv7
      · exact Or.inl (hodd_pos v ⟨hv1, hv4⟩ hpm hv7)
      · right
        have hneg : -halfIntVec v = halfIntVec (-v) := by
          rw [halfIntVec, halfIntVec, intLatticeVec_neg, smul_neg]
        rw [hneg]
        exact hodd_pos (-v) (e8DoubledSubgroup.neg_mem ⟨hv1, hv4⟩)
          (fun i => by simp only [Pi.neg_apply]; rcases hpm i with h | h <;> simp [h])
          (by simp [hv7])
  have hspan : Submodule.span ℝ baseE8 = ⊤ := by
    rw [eq_top_iff, ← rootSystemE8.span_eq_top, Submodule.span_le]
    intro β hβ
    have hle : AddSubmonoid.closure baseE8 ≤ (Submodule.span ℝ baseE8).toAddSubmonoid :=
      AddSubmonoid.closure_le.mpr Submodule.subset_span
    rcases hcomb β hβ with h | h
    · exact hle h
    · simpa using (Submodule.span ℝ baseE8).neg_mem (hle h)
  have hli : LinearIndepOn ℝ (fun x : EuclideanSpace ℝ (Fin 8) => x) baseE8 := by
    have htop : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 8))) ≤ Submodule.span ℝ (Set.range simpleRootE8) := by
      rw [← baseE8, hspan]
    have hcard : Fintype.card (Fin 8) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 8)) := by
      rw [finrank_euclideanSpace_fin, Fintype.card_fin]
    have hli_f : LinearIndependent ℝ simpleRootE8 :=
      linearIndependent_of_top_le_span_of_card_eq_finrank htop hcard
    rw [baseE8]
    exact (linearIndepOn_id_range_iff simpleRootE8_injective).mpr hli_f
  exact ⟨hsub, hli, hspan, hcomb⟩

def baseE8Ord : Fin 8 ≃ baseE8 :=
  Equiv.ofBijective (fun i => ⟨simpleRootE8 i, ⟨i, rfl⟩⟩)
    ⟨fun i j h => simpleRootE8_injective (congrArg Subtype.val h),
     fun ⟨_, i, hi⟩ => ⟨i, Subtype.ext hi⟩⟩

lemma rootSystemE8_orderedCartanMatrix :
    rootSystemE8.orderedCartanMatrix rootSystemE8_isBase baseE8Ord =
      TauCeti.DynkinType.E8.cartanMatrix := by
  ext i j
  apply Int.cast_injective (α := ℝ)
  rw [rootSystemE8.orderedCartanMatrix_cast]
  change cartanBracket (simpleRootE8 i) (simpleRootE8 j) = ((CartanMatrix.E 8 i j : ℤ) : ℝ)
  have hjj : ⟪simpleRootE8 j, simpleRootE8 j⟫ = 2 := by
    rw [inner_simpleRootE8]; have : CartanMatrix.E 8 j j = 2 := by fin_cases j <;> decide
    rw [this]; norm_num
  rw [cartanBracket, hjj, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), inner_simpleRootE8]

/-- Helper: connectedness of the Coxeter graph for any `R` whose Cartan matrix is connected
on `Fin ℓ` (via a spanning tree of nonzero entries). -/
lemma isIrreducible_of_cartanMatrix_connected {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : HumphreysRootSystem E) {Δ : Set E} (hΔ : R.IsBase Δ) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (ord : Fin ℓ ≃ Δ)
    (hconn : ∀ i : Fin ℓ, (R.coxeterGraph hΔ).Reachable (ord ⟨0, hℓ⟩) (ord i)) :
    R.IsIrreducible := by
  rw [R.isIrreducible_iff_coxeterGraph_connected hΔ]
  have : Nonempty Δ := ⟨ord ⟨0, hℓ⟩⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  have hu := hconn (ord.symm u)
  have hv := hconn (ord.symm v)
  simpa using hu.symm.trans hv

lemma adj_of_orderedCartanMatrix_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : HumphreysRootSystem E) {Δ : Set E} (hΔ : R.IsBase Δ) {ℓ : ℕ}
    (ord : Fin ℓ ≃ Δ) {i j : Fin ℓ} (hij : i ≠ j)
    (h : R.orderedCartanMatrix hΔ ord i j ≠ 0) :
    (R.coxeterGraph hΔ).Adj (ord i) (ord j) := by
  refine ⟨ord.injective.ne hij, ?_⟩
  intro h0
  have hcast := R.orderedCartanMatrix_cast hΔ ord i j
  rw [cartanBracket, h0] at hcast
  simp at hcast
  exact h hcast

lemma rootSystemE8_isIrreducible : rootSystemE8.IsIrreducible := by
  refine isIrreducible_of_cartanMatrix_connected rootSystemE8 rootSystemE8_isBase (by omega) baseE8Ord ?_
  have hadj : ∀ i j : Fin 8, i ≠ j → CartanMatrix.E 8 i j ≠ 0 →
      (rootSystemE8.coxeterGraph rootSystemE8_isBase).Adj (baseE8Ord i) (baseE8Ord j) :=
    fun i j hij h => adj_of_orderedCartanMatrix_ne_zero rootSystemE8 rootSystemE8_isBase baseE8Ord hij
      (by rw [rootSystemE8_orderedCartanMatrix]; exact h)
  -- Tree edges of `E₈`: `0-2-3-1`, `3-4-5-6-7`!
  have e02 := (hadj 0 2 (by decide) (by decide)).reachable
  have e23 := (hadj 2 3 (by decide) (by decide)).reachable
  have e31 := (hadj 3 1 (by decide) (by decide)).reachable
  have e34 := (hadj 3 4 (by decide) (by decide)).reachable
  have e45 := (hadj 4 5 (by decide) (by decide)).reachable
  have e56 := (hadj 5 6 (by decide) (by decide)).reachable
  have e67 := (hadj 6 7 (by decide) (by decide)).reachable
  intro i; fin_cases i
  · exact SimpleGraph.Reachable.refl _
  · exact (e02.trans e23).trans e31
  · exact e02
  · exact e02.trans e23
  · exact (e02.trans e23).trans e34
  · exact ((e02.trans e23).trans e34).trans e45
  · exact (((e02.trans e23).trans e34).trans e45).trans e56
  · exact ((((e02.trans e23).trans e34).trans e45).trans e56).trans e67

theorem rootSystemE8_dynkinType :
    rootSystemE8.dynkinType rootSystemE8_isIrreducible = .E8 :=
  (rootSystemE8.dynkinType_eq_iff rootSystemE8_isIrreducible rootSystemE8_isBase
    (show TauCeti.DynkinType.E8.Valid from trivial)).mpr
    ⟨baseE8Ord, rootSystemE8_orderedCartanMatrix⟩

/-- Helper: for any root system `R` with base `Δ`, `|Φ| = 2 * |Φ⁺|`. -/
lemma ncard_roots_eq_two_mul_posRoots {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : HumphreysRootSystem E) {Δ : Set E} (hΔ : R.IsBase Δ) :
    R.Φ.ncard = 2 * (R.posRoots Δ).ncard := by
  have hdisj := R.posRoots_disjoint_negRoots hΔ
  have hunion := R.posRoots_union_negRoots hΔ
  have hneg : (R.negRoots Δ).ncard = (R.posRoots Δ).ncard := by
    have hnegeq : R.negRoots Δ = Neg.neg '' R.posRoots Δ := by
      ext x; simp only [HumphreysRootSystem.negRoots, HumphreysRootSystem.posRoots, Set.mem_setOf_eq,
        Set.mem_image]
      constructor
      · rintro ⟨hx, hcl⟩; exact ⟨-x, ⟨R.neg_mem hx, hcl⟩, neg_neg x⟩
      · rintro ⟨y, ⟨hy, hcl⟩, rfl⟩; exact ⟨R.neg_mem hy, by simpa using hcl⟩
    rw [hnegeq, Set.ncard_image_of_injective _ neg_injective]
  rw [← hunion, Set.ncard_union_eq hdisj (R.finite.subset fun _ h => h.1) (R.finite.subset fun _ h => h.1),
    hneg]
  ring

/-- Helper: counting odd `±1` vectors of length `k + 1` with given mod-4 sum residue (`2^k`). -/
lemma ncard_pm_sum_mod4 (k : ℕ) (r : ℤ) (hr : r % 2 = ((k + 1 : ℕ) : ℤ) % 2) :
    ({v : Fin (k + 1) → ℤ | (∀ i, v i = 1 ∨ v i = -1) ∧ (∑ i, v i) % 4 = r % 4}).ncard = 2 ^ k := by
  let S := {v : Fin (k + 1) → ℤ | (∀ i, v i = 1 ∨ v i = -1) ∧ (∑ i, v i) % 4 = r % 4}
  -- Bijection `S ≃ (Fin k → Bool)`: `v 0 .. v (k-1)` are free, and `v k ∈ {1, -1}` is uniquely fixed mod 4!
  have hparity : ∀ f : Fin k → Bool,
      (∑ i : Fin k, (if f i then (1 : ℤ) else -1)) % 2 = (k : ℤ) % 2 := by
    intro f
    have h2dvd : (2 : ℤ) ∣ ∑ i : Fin k, ((if f i then (1 : ℤ) else -1) - 1) :=
      Finset.dvd_sum fun i _ => by cases f i <;> decide
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h2dvd
    obtain ⟨m, hm⟩ := h2dvd
    simp only [nsmul_eq_mul, mul_one] at hm
    omega
  let toBool : S → (Fin k → Bool) := fun v i => decide (v.1 i.castSucc = 1)
  let fromBool : (Fin k → Bool) → S := fun f =>
    let s : ℤ := ∑ i : Fin k, if f i then 1 else -1
    let last : ℤ := if (s + 1) % 4 = r % 4 then 1 else -1
    ⟨Fin.snoc (fun i : Fin k => if f i then (1 : ℤ) else -1) last, by
      refine ⟨fun j => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) j
        · simp only [Fin.snoc_last, last]; split_ifs <;> simp
        · simp only [Fin.snoc_castSucc]; cases f i <;> simp
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have hs : s % 2 = (k : ℤ) % 2 := hparity f
        change (s + last) % 4 = r % 4
        dsimp only [last]
        split_ifs with h
        · exact h
        · omega⟩
  have heq : S ≃ (Fin k → Bool) :=
    { toFun := toBool
      invFun := fromBool
      left_inv := fun ⟨v, hv1, hv4⟩ => by
        apply Subtype.ext; funext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp only [fromBool, toBool, Fin.snoc_last]
          have hsum : ∑ i : Fin k, (if decide (v i.castSucc = 1) then (1 : ℤ) else -1) =
              ∑ i : Fin k, v i.castSucc :=
            Finset.sum_congr rfl fun i _ => by rcases hv1 i.castSucc with h | h <;> simp [h]
          rw [hsum]
          rw [Fin.sum_univ_castSucc] at hv4
          rcases hv1 (Fin.last k) with h | h
          · rw [h] at hv4 ⊢; simp [hv4]
          · rw [h] at hv4 ⊢
            split_ifs with h1
            · exfalso; omega
            · rfl
        · simp only [fromBool, toBool, Fin.snoc_castSucc]
          rcases hv1 i.castSucc with h | h <;> simp [h]
      right_inv := fun f => by
        funext i; simp only [toBool, fromBool, Fin.snoc_castSucc]; cases f i <;> rfl }
  change S.ncard = 2 ^ k
  rw [← Nat.card_coe_set_eq, Nat.card_congr heq,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

theorem rootSystemE8_ncard :
    rootSystemE8.Φ.ncard = 240 ∧ (rootSystemE8.posRoots baseE8).ncard = 120 := by
  let S_even : Set (EuclideanSpace ℝ (Fin 8)) := (rootSystemD 8 (by omega)).Φ
  let S_odd : Set (EuclideanSpace ℝ (Fin 8)) :=
    halfIntVec '' {v : Fin 8 → ℤ | (∀ i, v i = 1 ∨ v i = -1) ∧ (∑ i, v i) % 4 = 0}
  have hunion : rootSystemE8.Φ = S_even ∪ S_odd := by
    ext x
    constructor
    · rintro ⟨v, ⟨hv1, hv4⟩, rfl, hv8⟩
      rcases (by omega : v 0 % 2 = 0 ∨ v 0 % 2 = 1) with h0 | h0
      · left
        let u : Fin 8 → ℤ := fun i => v i / 2
        have hvu : ∀ i, v i = 2 * u i := fun i => by have := hv1 i; dsimp only [u]; omega
        have hx : halfIntVec v = intLatticeVec u := by
          ext k; simp only [halfIntVec, PiLp.smul_apply, intLatticeVec_apply, smul_eq_mul, hvu k]
          push_cast; ring
        refine ⟨⟨u, hx⟩, ?_⟩
        rw [inner_halfIntVec_self, hv8]; norm_num
      · right
        exact ⟨v, ⟨int_sq_sum_eq_n_of_odd (fun k => (hv1 k).trans h0) hv8, hv4⟩, rfl⟩
    · rintro (⟨⟨u, rfl⟩, hu2⟩ | ⟨v, ⟨hpm, hv4⟩, rfl⟩)
      · refine ⟨fun i => 2 * u i, ⟨fun i => by dsimp only; omega, ?_⟩, ?_, ?_⟩
        · have hu2Z : ∑ i : Fin 8, u i ^ 2 = 2 := by
            rw [inner_intLatticeVec_self] at hu2; exact_mod_cast hu2
          have hsum_even : (∑ i : Fin 8, u i) % 2 = 0 := by
            have hcongr : ∀ a : ℤ, (2 : ℤ) ∣ (a ^ 2 - a) := fun a => by
              have : a % 2 = 0 ∨ a % 2 = 1 := by omega
              rcases this with h | h <;> exact Int.dvd_of_emod_eq_zero (by simp [Int.sub_emod, pow_two, Int.mul_emod, h])
            have hsum_mod : (∑ i : Fin 8, (u i ^ 2 - u i)) % 2 = 0 :=
              Int.emod_eq_zero_of_dvd (Finset.dvd_sum fun i _ => hcongr (u i))
            rw [Finset.sum_sub_distrib, hu2Z] at hsum_mod
            omega
          have : ∑ i : Fin 8, 2 * u i = 2 * ∑ i : Fin 8, u i := (Finset.mul_sum _ _ _).symm
          rw [this]; omega
        · ext k; simp only [halfIntVec, PiLp.smul_apply, intLatticeVec_apply, smul_eq_mul]; push_cast; ring
        · have hu2Z : ∑ i : Fin 8, u i ^ 2 = 2 := by
            rw [inner_intLatticeVec_self] at hu2; exact_mod_cast hu2
          calc ∑ i : Fin 8, (2 * u i) ^ 2 = 4 * ∑ i : Fin 8, u i ^ 2 := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            _ = 8 := by rw [hu2Z]; norm_num
      · refine ⟨v, ⟨fun i => ?_, hv4⟩, rfl, ?_⟩
        · rcases hpm i with h | h <;> rcases hpm 0 with h0 | h0 <;> simp [h, h0]
        · calc ∑ i : Fin 8, v i ^ 2 = ∑ _i : Fin 8, (1 : ℤ) :=
                Finset.sum_congr rfl fun i _ => by rcases hpm i with h | h <;> simp [h]
            _ = 8 := by decide
  have hdisj : Disjoint S_even S_odd := Set.disjoint_left.mpr fun x h1 h2 => by
    rcases h1 with ⟨⟨u, rfl⟩, _⟩
    rcases h2 with ⟨v, ⟨hpm, _⟩, hv⟩
    have h0 := congrArg (fun y : EuclideanSpace ℝ (Fin 8) => y 0) hv
    simp only [halfIntVec, PiLp.smul_apply, intLatticeVec_apply, smul_eq_mul] at h0
    have : (v 0 : ℤ) = 2 * u 0 := by
      have : (v 0 : ℝ) = ((2 * u 0 : ℤ) : ℝ) := by push_cast; linarith
      exact Int.cast_injective this
    rcases hpm 0 with h | h <;> omega
  have hcard_even : S_even.ncard = 112 := by
    rw [ncard_roots_eq_two_mul_posRoots (rootSystemD 8 (by omega)) (rootSystemD_isBase 8 (by omega)),
      rootSystemD_posRoots_ncard]; norm_num
  have hcard_odd : S_odd.ncard = 128 := by
    rw [Set.ncard_image_of_injective _ (halfIntVec_injective 8)]
    have := ncard_pm_sum_mod4 7 0 (by decide)
    simpa using this
  have hfin_odd : S_odd.Finite :=
    rootSystemE8.finite.subset (by rw [hunion]; exact Set.subset_union_right)
  have hcard : rootSystemE8.Φ.ncard = 240 := by
    rw [hunion, Set.ncard_union_eq hdisj (rootSystemD 8 (by omega)).finite hfin_odd, hcard_even, hcard_odd]
  have h2 := ncard_roots_eq_two_mul_posRoots rootSystemE8 rootSystemE8_isBase
  exact ⟨hcard, by omega⟩

/-- **Type `E₇`** (Humphreys §12.1, p. 65): parabolic subsystem of `E₈` on the first 7 simple roots
`α₀, …, α₆` (`span = (ε₆ + ε₇)ᗮ ⊂ ℝ⁸`, 126 roots, 63 positive roots). -/
def baseE7Set : Set (EuclideanSpace ℝ (Fin 8)) :=
  (fun i : Fin 7 => simpleRootE8 i.castSucc) '' Set.univ

lemma baseE7Set_subset : baseE7Set ⊆ baseE8 := by
  rintro _ ⟨i, _, rfl⟩; exact ⟨i.castSucc, rfl⟩

def subspaceE7 : Submodule ℝ (EuclideanSpace ℝ (Fin 8)) :=
  Submodule.span ℝ baseE7Set

def rootSystemE7 : HumphreysRootSystem subspaceE7 :=
  rootSystemE8.parabolicRootSystem rootSystemE8_isBase baseE7Set baseE7Set_subset

def baseE7 : Set subspaceE7 := subspaceE7.subtype ⁻¹' baseE7Set

lemma rootSystemE7_isBase : rootSystemE7.IsBase baseE7 :=
  rootSystemE8.parabolicRootSystem_isBase rootSystemE8_isBase baseE7Set baseE7Set_subset

def simpleRootE7 (i : Fin 7) : subspaceE7 :=
  ⟨simpleRootE8 i.castSucc, Submodule.subset_span ⟨i, Set.mem_univ _, rfl⟩⟩

def baseE7Ord : Fin 7 ≃ baseE7 :=
  Equiv.ofBijective (fun i => ⟨simpleRootE7 i, ⟨i, Set.mem_univ _, rfl⟩⟩)
    ⟨fun i j h => Fin.castSucc_injective 7 (simpleRootE8_injective (congrArg (fun x => x.1.1) h)),
     fun ⟨⟨_, _⟩, i, _, hi⟩ => ⟨i, Subtype.ext (Subtype.ext hi)⟩⟩

lemma rootSystemE7_orderedCartanMatrix :
    rootSystemE7.orderedCartanMatrix rootSystemE7_isBase baseE7Ord =
      TauCeti.DynkinType.E7.cartanMatrix := by
  ext i j
  apply Int.cast_injective (α := ℝ)
  rw [rootSystemE7.orderedCartanMatrix_cast]
  change cartanBracket (simpleRootE7 i) (simpleRootE7 j) = ((CartanMatrix.E 7 i j : ℤ) : ℝ)
  rw [cartanBracket_subtype]
  change cartanBracket (simpleRootE8 i.castSucc) (simpleRootE8 j.castSucc) = _
  have hE8 := congrFun₂ rootSystemE8_orderedCartanMatrix i.castSucc j.castSucc
  have hE8R : ((rootSystemE8.orderedCartanMatrix rootSystemE8_isBase baseE8Ord i.castSucc j.castSucc : ℤ) : ℝ) =
      ((CartanMatrix.E 8 i.castSucc j.castSucc : ℤ) : ℝ) := congrArg Int.cast hE8
  rw [rootSystemE8.orderedCartanMatrix_cast] at hE8R
  change cartanBracket (simpleRootE8 i.castSucc) (simpleRootE8 j.castSucc) = _ at hE8R
  rw [hE8R]
  have hsub : CartanMatrix.E 8 i.castSucc j.castSucc = CartanMatrix.E 7 i j := by
    fin_cases i <;> fin_cases j <;> decide
  rw [hsub]

lemma rootSystemE7_isIrreducible : rootSystemE7.IsIrreducible := by
  refine isIrreducible_of_cartanMatrix_connected rootSystemE7 rootSystemE7_isBase (by omega) baseE7Ord ?_
  have hadj : ∀ i j : Fin 7, i ≠ j → TauCeti.DynkinType.E7.cartanMatrix i j ≠ 0 →
      (rootSystemE7.coxeterGraph rootSystemE7_isBase).Adj (baseE7Ord i) (baseE7Ord j) :=
    fun i j hij h => adj_of_orderedCartanMatrix_ne_zero rootSystemE7 rootSystemE7_isBase baseE7Ord hij
      (by rw [rootSystemE7_orderedCartanMatrix]; exact h)
  have e02 := (hadj 0 2 (by decide) (by decide)).reachable
  have e23 := (hadj 2 3 (by decide) (by decide)).reachable
  have e31 := (hadj 3 1 (by decide) (by decide)).reachable
  have e34 := (hadj 3 4 (by decide) (by decide)).reachable
  have e45 := (hadj 4 5 (by decide) (by decide)).reachable
  have e56 := (hadj 5 6 (by decide) (by decide)).reachable
  intro i; fin_cases i
  · exact SimpleGraph.Reachable.refl _
  · exact (e02.trans e23).trans e31
  · exact e02
  · exact e02.trans e23
  · exact (e02.trans e23).trans e34
  · exact ((e02.trans e23).trans e34).trans e45
  · exact (((e02.trans e23).trans e34).trans e45).trans e56

theorem rootSystemE7_dynkinType :
    rootSystemE7.dynkinType rootSystemE7_isIrreducible = .E7 :=
  (rootSystemE7.dynkinType_eq_iff rootSystemE7_isIrreducible rootSystemE7_isBase
    (show TauCeti.DynkinType.E7.Valid from trivial)).mpr
    ⟨baseE7Ord, rootSystemE7_orderedCartanMatrix⟩

lemma mem_subspaceE7_iff (x : EuclideanSpace ℝ (Fin 8)) :
    x ∈ subspaceE7 ↔ x 6 + x 7 = 0 := by
  -- Both are 7-dimensional subspaces of `ℝ⁸`, and `baseE7Set ⊆ {x | x 6 + x 7 = 0}`!
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin 8)) :=
    (Submodule.span ℝ {stdVec 8 6 + stdVec 8 7})ᗮ
  have hK_iff : ∀ y : EuclideanSpace ℝ (Fin 8), y ∈ K ↔ y 6 + y 7 = 0 := fun y => by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_add_right,
      inner_stdVec_right, inner_stdVec_right]
  have hle : subspaceE7 ≤ K := by
    rw [subspaceE7, Submodule.span_le]
    rintro _ ⟨i, _, rfl⟩
    change simpleRootE8 i.castSucc ∈ K
    rw [hK_iff]
    fin_cases i <;> simp [simpleRootE8, halfIntVec, TauCeti.DynkinType.e8DoubledSimpleRoot] <;> norm_num
  have hfin1 : Module.finrank ℝ subspaceE7 = 7 := by
    have hrank := rootSystemE7_isBase.ncard_eq_rank
    have hcard : baseE7.ncard = 7 := by
      have : Fintype baseE7 := rootSystemE7_isBase.finite.fintype
      rw [Set.ncard_eq_toFinset_card _ rootSystemE7_isBase.finite, Set.Finite.card_toFinset,
        ← Fintype.card_fin 7]
      exact (Fintype.card_congr baseE7Ord).symm
    exact hrank.symm.trans hcard
  have hfin2 : Module.finrank ℝ K = 7 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {stdVec 8 6 + stdVec 8 7})
    have hne : stdVec 8 6 + stdVec 8 7 ≠ 0 := by
      intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 8) => v 6) h; simp at this
    have hsp : Module.finrank ℝ (Submodule.span ℝ {stdVec 8 6 + stdVec 8 7}) = 1 :=
      finrank_span_singleton hne
    have h8 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 8)) = 8 := finrank_euclideanSpace_fin
    dsimp only [K]
    omega
  have heq : subspaceE7 = K := Submodule.eq_of_le_of_finrank_eq hle (hfin1.trans hfin2.symm)
  rw [heq, hK_iff]

theorem rootSystemE7_ncard :
    rootSystemE7.Φ.ncard = 126 ∧ (rootSystemE7.posRoots baseE7).ncard = 63 := by
  -- Image of `rootSystemE7.Φ` in `ℝ⁸` is `{x ∈ rootSystemE8.Φ | x 6 + x 7 = 0}`!
  let S : Set (EuclideanSpace ℝ (Fin 8)) := {x ∈ rootSystemE8.Φ | x 6 + x 7 = 0}
  have himg : (Subtype.val : subspaceE7 → _) '' rootSystemE7.Φ = S := by
    ext x
    simp only [Set.mem_image, S, Set.mem_setOf_eq]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨hv.1, (mem_subspaceE7_iff v.1).mp v.2⟩
    · rintro ⟨hxΦ, hx67⟩
      have hxE : x ∈ subspaceE7 := (mem_subspaceE7_iff x).mpr hx67
      exact ⟨⟨x, hxE⟩, ⟨hxΦ, hxE⟩, rfl⟩
  have hcard_eq : rootSystemE7.Φ.ncard = S.ncard := by
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  -- Partition `S` into `S_even` (62 = 60 from `D_6` + 2 from `±(ε_6 - ε_7)`) and `S_odd` (64)!
  let S_even : Set (EuclideanSpace ℝ (Fin 8)) := {x ∈ S | ∃ u : Fin 8 → ℤ, x = intLatticeVec u}
  let S_odd : Set (EuclideanSpace ℝ (Fin 8)) :=
    halfIntVec '' {v : Fin 8 → ℤ | (∀ i, v i = 1 ∨ v i = -1) ∧ (∑ i, v i) % 4 = 0 ∧ v 6 + v 7 = 0}
  have hS_union : S = S_even ∪ S_odd := by
    ext x
    constructor
    · rintro ⟨⟨v, ⟨hv1, hv4⟩, rfl, hv8⟩, hx67⟩
      rcases (by omega : v 0 % 2 = 0 ∨ v 0 % 2 = 1) with h0 | h0
      · left
        let u : Fin 8 → ℤ := fun i => v i / 2
        have hvu : ∀ i, v i = 2 * u i := fun i => by have := hv1 i; dsimp only [u]; omega
        refine ⟨⟨⟨v, ⟨hv1, hv4⟩, rfl, hv8⟩, hx67⟩, u, ?_⟩
        ext k; simp only [halfIntVec, PiLp.smul_apply, intLatticeVec_apply, smul_eq_mul, hvu k]; push_cast; ring
      · right
        have hpm : ∀ i : Fin 8, v i = 1 ∨ v i = -1 :=
          int_sq_sum_eq_n_of_odd (fun k => (hv1 k).trans h0) hv8
        have hv67 : v 6 + v 7 = 0 := by
          simp only [halfIntVec, PiLp.smul_apply, intLatticeVec_apply, smul_eq_mul] at hx67
          have : ((v 6 + v 7 : ℤ) : ℝ) = 0 := by push_cast; linarith
          exact Int.cast_injective this
        exact ⟨v, ⟨hpm, hv4, hv67⟩, rfl⟩
    · rintro (⟨hxS, _⟩ | ⟨v, ⟨hpm, hv4, hv67⟩, rfl⟩)
      · exact hxS
      · refine ⟨⟨v, ⟨fun i => ?_, hv4⟩, rfl, ?_⟩, ?_⟩
        · rcases hpm i with h | h <;> rcases hpm 0 with h0 | h0 <;> simp [h, h0]
        · calc ∑ i : Fin 8, v i ^ 2 = ∑ _i : Fin 8, (1 : ℤ) :=
                Finset.sum_congr rfl fun i _ => by rcases hpm i with h | h <;> simp [h]
            _ = 8 := by decide
        · simp only [halfIntVec, PiLp.smul_apply, intLatticeVec_apply, smul_eq_mul]
          have : ((v 6 + v 7 : ℤ) : ℝ) = 0 := by exact_mod_cast hv67
          push_cast at this; linarith
  have hdisj : Disjoint S_even S_odd := Set.disjoint_left.mpr fun x h1 h2 => by
    rcases h1 with ⟨_, u, rfl⟩
    rcases h2 with ⟨v, ⟨hpm, _, _⟩, hv⟩
    have h0 := congrArg (fun y : EuclideanSpace ℝ (Fin 8) => y 0) hv
    simp only [halfIntVec, PiLp.smul_apply, intLatticeVec_apply, smul_eq_mul] at h0
    have : v 0 = 2 * u 0 := Int.cast_injective (α := ℝ) (by push_cast; linarith)
    rcases hpm 0 with h | h <;> omega
  -- Count `S_even = embed(Φ(D_6)) ∪ {ε_6 - ε_7, ε_7 - ε_6}` (60 + 2 = 62):
  let embD6 : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 8) := fun y =>
    WithLp.toLp 2 fun i : Fin 8 => if h : i.1 < 6 then y ⟨i.1, h⟩ else 0
  have hemb_inj : Function.Injective embD6 := fun y₁ y₂ h => by
    ext i; have := congrArg (fun z : EuclideanSpace ℝ (Fin 8) => z ⟨i.1, by omega⟩) h
    simpa [embD6, i.2] using this
  let S_pair : Set (EuclideanSpace ℝ (Fin 8)) := {stdVec 8 6 - stdVec 8 7, stdVec 8 7 - stdVec 8 6}
  have heven_eq : S_even = embD6 '' (rootSystemD 6 (by omega)).Φ ∪ S_pair := by
    ext x
    constructor
    · rintro ⟨⟨⟨v, ⟨hv1, _⟩, hx, hv8⟩, hx67⟩, u, hu⟩
      have hu2 : ∑ i : Fin 8, u i ^ 2 = 2 := by
        have hnorm : ⟪intLatticeVec u, intLatticeVec u⟫ = 2 := by
          rw [← hu, hx, inner_halfIntVec_self, hv8]; norm_num
        rw [inner_intLatticeVec_self] at hnorm; exact_mod_cast hnorm
      have hu67 : u 6 + u 7 = 0 := by
        rw [hu] at hx67; simp only [intLatticeVec_apply] at hx67
        exact Int.cast_injective (α := ℝ) (by push_cast; linarith)
      obtain ⟨i, j, s₁, s₂, hij, hs₁, hs₂, rfl⟩ := int_sq_sum_eq_two_iff.mp hu2
      by_cases hi : i.1 < 6
      · have hj : j.1 < 6 := by
          by_contra hge
          have h1 : (6 : Fin 8) ≠ i := fun h => by subst h; omega
          have h2 : (7 : Fin 8) ≠ i := fun h => by subst h; omega
          have hj67 : j = 6 ∨ j = 7 := by have := j.2; omega
          rcases hj67 with rfl | rfl <;>
            (simp only [h1, h2, ↓reduceIte, zero_add] at hu67;
             rcases hs₂ with rfl | rfl <;> norm_num at hu67)
        left
        refine ⟨intLatticeVec (fun k : Fin 6 =>
          (if k = ⟨i.1, hi⟩ then s₁ else 0) + (if k = ⟨j.1, hj⟩ then s₂ else 0)),
          ⟨⟨_, rfl⟩, ?_⟩, ?_⟩
        · rw [inner_intLatticeVec_self]
          have : ∑ k : Fin 6, ((if k = ⟨i.1, hi⟩ then s₁ else 0) + (if k = ⟨j.1, hj⟩ then s₂ else 0)) ^ 2 = 2 :=
            int_sq_sum_eq_two_iff.mpr ⟨⟨i.1, hi⟩, ⟨j.1, hj⟩, s₁, s₂,
              fun h => hij (Fin.ext (congrArg (fun x : Fin 6 => x.1) h)), hs₁, hs₂, rfl⟩
          exact_mod_cast this
        · rw [hu]; ext k; simp only [embD6, intLatticeVec_apply]
          by_cases hk : k.1 < 6
          · simp only [hk, ↓reduceDIte]
            have hki : (⟨k.1, hk⟩ : Fin 6) = ⟨i.1, hi⟩ ↔ k = i := by simp [Fin.ext_iff]
            have hkj : (⟨k.1, hk⟩ : Fin 6) = ⟨j.1, hj⟩ ↔ k = j := by simp [Fin.ext_iff]
            simp [hki, hkj]
          · simp only [hk, ↓reduceDIte]
            have hki : k ≠ i := fun h => hk (h ▸ hi)
            have hkj : k ≠ j := fun h => hk (h ▸ hj)
            simp [hki, hkj]
      · have hj : ¬ j.1 < 6 := by
          intro hlt
          have h1 : (6 : Fin 8) ≠ j := fun h => by subst h; omega
          have h2 : (7 : Fin 8) ≠ j := fun h => by subst h; omega
          have hi67 : i = 6 ∨ i = 7 := by have := i.2; omega
          rcases hi67 with rfl | rfl <;>
            (simp only [h1, h2, ↓reduceIte, add_zero] at hu67;
             rcases hs₁ with rfl | rfl <;> norm_num at hu67)
        right
        have hi67 : i = 6 ∨ i = 7 := by have := i.2; omega
        have hj67 : j = 6 ∨ j = 7 := by have := j.2; omega
        rcases hi67 with rfl | rfl <;> rcases hj67 with rfl | rfl
        · exact absurd rfl hij
        · simp only [↓reduceIte, show (6 : Fin 8) ≠ 7 by decide, show (7 : Fin 8) ≠ 6 by decide,
            add_zero, zero_add] at hu67
          rw [hu, intLatticeVec_pair]
          rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
          · omega
          · left; simp [sub_eq_add_neg]
          · right; simp [sub_eq_add_neg, add_comm]
          · omega
        · simp only [↓reduceIte, show (6 : Fin 8) ≠ 7 by decide, show (7 : Fin 8) ≠ 6 by decide,
            add_zero, zero_add] at hu67
          rw [hu, intLatticeVec_pair]
          rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
          · omega
          · right; simp [sub_eq_add_neg]
          · left; simp [sub_eq_add_neg, add_comm]
          · omega
        · exact absurd rfl hij
    · rintro (⟨y, ⟨⟨w, rfl⟩, hw2⟩, rfl⟩ | hxpair)
      · let u : Fin 8 → ℤ := fun k => if h : k.1 < 6 then w ⟨k.1, h⟩ else 0
        have hu_eq : embD6 (intLatticeVec w) = intLatticeVec u := by
          ext k; simp only [embD6, intLatticeVec_apply, u]; split_ifs <;> rfl
        have hu2 : ∑ k : Fin 8, u k ^ 2 = 2 := by
          have hw2Z : ∑ i : Fin 6, w i ^ 2 = 2 := by rw [inner_intLatticeVec_self] at hw2; exact_mod_cast hw2
          rw [← hw2Z]
          have hsplit : ∑ k : Fin 8, u k ^ 2 = ∑ k ∈ Finset.univ.filter (fun k : Fin 8 => k.1 < 6), u k ^ 2 := by
            rw [← Finset.sum_subset (Finset.filter_subset (fun k : Fin 8 => k.1 < 6) Finset.univ)]
            intro k _ hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            simp [u, hk]
          rw [hsplit]
          refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (congrArg (fun x : Fin 6 => x.1) h))
            (fun i _ => ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Fin.ext rfl⟩)
            (fun k hk => by simp [u, (Finset.mem_filter.mp hk).2])
        have hx8 : intLatticeVec u ∈ rootSystemE8.Φ := by
          refine ⟨fun k => 2 * u k, ⟨fun k => by dsimp only; omega, ?_⟩, ?_, ?_⟩
          · have hcongr : ∀ a : ℤ, (2 : ℤ) ∣ (a ^ 2 - a) := fun a => by
              have : a % 2 = 0 ∨ a % 2 = 1 := by omega
              rcases this with h | h <;> exact Int.dvd_of_emod_eq_zero (by simp [Int.sub_emod, pow_two, Int.mul_emod, h])
            have hdv := Finset.dvd_sum (s := Finset.univ) fun i _ => hcongr (u i)
            rw [Finset.sum_sub_distrib, hu2] at hdv
            obtain ⟨m, hm⟩ := hdv
            have hsum : ∑ k : Fin 8, 2 * u k = 2 * ∑ k : Fin 8, u k := (Finset.mul_sum _ _ _).symm
            rw [hsum]; omega
          · ext k; simp only [halfIntVec, PiLp.smul_apply, intLatticeVec_apply, smul_eq_mul]; push_cast; ring
          · calc ∑ k : Fin 8, (2 * u k) ^ 2 = 4 * ∑ k : Fin 8, u k ^ 2 := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
              _ = 8 := by rw [hu2]; norm_num
        rw [hu_eq]
        exact ⟨⟨hx8, by simp [u]⟩, u, rfl⟩
      · simp only [S_pair, Set.mem_insert_iff, Set.mem_singleton_iff] at hxpair
        rcases hxpair with rfl | rfl
        · let u : Fin 8 → ℤ := ![0, 0, 0, 0, 0, 0, 1, -1]
          have hu : stdVec 8 6 - stdVec 8 7 = intLatticeVec u := by
            ext k; fin_cases k <;> simp [u]
          rw [hu]
          exact ⟨⟨⟨fun k => 2 * u k, ⟨by decide, by decide⟩,
            by ext k; fin_cases k <;> simp [u, halfIntVec], by decide⟩, by simp [u]⟩, u, rfl⟩
        · let u : Fin 8 → ℤ := ![0, 0, 0, 0, 0, 0, -1, 1]
          have hu : stdVec 8 7 - stdVec 8 6 = intLatticeVec u := by
            ext k; fin_cases k <;> simp [u]
          rw [hu]
          exact ⟨⟨⟨fun k => 2 * u k, ⟨by decide, by decide⟩,
            by ext k; fin_cases k <;> simp [u, halfIntVec], by decide⟩, by simp [u]⟩, u, rfl⟩
  have hdisj_ep : Disjoint (embD6 '' (rootSystemD 6 (by omega)).Φ) S_pair := Set.disjoint_left.mpr fun x h1 h2 => by
    rcases h1 with ⟨y, _, rfl⟩
    simp only [S_pair, Set.mem_insert_iff, Set.mem_singleton_iff] at h2
    rcases h2 with h | h <;> (have hv := congrArg (fun z : EuclideanSpace ℝ (Fin 8) => z 6) h; simp [embD6] at hv)
  have hcard_even : S_even.ncard = 62 := by
    rw [heven_eq, Set.ncard_union_eq hdisj_ep ((rootSystemD 6 (by omega)).finite.image _) (by simp [S_pair]),
      Set.ncard_image_of_injective _ hemb_inj,
      ncard_roots_eq_two_mul_posRoots (rootSystemD 6 (by omega)) (rootSystemD_isBase 6 (by omega)),
      rootSystemD_posRoots_ncard,
      Set.ncard_pair (fun h => by have := congrArg (fun z : EuclideanSpace ℝ (Fin 8) => z 6) h; simp at this; norm_num at this)]
    norm_num
  -- Count `S_odd`: `v_0..v_5` satisfy `∑_{i<6} v_i ≡ 0 (mod 4)` (`2^5 = 32`), and `v_7 ∈ {±1}` (`2`) fixes `v_6 = -v_7` → `64`!
  have hcard_odd : S_odd.ncard = 64 := by
    rw [Set.ncard_image_of_injective _ (halfIntVec_injective 8)]
    let A := {w : Fin 6 → ℤ | (∀ i, w i = 1 ∨ w i = -1) ∧ (∑ i, w i) % 4 = 0}
    let B := {v : Fin 8 → ℤ | (∀ i, v i = 1 ∨ v i = -1) ∧ (∑ i, v i) % 4 = 0 ∧ v 6 + v 7 = 0}
    have hbij : B ≃ A × Bool :=
      { toFun := fun ⟨v, hpm, hv4, hv67⟩ =>
          (⟨fun i : Fin 6 => v ⟨i.1, by omega⟩, fun i => hpm _, by
            have hsum8 : ∑ i : Fin 8, v i = (∑ i : Fin 6, v ⟨i.1, by omega⟩) + (v 6 + v 7) := by
              simp [Fin.sum_univ_eight, Fin.sum_univ_six]; ring
            rw [hsum8, hv67, add_zero] at hv4; exact hv4⟩, decide (v 7 = 1))
        invFun := fun ⟨⟨w, hpm, hw4⟩, b⟩ =>
          ⟨fun i => if h : i.1 < 6 then w ⟨i.1, h⟩
            else if i = 6 then (if b then -1 else 1) else (if b then 1 else -1),
            fun i => by
              dsimp only
              by_cases h1 : i.1 < 6
              · simp only [h1, ↓reduceDIte]; exact hpm _
              · simp only [h1, ↓reduceDIte]
                by_cases h2 : i = 6 <;> cases b <;> simp [h2],
            by
              have hsum8 : ∑ i : Fin 8, (if h : i.1 < 6 then w ⟨i.1, h⟩
                  else if i = 6 then (if b then (-1 : ℤ) else 1) else (if b then 1 else -1)) =
                  ∑ i : Fin 6, w i := by
                cases b <;> simp [Fin.sum_univ_eight, Fin.sum_univ_six]
              rw [hsum8]; exact hw4,
            by dsimp only; cases b <;> simp⟩
        left_inv := fun ⟨v, hpm, _, hv67⟩ => by
          apply Subtype.ext; funext i
          fin_cases i
          all_goals first | rfl | (rcases hpm 7 with h | h <;> simp [h] <;> omega)
        right_inv := fun ⟨⟨w, _, _⟩, b⟩ => by
          ext i
          · simp [i.2]
          · cases b <;> simp }
    have hA_card : A.ncard = 32 := by simpa [A] using ncard_pm_sum_mod4 5 0 (by decide)
    change B.ncard = 64
    rw [← Nat.card_coe_set_eq, Nat.card_congr hbij, Nat.card_prod, Nat.card_coe_set_eq,
      hA_card, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hS_fin : S.Finite := rootSystemE8.finite.subset fun _ h => h.1
  have hcard : rootSystemE7.Φ.ncard = 126 := by
    rw [hcard_eq, hS_union, Set.ncard_union_eq hdisj
      (hS_fin.subset (by rw [hS_union]; exact Set.subset_union_left))
      (hS_fin.subset (by rw [hS_union]; exact Set.subset_union_right)), hcard_even, hcard_odd]
  have h2 := ncard_roots_eq_two_mul_posRoots rootSystemE7 rootSystemE7_isBase
  exact ⟨hcard, by omega⟩

/-- **Type `E₆`** (Humphreys §12.1, p. 65): parabolic subsystem of `E₈` on the first 6 simple roots
`α₀, …, α₅` (`span = {x ∈ ℝ⁸ | x 5 = x 6 ∧ x 6 + x 7 = 0}`, 72 roots, 36 positive roots). -/
def baseE6Set : Set (EuclideanSpace ℝ (Fin 8)) :=
  (fun i : Fin 6 => simpleRootE8 ⟨i.1, by omega⟩) '' Set.univ

lemma baseE6Set_subset : baseE6Set ⊆ baseE8 := by
  rintro _ ⟨i, _, rfl⟩; exact ⟨⟨i.1, by omega⟩, rfl⟩

def subspaceE6 : Submodule ℝ (EuclideanSpace ℝ (Fin 8)) :=
  Submodule.span ℝ baseE6Set

def rootSystemE6 : HumphreysRootSystem subspaceE6 :=
  rootSystemE8.parabolicRootSystem rootSystemE8_isBase baseE6Set baseE6Set_subset

def baseE6 : Set subspaceE6 := subspaceE6.subtype ⁻¹' baseE6Set

lemma rootSystemE6_isBase : rootSystemE6.IsBase baseE6 :=
  rootSystemE8.parabolicRootSystem_isBase rootSystemE8_isBase baseE6Set baseE6Set_subset

def simpleRootE6 (i : Fin 6) : subspaceE6 :=
  ⟨simpleRootE8 ⟨i.1, by omega⟩, Submodule.subset_span ⟨i, Set.mem_univ _, rfl⟩⟩

def baseE6Ord : Fin 6 ≃ baseE6 :=
  Equiv.ofBijective (fun i => ⟨simpleRootE6 i, ⟨i, Set.mem_univ _, rfl⟩⟩)
    ⟨fun i j h => Fin.ext (congrArg (fun x : Fin 8 => x.1) (simpleRootE8_injective (congrArg (fun x => x.1.1) h))),
     fun ⟨⟨_, _⟩, i, _, hi⟩ => ⟨i, Subtype.ext (Subtype.ext hi)⟩⟩

lemma rootSystemE6_orderedCartanMatrix :
    rootSystemE6.orderedCartanMatrix rootSystemE6_isBase baseE6Ord =
      TauCeti.DynkinType.E6.cartanMatrix := by
  ext i j
  apply Int.cast_injective (α := ℝ)
  rw [rootSystemE6.orderedCartanMatrix_cast]
  change cartanBracket (simpleRootE6 i) (simpleRootE6 j) = ((CartanMatrix.E 6 i j : ℤ) : ℝ)
  rw [cartanBracket_subtype]
  change cartanBracket (simpleRootE8 ⟨i.1, by omega⟩) (simpleRootE8 ⟨j.1, by omega⟩) = _
  have hE8 := congrFun₂ rootSystemE8_orderedCartanMatrix ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
  have hE8R : ((rootSystemE8.orderedCartanMatrix rootSystemE8_isBase baseE8Ord ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ : ℤ) : ℝ) =
      ((CartanMatrix.E 8 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ : ℤ) : ℝ) := congrArg Int.cast hE8
  rw [rootSystemE8.orderedCartanMatrix_cast] at hE8R
  change cartanBracket (simpleRootE8 ⟨i.1, by omega⟩) (simpleRootE8 ⟨j.1, by omega⟩) = _ at hE8R
  rw [hE8R]
  have hsub : CartanMatrix.E 8 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = CartanMatrix.E 6 i j := by
    fin_cases i <;> fin_cases j <;> decide
  rw [hsub]

lemma rootSystemE6_isIrreducible : rootSystemE6.IsIrreducible := by
  refine isIrreducible_of_cartanMatrix_connected rootSystemE6 rootSystemE6_isBase (by omega) baseE6Ord ?_
  have hadj : ∀ i j : Fin 6, i ≠ j → TauCeti.DynkinType.E6.cartanMatrix i j ≠ 0 →
      (rootSystemE6.coxeterGraph rootSystemE6_isBase).Adj (baseE6Ord i) (baseE6Ord j) :=
    fun i j hij h => adj_of_orderedCartanMatrix_ne_zero rootSystemE6 rootSystemE6_isBase baseE6Ord hij
      (by rw [rootSystemE6_orderedCartanMatrix]; exact h)
  have e02 := (hadj 0 2 (by decide) (by decide)).reachable
  have e23 := (hadj 2 3 (by decide) (by decide)).reachable
  have e31 := (hadj 3 1 (by decide) (by decide)).reachable
  have e34 := (hadj 3 4 (by decide) (by decide)).reachable
  have e45 := (hadj 4 5 (by decide) (by decide)).reachable
  intro i; fin_cases i
  · exact SimpleGraph.Reachable.refl _
  · exact (e02.trans e23).trans e31
  · exact e02
  · exact e02.trans e23
  · exact (e02.trans e23).trans e34
  · exact ((e02.trans e23).trans e34).trans e45

theorem rootSystemE6_dynkinType :
    rootSystemE6.dynkinType rootSystemE6_isIrreducible = .E6 :=
  (rootSystemE6.dynkinType_eq_iff rootSystemE6_isIrreducible rootSystemE6_isBase
    (show TauCeti.DynkinType.E6.Valid from trivial)).mpr
    ⟨baseE6Ord, rootSystemE6_orderedCartanMatrix⟩

lemma mem_subspaceE6_iff (x : EuclideanSpace ℝ (Fin 8)) :
    x ∈ subspaceE6 ↔ x 5 = x 6 ∧ x 6 + x 7 = 0 := by
  let v₁ : EuclideanSpace ℝ (Fin 8) := stdVec 8 5 - stdVec 8 6
  let v₂ : EuclideanSpace ℝ (Fin 8) := stdVec 8 6 + stdVec 8 7
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin 8)) := (Submodule.span ℝ ({v₁, v₂} : Set _))ᗮ
  have hK_iff : ∀ y : EuclideanSpace ℝ (Fin 8), y ∈ K ↔ y 5 = y 6 ∧ y 6 + y 7 = 0 := fun y => by
    rw [Submodule.mem_orthogonal]
    constructor
    · intro h
      have h1 := h v₁ (Submodule.subset_span (Set.mem_insert _ _))
      have h2 := h v₂ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      simp only [v₁, v₂, inner_sub_left, inner_add_left, inner_stdVec_left] at h1 h2
      exact ⟨by linarith, h2⟩
    · rintro ⟨h1, h2⟩ u hu
      refine Submodule.span_induction (fun w hw => ?_) (by simp)
        (fun _ _ _ _ a b => by rw [inner_add_left, a, b, add_zero])
        (fun r _ _ a => by rw [real_inner_smul_left, a, mul_zero]) hu
      rcases Set.mem_insert_iff.mp hw with rfl | hw'
      · simp only [v₁, inner_sub_left, inner_stdVec_left]; linarith
      · rw [Set.mem_singleton_iff.mp hw']
        simp only [v₂, inner_add_left, inner_stdVec_left]; exact h2
  have hle : subspaceE6 ≤ K := by
    rw [subspaceE6, Submodule.span_le]
    rintro _ ⟨i, _, rfl⟩
    change simpleRootE8 ⟨i.1, by omega⟩ ∈ K
    rw [hK_iff]
    fin_cases i <;> simp [simpleRootE8, halfIntVec, TauCeti.DynkinType.e8DoubledSimpleRoot] <;> norm_num
  have hfin1 : Module.finrank ℝ subspaceE6 = 6 := by
    have hrank := rootSystemE6_isBase.ncard_eq_rank
    have hcard : baseE6.ncard = 6 := by
      have : Fintype baseE6 := rootSystemE6_isBase.finite.fintype
      rw [Set.ncard_eq_toFinset_card _ rootSystemE6_isBase.finite, Set.Finite.card_toFinset,
        ← Fintype.card_fin 6]
      exact (Fintype.card_congr baseE6Ord).symm
    exact hrank.symm.trans hcard
  have hfin2 : Module.finrank ℝ K = 6 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({v₁, v₂} : Set _))
    have hne : v₁ ≠ v₂ := fun h => by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 8) => z 5) h; simp [v₁, v₂] at this
    have hli : LinearIndepOn ℝ (fun z : EuclideanSpace ℝ (Fin 8) => z) ({v₁, v₂} : Set _) := by
      rw [linearIndepOn_iff']
      intro s g hgs hsum x hx
      have hsub : s ⊆ {v₁, v₂} := fun z hz => by
        have := hgs hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
        simp [this]
      have hsum' : ∑ z ∈ ({v₁, v₂} : Finset _), (if z ∈ s then g z else 0) • z = 0 := by
        simp_rw [ite_smul, zero_smul]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
        exact hsum
      rw [Finset.sum_pair hne] at hsum'
      have hc5 := congrArg (fun z : EuclideanSpace ℝ (Fin 8) => z 5) hsum'
      have hc7 := congrArg (fun z : EuclideanSpace ℝ (Fin 8) => z 7) hsum'
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul,
        v₁, v₂, stdVec_apply, show (5 : Fin 8) ≠ 6 by decide, show (5 : Fin 8) ≠ 7 by decide,
        show (7 : Fin 8) ≠ 5 by decide, show (7 : Fin 8) ≠ 6 by decide, ↓reduceIte,
        sub_zero, add_zero, zero_add, zero_sub, mul_one, mul_zero] at hc5 hc7
      rcases Set.mem_insert_iff.mp (hgs hx) with rfl | hx'
      · simp only [v₁] at hx; simp only [hx, ↓reduceIte] at hc5; exact hc5
      · rw [Set.mem_singleton_iff.mp hx'] at hx ⊢; simp only [v₂] at hx; simp only [hx, ↓reduceIte] at hc7; exact hc7
    have hsp : Module.finrank ℝ (Submodule.span ℝ ({v₁, v₂} : Set _)) = 2 := by
      rw [finrank_span_set_eq_card hli, Set.toFinset_insert, Set.toFinset_singleton, Finset.card_pair hne]
    have h8 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 8)) = 8 := finrank_euclideanSpace_fin
    dsimp only [K]; omega
  have heq : subspaceE6 = K := Submodule.eq_of_le_of_finrank_eq hle (hfin1.trans hfin2.symm)
  rw [heq, hK_iff]

theorem rootSystemE6_ncard :
    rootSystemE6.Φ.ncard = 72 ∧ (rootSystemE6.posRoots baseE6).ncard = 36 := by
  let S : Set (EuclideanSpace ℝ (Fin 8)) := {x ∈ rootSystemE8.Φ | x 5 = x 6 ∧ x 6 + x 7 = 0}
  have himg : (Subtype.val : subspaceE6 → _) '' rootSystemE6.Φ = S := by
    ext x
    simp only [Set.mem_image, S, Set.mem_setOf_eq]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨hv.1, (mem_subspaceE6_iff v.1).mp v.2⟩
    · rintro ⟨hxΦ, hx567⟩
      have hxE : x ∈ subspaceE6 := (mem_subspaceE6_iff x).mpr hx567
      exact ⟨⟨x, hxE⟩, ⟨hxΦ, hxE⟩, rfl⟩
  have hcard_eq : rootSystemE6.Φ.ncard = S.ncard := by
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  let embD5 : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 8) := fun y =>
    WithLp.toLp 2 fun i : Fin 8 => if h : i.1 < 5 then y ⟨i.1, h⟩ else 0
  have hemb_inj : Function.Injective embD5 := fun y₁ y₂ h => by
    ext i; have := congrArg (fun z : EuclideanSpace ℝ (Fin 8) => z ⟨i.1, by omega⟩) h
    simpa [embD5, i.2] using this
  let S_even : Set (EuclideanSpace ℝ (Fin 8)) := embD5 '' (rootSystemD 5 (by omega)).Φ
  let S_odd : Set (EuclideanSpace ℝ (Fin 8)) :=
    halfIntVec '' {v : Fin 8 → ℤ | (∀ i, v i = 1 ∨ v i = -1) ∧ (∑ i, v i) % 4 = 0 ∧
      v 5 = v 6 ∧ v 6 + v 7 = 0}
  have hS_union : S = S_even ∪ S_odd := by
    ext x
    constructor
    · rintro ⟨⟨v, ⟨hv1, hv4⟩, rfl, hv8⟩, hx56, hx67⟩
      rcases (by omega : v 0 % 2 = 0 ∨ v 0 % 2 = 1) with h0 | h0
      · left
        let u : Fin 8 → ℤ := fun i => v i / 2
        have hvu : ∀ i, v i = 2 * u i := fun i => by have := hv1 i; dsimp only [u]; omega
        have hx : halfIntVec v = intLatticeVec u := by
          ext k; simp only [halfIntVec, PiLp.smul_apply, intLatticeVec_apply, smul_eq_mul, hvu k]; push_cast; ring
        have hu2 : ∑ i : Fin 8, u i ^ 2 = 2 := by
          have : 4 * ∑ i : Fin 8, u i ^ 2 = 8 := by
            rw [Finset.mul_sum]; convert hv8 using 2 with i _; rw [hvu i]; ring
          omega
        have hu56 : u 5 = u 6 := by
          rw [hx] at hx56; exact Int.cast_injective (α := ℝ) hx56
        have hu67 : u 6 + u 7 = 0 := by
          rw [hx] at hx67; simp only [intLatticeVec_apply] at hx67
          exact Int.cast_injective (α := ℝ) (by push_cast; linarith)
        -- `u 5 ^ 2 + u 6 ^ 2 + u 7 ^ 2 = 3 * (u 6)^2 ≤ 2` forces `u 5 = u 6 = u 7 = 0`!
        have hu60 : u 6 = 0 := by
          have hle : u 5 ^ 2 + u 6 ^ 2 + u 7 ^ 2 ≤ ∑ i : Fin 8, u i ^ 2 := by
            have h1 := Finset.sum_le_sum_of_subset_of_nonneg (s := ({5, 6, 7} : Finset (Fin 8)))
              (t := Finset.univ) (f := fun i : Fin 8 => u i ^ 2)
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ => sq_nonneg _)
            simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
              show (5 : Fin 8) ≠ 6 by decide, show (5 : Fin 8) ≠ 7 by decide,
              show (6 : Fin 8) ≠ 7 by decide, or_self, not_false_eq_true] at h1
            linarith
          have h7 : u 7 = -u 6 := by omega
          rw [hu56, h7, hu2] at hle; nlinarith
        have hu50 : u 5 = 0 := by omega
        have hu70 : u 7 = 0 := by omega
        refine ⟨intLatticeVec (fun i : Fin 5 => u ⟨i.1, by omega⟩), ⟨⟨_, rfl⟩, ?_⟩, ?_⟩
        · rw [inner_intLatticeVec_self]
          have h5 : ∑ i : Fin 5, u ⟨i.1, by omega⟩ ^ 2 = 2 := by
            have h8 : ∑ i : Fin 8, u i ^ 2 =
                (∑ i : Fin 5, u ⟨i.1, by omega⟩ ^ 2) + u 5 ^ 2 + u 6 ^ 2 + u 7 ^ 2 := by
              simp [Fin.sum_univ_eight, Fin.sum_univ_five]
            rw [hu50, hu60, hu70] at h8; omega
          exact_mod_cast h5
        · rw [hx]; ext k; simp only [embD5, intLatticeVec_apply]
          by_cases hk : k.1 < 5
          · simp [hk]
          · simp only [hk, ↓reduceDIte]
            have : k = 5 ∨ k = 6 ∨ k = 7 := by have := k.2; omega
            rcases this with rfl | rfl | rfl <;> simp [hu50, hu60, hu70]
      · right
        have hpm : ∀ i : Fin 8, v i = 1 ∨ v i = -1 :=
          int_sq_sum_eq_n_of_odd (fun k => (hv1 k).trans h0) hv8
        have hv56 : v 5 = v 6 := by
          simp only [halfIntVec, PiLp.smul_apply, intLatticeVec_apply, smul_eq_mul] at hx56
          exact Int.cast_injective (α := ℝ) (by linarith)
        have hv67 : v 6 + v 7 = 0 := by
          simp only [halfIntVec, PiLp.smul_apply, intLatticeVec_apply, smul_eq_mul] at hx67
          exact Int.cast_injective (α := ℝ) (by push_cast; linarith)
        exact ⟨v, ⟨hpm, hv4, hv56, hv67⟩, rfl⟩
    · rintro (⟨y, ⟨⟨w, rfl⟩, hw2⟩, rfl⟩ | ⟨v, ⟨hpm, hv4, hv56, hv67⟩, rfl⟩)
      · let u : Fin 8 → ℤ := fun k => if h : k.1 < 5 then w ⟨k.1, h⟩ else 0
        have hu_eq : embD5 (intLatticeVec w) = intLatticeVec u := by
          ext k; simp only [embD5, intLatticeVec_apply, u]; split_ifs <;> rfl
        have hu2 : ∑ k : Fin 8, u k ^ 2 = 2 := by
          have hw2Z : ∑ i : Fin 5, w i ^ 2 = 2 := by rw [inner_intLatticeVec_self] at hw2; exact_mod_cast hw2
          have : ∑ k : Fin 8, u k ^ 2 = ∑ i : Fin 5, w i ^ 2 := by
            simp [Fin.sum_univ_eight, Fin.sum_univ_five, u]
          rw [this, hw2Z]
        rw [hu_eq]
        refine ⟨⟨fun k => 2 * u k, ⟨fun k => by dsimp only; omega, ?_⟩, ?_, ?_⟩, by simp [u], by simp [u]⟩
        · have hcongr : ∀ a : ℤ, (2 : ℤ) ∣ (a ^ 2 - a) := fun a => by
            have : a % 2 = 0 ∨ a % 2 = 1 := by omega
            rcases this with h | h <;> exact Int.dvd_of_emod_eq_zero (by simp [Int.sub_emod, pow_two, Int.mul_emod, h])
          have hdv := Finset.dvd_sum (s := Finset.univ) fun i _ => hcongr (u i)
          rw [Finset.sum_sub_distrib, hu2] at hdv
          obtain ⟨m, hm⟩ := hdv
          have hsum : ∑ k : Fin 8, 2 * u k = 2 * ∑ k : Fin 8, u k := (Finset.mul_sum _ _ _).symm
          rw [hsum]; omega
        · ext k; simp only [halfIntVec, PiLp.smul_apply, intLatticeVec_apply, smul_eq_mul]; push_cast; ring
        · calc ∑ k : Fin 8, (2 * u k) ^ 2 = 4 * ∑ k : Fin 8, u k ^ 2 := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            _ = 8 := by rw [hu2]; norm_num
      · refine ⟨⟨v, ⟨fun i => ?_, hv4⟩, rfl, ?_⟩, ?_, ?_⟩
        · rcases hpm i with h | h <;> rcases hpm 0 with h0 | h0 <;> simp [h, h0]
        · calc ∑ i : Fin 8, v i ^ 2 = ∑ _i : Fin 8, (1 : ℤ) :=
                Finset.sum_congr rfl fun i _ => by rcases hpm i with h | h <;> simp [h]
            _ = 8 := by decide
        · simp only [halfIntVec, PiLp.smul_apply, intLatticeVec_apply, smul_eq_mul, hv56]
        · simp only [halfIntVec, PiLp.smul_apply, intLatticeVec_apply, smul_eq_mul]
          have : ((v 6 + v 7 : ℤ) : ℝ) = 0 := by exact_mod_cast hv67
          push_cast at this; linarith
  have hdisj : Disjoint S_even S_odd := Set.disjoint_left.mpr fun x h1 h2 => by
    rcases h1 with ⟨y, ⟨⟨w, rfl⟩, _⟩, rfl⟩
    rcases h2 with ⟨v, ⟨hpm, _, _, _⟩, hv⟩
    have h7 := congrArg (fun z : EuclideanSpace ℝ (Fin 8) => z 7) hv
    simp only [embD5, halfIntVec, PiLp.smul_apply, intLatticeVec_apply, smul_eq_mul] at h7
    rcases hpm 7 with h | h <;> simp [h] at h7 <;> norm_num at h7
  have hcard_even : S_even.ncard = 40 := by
    rw [Set.ncard_image_of_injective _ hemb_inj,
      ncard_roots_eq_two_mul_posRoots (rootSystemD 5 (by omega)) (rootSystemD_isBase 5 (by omega)),
      rootSystemD_posRoots_ncard]; norm_num
  have hcard_odd : S_odd.ncard = 32 := by
    rw [Set.ncard_image_of_injective _ (halfIntVec_injective 8)]
    -- Biject with `A_pos ⊕ A_neg` via `v 7 = 1` (`∑_{i<5} v_i ≡ 1 mod 4`, size `2^4 = 16`) or `v 7 = -1` (`≡ 3 mod 4`, size `16`)!
    let B := {v : Fin 8 → ℤ | (∀ i, v i = 1 ∨ v i = -1) ∧ (∑ i, v i) % 4 = 0 ∧ v 5 = v 6 ∧ v 6 + v 7 = 0}
    let B₁ := {w : Fin 5 → ℤ | (∀ i, w i = 1 ∨ w i = -1) ∧ (∑ i, w i) % 4 = 1 % 4}
    let B₂ := {w : Fin 5 → ℤ | (∀ i, w i = 1 ∨ w i = -1) ∧ (∑ i, w i) % 4 = 3 % 4}
    have hbij : B ≃ B₁ ⊕ B₂ :=
      { toFun := fun ⟨v, hpm, hv4, hv56, hv67⟩ =>
          if h7 : v 7 = 1 then
            Sum.inl ⟨fun i : Fin 5 => v ⟨i.1, by omega⟩, fun i => hpm _, by
              dsimp only
              have hsum8 : ∑ i : Fin 8, v i = (∑ i : Fin 5, v ⟨i.1, by omega⟩) + v 5 + v 6 + v 7 := by
                simp [Fin.sum_univ_eight, Fin.sum_univ_five]
              rw [hsum8, hv56, h7] at hv4; omega⟩
          else
            Sum.inr ⟨fun i : Fin 5 => v ⟨i.1, by omega⟩, fun i => hpm _, by
              dsimp only
              have h7m : v 7 = -1 := (hpm 7).resolve_left h7
              have hsum8 : ∑ i : Fin 8, v i = (∑ i : Fin 5, v ⟨i.1, by omega⟩) + v 5 + v 6 + v 7 := by
                simp [Fin.sum_univ_eight, Fin.sum_univ_five]
              rw [hsum8, hv56, h7m] at hv4; omega⟩
        invFun := fun s => match s with
          | Sum.inl ⟨w, hpm, hw⟩ =>
            ⟨fun i => if h : i.1 < 5 then w ⟨i.1, h⟩ else if i = 7 then 1 else -1,
              fun i => by dsimp only; split_ifs <;> first | exact hpm _ | simp,
              by
                have hsum8 : ∑ i : Fin 8, (if h : i.1 < 5 then w ⟨i.1, h⟩ else if i = 7 then (1 : ℤ) else -1) =
                    (∑ i : Fin 5, w i) - 1 := by
                  simp [Fin.sum_univ_eight, Fin.sum_univ_five]; ring
                rw [hsum8]; omega,
              by dsimp only; simp, by dsimp only; simp⟩
          | Sum.inr ⟨w, hpm, hw⟩ =>
            ⟨fun i => if h : i.1 < 5 then w ⟨i.1, h⟩ else if i = 7 then -1 else 1,
              fun i => by dsimp only; split_ifs <;> first | exact hpm _ | simp,
              by
                have hsum8 : ∑ i : Fin 8, (if h : i.1 < 5 then w ⟨i.1, h⟩ else if i = 7 then (-1 : ℤ) else 1) =
                    (∑ i : Fin 5, w i) + 1 := by
                  simp [Fin.sum_univ_eight, Fin.sum_univ_five]
                rw [hsum8]; omega,
              by dsimp only; simp, by dsimp only; simp⟩
        left_inv := fun ⟨v, hpm, _, hv56, hv67⟩ => by
          apply Subtype.ext; funext i
          dsimp only
          by_cases h7 : v 7 = 1
          · simp only [h7, ↓reduceDIte]; fin_cases i <;> simp <;> omega
          · have h7m : v 7 = -1 := (hpm 7).resolve_left h7
            simp only [h7, ↓reduceDIte]; fin_cases i <;> simp <;> omega
        right_inv := fun s => by
          cases s with
          | inl w =>
            rcases w with ⟨w, hpm, hw⟩
            dsimp only
            rw [dite_cond_eq_true (eq_true (by simp))]
            congr 1; apply Subtype.ext; funext i; simp [i.2]
          | inr w =>
            rcases w with ⟨w, hpm, hw⟩
            dsimp only
            rw [dite_cond_eq_false (eq_false (by simp))]
            congr 1; apply Subtype.ext; funext i; simp [i.2] }
    have hB1 : B₁.ncard = 16 := by simpa [B₁] using ncard_pm_sum_mod4 4 1 (by decide)
    have hB2 : B₂.ncard = 16 := by simpa [B₂] using ncard_pm_sum_mod4 4 3 (by decide)
    have hB1_fin : B₁.Finite := (finite_int_sq_sum_le 5 5).subset fun w (hw : w ∈ B₁) => by
      change ∑ i : Fin 5, w i ^ 2 ≤ 5
      calc ∑ i : Fin 5, w i ^ 2 = ∑ _i : Fin 5, (1 : ℤ) :=
            Finset.sum_congr rfl fun i _ => by rcases hw.1 i with h | h <;> simp [h]
        _ ≤ 5 := by decide
    have hB2_fin : B₂.Finite := (finite_int_sq_sum_le 5 5).subset fun w (hw : w ∈ B₂) => by
      change ∑ i : Fin 5, w i ^ 2 ≤ 5
      calc ∑ i : Fin 5, w i ^ 2 = ∑ _i : Fin 5, (1 : ℤ) :=
            Finset.sum_congr rfl fun i _ => by rcases hw.1 i with h | h <;> simp [h]
        _ ≤ 5 := by decide
    have : Finite B₁ := hB1_fin.to_subtype
    have : Finite B₂ := hB2_fin.to_subtype
    change B.ncard = 32
    rw [← Nat.card_coe_set_eq, Nat.card_congr hbij, Nat.card_sum,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq, hB1, hB2]
  have hS_fin : S.Finite := rootSystemE8.finite.subset fun _ h => h.1
  have hcard : rootSystemE6.Φ.ncard = 72 := by
    rw [hcard_eq, hS_union, Set.ncard_union_eq hdisj
      ((rootSystemD 5 (by omega)).finite.image _)
      (hS_fin.subset (by rw [hS_union]; exact Set.subset_union_right)), hcard_even, hcard_odd]
  have h2 := ncard_roots_eq_two_mul_posRoots rootSystemE6 rootSystemE6_isBase
  exact ⟨hcard, by omega⟩

end TypeE

/-! ## Type `F₄` (Humphreys §12.1, p. 65) -/

section TypeF4

/-- Doubled `F₄` lattice `2 · I' = {v ∈ ℤ⁴ | all v_i have the same parity}`. -/
def f4DoubledSubgroup : AddSubgroup (Fin 4 → ℤ) where
  carrier := {v : Fin 4 → ℤ | ∀ i : Fin 4, v i % 2 = v 0 % 2}
  zero_mem' := fun _ => rfl
  add_mem' := fun hv hw i => by simp only [Pi.add_apply]; have := hv i; have := hw i; omega
  neg_mem' := fun hv i => by simp only [Pi.neg_apply]; have := hv i; omega

/-- Algebraic integrality of `F₄`: for `v, w ∈ 2 · I'` with `∑ v_i^2 ∈ {4, 8}`,
`(∑ v_i^2) ∣ 2 * (∑ w_i v_i)` (so `cartanBracket (w/2) (v/2) ∈ ℤ`)! -/
lemma f4Doubled_cartan_int {v w : Fin 4 → ℤ}
    (hv : v ∈ f4DoubledSubgroup) (hw : w ∈ f4DoubledSubgroup)
    (hv_sq : ∑ i : Fin 4, v i ^ 2 = 4 ∨ ∑ i : Fin 4, v i ^ 2 = 8) :
    (∑ i : Fin 4, v i ^ 2) ∣ 2 * (∑ i : Fin 4, w i * v i) := by
  have hmod2 : ∀ a : ℤ, a % 2 = 0 ∨ a % 2 = 1 := fun a => by omega
  rcases hv_sq with h4 | h8
  · rw [h4]
    rcases hmod2 (v 0) with hv0 | hv0
    · -- `v` even: every `v i` is divisible by 2, so `2 ∣ ∑ w_i v_i` → `4 ∣ 2 ∑ w_i v_i`!
      have h2 : (2 : ℤ) ∣ ∑ i : Fin 4, w i * v i :=
        Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero ((hv i).trans hv0)) _
      rcases h2 with ⟨k, hk⟩; exact ⟨k, by linarith⟩
    · -- `v` odd (`v i ∈ {±1}`): `∑ w_i v_i ≡ ∑ w_0 (mod 2) = 4 w_0 ≡ 0 (mod 2)` → `4 ∣ 2 ∑ w_i v_i`!
      have h2 : (∑ i : Fin 4, w i * v i) % 2 = 0 := by
        have hterm : ∀ i : Fin 4, (w i * v i) % 2 = w 0 % 2 := fun i => by
          have hwi := hw i; have hvi := (hv i).trans hv0
          rw [Int.mul_emod, hwi, hvi]; omega
        simp [Fin.sum_univ_four, Int.add_emod, hterm]; omega
      obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h2
      exact ⟨k, by linarith⟩
  · rw [h8]
    -- `∑ v_i^2 = 8` forces `v` even (if `v` odd, `v_i^2 ≡ 1 mod 8`, so `∑ v_i^2 ≡ 4 mod 8`, impossible!)
    have hv0 : v 0 % 2 = 0 := by
      rcases hmod2 (v 0) with h | h
      · exact h
      · exact absurd h8 (f4_odd_sum_sq_ne_eight fun i => (hv i).trans h)
    -- Write `v i = 2 u_i` with `∑ u_i^2 = 2`, so `u = s₁ e_a + s₂ e_b`, hence `∑ w_i u_i = s₁ w_a + s₂ w_b` is EVEN!
    let u : Fin 4 → ℤ := fun i => v i / 2
    have hvu : ∀ i, v i = 2 * u i := fun i => by have := hv i; dsimp only [u]; omega
    have hu2 : ∑ i : Fin 4, u i ^ 2 = 2 := by
      have : 4 * ∑ i : Fin 4, u i ^ 2 = 8 := by
        rw [Finset.mul_sum]; convert h8 using 2 with i _; rw [hvu i]; ring
      omega
    obtain ⟨a, b, s₁, s₂, hab, hs₁, hs₂, hu_eq⟩ := int_sq_sum_eq_two_iff.mp hu2
    have hdot : ∑ i : Fin 4, w i * v i = 2 * (s₁ * w a + s₂ * w b) := by
      calc ∑ i : Fin 4, w i * v i = 2 * ∑ i : Fin 4, w i * u i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [hvu i]; ring
        _ = 2 * (s₁ * w a + s₂ * w b) := by
            congr 1; rw [hu_eq]
            simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte]
            ring
    have hev : (s₁ * w a + s₂ * w b) % 2 = 0 := by
      have hwa := hw a; have hwb := hw b
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> omega
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hev
    exact ⟨k, by rw [hdot, hk]; ring⟩

/-- **Type `F₄`** (Humphreys §12.1, p. 65):
`Φ = {α ∈ I' | (α, α) = 1 or 2}` in `ℝ⁴` (48 roots: 24 long `±(ε_i ± ε_j)` and 24 short `±ε_i, ½(±ε_0±ε_1±ε_2±ε_3)`). -/
def rootSystemF4 : HumphreysRootSystem (EuclideanSpace ℝ (Fin 4)) where
  Φ := {x : EuclideanSpace ℝ (Fin 4) |
    ∃ v ∈ f4DoubledSubgroup, x = halfIntVec v ∧ (∑ i : Fin 4, v i ^ 2 = 4 ∨ ∑ i : Fin 4, v i ^ 2 = 8)}
  finite := by
    have hsub : {x : EuclideanSpace ℝ (Fin 4) |
        ∃ v ∈ f4DoubledSubgroup, x = halfIntVec v ∧ (∑ i : Fin 4, v i ^ 2 = 4 ∨ ∑ i : Fin 4, v i ^ 2 = 8)} ⊆
        halfIntVec '' {v : Fin 4 → ℤ | ∑ i : Fin 4, v i ^ 2 ≤ 8} := by
      rintro x ⟨v, _, rfl, h | h⟩ <;> exact ⟨v, show ∑ i : Fin 4, v i ^ 2 ≤ 8 by omega, rfl⟩
    exact ((finite_int_sq_sum_le 4 8).image halfIntVec).subset hsub
  span_eq_top := by
    rw [eq_top_iff]; intro x _
    let S := {x : EuclideanSpace ℝ (Fin 4) |
      ∃ v ∈ f4DoubledSubgroup, x = halfIntVec v ∧ (∑ i : Fin 4, v i ^ 2 = 4 ∨ ∑ i : Fin 4, v i ^ 2 = 8)}
    have hstd : ∀ i : Fin 4, stdVec 4 i ∈ S := fun i =>
      ⟨fun k => if k = i then 2 else 0, fun k => by dsimp only; split_ifs <;> omega,
        by ext k; simp only [halfIntVec, PiLp.smul_apply, intLatticeVec_apply, smul_eq_mul, stdVec_apply]
           split_ifs <;> norm_num,
        Or.inl (by rw [Finset.sum_eq_single i]; · norm_num
                   · intro k _ hki; simp [hki]
                   · intro h; exact absurd (Finset.mem_univ i) h)⟩
    have hx : x = ∑ i : Fin 4, x i • stdVec 4 i := by
      ext k; simp only [euclideanSpace_sum_apply, PiLp.smul_apply, smul_eq_mul, stdVec_apply]
      rw [Finset.sum_eq_single k]; · simp
      · intro i _ hik; simp [hik.symm]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hx]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (hstd i))
  zero_notMem := by
    rintro ⟨v, _, h0, h | h⟩ <;>
    · have hv0 : v = 0 := halfIntVec_injective 4 (h0.symm.trans (by rw [halfIntVec, intLatticeVec_zero, smul_zero]))
      subst hv0; simp at h
  reduced := by
    rintro _ ⟨v, _, rfl, hv⟩ c ⟨w, _, hcw, hw⟩
    have h1 : ⟪halfIntVec v, halfIntVec v⟫ = 1 ∨ ⟪halfIntVec v, halfIntVec v⟫ = 2 := by
      rw [inner_halfIntVec_self]; rcases hv with h | h <;> rw [h] <;> norm_num
    have h2 : ⟪halfIntVec w, halfIntVec w⟫ = 1 ∨ ⟪halfIntVec w, halfIntVec w⟫ = 2 := by
      rw [inner_halfIntVec_self]; rcases hw with h | h <;> rw [h] <;> norm_num
    rw [← hcw, real_inner_smul_left, real_inner_smul_right] at h2
    -- `c ∈ ℚ` because `w i = c * v i` for some `v i ≠ 0`, so `c^2 ∈ {1, 2, 1/2}` forces `c^2 = 1`!
    have hex : ∃ i : Fin 4, v i ≠ 0 := by
      by_contra h; push Not at h
      have : ∑ i : Fin 4, v i ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by simp [h i]
      omega
    obtain ⟨i, hi⟩ := hex
    have hwi : (w i : ℝ) = c * (v i : ℝ) := by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z i) hcw.symm
      simp only [halfIntVec, PiLp.smul_apply, intLatticeVec_apply, smul_eq_mul] at this
      linarith
    have hc_eq : c = (w i : ℝ) / (v i : ℝ) := by
      have hviR : (v i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hi
      field_simp [hviR]; linarith
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · rw [h1] at h2; exact sq_eq_one_iff.mp (by nlinarith)
    · exfalso
      have hsq : c ^ 2 = 2 := by rw [h1] at h2; nlinarith
      have hpq : w i ^ 2 = 2 * v i ^ 2 := by
        have hviR : (v i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hi
        have h1' : (w i : ℝ) ^ 2 = 2 * (v i : ℝ) ^ 2 := by
          rw [hc_eq, div_pow, div_eq_iff (pow_ne_zero 2 hviR)] at hsq; exact hsq
        exact_mod_cast h1'
      exact hi (int_sq_eq_two_mul_sq_zero hpq).2
    · exfalso
      have hsq : 2 * c ^ 2 = 1 := by rw [h1] at h2; nlinarith
      have hpq : v i ^ 2 = 2 * w i ^ 2 := by
        have hviR : (v i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hi
        have h1' : (v i : ℝ) ^ 2 = 2 * (w i : ℝ) ^ 2 := by
          rw [hc_eq, div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero 2 hviR)] at hsq; linarith
        exact_mod_cast h1'
      exact hi (int_sq_eq_two_mul_sq_zero hpq).1
    · rw [h1] at h2; exact sq_eq_one_iff.mp (by nlinarith)
  reflection_mapsTo := by
    rintro _ ⟨v, hv, rfl, hv_sq⟩ _ ⟨w, hw, rfl, hw_sq⟩
    obtain ⟨k, hk⟩ := f4Doubled_cartan_int hv hw hv_sq
    have hv_ne0 : ((∑ i : Fin 4, v i ^ 2 : ℤ) : ℝ) ≠ 0 := by rcases hv_sq with h | h <;> rw [h] <;> norm_num
    have hbr : cartanBracket (halfIntVec w) (halfIntVec v) = (k : ℝ) := by
      rw [cartanBracket, inner_halfIntVec, inner_halfIntVec_self]
      have hkR : 2 * ((∑ i : Fin 4, w i * v i : ℤ) : ℝ) = ((∑ i : Fin 4, v i ^ 2 : ℤ) : ℝ) * (k : ℝ) := by
        exact_mod_cast hk
      field_simp [hv_ne0]; linarith
    have hrefl : reflection (halfIntVec v) (halfIntVec w) = halfIntVec (w - k • v) := by
      rw [reflection_apply, hbr, halfIntVec, halfIntVec, halfIntVec, intLatticeVec_sub, intLatticeVec_smul,
        smul_sub, smul_comm]
    refine ⟨w - k • v, f4DoubledSubgroup.sub_mem hw (f4DoubledSubgroup.zsmul_mem hv k), hrefl, ?_⟩
    have hnorm : ⟪halfIntVec (w - k • v), halfIntVec (w - k • v)⟫ = ⟪halfIntVec w, halfIntVec w⟫ := by
      rw [← hrefl, reflection_inner]
    rw [inner_halfIntVec_self, inner_halfIntVec_self] at hnorm
    have heq : ∑ i : Fin 4, (w - k • v) i ^ 2 = ∑ i : Fin 4, w i ^ 2 :=
      Int.cast_injective (α := ℝ) (by linarith)
    rwa [heq]
  pairing_int := by
    rintro _ ⟨v, hv, rfl, hv_sq⟩ _ ⟨w, hw, rfl, _⟩
    obtain ⟨k, hk⟩ := f4Doubled_cartan_int hv hw hv_sq
    have hv_ne0 : ((∑ i : Fin 4, v i ^ 2 : ℤ) : ℝ) ≠ 0 := by rcases hv_sq with h | h <;> rw [h] <;> norm_num
    refine ⟨k, ?_⟩
    rw [cartanBracket, inner_halfIntVec, inner_halfIntVec_self]
    have hkR : 2 * ((∑ i : Fin 4, w i * v i : ℤ) : ℝ) = ((∑ i : Fin 4, v i ^ 2 : ℤ) : ℝ) * (k : ℝ) := by
      exact_mod_cast hk
    field_simp [hv_ne0]; linarith

/-- Humphreys §12.1 (p. 65) simple roots of `F₄`: `ε₁-ε₂, ε₂-ε₃, ε₃, ½(ε₀-ε₁-ε₂-ε₃)`. -/
def simpleRootF4 (i : Fin 4) : EuclideanSpace ℝ (Fin 4) :=
  match i with
  | 0 => stdVec 4 1 - stdVec 4 2
  | 1 => stdVec 4 2 - stdVec 4 3
  | 2 => stdVec 4 3
  | 3 => halfIntVec ![1, -1, -1, -1]

def baseF4 : Set (EuclideanSpace ℝ (Fin 4)) := Set.range simpleRootF4

lemma simpleRootF4_injective : Function.Injective simpleRootF4 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    exfalso
    first
    | (have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 0) h; simp [simpleRootF4, halfIntVec] at h0 <;> linarith)
    | (have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 1) h; simp [simpleRootF4, halfIntVec] at h1 <;> linarith)
    | (have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 2) h; simp [simpleRootF4, halfIntVec] at h2 <;> linarith)
    | (have h3 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 3) h; simp [simpleRootF4, halfIntVec] at h3 <;> linarith)

lemma rootSystemF4_isBase : rootSystemF4.IsBase baseF4 := by
  have hsub : baseF4 ⊆ rootSystemF4.Φ := by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨![0, 2, -2, 0], show ∀ k : Fin 4, (![0, 2, -2, 0] : Fin 4 → ℤ) k % 2 = (![0, 2, -2, 0] : Fin 4 → ℤ) 0 % 2 by decide,
        by ext k; fin_cases k <;> simp [simpleRootF4, halfIntVec], Or.inr (by decide)⟩
    · exact ⟨![0, 0, 2, -2], show ∀ k : Fin 4, (![0, 0, 2, -2] : Fin 4 → ℤ) k % 2 = (![0, 0, 2, -2] : Fin 4 → ℤ) 0 % 2 by decide,
        by ext k; fin_cases k <;> simp [simpleRootF4, halfIntVec], Or.inr (by decide)⟩
    · exact ⟨![0, 0, 0, 2], show ∀ k : Fin 4, (![0, 0, 0, 2] : Fin 4 → ℤ) k % 2 = (![0, 0, 0, 2] : Fin 4 → ℤ) 0 % 2 by decide,
        by ext k; fin_cases k <;> simp [simpleRootF4, halfIntVec], Or.inl (by decide)⟩
    · exact ⟨![1, -1, -1, -1], show ∀ k : Fin 4, (![1, -1, -1, -1] : Fin 4 → ℤ) k % 2 = (![1, -1, -1, -1] : Fin 4 → ℤ) 0 % 2 by decide,
        rfl, Or.inl (by decide)⟩
  have hm : ∀ i : Fin 4, simpleRootF4 i ∈ AddSubmonoid.closure baseF4 := fun i =>
    AddSubmonoid.subset_closure ⟨i, rfl⟩
  have he3 : stdVec 4 3 ∈ AddSubmonoid.closure baseF4 := hm 2
  have he2 : stdVec 4 2 ∈ AddSubmonoid.closure baseF4 := by
    have : stdVec 4 2 = simpleRootF4 1 + stdVec 4 3 := by simp [simpleRootF4]
    rw [this]; exact AddSubmonoid.add_mem _ (hm 1) he3
  have he1 : stdVec 4 1 ∈ AddSubmonoid.closure baseF4 := by
    have : stdVec 4 1 = simpleRootF4 0 + stdVec 4 2 := by simp [simpleRootF4]
    rw [this]; exact AddSubmonoid.add_mem _ (hm 0) he2
  have he0m1 : stdVec 4 0 - stdVec 4 1 ∈ AddSubmonoid.closure baseF4 := by
    have : stdVec 4 0 - stdVec 4 1 = (simpleRootF4 3 + simpleRootF4 3) + (stdVec 4 2 + stdVec 4 3) := by
      ext k; fin_cases k <;> simp [simpleRootF4, halfIntVec] <;> norm_num
    rw [this]; exact AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _ (hm 3) (hm 3)) (AddSubmonoid.add_mem _ he2 he3)
  have he0 : stdVec 4 0 ∈ AddSubmonoid.closure baseF4 := by
    have : stdVec 4 0 = (stdVec 4 0 - stdVec 4 1) + stdVec 4 1 := by abel
    rw [this]; exact AddSubmonoid.add_mem _ he0m1 he1
  have he_mem : ∀ i : Fin 4, stdVec 4 i ∈ AddSubmonoid.closure baseF4 := fun i => by
    fin_cases i; exacts [he0, he1, he2, he3]
  have hsub_lt : ∀ i j : Fin 4, i < j → stdVec 4 i - stdVec 4 j ∈ AddSubmonoid.closure baseF4 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
    · exact he0m1
    · change stdVec 4 0 - stdVec 4 2 ∈ _
      have : stdVec 4 0 - stdVec 4 2 = (stdVec 4 0 - stdVec 4 1) + simpleRootF4 0 := by simp [simpleRootF4]
      rw [this]; exact AddSubmonoid.add_mem _ he0m1 (hm 0)
    · change stdVec 4 0 - stdVec 4 3 ∈ _
      have : stdVec 4 0 - stdVec 4 3 = (stdVec 4 0 - stdVec 4 1) + simpleRootF4 0 + simpleRootF4 1 := by
        simp [simpleRootF4]
      rw [this]; exact AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _ he0m1 (hm 0)) (hm 1)
    · exact hm 0
    · change stdVec 4 1 - stdVec 4 3 ∈ _
      have : stdVec 4 1 - stdVec 4 3 = simpleRootF4 0 + simpleRootF4 1 := by simp [simpleRootF4]
      rw [this]; exact AddSubmonoid.add_mem _ (hm 0) (hm 1)
    · exact hm 1
  have hcomb : ∀ β ∈ rootSystemF4.Φ,
      β ∈ AddSubmonoid.closure baseF4 ∨ -β ∈ AddSubmonoid.closure baseF4 := by
    rintro _ ⟨v, hv, rfl, h4 | h8⟩
    · rcases (by omega : v 0 % 2 = 0 ∨ v 0 % 2 = 1) with h0 | h0
      · let u : Fin 4 → ℤ := fun i => v i / 2
        have hvu : ∀ i, v i = 2 * u i := fun i => by have := hv i; dsimp only [u]; omega
        have hu1 : ∑ i : Fin 4, u i ^ 2 = 1 := by
          have : 4 * ∑ i : Fin 4, u i ^ 2 = 4 := by
            rw [Finset.mul_sum]; convert h4 using 2 with i _; rw [hvu i]; ring
          omega
        obtain ⟨i, s, hs, hu_eq⟩ := int_sq_sum_eq_one_iff.mp hu1
        have hvec : halfIntVec v = (s : ℝ) • stdVec 4 i := by
          have : halfIntVec v = intLatticeVec u := by
            ext k; simp only [halfIntVec, PiLp.smul_apply, intLatticeVec_apply, smul_eq_mul, hvu k]; push_cast; ring
          rw [this, hu_eq, intLatticeVec_single]
        rw [hvec]; rcases hs with rfl | rfl
        · left; simpa using he_mem i
        · right; simpa using he_mem i
      · have hpm : ∀ i : Fin 4, v i = 1 ∨ v i = -1 :=
          int_sq_sum_eq_n_of_odd (fun k => (hv k).trans h0) h4
        have hodd_pos : ∀ w : Fin 4 → ℤ, (∀ i, w i = 1 ∨ w i = -1) → w 0 = 1 →
            halfIntVec w ∈ AddSubmonoid.closure baseF4 := fun w hpmw hw0 => by
          have heq : halfIntVec w = simpleRootF4 3 +
              (if w 1 = 1 then stdVec 4 1 else 0) +
              (if w 2 = 1 then stdVec 4 2 else 0) +
              (if w 3 = 1 then stdVec 4 3 else 0) := by
            have hite : ∀ (p : Prop) [Decidable p] (u : EuclideanSpace ℝ (Fin 4)) (k : Fin 4),
                (if p then u else 0) k = if p then u k else 0 := fun p _ u k => by split_ifs <;> simp
            ext k
            simp only [PiLp.add_apply, hite, simpleRootF4, halfIntVec, PiLp.smul_apply, intLatticeVec_apply, smul_eq_mul]
            fin_cases k
            · simp [hw0]
            · rcases hpmw 1 with h | h <;> simp [h] <;> norm_num
            · rcases hpmw 2 with h | h <;> simp [h] <;> norm_num
            · rcases hpmw 3 with h | h <;> simp [h] <;> norm_num
          rw [heq]
          refine AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _ (hm 3) ?_) ?_) ?_
          · split_ifs; exact he1; exact AddSubmonoid.zero_mem _
          · split_ifs; exact he2; exact AddSubmonoid.zero_mem _
          · split_ifs; exact he3; exact AddSubmonoid.zero_mem _
        rcases hpm 0 with hv0 | hv0
        · exact Or.inl (hodd_pos v hpm hv0)
        · right
          have : -halfIntVec v = halfIntVec (-v) := by rw [halfIntVec, halfIntVec, intLatticeVec_neg, smul_neg]
          rw [this]
          exact hodd_pos (-v) (fun i => by simp only [Pi.neg_apply]; rcases hpm i with h | h <;> simp [h]) (by simp [hv0])
    · -- `∑ v_i^2 = 8`: `v` is even, `u = v / 2` has `∑ u_i^2 = 2`, so `±(ε_i ± ε_j)`:
      have hv0 : v 0 % 2 = 0 := by
        rcases (by omega : v 0 % 2 = 0 ∨ v 0 % 2 = 1) with h | h
        · exact h
        · exact absurd h8 (f4_odd_sum_sq_ne_eight fun i => (hv i).trans h)
      let u : Fin 4 → ℤ := fun i => v i / 2
      have hvu : ∀ i, v i = 2 * u i := fun i => by have := hv i; dsimp only [u]; omega
      have hu2 : ∑ i : Fin 4, u i ^ 2 = 2 := by
        have : 4 * ∑ i : Fin 4, u i ^ 2 = 8 := by
          rw [Finset.mul_sum]; convert h8 using 2 with i _; rw [hvu i]; ring
        omega
      obtain ⟨i, j, s₁, s₂, hij, hs₁, hs₂, hu_eq⟩ := int_sq_sum_eq_two_iff.mp hu2
      have hvec : halfIntVec v = (s₁ : ℝ) • stdVec 4 i + (s₂ : ℝ) • stdVec 4 j := by
        have : halfIntVec v = intLatticeVec u := by
          ext k; simp only [halfIntVec, PiLp.smul_apply, intLatticeVec_apply, smul_eq_mul, hvu k]; push_cast; ring
        rw [this, hu_eq, intLatticeVec_pair]
      rw [hvec]
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
      · left; simpa using AddSubmonoid.add_mem _ (he_mem i) (he_mem j)
      · rcases lt_or_gt_of_ne hij with h | h
        · left; simpa [sub_eq_add_neg] using hsub_lt i j h
        · right
          have heq : -(((1 : ℤ) : ℝ) • stdVec 4 i + ((-1 : ℤ) : ℝ) • stdVec 4 j) = stdVec 4 j - stdVec 4 i := by
            simp; abel
          rw [heq]; exact hsub_lt j i h
      · rcases lt_or_gt_of_ne hij with h | h
        · right
          have heq : -(((-1 : ℤ) : ℝ) • stdVec 4 i + ((1 : ℤ) : ℝ) • stdVec 4 j) = stdVec 4 i - stdVec 4 j := by
            simp; abel
          rw [heq]; exact hsub_lt i j h
        · left
          have heq : ((-1 : ℤ) : ℝ) • stdVec 4 i + ((1 : ℤ) : ℝ) • stdVec 4 j = stdVec 4 j - stdVec 4 i := by
            simp; abel
          rw [heq]; exact hsub_lt j i h
      · right
        have heq : -(((-1 : ℤ) : ℝ) • stdVec 4 i + ((-1 : ℤ) : ℝ) • stdVec 4 j) = stdVec 4 i + stdVec 4 j := by
          simp; abel
        rw [heq]; exact AddSubmonoid.add_mem _ (he_mem i) (he_mem j)
  have hspan : Submodule.span ℝ baseF4 = ⊤ := by
    rw [eq_top_iff, ← rootSystemF4.span_eq_top, Submodule.span_le]
    intro β hβ
    have hle : AddSubmonoid.closure baseF4 ≤ (Submodule.span ℝ baseF4).toAddSubmonoid :=
      AddSubmonoid.closure_le.mpr Submodule.subset_span
    rcases hcomb β hβ with h | h
    · exact hle h
    · simpa using (Submodule.span ℝ baseF4).neg_mem (hle h)
  have hli : LinearIndepOn ℝ (fun x : EuclideanSpace ℝ (Fin 4) => x) baseF4 := by
    have htop : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 4))) ≤ Submodule.span ℝ (Set.range simpleRootF4) := by
      rw [← baseF4, hspan]
    have hcard : Fintype.card (Fin 4) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
      rw [finrank_euclideanSpace_fin, Fintype.card_fin]
    have hli_f : LinearIndependent ℝ simpleRootF4 :=
      linearIndependent_of_top_le_span_of_card_eq_finrank htop hcard
    rw [baseF4]
    exact (linearIndepOn_id_range_iff simpleRootF4_injective).mpr hli_f
  exact ⟨hsub, hli, hspan, hcomb⟩

def baseF4Ord : Fin 4 ≃ baseF4 :=
  Equiv.ofBijective (fun i => ⟨simpleRootF4 i, ⟨i, rfl⟩⟩)
    ⟨fun i j h => simpleRootF4_injective (congrArg Subtype.val h),
     fun ⟨_, i, hi⟩ => ⟨i, Subtype.ext hi⟩⟩

lemma rootSystemF4_orderedCartanMatrix :
    rootSystemF4.orderedCartanMatrix rootSystemF4_isBase baseF4Ord =
      TauCeti.DynkinType.F4.cartanMatrix := by
  ext i j
  apply Int.cast_injective (α := ℝ)
  rw [rootSystemF4.orderedCartanMatrix_cast]
  change cartanBracket (simpleRootF4 i) (simpleRootF4 j) = ((TauCeti.DynkinType.F4.cartanMatrix i j : ℤ) : ℝ)
  have hvec : ∀ k : Fin 4, simpleRootF4 k = match k with
      | 0 => halfIntVec ![0, 2, -2, 0]
      | 1 => halfIntVec ![0, 0, 2, -2]
      | 2 => halfIntVec ![0, 0, 0, 2]
      | 3 => halfIntVec ![1, -1, -1, -1] := fun k => by
    fin_cases k <;> (ext m; fin_cases m <;> simp [simpleRootF4, halfIntVec] <;> norm_num)
  rw [hvec i, hvec j, cartanBracket]
  fin_cases i <;> fin_cases j <;>
    (simp only [inner_halfIntVec, Fin.sum_univ_four, TauCeti.DynkinType.cartanMatrix_F4,
      CartanMatrix.F₄, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; norm_num)

lemma rootSystemF4_isIrreducible : rootSystemF4.IsIrreducible := by
  refine isIrreducible_of_cartanMatrix_connected rootSystemF4 rootSystemF4_isBase (by omega) baseF4Ord ?_
  have hadj : ∀ i j : Fin 4, i ≠ j → TauCeti.DynkinType.F4.cartanMatrix i j ≠ 0 →
      (rootSystemF4.coxeterGraph rootSystemF4_isBase).Adj (baseF4Ord i) (baseF4Ord j) :=
    fun i j hij h => adj_of_orderedCartanMatrix_ne_zero rootSystemF4 rootSystemF4_isBase baseF4Ord hij
      (by rw [rootSystemF4_orderedCartanMatrix]; exact h)
  have e01 := (hadj 0 1 (by decide) (by decide)).reachable
  have e12 := (hadj 1 2 (by decide) (by decide)).reachable
  have e23 := (hadj 2 3 (by decide) (by decide)).reachable
  intro i; fin_cases i
  · exact SimpleGraph.Reachable.refl _
  · exact e01
  · exact e01.trans e12
  · exact (e01.trans e12).trans e23

theorem rootSystemF4_dynkinType :
    rootSystemF4.dynkinType rootSystemF4_isIrreducible = .F4 :=
  (rootSystemF4.dynkinType_eq_iff rootSystemF4_isIrreducible rootSystemF4_isBase
    (show TauCeti.DynkinType.F4.Valid from trivial)).mpr
    ⟨baseF4Ord, rootSystemF4_orderedCartanMatrix⟩

theorem rootSystemF4_ncard :
    rootSystemF4.Φ.ncard = 48 ∧ (rootSystemF4.posRoots baseF4).ncard = 24 ∧
    ({α ∈ rootSystemF4.Φ | ⟪α, α⟫ = 2}).ncard = 24 := by
  let S_B4 : Set (EuclideanSpace ℝ (Fin 4)) := (rootSystemB 4).Φ
  let S_half : Set (EuclideanSpace ℝ (Fin 4)) :=
    halfIntVec '' {v : Fin 4 → ℤ | ∀ i : Fin 4, v i = 1 ∨ v i = -1}
  have hunion : rootSystemF4.Φ = S_B4 ∪ S_half := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl, h4 | h8⟩
      · rcases (by omega : v 0 % 2 = 0 ∨ v 0 % 2 = 1) with h0 | h0
        · left
          let u : Fin 4 → ℤ := fun i => v i / 2
          have hvu : ∀ i, v i = 2 * u i := fun i => by have := hv i; dsimp only [u]; omega
          have hx : halfIntVec v = intLatticeVec u := by
            ext k; simp only [halfIntVec, PiLp.smul_apply, intLatticeVec_apply, smul_eq_mul, hvu k]; push_cast; ring
          exact ⟨⟨u, hx⟩, Or.inl (by rw [inner_halfIntVec_self, h4]; norm_num)⟩
        · right
          exact ⟨v, int_sq_sum_eq_n_of_odd (fun k => (hv k).trans h0) h4, rfl⟩
      · left
        have hv0 : v 0 % 2 = 0 := by
          rcases (by omega : v 0 % 2 = 0 ∨ v 0 % 2 = 1) with h | h
          · exact h
          · exact absurd h8 (f4_odd_sum_sq_ne_eight fun i => (hv i).trans h)
        let u : Fin 4 → ℤ := fun i => v i / 2
        have hvu : ∀ i, v i = 2 * u i := fun i => by have := hv i; dsimp only [u]; omega
        have hx : halfIntVec v = intLatticeVec u := by
          ext k; simp only [halfIntVec, PiLp.smul_apply, intLatticeVec_apply, smul_eq_mul, hvu k]; push_cast; ring
        exact ⟨⟨u, hx⟩, Or.inr (by rw [inner_halfIntVec_self, h8]; norm_num)⟩
    · rintro (⟨⟨u, rfl⟩, h1 | h2⟩ | ⟨v, hpm, rfl⟩)
      · refine ⟨fun i => 2 * u i, fun i => by dsimp only; omega,
          by ext k; simp only [halfIntVec, PiLp.smul_apply, intLatticeVec_apply, smul_eq_mul]; push_cast; ring,
          Or.inl ?_⟩
        have hu1 : ∑ i : Fin 4, u i ^ 2 = 1 := by rw [inner_intLatticeVec_self] at h1; exact_mod_cast h1
        calc ∑ i : Fin 4, (2 * u i) ^ 2 = 4 * ∑ i : Fin 4, u i ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ = 4 := by rw [hu1]; norm_num
      · refine ⟨fun i => 2 * u i, fun i => by dsimp only; omega,
          by ext k; simp only [halfIntVec, PiLp.smul_apply, intLatticeVec_apply, smul_eq_mul]; push_cast; ring,
          Or.inr ?_⟩
        have hu2 : ∑ i : Fin 4, u i ^ 2 = 2 := by rw [inner_intLatticeVec_self] at h2; exact_mod_cast h2
        calc ∑ i : Fin 4, (2 * u i) ^ 2 = 4 * ∑ i : Fin 4, u i ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ = 8 := by rw [hu2]; norm_num
      · refine ⟨v, fun i => by rcases hpm i with h | h <;> rcases hpm 0 with h0 | h0 <;> simp [h, h0], rfl,
          Or.inl ?_⟩
        calc ∑ i : Fin 4, v i ^ 2 = ∑ _i : Fin 4, (1 : ℤ) :=
              Finset.sum_congr rfl fun i _ => by rcases hpm i with h | h <;> simp [h]
          _ = 4 := by decide
  have hdisj : Disjoint S_B4 S_half := Set.disjoint_left.mpr fun x h1 h2 => by
    rcases h1 with ⟨⟨u, rfl⟩, _⟩
    rcases h2 with ⟨v, hpm, hv⟩
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 0) hv
    simp only [halfIntVec, PiLp.smul_apply, intLatticeVec_apply, smul_eq_mul] at h0
    have : v 0 = 2 * u 0 := Int.cast_injective (α := ℝ) (by push_cast; linarith)
    rcases hpm 0 with h | h <;> omega
  have hcard_B4 : S_B4.ncard = 32 := by
    rw [ncard_roots_eq_two_mul_posRoots (rootSystemB 4) (rootSystemB_isBase 4), rootSystemB_posRoots_ncard]
    norm_num
  have hcard_half : S_half.ncard = 16 := by
    rw [Set.ncard_image_of_injective _ (halfIntVec_injective 4)]
    let T := {v : Fin 4 → ℤ | ∀ i : Fin 4, v i = 1 ∨ v i = -1}
    have hbij : T ≃ (Fin 4 → Bool) :=
      { toFun := fun v i => decide (v.1 i = 1)
        invFun := fun f => ⟨fun i => if f i then 1 else -1, fun i => by cases f i <;> simp⟩
        left_inv := fun ⟨v, hv⟩ => Subtype.ext (funext fun i => by rcases hv i with h | h <;> simp [h])
        right_inv := fun f => funext fun i => by cases h : f i <;> simp [h] }
    change T.ncard = 16
    rw [← Nat.card_coe_set_eq, Nat.card_congr hbij,
      Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  have hcard : rootSystemF4.Φ.ncard = 48 := by
    rw [hunion, Set.ncard_union_eq hdisj (rootSystemB 4).finite
      (rootSystemF4.finite.subset (by rw [hunion]; exact Set.subset_union_right)),
      hcard_B4, hcard_half]
  have h2 := ncard_roots_eq_two_mul_posRoots rootSystemF4 rootSystemF4_isBase
  have hlong_eq : {α ∈ rootSystemF4.Φ | ⟪α, α⟫ = 2} = (rootSystemD 4 (by omega)).Φ := by
    ext x
    constructor
    · rintro ⟨hx, hnorm⟩
      rw [hunion] at hx
      rcases hx with ⟨⟨u, rfl⟩, _⟩ | ⟨v, hpm, rfl⟩
      · exact ⟨⟨u, rfl⟩, hnorm⟩
      · exfalso
        have h1 : ⟪halfIntVec v, halfIntVec v⟫ = 1 := by
          rw [inner_halfIntVec_self]
          have : ∑ i : Fin 4, v i ^ 2 = 4 := by
            calc ∑ i : Fin 4, v i ^ 2 = ∑ _i : Fin 4, (1 : ℤ) :=
                  Finset.sum_congr rfl fun i _ => by rcases hpm i with h | h <;> simp [h]
              _ = 4 := by decide
          rw [this]; norm_num
        linarith
    · rintro ⟨⟨u, rfl⟩, hnorm⟩
      refine ⟨?_, hnorm⟩
      rw [hunion]; left; exact ⟨⟨u, rfl⟩, Or.inr hnorm⟩
  have hlong_card : ({α ∈ rootSystemF4.Φ | ⟪α, α⟫ = 2}).ncard = 24 := by
    rw [hlong_eq, ncard_roots_eq_two_mul_posRoots (rootSystemD 4 (by omega)) (rootSystemD_isBase 4 (by omega)),
      rootSystemD_posRoots_ncard]; norm_num
  exact ⟨hcard, by omega, hlong_card⟩

end TypeF4

/-! ## Type `G₂` (Humphreys §12.1, p. 65, in `ℝ³ ⊥ (ε₁ + ε₂ + ε₃)` and in `ℝ²`) -/

section TypeG2

/-- The 12 integer coordinate triples of `G₂` in `subspaceA 2 = (ε₀ + ε₁ + ε₂)ᗮ ⊂ ℝ³` (p. 65). -/
def g2R3Coords : Finset (Fin 3 → ℤ) :=
  {![1, -1, 0], ![-1, 1, 0], ![0, 1, -1], ![0, -1, 1], ![1, 0, -1], ![-1, 0, 1],
   ![2, -1, -1], ![-2, 1, 1], ![-1, 2, -1], ![1, -2, 1], ![-1, -1, 2], ![1, 1, -2]}

lemma g2R3Coords_sum_zero : ∀ v ∈ g2R3Coords, ∑ i : Fin 3, v i = 0 := by decide

/-- Embed `v ∈ g2R3Coords` into `subspaceA 2`. -/
def g2R3Vec (v : Fin 3 → ℤ) (hv : ∑ i : Fin 3, v i = 0) : subspaceA 2 :=
  ⟨intLatticeVec v, (mem_subspaceA_iff _).mpr (by
    change ∑ i : Fin 3, (v i : ℝ) = 0; exact_mod_cast hv)⟩

/-- **Type `G₂` in `ℝ³ ⊥ (ε₁ + ε₂ + ε₃)`** (Humphreys §12.1, p. 65):
`Φ = {α ∈ I ∩ E | (α, α) = 2 or 6}` with base `ε₀ - ε₁, -2ε₀ + ε₁ + ε₂`. -/
def rootSystemG2_R3 : HumphreysRootSystem (subspaceA 2) where
  Φ := {x : subspaceA 2 | (∃ v : Fin 3 → ℤ, x.1 = intLatticeVec v) ∧ (⟪x, x⟫ = 2 ∨ ⟪x, x⟫ = 6)}
  finite := by
    have hsub : {x : subspaceA 2 | (∃ v : Fin 3 → ℤ, x.1 = intLatticeVec v) ∧ (⟪x, x⟫ = 2 ∨ ⟪x, x⟫ = 6)} ⊆
        Subtype.val ⁻¹' (intLatticeVec '' {v : Fin 3 → ℤ | ∑ i : Fin 3, v i ^ 2 ≤ 6}) := by
      rintro x ⟨⟨v, hv⟩, h2 | h6⟩
      · refine ⟨v, ?_, hv.symm⟩
        have : ⟪intLatticeVec v, intLatticeVec v⟫ = 2 := by rw [← hv]; exact h2
        rw [inner_intLatticeVec_self] at this
        have : ∑ i : Fin 3, v i ^ 2 = 2 := by exact_mod_cast this
        show ∑ i : Fin 3, v i ^ 2 ≤ 6; omega
      · refine ⟨v, ?_, hv.symm⟩
        have : ⟪intLatticeVec v, intLatticeVec v⟫ = 6 := by rw [← hv]; exact h6
        rw [inner_intLatticeVec_self] at this
        have : ∑ i : Fin 3, v i ^ 2 = 6 := by exact_mod_cast this
        show ∑ i : Fin 3, v i ^ 2 ≤ 6; omega
    exact ((finite_int_sq_sum_le 3 6).image intLatticeVec |>.preimage Subtype.val_injective.injOn).subset hsub
  span_eq_top := by
    rw [eq_top_iff]; intro x _
    let S := {x : subspaceA 2 | (∃ v : Fin 3 → ℤ, x.1 = intLatticeVec v) ∧ (⟪x, x⟫ = 2 ∨ ⟪x, x⟫ = 6)}
    have h1 : rootVecA 2 0 1 ∈ S := ⟨⟨![1, -1, 0], by ext k; fin_cases k <;> simp [rootVecA]⟩,
      Or.inl (inner_rootVecA_self (by decide))⟩
    have h2 : rootVecA 2 1 2 ∈ S := ⟨⟨![0, 1, -1], by ext k; fin_cases k <;> simp [rootVecA]⟩,
      Or.inl (inner_rootVecA_self (by decide))⟩
    have hsum0 : x.1 0 + x.1 1 + x.1 2 = 0 := by
      simpa [Fin.sum_univ_three] using (mem_subspaceA_iff x.1).mp x.2
    have hx : x = x.1 0 • rootVecA 2 0 1 + (x.1 0 + x.1 1) • rootVecA 2 1 2 := by
      apply Subtype.ext; ext k; fin_cases k <;> simp [rootVecA] <;> linarith
    rw [hx]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span h1))
      (Submodule.smul_mem _ _ (Submodule.subset_span h2))
  zero_notMem := by rintro ⟨_, h⟩; simp at h
  reduced := by
    rintro x ⟨⟨v, hv⟩, hx⟩ c ⟨⟨w, hw⟩, hcx⟩
    have hsq : ⟪c • x, c • x⟫ = c ^ 2 * ⟪x, x⟫ := by
      change ⟪(c • x).1, (c • x).1⟫ = c ^ 2 * ⟪x.1, x.1⟫
      rw [SetLike.val_smul, real_inner_smul_left, real_inner_smul_right]; ring
    rw [hsq] at hcx
    -- `c ∈ ℚ` and `c^2 ∈ {1, 3, 1/3}` forces `c^2 = 1` (since `√3` is irrational)!
    have hex : ∃ i : Fin 3, v i ≠ 0 := by
      by_contra h; push Not at h
      have : x = 0 := Subtype.ext (by rw [hv]; ext i; simp [h i])
      rw [this, inner_zero_left] at hx; norm_num at hx
    obtain ⟨i, hi⟩ := hex
    have hwi : (w i : ℝ) = c * (v i : ℝ) := by
      have := congrArg (fun z : subspaceA 2 => z.1 i) (show (c • x : subspaceA 2) = ⟨intLatticeVec w, hw ▸ (c • x).2⟩ from Subtype.ext hw)
      simpa [hv] using this.symm
    have hc_eq : c = (w i : ℝ) / (v i : ℝ) := by
      have hviR : (v i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hi
      field_simp [hviR]; linarith
    rcases hx with h1 | h1 <;> rcases hcx with h2 | h2
    · rw [h1] at h2; exact sq_eq_one_iff.mp (by nlinarith)
    · exfalso
      have h3 : c ^ 2 = 3 := by rw [h1] at h2; nlinarith
      have hpq : w i ^ 2 = 3 * v i ^ 2 := by
        have hviR : (v i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hi
        have h1' : (w i : ℝ) ^ 2 = 3 * (v i : ℝ) ^ 2 := by
          rw [hc_eq, div_pow, div_eq_iff (pow_ne_zero 2 hviR)] at h3; exact h3
        exact_mod_cast h1'
      exact hi (int_sq_eq_three_mul_sq_zero hpq).2
    · exfalso
      have h3 : 3 * c ^ 2 = 1 := by rw [h1] at h2; nlinarith
      have hpq : v i ^ 2 = 3 * w i ^ 2 := by
        have hviR : (v i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hi
        have h1' : (v i : ℝ) ^ 2 = 3 * (w i : ℝ) ^ 2 := by
          rw [hc_eq, div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero 2 hviR)] at h3; linarith
        exact_mod_cast h1'
      exact hi (int_sq_eq_three_mul_sq_zero hpq).1
    · rw [h1] at h2; exact sq_eq_one_iff.mp (by nlinarith)
  reflection_mapsTo := by
    rintro x ⟨⟨v, hv⟩, hx⟩ y ⟨⟨w, hw⟩, hy⟩
    -- Prove `cartanBracket y x ∈ ℤ` (for `⟪x, x⟫ = 6`, `v 0 + v 1 + v 2 = 0` and `∑ v_i^2 = 6` implies `v_0 ≡ v_1 ≡ v_2 mod 3` so `3 ∣ ∑ w_i v_i`!)
    have hdot_int : ∃ k : ℤ, cartanBracket y x = k := by
      have hdot : ⟪y, x⟫ = ((∑ i : Fin 3, w i * v i : ℤ) : ℝ) := by
        change ⟪y.1, x.1⟫ = _; rw [hw, hv, inner_intLatticeVec]
      rcases hx with h2 | h6
      · exact ⟨∑ i : Fin 3, w i * v i, by rw [cartanBracket, h2, hdot]; ring⟩
      · -- `v 0 + v 1 + v 2 = 0` and `v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 6` forces `v i % 3 = v 0 % 3`!
        have hvsum : v 0 + v 1 + v 2 = 0 := by
          have : ∑ i : Fin 3, (v i : ℝ) = 0 := by simpa [hv] using (mem_subspaceA_iff x.1).mp x.2
          have : ∑ i : Fin 3, v i = 0 := by exact_mod_cast this
          simpa [Fin.sum_univ_three] using this
        have hvsq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 6 := by
          have : ⟪intLatticeVec v, intLatticeVec v⟫ = 6 := by rw [← hv]; exact h6
          rw [inner_intLatticeVec_self] at this
          have : ∑ i : Fin 3, v i ^ 2 = 6 := by exact_mod_cast this
          simpa [Fin.sum_univ_three] using this
        have hwsum : w 0 + w 1 + w 2 = 0 := by
          have : ∑ i : Fin 3, (w i : ℝ) = 0 := by simpa [hw] using (mem_subspaceA_iff y.1).mp y.2
          have : ∑ i : Fin 3, w i = 0 := by exact_mod_cast this
          simpa [Fin.sum_univ_three] using this
        have h3dvd : (3 : ℤ) ∣ (w 0 * v 0 + w 1 * v 1 + w 2 * v 2) := by
          -- Every `v i` satisfies `v i ^ 2 ≤ 6`, so `v i ∈ {-2, -1, 0, 1, 2}`!
          have h0lo : -2 ≤ v 0 := by nlinarith
          have h0hi : v 0 ≤ 2 := by nlinarith
          have h1lo : -2 ≤ v 1 := by nlinarith
          have h1hi : v 1 ≤ 2 := by nlinarith
          have h2lo : -2 ≤ v 2 := by nlinarith
          have h2hi : v 2 ≤ 2 := by nlinarith
          have hmod3 : v 1 % 3 = v 0 % 3 ∧ v 2 % 3 = v 0 % 3 := by
            interval_cases (v 0) <;> interval_cases (v 1) <;> interval_cases (v 2) <;> omega
          have hcalc : w 0 * v 0 + w 1 * v 1 + w 2 * v 2 =
              (w 0 + w 1 + w 2) * v 0 + w 1 * (v 1 - v 0) + w 2 * (v 2 - v 0) := by ring
          rw [hcalc, hwsum, zero_mul, zero_add]
          exact dvd_add (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero (by omega)) _)
            (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero (by omega)) _)
        obtain ⟨k, hk⟩ := h3dvd
        refine ⟨k, ?_⟩
        rw [cartanBracket, h6, hdot, Fin.sum_univ_three, hk]; push_cast; ring
    obtain ⟨k, hk⟩ := hdot_int
    refine ⟨⟨w - k • v, ?_⟩, by rw [reflection_inner]; exact hy⟩
    change (reflection x y).1 = _
    rw [reflection_apply, hk, Submodule.coe_sub, SetLike.val_smul, hw, hv, intLatticeVec_sub, intLatticeVec_smul]
  pairing_int := by
    rintro x ⟨⟨v, hv⟩, hx⟩ y ⟨⟨w, hw⟩, _⟩
    have hdot : ⟪y, x⟫ = ((∑ i : Fin 3, w i * v i : ℤ) : ℝ) := by
      change ⟪y.1, x.1⟫ = _; rw [hw, hv, inner_intLatticeVec]
    rcases hx with h2 | h6
    · exact ⟨∑ i : Fin 3, w i * v i, by rw [cartanBracket, h2, hdot]; ring⟩
    · have hvsum : v 0 + v 1 + v 2 = 0 := by
        have : ∑ i : Fin 3, (v i : ℝ) = 0 := by simpa [hv] using (mem_subspaceA_iff x.1).mp x.2
        have : ∑ i : Fin 3, v i = 0 := by exact_mod_cast this
        simpa [Fin.sum_univ_three] using this
      have hvsq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 6 := by
        have : ⟪intLatticeVec v, intLatticeVec v⟫ = 6 := by rw [← hv]; exact h6
        rw [inner_intLatticeVec_self] at this
        have : ∑ i : Fin 3, v i ^ 2 = 6 := by exact_mod_cast this
        simpa [Fin.sum_univ_three] using this
      have hwsum : w 0 + w 1 + w 2 = 0 := by
        have : ∑ i : Fin 3, (w i : ℝ) = 0 := by simpa [hw] using (mem_subspaceA_iff y.1).mp y.2
        have : ∑ i : Fin 3, w i = 0 := by exact_mod_cast this
        simpa [Fin.sum_univ_three] using this
      have h3dvd : (3 : ℤ) ∣ (w 0 * v 0 + w 1 * v 1 + w 2 * v 2) := by
        have h0lo : -2 ≤ v 0 := by nlinarith
        have h0hi : v 0 ≤ 2 := by nlinarith
        have h1lo : -2 ≤ v 1 := by nlinarith
        have h1hi : v 1 ≤ 2 := by nlinarith
        have h2lo : -2 ≤ v 2 := by nlinarith
        have h2hi : v 2 ≤ 2 := by nlinarith
        have hmod3 : v 1 % 3 = v 0 % 3 ∧ v 2 % 3 = v 0 % 3 := by
          interval_cases (v 0) <;> interval_cases (v 1) <;> interval_cases (v 2) <;> omega
        have hcalc : w 0 * v 0 + w 1 * v 1 + w 2 * v 2 =
            (w 0 + w 1 + w 2) * v 0 + w 1 * (v 1 - v 0) + w 2 * (v 2 - v 0) := by ring
        rw [hcalc, hwsum, zero_mul, zero_add]
        exact dvd_add (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero (by omega)) _)
          (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero (by omega)) _)
      obtain ⟨k, hk⟩ := h3dvd
      refine ⟨k, ?_⟩
      rw [cartanBracket, h6, hdot, Fin.sum_univ_three, hk]; push_cast; ring

/-- The `G₂` simple roots in `ℝ³ ⊥ (ε₀ + ε₁ + ε₂)` (Humphreys §12.1, p. 65):
`α₁ = ε₀ - ε₁`, `α₂ = -2ε₀ + ε₁ + ε₂`. -/
def simpleRootG2_R3 (i : Fin 2) : subspaceA 2 :=
  match i with
  | 0 => g2R3Vec ![1, -1, 0] (by decide)
  | 1 => g2R3Vec ![-2, 1, 1] (by decide)

def baseG2_R3 : Set (subspaceA 2) := Set.range simpleRootG2_R3

lemma simpleRootG2_R3_injective : Function.Injective simpleRootG2_R3 := by
  intro i j h; fin_cases i <;> fin_cases j <;> try rfl
  all_goals (exfalso; have := congrArg (fun z : subspaceA 2 => z.1 0) h; simp [simpleRootG2_R3, g2R3Vec] at this; norm_num at this)

lemma rootSystemG2_R3_isBase : rootSystemG2_R3.IsBase baseG2_R3 := by
  have hsub : baseG2_R3 ⊆ rootSystemG2_R3.Φ := by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨⟨![1, -1, 0], rfl⟩, Or.inl (by change ⟪intLatticeVec _, intLatticeVec _⟫ = 2; rw [inner_intLatticeVec_self]; simp [Fin.sum_univ_three])⟩
    · exact ⟨⟨![-2, 1, 1], rfl⟩, Or.inr (by change ⟪intLatticeVec _, intLatticeVec _⟫ = 6; rw [inner_intLatticeVec_self]; simp [Fin.sum_univ_three])⟩
  have hm0 : simpleRootG2_R3 0 ∈ AddSubmonoid.closure baseG2_R3 := AddSubmonoid.subset_closure ⟨0, rfl⟩
  have hm1 : simpleRootG2_R3 1 ∈ AddSubmonoid.closure baseG2_R3 := AddSubmonoid.subset_closure ⟨1, rfl⟩
  have hcomb : ∀ β ∈ rootSystemG2_R3.Φ,
      β ∈ AddSubmonoid.closure baseG2_R3 ∨ -β ∈ AddSubmonoid.closure baseG2_R3 := by
    rintro x ⟨⟨v, hv⟩, h2 | h6⟩
    · have hvsum : v 0 + v 1 + v 2 = 0 := by
        have : ∑ i : Fin 3, (v i : ℝ) = 0 := by simpa [hv] using (mem_subspaceA_iff x.1).mp x.2
        have : ∑ i : Fin 3, v i = 0 := by exact_mod_cast this
        simpa [Fin.sum_univ_three] using this
      have hvsq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 2 := by
        have : ⟪intLatticeVec v, intLatticeVec v⟫ = 2 := by rw [← hv]; exact h2
        rw [inner_intLatticeVec_self] at this
        have : ∑ i : Fin 3, v i ^ 2 = 2 := by exact_mod_cast this
        simpa [Fin.sum_univ_three] using this
      have h0lo : -1 ≤ v 0 := by nlinarith
      have h0hi : v 0 ≤ 1 := by nlinarith
      have h1lo : -1 ≤ v 1 := by nlinarith
      have h1hi : v 1 ≤ 1 := by nlinarith
      have h2lo : -1 ≤ v 2 := by nlinarith
      have h2hi : v 2 ≤ 1 := by nlinarith
      interval_cases hv0 : (v 0) <;> interval_cases hv1 : (v 1) <;> interval_cases hv2 : (v 2) <;> try omega
      -- Only 6 solutions remain: `±(1,-1,0), ±(0,1,-1), ±(1,0,-1)`!
      · -- `(-1, 0, 1) = α₀ + α₁`
        left
        have : x = simpleRootG2_R3 0 + simpleRootG2_R3 1 := by
          apply Subtype.ext; ext k; rw [hv]; fin_cases k <;> simp [simpleRootG2_R3, g2R3Vec, hv0, hv1, hv2] <;> norm_num
        rw [this]; exact AddSubmonoid.add_mem _ hm0 hm1
      · -- `(-1, 1, 0) = -α₀`
        right
        have : -x = simpleRootG2_R3 0 := by
          apply Subtype.ext; ext k; simp only [NegMemClass.coe_neg, PiLp.neg_apply, hv]
          fin_cases k <;> simp [simpleRootG2_R3, g2R3Vec, hv0, hv1, hv2]
        rw [this]; exact hm0
      · -- `(0, -1, 1) = 2α₀ + α₁`
        left
        have : x = (simpleRootG2_R3 0 + simpleRootG2_R3 0) + simpleRootG2_R3 1 := by
          apply Subtype.ext; ext k; rw [hv]; fin_cases k <;> simp [simpleRootG2_R3, g2R3Vec, hv0, hv1, hv2] <;> norm_num
        rw [this]; exact AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _ hm0 hm0) hm1
      · -- `(0, 1, -1) = -(2α₀ + α₁)`
        right
        have : -x = (simpleRootG2_R3 0 + simpleRootG2_R3 0) + simpleRootG2_R3 1 := by
          apply Subtype.ext; ext k; simp only [NegMemClass.coe_neg, PiLp.neg_apply, hv]
          fin_cases k <;> simp [simpleRootG2_R3, g2R3Vec, hv0, hv1, hv2] <;> norm_num
        rw [this]; exact AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _ hm0 hm0) hm1
      · -- `(1, -1, 0) = α₀`
        left
        have : x = simpleRootG2_R3 0 := by
          apply Subtype.ext; ext k; rw [hv]; fin_cases k <;> simp [simpleRootG2_R3, g2R3Vec, hv0, hv1, hv2]
        rw [this]; exact hm0
      · -- `(1, 0, -1) = -(α₀ + α₁)`
        right
        have : -x = simpleRootG2_R3 0 + simpleRootG2_R3 1 := by
          apply Subtype.ext; ext k; simp only [NegMemClass.coe_neg, PiLp.neg_apply, hv]
          fin_cases k <;> simp [simpleRootG2_R3, g2R3Vec, hv0, hv1, hv2] <;> norm_num
        rw [this]; exact AddSubmonoid.add_mem _ hm0 hm1
    · have hvsum : v 0 + v 1 + v 2 = 0 := by
        have : ∑ i : Fin 3, (v i : ℝ) = 0 := by simpa [hv] using (mem_subspaceA_iff x.1).mp x.2
        have : ∑ i : Fin 3, v i = 0 := by exact_mod_cast this
        simpa [Fin.sum_univ_three] using this
      have hvsq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 6 := by
        have : ⟪intLatticeVec v, intLatticeVec v⟫ = 6 := by rw [← hv]; exact h6
        rw [inner_intLatticeVec_self] at this
        have : ∑ i : Fin 3, v i ^ 2 = 6 := by exact_mod_cast this
        simpa [Fin.sum_univ_three] using this
      have h0lo : -2 ≤ v 0 := by nlinarith
      have h0hi : v 0 ≤ 2 := by nlinarith
      have h1lo : -2 ≤ v 1 := by nlinarith
      have h1hi : v 1 ≤ 2 := by nlinarith
      have h2lo : -2 ≤ v 2 := by nlinarith
      have h2hi : v 2 ≤ 2 := by nlinarith
      interval_cases hv0 : (v 0) <;> interval_cases hv1 : (v 1) <;> interval_cases hv2 : (v 2) <;> try omega
      -- Only 6 solutions: `±(-2,1,1), ±(1,-2,1), ±(-1,-1,2)`!
      · -- `(-2, 1, 1) = α₁`
        left
        have : x = simpleRootG2_R3 1 := by
          apply Subtype.ext; ext k; rw [hv]; fin_cases k <;> simp [simpleRootG2_R3, g2R3Vec, hv0, hv1, hv2]
        rw [this]; exact hm1
      · -- `(-1, -1, 2) = 3α₀ + 2α₁`
        left
        have : x = (simpleRootG2_R3 0 + simpleRootG2_R3 0 + simpleRootG2_R3 0) +
            (simpleRootG2_R3 1 + simpleRootG2_R3 1) := by
          apply Subtype.ext; ext k; rw [hv]; fin_cases k <;> simp [simpleRootG2_R3, g2R3Vec, hv0, hv1, hv2] <;> norm_num
        rw [this]; exact AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _ hm0 hm0) hm0)
          (AddSubmonoid.add_mem _ hm1 hm1)
      · -- `(-1, 2, -1) = -(3α₀ + α₁)`
        right
        have : -x = (simpleRootG2_R3 0 + simpleRootG2_R3 0 + simpleRootG2_R3 0) + simpleRootG2_R3 1 := by
          apply Subtype.ext; ext k; simp only [NegMemClass.coe_neg, PiLp.neg_apply, hv]
          fin_cases k <;> simp [simpleRootG2_R3, g2R3Vec, hv0, hv1, hv2] <;> norm_num
        rw [this]; exact AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _ hm0 hm0) hm0) hm1
      · -- `(1, -2, 1) = 3α₀ + α₁`
        left
        have : x = (simpleRootG2_R3 0 + simpleRootG2_R3 0 + simpleRootG2_R3 0) + simpleRootG2_R3 1 := by
          apply Subtype.ext; ext k; rw [hv]; fin_cases k <;> simp [simpleRootG2_R3, g2R3Vec, hv0, hv1, hv2] <;> norm_num
        rw [this]; exact AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _ hm0 hm0) hm0) hm1
      · -- `(1, 1, -2) = -(3α₀ + 2α₁)`
        right
        have : -x = (simpleRootG2_R3 0 + simpleRootG2_R3 0 + simpleRootG2_R3 0) +
            (simpleRootG2_R3 1 + simpleRootG2_R3 1) := by
          apply Subtype.ext; ext k; simp only [NegMemClass.coe_neg, PiLp.neg_apply, hv]
          fin_cases k <;> simp [simpleRootG2_R3, g2R3Vec, hv0, hv1, hv2] <;> norm_num
        rw [this]; exact AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _ hm0 hm0) hm0)
          (AddSubmonoid.add_mem _ hm1 hm1)
      · -- `(2, -1, -1) = -α₁`
        right
        have : -x = simpleRootG2_R3 1 := by
          apply Subtype.ext; ext k; simp only [NegMemClass.coe_neg, PiLp.neg_apply, hv]
          fin_cases k <;> simp [simpleRootG2_R3, g2R3Vec, hv0, hv1, hv2]
        rw [this]; exact hm1
  have hspan : Submodule.span ℝ baseG2_R3 = ⊤ := by
    rw [eq_top_iff, ← rootSystemG2_R3.span_eq_top, Submodule.span_le]
    intro β hβ
    have hle : AddSubmonoid.closure baseG2_R3 ≤ (Submodule.span ℝ baseG2_R3).toAddSubmonoid :=
      AddSubmonoid.closure_le.mpr Submodule.subset_span
    rcases hcomb β hβ with h | h
    · exact hle h
    · simpa using (Submodule.span ℝ baseG2_R3).neg_mem (hle h)
  have hli : LinearIndepOn ℝ (fun x : subspaceA 2 => x) baseG2_R3 := by
    have hli_f : LinearIndependent ℝ simpleRootG2_R3 := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h0 := congrArg (fun z : subspaceA 2 => z.1 0) hg
      have h2 := congrArg (fun z : subspaceA 2 => z.1 2) hg
      simp only [Fin.sum_univ_two, Submodule.coe_add, SetLike.val_smul, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, simpleRootG2_R3, g2R3Vec, intLatticeVec_apply,
        Submodule.coe_zero, PiLp.zero_apply] at h0 h2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h2
      norm_num at h0 h2
      intro i; fin_cases i
      · change g 0 = 0; linarith
      · change g 1 = 0; linarith
    rw [baseG2_R3]
    exact (linearIndepOn_id_range_iff simpleRootG2_R3_injective).mpr hli_f
  exact ⟨hsub, hli, hspan, hcomb⟩

def baseG2_R3Ord : Fin 2 ≃ baseG2_R3 :=
  Equiv.ofBijective (fun i => ⟨simpleRootG2_R3 i, ⟨i, rfl⟩⟩)
    ⟨fun i j h => simpleRootG2_R3_injective (congrArg Subtype.val h),
     fun ⟨_, i, hi⟩ => ⟨i, Subtype.ext hi⟩⟩

lemma rootSystemG2_R3_orderedCartanMatrix :
    rootSystemG2_R3.orderedCartanMatrix rootSystemG2_R3_isBase baseG2_R3Ord =
      TauCeti.DynkinType.G2.cartanMatrix := by
  ext i j
  apply Int.cast_injective (α := ℝ)
  rw [rootSystemG2_R3.orderedCartanMatrix_cast]
  change cartanBracket (simpleRootG2_R3 i) (simpleRootG2_R3 j) =
    ((TauCeti.DynkinType.G2.cartanMatrix i j : ℤ) : ℝ)
  rw [cartanBracket]
  fin_cases i <;> fin_cases j <;>
    (simp only [simpleRootG2_R3, g2R3Vec, Submodule.coe_inner, inner_intLatticeVec,
      TauCeti.DynkinType.cartanMatrix_G2, CartanMatrix.G₂, Matrix.transpose_apply, Matrix.of_apply]
     simp [Fin.sum_univ_three] <;> norm_num)

lemma rootSystemG2_R3_isIrreducible : rootSystemG2_R3.IsIrreducible := by
  refine isIrreducible_of_cartanMatrix_connected rootSystemG2_R3 rootSystemG2_R3_isBase (by omega) baseG2_R3Ord ?_
  have e01 := (adj_of_orderedCartanMatrix_ne_zero rootSystemG2_R3 rootSystemG2_R3_isBase baseG2_R3Ord
    (by decide : (0 : Fin 2) ≠ 1) (by rw [rootSystemG2_R3_orderedCartanMatrix]; decide)).reachable
  intro i; fin_cases i
  · exact SimpleGraph.Reachable.refl _
  · exact e01

theorem rootSystemG2_R3_dynkinType :
    rootSystemG2_R3.dynkinType rootSystemG2_R3_isIrreducible = .G2 :=
  (rootSystemG2_R3.dynkinType_eq_iff rootSystemG2_R3_isIrreducible rootSystemG2_R3_isBase
    (show TauCeti.DynkinType.G2.Valid from trivial)).mpr
    ⟨baseG2_R3Ord, rootSystemG2_R3_orderedCartanMatrix⟩

/-- Base `{g2Vec 2 0, g2Vec (-3) 1}` of `rootSystemG2` (in `ℝ²` from §9). -/
lemma rootSystemG2_isBase : rootSystemG2.IsBase ({g2Vec 2 0, g2Vec (-3) 1} : Set _) := by
  let Δ : Set (EuclideanSpace ℝ (Fin 2)) := {g2Vec 2 0, g2Vec (-3) 1}
  have hsub : Δ ⊆ rootSystemG2.Φ := by
    rintro _ (rfl | rfl)
    · exact ⟨(2, 0), by decide, rfl⟩
    · exact ⟨(-3, 1), by decide, rfl⟩
  have hmα : g2Vec 2 0 ∈ AddSubmonoid.closure Δ := AddSubmonoid.subset_closure (Set.mem_insert _ _)
  have hmβ : g2Vec (-3) 1 ∈ AddSubmonoid.closure Δ :=
    AddSubmonoid.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hadd : ∀ a₁ b₁ a₂ b₂ : ℤ, g2Vec a₁ b₁ + g2Vec a₂ b₂ = g2Vec (a₁ + a₂) (b₁ + b₂) := fun a₁ b₁ a₂ b₂ => by
    ext k; fin_cases k <;> simp [g2Vec] <;> ring
  have hneg : ∀ a b : ℤ, -g2Vec a b = g2Vec (-a) (-b) := fun a b => by
    ext k; fin_cases k <;> simp [g2Vec] <;> ring
  have hcomb : ∀ β ∈ rootSystemG2.Φ, β ∈ AddSubmonoid.closure Δ ∨ -β ∈ AddSubmonoid.closure Δ := by
    rintro _ ⟨p, hp, rfl⟩
    have h11 : g2Vec (-1) 1 ∈ AddSubmonoid.closure Δ := by
      have : g2Vec (-1) 1 = g2Vec 2 0 + g2Vec (-3) 1 := by rw [hadd]; norm_num
      rw [this]; exact AddSubmonoid.add_mem _ hmα hmβ
    have h12 : g2Vec 1 1 ∈ AddSubmonoid.closure Δ := by
      have : g2Vec 1 1 = g2Vec 2 0 + g2Vec (-1) 1 := by rw [hadd]; norm_num
      rw [this]; exact AddSubmonoid.add_mem _ hmα h11
    have h31 : g2Vec 3 1 ∈ AddSubmonoid.closure Δ := by
      have : g2Vec 3 1 = g2Vec 2 0 + g2Vec 1 1 := by rw [hadd]; norm_num
      rw [this]; exact AddSubmonoid.add_mem _ hmα h12
    have h02 : g2Vec 0 2 ∈ AddSubmonoid.closure Δ := by
      have : g2Vec 0 2 = g2Vec 3 1 + g2Vec (-3) 1 := by rw [hadd]; norm_num
      rw [this]; exact AddSubmonoid.add_mem _ h31 hmβ
    simp only [Finset.mem_coe, g2Coords, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl hmα
    · exact Or.inr (by rw [hneg]; exact hmα)
    · exact Or.inl h12
    · exact Or.inr (by rw [hneg]; exact h12)
    · exact Or.inl h11
    · exact Or.inr (by rw [hneg]; exact h11)
    · exact Or.inl h02
    · exact Or.inr (by rw [hneg]; exact h02)
    · exact Or.inl h31
    · exact Or.inr (by rw [hneg]; exact h31)
    · exact Or.inl hmβ
    · exact Or.inr (by rw [hneg]; exact hmβ)
  have hspan : Submodule.span ℝ Δ = ⊤ := by
    rw [eq_top_iff, ← rootSystemG2.span_eq_top, Submodule.span_le]
    intro β hβ
    have hle : AddSubmonoid.closure Δ ≤ (Submodule.span ℝ Δ).toAddSubmonoid :=
      AddSubmonoid.closure_le.mpr Submodule.subset_span
    rcases hcomb β hβ with h | h
    · exact hle h
    · simpa using (Submodule.span ℝ Δ).neg_mem (hle h)
  have hne : g2Vec 2 0 ≠ g2Vec (-3) 1 := fun h => by have := g2Vec_eq_iff.mp h; omega
  have hli : LinearIndepOn ℝ (fun x : EuclideanSpace ℝ (Fin 2) => x) Δ := by
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => match i with | 0 => g2Vec 2 0 | 1 => g2Vec (-3) 1
    have hrange : Set.range f = Δ := by
      ext x; simp only [Set.mem_range, Δ, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i; left; rfl; right; rfl
      · rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
    have hinj : Function.Injective f := fun i j h => by
      fin_cases i <;> fin_cases j <;> try rfl
      · exact absurd h hne
      · exact absurd h.symm hne
    have htop : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) ≤ Submodule.span ℝ (Set.range f) := by
      rw [hrange, hspan]
    have hcard : Fintype.card (Fin 2) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
      rw [finrank_euclideanSpace_fin, Fintype.card_fin]
    rw [← hrange]
    exact (linearIndepOn_id_range_iff hinj).mpr (linearIndependent_of_top_le_span_of_card_eq_finrank htop hcard)
  exact ⟨hsub, hli, hspan, hcomb⟩

/-- Also identify `rootSystemG2` (in `ℝ²` from §9) as having Dynkin type `.G2`. -/
lemma rootSystemG2_isIrreducible : rootSystemG2.IsIrreducible := by
  let Δ : Set (EuclideanSpace ℝ (Fin 2)) := {g2Vec 2 0, g2Vec (-3) 1}
  have hΔ : rootSystemG2.IsBase Δ := rootSystemG2_isBase
  rw [rootSystemG2.isIrreducible_iff_coxeterGraph_connected hΔ]
  have hne : g2Vec 2 0 ≠ g2Vec (-3) 1 := fun h => by
    have := g2Vec_eq_iff.mp h; omega
  have : Nonempty Δ := ⟨⟨g2Vec 2 0, Set.mem_insert _ _⟩⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  have hadj : (rootSystemG2.coxeterGraph hΔ).Adj ⟨g2Vec 2 0, Set.mem_insert _ _⟩
      ⟨g2Vec (-3) 1, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩ := by
    refine ⟨fun h => hne (congrArg Subtype.val h), ?_⟩
    rw [inner_g2Vec]; norm_num
  rcases Set.mem_insert_iff.mp u.2 with hu | hu <;> rcases Set.mem_insert_iff.mp v.2 with hv | hv
  · have : u = v := Subtype.ext (hu.trans hv.symm); subst this; exact SimpleGraph.Reachable.refl _
  · have hu' : u = ⟨g2Vec 2 0, Set.mem_insert _ _⟩ := Subtype.ext hu
    have hv' : v = ⟨g2Vec (-3) 1, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩ := Subtype.ext (Set.mem_singleton_iff.mp hv)
    rw [hu', hv']; exact hadj.reachable
  · have hu' : u = ⟨g2Vec (-3) 1, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩ := Subtype.ext (Set.mem_singleton_iff.mp hu)
    have hv' : v = ⟨g2Vec 2 0, Set.mem_insert _ _⟩ := Subtype.ext hv
    rw [hu', hv']; exact hadj.reachable.symm
  · have : u = v := Subtype.ext ((Set.mem_singleton_iff.mp hu).trans (Set.mem_singleton_iff.mp hv).symm)
    subst this; exact SimpleGraph.Reachable.refl _

theorem rootSystemG2_dynkinType :
    rootSystemG2.dynkinType rootSystemG2_isIrreducible = .G2 := by
  let Δ : Set (EuclideanSpace ℝ (Fin 2)) := {g2Vec 2 0, g2Vec (-3) 1}
  have hΔ : rootSystemG2.IsBase Δ := rootSystemG2_isBase
  have hne : g2Vec 2 0 ≠ g2Vec (-3) 1 := fun h => by have := g2Vec_eq_iff.mp h; omega
  let ord : Fin 2 ≃ Δ :=
    open Classical in
    { toFun := fun i => match i with
        | 0 => ⟨g2Vec 2 0, Set.mem_insert _ _⟩
        | 1 => ⟨g2Vec (-3) 1, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩
      invFun := fun x => if x.1 = g2Vec 2 0 then 0 else 1
      left_inv := fun i => by fin_cases i <;> simp [hne.symm]
      right_inv := fun ⟨x, hx⟩ => by
        rcases Set.mem_insert_iff.mp hx with rfl | hx'
        · simp
        · obtain rfl := Set.mem_singleton_iff.mp hx'; simp [hne.symm] }
  have hM : rootSystemG2.orderedCartanMatrix hΔ ord = TauCeti.DynkinType.G2.cartanMatrix := by
    ext i j
    apply Int.cast_injective (α := ℝ)
    rw [rootSystemG2.orderedCartanMatrix_cast]
    fin_cases i <;> fin_cases j <;>
      (simp only [ord, Equiv.coe_fn_mk, cartanBracket, inner_g2Vec, TauCeti.DynkinType.cartanMatrix_G2,
        CartanMatrix.G₂, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; norm_num)
  exact (rootSystemG2.dynkinType_eq_iff rootSystemG2_isIrreducible hΔ
    (show TauCeti.DynkinType.G2.Valid from trivial)).mpr ⟨ord, hM⟩

theorem rootSystemG2_R3_ncard :
    rootSystemG2_R3.Φ.ncard = 12 ∧ (rootSystemG2_R3.posRoots baseG2_R3).ncard = 6 := by
  obtain ⟨ϕ⟩ := (rootSystemG2_R3.nonempty_iso_iff_dynkinType_eq rootSystemG2
    rootSystemG2_R3_isIrreducible rootSystemG2_isIrreducible).mpr
    (rootSystemG2_R3_dynkinType.trans rootSystemG2_dynkinType.symm)
  have hcard : rootSystemG2_R3.Φ.ncard = 12 := by
    have h12 := exercise_11_3.1.2.2
    rw [← h12, ← ϕ.image_roots, Set.ncard_image_of_injective _ ϕ.toLinearEquiv.injective]
  have h2 := ncard_roots_eq_two_mul_posRoots rootSystemG2_R3 rootSystemG2_R3_isBase
  exact ⟨hcard, by omega⟩

end TypeG2

/-! ## Theorem 12.1 (Existence) and Exercise 12.1 (pp. 63–66) -/

section Theorem12_1

/-- **Theorem 12.1 (Existence Theorem)** (Humphreys §12.1, p. 65):
For every valid Dynkin type `t` (`A_ℓ (ℓ ≥ 1)`, `B_ℓ (ℓ ≥ 2)`, `C_ℓ (ℓ ≥ 3)`, `D_ℓ (ℓ ≥ 4)`,
`E₆`, `E₇`, `E₈`, `F₄`, `G₂`), there exists a finite-dimensional real Euclidean space `E` and
an irreducible root system `R` in `E` having Dynkin type `t` (and hence Table 1 Cartan matrix
`t.cartanMatrix`). -/
theorem theorem_12_1 (t : TauCeti.DynkinType) (ht : t.Valid) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (R : HumphreysRootSystem E) (hirr : R.IsIrreducible),
      R.dynkinType hirr = t := by
  cases t with
  | A ℓ => exact ⟨subspaceA ℓ, inferInstance, inferInstance, inferInstance,
      rootSystemA ℓ, rootSystemA_isIrreducible ht, rootSystemA_dynkinType ht⟩
  | B ℓ => exact ⟨EuclideanSpace ℝ (Fin ℓ), inferInstance, inferInstance, inferInstance,
      rootSystemB ℓ, rootSystemB_isIrreducible (by simp at ht; omega), rootSystemB_dynkinType ht⟩
  | C ℓ => exact ⟨EuclideanSpace ℝ (Fin ℓ), inferInstance, inferInstance, inferInstance,
      rootSystemC ℓ, rootSystemC_isIrreducible (by simp at ht; omega), rootSystemC_dynkinType ht⟩
  | D ℓ => exact ⟨EuclideanSpace ℝ (Fin ℓ), inferInstance, inferInstance, inferInstance,
      rootSystemD ℓ (by simp at ht; omega), rootSystemD_isIrreducible (by simp at ht; omega),
      rootSystemD_dynkinType ht⟩
  | E6 => exact ⟨subspaceE6, inferInstance, inferInstance, inferInstance,
      rootSystemE6, rootSystemE6_isIrreducible, rootSystemE6_dynkinType⟩
  | E7 => exact ⟨subspaceE7, inferInstance, inferInstance, inferInstance,
      rootSystemE7, rootSystemE7_isIrreducible, rootSystemE7_dynkinType⟩
  | E8 => exact ⟨EuclideanSpace ℝ (Fin 8), inferInstance, inferInstance, inferInstance,
      rootSystemE8, rootSystemE8_isIrreducible, rootSystemE8_dynkinType⟩
  | F4 => exact ⟨EuclideanSpace ℝ (Fin 4), inferInstance, inferInstance, inferInstance,
      rootSystemF4, rootSystemF4_isIrreducible, rootSystemF4_dynkinType⟩
  | G2 => exact ⟨subspaceA 2, inferInstance, inferInstance, inferInstance,
      rootSystemG2_R3, rootSystemG2_R3_isIrreducible, rootSystemG2_R3_dynkinType⟩

/-- **Exercise 12.1** (Humphreys §12, p. 66):
Complete verification of the details of the §12.1 constructions A–G:
lattice characterizations, bases, Cartan matrices, positive-root counts, and classical Weyl groups. -/
theorem exercise_12_1 :
    (∀ ℓ ≥ 1, (rootSystemA ℓ).orderedCartanMatrix (rootSystemA_isBase ℓ) (baseAOrd ℓ) =
        (TauCeti.DynkinType.A ℓ).cartanMatrix ∧
      ((rootSystemA ℓ).posRoots (baseA ℓ)).ncard = Nat.choose (ℓ + 1) 2 ∧
      Nonempty ((rootSystemA ℓ).weylGroup ≃* Equiv.Perm (Fin (ℓ + 1)))) ∧
    (∀ ℓ ≥ 2, (rootSystemB ℓ).orderedCartanMatrix (rootSystemB_isBase ℓ) (baseBOrd ℓ) =
        (TauCeti.DynkinType.B ℓ).cartanMatrix ∧
      ((rootSystemB ℓ).posRoots (baseB ℓ)).ncard = ℓ ^ 2 ∧
      Nonempty ((rootSystemB ℓ).weylGroup ≃* ((Fin ℓ → ℤˣ) ⋊[permSignAction ℓ] Equiv.Perm (Fin ℓ)))) ∧
    (∀ ℓ ≥ 2, (rootSystemC ℓ).orderedCartanMatrix (rootSystemC_isBase ℓ) (baseCOrd ℓ) =
        (TauCeti.DynkinType.C ℓ).cartanMatrix ∧
      ((rootSystemC ℓ).posRoots (baseC ℓ)).ncard = ℓ ^ 2 ∧
      Nonempty ((rootSystemC ℓ).weylGroup ≃* ((Fin ℓ → ℤˣ) ⋊[permSignAction ℓ] Equiv.Perm (Fin ℓ)))) ∧
    (∀ (ℓ : ℕ) (hℓ : 4 ≤ ℓ),
      (rootSystemD ℓ (by omega)).orderedCartanMatrix (rootSystemD_isBase ℓ (by omega)) (baseDOrd ℓ (by omega)) =
        (TauCeti.DynkinType.D ℓ).cartanMatrix ∧
      ((rootSystemD ℓ (by omega)).posRoots (baseD ℓ (by omega))).ncard = ℓ ^ 2 - ℓ ∧
      Nonempty ((rootSystemD ℓ (by omega)).weylGroup ≃*
        (evenSignSubgroup ℓ ⋊[permEvenSignAction ℓ] Equiv.Perm (Fin ℓ)))) ∧
    (rootSystemE6.orderedCartanMatrix rootSystemE6_isBase baseE6Ord = TauCeti.DynkinType.E6.cartanMatrix ∧
      (rootSystemE6.posRoots baseE6).ncard = 36) ∧
    (rootSystemE7.orderedCartanMatrix rootSystemE7_isBase baseE7Ord = TauCeti.DynkinType.E7.cartanMatrix ∧
      (rootSystemE7.posRoots baseE7).ncard = 63) ∧
    (rootSystemE8.orderedCartanMatrix rootSystemE8_isBase baseE8Ord = TauCeti.DynkinType.E8.cartanMatrix ∧
      (rootSystemE8.posRoots baseE8).ncard = 120) ∧
    (rootSystemF4.orderedCartanMatrix rootSystemF4_isBase baseF4Ord = TauCeti.DynkinType.F4.cartanMatrix ∧
      (rootSystemF4.posRoots baseF4).ncard = 24) ∧
    (rootSystemG2_R3.orderedCartanMatrix rootSystemG2_R3_isBase baseG2_R3Ord = TauCeti.DynkinType.G2.cartanMatrix ∧
      (rootSystemG2_R3.posRoots baseG2_R3).ncard = 6) :=
  ⟨fun ℓ _ => ⟨rootSystemA_orderedCartanMatrix ℓ, rootSystemA_posRoots_ncard ℓ, rootSystemA_weylGroup_equiv ℓ⟩,
   fun ℓ _ => ⟨rootSystemB_orderedCartanMatrix ℓ, rootSystemB_posRoots_ncard ℓ, rootSystemB_weylGroup_equiv ℓ⟩,
   fun ℓ _ => ⟨rootSystemC_orderedCartanMatrix ℓ, rootSystemC_posRoots_ncard ℓ, rootSystemC_weylGroup_equiv ℓ⟩,
   fun ℓ hℓ => ⟨rootSystemD_orderedCartanMatrix ℓ (by omega), rootSystemD_posRoots_ncard ℓ (by omega),
     rootSystemD_weylGroup_equiv ℓ (by omega)⟩,
   ⟨rootSystemE6_orderedCartanMatrix, rootSystemE6_ncard.2⟩,
   ⟨rootSystemE7_orderedCartanMatrix, rootSystemE7_ncard.2⟩,
   ⟨rootSystemE8_orderedCartanMatrix, rootSystemE8_ncard.2⟩,
   ⟨rootSystemF4_orderedCartanMatrix, rootSystemF4_ncard.2.1⟩,
   ⟨rootSystemG2_R3_orderedCartanMatrix, rootSystemG2_R3_ncard.2⟩⟩

end Theorem12_1

end HumphreysCh3
