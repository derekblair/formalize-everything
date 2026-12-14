/-
Copyright (c) 2026 Formalize Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Lie.EngelSubalgebra
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic

/-! # The adjoint generalized eigenspaces of §15.1 -/

open scoped BigOperators
open LieAlgebra LieSubalgebra LieModule Module Submodule

noncomputable section

namespace HumphreysCh4

/-! ## §15.1 Decomposition of `L` relative to `ad x` (pp. 78–79) -/

section Sec15_1

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]

/-- The generalized eigenspace `L_a(ad x) = ⋃_m ker (ad x - a·1)^m` (Humphreys §15.1, p. 78). -/
abbrev adGenEigenspace (x : L) (a : F) : Submodule F L :=
  (ad F L x).maxGenEigenspace a

/-- The sum `L_*(ad x) = ⨆_{a ≠ 0} L_a(ad x)` of nonzero generalized eigenspaces of `ad x`
(Humphreys §15.1, p. 78). -/
def adNonzeroEigenspace (F : Type*) {L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (x : L) : Submodule F L :=
  ⨆ (a : F) (_ : a ≠ 0), adGenEigenspace x a

/-- Generalized Leibniz formula for `ad x` (Humphreys §15.1, p. 79, cf. Lemma 4.2B):
`(ad x - (a + b)·1)^m [y, z] = ∑_{i=0}^m C(m, i) [(ad x - a·1)^i y, (ad x - b·1)^{m-i} z]`. -/
lemma ad_sub_smul_pow_lie (x : L) (a b : F) (m : ℕ) (y z : L) :
    ((ad F L x - (a + b) • (1 : Module.End F L)) ^ m) ⁅y, z⁆ =
      ∑ i ∈ Finset.range (m + 1),
        (m.choose i) • ⁅((ad F L x - a • (1 : Module.End F L)) ^ i) y,
          ((ad F L x - b • (1 : Module.End F L)) ^ (m - i)) z⁆ := by
  let α : Module.End F L := ad F L x - a • 1
  let β : Module.End F L := ad F L x - b • 1
  have hstep : ∀ u v : L,
      (ad F L x - (a + b) • (1 : Module.End F L)) ⁅u, v⁆ = ⁅α u, v⁆ + ⁅u, β v⁆ := by
    intro u v
    change ⁅x, ⁅u, v⁆⁆ - (a + b) • ⁅u, v⁆ = ⁅⁅x, u⁆ - a • u, v⁆ + ⁅u, ⁅x, v⁆ - b • v⁆
    rw [leibniz_lie, sub_lie, lie_sub, smul_lie, lie_smul, add_smul]
    abel
  induction m generalizing y z with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply, hstep, map_add, ih (α y) z, ih y (β z)]
    have h1 : ∑ i ∈ Finset.range (m + 1), (m.choose i) •
          ⁅(α ^ i) (α y), (β ^ (m - i)) z⁆ =
        ∑ i ∈ Finset.range (m + 1), (m.choose i) •
          ⁅(α ^ (i + 1)) y, (β ^ (m + 1 - (i + 1))) z⁆ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Module.End.mul_apply, ← pow_succ, Nat.succ_sub_succ]
    have h2 : ∑ i ∈ Finset.range (m + 1), (m.choose i) •
          ⁅(α ^ i) y, (β ^ (m - i)) (β z)⁆ =
        ∑ i ∈ Finset.range (m + 1), (m.choose i) •
          ⁅(α ^ i) y, (β ^ (m + 1 - i)) z⁆ := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [← Module.End.mul_apply, ← pow_succ, Nat.sub_add_comm him]
    rw [h1, h2]
    let f : ℕ → L := fun i => ⁅(α ^ i) y, (β ^ (m + 1 - i)) z⁆
    change (∑ i ∈ Finset.range (m + 1), m.choose i • f (i + 1)) +
        (∑ i ∈ Finset.range (m + 1), m.choose i • f i) =
      ∑ i ∈ Finset.range (m + 2), (m + 1).choose i • f i
    rw [Finset.sum_range_succ (fun i => m.choose i • f (i + 1)) m,
      Finset.sum_range_succ' (fun i => m.choose i • f i) m,
      Finset.sum_range_succ (fun i => (m + 1).choose i • f i) (m + 1),
      Finset.sum_range_succ' (fun i => (m + 1).choose i • f i) m]
    simp only [Nat.choose_self, Nat.choose_zero_right, one_smul]
    have hmid : (∑ i ∈ Finset.range m, m.choose i • f (i + 1)) +
        ∑ k ∈ Finset.range m, m.choose (k + 1) • f (k + 1) =
        ∑ k ∈ Finset.range m, (m + 1).choose (k + 1) • f (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← add_smul, Nat.choose_succ_succ]
    calc (∑ i ∈ Finset.range m, m.choose i • f (i + 1)) + f (m + 1) +
          ((∑ k ∈ Finset.range m, m.choose (k + 1) • f (k + 1)) + f 0)
        = ((∑ i ∈ Finset.range m, m.choose i • f (i + 1)) +
            ∑ k ∈ Finset.range m, m.choose (k + 1) • f (k + 1)) + f 0 + f (m + 1) := by abel
      _ = (∑ k ∈ Finset.range m, (m + 1).choose (k + 1) • f (k + 1)) + f 0 + f (m + 1) := by
        rw [hmid]

/-- **Lemma 15.1 (part 1 — bracket rule, arbitrary char)** (Humphreys §15.1, pp. 78–79):
`[L_a(ad x), L_b(ad x)] ≤ L_{a+b}(ad x)` for all `a, b ∈ F`, and `L_0(ad x) = (engel F x).toSubmodule`
is a Lie subalgebra of `L`. -/
theorem lemma_15_1_bracket (x : L) :
    (∀ a b : F, ∀ y ∈ adGenEigenspace x a, ∀ z ∈ adGenEigenspace x b,
      ⁅y, z⁆ ∈ adGenEigenspace x (a + b)) ∧
    adGenEigenspace x 0 = (LieSubalgebra.engel F x).toSubmodule := by
  refine ⟨fun a b y hy z hz => ?_, rfl⟩
  rw [Module.End.mem_maxGenEigenspace] at hy hz ⊢
  rcases hy with ⟨m, hm⟩
  rcases hz with ⟨n, hn⟩
  refine ⟨m + n, ?_⟩
  rw [ad_sub_smul_pow_lie x a b (m + n) y z]
  refine Finset.sum_eq_zero fun i hi => ?_
  by_cases him : m ≤ i
  · rw [Module.End.pow_map_zero_of_le him hm, zero_lie, smul_zero]
  · have hni : n ≤ m + n - i := by omega
    rw [Module.End.pow_map_zero_of_le hni hn, lie_zero, smul_zero]

/-- **Lemma 15.1 (decomposition and `char F = 0` ad-nilpotency)** (Humphreys §15.1, pp. 78–79):
Over an algebraically closed field `F` with `FiniteDimensional F L`:
1. `L = ⨁_a L_a(ad x) = L_0(ad x) ⊕ L_*(ad x)`;
2. `[L_a(ad x), L_b(ad x)] ≤ L_{a+b}(ad x)` and `L_0(ad x) = engel F x` is a subalgebra;
3. If `char F = 0` and `a ≠ 0`, then every `y ∈ L_a(ad x)` is ad-nilpotent (`IsNilpotent (ad F L y)`). -/
theorem lemma_15_1 [FiniteDimensional F L] [IsAlgClosed F] (x : L) :
    (∀ a b : F, ∀ y ∈ adGenEigenspace x a, ∀ z ∈ adGenEigenspace x b,
      ⁅y, z⁆ ∈ adGenEigenspace x (a + b)) ∧
    adGenEigenspace x 0 = (LieSubalgebra.engel F x).toSubmodule ∧
    IsCompl (adGenEigenspace x (0 : F)) (adNonzeroEigenspace F x) ∧
    (CharZero F → ∀ a : F, a ≠ 0 → ∀ y ∈ adGenEigenspace x a, IsNilpotent (ad F L y)) := by
  have hbr := lemma_15_1_bracket (F := F) x
  have hind : iSupIndep (fun a : F => adGenEigenspace x a) :=
    (ad F L x).independent_maxGenEigenspace
  have htop : (⨆ a : F, adGenEigenspace x a) = ⊤ :=
    Module.End.iSup_maxGenEigenspace_eq_top (ad F L x)
  have hcompl : IsCompl (adGenEigenspace x (0 : F)) (adNonzeroEigenspace F x) := by
    rw [isCompl_iff]
    constructor
    · exact hind 0
    · rw [codisjoint_iff_le_sup]
      have hsup : adGenEigenspace x (0 : F) ⊔ adNonzeroEigenspace F x = ⨆ a : F, adGenEigenspace x a := by
        apply le_antisymm
        · exact sup_le (le_iSup _ (0 : F)) (iSup₂_le fun a _ => le_iSup _ a)
        · refine iSup_le fun a => ?_
          by_cases ha : a = 0
          · subst ha; exact le_sup_left
          · exact le_sup_of_le_right (le_iSup₂_of_le a ha le_rfl)
      rw [hsup, htop]
  refine ⟨hbr.1, hbr.2, hcompl, fun hcz a ha y hy => ?_⟩
  -- For `CharZero F` and `a ≠ 0`: `(ad y)^k` shifts `L_b(ad x)` into `L_{b + k • a}(ad x)`.
  -- Since `L` is finite-dimensional, only finitely many `L_c(ad x)` are nonzero (`N = dim L + 1` suffices)!
  haveI : CharZero F := hcz
  have hshift : ∀ (k : ℕ) (b : F) (z : L), z ∈ adGenEigenspace x b →
      ((ad F L y) ^ k) z ∈ adGenEigenspace x (b + (k : F) * a) := by
    intro k
    induction k with
    | zero => intro b z hz; simpa using hz
    | succ k ih =>
      intro b z hz
      rw [pow_succ', mul_apply_eq_comp]
      have h1 : ⁅y, ((ad F L y) ^ k) z⁆ ∈ adGenEigenspace x (a + (b + (k : F) * a)) :=
        hbr.1 a (b + (k : F) * a) y hy _ (ih b z hz)
      have heq : a + (b + (k : F) * a) = b + ((k + 1 : ℕ) : F) * a := by push_cast; ring
      rwa [heq] at h1
  -- Show that for every `b : F`, there exists `k ≤ finrank F L + 1` with `adGenEigenspace x (b + k * a) = ⊥`!
  have hkill_b : ∀ b : F, ∃ k : ℕ, k ≤ Module.finrank F L + 1 ∧
      ∀ z ∈ adGenEigenspace x b, ((ad F L y) ^ k) z = 0 := by
    intro b
    by_contra hall
    push Not at hall
    have hne : ∀ k : Fin (Module.finrank F L + 2), adGenEigenspace x (b + (k.1 : F) * a) ≠ ⊥ := by
      intro k hbot
      obtain ⟨z, hz, hzk⟩ := hall k.1 (by omega)
      have hmem := hshift k.1 b z hz
      rw [hbot, Submodule.mem_bot] at hmem
      exact hzk hmem
    -- Pick a nonzero vector in each of the `finrank L + 2` distinct generalized eigenspaces!
    choose v hv hv0 using fun k : Fin (Module.finrank F L + 2) =>
      Submodule.exists_mem_ne_zero_of_ne_bot (hne k)
    have hinj : Function.Injective (fun k : Fin (Module.finrank F L + 2) => b + (k.1 : F) * a) := by
      intro k₁ k₂ heq
      have h1 : ((k₁.1 : F) - (k₂.1 : F)) * a = 0 := by linear_combination heq
      have h2 : (k₁.1 : F) = (k₂.1 : F) := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right ha)
      exact Fin.ext (Nat.cast_injective h2)
    have hli : LinearIndependent F v := by
      have hind' : iSupIndep (fun k : Fin (Module.finrank F L + 2) => adGenEigenspace x (b + (k.1 : F) * a)) :=
        hind.comp hinj
      exact hind'.linearIndependent _ hv hv0
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hle
    omega
  refine ⟨Module.finrank F L + 1, ?_⟩
  ext z
  have hz : z ∈ (⨆ b : F, adGenEigenspace x b) := htop ▸ trivial
  refine Submodule.iSup_induction (motive := fun z => ((ad F L y) ^ (Module.finrank F L + 1)) z = 0)
    _ hz (fun b u hu => ?_) (map_zero _)
    (fun u v hu hv => by rw [map_add, hu, hv, add_zero])
  obtain ⟨k, hk_le, hk_zero⟩ := hkill_b b
  exact Module.End.pow_map_zero_of_le hk_le (hk_zero u hu)

end Sec15_1

end HumphreysCh4
