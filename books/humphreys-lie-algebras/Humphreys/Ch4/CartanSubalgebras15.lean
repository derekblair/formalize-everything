/-
Copyright (c) 2026 Formalize Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Humphreys.Ch1.SolvableNilpotent3
import Humphreys.Ch2.CompleteReducibility6
import Humphreys.Ch2.Exercises8
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.Algebra.Lie.EngelSubalgebra
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Algebra.Lie.CartanExists
import TauCeti.Algebra.Lie.Subalgebra.Engel
import TauCeti.Algebra.Lie.InnerAutomorphism
import TauCeti.Algebra.Lie.AdjointAction.Basic

/-!
# Humphreys Chapter IV — §15 Cartan Subalgebras (pp. 78–81)

Complete formalization of §15 of J. E. Humphreys,
*Introduction to Lie Algebras and Representation Theory* (Springer GTM 9, 1972):

- **§15.1** (`adGenEigenspace`, `adNonzeroEigenspace`, `lemma_15_1`): Generalized eigenspace
  decomposition `L = ⨁ L_a(ad x) = L_0(ad x) ⊕ L_*(ad x)`, bracket rule
  `[L_a(ad x), L_b(ad x)] ≤ L_{a+b}(ad x)`, `L_0(ad x)` is a subalgebra (`LieSubalgebra.engel`),
  and in `char F = 0` every element of `L_a(ad x)` (`a ≠ 0`) is ad-nilpotent.
- **§15.2** (`IsMinimalEngelSubalgebra`, `lemma_15_2A`, `lemma_15_2B`): Engel subalgebras,
  Barnes's minimality lemma, and self-normalizing property for subalgebras containing an Engel
  subalgebra.
- **§15.3** (`theorem_15_3`, `IsRegularElem`, `corollary_15_3`): Cartan subalgebras are
  precisely the minimal Engel subalgebras (in particular CSAs exist over any algebraically closed
  field of arbitrary characteristic, indeed whenever `dim L ≤ #F`); for semisimple `L` in
  characteristic `0`, CSAs are precisely maximal toral subalgebras and have the form `C_L(s)` for
  regular semisimple `s`.
- **§15.4** (`lemma_15_4A`, `lemma_15_4B`): Functoriality of Cartan subalgebras under Lie
  epimorphisms (images and preimage-CSAs).
- **§15 Exercises**:
  - **Exercise 15.1** (**FIDELITY HOLD**, `exercise_15_1_counterexample_charTwo`,
    `exercise_15_1_repaired`, `exercise_15_1_charZero`): Under §15's standing arbitrary-characteristic
    hypothesis, the printed statement fails for `sl(2, AlgebraicClosure (ZMod 2))` (where `s = 0`
    is semisimple and regular since `sl(2)` is nilpotent, yet its eigenvalues `0, 0` are not
    distinct and `minpoly ≠ charpoly`). We prove the kernel counterexample AND the repaired theorem
    under the sharpest guard `¬ (ringChar F = 2 ∧ n = 2)` as well as under `[CharZero F]`.
  - **Exercise 15.2** (`exercise_15_2`): For semisimple `L` (`char F = 0`), the only solvable
    Engel subalgebras are the CSAs (deduced from Exercise 8.7).
  - **Exercise 15.3** (`exercise_15_3`): For semisimple `L` (`char F = 0`) and semisimple `x ∈ L`,
    `x` is regular iff `x` lies in a unique CSA.
  - **Exercise 15.4** (`exercise_15_4`): Every CSA is maximal nilpotent; the converse is false
    (witnessed in every characteristic by `nonabelianDim2 F`).
  - **Exercise 15.5** (`exercise_15_5`): Lemma 15.2A holds whenever `#F > dim L` (in fact `#F ≥ dim L`).
  - **Exercise 15.6** (`exercise_15_6`): For semisimple `L` (`char F = 0`) and semisimple
    subalgebra `L' ≤ L`, every CSA of `L'` lies in a CSA of `L` (via Exercise 6.9).
-/

open scoped BigOperators Cardinal Matrix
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

/-! ## §15.2 Engel subalgebras (p. 79) & Exercise 15.5 (p. 81) -/

section Sec15_2

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]

/-- A Lie subalgebra `H ≤ L` is a **minimal Engel subalgebra** if `H = L_0(ad x)` for some
`x ∈ L` and no Engel subalgebra `L_0(ad y)` is strictly contained in `H` (Humphreys §15.3, p. 80). -/
def IsMinimalEngelSubalgebra (H : LieSubalgebra F L) : Prop :=
  (∃ x : L, H = LieSubalgebra.engel F x) ∧
    ∀ y : L, LieSubalgebra.engel F y ≤ H → LieSubalgebra.engel F y = H

/-- **Lemma 15.2A & Exercise 15.5** (Humphreys pp. 79, 81): Let `L` be a finite-dimensional Lie
algebra over a field `F` of arbitrary characteristic with `dim L ≤ #F` (in particular any
algebraically closed or infinite field `F`, or `#F > dim L` as in Exercise 15.5). Let `K ≤ L` be
a subalgebra and `z ∈ K` such that `L_0(ad z)` is minimal among `{L_0(ad x) | x ∈ K}` and
`K ≤ L_0(ad z)`. Then `L_0(ad z) ≤ L_0(ad x)` for all `x ∈ K`. -/
theorem lemma_15_2A [FiniteDimensional F L] (hcard : (Module.finrank F L : Cardinal) ≤ #F)
    (K : LieSubalgebra F L) (z : L) (hz : z ∈ K) (hKle : K ≤ LieSubalgebra.engel F z)
    (hmin : ∀ x ∈ K, LieSubalgebra.engel F x ≤ LieSubalgebra.engel F z →
      LieSubalgebra.engel F z ≤ LieSubalgebra.engel F x) :
    ∀ x ∈ K, LieSubalgebra.engel F z ≤ LieSubalgebra.engel F x := by
  have hbot := LieAlgebra.engel_isBot_of_isMin hcard K
    ⟨LieSubalgebra.engel F z, z, hz, rfl⟩ hKle (by
      rintro ⟨_, x, hx, rfl⟩ hle
      exact hmin x hx hle)
  intro x hx
  exact hbot ⟨LieSubalgebra.engel F x, x, hx, rfl⟩

/-- **Exercise 15.5** (Humphreys p. 81): Lemma 15.2A holds assuming only `#F > dim L`. -/
theorem exercise_15_5 [FiniteDimensional F L] (hcard : (Module.finrank F L : Cardinal) < #F)
    (K : LieSubalgebra F L) (z : L) (hz : z ∈ K) (hKle : K ≤ LieSubalgebra.engel F z)
    (hmin : ∀ x ∈ K, LieSubalgebra.engel F x ≤ LieSubalgebra.engel F z →
      LieSubalgebra.engel F z ≤ LieSubalgebra.engel F x) :
    ∀ x ∈ K, LieSubalgebra.engel F z ≤ LieSubalgebra.engel F x :=
  lemma_15_2A hcard.le K z hz hKle hmin

/-- **Lemma 15.2B** (Humphreys §15.2, p. 79): If `K` is a subalgebra of a finite-dimensional Lie
algebra `L` (arbitrary characteristic) containing an Engel subalgebra `L_0(ad x)`, then
`N_L(K) = K`. In particular, every Engel subalgebra is self-normalizing. -/
theorem lemma_15_2B [FiniteDimensional F L] (K : LieSubalgebra F L) :
    (∀ x : L, LieSubalgebra.engel F x ≤ K → K.normalizer = K) ∧
    (∀ x : L, (LieSubalgebra.engel F x).normalizer = LieSubalgebra.engel F x) :=
  ⟨fun x hle => LieSubalgebra.normalizer_eq_self_of_engel_le K x hle,
   fun x => LieSubalgebra.normalizer_engel F x⟩

end Sec15_2

/-! ## §15.3 Cartan subalgebras (p. 80) -/

section Sec15_3

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]

/-- An element `x ∈ L` is **regular** if its Engel subalgebra `L_0(ad x)` is a Cartan subalgebra
(equivalently, minimal Engel; Humphreys §15.3, p. 80). -/
def IsRegularElem (F : Type*) {L : Type*} [Field F] [LieRing L] [LieAlgebra F L] (x : L) : Prop :=
  (LieSubalgebra.engel F x).IsCartanSubalgebra

/-- **Theorem 15.3** (Humphreys §15.3, p. 80): Let `L` be a finite-dimensional Lie algebra over a
field `F` of arbitrary characteristic with `dim L ≤ #F` (in particular any algebraically closed
field `F`). Then:
1. A subalgebra `H ≤ L` is a Cartan subalgebra of `L` if and only if `H` is a minimal Engel
   subalgebra of `L`.
2. In particular, Cartan subalgebras of `L` exist. -/
theorem theorem_15_3 [FiniteDimensional F L] (hcard : (Module.finrank F L : Cardinal) ≤ #F) :
    (∀ H : LieSubalgebra F L, H.IsCartanSubalgebra ↔ IsMinimalEngelSubalgebra H) ∧
    (∃ H : LieSubalgebra F L, H.IsCartanSubalgebra) := by
  constructor
  · intro H
    constructor
    · intro hCSA
      -- Pick `z ∈ H` minimizing `finrank F (engel F z)`!
      let S : Set ℕ := {d | ∃ z ∈ H, Module.finrank F (LieSubalgebra.engel F z) = d}
      have hSne : S.Nonempty := ⟨Module.finrank F (LieSubalgebra.engel F (0 : L)), 0, H.zero_mem, rfl⟩
      classical
      let dmin := Nat.find hSne
      obtain ⟨z, hzH, hzd⟩ := Nat.find_spec hSne
      have hmin_H : ∀ x ∈ H, LieSubalgebra.engel F x ≤ LieSubalgebra.engel F z →
          LieSubalgebra.engel F z ≤ LieSubalgebra.engel F x := by
        intro x hxH hle
        have hdle : dmin ≤ Module.finrank F (LieSubalgebra.engel F x) :=
          Nat.find_min' hSne ⟨x, hxH, rfl⟩
        have hfin_eq : Module.finrank F (LieSubalgebra.engel F x) =
            Module.finrank F (LieSubalgebra.engel F z) :=
          le_antisymm (Submodule.finrank_mono hle) (hzd.symm ▸ hdle)
        exact (Submodule.eq_of_le_of_finrank_eq hle hfin_eq).ge
      have hH_le_Ez : H ≤ LieSubalgebra.engel F z :=
        LieSubalgebra.le_engel_of_isNilpotent H ⟨z, hzH⟩
      have hEz_le_all : ∀ x ∈ H, LieSubalgebra.engel F z ≤ LieSubalgebra.engel F x :=
        lemma_15_2A hcard H z hzH hH_le_Ez hmin_H
      -- Show `H = engel F z` using Engel's theorem on the `H`-module `engel F z / H`!
      have hH_eq_Ez : H = LieSubalgebra.engel F z := by
        by_contra hne
        -- Build `H`-module `E := engel F z` and its `H`-submodule `Hsub`!
        let E : LieSubmodule F H L :=
          { (LieSubalgebra.engel F z).toSubmodule with
            lie_mem := fun {x y} hy => (LieSubalgebra.engel F z).lie_mem (hH_le_Ez x.2) hy }
        let Hsub : LieSubmodule F H E :=
          { (H.toSubmodule).comap E.toSubmodule.subtype with
            lie_mem := fun {x y} hy => H.lie_mem x.2 hy }
        let Q := E ⧸ Hsub
        have hQ_nt : Nontrivial Q := by
          have hlt : H < LieSubalgebra.engel F z := lt_of_le_of_ne hH_le_Ez hne
          obtain ⟨w, hwE, hwH⟩ := IsConcreteLE.exists_of_lt hlt
          refine ⟨⟨LieSubmodule.Quotient.mk' Hsub ⟨w, hwE⟩, 0, fun h0 => hwH ?_⟩⟩
          exact LieSubmodule.Quotient.mk_eq_zero'.mp h0
        have hQ_nil : LieModule.IsNilpotent H Q := by
          rw [LieModule.isNilpotent_iff_forall' (R := F) (L := H) (M := Q)]
          intro x
          have hEx : LieSubalgebra.engel F z ≤ LieSubalgebra.engel F (x : L) := hEz_le_all x.1 x.2
          have hnilE : IsNilpotent (LieModule.toEnd F H E x) := by
            let K : ℕ →o Submodule F E :=
              ⟨fun n => LinearMap.ker ((LieModule.toEnd F H E x) ^ n), fun m n hmn y hy =>
                Module.End.pow_map_zero_of_le hmn hy⟩
            obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance K
            refine ⟨n, ?_⟩
            apply LinearMap.ext
            rintro ⟨y, hyE⟩
            change ((LieModule.toEnd F H E x) ^ n) ⟨y, hyE⟩ = 0
            have hyx : y ∈ LieSubalgebra.engel F (x : L) := hEx hyE
            rw [LieSubalgebra.mem_engel_iff] at hyx
            obtain ⟨m, hm⟩ := hyx
            have hpow : ∀ k (u : E), (((LieModule.toEnd F H E x) ^ k) u : L) =
                ((ad F L (x : L)) ^ k) (u : L) := by
              intro k
              induction k with
              | zero => intro u; rfl
              | succ k ih =>
                intro u
                rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
                exact congrArg (ad F L (x : L)) (ih u)
            have hmE : ((LieModule.toEnd F H E x) ^ m) ⟨y, hyE⟩ = 0 :=
              Subtype.ext ((hpow m ⟨y, hyE⟩).trans hm)
            rcases le_total m n with hmn | hnm
            · exact Module.End.pow_map_zero_of_le hmn hmE
            · have hmem : (⟨y, hyE⟩ : E) ∈ K m := hmE
              rw [← hn m hnm] at hmem
              exact hmem
          rcases hnilE with ⟨n, hn⟩
          refine ⟨n, ?_⟩
          ext q
          obtain ⟨u, rfl⟩ := LieSubmodule.Quotient.surjective_mk' Hsub q
          have hpowQ : ∀ k (v : E), ((LieModule.toEnd F H Q x) ^ k) (LieSubmodule.Quotient.mk' Hsub v) =
              LieSubmodule.Quotient.mk' Hsub (((LieModule.toEnd F H E x) ^ k) v) := by
            intro k
            induction k with
            | zero => intro v; rfl
            | succ k ih =>
              intro v
              rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
              rfl
          rw [hpowQ n u, hn, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
        have htriv_nt := LieModule.nontrivial_max_triv_of_isNilpotent F H Q
        obtain ⟨⟨q, hq⟩, hq0⟩ := exists_ne (0 : LieModule.maxTrivSubmodule F H Q)
        obtain ⟨⟨w, hwE⟩, rfl⟩ := LieSubmodule.Quotient.surjective_mk' Hsub q
        have hw_notH : w ∉ H := fun hwH => hq0 (Subtype.ext (LieSubmodule.Quotient.mk_eq_zero'.mpr hwH))
        have hw_norm : w ∈ H.normalizer := by
          rw [LieSubalgebra.mem_normalizer_iff]
          intro x hx
          have h0 := hq ⟨x, hx⟩
          have hmem : ⁅(x : L), w⁆ ∈ H := LieSubmodule.Quotient.mk_eq_zero'.mp h0
          rw [← lie_skew]
          exact neg_mem hmem
        rw [hCSA.self_normalizing] at hw_norm
        exact hw_notH hw_norm
      refine ⟨⟨z, hH_eq_Ez⟩, fun y hyle => le_antisymm hyle ?_⟩
      have hyH : y ∈ H := hyle (LieSubalgebra.self_mem_engel F y)
      exact LieSubalgebra.le_engel_of_isNilpotent H ⟨y, hyH⟩
    · rintro ⟨⟨z, rfl⟩, hmin⟩
      refine ⟨?_, LieSubalgebra.normalizer_engel F z⟩
      refine LieSubalgebra.isNilpotent_of_forall_le_engel _ ?_
      exact lemma_15_2A hcard (LieSubalgebra.engel F z) z (LieSubalgebra.self_mem_engel F z) le_rfl
        (fun x _ hle => (hmin x hle).ge)
  · obtain ⟨x, hx⟩ := LieAlgebra.exists_isCartanSubalgebra_engel_of_finrank_le_card F L hcard
    exact ⟨LieSubalgebra.engel F x, hx⟩

/-- **Corollary 15.3** (Humphreys §15.3, p. 80): Let `L` be a finite-dimensional semisimple Lie
algebra over an algebraically closed field `F` of characteristic `0`.
1. The Cartan subalgebras of `L` are precisely the maximal toral subalgebras of `L`.
2. Every Cartan subalgebra `H` has the form `H = C_L(s)` for some regular semisimple element `s ∈ L`. -/
theorem corollary_15_3 [CharZero F] [IsAlgClosed F] [FiniteDimensional F L]
    [LieAlgebra.HasTrivialRadical F L] :
    (∀ H : LieSubalgebra F L, H.IsCartanSubalgebra ↔ HumphreysCh2.IsMaximalToral H) ∧
    (∀ H : LieSubalgebra F L, H.IsCartanSubalgebra →
      ∃ s : L, (ad F L s).IsSemisimple ∧ IsRegularElem F s ∧ H = HumphreysCh2.centralizerOfElem s) := by
  haveI : LieAlgebra.IsKilling F L := inferInstance
  have hcard : (Module.finrank F L : Cardinal) ≤ #F :=
    Cardinal.natCast_le_aleph0.trans (Cardinal.infinite_iff.mp inferInstance)
  have hiff : ∀ H : LieSubalgebra F L, H.IsCartanSubalgebra ↔ HumphreysCh2.IsMaximalToral H := by
    intro H
    constructor
    · intro hCSA
      obtain ⟨⟨x, rfl⟩, hmin⟩ := (theorem_15_3 hcard).1 H |>.mp hCSA
      -- Take abstract Jordan decomposition `x = x_n + x_s` in `L`!
      let x_n := TauCeti.LieAlgebra.nilpotentPart F x
      let x_s := TauCeti.LieAlgebra.semisimplePart F x
      have hsum : x_n + x_s = x := TauCeti.LieAlgebra.nilpotentPart_add_semisimplePart F x
      have hcomm : ⁅x_n, x_s⁆ = 0 := TauCeti.LieAlgebra.lie_nilpotentPart_semisimplePart F x
      have hnil : IsNilpotent (ad F L x_n) := TauCeti.LieAlgebra.isNilpotent_ad_nilpotentPart F x
      have hss : (ad F L x_s).IsSemisimple := TauCeti.LieAlgebra.isSemisimple_ad_semisimplePart F x
      have hle_xs : LieSubalgebra.engel F x_s ≤ LieSubalgebra.engel F x := by
        intro y hy
        rw [LieSubalgebra.mem_engel_iff] at hy ⊢
        rcases hy with ⟨m, hm⟩
        rcases hnil with ⟨k, hk⟩
        refine ⟨m + k, ?_⟩
        rw [← hsum, map_add]
        have hcomm_ad : Commute (ad F L x_n) (ad F L x_s) := by
          ext v
          simp only [mul_apply_eq_comp, ad_apply]
          exact sub_eq_zero.mp (by rw [← lie_lie, hcomm, zero_lie])
        rw [hcomm_ad.add_pow, LinearMap.sum_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [mul_apply_eq_comp, mul_apply_eq_comp]
        have hnat : ((↑((m + k).choose i) : Module.End F L) y) = ((m + k).choose i) • y := by simp
        rw [hnat, map_nsmul, map_nsmul]
        by_cases hik : k ≤ i
        · have h0 : ((ad F L x_n) ^ i) = 0 := by
            rw [← Nat.add_sub_of_le hik, pow_add, hk, zero_mul]
          rw [h0, LinearMap.zero_apply, smul_zero]
        · have hmi : m ≤ m + k - i := by omega
          rw [Module.End.pow_map_zero_of_le hmi hm, map_zero, smul_zero]
      have heq_xs : LieSubalgebra.engel F x_s = LieSubalgebra.engel F x := hmin x_s hle_xs
      -- Extend `F ∙ x_s` to a maximal toral subalgebra `T` of `L`!
      have hT_ex : ∃ T : LieSubalgebra F L, HumphreysCh2.IsMaximalToral T ∧ x_s ∈ T := by
        let S : Set ℕ := {d | ∃ T : LieSubalgebra F L, HumphreysCh2.IsToral T ∧ x_s ∈ T ∧
          Module.finrank F L - Module.finrank F T = d}
        have hS_ne : S.Nonempty := by
          let T0 : LieSubalgebra F L :=
            { Submodule.span F {x_s} with
              lie_mem' := fun {a b} ha hb => by
                rcases Submodule.mem_span_singleton.mp ha with ⟨c, rfl⟩
                rcases Submodule.mem_span_singleton.mp hb with ⟨d, rfl⟩
                simp }
          have hT0_toral : HumphreysCh2.IsToral T0 := fun a => by
            rcases Submodule.mem_span_singleton.mp a.2 with ⟨c, hc⟩
            change (ad F L a.1).IsSemisimple
            rw [← hc, map_smul]
            exact Module.End.IsSemisimple_smul c hss
          exact ⟨Module.finrank F L - Module.finrank F T0, T0, hT0_toral,
            Submodule.subset_span (Set.mem_singleton x_s), rfl⟩
        classical
        obtain ⟨T, hTt, hxT, hTd⟩ := Nat.find_spec hS_ne
        refine ⟨T, ⟨hTt, fun T' hT't hle => le_antisymm ?_ hle⟩, hxT⟩
        have hmin_d : Nat.find hS_ne ≤ Module.finrank F L - Module.finrank F T' :=
          Nat.find_min' hS_ne ⟨T', hT't, hle hxT, rfl⟩
        have hfin_le : Module.finrank F T' ≤ Module.finrank F L := Submodule.finrank_le _
        have hfin_le2 : Module.finrank F T ≤ Module.finrank F T' := Submodule.finrank_mono hle
        have hfin_eq : Module.finrank F T = Module.finrank F T' := by omega
        exact (LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_eq hle hfin_eq)).ge
      obtain ⟨T, hTmax, hxT⟩ := hT_ex
      have hT_le : T ≤ LieSubalgebra.engel F x_s := by
        intro t ht
        rw [LieSubalgebra.mem_engel_iff_lie_eq_zero hss.isFinitelySemisimple]
        exact congrArg Subtype.val ((HumphreysCh2.lemma_8_1 T hTmax.1).trivial ⟨x_s, hxT⟩ ⟨t, ht⟩)
      have hT_CSA : T.IsCartanSubalgebra := HumphreysCh2.isCartanSubalgebra_of_isMaximalToral T hTmax
      obtain ⟨⟨w, rfl⟩, -⟩ := (theorem_15_3 hcard).1 T |>.mp hT_CSA
      have heq_T : LieSubalgebra.engel F w = LieSubalgebra.engel F x :=
        hmin w (hT_le.trans heq_xs.le)
      rwa [← heq_T]
    · exact HumphreysCh2.isCartanSubalgebra_of_isMaximalToral H
  refine ⟨hiff, fun H hCSA => ?_⟩
  have hmax : HumphreysCh2.IsMaximalToral H := (hiff H).mp hCSA
  obtain ⟨s, hs⟩ := (HumphreysCh2.exercise_8_7 H hmax).2.1
  have hss : (ad F L s.1).IsSemisimple := hmax.1 s
  have hengel_eq : LieSubalgebra.engel F s.1 = HumphreysCh2.centralizerOfElem s.1 := by
    ext y
    rw [LieSubalgebra.mem_engel_iff_lie_eq_zero hss.isFinitelySemisimple,
      HumphreysCh2.mem_centralizerOfElem_iff]
  refine ⟨s.1, hss, ?_, hs.symm⟩
  rw [IsRegularElem, hengel_eq, hs]
  exact hCSA

end Sec15_3

/-! ## §15.4 Functorial properties (p. 81) -/

section Sec15_4

variable {F L L' : Type*} [Field F] [LieRing L] [LieAlgebra F L] [LieRing L'] [LieAlgebra F L']

/-- **Lemma 15.4A** (Humphreys §15.4, p. 81): Let `φ : L → L'` be a surjective homomorphism of
finite-dimensional Lie algebras over `F` (arbitrary characteristic, `dim L ≤ #F`). If `H` is a
Cartan subalgebra of `L`, then `φ(H)` is a Cartan subalgebra of `L'`. -/
theorem lemma_15_4A [FiniteDimensional F L] [FiniteDimensional F L']
    (hcard : (Module.finrank F L : Cardinal) ≤ #F)
    (φ : L →ₗ⁅F⁆ L') (hφ : Function.Surjective φ)
    (H : LieSubalgebra F L) (hH : H.IsCartanSubalgebra) :
    (H.map φ).IsCartanSubalgebra := by
  have hnil : LieRing.IsNilpotent (H.map φ) := by
    let ψ : H →ₗ⁅F⁆ H.map φ :=
      { toFun := fun x => ⟨φ x.1, (LieSubalgebra.mem_map φ H _).mpr ⟨x.1, x.2, rfl⟩⟩
        map_add' := fun a b => Subtype.ext (map_add φ a.1 b.1)
        map_smul' := fun c a => Subtype.ext (map_smul φ c a.1)
        map_lie' := fun {a b} => Subtype.ext (φ.map_lie a.1 b.1) }
    have hψ_surj : Function.Surjective ψ := fun ⟨y, hy⟩ => by
      rcases (LieSubalgebra.mem_map φ H y).mp hy with ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    have : LieRing.IsNilpotent H := hH.nilpotent
    exact hψ_surj.lieAlgebra_isNilpotent
  refine ⟨hnil, le_antisymm (fun y hy => ?_) (LieSubalgebra.le_normalizer _)⟩
  obtain ⟨⟨z, hz⟩, -⟩ := (theorem_15_3 hcard).1 H |>.mp hH
  let K : LieSubalgebra F L := (H.map φ).comap φ
  have hEz_le_K : LieSubalgebra.engel F z ≤ K := by
    intro w hw
    rw [← hz] at hw
    exact (LieSubalgebra.mem_map φ H _).mpr ⟨w, hw, rfl⟩
  have hK_norm : K.normalizer = K := (lemma_15_2B K).1 z hEz_le_K
  obtain ⟨x, rfl⟩ := hφ y
  have hx_norm : x ∈ K.normalizer := by
    rw [LieSubalgebra.mem_normalizer_iff]
    intro k hk
    change φ ⁅x, k⁆ ∈ H.map φ
    rw [φ.map_lie]
    exact (LieSubalgebra.mem_normalizer_iff (H.map φ) (φ x)).mp hy (φ k) hk
  rw [hK_norm] at hx_norm
  exact hx_norm

/-- **Lemma 15.4B** (Humphreys §15.4, p. 81): Let `φ : L → L'` be a surjective homomorphism of
finite-dimensional Lie algebras over `F` (arbitrary characteristic, `dim L ≤ #F`). Let `H'` be a
Cartan subalgebra of `L'`, and set `K = φ⁻¹(H')`. Then any Cartan subalgebra `H` of `K` (viewed
as a subalgebra of `L`) is also a Cartan subalgebra of `L`. -/
theorem lemma_15_4B [FiniteDimensional F L] [FiniteDimensional F L']
    (hcard : (Module.finrank F L : Cardinal) ≤ #F)
    (φ : L →ₗ⁅F⁆ L') (hφ : Function.Surjective φ)
    (H' : LieSubalgebra F L') (hH' : H'.IsCartanSubalgebra)
    (H : LieSubalgebra F (H'.comap φ)) (hH : H.IsCartanSubalgebra) :
    (H.map (H'.comap φ).incl).IsCartanSubalgebra := by
  let K : LieSubalgebra F L := H'.comap φ
  have hcardK : (Module.finrank F K : Cardinal) ≤ #F :=
    (Nat.cast_le.mpr (Submodule.finrank_le K.toSubmodule)).trans hcard
  have hnil : LieRing.IsNilpotent (H.map K.incl) :=
    (LieSubalgebra.equivMapOfInjective K.incl H Subtype.val_injective).nilpotent_iff_equiv_nilpotent.mp
      hH.nilpotent
  -- Restrict `φ` to a surjection `φK : K →ₗ⁅F⁆ H'`!
  let φK : K →ₗ⁅F⁆ H' :=
    { toFun := fun x => ⟨φ x.1, x.2⟩
      map_add' := fun a b => Subtype.ext (map_add φ a.1 b.1)
      map_smul' := fun c a => Subtype.ext (map_smul φ c a.1)
      map_lie' := fun {a b} => Subtype.ext (φ.map_lie a.1 b.1) }
  have hφK_surj : Function.Surjective φK := fun ⟨y, hy⟩ => by
    obtain ⟨x, rfl⟩ := hφ y
    exact ⟨⟨x, hy⟩, rfl⟩
  have hCSA_img : (H.map φK).IsCartanSubalgebra := lemma_15_4A hcardK φK hφK_surj H hH
  -- Since `H'` is nilpotent, the only CSA of `H'` is `⊤`!
  have himg_top : H.map φK = ⊤ := by
    haveI : LieRing.IsNilpotent H' := hH'.nilpotent
    by_contra hne
    have hlt : H.map φK < ⊤ := lt_top_iff_ne_top.mpr hne
    have hlt_norm := HumphreysCh1.exercise_3_7 (H.map φK) hlt
    rw [hCSA_img.self_normalizing] at hlt_norm
    exact lt_irrefl _ hlt_norm
  refine ⟨hnil, le_antisymm (fun x hx => ?_) (LieSubalgebra.le_normalizer _)⟩
  -- Show `φ x ∈ H'.normalizer = H'`, so `x ∈ K`!
  have hφx_norm : φ x ∈ H'.normalizer := by
    rw [LieSubalgebra.mem_normalizer_iff]
    intro y' hy'
    have hy'_mem : (⟨y', hy'⟩ : H') ∈ H.map φK := by rw [himg_top]; trivial
    rcases (LieSubalgebra.mem_map φK H _).mp hy'_mem with ⟨k, hkH, hkeq⟩
    have hkeq' : φ k.1 = y' := congrArg Subtype.val hkeq
    have hk_in : (k : L) ∈ H.map K.incl := (LieSubalgebra.mem_map K.incl H _).mpr ⟨k, hkH, rfl⟩
    have hbr : ⁅x, (k : L)⁆ ∈ H.map K.incl :=
      (LieSubalgebra.mem_normalizer_iff (H.map K.incl) x).mp hx k.1 hk_in
    rcases (LieSubalgebra.mem_map K.incl H _).mp hbr with ⟨w, -, hw⟩
    rw [← hkeq', ← φ.map_lie, ← hw]
    exact w.2
  rw [hH'.self_normalizing] at hφx_norm
  have hxK : (⟨x, hφx_norm⟩ : K) ∈ H.normalizer := by
    rw [LieSubalgebra.mem_normalizer_iff]
    intro k hkH
    have hk_in : (k : L) ∈ H.map K.incl := (LieSubalgebra.mem_map K.incl H _).mpr ⟨k, hkH, rfl⟩
    have hbr : ⁅x, (k : L)⁆ ∈ H.map K.incl :=
      (LieSubalgebra.mem_normalizer_iff (H.map K.incl) x).mp hx k.1 hk_in
    rcases (LieSubalgebra.mem_map K.incl H _).mp hbr with ⟨w, hwH, hw⟩
    have hweq : w = ⁅(⟨x, hφx_norm⟩ : K), k⁆ := Subtype.ext hw
    rwa [← hweq]
  rw [hH.self_normalizing] at hxK
  exact (LieSubalgebra.mem_map K.incl H _).mpr ⟨⟨x, hφx_norm⟩, hxK, rfl⟩

end Sec15_4

/-! ## §15 Exercises (p. 81) -/

section Sec15_Exercises

/-! ### Exercise 15.1 (FIDELITY HOLD: char-2 counterexample + repaired theorem) -/

/-- **Exercise 15.1 (counterexample to literal arbitrary-characteristic statement)** (Humphreys p. 81):
Section 15 declares arbitrary characteristic (with `F` algebraically closed) unless otherwise
specified, and Exercise 15.1 omits `(char F = 0)`. Over the algebraically closed field
`F = AlgebraicClosure (ZMod 2)`, `sl(2, F)` is nilpotent (`HumphreysCh1.exercise_3_3`), so
`s = 0 ∈ sl(2, F)` is semisimple (both as a matrix and via `ad 0 = 0`) and regular
(`L_0(ad 0) = sl(2, F)` is a Cartan subalgebra), yet its eigenvalues are not distinct
(`minpoly F s.1 = X ≠ X^2 = s.1.charpoly`, and `¬ s.1.charpoly.Separable`). -/
private lemma not_separable_X_sq (K : Type*) [Field K] :
    ¬ ((Polynomial.X : Polynomial K) ^ 2).Separable := by
  intro hsep
  have h1 : Polynomial.X ∣ (Polynomial.X : Polynomial K) ^ 2 :=
    dvd_pow_self (Polynomial.X : Polynomial K) (by norm_num)
  have h2' : Polynomial.X ∣ Polynomial.derivative ((Polynomial.X : Polynomial K) ^ 2) := by
    rw [Polynomial.derivative_pow, Polynomial.derivative_X, mul_one]
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    exact dvd_mul_left (Polynomial.X : Polynomial K) _
  exact Polynomial.not_isUnit_X (hsep.isUnit_of_dvd' h1 h2')

private lemma matrix_single_mul_single_ne {α R : Type*} [Fintype α] [DecidableEq α] [Semiring R]
    {i j k l : α} {a b : R} (h : j ≠ k) :
    Matrix.single i j a * Matrix.single k l b = 0 := by
  ext u v
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases ht : t = j
  · subst ht; simp [Matrix.single_apply, h.symm]
  · simp [Matrix.single_apply, Ne.symm ht]

theorem exercise_15_1_counterexample_charTwo :
    let F := AlgebraicClosure (ZMod 2)
    let s : LieAlgebra.SpecialLinear.sl (Fin 2) F := 0
    (ad F (LieAlgebra.SpecialLinear.sl (Fin 2) F) s).IsSemisimple ∧
    IsRegularElem F s ∧
    minpoly F s.1 ≠ s.1.charpoly ∧
    ¬ s.1.charpoly.Separable := by
  let F := AlgebraicClosure (ZMod 2)
  let s : LieAlgebra.SpecialLinear.sl (Fin 2) F := 0
  have h2 : (2 : F) = 0 := by
    have h2z : (2 : ZMod 2) = 0 := by decide
    rw [← map_ofNat (algebraMap (ZMod 2) F) 2, h2z, map_zero]
  have hnil : LieRing.IsNilpotent (LieAlgebra.SpecialLinear.sl (Fin 2) F) :=
    HumphreysCh1.exercise_3_3 h2
  have hreg : IsRegularElem F s := by
    rw [IsRegularElem, LieSubalgebra.engel_zero]
    exact LieAlgebra.top_isCartanSubalgebra_of_nilpotent
  have hss : (ad F (LieAlgebra.SpecialLinear.sl (Fin 2) F) s).IsSemisimple := by
    change (ad F _ 0).IsSemisimple
    rw [map_zero]
    exact Module.End.isSemisimple_zero
  have hmin : minpoly F (0 : Matrix (Fin 2) (Fin 2) F) = Polynomial.X := by
    refine (minpoly.unique F (0 : Matrix (Fin 2) (Fin 2) F) Polynomial.monic_X (by simp)
      fun q hq_monic hq => ?_).symm
    have hq0 : q.eval 0 = 0 := by
      rw [Polynomial.aeval_eq_sum_range, Finset.sum_eq_single 0] at hq
      · simp only [pow_zero, mul_one, Polynomial.coeff_zero_eq_eval_zero,
          Matrix.algebraMap_eq_diagonal] at hq
        simpa using congrFun (congrFun hq 0) 0
      · intro i _ hi; simp [zero_pow hi]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
    have hdvd : Polynomial.X ∣ q := by
      simpa [sub_zero] using Polynomial.dvd_iff_isRoot.mpr hq0
    exact Polynomial.degree_le_of_dvd hdvd hq_monic.ne_zero
  have hchar : (0 : Matrix (Fin 2) (Fin 2) F).charpoly = Polynomial.X ^ 2 := by
    rw [Matrix.charpoly_zero, Fintype.card_fin]
  have hne : minpoly F s.1 ≠ s.1.charpoly := by
    change minpoly F (0 : Matrix (Fin 2) (Fin 2) F) ≠ (0 : Matrix (Fin 2) (Fin 2) F).charpoly
    rw [hmin, hchar]
    intro heq
    have hd := congrArg Polynomial.natDegree heq
    simp at hd
  have hnotsep : ¬ s.1.charpoly.Separable := by
    change ¬ (0 : Matrix (Fin 2) (Fin 2) F).charpoly.Separable
    rw [hchar]
    exact not_separable_X_sq F
  exact ⟨hss, hreg, hne, hnotsep⟩

/-- **Exercise 15.1 (repaired under sharpest arbitrary-char guard `¬ (ringChar F = 2 ∧ n = 2)`)**
(Humphreys p. 81): Over an algebraically closed field `F` and any `n : ℕ` with
`¬ (ringChar F = 2 ∧ n = 2)`, a diagonalizable (semisimple) matrix `s ∈ sl(n, F)` is regular
(`IsRegularElem s`, i.e., `L_0(ad s)` is a Cartan subalgebra of `sl(n, F)`) if and only if its
eigenvalues are all distinct (equivalently `s.1.charpoly.Separable`, equivalently
`minpoly F s.1 = s.1.charpoly`). -/
theorem exercise_15_1_repaired {F : Type*} [Field F] [IsAlgClosed F]
    {n : ℕ} (hguard : ¬ (ringChar F = 2 ∧ n = 2))
    (s : LieAlgebra.SpecialLinear.sl (Fin n) F)
    (P : (Matrix (Fin n) (Fin n) F)ˣ) (d : Fin n → F)
    (hdiag : (P : Matrix (Fin n) (Fin n) F) * s.1 * (↑(P⁻¹) : Matrix (Fin n) (Fin n) F) =
      Matrix.diagonal d) :
    (IsRegularElem F s ↔ Function.Injective d) ∧
    (Function.Injective d ↔ s.1.charpoly.Separable) ∧
    (Function.Injective d ↔ minpoly F s.1 = s.1.charpoly) := by
  -- Conjugate `sl(n, F)` by `P` to reduce to the diagonal matrix `D = Matrix.diagonal d`!
  let L := LieAlgebra.SpecialLinear.sl (Fin n) F
  let Pval : Matrix (Fin n) (Fin n) F := P.val
  let Pinv : Matrix (Fin n) (Fin n) F := P.inv
  have hP_mul : Pval * Pinv = 1 := P.val_inv
  have hP_inv_mul : Pinv * Pval = 1 := P.inv_val
  have hdiag' : Pval * s.1 * Pinv = Matrix.diagonal d := hdiag
  let conjAut : L ≃ₗ⁅F⁆ L :=
    { toFun := fun X => ⟨Pval * X.1 * Pinv, by
        show Matrix.trace (Pval * X.1 * Pinv) = 0
        rw [Matrix.trace_mul_cycle, hP_inv_mul, Matrix.one_mul]
        exact X.2⟩
      invFun := fun X => ⟨Pinv * X.1 * Pval, by
        show Matrix.trace (Pinv * X.1 * Pval) = 0
        rw [Matrix.trace_mul_cycle, hP_mul, Matrix.one_mul]
        exact X.2⟩
      left_inv := fun X => Subtype.ext (by
        change Pinv * (Pval * X.1 * Pinv) * Pval = X.1
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP_inv_mul, Matrix.one_mul,
          Matrix.mul_assoc, hP_inv_mul, Matrix.mul_one])
      right_inv := fun X => Subtype.ext (by
        change Pval * (Pinv * X.1 * Pval) * Pinv = X.1
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP_mul, Matrix.one_mul,
          Matrix.mul_assoc, hP_mul, Matrix.mul_one])
      map_add' := fun X Y => Subtype.ext (by
        change Pval * (X.1 + Y.1) * Pinv = Pval * X.1 * Pinv + Pval * Y.1 * Pinv
        simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun c X => Subtype.ext (by
        change Pval * (c • X.1) * Pinv = c • (Pval * X.1 * Pinv)
        simp [Matrix.mul_smul])
      map_lie' := fun {X Y} => Subtype.ext (by
        change Pval * (X.1 * Y.1 - Y.1 * X.1) * Pinv =
          (Pval * X.1 * Pinv) * (Pval * Y.1 * Pinv) - (Pval * Y.1 * Pinv) * (Pval * X.1 * Pinv)
        have h1 : (Pval * X.1 * Pinv) * (Pval * Y.1 * Pinv) = Pval * (X.1 * Y.1) * Pinv := by
          calc (Pval * X.1 * Pinv) * (Pval * Y.1 * Pinv)
              = Pval * X.1 * (Pinv * Pval) * Y.1 * Pinv := by simp only [Matrix.mul_assoc]
            _ = Pval * X.1 * 1 * Y.1 * Pinv := by rw [hP_inv_mul]
            _ = Pval * (X.1 * Y.1) * Pinv := by simp only [Matrix.mul_one, Matrix.mul_assoc]
        have h2 : (Pval * Y.1 * Pinv) * (Pval * X.1 * Pinv) = Pval * (Y.1 * X.1) * Pinv := by
          calc (Pval * Y.1 * Pinv) * (Pval * X.1 * Pinv)
              = Pval * Y.1 * (Pinv * Pval) * X.1 * Pinv := by simp only [Matrix.mul_assoc]
            _ = Pval * Y.1 * 1 * X.1 * Pinv := by rw [hP_inv_mul]
            _ = Pval * (Y.1 * X.1) * Pinv := by simp only [Matrix.mul_one, Matrix.mul_assoc]
        rw [h1, h2, Matrix.mul_sub, Matrix.sub_mul]) }
  let D : L := conjAut s
  have hD_val : D.1 = Matrix.diagonal d := hdiag'
  -- `conjAut` carries `engel F s` onto `engel F D`!
  have heng_map : (LieSubalgebra.engel F s).map conjAut.toLieHom = LieSubalgebra.engel F D := by
    ext Y
    rw [LieSubalgebra.mem_map, LieSubalgebra.mem_engel_iff]
    constructor
    · rintro ⟨X, hX, rfl⟩
      rw [LieSubalgebra.mem_engel_iff] at hX
      rcases hX with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hpow : ∀ m (Z : L), ((ad F L D) ^ m) (conjAut Z) = conjAut (((ad F L s) ^ m) Z) := by
        intro m
        induction m with
        | zero => intro Z; rfl
        | succ m ih =>
          intro Z
          rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
          simp only [ad_apply]
          exact (conjAut.map_lie s _).symm
      change ((ad F L D) ^ k) (conjAut X) = 0
      rw [hpow k X, hk, map_zero]
    · intro hY
      refine ⟨conjAut.symm Y, ?_, conjAut.apply_symm_apply Y⟩
      rw [LieSubalgebra.mem_engel_iff]
      rcases hY with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hpow : ∀ m (Z : L), ((ad F L s) ^ m) (conjAut.symm Z) = conjAut.symm (((ad F L D) ^ m) Z) := by
        intro m
        induction m with
        | zero => intro Z; rfl
        | succ m ih =>
          intro Z
          rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
          change ⁅s, conjAut.symm _⁆ = conjAut.symm ⁅conjAut s, _⁆
          rw [conjAut.symm.map_lie, conjAut.symm_apply_apply]
      rw [hpow k Y, hk, map_zero]
  -- `IsRegularElem F s ↔ IsRegularElem F D`!
  have hreg_iff : IsRegularElem F s ↔ IsRegularElem F D := by
    have heq_sub : LieSubalgebra.engel F s ≃ₗ⁅F⁆ LieSubalgebra.engel F D :=
      (LieSubalgebra.equivMapOfInjective conjAut.toLieHom (LieSubalgebra.engel F s) conjAut.injective).trans
        (LieEquiv.ofEq _ _ (by rw [heng_map]))
    constructor <;> intro h
    · exact ⟨heq_sub.nilpotent_iff_equiv_nilpotent.mp h.nilpotent, LieSubalgebra.normalizer_engel F D⟩
    · exact ⟨heq_sub.symm.nilpotent_iff_equiv_nilpotent.mp h.nilpotent, LieSubalgebra.normalizer_engel F s⟩
  -- Compute `engel F D`: `X ∈ engel F D ↔ ∀ i j, d i ≠ d j → X.1 i j = 0`!
  have hD_pow : ∀ (k : ℕ) (X : L) (i j : Fin n),
      (((ad F L D) ^ k) X).1 i j = (d i - d j) ^ k * X.1 i j := by
    intro k
    induction k with
    | zero => intro X i j; simp
    | succ k ih =>
      intro X i j
      rw [pow_succ', mul_apply_eq_comp]
      change (D.1 * (((ad F L D) ^ k) X).1 - (((ad F L D) ^ k) X).1 * D.1) i j = _
      rw [hD_val, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, ih X i j]
      ring
  have hmem_engD : ∀ X : L, X ∈ LieSubalgebra.engel F D ↔ ∀ i j : Fin n, d i ≠ d j → X.1 i j = 0 := by
    intro X
    rw [LieSubalgebra.mem_engel_iff]
    constructor
    · rintro ⟨k, hk⟩ i j hij
      have h0 := congrFun (congrFun (congrArg Subtype.val hk) i) j
      rw [hD_pow k X i j] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero k (sub_ne_zero.mpr hij))
    · intro h
      refine ⟨1, Subtype.ext (Matrix.ext fun i j => ?_)⟩
      rw [hD_pow 1 X i j, pow_one]
      by_cases hij : d i = d j
      · simp [hij]
      · simp [h i j hij]
  -- Part 1: `IsRegularElem F D ↔ Function.Injective d`!
  have hpart1 : IsRegularElem F D ↔ Function.Injective d := by
    constructor
    · intro hreg
      by_contra hnotinj
      have hex : ∃ i j : Fin n, i ≠ j ∧ d i = d j := by
        unfold Function.Injective at hnotinj; push Not at hnotinj
        rcases hnotinj with ⟨i, j, hdij, hij⟩; exact ⟨i, j, hij, hdij⟩
      obtain ⟨i, j, hij, hdij⟩ := hex
      -- Find `h ∈ engel F D` and `e = E_{ij} ∈ engel F D` with `⁅h, e⁆ = c • e` (`c ≠ 0`), contradicting nilpotency!
      have he_mem : LieAlgebra.SpecialLinear.single i j hij (1 : F) ∈ LieSubalgebra.engel F D := by
        rw [hmem_engD]
        intro a b hab
        change Matrix.single i j (1 : F) a b = 0
        by_cases h1 : i = a ∧ j = b
        · rcases h1 with ⟨rfl, rfl⟩; exact absurd hdij hab
        · simp [h1]
      have hnilD : LieRing.IsNilpotent (LieSubalgebra.engel F D) := hreg.nilpotent
      have hkill : ∀ (h : LieSubalgebra.engel F D) (c : F), c ≠ 0 →
          ⁅h.1, LieAlgebra.SpecialLinear.single i j hij (1 : F)⁆ =
            c • LieAlgebra.SpecialLinear.single i j hij (1 : F) → False := by
        intro h c hc hbr
        have had_nil : IsNilpotent (ad F (LieSubalgebra.engel F D) h) :=
          (LieAlgebra.isNilpotent_iff_forall (R := F)).mp hnilD h
        rcases had_nil with ⟨m, hm⟩
        have hpow : ∀ k : ℕ, (((ad F _ h) ^ k) ⟨LieAlgebra.SpecialLinear.single i j hij 1, he_mem⟩ : L) =
            c ^ k • LieAlgebra.SpecialLinear.single i j hij (1 : F) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ', mul_apply_eq_comp]
            change ⁅h.1, (((ad F _ h) ^ k) _ : L)⁆ = _
            rw [ih, lie_smul, hbr, smul_smul, pow_succ, mul_comm]
        have h0 := congrArg Subtype.val (LinearMap.congr_fun hm ⟨LieAlgebra.SpecialLinear.single i j hij 1, he_mem⟩)
        rw [hpow m] at h0
        have hentry := congrFun (congrFun (congrArg Subtype.val h0) i) j
        have hsingle1 : (LieAlgebra.SpecialLinear.single i j hij (1 : F)).1 i j = 1 := by
          change Matrix.single i j (1 : F) i j = 1; simp
        rw [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, hsingle1, mul_one] at hentry
        exact pow_ne_zero m hc hentry
      -- Helper for bracket `[E_{pp} - E_{qq}, E_{ij}]` via `Matrix.single_mul_single`!
      have hsingle_val : (LieAlgebra.SpecialLinear.single i j hij (1 : F)).1 =
          Matrix.single i j (1 : F) := rfl
      have hsub_val : ∀ p q : Fin n, (LieAlgebra.SpecialLinear.singleSubSingle p q (1 : F)).1 =
          Matrix.single p p (1 : F) - Matrix.single q q (1 : F) := fun _ _ => rfl
      -- Case A: `3 ≤ n` — pick `r ∉ {i, j}`, take `h = E_{ii} - E_{rr} ∈ engel F D`, `⁅h, E_{ij}⁆ = 1 • E_{ij}`!
      by_cases hn3 : 3 ≤ n
      · have hex_r : ∃ r : Fin n, r ≠ i ∧ r ≠ j := by
          have hlt : ({i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
            rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin]; omega
          obtain ⟨r, -, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          exact ⟨r, hr.1, hr.2⟩
        obtain ⟨r, hri, hrj⟩ := hex_r
        have hh_mem : LieAlgebra.SpecialLinear.singleSubSingle i r (1 : F) ∈ LieSubalgebra.engel F D := by
          rw [hmem_engD]
          intro a b hab
          have hne : a ≠ b := fun h => hab (by rw [h])
          rw [hsub_val i r, Matrix.sub_apply]
          have h1 : ¬ (i = a ∧ i = b) := fun ⟨u, v⟩ => hne (u.symm.trans v)
          have h2 : ¬ (r = a ∧ r = b) := fun ⟨u, v⟩ => hne (u.symm.trans v)
          simp [Matrix.single_apply, h1, h2]
        refine hkill ⟨LieAlgebra.SpecialLinear.singleSubSingle i r 1, hh_mem⟩ 1 one_ne_zero ?_
        apply Subtype.ext
        change (LieAlgebra.SpecialLinear.singleSubSingle i r (1 : F)).1 *
            (LieAlgebra.SpecialLinear.single i j hij (1 : F)).1 -
            (LieAlgebra.SpecialLinear.single i j hij (1 : F)).1 *
            (LieAlgebra.SpecialLinear.singleSubSingle i r (1 : F)).1 =
          ((1 : F) • LieAlgebra.SpecialLinear.single i j hij (1 : F)).1
        rw [hsub_val i r, hsingle_val, SetLike.val_smul, hsingle_val, one_smul, sub_mul, mul_sub]
        rw [Matrix.single_mul_single_same, matrix_single_mul_single_ne hri,
          matrix_single_mul_single_ne hij.symm, matrix_single_mul_single_ne hrj.symm]
        simp
      · -- Case B: `n = 2` (since `i ≠ j : Fin n` forces `2 ≤ n`!), so `ringChar F ≠ 2`, hence `(2 : F) ≠ 0`!
        have hn2 : n = 2 := by
          have : 2 ≤ n := by
            have := Finset.card_le_univ ({i, j} : Finset (Fin n))
            rw [Finset.card_pair hij, Fintype.card_fin] at this; exact this
          omega
        have h2ne : (2 : F) ≠ 0 := by
          intro h20
          have hch : ringChar F = 2 := by
            have hdvd : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by simpa using h20)
            rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
            · exfalso
              have h10 : ((1 : ℕ) : F) = 0 := (ringChar.spec F 1).mpr (by rw [h1])
              exact (one_ne_zero (α := F)) (by simpa using h10)
            · exact h2
          exact hguard ⟨hch, hn2⟩
        have hh_mem : LieAlgebra.SpecialLinear.singleSubSingle i j (1 : F) ∈ LieSubalgebra.engel F D := by
          rw [hmem_engD]
          intro a b hab
          have hne : a ≠ b := fun h => hab (by rw [h])
          rw [hsub_val i j, Matrix.sub_apply]
          have h1 : ¬ (i = a ∧ i = b) := fun ⟨u, v⟩ => hne (u.symm.trans v)
          have h2 : ¬ (j = a ∧ j = b) := fun ⟨u, v⟩ => hne (u.symm.trans v)
          simp [Matrix.single_apply, h1, h2]
        refine hkill ⟨LieAlgebra.SpecialLinear.singleSubSingle i j 1, hh_mem⟩ 2 h2ne ?_
        apply Subtype.ext
        change (LieAlgebra.SpecialLinear.singleSubSingle i j (1 : F)).1 *
            (LieAlgebra.SpecialLinear.single i j hij (1 : F)).1 -
            (LieAlgebra.SpecialLinear.single i j hij (1 : F)).1 *
            (LieAlgebra.SpecialLinear.singleSubSingle i j (1 : F)).1 =
          ((2 : F) • LieAlgebra.SpecialLinear.single i j hij (1 : F)).1
        rw [hsub_val i j, hsingle_val, SetLike.val_smul, hsingle_val, sub_mul, mul_sub]
        rw [Matrix.single_mul_single_same, matrix_single_mul_single_ne hij.symm,
          matrix_single_mul_single_ne hij.symm, Matrix.single_mul_single_same]
        simp [two_smul]
    · intro hinj
      -- If `d` is injective, `engel F D` consists solely of diagonal matrices, hence is abelian (nilpotent)!
      have hab : IsLieAbelian (LieSubalgebra.engel F D) := ⟨fun X Y => by
        apply Subtype.ext; apply Subtype.ext; ext i j
        have hX : ∀ a b, a ≠ b → X.1.1 a b = 0 := fun a b hab => (hmem_engD X.1).mp X.2 a b (hinj.ne hab)
        have hY : ∀ a b, a ≠ b → Y.1.1 a b = 0 := fun a b hab => (hmem_engD Y.1).mp Y.2 a b (hinj.ne hab)
        change (X.1.1 * Y.1.1 - Y.1.1 * X.1.1) i j = 0
        rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
        by_cases hij : i = j
        · subst hij
          rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
          · ring
          · intro k _ hki; rw [hY i k (Ne.symm hki), zero_mul]
          · intro hi; exact absurd (Finset.mem_univ i) hi
          · intro k _ hki; rw [hX i k (Ne.symm hki), zero_mul]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · rw [Finset.sum_eq_zero, Finset.sum_eq_zero, sub_self]
          · intro k _; by_cases hkj : k = j
            · rw [hkj, hY i j hij, zero_mul]
            · rw [hX k j hkj, mul_zero]
          · intro k _; by_cases hkj : k = j
            · rw [hkj, hX i j hij, zero_mul]
            · rw [hY k j hkj, mul_zero]⟩
      exact ⟨inferInstance, LieSubalgebra.normalizer_engel F D⟩
  -- Parts 2 & 3: `charpoly` and `minpoly` of `s.1` equal those of `Matrix.diagonal d`!
  have hchar_eq : s.1.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (d i)) := by
    have hsim : (Matrix.diagonal d).charpoly = s.1.charpoly := by
      rw [← hdiag', Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hP_inv_mul, Matrix.one_mul]
    rw [← hsim, Matrix.charpoly_diagonal]
  have hmin_eq : minpoly F s.1 = minpoly F (Matrix.diagonal d) := by
    let eAlg : Matrix (Fin n) (Fin n) F ≃ₐ[F] Matrix (Fin n) (Fin n) F :=
      { toFun := fun M => Pval * M * Pinv
        invFun := fun M => Pinv * M * Pval
        left_inv := fun M => by
          dsimp only
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP_inv_mul, Matrix.one_mul,
            Matrix.mul_assoc, hP_inv_mul, Matrix.mul_one]
        right_inv := fun M => by
          dsimp only
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP_mul, Matrix.one_mul,
            Matrix.mul_assoc, hP_mul, Matrix.mul_one]
        map_mul' := fun A B => by
          calc Pval * (A * B) * Pinv = Pval * A * 1 * B * Pinv := by simp only [Matrix.mul_one, Matrix.mul_assoc]
            _ = Pval * A * (Pinv * Pval) * B * Pinv := by rw [hP_inv_mul]
            _ = (Pval * A * Pinv) * (Pval * B * Pinv) := by simp only [Matrix.mul_assoc]
        map_add' := fun A B => by simp [Matrix.mul_add, Matrix.add_mul]
        commutes' := fun c => by
          rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, hP_mul] }
    have h1 := minpoly.algEquiv_eq eAlg s.1
    simpa [eAlg, hdiag'] using h1.symm
  have hpart2 : Function.Injective d ↔ s.1.charpoly.Separable := by
    rw [hchar_eq, Polynomial.separable_prod_X_sub_C_iff]
  have hpart3 : Function.Injective d ↔ minpoly F s.1 = s.1.charpoly := by
    -- Compute `minpoly F (Matrix.diagonal d) = ∏ a ∈ Finset.image d Finset.univ, (X - C a)`!
    classical
    let img : Finset F := Finset.univ.image d
    let q : Polynomial F := ∏ a ∈ img, (Polynomial.X - Polynomial.C a)
    have hq_monic : q.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
    have haev : ∀ p : Polynomial F, Polynomial.aeval (Matrix.diagonal d) p =
        Matrix.diagonal (fun i => p.eval (d i)) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ h1 h2 =>
        rw [map_add, h1, h2]
        ext i j; by_cases hij : i = j <;> simp [hij]
      | monomial k c =>
        rw [Polynomial.aeval_monomial, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_pow,
          Matrix.diagonal_mul_diagonal]
        congr 1; ext i; simp [Polynomial.eval_monomial]
    have hq_eval : Polynomial.aeval (Matrix.diagonal d) q = 0 := by
      rw [haev]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply, q, Polynomial.eval_prod,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact Finset.prod_eq_zero (Finset.mem_image_of_mem d (Finset.mem_univ i)) (sub_self _)
      · simp [hij]
    have hq_min : minpoly F (Matrix.diagonal d) = q := by
      refine (minpoly.unique F (Matrix.diagonal d) hq_monic hq_eval fun p hp_monic hp => ?_).symm
      have hp_root : ∀ a ∈ img, (Polynomial.X - Polynomial.C a) ∣ p := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨i, -, rfl⟩
        rw [Polynomial.dvd_iff_isRoot]
        rw [haev p] at hp
        simpa using congrFun (congrFun hp i) i
      have hdvd : q ∣ p := Finset.prod_dvd_of_coprime
        (fun a _ b _ hab => Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))) hp_root
      exact Polynomial.degree_le_of_dvd hdvd hp_monic.ne_zero
    rw [hmin_eq, hq_min, hchar_eq]
    have hdeg_q : q.natDegree = img.card := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
      simp
    have hdeg_c : (∏ i : Fin n, (Polynomial.X - Polynomial.C (d i))).natDegree = n := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
      simp
    constructor
    · intro hinj
      exact (Finset.prod_image (f := fun a => Polynomial.X - Polynomial.C a) (g := d)
        fun i _ j _ h => hinj h)
    · intro heq
      have hcard_eq : img.card = n := by
        rw [← hdeg_q, heq, hdeg_c]
      have hbij := (Finset.card_image_iff (s := (Finset.univ : Finset (Fin n))) (f := d)).mp
        (by simpa [img] using hcard_eq)
      intro i j hij
      exact hbij (Finset.mem_univ i) (Finset.mem_univ j) hij
  exact ⟨hreg_iff.trans hpart1, hpart2, hpart3⟩

/-- **Exercise 15.1 (`CharZero F` specialization)** (Humphreys p. 81): In characteristic `0`,
a diagonalizable (semisimple) element `s ∈ sl(n, F)` is regular if and only if its eigenvalues
are all distinct (equivalently `s.1.charpoly.Separable`, equivalently `minpoly = charpoly`). -/
theorem exercise_15_1_charZero {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    {n : ℕ} (s : LieAlgebra.SpecialLinear.sl (Fin n) F)
    (P : (Matrix (Fin n) (Fin n) F)ˣ) (d : Fin n → F)
    (hdiag : (P : Matrix (Fin n) (Fin n) F) * s.1 * (↑(P⁻¹) : Matrix (Fin n) (Fin n) F) =
      Matrix.diagonal d) :
    (IsRegularElem F s ↔ Function.Injective d) ∧
    (Function.Injective d ↔ s.1.charpoly.Separable) ∧
    (Function.Injective d ↔ minpoly F s.1 = s.1.charpoly) :=
  exercise_15_1_repaired (fun ⟨h2, _⟩ => by rw [ringChar.eq_zero] at h2; omega) s P d hdiag

/-! ### Exercise 15.2 (p. 81) -/

/-- **Exercise 15.2** (Humphreys p. 81): Let `L` be a finite-dimensional semisimple Lie algebra
over an algebraically closed field `F` of characteristic `0`. Deduce from Exercise 8.7 that the
only solvable Engel subalgebras of `L` are the Cartan subalgebras of `L`. -/
theorem exercise_15_2 {F L : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [LieAlgebra.HasTrivialRadical F L]
    (x : L) :
    (LieSubalgebra.engel F x).IsCartanSubalgebra ↔
      LieAlgebra.IsSolvable (LieSubalgebra.engel F x) := by
  haveI : LieAlgebra.IsKilling F L := inferInstance
  constructor
  · intro hCSA
    haveI : LieRing.IsNilpotent (LieSubalgebra.engel F x) := hCSA.nilpotent
    infer_instance
  · intro hsol
    let x_n := TauCeti.LieAlgebra.nilpotentPart F x
    let x_s := TauCeti.LieAlgebra.semisimplePart F x
    have hsum : x_n + x_s = x := TauCeti.LieAlgebra.nilpotentPart_add_semisimplePart F x
    have hcomm : ⁅x_n, x_s⁆ = 0 := TauCeti.LieAlgebra.lie_nilpotentPart_semisimplePart F x
    have hnil : IsNilpotent (ad F L x_n) := TauCeti.LieAlgebra.isNilpotent_ad_nilpotentPart F x
    have hss : (ad F L x_s).IsSemisimple := TauCeti.LieAlgebra.isSemisimple_ad_semisimplePart F x
    -- `C_L(x_s) = engel F x_s ≤ engel F x`, hence `C_L(x_s)` is solvable!
    have hle_xs : LieSubalgebra.engel F x_s ≤ LieSubalgebra.engel F x := by
      intro y hy
      rw [LieSubalgebra.mem_engel_iff] at hy ⊢
      rcases hy with ⟨m, hm⟩
      rcases hnil with ⟨k, hk⟩
      refine ⟨m + k, ?_⟩
      rw [← hsum, map_add]
      have hcomm_ad : Commute (ad F L x_n) (ad F L x_s) := by
        ext v
        simp only [mul_apply_eq_comp, ad_apply]
        exact sub_eq_zero.mp (by rw [← lie_lie, hcomm, zero_lie])
      rw [hcomm_ad.add_pow, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [mul_apply_eq_comp, mul_apply_eq_comp]
      have hnat : ((↑((m + k).choose i) : Module.End F L) y) = ((m + k).choose i) • y := by simp
      rw [hnat, map_nsmul, map_nsmul]
      by_cases hik : k ≤ i
      · have h0 : ((ad F L x_n) ^ i) = 0 := by rw [← Nat.add_sub_of_le hik, pow_add, hk, zero_mul]
        rw [h0, LinearMap.zero_apply, smul_zero]
      · have hmi : m ≤ m + k - i := by omega
        rw [Module.End.pow_map_zero_of_le hmi hm, map_zero, smul_zero]
    have hcent_eq : HumphreysCh2.centralizerOfElem (F := F) x_s = LieSubalgebra.engel F x_s := by
      ext y
      rw [HumphreysCh2.mem_centralizerOfElem_iff,
        LieSubalgebra.mem_engel_iff_lie_eq_zero hss.isFinitelySemisimple]
    have : LieAlgebra.IsSolvable (LieSubalgebra.engel F x) := hsol
    have hsol_C : LieAlgebra.IsSolvable (HumphreysCh2.centralizerOfElem (F := F) x_s) := by
      let C := HumphreysCh2.centralizerOfElem (F := F) x_s
      let Csub : LieSubalgebra F (LieSubalgebra.engel F x) := C.comap (LieSubalgebra.engel F x).incl
      have hsub_sol : LieAlgebra.IsSolvable Csub :=
        (HumphreysCh1.proposition_3_1_a (F := F)
          (L := ↥(LieSubalgebra.engel F x)) (L' := ↥(LieSubalgebra.engel F x))).1 Csub
      let e : C ≃ₗ⁅F⁆ Csub :=
        { toFun := fun u => ⟨⟨u.1, hle_xs (hcent_eq ▸ u.2)⟩, u.2⟩
          invFun := fun v => ⟨v.1.1, v.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          map_lie' := fun {_ _} => rfl }
      exact (LieAlgebra.solvable_iff_equiv_solvable (R := F) e).mpr hsub_sol
    have : LieAlgebra.IsSolvable (HumphreysCh2.centralizerOfElem (F := F) x_s) := hsol_C
    -- Place `x_s` inside a maximal toral subalgebra `H` (Cor. 15.3 + TauCeti)!
    obtain ⟨H, hH_CSA, hxH⟩ := TauCeti.exists_isCartanSubalgebra_mem_of_isSemisimple_ad hss
    have hHmax : HumphreysCh2.IsMaximalToral H := (corollary_15_3.1 H).mp hH_CSA
    -- By Exercise 8.7, `C_L(x_s)` is reductive (`Rad = Z`); since it is also solvable, it is abelian!
    have hred : HumphreysCh2.IsReductive F (HumphreysCh2.centralizerOfElem (F := F) x_s) :=
      (HumphreysCh2.exercise_8_7 H hHmax).1 ⟨x_s, hxH⟩
    have hrad_top : LieAlgebra.radical F (HumphreysCh2.centralizerOfElem (F := F) x_s) = ⊤ :=
      LieAlgebra.radical_eq_top_of_isSolvable F _
    have hZ_top : LieAlgebra.center F (HumphreysCh2.centralizerOfElem (F := F) x_s) = ⊤ := by
      rw [← hred.radical_eq_center, hrad_top]
    have hC_ab : IsLieAbelian (HumphreysCh2.centralizerOfElem (F := F) x_s) := ⟨fun a b => by
      have ha : a ∈ LieAlgebra.center F (HumphreysCh2.centralizerOfElem (F := F) x_s) := by rw [hZ_top]; trivial
      rw [← lie_skew, ha b, neg_zero]⟩
    -- Since `H ≤ C_L(x_s)` and `C_L(x_s)` is abelian, `C_L(x_s) ≤ C_L(H) = H` (Prop. 8.2)!
    have hH_le_C : H ≤ HumphreysCh2.centralizerOfElem (F := F) x_s := fun h hh =>
      congrArg Subtype.val ((HumphreysCh2.lemma_8_1 H hHmax.1).trivial ⟨x_s, hxH⟩ ⟨h, hh⟩)
    have hC_le_H : HumphreysCh2.centralizerOfElem (F := F) x_s ≤ H := by
      intro y hy
      have hyCH : y ∈ HumphreysCh2.centralizerSubalgebra H := fun h hh =>
        congrArg Subtype.val (hC_ab.trivial ⟨h, hH_le_C hh⟩ ⟨y, hy⟩)
      rwa [← HumphreysCh2.proposition_8_2 H hHmax] at hyCH
    -- Now `x_n ∈ C_L(x_s) = H`, so `ad x_n` is BOTH semisimple AND nilpotent, hence `ad x_n = 0`, hence `x_n = 0`!
    have hxn_H : x_n ∈ H := hC_le_H (by rw [HumphreysCh2.mem_centralizerOfElem_iff, ← lie_skew, hcomm, neg_zero])
    have hxn_ss : (ad F L x_n).IsSemisimple := hHmax.1 ⟨x_n, hxn_H⟩
    have hxn_ad0 : ad F L x_n = 0 := by
      have h1 := (HumphreysCh2.jordanParts_unique (F := F) (x := ad F L x_n) (s := ad F L x_n) (n := 0)
        (add_zero _).symm hxn_ss IsNilpotent.zero (Commute.zero_right _)).1
      have h2 := (HumphreysCh2.jordanParts_unique (F := F) (x := ad F L x_n) (s := 0) (n := ad F L x_n)
        (zero_add _).symm Module.End.isSemisimple_zero hnil (Commute.zero_left _)).1
      exact h1.trans h2.symm
    have hxn_0 : x_n = 0 := by
      have hmem : x_n ∈ LieAlgebra.center F L := fun y => by
        rw [← lie_skew]
        have h0 := LinearMap.congr_fun hxn_ad0 y
        simp only [ad_apply, LinearMap.zero_apply] at h0
        rw [h0, neg_zero]
      have hZ_le : LieAlgebra.center F L ≤ LieAlgebra.radical F L :=
        le_sSup (s := {I : LieIdeal F L | LieAlgebra.IsSolvable I})
          (show LieAlgebra.IsSolvable (LieAlgebra.center F L) from inferInstance)
      have hrad0 : LieAlgebra.radical F L = ⊥ := LieAlgebra.HasTrivialRadical.radical_eq_bot
      have hbot : x_n ∈ (⊥ : LieIdeal F L) := hrad0 ▸ hZ_le hmem
      rwa [LieSubmodule.mem_bot] at hbot
    have hxeq : x = x_s := by rw [← hsum, hxn_0, zero_add]
    rw [hxeq, ← hcent_eq, le_antisymm hC_le_H hH_le_C]
    exact hH_CSA

/-! ### Exercise 15.3 (p. 81) -/

/-- **Exercise 15.3** (Humphreys p. 81): Let `L` be a finite-dimensional semisimple Lie algebra
over an algebraically closed field `F` of characteristic `0`, and let `x ∈ L` be semisimple
(`(ad F L x).IsSemisimple`). Then `x` is regular if and only if `x` lies in a unique Cartan
subalgebra of `L`. -/
theorem exercise_15_3 {F L : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [LieAlgebra.HasTrivialRadical F L]
    (x : L) (hx : (ad F L x).IsSemisimple) :
    IsRegularElem F x ↔ ∃! H : LieSubalgebra F L, H.IsCartanSubalgebra ∧ x ∈ H := by
  haveI : LieAlgebra.IsKilling F L := inferInstance
  have hengel_cent : LieSubalgebra.engel F x = HumphreysCh2.centralizerOfElem x := by
    ext y
    rw [LieSubalgebra.mem_engel_iff_lie_eq_zero hx.isFinitelySemisimple,
      HumphreysCh2.mem_centralizerOfElem_iff]
  constructor
  · intro hreg
    refine ⟨LieSubalgebra.engel F x, ⟨hreg, LieSubalgebra.self_mem_engel F x⟩, fun H ⟨hH, hxH⟩ => ?_⟩
    have hHmax : HumphreysCh2.IsMaximalToral H := (corollary_15_3.1 H).mp hH
    have hH_le : H ≤ LieSubalgebra.engel F x := by
      rw [hengel_cent]
      intro y hy
      exact congrArg Subtype.val ((HumphreysCh2.lemma_8_1 H hHmax.1).trivial ⟨x, hxH⟩ ⟨y, hy⟩)
    have hEmax : HumphreysCh2.IsMaximalToral (LieSubalgebra.engel F x) :=
      (corollary_15_3.1 _).mp hreg
    exact (hHmax.2 (LieSubalgebra.engel F x) hEmax.1 hH_le).symm
  · rintro ⟨H, ⟨hH, hxH⟩, huniq⟩
    have hHmax : HumphreysCh2.IsMaximalToral H := (corollary_15_3.1 H).mp hH
    haveI : H.IsCartanSubalgebra := hH
    haveI : LieModule.IsTriangularizable F H L := HumphreysCh2.isTriangularizable_of_isToral H hHmax.1
    -- Show `∀ α : H.root, α(x) ≠ 0`, which forces `C_L(x) = H`!
    have hα_ne : ∀ α : H.root, α.1 ⟨x, hxH⟩ ≠ 0 := by
      intro α hα0
      obtain ⟨y, hy_mem, hy_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (fun h => Weight.genWeightSpace_ne_bot L α.1 (LieSubmodule.toSubmodule_injective h))
      have hxy : ⁅x, y⁆ = 0 := by
        have := LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hy_mem ⟨x, hxH⟩
        simpa [hα0] using this
      letI : LieAlgebra ℚ L := TauCeti.ratLieAlgebra F L
      have hnily : IsNilpotent (ad F L y) :=
        LieAlgebra.isNilpotent_ad_of_mem_rootSpace H (H.isNonZero_coe_root α) hy_mem
      let σ : L ≃ₗ⁅F⁆ L := TauCeti.expAd y hnily.exists_pow_apply_eq_zero
      have hσx : σ x = x := by
        have hyx : ⁅y, x⁆ = 0 := by rw [← lie_skew, hxy, neg_zero]
        have h2 : ⁅y, ⁅y, x⁆⁆ = 0 := by rw [hyx, lie_zero]
        rw [TauCeti.expAd_apply_of_lie_lie_eq_zero hnily.exists_pow_apply_eq_zero h2, hyx, add_zero]
      -- `H' = σ(H)` is a CSA containing `x`, so `H' = H` by uniqueness!
      let H' : LieSubalgebra F L := H.map σ.toLieHom
      have hH'_CSA : H'.IsCartanSubalgebra :=
        lemma_15_4A (Cardinal.natCast_le_aleph0.trans (Cardinal.infinite_iff.mp inferInstance))
          σ.toLieHom σ.surjective H hH
      have hxH' : x ∈ H' := (LieSubalgebra.mem_map σ.toLieHom H _).mpr ⟨x, hxH, hσx⟩
      have hH'_eq : H' = H := huniq H' ⟨hH'_CSA, hxH'⟩
      -- Pick `h ∈ H` with `α(h) ≠ 0`; then `σ(h) = h - α(h) • y ∈ H' = H`, impossible since `y ∈ L_α \ {0}`!
      have hex_h : ∃ h : H, α.1 h ≠ 0 := by
        by_contra hall; push Not at hall
        exact H.isNonZero_coe_root α (funext hall)
      obtain ⟨h, hαh⟩ := hex_h
      have hyh : ⁅y, (h : L)⁆ = (-α.1 h) • y := by
        rw [← lie_skew, ← LieSubalgebra.coe_bracket_of_module,
          LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hy_mem h, neg_smul]
      have hyyh : ⁅y, ⁅y, (h : L)⁆⁆ = 0 := by rw [hyh, lie_smul, lie_self, smul_zero]
      have hσh : σ (h : L) = (h : L) + (-α.1 h) • y := by
        rw [TauCeti.expAd_apply_of_lie_lie_eq_zero hnily.exists_pow_apply_eq_zero hyyh, hyh]
      have hσh_H : σ (h : L) ∈ H := by
        have hmem' : σ (h : L) ∈ H' := (LieSubalgebra.mem_map σ.toLieHom H _).mpr ⟨h.1, h.2, rfl⟩
        rwa [hH'_eq] at hmem'
      rw [hσh] at hσh_H
      have hy_H : (-α.1 h) • y ∈ H := by
        have := H.sub_mem hσh_H h.2
        simpa using this
      have hy_H' : y ∈ H := by
        have h1 := H.smul_mem (-α.1 h)⁻¹ hy_H
        rwa [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hαh), one_smul] at h1
      -- `y ∈ H ∩ L_α` implies `⁅h, y⁆ = 0` AND `⁅h, y⁆ = α(h) • y`, contradiction!
      have h0 : ⁅(h : L), y⁆ = 0 :=
        congrArg Subtype.val ((HumphreysCh2.lemma_8_1 H hHmax.1).trivial h ⟨y, hy_H'⟩)
      have h1 : ⁅(h : L), y⁆ = (α.1 h) • y := by
        rw [← LieSubalgebra.coe_bracket_of_module]
        exact LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hy_mem h
      rw [h0] at h1
      exact hy_ne0 ((smul_eq_zero.mp h1.symm).resolve_left hαh)
    -- Therefore `C_L(x) = H`!
    have hC_eq_H : HumphreysCh2.centralizerOfElem x = H := by
      refine le_antisymm (fun z hz => ?_) (fun h hh =>
        congrArg Subtype.val ((HumphreysCh2.lemma_8_1 H hHmax.1).trivial ⟨x, hxH⟩ ⟨h, hh⟩))
      -- Decompose `z` in the root space decomposition `L = ⨁_χ L_χ` and apply `ad x`!
      classical
      have htop : (⨆ χ : Weight F H L, (genWeightSpace L χ).toSubmodule) = ⊤ := by
        rw [← LieSubmodule.iSup_toSubmodule, LieModule.iSup_genWeightSpace_eq_top' F H L]; rfl
      have hind : iSupIndep (fun χ : Weight F H L => (genWeightSpace L χ).toSubmodule) :=
        (LieSubmodule.iSupIndep_toSubmodule.mpr (LieModule.iSupIndep_genWeightSpace F H L)).comp
          (fun _ _ h => DFunLike.coe_injective h)
      let fam : Weight F H L → Submodule F L := fun χ => (genWeightSpace L (χ : H → F)).toSubmodule
      let dEquiv : DirectSum (Weight F H L) (fun χ => fam χ) ≃ₗ[F] L :=
        LinearEquiv.ofBijective (DirectSum.coeLinearMap fam)
          ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top fam).mpr ⟨hind, htop⟩)
      let c := dEquiv.symm z
      have hsum_eval : ∀ (s : Finset (Weight F H L))
          (f : Weight F H L → DirectSum (Weight F H L) (fun u => fam u)) (w : Weight F H L),
          (∑ χ ∈ s, f χ) w = ∑ χ ∈ s, (f χ) w := by
        intro s f w
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      have hcz : ∑ χ : Weight F H L, (c χ : L) = z := by
        have hsum_d : ∑ χ : Weight F H L,
            DirectSum.of (fun w : Weight F H L => fam w) χ (c χ) = c := by
          apply DFinsupp.ext
          intro w
          rw [hsum_eval, Finset.sum_eq_single w]
          · exact DirectSum.of_eq_same (β := fun u => fam u) w (c w)
          · intro u _ huw; exact DirectSum.of_eq_of_ne (β := fun u => fam u) u w (c u) huw.symm
          · intro hw; exact absurd (Finset.mem_univ w) hw
        have h1 := congrArg dEquiv hsum_d
        rw [dEquiv.apply_symm_apply] at h1
        change DirectSum.coeLinearMap fam _ = z at h1
        simp only [map_sum, DirectSum.coeLinearMap_of] at h1
        exact h1
      have hxz : ⁅x, z⁆ = 0 := hz
      have hsum_ad : ∑ χ : Weight F H L, (χ ⟨x, hxH⟩) • (c χ : L) = 0 := by
        have h1 : ⁅x, ∑ χ : Weight F H L, (c χ : L)⁆ = 0 := by rw [hcz, hxz]
        rw [← h1]
        have hlie_sum : ∀ (s : Finset (Weight F H L)),
            ⁅x, ∑ χ ∈ s, (c χ : L)⁆ = ∑ χ ∈ s, ⁅x, (c χ : L)⁆ := by
          intro s
          induction s using Finset.induction with
          | empty => simp
          | insert a s ha ih => simp [Finset.sum_insert ha, lie_add, ih]
        rw [hlie_sum]
        refine Finset.sum_congr rfl fun χ _ => ?_
        have hmem := (c χ).2
        have hwt : (c χ : L) ∈ weightSpace L (χ : H → F) := by
          rw [← HumphreysCh2.rootSpace_eq_weightSpace_of_isToral H hHmax.1]; exact hmem
        rw [LieModule.mem_weightSpace] at hwt
        exact (hwt ⟨x, hxH⟩).symm
      have hzero_nz : ∀ χ : Weight F H L, χ.IsNonZero → (c χ : L) = 0 := by
        intro χ hχ
        have hd : ∑ w : Weight F H L,
            DirectSum.of (fun u : Weight F H L => fam u) w (w ⟨x, hxH⟩ • c w) = 0 := by
          apply dEquiv.injective
          rw [map_zero]
          change DirectSum.coeLinearMap fam _ = 0
          simp only [map_sum, DirectSum.coeLinearMap_of, SetLike.val_smul]
          exact hsum_ad
        have h2 := congrArg (fun d => d χ) hd
        rw [hsum_eval, DFinsupp.zero_apply, Finset.sum_eq_single χ] at h2
        · rw [DirectSum.of_eq_same] at h2
          have h4 : χ ⟨x, hxH⟩ • (c χ : L) = 0 := congrArg Subtype.val h2
          have hαx : χ ⟨x, hxH⟩ ≠ 0 := hα_ne ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩⟩
          exact (smul_eq_zero.mp h4).resolve_left hαx
        · intro w _ hw; exact DirectSum.of_eq_of_ne (β := fun u => fam u) w χ _ hw.symm
        · intro h; exact absurd (Finset.mem_univ χ) h
      rw [← hcz]
      refine H.sum_mem fun χ _ => ?_
      by_cases hχ0 : χ.IsZero
      · have hmem : (c χ : L) ∈ (rootSpace H (0 : H → F)).toSubmodule := by
          have hχeq : (χ : H → F) = 0 := hχ0
          rw [← hχeq]
          exact (c χ).2
        rwa [HumphreysCh2.rootSpace_zero_eq_centralizer H hHmax.1,
          ← HumphreysCh2.proposition_8_2 H hHmax] at hmem
      · rw [hzero_nz χ hχ0]; exact H.zero_mem
    rw [IsRegularElem, hengel_cent, hC_eq_H]
    exact hH

/-! ### Exercise 15.4 (p. 81) -/

/-- **Exercise 15.4** (Humphreys p. 81):
1. Every Cartan subalgebra `H` of a Lie algebra `L` (arbitrary characteristic) is maximal
   nilpotent (`∀ K, LieRing.IsNilpotent K → H ≤ K → H = K`).
2. The converse is false over *every* field `F`: in the 2-dimensional nonabelian Lie algebra
   `nonabelianDim2 F`, the 1-dimensional ideal `K = F ∙ x` is nilpotent and maximal nilpotent,
   yet not a Cartan subalgebra (`K.normalizer = ⊤ ≠ K`). -/
theorem exercise_15_4 {F : Type*} [Field F] :
    (∀ {L : Type*} [LieRing L] [LieAlgebra F L] (H : LieSubalgebra F L),
      H.IsCartanSubalgebra →
      ∀ K : LieSubalgebra F L, LieRing.IsNilpotent K → H ≤ K → H = K) ∧
    (∃ K : LieSubalgebra F (HumphreysCh1.nonabelianDim2 F),
      LieRing.IsNilpotent K ∧
      (∀ M : LieSubalgebra F (HumphreysCh1.nonabelianDim2 F),
        LieRing.IsNilpotent M → K ≤ M → K = M) ∧
      ¬ K.IsCartanSubalgebra) := by
  constructor
  · intro L _ _ H hH K hKnil hHK
    by_contra hne
    let HK : LieSubalgebra F K := H.comap K.incl
    have hHK_lt : HK < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      apply hne; apply le_antisymm hHK
      intro x hxK
      have : (⟨x, hxK⟩ : K) ∈ HK := by rw [htop]; trivial
      exact this
    have hlt_norm := HumphreysCh1.exercise_3_7 HK hHK_lt
    obtain ⟨⟨x, hxK⟩, hx_norm, hx_notH⟩ := SetLike.exists_of_lt hlt_norm
    have hx_normL : x ∈ H.normalizer := by
      rw [LieSubalgebra.mem_normalizer_iff]
      intro h hh
      exact (LieSubalgebra.mem_normalizer_iff HK ⟨x, hxK⟩).mp hx_norm ⟨h, hHK hh⟩ hh
    rw [hH.self_normalizing] at hx_normL
    exact hx_notH hx_normL
  · -- Counterexample in `L = nonabelianDim2 F`: `K = F ∙ nonabelianDim2X F`!
    let L := HumphreysCh1.nonabelianDim2 F
    let x := HumphreysCh1.nonabelianDim2X F
    let y := HumphreysCh1.nonabelianDim2Y F
    let K : LieSubalgebra F L :=
      { Submodule.span F {x} with
        lie_mem' := fun {a b} ha hb => by
          rcases Submodule.mem_span_singleton.mp ha with ⟨c, rfl⟩
          rcases Submodule.mem_span_singleton.mp hb with ⟨d, rfl⟩
          simp }
    have hKab : IsLieAbelian K := ⟨fun a b => by
      apply Subtype.ext
      rcases Submodule.mem_span_singleton.mp a.2 with ⟨c, hc⟩
      rcases Submodule.mem_span_singleton.mp b.2 with ⟨d, hd⟩
      change ⁅a.1, b.1⁆ = 0
      rw [← hc, ← hd]; simp⟩
    have hKnil : LieRing.IsNilpotent K := inferInstance
    have hx0 : x ≠ 0 := by intro h0; have := congrArg Prod.snd h0; simp [x, HumphreysCh1.nonabelianDim2X] at this
    have hdimK : Module.finrank F K = 1 := by
      change Module.finrank F (Submodule.span F {x}) = 1
      exact finrank_span_singleton hx0
    have hdimL : Module.finrank F L = 2 := HumphreysCh1.finrank_nonabelianDim2
    refine ⟨K, hKnil, fun M hMnil hKM => ?_, fun hCSA => ?_⟩
    · have hle_M : Module.finrank F K ≤ Module.finrank F M := Submodule.finrank_mono hKM
      have hM_le_L : Module.finrank F M ≤ Module.finrank F L := Submodule.finrank_le _
      by_cases hM2 : Module.finrank F M = 2
      · have hMtop : M = ⊤ := LieSubalgebra.toSubmodule_injective
          (Submodule.eq_top_of_finrank_eq (by
            change Module.finrank F M = Module.finrank F L
            rw [hM2, hdimL]))
        have hLnil : LieRing.IsNilpotent L :=
          (LieSubalgebra.topEquiv (R := F) (L := L)).nilpotent_iff_equiv_nilpotent.mp
            ((LieEquiv.ofEq M ⊤ (by rw [hMtop])).nilpotent_iff_equiv_nilpotent.mp hMnil)
        exact absurd hLnil (HumphreysCh1.exercise_3_5 (F := F)).1.2
      · have hM1 : Module.finrank F M = 1 := by omega
        exact LieSubalgebra.toSubmodule_injective
          (Submodule.eq_of_le_of_finrank_eq hKM (hdimK.trans hM1.symm))
    · -- `y ∈ K.normalizer` (since `[y, x] = -x ∈ K`), yet `y ∉ K`!
      have hy_norm : y ∈ K.normalizer := by
        rw [LieSubalgebra.mem_normalizer_iff]
        intro a ha
        rcases Submodule.mem_span_singleton.mp ha with ⟨c, rfl⟩
        rw [lie_smul, ← lie_skew, HumphreysCh1.lie_nonabelianDim2X_Y, smul_neg]
        exact neg_mem (Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton x)))
      rw [hCSA.self_normalizing] at hy_norm
      rcases Submodule.mem_span_singleton.mp hy_norm with ⟨c, hc⟩
      have h1 := congrArg Prod.fst hc
      change c * (0 : F) = -1 at h1
      simp at h1

/-! ### Exercise 15.6 (p. 81) -/

/-- **Exercise 15.6** (Humphreys p. 81): Let `L` be a finite-dimensional semisimple Lie algebra
over an algebraically closed field `F` of characteristic `0`, and let `L' ≤ L` be a semisimple
subalgebra. Then every Cartan subalgebra `H'` of `L'` lies in some Cartan subalgebra `H` of `L`
(via Exercise 6.9). -/
theorem exercise_15_6 {F L : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [LieAlgebra.HasTrivialRadical F L]
    (L' : LieSubalgebra F L) [LieAlgebra.HasTrivialRadical F L']
    (H' : LieSubalgebra F L') (hH' : H'.IsCartanSubalgebra) :
    ∃ H : LieSubalgebra F L, H.IsCartanSubalgebra ∧ H'.map L'.incl ≤ H := by
  haveI : LieAlgebra.IsKilling F L := inferInstance
  haveI : LieAlgebra.IsKilling F L' := inferInstance
  have hH'max : HumphreysCh2.IsMaximalToral H' := (corollary_15_3.1 H').mp hH'
  -- Every `x ∈ H'` is semisimple in `L'`, hence by Exercise 6.9 its nilpotent part in `L` is `0`,
  -- so `H'.map L'.incl` is a toral subalgebra of `L`!
  have htoral : HumphreysCh2.IsToral (H'.map L'.incl) := by
    intro y
    rcases (LieSubalgebra.mem_map L'.incl H' _).mp y.2 with ⟨x, hxH', hxy⟩
    have hss' : (ad F L' x).IsSemisimple := hH'max.1 ⟨x, hxH'⟩
    have hnil'_0 : TauCeti.LieAlgebra.nilpotentPart F (L := L') x = 0 := by
      have hjd := (TauCeti.LieAlgebra.eq_jordanDecomposition_iff F (L := L') x 0 x).mpr
        ⟨by simp, hss', by simp, by simp⟩
      exact (congrArg Prod.fst hjd).symm
    have hnil_0 : TauCeti.LieAlgebra.nilpotentPart F (L := L) (x : L) = 0 := by
      have h69 := (HumphreysCh2.exercise_6_9 L' x).2
      rw [hnil'_0, ZeroMemClass.coe_zero] at h69
      exact h69.symm
    have hxeq : (x : L) = TauCeti.LieAlgebra.semisimplePart F (L := L) (x : L) := by
      have := TauCeti.LieAlgebra.nilpotentPart_add_semisimplePart F (L := L) (x : L)
      rw [hnil_0, zero_add] at this
      exact this.symm
    change (ad F L y.1).IsSemisimple
    have hyx : y.1 = (x : L) := hxy.symm
    rw [hyx, hxeq]
    exact TauCeti.LieAlgebra.isSemisimple_ad_semisimplePart F (L := L) (x : L)
  -- Extend the toral subalgebra `H'.map L'.incl` to a maximal toral subalgebra `H` of `L`!
  let S : Set ℕ := {d | ∃ T : LieSubalgebra F L, HumphreysCh2.IsToral T ∧ H'.map L'.incl ≤ T ∧
    Module.finrank F L - Module.finrank F T = d}
  have hS_ne : S.Nonempty := ⟨Module.finrank F L - Module.finrank F (H'.map L'.incl),
    H'.map L'.incl, htoral, le_rfl, rfl⟩
  classical
  obtain ⟨H, hHt, hle, hHd⟩ := Nat.find_spec hS_ne
  have hHmax : HumphreysCh2.IsMaximalToral H := ⟨hHt, fun T hTt hHT => le_antisymm (by
    have hmin_d : Nat.find hS_ne ≤ Module.finrank F L - Module.finrank F T :=
      Nat.find_min' hS_ne ⟨T, hTt, hle.trans hHT, rfl⟩
    have hfin_le : Module.finrank F T ≤ Module.finrank F L := Submodule.finrank_le _
    have hfin_le2 : Module.finrank F H ≤ Module.finrank F T := Submodule.finrank_mono hHT
    have hfin_eq : Module.finrank F H = Module.finrank F T := by omega
    exact (LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_eq hHT hfin_eq)).ge) hHT⟩
  exact ⟨H, (corollary_15_3.1 H).mpr hHmax, hle⟩

end Sec15_Exercises

end HumphreysCh4

end
