import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.Lie.AdjointAction.Derivation
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Derivation.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Algebra.Lie.AffineLine
import TauCeti.Algebra.Lie.Derivation.Basic
import TauCeti.Algebra.Lie.GeneralLinear.Basic
import TauCeti.Algebra.Lie.GeneralLinear.Borel
import TauCeti.Algebra.Lie.GeneralLinear.DiagonalCartan
import TauCeti.Algebra.Lie.GeneralLinear.Finrank
import TauCeti.Algebra.Lie.Matrix.Single
import TauCeti.Algebra.Lie.Symplectic.Basic

/-!
# Humphreys, Chapter I, §1 — Definitions and First Examples (pp. 1–5)

Formalization of the definitions, constructions, and main-text assertions of Chapter I, §1
of J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory* (Springer GTM 9,
1972; 3rd printing, revised, 1980):

- **§1.1 (`D1.1a`, `D1.1b`, p. 1):** Lie algebra axioms `(L1)–(L3)`, equivalence of `(L2)` and
  `(L2')` when `char F ≠ 2`, isomorphisms, subalgebras, and 1-dimensional subalgebras `F · x`.
- **§1.2 (`D1.2a`–`D1.2d`, pp. 2–3):** `gl(V)`, `gl(n, F)`, matrix unit bracket `(*)`, the four
  classical families `A_ℓ = sl(ℓ+1, F)`, `C_ℓ = sp(2ℓ, F)`, `B_ℓ = o(2ℓ+1, F)` (with Humphreys's
  literal form `s_B = diag(1, J_D)`), `D_ℓ = o(2ℓ, F)`, their block criteria, standard bases, and
  dimensions (including the `char F = 2` dimension jump for `B_ℓ` and `D_ℓ`), the triangular and
  diagonal subalgebras `t(n, F)`, `n(n, F)`, `d(n, F)`, and the commutator subspace `[H K]`.
- **§1.3 (`D1.3a`, `D1.3b`, p. 4):** Derivations `Der A` of non-associative `F`-algebras, inner
  and outer derivations of `L`, and the adjoint representation `ad : L → Der L`.
- **§1.4 (`D1.4a`, `D1.4b`, pp. 4–5):** Abelian Lie algebras, structure constants `a_{ij}^k` and
  their `(L2)`/`(L3)` characterization, and the classification of Lie algebras of dimension `≤ 2`.
-/

open LieAlgebra LieAlgebra.SpecialLinear LieAlgebra.Symplectic LieAlgebra.Orthogonal
open Matrix Module TauCeti
open scoped Matrix

namespace HumphreysCh1

/-! ## §1.1 The notion of Lie algebra (p. 1) -/

section Sec1_1

variable {F : Type*} [Field F]

/-- **Humphreys §1.1 (p. 1), `(L1) + (L2) ⟹ (L2')`:**
Any bilinear alternating bracket `b : L →ₗ[F] L →ₗ[F] L` (`b x x = 0`) is anticommutative:
`b x y = -b y x`. -/
theorem lie_skew_of_lie_self {L : Type*} [AddCommGroup L] [Module F L]
    (b : L →ₗ[F] L →ₗ[F] L) (hself : ∀ x, b x x = 0) (x y : L) :
    b x y = -b y x := by
  have h := hself (x + y)
  simp only [map_add, LinearMap.add_apply, hself, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- **Humphreys §1.1 (p. 1), `(L2') ⟹ (L2)` when `char F ≠ 2`:**
Over a field of characteristic `≠ 2`, anticommutativity implies `[x, x] = 0`. -/
theorem lie_self_of_lie_skew {L : Type*} [AddCommGroup L] [Module F L]
    (h2 : (2 : F) ≠ 0) (b : L →ₗ[F] L →ₗ[F] L) (hskew : ∀ x y, b x y = -b y x) (x : L) :
    b x x = 0 := by
  have h := hskew x x
  have h2x : (2 : F) • b x x = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr h
  exact (smul_eq_zero.mp h2x).resolve_left h2

/-- In characteristic `2`, `(L2')` does not imply `(L2)`: multiplication on `ZMod 2` is bilinear
and satisfies `x * y = -(y * x)` yet `1 * 1 = 1 ≠ 0`. -/
theorem lie_skew_not_imp_lie_self_charTwo :
    ∃ b : ZMod 2 →ₗ[ZMod 2] ZMod 2 →ₗ[ZMod 2] ZMod 2,
      (∀ x y, b x y = -b y x) ∧ ¬ (∀ x, b x x = 0) := by
  refine ⟨LinearMap.mul (ZMod 2) (ZMod 2), fun x y => ?_, fun h => ?_⟩
  · change x * y = -(y * x)
    rw [mul_comm]
    exact (CharTwo.neg_eq _).symm
  · have := h 1
    change (1 : ZMod 2) * 1 = 0 at this
    simp at this

/-- **Humphreys §1.1 (p. 1):** Any element `x ∈ L` spans a Lie subalgebra `F · x` with trivial
multiplication; when `x ≠ 0`, it is 1-dimensional. -/
def oneDimLieSubalgebra {L : Type*} [LieRing L] [LieAlgebra F L] (x : L) :
    LieSubalgebra F L where
  toSubmodule := F ∙ x
  lie_mem' := by
    intro u v hu hv
    rcases Submodule.mem_span_singleton.mp hu with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hv with ⟨b, rfl⟩
    rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
    exact Submodule.zero_mem _

theorem isLieAbelian_oneDimLieSubalgebra {L : Type*} [LieRing L] [LieAlgebra F L] (x : L) :
    IsLieAbelian (oneDimLieSubalgebra (F := F) x) := by
  constructor
  intro ⟨u, hu⟩ ⟨v, hv⟩
  apply Subtype.ext
  rcases Submodule.mem_span_singleton.mp hu with ⟨a, rfl⟩
  rcases Submodule.mem_span_singleton.mp hv with ⟨b, rfl⟩
  change ⁅a • x, b • x⁆ = 0
  rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

theorem finrank_oneDimLieSubalgebra {L : Type*} [LieRing L] [LieAlgebra F L]
    {x : L} (hx : x ≠ 0) :
    Module.finrank F (oneDimLieSubalgebra (F := F) x) = 1 :=
  finrank_span_singleton hx

end Sec1_1

/-! ## §1.2 Linear Lie algebras and the classical families (pp. 2–3) -/

section Sec1_2

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type*} [Field F]

/-- **Humphreys §1.2 (p. 2), `D1.2a`:** `dim gl(V) = (dim V)^2` for finite-dimensional `V`. -/
theorem finrank_gl (V : Type*) [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    Module.finrank F (Module.End F V) = (Module.finrank F V) ^ 2 := by
  rw [Module.finrank_linearMap, sq]

/-- **Humphreys §1.2 (p. 2), equation `(*)`:** Matrix unit multiplication table in `gl(n, F)`:
`[e_{ij}, e_{kl}] = δ_{jk} e_{il} - δ_{li} e_{kj}`. -/
theorem matrix_unit_bracket {n : Type*} [Fintype n] [DecidableEq n] (i j k l : n) :
    ⁅Matrix.single i j (1 : F), Matrix.single k l (1 : F)⁆ =
      (if j = k then Matrix.single i l (1 : F) else 0) -
        if l = i then Matrix.single k j (1 : F) else 0 := by
  simpa only [one_mul] using Matrix.lie_single_single (R := F) i j k l 1 1

/-! ### Classical family `A_ℓ = sl(ℓ + 1, F)` (p. 2) -/

/-- Index type for Humphreys's standard basis of `sl(ℓ + 1, F)`:
off-diagonal pairs `(i, j)` (`i ≠ j`) together with diagonal indices `i ∈ Fin ℓ` for
`h_i = e_{i,i} - e_{i+1, i+1}`. -/
abbrev SlStdIdx (ℓ : ℕ) : Type :=
  { p : Fin (ℓ + 1) × Fin (ℓ + 1) // p.1 ≠ p.2 } ⊕ Fin ℓ

/-- Humphreys's standard basis elements of `A_ℓ = sl(ℓ + 1, F)` (p. 2):
`e_{ij}` (`i ≠ j`) and `h_i = e_{ii} - e_{i+1, i+1}` (`0 ≤ i < ℓ`). -/
def slStdVec (ℓ : ℕ) (F : Type*) [CommRing F] : SlStdIdx ℓ → sl (Fin (ℓ + 1)) F
  | Sum.inl ⟨⟨i, j⟩, hij⟩ => LieAlgebra.SpecialLinear.single i j hij (1 : F)
  | Sum.inr i => LieAlgebra.SpecialLinear.singleSubSingle i.castSucc i.succ (1 : F)

/-- Auxiliary partial-sum coordinate equivalence for trace-zero vectors `d : Fin (ℓ + 1) → F`:
reconstructs `d` from `f k = ∑_{r ≤ k} d r` via `d j = f j - f (j - 1)`. -/
private def traceZeroDiagOfPartialSum (ℓ : ℕ) (f : Fin ℓ → F) (j : Fin (ℓ + 1)) : F :=
  (if h : j.val < ℓ then f ⟨j.val, h⟩ else 0) -
    (if h : 0 < j.val then f ⟨j.val - 1, by omega⟩ else 0)

private lemma sum_traceZeroDiagOfPartialSum (ℓ : ℕ) (f : Fin ℓ → F) :
    ∑ j : Fin (ℓ + 1), traceZeroDiagOfPartialSum (F := F) ℓ f j = 0 := by
  simp only [traceZeroDiagOfPartialSum, Finset.sum_sub_distrib]
  have h1 : ∑ j : Fin (ℓ + 1), (if h : j.val < ℓ then f ⟨j.val, h⟩ else 0) =
      ∑ k : Fin ℓ, f k := by
    rw [Fin.sum_univ_castSucc]
    simp
  have h2 : ∑ j : Fin (ℓ + 1), (if h : 0 < j.val then f ⟨j.val - 1, by omega⟩ else 0) =
      ∑ k : Fin ℓ, f k := by
    rw [Fin.sum_univ_succ]
    simp
  rw [h1, h2, sub_self]

private lemma partialSum_traceZeroDiagOfPartialSum (ℓ : ℕ) (f : Fin ℓ → F) (k : Fin ℓ) :
    ∑ r : Fin (ℓ + 1) with r.val ≤ k.val, traceZeroDiagOfPartialSum (F := F) ℓ f r = f k := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero =>
    have hset : Finset.filter (fun r : Fin (ℓ + 1) => r.val ≤ 0) Finset.univ = {0} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, Fin.val_zero]; omega
    rw [hset, Finset.sum_singleton]
    simp only [traceZeroDiagOfPartialSum, Fin.val_zero, hk, ↓reduceDIte, lt_self_iff_false,
      sub_zero]
  | succ k ih =>
    have hk' : k < ℓ := by omega
    let r0 : Fin (ℓ + 1) := ⟨k + 1, by omega⟩
    have hset : Finset.filter (fun r : Fin (ℓ + 1) => r.val ≤ k + 1) Finset.univ =
        insert r0 (Finset.filter (fun r : Fin (ℓ + 1) => r.val ≤ k) Finset.univ) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, r0]
      omega
    have hnot : r0 ∉ Finset.filter (fun r : Fin (ℓ + 1) => r.val ≤ k) Finset.univ := by
      simp [r0]
    rw [hset, Finset.sum_insert hnot, ih hk']
    simp [traceZeroDiagOfPartialSum, r0, hk]

private lemma traceZeroDiagOfPartialSum_partialSum (ℓ : ℕ) (d : Fin (ℓ + 1) → F)
    (hd : ∑ j : Fin (ℓ + 1), d j = 0) (j : Fin (ℓ + 1)) :
    traceZeroDiagOfPartialSum (F := F) ℓ
      (fun k => ∑ r : Fin (ℓ + 1) with r.val ≤ k.val, d r) j = d j := by
  unfold traceZeroDiagOfPartialSum
  by_cases hlt : j.val < ℓ
  · simp only [hlt, ↓reduceDIte]
    by_cases hpos : 0 < j.val
    · simp only [hpos, ↓reduceDIte]
      have hset : Finset.filter (fun r : Fin (ℓ + 1) => r.val ≤ j.val) Finset.univ =
          insert j (Finset.filter (fun r : Fin (ℓ + 1) => r.val ≤ j.val - 1) Finset.univ) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot : j ∉ Finset.filter (fun r : Fin (ℓ + 1) => r.val ≤ j.val - 1) Finset.univ := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hset, Finset.sum_insert hnot]
      ring
    · simp only [hpos, ↓reduceDIte, sub_zero]
      have hj0 : j.val = 0 := by omega
      have hset : Finset.filter (fun r : Fin (ℓ + 1) => r.val ≤ j.val) Finset.univ = {j} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, hj0]; omega
      rw [hset, Finset.sum_singleton]
  · simp only [hlt, ↓reduceDIte, zero_sub]
    have hjℓ : j.val = ℓ := by omega
    by_cases hpos : 0 < j.val
    · simp only [hpos, ↓reduceDIte]
      have hset : (Finset.univ : Finset (Fin (ℓ + 1))) =
          insert j (Finset.filter (fun r : Fin (ℓ + 1) => r.val ≤ j.val - 1) Finset.univ) := by
        ext r; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
          Fin.ext_iff, true_iff]; omega
      have hnot : j ∉ Finset.filter (fun r : Fin (ℓ + 1) => r.val ≤ j.val - 1) Finset.univ := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hsum : d j + ∑ r : Fin (ℓ + 1) with r.val ≤ j.val - 1, d r = 0 := by
        rw [← Finset.sum_insert hnot, ← hset]; exact hd
      linear_combination -hsum
    · simp only [hpos, ↓reduceDIte, neg_zero]
      have hℓ0 : ℓ = 0 := by omega
      subst hℓ0
      have hj0 : j = 0 := Fin.ext (by omega)
      subst hj0
      simpa using hd.symm

/-- Coordinate linear equivalence `sl(ℓ + 1, F) ≃ₗ[F] (SlStdIdx ℓ → F)` matching Humphreys's
standard basis `{e_{ij} (i ≠ j), h_i = e_{ii} - e_{i+1, i+1}}` (p. 2). -/
def slStdCoordEquiv (ℓ : ℕ) (F : Type*) [Field F] :
    sl (Fin (ℓ + 1)) F ≃ₗ[F] (SlStdIdx ℓ → F) where
  toFun A idx :=
    match idx with
    | Sum.inl ⟨⟨i, j⟩, _⟩ => (A : Matrix _ _ F) i j
    | Sum.inr k => ∑ r : Fin (ℓ + 1) with r.val ≤ k.val, (A : Matrix _ _ F) r r
  map_add' A B := by
    ext idx
    cases idx with
    | inl p => rfl
    | inr k => simp [Finset.sum_add_distrib]
  map_smul' c A := by
    ext idx
    cases idx with
    | inl p => rfl
    | inr k => simp [Finset.mul_sum]
  invFun f :=
    ⟨Matrix.of fun i j =>
      if h : i = j then traceZeroDiagOfPartialSum ℓ (fun k => f (Sum.inr k)) i
      else f (Sum.inl ⟨(i, j), h⟩), by
      rw [LieAlgebra.SpecialLinear.mem_sl_iff, Matrix.trace]
      simp [sum_traceZeroDiagOfPartialSum]⟩
  left_inv A := by
    apply Subtype.ext
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.of_apply, ↓reduceDIte]
      have htr : ∑ r : Fin (ℓ + 1), A.1 r r = 0 := by
        simpa [Matrix.trace] using LieAlgebra.SpecialLinear.mem_sl_iff.mp A.2
      exact traceZeroDiagOfPartialSum_partialSum ℓ (fun r => A.1 r r) htr i
    · simp [h]
  right_inv f := by
    ext idx
    cases idx with
    | inl p => rcases p with ⟨⟨i, j⟩, hij⟩; simp [hij]
    | inr k =>
      simpa using partialSum_traceZeroDiagOfPartialSum ℓ (fun m => f (Sum.inr m)) k

/-- **Humphreys §1.2 (p. 2):** The standard basis `{e_{ij} (i ≠ j), h_i = e_{ii} - e_{i+1,i+1}}`
of `A_ℓ = sl(ℓ + 1, F)` over an arbitrary field `F`. -/
noncomputable def slStdBasis (ℓ : ℕ) (F : Type*) [Field F] :
    Module.Basis (SlStdIdx ℓ) F (sl (Fin (ℓ + 1)) F) :=
  Module.Basis.ofEquivFun (slStdCoordEquiv ℓ F)

/-- Each basis element of `slStdBasis ℓ F` is literally `slStdVec ℓ F idx`. -/
theorem slStdBasis_apply (ℓ : ℕ) (idx : SlStdIdx ℓ) :
    slStdBasis ℓ F idx = slStdVec ℓ F idx := by
  have h1 : slStdBasis ℓ F idx = (slStdCoordEquiv ℓ F).symm (Pi.single idx 1) := by
    apply (slStdCoordEquiv ℓ F).injective
    ext j
    simp [slStdBasis, Pi.single_apply, eq_comm]
  rw [h1]
  apply Subtype.ext
  ext i j
  cases idx with
  | inl p =>
    rcases p with ⟨⟨a, b⟩, hab⟩
    by_cases hij : i = j
    · subst hij
      have hnot : ¬ (a = i ∧ b = i) := fun ⟨h1, h2⟩ => hab (h1.trans h2.symm)
      simp [slStdCoordEquiv, slStdVec, traceZeroDiagOfPartialSum, hnot]
    · simp only [slStdCoordEquiv, LinearEquiv.coe_symm_mk, Matrix.of_apply, hij, ↓reduceDIte,
        Pi.single_apply, Sum.inl.injEq, Subtype.mk.injEq, Prod.mk.injEq, slStdVec, val_single,
        Matrix.single_apply]
      by_cases h : (i = a ∧ j = b)
      · rcases h with ⟨rfl, rfl⟩; simp
      · have h' : ¬ (a = i ∧ b = j) := fun ⟨h1, h2⟩ => h ⟨h1.symm, h2.symm⟩
        simp [h, h']
  | inr k =>
    by_cases hij : i = j
    · subst hij
      simp only [slStdCoordEquiv, LinearEquiv.coe_symm_mk, Matrix.of_apply, ↓reduceDIte,
        traceZeroDiagOfPartialSum, Pi.single_apply, Sum.inr.injEq, slStdVec, val_singleSubSingle,
        Matrix.sub_apply, Matrix.single_apply, and_self]
      congr 1
      · by_cases hlt : i.val < ℓ
        · simp only [hlt, ↓reduceDIte]
          by_cases hk : (⟨i.val, hlt⟩ : Fin ℓ) = k
          · subst hk; simp
          · have hne : k.castSucc ≠ i := fun h => hk (Fin.ext (congrArg Fin.val h).symm)
            simp [hk, hne]
        · simp only [hlt, ↓reduceDIte]
          have hne : k.castSucc ≠ i := fun h => hlt (h ▸ k.isLt)
          simp [hne]
      · by_cases hpos : 0 < i.val
        · simp only [hpos, ↓reduceDIte]
          by_cases hk : (⟨i.val - 1, by omega⟩ : Fin ℓ) = k
          · subst hk
            have heq : (⟨i.val - 1, by omega⟩ : Fin ℓ).succ = i := Fin.ext (by simp; omega)
            simp [heq]
          · have hne : k.succ ≠ i := fun h => hk (Fin.ext (by
              have hval := congrArg Fin.val h
              simp only [Fin.val_succ] at hval
              change i.val - 1 = k.val
              omega))
            simp [hk, hne]
        · simp only [hpos, ↓reduceDIte]
          have hne : k.succ ≠ i := fun h => by
            have hval := congrArg Fin.val h
            simp only [Fin.val_succ] at hval
            omega
          simp [hne]
    · simp only [slStdCoordEquiv, LinearEquiv.coe_symm_mk, Matrix.of_apply, hij, ↓reduceDIte,
        Pi.single_apply, reduceCtorEq, ↓reduceIte, slStdVec, val_singleSubSingle,
        Matrix.sub_apply, Matrix.single_apply]
      have h1 : ¬ (k.castSucc = i ∧ k.castSucc = j) := fun ⟨a1, a2⟩ => hij (a1.symm.trans a2)
      have h2 : ¬ (k.succ = i ∧ k.succ = j) := fun ⟨a1, a2⟩ => hij (a1.symm.trans a2)
      simp [h1, h2]

/-- **Humphreys §1.2 (p. 2):** `dim sl(ℓ + 1, F) = (ℓ + 1)^2 - 1`. -/
theorem finrank_sl_succ (ℓ : ℕ) :
    Module.finrank F (sl (Fin (ℓ + 1)) F) = (ℓ + 1) ^ 2 - 1 := by
  simp [TauCeti.finrank_sl F (Fin (ℓ + 1))]

/-! ### Classical family `C_ℓ = sp(2ℓ, F)` (pp. 2–3) -/

/-- **Humphreys §1.2 (p. 3):** Block matrix criterion for `sp(2ℓ, F)`:
`[[m, n], [p, q]] ∈ sp(2ℓ, F) ↔ nᵀ = n ∧ pᵀ = p ∧ mᵀ = -q`. Holds in every characteristic. -/
theorem mem_sp_fromBlocks_iff {ℓ : ℕ} (m n p q : Matrix (Fin ℓ) (Fin ℓ) F) :
    Matrix.fromBlocks m n p q ∈ sp (Fin ℓ) F ↔ nᵀ = n ∧ pᵀ = p ∧ mᵀ = -q := by
  rw [LieAlgebra.Symplectic.mem_sp]
  simp only [Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_neg, Matrix.mul_zero, Matrix.mul_one, Matrix.zero_mul, Matrix.one_mul,
    Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add, Matrix.fromBlocks_inj, neg_neg]
  constructor
  · rintro ⟨hp, hmq, hqm, hn⟩
    refine ⟨neg_inj.mp hn, hp, ?_⟩
    have := congrArg Matrix.transpose hqm
    simpa [neg_eq_iff_eq_neg] using this.symm
  · rintro ⟨hn, hp, hmq⟩
    refine ⟨hp, by rw [hmq, neg_neg], ?_, by rw [hn]⟩
    have := congrArg Matrix.transpose hmq
    simpa [neg_eq_iff_eq_neg] using this.symm

/-- **Humphreys §1.2 (p. 3):** Every matrix in `sp(2ℓ, F)` has trace zero. -/
theorem trace_eq_zero_of_mem_sp_humphreys {ℓ : ℕ} {x : Matrix (Fin ℓ ⊕ Fin ℓ) (Fin ℓ ⊕ Fin ℓ) F}
    (hx : x ∈ sp (Fin ℓ) F) : x.trace = 0 :=
  LieAlgebra.Symplectic.trace_eq_zero_of_mem_sp hx

/-- Index type for Humphreys's standard basis of `sp(2ℓ, F)` (p. 3):
- `inl (i, j)` (`ℓ²` elements): `e_{ij} - e_{ℓ+j, ℓ+i}`
- `inr (inl (i, j))` with `i ≤ j` (`ℓ(ℓ+1)/2` elements): symmetric `n` block
- `inr (inr (i, j))` with `i ≤ j` (`ℓ(ℓ+1)/2` elements): symmetric `p` block. -/
abbrev SpStdIdx (ℓ : ℕ) : Type :=
  (Fin ℓ × Fin ℓ) ⊕ { p : Fin ℓ × Fin ℓ // p.1 ≤ p.2 } ⊕ { p : Fin ℓ × Fin ℓ // p.1 ≤ p.2 }

/-- Humphreys's standard basis matrices for `C_ℓ = sp(2ℓ, F)` (p. 3). -/
def spStdMat (ℓ : ℕ) (F : Type*) [CommRing F] :
    SpStdIdx ℓ → Matrix (Fin ℓ ⊕ Fin ℓ) (Fin ℓ ⊕ Fin ℓ) F
  | Sum.inl (i, j) =>
      Matrix.single (Sum.inl i) (Sum.inl j) (1 : F) -
        Matrix.single (Sum.inr j) (Sum.inr i) (1 : F)
  | Sum.inr (Sum.inl ⟨(i, j), _⟩) =>
      if i = j then Matrix.single (Sum.inl i) (Sum.inr i) (1 : F)
      else Matrix.single (Sum.inl i) (Sum.inr j) (1 : F) +
        Matrix.single (Sum.inl j) (Sum.inr i) (1 : F)
  | Sum.inr (Sum.inr ⟨(i, j), _⟩) =>
      if i = j then Matrix.single (Sum.inr i) (Sum.inl i) (1 : F)
      else Matrix.single (Sum.inr i) (Sum.inl j) (1 : F) +
        Matrix.single (Sum.inr j) (Sum.inl i) (1 : F)

/-- Construct a symmetric `ℓ × ℓ` matrix from upper-triangular coordinates `i ≤ j`. -/
private def symMatrixOf (ℓ : ℕ) (g : { p : Fin ℓ × Fin ℓ // p.1 ≤ p.2 } → F) :
    Matrix (Fin ℓ) (Fin ℓ) F :=
  Matrix.of fun i j => if h : i ≤ j then g ⟨(i, j), h⟩ else g ⟨(j, i), le_of_not_ge h⟩

private lemma symMatrixOf_transpose {F : Type*} (ℓ : ℕ)
    (g : { p : Fin ℓ × Fin ℓ // p.1 ≤ p.2 } → F) :
    (symMatrixOf ℓ g)ᵀ = symMatrixOf ℓ g := by
  ext i j
  simp only [Matrix.transpose_apply, symMatrixOf, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [not_le.mpr hij, le_of_lt hij]
  · simp
  · simp [le_of_lt hji, not_le.mpr hji]

/-- Coordinate linear equivalence `sp(2ℓ, F) ≃ₗ[F] (SpStdIdx ℓ → F)`, valid in all characteristics. -/
def spCoordEquiv (ℓ : ℕ) (F : Type*) [Field F] : sp (Fin ℓ) F ≃ₗ[F] (SpStdIdx ℓ → F) where
  toFun A idx :=
    match idx with
    | Sum.inl (i, j) => A.1 (Sum.inl i) (Sum.inl j)
    | Sum.inr (Sum.inl ⟨(i, j), _⟩) => A.1 (Sum.inl i) (Sum.inr j)
    | Sum.inr (Sum.inr ⟨(i, j), _⟩) => A.1 (Sum.inr i) (Sum.inl j)
  map_add' A B := by ext idx; rcases idx with ⟨i, j⟩ | ⟨⟨⟨i, j⟩, _⟩⟩ | ⟨⟨⟨i, j⟩, _⟩⟩ <;> rfl
  map_smul' c A := by ext idx; rcases idx with ⟨i, j⟩ | ⟨⟨⟨i, j⟩, _⟩⟩ | ⟨⟨⟨i, j⟩, _⟩⟩ <;> rfl
  invFun f :=
    let m : Matrix (Fin ℓ) (Fin ℓ) F := Matrix.of fun i j => f (Sum.inl (i, j))
    let n : Matrix (Fin ℓ) (Fin ℓ) F := symMatrixOf ℓ (fun p => f (Sum.inr (Sum.inl p)))
    let p : Matrix (Fin ℓ) (Fin ℓ) F := symMatrixOf ℓ (fun q => f (Sum.inr (Sum.inr q)))
    ⟨Matrix.fromBlocks m n p (-mᵀ), (mem_sp_fromBlocks_iff m n p (-mᵀ)).mpr
      ⟨symMatrixOf_transpose ℓ _, symMatrixOf_transpose ℓ _, by simp⟩⟩
  left_inv A := by
    have hA : A.1 = Matrix.fromBlocks A.1.toBlocks₁₁ A.1.toBlocks₁₂
        A.1.toBlocks₂₁ A.1.toBlocks₂₂ := (Matrix.fromBlocks_toBlocks A.1).symm
    have ⟨hn, hp, hmq⟩ := (mem_sp_fromBlocks_iff (F := F) A.1.toBlocks₁₁ A.1.toBlocks₁₂
      A.1.toBlocks₂₁ A.1.toBlocks₂₂).mp (hA ▸ A.2)
    apply Subtype.ext
    ext a b
    rcases a with i | i <;> rcases b with j | j
    · rfl
    · simp only [Matrix.fromBlocks_apply₁₂, symMatrixOf, Matrix.of_apply]
      split_ifs with hij
      · rfl
      · simpa [Matrix.toBlocks₁₂] using congrFun (congrFun hn i) j
    · simp only [Matrix.fromBlocks_apply₂₁, symMatrixOf, Matrix.of_apply]
      split_ifs with hij
      · rfl
      · simpa [Matrix.toBlocks₂₁] using congrFun (congrFun hp i) j
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.transpose_apply,
        Matrix.of_apply]
      have hq := congrFun (congrFun hmq i) j
      simpa [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, neg_eq_iff_eq_neg] using hq
  right_inv f := by
    ext idx
    rcases idx with ⟨i, j⟩ | ⟨⟨⟨i, j⟩, hij⟩⟩ | ⟨⟨⟨i, j⟩, hij⟩⟩
    · rfl
    · simp [symMatrixOf, hij]
    · simp [symMatrixOf, hij]

/-- **Humphreys §1.2 (p. 3):** Standard basis of `C_ℓ = sp(2ℓ, F)`, valid in all characteristics. -/
noncomputable def spStdBasis (ℓ : ℕ) (F : Type*) [Field F] :
    Module.Basis (SpStdIdx ℓ) F (sp (Fin ℓ) F) :=
  Module.Basis.ofEquivFun (spCoordEquiv ℓ F)

/-- Each basis vector of `spStdBasis ℓ F` has matrix literally equal to `spStdMat ℓ F idx`. -/
theorem coe_spStdBasis_apply (ℓ : ℕ) (idx : SpStdIdx ℓ) :
    (spStdBasis ℓ F idx : Matrix (Fin ℓ ⊕ Fin ℓ) (Fin ℓ ⊕ Fin ℓ) F) = spStdMat ℓ F idx := by
  have h1 : spStdBasis ℓ F idx = (spCoordEquiv ℓ F).symm (Pi.single idx 1) := by
    apply (spCoordEquiv ℓ F).injective
    ext j
    simp [spStdBasis, Pi.single_apply, eq_comm]
  rw [h1]
  ext a b
  cases idx with
  | inl ij =>
    rcases ij with ⟨u, v⟩
    rcases a with i | i <;> rcases b with j | j
    · simp only [spCoordEquiv, LinearEquiv.coe_symm_mk, Matrix.fromBlocks_apply₁₁, Matrix.of_apply,
        Pi.single_apply, Sum.inl.injEq, Prod.mk.injEq, spStdMat, Matrix.sub_apply,
        Matrix.single_apply, reduceCtorEq, and_self, ↓reduceIte, sub_zero]
      by_cases h : i = u ∧ j = v
      · rcases h with ⟨rfl, rfl⟩; simp
      · have h' : ¬ (u = i ∧ v = j) := fun ⟨h1, h2⟩ => h ⟨h1.symm, h2.symm⟩
        simp [h, h']
    · simp [spCoordEquiv, symMatrixOf, spStdMat]
    · simp [spCoordEquiv, symMatrixOf, spStdMat]
    · simp only [spCoordEquiv, LinearEquiv.coe_symm_mk, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply,
        Matrix.transpose_apply, Matrix.of_apply, Pi.single_apply, Sum.inl.injEq, Prod.mk.injEq,
        spStdMat, Matrix.sub_apply, Matrix.single_apply, reduceCtorEq, and_self, ↓reduceIte,
        zero_sub, Sum.inr.injEq]
      by_cases h : j = u ∧ i = v
      · rcases h with ⟨rfl, rfl⟩; simp
      · have h' : ¬ (v = i ∧ u = j) := fun ⟨h1, h2⟩ => h ⟨h2.symm, h1.symm⟩
        simp [h, h']
  | inr rest =>
    cases rest with
    | inl p =>
      rcases p with ⟨⟨u, v⟩, huv⟩
      rcases a with i | i <;> rcases b with j | j
      · by_cases heq : u = v <;> simp [spCoordEquiv, spStdMat, heq]
      · simp only [spCoordEquiv, LinearEquiv.coe_symm_mk, Matrix.fromBlocks_apply₁₂, symMatrixOf,
          Matrix.of_apply, Pi.single_apply, Sum.inr.injEq, Sum.inl.injEq, Subtype.mk.injEq,
          Prod.mk.injEq, spStdMat]
        by_cases heq : u = v
        · subst heq
          by_cases h1 : i ≤ j
          · simp only [h1, ↓reduceDIte, ↓reduceIte, Matrix.single_apply, Sum.inl.injEq,
              Sum.inr.injEq]
            by_cases h2 : i = u ∧ j = u
            · rcases h2 with ⟨rfl, rfl⟩; simp
            · have hnot : ¬ (u = i ∧ u = j) := fun ⟨a1, a2⟩ => h2 ⟨a1.symm, a2.symm⟩
              simp [h2, hnot]
          · simp only [h1, ↓reduceDIte, ↓reduceIte, Matrix.single_apply, Sum.inl.injEq,
              Sum.inr.injEq]
            have hne : i ≠ j := fun h => h1 (le_of_eq h)
            have hnot1 : ¬ (j = u ∧ i = u) := fun ⟨a1, a2⟩ => hne (a2.trans a1.symm)
            have hnot2 : ¬ (u = i ∧ u = j) := fun ⟨a1, a2⟩ => hne (a1.symm.trans a2)
            simp [hnot1, hnot2]
        · simp only [heq, ↓reduceIte, Matrix.add_apply, Matrix.single_apply, Sum.inl.injEq,
            Sum.inr.injEq]
          by_cases h1 : i ≤ j
          · simp only [h1, ↓reduceDIte]
            by_cases h2 : i = u ∧ j = v
            · rcases h2 with ⟨rfl, rfl⟩; simp [Ne.symm heq]
            · have hnot1 : ¬ (u = i ∧ v = j) := fun ⟨a1, a2⟩ => h2 ⟨a1.symm, a2.symm⟩
              have hnot2 : ¬ (v = i ∧ u = j) := fun ⟨a1, a2⟩ =>
                heq (le_antisymm huv (a2 ▸ a1 ▸ h1))
              simp [h2, hnot1, hnot2]
          · simp only [h1, ↓reduceDIte]
            by_cases h2 : j = u ∧ i = v
            · rcases h2 with ⟨rfl, rfl⟩; simp [heq]
            · have hnot1 : ¬ (u = i ∧ v = j) := fun ⟨a1, a2⟩ => h1 (a1 ▸ a2 ▸ huv)
              have hnot2 : ¬ (v = i ∧ u = j) := fun ⟨a1, a2⟩ => h2 ⟨a2.symm, a1.symm⟩
              simp [h2, hnot1, hnot2]
      · by_cases heq : u = v <;> simp [spCoordEquiv, symMatrixOf, spStdMat, heq]
      · by_cases heq : u = v <;> simp [spCoordEquiv, spStdMat, heq]
    | inr p =>
      rcases p with ⟨⟨u, v⟩, huv⟩
      rcases a with i | i <;> rcases b with j | j
      · by_cases heq : u = v <;> simp [spCoordEquiv, spStdMat, heq]
      · by_cases heq : u = v <;> simp [spCoordEquiv, symMatrixOf, spStdMat, heq]
      · simp only [spCoordEquiv, LinearEquiv.coe_symm_mk, Matrix.fromBlocks_apply₂₁, symMatrixOf,
          Matrix.of_apply, Pi.single_apply, Sum.inr.injEq, Subtype.mk.injEq, Prod.mk.injEq,
          spStdMat]
        by_cases heq : u = v
        · subst heq
          by_cases h1 : i ≤ j
          · simp only [h1, ↓reduceDIte, ↓reduceIte, Matrix.single_apply, Sum.inr.injEq,
              Sum.inl.injEq]
            by_cases h2 : i = u ∧ j = u
            · rcases h2 with ⟨rfl, rfl⟩; simp
            · have hnot : ¬ (u = i ∧ u = j) := fun ⟨a1, a2⟩ => h2 ⟨a1.symm, a2.symm⟩
              simp [h2, hnot]
          · simp only [h1, ↓reduceDIte, ↓reduceIte, Matrix.single_apply, Sum.inr.injEq,
              Sum.inl.injEq]
            have hne : i ≠ j := fun h => h1 (le_of_eq h)
            have hnot1 : ¬ (j = u ∧ i = u) := fun ⟨a1, a2⟩ => hne (a2.trans a1.symm)
            have hnot2 : ¬ (u = i ∧ u = j) := fun ⟨a1, a2⟩ => hne (a1.symm.trans a2)
            simp [hnot1, hnot2]
        · simp only [heq, ↓reduceIte, Matrix.add_apply, Matrix.single_apply, Sum.inr.injEq,
            Sum.inl.injEq]
          by_cases h1 : i ≤ j
          · simp only [h1, ↓reduceDIte]
            by_cases h2 : i = u ∧ j = v
            · rcases h2 with ⟨rfl, rfl⟩; simp [Ne.symm heq]
            · have hnot1 : ¬ (u = i ∧ v = j) := fun ⟨a1, a2⟩ => h2 ⟨a1.symm, a2.symm⟩
              have hnot2 : ¬ (v = i ∧ u = j) := fun ⟨a1, a2⟩ =>
                heq (le_antisymm huv (a2 ▸ a1 ▸ h1))
              simp [h2, hnot1, hnot2]
          · simp only [h1, ↓reduceDIte]
            by_cases h2 : j = u ∧ i = v
            · rcases h2 with ⟨rfl, rfl⟩; simp [heq]
            · have hnot1 : ¬ (u = i ∧ v = j) := fun ⟨a1, a2⟩ => h1 (a1 ▸ a2 ▸ huv)
              have hnot2 : ¬ (v = i ∧ u = j) := fun ⟨a1, a2⟩ => h2 ⟨a2.symm, a1.symm⟩
              simp [h2, hnot1, hnot2]
      · by_cases heq : u = v <;> simp [spCoordEquiv, spStdMat, heq]

lemma card_le_pairs (ℓ : ℕ) :
    2 * Fintype.card { p : Fin ℓ × Fin ℓ // p.1 ≤ p.2 } = ℓ * (ℓ + 1) := by
  have h1 : Fintype.card { p : Fin ℓ × Fin ℓ // p.1 ≤ p.2 } +
      Fintype.card { p : Fin ℓ × Fin ℓ // p.1 < p.2 } = ℓ * ℓ := by
    have hbij : Fintype.card { p : Fin ℓ × Fin ℓ // p.1 < p.2 } =
        Fintype.card { p : Fin ℓ × Fin ℓ // ¬ p.1 ≤ p.2 } := by
      refine Fintype.card_congr
        { toFun := fun ⟨⟨i, j⟩, h⟩ => ⟨⟨j, i⟩, not_le.mpr h⟩
          invFun := fun ⟨⟨i, j⟩, h⟩ => ⟨⟨j, i⟩, not_le.mp h⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    rw [hbij]
    have hcomp := Fintype.card_subtype_compl (fun p : Fin ℓ × Fin ℓ => p.1 ≤ p.2)
    have hle_card := Fintype.card_subtype_le (fun p : Fin ℓ × Fin ℓ => p.1 ≤ p.2)
    simp only [Fintype.card_prod, Fintype.card_fin] at hcomp hle_card
    omega
  have h2 : Fintype.card { p : Fin ℓ × Fin ℓ // p.1 ≤ p.2 } =
      Fintype.card { p : Fin ℓ × Fin ℓ // p.1 < p.2 } + ℓ := by
    let e : { p : Fin ℓ × Fin ℓ // p.1 ≤ p.2 } ≃
        { p : Fin ℓ × Fin ℓ // p.1 < p.2 } ⊕ Fin ℓ :=
      { toFun := fun ⟨⟨i, j⟩, h⟩ =>
          if heq : i = j then Sum.inr i else Sum.inl ⟨⟨i, j⟩, lt_of_le_of_ne h heq⟩
        invFun := fun x => match x with
          | Sum.inl ⟨⟨i, j⟩, h⟩ => ⟨⟨i, j⟩, le_of_lt h⟩
          | Sum.inr i => ⟨⟨i, i⟩, le_rfl⟩
        left_inv := fun ⟨⟨i, j⟩, h⟩ => by by_cases heq : i = j <;> simp [heq]
        right_inv := fun x => by
          cases x with
          | inl p => rcases p with ⟨⟨i, j⟩, h⟩; simp [ne_of_lt h]
          | inr i => simp }
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin]
  linarith [show ℓ * (ℓ + 1) = ℓ * ℓ + ℓ by ring]

lemma card_lt_pairs (ℓ : ℕ) :
    2 * Fintype.card { p : Fin ℓ × Fin ℓ // p.1 < p.2 } = ℓ * (ℓ - 1) := by
  have hle := card_le_pairs ℓ
  have h2 : Fintype.card { p : Fin ℓ × Fin ℓ // p.1 ≤ p.2 } =
      Fintype.card { p : Fin ℓ × Fin ℓ // p.1 < p.2 } + ℓ := by
    let e : { p : Fin ℓ × Fin ℓ // p.1 ≤ p.2 } ≃
        { p : Fin ℓ × Fin ℓ // p.1 < p.2 } ⊕ Fin ℓ :=
      { toFun := fun ⟨⟨i, j⟩, h⟩ =>
          if heq : i = j then Sum.inr i else Sum.inl ⟨⟨i, j⟩, lt_of_le_of_ne h heq⟩
        invFun := fun x => match x with
          | Sum.inl ⟨⟨i, j⟩, h⟩ => ⟨⟨i, j⟩, le_of_lt h⟩
          | Sum.inr i => ⟨⟨i, i⟩, le_rfl⟩
        left_inv := fun ⟨⟨i, j⟩, h⟩ => by by_cases heq : i = j <;> simp [heq]
        right_inv := fun x => by
          cases x with
          | inl p => rcases p with ⟨⟨i, j⟩, h⟩; simp [ne_of_lt h]
          | inr i => simp }
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin]
  cases ℓ with
  | zero => simp at hle h2 ⊢
  | succ k =>
    have : (k + 1) * (k + 1 + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    change 2 * Fintype.card { p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2 } = (k + 1) * k
    linarith

/-- **Humphreys §1.2 (p. 3):** `dim sp(2ℓ, F) = 2ℓ² + ℓ`, valid in every characteristic. -/
theorem finrank_sp (ℓ : ℕ) :
    Module.finrank F (sp (Fin ℓ) F) = 2 * ℓ ^ 2 + ℓ := by
  rw [Module.finrank_eq_card_basis (spStdBasis ℓ F)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hle := card_le_pairs ℓ
  linarith [show ℓ * (ℓ + 1) = ℓ ^ 2 + ℓ by ring, show ℓ * ℓ = ℓ ^ 2 by ring]

/-! ### Classical family `D_ℓ = o(2ℓ, F)` (p. 3) -/

/-- **Humphreys §1.2 (p. 3):** Block matrix criterion for `D_ℓ = o(2ℓ, F)`:
`[[m, n], [p, q]] ∈ o(2ℓ, F) ↔ q = -mᵀ ∧ nᵀ = -n ∧ pᵀ = -p`. Holds in every characteristic. -/
theorem mem_typeD_fromBlocks_iff {ℓ : ℕ} (m n p q : Matrix (Fin ℓ) (Fin ℓ) F) :
    Matrix.fromBlocks m n p q ∈ typeD (Fin ℓ) F ↔ q = -mᵀ ∧ nᵀ = -n ∧ pᵀ = -p := by
  simp only [typeD, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, JD, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg, Matrix.mul_zero, Matrix.mul_one,
    Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add, Matrix.fromBlocks_inj]
  constructor
  · rintro ⟨hp, hmq, hqm, hn⟩
    refine ⟨?_, hn, hp⟩
    have := congrArg Matrix.transpose hqm
    simpa using this
  · rintro ⟨hq, hn, hp⟩
    refine ⟨hp, by simp [hq], by simp [hq], hn⟩

/-- In characteristic `2`, `D_ℓ = o(2ℓ, F)` coincides literally with `C_ℓ = sp(2ℓ, F)`. -/
theorem typeD_eq_sp_of_charTwo {ℓ : ℕ} (h2 : (2 : F) = 0) :
    typeD (Fin ℓ) F = sp (Fin ℓ) F := by
  ext A
  have hneg : ∀ x : F, -x = x := fun x => by
    have : x + x = 0 := by rw [← two_mul, h2, zero_mul]
    exact (eq_neg_of_add_eq_zero_left this).symm
  have hJ : JD (Fin ℓ) F = Matrix.J (Fin ℓ) F := by
    ext a b
    rcases a with a | a <;> rcases b with b | b <;>
      simp [JD, Matrix.J, Matrix.fromBlocks, hneg]
  simp only [typeD, sp, hJ]

/-- In characteristic `2`, `dim o(2ℓ, F) = 2ℓ² + ℓ` (strictly greater than Humphreys's `2ℓ² - ℓ`
whenever `ℓ ≥ 1`). -/
theorem finrank_typeD_of_charTwo {ℓ : ℕ} (h2 : (2 : F) = 0) :
    Module.finrank F (typeD (Fin ℓ) F) = 2 * ℓ ^ 2 + ℓ := by
  rw [typeD_eq_sp_of_charTwo h2, finrank_sp]

/-- Index type for Humphreys's standard basis of `D_ℓ = o(2ℓ, F)` when `char F ≠ 2`. -/
abbrev TypeDStdIdx (ℓ : ℕ) : Type :=
  (Fin ℓ × Fin ℓ) ⊕ { p : Fin ℓ × Fin ℓ // p.1 < p.2 } ⊕ { p : Fin ℓ × Fin ℓ // p.1 < p.2 }

/-- Humphreys's standard basis matrices for `D_ℓ = o(2ℓ, F)`. -/
def typeDStdMat (ℓ : ℕ) (F : Type*) [CommRing F] :
    TypeDStdIdx ℓ → Matrix (Fin ℓ ⊕ Fin ℓ) (Fin ℓ ⊕ Fin ℓ) F
  | Sum.inl (i, j) =>
      Matrix.single (Sum.inl i) (Sum.inl j) (1 : F) -
        Matrix.single (Sum.inr j) (Sum.inr i) (1 : F)
  | Sum.inr (Sum.inl ⟨(i, j), _⟩) =>
      Matrix.single (Sum.inl i) (Sum.inr j) (1 : F) -
        Matrix.single (Sum.inl j) (Sum.inr i) (1 : F)
  | Sum.inr (Sum.inr ⟨(i, j), _⟩) =>
      Matrix.single (Sum.inr i) (Sum.inl j) (1 : F) -
        Matrix.single (Sum.inr j) (Sum.inl i) (1 : F)

lemma eq_zero_of_eq_neg {a : F} (h2 : (2 : F) ≠ 0) (ha : a = -a) : a = 0 := by
  have : (2 : F) * a = 0 := by
    rw [two_mul]
    exact add_eq_zero_iff_eq_neg.mpr ha
  exact (mul_eq_zero.mp this).resolve_left h2

/-- Construct a skew-symmetric `ℓ × ℓ` matrix from strictly upper-triangular coordinates `i < j`. -/
private def skewMatrixOf (ℓ : ℕ) (g : { p : Fin ℓ × Fin ℓ // p.1 < p.2 } → F) :
    Matrix (Fin ℓ) (Fin ℓ) F :=
  Matrix.of fun i j =>
    if h : i < j then g ⟨(i, j), h⟩
    else if h' : j < i then -g ⟨(j, i), h'⟩
    else 0

private lemma skewMatrixOf_transpose (ℓ : ℕ) (g : { p : Fin ℓ × Fin ℓ // p.1 < p.2 } → F) :
    (skewMatrixOf ℓ g)ᵀ = -skewMatrixOf ℓ g := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, skewMatrixOf, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [dite_eq_right (not_lt.mpr (le_of_lt hij)), dite_eq_left hij, dite_eq_left hij]
  · simp
  · rw [dite_eq_left hji, dite_eq_right (not_lt.mpr (le_of_lt hji)), dite_eq_left hji, neg_neg]

/-- Coordinate linear equivalence `D_ℓ = o(2ℓ, F) ≃ₗ[F] (TypeDStdIdx ℓ → F)` when `char F ≠ 2`. -/
def typeDCoordEquiv (ℓ : ℕ) (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) :
    typeD (Fin ℓ) F ≃ₗ[F] (TypeDStdIdx ℓ → F) where
  toFun A idx :=
    match idx with
    | Sum.inl (i, j) => A.1 (Sum.inl i) (Sum.inl j)
    | Sum.inr (Sum.inl ⟨(i, j), _⟩) => A.1 (Sum.inl i) (Sum.inr j)
    | Sum.inr (Sum.inr ⟨(i, j), _⟩) => A.1 (Sum.inr i) (Sum.inl j)
  map_add' A B := by ext idx; rcases idx with ⟨i, j⟩ | ⟨⟨⟨i, j⟩, _⟩⟩ | ⟨⟨⟨i, j⟩, _⟩⟩ <;> rfl
  map_smul' c A := by ext idx; rcases idx with ⟨i, j⟩ | ⟨⟨⟨i, j⟩, _⟩⟩ | ⟨⟨⟨i, j⟩, _⟩⟩ <;> rfl
  invFun f :=
    let m : Matrix (Fin ℓ) (Fin ℓ) F := Matrix.of fun i j => f (Sum.inl (i, j))
    let n : Matrix (Fin ℓ) (Fin ℓ) F := skewMatrixOf ℓ (fun p => f (Sum.inr (Sum.inl p)))
    let p : Matrix (Fin ℓ) (Fin ℓ) F := skewMatrixOf ℓ (fun q => f (Sum.inr (Sum.inr q)))
    ⟨Matrix.fromBlocks m n p (-mᵀ), (mem_typeD_fromBlocks_iff m n p (-mᵀ)).mpr
      ⟨rfl, skewMatrixOf_transpose ℓ _, skewMatrixOf_transpose ℓ _⟩⟩
  left_inv A := by
    have hA : A.1 = Matrix.fromBlocks A.1.toBlocks₁₁ A.1.toBlocks₁₂
        A.1.toBlocks₂₁ A.1.toBlocks₂₂ := (Matrix.fromBlocks_toBlocks A.1).symm
    have ⟨hq, hn, hp⟩ := (mem_typeD_fromBlocks_iff (F := F) A.1.toBlocks₁₁ A.1.toBlocks₁₂
      A.1.toBlocks₂₁ A.1.toBlocks₂₂).mp (hA ▸ A.2)
    apply Subtype.ext
    ext a b
    rcases a with i | i <;> rcases b with j | j
    · rfl
    · simp only [Matrix.fromBlocks_apply₁₂, skewMatrixOf, Matrix.of_apply]
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [dite_eq_left hij]
      · rw [dite_eq_right (lt_irrefl i), dite_eq_right (lt_irrefl i)]
        exact (eq_zero_of_eq_neg h2 (by simpa [Matrix.toBlocks₁₂] using congrFun (congrFun hn i) i)).symm
      · rw [dite_eq_right (not_lt.mpr (le_of_lt hji)), dite_eq_left hji]
        have hsym := congrFun (congrFun hn i) j
        have : A.1 (Sum.inl j) (Sum.inr i) = -A.1 (Sum.inl i) (Sum.inr j) := by
          simpa [Matrix.toBlocks₁₂] using hsym
        rw [this, neg_neg]
    · simp only [Matrix.fromBlocks_apply₂₁, skewMatrixOf, Matrix.of_apply]
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [dite_eq_left hij]
      · rw [dite_eq_right (lt_irrefl i), dite_eq_right (lt_irrefl i)]
        exact (eq_zero_of_eq_neg h2 (by simpa [Matrix.toBlocks₂₁] using congrFun (congrFun hp i) i)).symm
      · rw [dite_eq_right (not_lt.mpr (le_of_lt hji)), dite_eq_left hji]
        have hsym := congrFun (congrFun hp i) j
        have : A.1 (Sum.inr j) (Sum.inl i) = -A.1 (Sum.inr i) (Sum.inl j) := by
          simpa [Matrix.toBlocks₂₁] using hsym
        rw [this, neg_neg]
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.transpose_apply, Matrix.of_apply]
      have hqe := congrFun (congrFun hq i) j
      simpa [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂] using hqe.symm
  right_inv f := by
    ext idx
    rcases idx with ⟨i, j⟩ | ⟨⟨⟨i, j⟩, hij⟩⟩ | ⟨⟨⟨i, j⟩, hij⟩⟩
    · rfl
    · simp [skewMatrixOf, hij]
    · simp [skewMatrixOf, hij]

/-- **Humphreys §1.2 (p. 3) / Ex. 1.8:** Standard basis of `D_ℓ = o(2ℓ, F)` when `char F ≠ 2`. -/
noncomputable def typeDStdBasis (ℓ : ℕ) (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) :
    Module.Basis (TypeDStdIdx ℓ) F (typeD (Fin ℓ) F) :=
  Module.Basis.ofEquivFun (typeDCoordEquiv ℓ F h2)

/-- Each basis vector of `typeDStdBasis ℓ F h2` has matrix literally equal to `typeDStdMat ℓ F idx`. -/
theorem coe_typeDStdBasis_apply (ℓ : ℕ) (h2 : (2 : F) ≠ 0) (idx : TypeDStdIdx ℓ) :
    (typeDStdBasis ℓ F h2 idx : Matrix (Fin ℓ ⊕ Fin ℓ) (Fin ℓ ⊕ Fin ℓ) F) = typeDStdMat ℓ F idx := by
  have h1 : typeDStdBasis ℓ F h2 idx = (typeDCoordEquiv ℓ F h2).symm (Pi.single idx 1) := by
    apply (typeDCoordEquiv ℓ F h2).injective
    ext j
    simp [typeDStdBasis, Pi.single_apply, eq_comm]
  rw [h1]
  ext a b
  cases idx with
  | inl ij =>
    rcases ij with ⟨u, v⟩
    rcases a with i | i <;> rcases b with j | j
    · simp only [typeDCoordEquiv, LinearEquiv.coe_symm_mk, Matrix.fromBlocks_apply₁₁, Matrix.of_apply,
        Pi.single_apply, Sum.inl.injEq, Prod.mk.injEq, typeDStdMat, Matrix.sub_apply,
        Matrix.single_apply, reduceCtorEq, and_self, ↓reduceIte, sub_zero]
      by_cases h : i = u ∧ j = v
      · rcases h with ⟨rfl, rfl⟩; simp
      · have h' : ¬ (u = i ∧ v = j) := fun ⟨a1, a2⟩ => h ⟨a1.symm, a2.symm⟩
        simp [h, h']
    · simp [typeDCoordEquiv, skewMatrixOf, typeDStdMat]
    · simp [typeDCoordEquiv, skewMatrixOf, typeDStdMat]
    · simp only [typeDCoordEquiv, LinearEquiv.coe_symm_mk, Matrix.fromBlocks_apply₂₂,
        Matrix.neg_apply, Matrix.transpose_apply, Matrix.of_apply, Pi.single_apply, Sum.inl.injEq,
        Prod.mk.injEq, typeDStdMat, Matrix.sub_apply, Matrix.single_apply, reduceCtorEq, and_self,
        ↓reduceIte, zero_sub, Sum.inr.injEq]
      by_cases h : j = u ∧ i = v
      · rcases h with ⟨rfl, rfl⟩; simp
      · have h' : ¬ (v = i ∧ u = j) := fun ⟨a1, a2⟩ => h ⟨a2.symm, a1.symm⟩
        simp [h, h']
  | inr rest =>
    cases rest with
    | inl p =>
      rcases p with ⟨⟨u, v⟩, huv⟩
      rcases a with i | i <;> rcases b with j | j
      · simp [typeDCoordEquiv, typeDStdMat]
      · simp only [typeDCoordEquiv, LinearEquiv.coe_symm_mk, Matrix.fromBlocks_apply₁₂,
          skewMatrixOf, Matrix.of_apply, Pi.single_apply, Sum.inr.injEq, Sum.inl.injEq,
          Subtype.mk.injEq, Prod.mk.injEq, typeDStdMat, Matrix.sub_apply, Matrix.single_apply]
        rcases lt_trichotomy i j with hij | rfl | hji
        · rw [dite_eq_left hij]
          by_cases h : i = u ∧ j = v
          · rcases h with ⟨rfl, rfl⟩; simp [ne_of_lt hij, ne_of_gt hij]
          · have h1 : ¬ (u = i ∧ v = j) := fun ⟨a1, a2⟩ => h ⟨a1.symm, a2.symm⟩
            have h2' : ¬ (v = i ∧ u = j) := fun ⟨a1, a2⟩ =>
              absurd (a1 ▸ a2 ▸ huv) (not_lt.mpr (le_of_lt hij))
            simp [h, h1, h2']
        · rw [dite_eq_right (lt_irrefl i), dite_eq_right (lt_irrefl i)]
          have h1 : ¬ (u = i ∧ v = i) := fun ⟨a1, a2⟩ => ne_of_lt huv (a1.trans a2.symm)
          have h2' : ¬ (v = i ∧ u = i) := fun ⟨a1, a2⟩ => ne_of_lt huv (a2.trans a1.symm)
          simp [h1, h2']
        · rw [dite_eq_right (not_lt.mpr (le_of_lt hji)), dite_eq_left hji]
          by_cases h : j = u ∧ i = v
          · rcases h with ⟨rfl, rfl⟩; simp [ne_of_lt hji, ne_of_gt hji]
          · have h1 : ¬ (u = i ∧ v = j) := fun ⟨a1, a2⟩ =>
              absurd (a1 ▸ a2 ▸ huv) (not_lt.mpr (le_of_lt hji))
            have h2' : ¬ (v = i ∧ u = j) := fun ⟨a1, a2⟩ => h ⟨a2.symm, a1.symm⟩
            simp [h, h1, h2']
      · simp [typeDCoordEquiv, skewMatrixOf, typeDStdMat]
      · simp [typeDCoordEquiv, typeDStdMat]
    | inr p =>
      rcases p with ⟨⟨u, v⟩, huv⟩
      rcases a with i | i <;> rcases b with j | j
      · simp [typeDCoordEquiv, typeDStdMat]
      · simp [typeDCoordEquiv, skewMatrixOf, typeDStdMat]
      · simp only [typeDCoordEquiv, LinearEquiv.coe_symm_mk, Matrix.fromBlocks_apply₂₁,
          skewMatrixOf, Matrix.of_apply, Pi.single_apply, Sum.inr.injEq, Subtype.mk.injEq,
          Prod.mk.injEq, typeDStdMat, Matrix.sub_apply, Matrix.single_apply, Sum.inl.injEq]
        rcases lt_trichotomy i j with hij | rfl | hji
        · rw [dite_eq_left hij]
          by_cases h : i = u ∧ j = v
          · rcases h with ⟨rfl, rfl⟩; simp [ne_of_lt hij, ne_of_gt hij]
          · have h1 : ¬ (u = i ∧ v = j) := fun ⟨a1, a2⟩ => h ⟨a1.symm, a2.symm⟩
            have h2' : ¬ (v = i ∧ u = j) := fun ⟨a1, a2⟩ =>
              absurd (a1 ▸ a2 ▸ huv) (not_lt.mpr (le_of_lt hij))
            simp [h, h1, h2']
        · rw [dite_eq_right (lt_irrefl i), dite_eq_right (lt_irrefl i)]
          have h1 : ¬ (u = i ∧ v = i) := fun ⟨a1, a2⟩ => ne_of_lt huv (a1.trans a2.symm)
          have h2' : ¬ (v = i ∧ u = i) := fun ⟨a1, a2⟩ => ne_of_lt huv (a2.trans a1.symm)
          simp [h1, h2']
        · rw [dite_eq_right (not_lt.mpr (le_of_lt hji)), dite_eq_left hji]
          by_cases h : j = u ∧ i = v
          · rcases h with ⟨rfl, rfl⟩; simp [ne_of_lt hji, ne_of_gt hji]
          · have h1 : ¬ (u = i ∧ v = j) := fun ⟨a1, a2⟩ =>
              absurd (a1 ▸ a2 ▸ huv) (not_lt.mpr (le_of_lt hji))
            have h2' : ¬ (v = i ∧ u = j) := fun ⟨a1, a2⟩ => h ⟨a2.symm, a1.symm⟩
            simp [h, h1, h2']
      · simp [typeDCoordEquiv, typeDStdMat]

/-- **Humphreys §1.2 (p. 3) / Ex. 1.8:** `dim o(2ℓ, F) = 2ℓ² - ℓ` when `char F ≠ 2`. -/
theorem finrank_typeD (ℓ : ℕ) (h2 : (2 : F) ≠ 0) :
    Module.finrank F (typeD (Fin ℓ) F) = 2 * ℓ ^ 2 - ℓ := by
  rw [Module.finrank_eq_card_basis (typeDStdBasis ℓ F h2)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hlt := card_lt_pairs ℓ
  cases ℓ with
  | zero => simp at hlt ⊢
  | succ k =>
    have hsq : 2 * (k + 1) ^ 2 - (k + 1) = (k + 1) * (k + 1) + (k + 1) * k := by
      have : (k + 1) ≤ 2 * (k + 1) ^ 2 := by nlinarith
      zify [this]
      ring
    have hlt' : 2 * Fintype.card { p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2 } = (k + 1) * k := by
      simpa using hlt
    change (k + 1) * (k + 1) +
      (Fintype.card { p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2 } +
       Fintype.card { p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2 }) =
      2 * (k + 1) ^ 2 - (k + 1)
    linarith [hlt', hsq]

/-- Every matrix in `D_ℓ = o(2ℓ, F)` has trace zero (in every characteristic). -/
theorem trace_eq_zero_of_mem_typeD {ℓ : ℕ} {A : Matrix (Fin ℓ ⊕ Fin ℓ) (Fin ℓ ⊕ Fin ℓ) F}
    (hA : A ∈ typeD (Fin ℓ) F) : A.trace = 0 := by
  have hA' : A = Matrix.fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks A).symm
  have ⟨hq, _, _⟩ := (mem_typeD_fromBlocks_iff A.toBlocks₁₁ A.toBlocks₁₂
    A.toBlocks₂₁ A.toBlocks₂₂).mp (hA' ▸ hA)
  rw [hA', Matrix.trace]
  simp only [Matrix.diag_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₂₂]
  have htr : ∑ x : Fin ℓ, A.toBlocks₂₂ x x = -∑ x : Fin ℓ, A.toBlocks₁₁ x x := by
    have := congrArg Matrix.trace hq
    simpa [Matrix.trace] using this
  rw [htr, add_neg_cancel]

/-! ### Classical family `B_ℓ = o(2ℓ + 1, F)` (p. 3) -/

/-- Humphreys's literal symmetric bilinear form matrix for `B_ℓ = o(2ℓ + 1, F)` (p. 3):
`s_B = [[1, 0, 0], [0, 0, I_ℓ], [0, I_ℓ, 0]]` on `Unit ⊕ (Fin ℓ ⊕ Fin ℓ)`.
(Unlike Mathlib's `JB`, which puts `2` in the `(1, 1)` slot, Humphreys puts `1`.) -/
def humphreysSB (ℓ : ℕ) (R : Type*) [CommRing R] :
    Matrix (Unit ⊕ (Fin ℓ ⊕ Fin ℓ)) (Unit ⊕ (Fin ℓ ⊕ Fin ℓ)) R :=
  Matrix.fromBlocks (1 : Matrix Unit Unit R) 0 0 (JD (Fin ℓ) R)

/-- **Humphreys §1.2 (p. 3), `B_ℓ = o(2ℓ + 1, F)`:**
The odd orthogonal Lie algebra defined literally by `s_B x = -xᵀ s_B`. -/
def humphreysTypeB (ℓ : ℕ) (R : Type*) [CommRing R] :
    LieSubalgebra R (Matrix (Unit ⊕ (Fin ℓ ⊕ Fin ℓ)) (Unit ⊕ (Fin ℓ ⊕ Fin ℓ)) R) :=
  skewAdjointMatricesLieSubalgebra (humphreysSB ℓ R)

/-- **Humphreys §1.2 (p. 3):** Block matrix criterion for `B_ℓ = o(2ℓ + 1, F)` in all characteristics:
`a = -a`, `c = -(J_D * bᵀ)` (i.e. `c₁ = -b₂ᵀ`, `c₂ = -b₁ᵀ`), and `D ∈ D_ℓ = o(2ℓ, F)`. -/
theorem mem_humphreysTypeB_fromBlocks_iff {ℓ : ℕ}
    (a : Matrix Unit Unit F)
    (b : Matrix Unit (Fin ℓ ⊕ Fin ℓ) F)
    (c : Matrix (Fin ℓ ⊕ Fin ℓ) Unit F)
    (D : Matrix (Fin ℓ ⊕ Fin ℓ) (Fin ℓ ⊕ Fin ℓ) F) :
    Matrix.fromBlocks a b c D ∈ humphreysTypeB ℓ F ↔
      a = -a ∧ c = -(JD (Fin ℓ) F * bᵀ) ∧ D ∈ typeD (Fin ℓ) F := by
  have hJD_sq : JD (Fin ℓ) F * JD (Fin ℓ) F = 1 := by
    simp [JD, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hJD_tr : (JD (Fin ℓ) F)ᵀ = JD (Fin ℓ) F := by
    simp [JD, Matrix.fromBlocks_transpose]
  simp only [humphreysTypeB, typeD, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, humphreysSB,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg,
    Matrix.mul_zero, Matrix.mul_one, Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add,
    Matrix.fromBlocks_inj]
  have ha_tr : aᵀ = a := by ext ⟨⟩ ⟨⟩; rfl
  rw [ha_tr]
  constructor
  · rintro ⟨ha, hc, hb, hD⟩
    refine ⟨ha, ?_, hD⟩
    have hc' := congrArg (fun M => JD (Fin ℓ) F * M) hb
    simp only [Matrix.mul_neg, ← Matrix.mul_assoc, hJD_sq, Matrix.one_mul] at hc'
    exact (neg_eq_iff_eq_neg.mp hc'.symm)
  · rintro ⟨ha, hc, hD⟩
    refine ⟨ha, ?_, ?_, hD⟩
    · rw [hc, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose, hJD_tr,
        Matrix.neg_mul, Matrix.mul_assoc, hJD_sq, Matrix.mul_one]
    · rw [hc, Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc, hJD_sq, Matrix.one_mul, neg_neg]

/-- Every matrix in `B_ℓ = o(2ℓ + 1, F)` has trace zero when `char F ≠ 2`. -/
theorem trace_eq_zero_of_mem_humphreysTypeB {ℓ : ℕ} (h2 : (2 : F) ≠ 0)
    {A : Matrix (Unit ⊕ (Fin ℓ ⊕ Fin ℓ)) (Unit ⊕ (Fin ℓ ⊕ Fin ℓ)) F}
    (hA : A ∈ humphreysTypeB ℓ F) : A.trace = 0 := by
  have hA' : A = Matrix.fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks A).symm
  have ⟨ha, _, hD⟩ := (mem_humphreysTypeB_fromBlocks_iff A.toBlocks₁₁ A.toBlocks₁₂
    A.toBlocks₂₁ A.toBlocks₂₂).mp (hA' ▸ hA)
  have ha0 : A.toBlocks₁₁ () () = 0 :=
    eq_zero_of_eq_neg h2 (congrFun (congrFun ha ()) ())
  rw [hA', Matrix.trace]
  simp only [Matrix.diag_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₂₂, Fintype.sum_unique, ha0, zero_add]
  have htrD := trace_eq_zero_of_mem_typeD hD
  simpa [Matrix.trace, Fintype.sum_sum_type] using htrD

/-- When `char F ≠ 2`, Humphreys's `B_ℓ` (`s_B = diag(1, J_D)`) is isomorphic as a Lie algebra
to Mathlib's `LieAlgebra.Orthogonal.typeB (Fin ℓ) F` (`J_B = diag(2, J_D)`) via the rational
congruence `P = diag(1, 2⁻¹ I_ℓ, I_ℓ)` (requiring no square root of `2`). -/
noncomputable def humphreysTypeBEquivMathlibTypeB (ℓ : ℕ) (F : Type*) [Field F]
    (h2 : (2 : F) ≠ 0) :
    humphreysTypeB ℓ F ≃ₗ⁅F⁆ LieAlgebra.Orthogonal.typeB (Fin ℓ) F := by
  let P : Matrix (Unit ⊕ (Fin ℓ ⊕ Fin ℓ)) (Unit ⊕ (Fin ℓ ⊕ Fin ℓ)) F :=
    Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks ((2 : F)⁻¹ • (1 : Matrix (Fin ℓ) (Fin ℓ) F)) 0 0 1)
  let Pinv : Matrix (Unit ⊕ (Fin ℓ ⊕ Fin ℓ)) (Unit ⊕ (Fin ℓ ⊕ Fin ℓ)) F :=
    Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks ((2 : F) • (1 : Matrix (Fin ℓ) (Fin ℓ) F)) 0 0 1)
  have hPinv : P * Pinv = 1 := by
    have h2' : ((2 : F)⁻¹ • (1 : Matrix (Fin ℓ) (Fin ℓ) F)) * ((2 : F) • 1) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ h2, one_smul, Matrix.one_mul]
    simp only [P, Pinv, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.mul_one, add_zero, zero_add, h2', Matrix.fromBlocks_one]
  letI : Invertible P := invertibleOfRightInverse P Pinv hPinv
  have hcong : Pᵀ * ((2 : F) • humphreysSB ℓ F) * P = JB (Fin ℓ) F := by
    have h2' : (2 : F) • (2 : F)⁻¹ • (1 : Matrix (Fin ℓ) (Fin ℓ) F) = 1 := by
      rw [smul_smul, mul_inv_cancel₀ h2, one_smul]
    have h2'' : (2 : F)⁻¹ • (2 : F) • (1 : Matrix (Fin ℓ) (Fin ℓ) F) = 1 := by
      rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
    simp only [P, humphreysSB, JB, JD, Matrix.fromBlocks_smul, Matrix.fromBlocks_transpose,
      Matrix.transpose_one, Matrix.transpose_zero, Matrix.transpose_smul,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
      add_zero, zero_add, Matrix.mul_smul, smul_zero, h2', h2'']
  letI : Invertible (2 : F) := invertibleOfNonzero h2
  refine (LieEquiv.ofEq _ _ ?_).trans
    ((skewAdjointMatricesLieSubalgebraEquiv ((2 : F) • humphreysSB ℓ F) P inferInstance).trans
      (LieEquiv.ofEq _ _ ?_))
  · ext A
    change A ∈ skewAdjointMatricesLieSubalgebra (humphreysSB ℓ F) ↔
      A ∈ skewAdjointMatricesLieSubalgebra ((2 : F) • humphreysSB ℓ F)
    rw [← val_unitOfInvertible (2 : F), ← Units.smul_def,
      mem_skewAdjointMatricesLieSubalgebra_unit_smul]
  · ext A
    change A ∈ skewAdjointMatricesLieSubalgebra (Pᵀ * ((2 : F) • humphreysSB ℓ F) * P) ↔
      A ∈ skewAdjointMatricesLieSubalgebra (JB (Fin ℓ) F)
    rw [hcong]

/-- Linear equivalence `humphreysTypeB ℓ F ≃ₗ[F] (typeD (Fin ℓ) F × (Fin ℓ ⊕ Fin ℓ → F))` when
`char F ≠ 2`, splitting off the `2ℓ` row-1/col-1 entries and the `D_ℓ` block. -/
def humphreysTypeBEquivProd (ℓ : ℕ) (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) :
    humphreysTypeB ℓ F ≃ₗ[F] (typeD (Fin ℓ) F × (Fin ℓ ⊕ Fin ℓ → F)) where
  toFun A :=
    (⟨A.1.toBlocks₂₂, ((mem_humphreysTypeB_fromBlocks_iff A.1.toBlocks₁₁ A.1.toBlocks₁₂
        A.1.toBlocks₂₁ A.1.toBlocks₂₂).mp ((Matrix.fromBlocks_toBlocks A.1).symm ▸ A.2)).2.2⟩,
      fun k => A.1 (Sum.inl ()) (Sum.inr k))
  map_add' A B := by ext <;> rfl
  map_smul' c A := by ext <;> rfl
  invFun p :=
    let b : Matrix Unit (Fin ℓ ⊕ Fin ℓ) F := Matrix.of fun _ k => p.2 k
    ⟨Matrix.fromBlocks 0 b (-(JD (Fin ℓ) F * bᵀ)) p.1.1,
      (mem_humphreysTypeB_fromBlocks_iff 0 b (-(JD (Fin ℓ) F * bᵀ)) p.1.1).mpr
        ⟨neg_zero.symm, rfl, p.1.2⟩⟩
  left_inv A := by
    have hA : A.1 = Matrix.fromBlocks A.1.toBlocks₁₁ A.1.toBlocks₁₂
        A.1.toBlocks₂₁ A.1.toBlocks₂₂ := (Matrix.fromBlocks_toBlocks A.1).symm
    have ⟨ha, hc, _⟩ := (mem_humphreysTypeB_fromBlocks_iff A.1.toBlocks₁₁ A.1.toBlocks₁₂
      A.1.toBlocks₂₁ A.1.toBlocks₂₂).mp (hA ▸ A.2)
    have ha0 : A.1.toBlocks₁₁ = 0 := by
      ext ⟨⟩ ⟨⟩; exact eq_zero_of_eq_neg h2 (congrFun (congrFun ha ()) ())
    apply Subtype.ext
    conv_rhs => rw [hA]
    rw [ha0, hc]
    rfl
  right_inv p := by
    rcases p with ⟨D, v⟩
    ext i j <;> simp

/-- **Humphreys §1.2 (p. 3):** `dim B_ℓ = dim o(2ℓ + 1, F) = 2ℓ² + ℓ` when `char F ≠ 2`. -/
theorem finrank_humphreysTypeB (ℓ : ℕ) (h2 : (2 : F) ≠ 0) :
    Module.finrank F (humphreysTypeB ℓ F) = 2 * ℓ ^ 2 + ℓ := by
  rw [(humphreysTypeBEquivProd ℓ F h2).finrank_eq, Module.finrank_prod, finrank_typeD ℓ h2,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_sum,
    Fintype.card_fin, Module.finrank_self, smul_eq_mul, mul_one]
  cases ℓ with
  | zero => simp
  | succ k =>
    have : (k + 1) ≤ 2 * (k + 1) ^ 2 := by nlinarith
    omega

/-- In characteristic `2`, `humphreysTypeB ℓ F` has dimension `2ℓ² + 3ℓ + 1` (since `a` and the
diagonals of `n` and `p` are unconstrained), strictly larger than `2ℓ² + ℓ`. -/
theorem finrank_humphreysTypeB_of_charTwo (ℓ : ℕ) (h2 : (2 : F) = 0) :
    Module.finrank F (humphreysTypeB ℓ F) = 2 * ℓ ^ 2 + 3 * ℓ + 1 := by
  have hneg : ∀ x : F, -x = x := fun x => by
    have : x + x = 0 := by rw [← two_mul, h2, zero_mul]
    exact (eq_neg_of_add_eq_zero_left this).symm
  let e : humphreysTypeB ℓ F ≃ₗ[F] (F × typeD (Fin ℓ) F × (Fin ℓ ⊕ Fin ℓ → F)) :=
    { toFun := fun A =>
        (A.1 (Sum.inl ()) (Sum.inl ()),
          ⟨A.1.toBlocks₂₂, ((mem_humphreysTypeB_fromBlocks_iff A.1.toBlocks₁₁ A.1.toBlocks₁₂
            A.1.toBlocks₂₁ A.1.toBlocks₂₂).mp ((Matrix.fromBlocks_toBlocks A.1).symm ▸ A.2)).2.2⟩,
          fun k => A.1 (Sum.inl ()) (Sum.inr k))
      map_add' := fun A B => by ext <;> rfl
      map_smul' := fun c A => by ext <;> rfl
      invFun := fun ⟨a, D, v⟩ =>
        let aM : Matrix Unit Unit F := Matrix.of fun _ _ => a
        let b : Matrix Unit (Fin ℓ ⊕ Fin ℓ) F := Matrix.of fun _ k => v k
        ⟨Matrix.fromBlocks aM b (-(JD (Fin ℓ) F * bᵀ)) D.1,
          (mem_humphreysTypeB_fromBlocks_iff aM b (-(JD (Fin ℓ) F * bᵀ)) D.1).mpr
            ⟨by ext ⟨⟩ ⟨⟩; simp [aM, hneg], rfl, D.2⟩⟩
      left_inv := fun A => by
        have hA : A.1 = Matrix.fromBlocks A.1.toBlocks₁₁ A.1.toBlocks₁₂
            A.1.toBlocks₂₁ A.1.toBlocks₂₂ := (Matrix.fromBlocks_toBlocks A.1).symm
        have ⟨_, hc, _⟩ := (mem_humphreysTypeB_fromBlocks_iff A.1.toBlocks₁₁ A.1.toBlocks₁₂
          A.1.toBlocks₂₁ A.1.toBlocks₂₂).mp (hA ▸ A.2)
        apply Subtype.ext
        conv_rhs => rw [hA]
        rw [hc]
        rfl
      right_inv := fun ⟨a, D, v⟩ => by ext <;> simp }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
    finrank_typeD_of_charTwo h2, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_sum, Fintype.card_fin, Module.finrank_self, smul_eq_mul, mul_one]
  ring

/-! ### Triangular and diagonal subalgebras `t(n, F)`, `n(n, F)`, `d(n, F)` and `[H K]` (p. 3) -/

/-- **Humphreys §1.2 (p. 3), `D1.2d`:** The commutator subspace `[H K]` of two subspaces (or
subalgebras) `H, K` of a Lie algebra `L`: the linear span of all `[x, y]` with `x ∈ H, y ∈ K`. -/
def commutatorSubmodule {L : Type*} [LieRing L] [LieAlgebra F L]
    (H K : Submodule F L) : Submodule F L :=
  Submodule.span F { z : L | ∃ x ∈ H, ∃ y ∈ K, ⁅x, y⁆ = z }

theorem lie_mem_commutatorSubmodule {L : Type*} [LieRing L] [LieAlgebra F L]
    {H K : Submodule F L} {x y : L} (hx : x ∈ H) (hy : y ∈ K) :
    ⁅x, y⁆ ∈ commutatorSubmodule (F := F) H K :=
  Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

/-- **Humphreys §1.2 (p. 3), `D1.2c`:** Upper triangular matrices `t(n, F)`. -/
abbrev upperTriangularLie (n : ℕ) (F : Type*) [Field F] :
    LieSubalgebra F (Matrix (Fin n) (Fin n) F) :=
  TauCeti.upperTriangular F (Fin n)

/-- **Humphreys §1.2 (p. 3), `D1.2c`:** Strictly upper triangular matrices `n(n, F)`. -/
abbrev strictUpperTriangularLie (n : ℕ) (F : Type*) [Field F] :
    LieSubalgebra F (Matrix (Fin n) (Fin n) F) :=
  TauCeti.strictUpperTriangular F (Fin n)

/-- **Humphreys §1.2 (p. 3), `D1.2c`:** Diagonal matrices `d(n, F)`. -/
abbrev diagonalLie (n : ℕ) (F : Type*) [Field F] :
    LieSubalgebra F (Matrix (Fin n) (Fin n) F) :=
  TauCeti.diagonalCartan F (Fin n)

/-- **Humphreys §1.2 (p. 3):** `t(n, F) = d(n, F) ⊕ n(n, F)` (internal vector space direct sum:
disjoint subspaces whose sum is `t(n, F)`). -/
theorem upperTriangular_directSum_diagonal_strictUpperTriangular (n : ℕ) :
    Disjoint (diagonalLie n F).toSubmodule (strictUpperTriangularLie n F).toSubmodule ∧
      (upperTriangularLie n F).toSubmodule =
        (diagonalLie n F).toSubmodule ⊔ (strictUpperTriangularLie n F).toSubmodule :=
  ⟨TauCeti.disjoint_diagonalCartan_strictUpperTriangular (R := F) (n := Fin n),
   TauCeti.upperTriangular_toSubmodule_eq_sup (R := F) (n := Fin n)⟩

/-- **Humphreys §1.2 (p. 3):** `[d(n, F), n(n, F)] = n(n, F)`. -/
theorem commutator_diagonal_strictUpperTriangular (n : ℕ) :
    commutatorSubmodule (F := F) (diagonalLie n F).toSubmodule
      (strictUpperTriangularLie n F).toSubmodule =
      (strictUpperTriangularLie n F).toSubmodule := by
  apply le_antisymm
  · rw [commutatorSubmodule, Submodule.span_le]
    rintro z ⟨x, hx, y, hy, rfl⟩
    have hsup := TauCeti.upperTriangular_toSubmodule_eq_sup (R := F) (n := Fin n)
    have hx' : x ∈ upperTriangularLie n F := by
      rw [← LieSubalgebra.mem_toSubmodule, hsup]; exact Submodule.mem_sup_left hx
    have hy' : y ∈ upperTriangularLie n F := by
      rw [← LieSubalgebra.mem_toSubmodule, hsup]; exact Submodule.mem_sup_right hy
    exact TauCeti.lie_mem_strictUpperTriangular hx' hy'
  · intro A hA
    have hA_eq : A = ∑ i : Fin n, ∑ j : Fin n,
        if i < j then A i j • Matrix.single i j (1 : F) else 0 := by
      ext a b
      simp only [Matrix.sum_apply]
      by_cases hab : a < b
      · rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp [hab]
          · intro j _ hjb
            by_cases haj : a < j <;> simp [haj, hjb]
          · intro h; exact absurd (Finset.mem_univ b) h
        · intro i _ hia
          apply Finset.sum_eq_zero
          intro j _
          by_cases hij : i < j <;> simp [hij, hia]
        · intro h; exact absurd (Finset.mem_univ a) h
      · have h0 : A a b = 0 := (TauCeti.mem_strictUpperTriangular_iff.mp hA) a b (not_lt.mp hab)
        rw [h0]
        symm
        apply Finset.sum_eq_zero
        intro i _
        apply Finset.sum_eq_zero
        intro j _
        by_cases hij : i < j
        · simp only [hij, ↓reduceIte, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
          by_cases h : i = a ∧ j = b
          · rcases h with ⟨rfl, rfl⟩; exact absurd hij hab
          · simp [h]
        · simp [hij]
    rw [hA_eq]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      refine Submodule.smul_mem _ _ ?_
      have he : ⁅Matrix.single i i (1 : F), Matrix.single i j (1 : F)⁆ =
          Matrix.single i j (1 : F) :=
        Matrix.lie_single_self_single_of_ne (ne_of_lt hij) (1 : F)
      rw [← he]
      refine lie_mem_commutatorSubmodule ?_ ?_
      · rw [LieSubalgebra.mem_toSubmodule, TauCeti.mem_diagonalCartan_iff_isDiag]
        intro a b hab
        have hnot : ¬ (i = a ∧ i = b) := fun ⟨h1, h2⟩ => hab (h1.symm.trans h2)
        simp [hnot]
      · rw [LieSubalgebra.mem_toSubmodule, TauCeti.mem_strictUpperTriangular_iff]
        intro a b hab
        have hnot : ¬ (i = a ∧ j = b) := fun ⟨h1, h2⟩ =>
          absurd (h1 ▸ h2 ▸ hij) (not_lt.mpr hab)
        simp [hnot]
    · simp [hij]

/-- **Humphreys §1.2 (p. 3):** `[t(n, F), t(n, F)] = n(n, F)`. -/
theorem commutator_upperTriangular_self (n : ℕ) :
    commutatorSubmodule (F := F) (upperTriangularLie n F).toSubmodule
      (upperTriangularLie n F).toSubmodule =
      (strictUpperTriangularLie n F).toSubmodule := by
  apply le_antisymm
  · rw [commutatorSubmodule, Submodule.span_le]
    rintro z ⟨x, hx, y, hy, rfl⟩
    exact TauCeti.lie_mem_strictUpperTriangular hx hy
  · rw [← commutator_diagonal_strictUpperTriangular (F := F) n]
    rw [commutatorSubmodule, Submodule.span_le]
    rintro z ⟨x, hx, y, hy, rfl⟩
    have hsup := TauCeti.upperTriangular_toSubmodule_eq_sup (R := F) (n := Fin n)
    refine lie_mem_commutatorSubmodule ?_ ?_
    · rw [hsup]; exact Submodule.mem_sup_left hx
    · rw [hsup]; exact Submodule.mem_sup_right hy

end Sec1_2

/-! ## §1.3 Lie algebras of derivations (p. 4) -/

section Sec1_3

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type*} [Field F]

/-- **Humphreys §1.3 (p. 4), `D1.3a`:** The Lie algebra `Der A` of derivations of a
(not necessarily associative) `F`-algebra `A`, reusing `TauCeti.derivationLieAlgebra`. -/
abbrev derLieAlgebra (F A : Type*) [Field F] [NonUnitalNonAssocRing A] [Module F A]
    [SMulCommClass F A A] [IsScalarTower F A A] : LieSubalgebra F (Module.End F A) :=
  TauCeti.derivationLieAlgebra F A

/-- **Humphreys §1.3 (p. 4), `D1.3b`:** A derivation `δ` of a Lie algebra `L` is **inner** if
`δ = ad x` for some `x ∈ L`. -/
def IsInnerDerivation {L : Type*} [LieRing L] [LieAlgebra F L] (δ : LieDerivation F L L) : Prop :=
  ∃ x : L, δ = LieDerivation.ad F L x

/-- **Humphreys §1.3 (p. 4), `D1.3b`:** A derivation is **outer** if it is not inner. -/
def IsOuterDerivation {L : Type*} [LieRing L] [LieAlgebra F L] (δ : LieDerivation F L L) : Prop :=
  ¬ IsInnerDerivation (F := F) δ

/-- **Humphreys §1.3 (p. 4):** Every `ad x` is a derivation of `L` (Jacobi identity in Leibniz
form). -/
theorem ad_is_derivation {L : Type*} [LieRing L] [LieAlgebra F L] (x y z : L) :
    LieAlgebra.ad F L x ⁅y, z⁆ = ⁅LieAlgebra.ad F L x y, z⁆ + ⁅y, LieAlgebra.ad F L x z⁆ := by
  exact leibniz_lie x y z

/-- **Humphreys §1.3 (p. 4):** In any 1-dimensional Lie algebra, `ad x = 0` for every `x ∈ L`
(even when `x ≠ 0`). -/
theorem ad_eq_zero_of_finrank_eq_one {L : Type*} [LieRing L] [LieAlgebra F L]
    (h1 : Module.finrank F L = 1) (x : L) :
    LieAlgebra.ad F L x = 0 := by
  have : FiniteDimensional F L := Module.finite_of_finrank_pos (by omega)
  let b := Module.finBasisOfFinrankEq F L h1
  ext y
  have hx : x = b.repr x 0 • b 0 := by
    simpa using (b.sum_repr x).symm
  have hy : y = b.repr y 0 • b 0 := by
    simpa using (b.sum_repr y).symm
  simp only [LieAlgebra.ad_apply, LinearMap.zero_apply]
  rw [hx, hy, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

/-- **Humphreys §1.3 (p. 4) remark:** For a diagonal matrix `x ∈ d(n, F)`, `ad_{d(n, F)}(x) = 0`,
whereas `ad_{gl(n, F)}(x)` need not be zero (witnessed for `n ≥ 2` by `e_{00}`). -/
theorem ad_diagonal_eq_zero_and_ad_gl_ne_zero (n : ℕ) (hn : 2 ≤ n) :
    (∀ x : diagonalLie n F, LieAlgebra.ad F (diagonalLie n F) x = 0) ∧
      ∃ x : diagonalLie n F,
        LieAlgebra.ad F (Matrix (Fin n) (Fin n) F) (x : Matrix (Fin n) (Fin n) F) ≠ 0 := by
  refine ⟨fun x => ?_, ?_⟩
  · ext y i j
    change (⁅x, y⁆ : Matrix (Fin n) (Fin n) F) i j = 0
    change (⁅(x : Matrix (Fin n) (Fin n) F), (y : Matrix (Fin n) (Fin n) F)⁆) i j = 0
    rw [LieRing.of_associative_ring_bracket]
    have hx := TauCeti.mem_diagonalCartan_iff_isDiag.mp x.2
    have hy := TauCeti.mem_diagonalCartan_iff_isDiag.mp y.2
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    have h1 : ∑ k : Fin n, (x : Matrix _ _ F) i k * (y : Matrix _ _ F) k j =
        if i = j then (x : Matrix _ _ F) i i * (y : Matrix _ _ F) i i else 0 := by
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; rw [hx (Ne.symm hki), zero_mul]
        · intro h; exact absurd (Finset.mem_univ i) h
      · rw [ite_eq_right hij]
        apply Finset.sum_eq_zero
        intro k _
        by_cases hik : i = k
        · subst hik; rw [hy hij, mul_zero]
        · rw [hx hik, zero_mul]
    have h2 : ∑ k : Fin n, (y : Matrix _ _ F) i k * (x : Matrix _ _ F) k j =
        if i = j then (y : Matrix _ _ F) i i * (x : Matrix _ _ F) i i else 0 := by
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; rw [hy (Ne.symm hki), zero_mul]
        · intro h; exact absurd (Finset.mem_univ i) h
      · rw [ite_eq_right hij]
        apply Finset.sum_eq_zero
        intro k _
        by_cases hik : i = k
        · subst hik; rw [hx hij, mul_zero]
        · rw [hy hik, zero_mul]
    rw [h1, h2]
    split_ifs <;> ring
  · let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    let d : diagonalLie n F := ⟨Matrix.single i0 i0 (1 : F), by
      rw [TauCeti.mem_diagonalCartan_iff_isDiag]
      intro a b hab
      have hnot : ¬ (i0 = a ∧ i0 = b) := fun ⟨h1, h2⟩ => hab (h1.symm.trans h2)
      simp [hnot]⟩
    refine ⟨d, fun h => ?_⟩
    have hval := LinearMap.congr_fun h (Matrix.single i0 i1 (1 : F))
    simp only [LieAlgebra.ad_apply, LinearMap.zero_apply, d,
      Matrix.lie_single_self_single_of_ne h01] at hval
    have h10 := congrFun (congrFun hval i0) i1
    simp at h10

end Sec1_3

/-! ## §1.4 Abstract Lie algebras: structure constants and `dim ≤ 2` classification (pp. 4–5) -/

section Sec1_4

variable {F : Type*} [Field F]

/-- **Humphreys §1.4 (p. 4), `D1.4a`:** Every vector space `V` becomes an abelian Lie algebra
under the trivial bracket `[x, y] = 0`. -/
def AbelianLie (V : Type*) : Type _ := V

instance {V : Type*} [AddCommGroup V] : AddCommGroup (AbelianLie V) :=
  inferInstanceAs (AddCommGroup V)

instance {V : Type*} [AddCommGroup V] [Module F V] : Module F (AbelianLie V) :=
  inferInstanceAs (Module F V)

instance {V : Type*} [AddCommGroup V] : Bracket (AbelianLie V) (AbelianLie V) := ⟨fun _ _ => 0⟩

instance {V : Type*} [AddCommGroup V] : LieRing (AbelianLie V) where
  add_lie _ _ _ := by change (0 : V) = 0 + 0; simp
  lie_add _ _ _ := by change (0 : V) = 0 + 0; simp
  lie_self _ := rfl
  leibniz_lie _ _ _ := by change (0 : V) = 0 + 0; simp

instance {V : Type*} [AddCommGroup V] [Module F V] : LieAlgebra F (AbelianLie V) where
  lie_smul c _ _ := (smul_zero (M := F) (A := AbelianLie V) c).symm

instance {V : Type*} [AddCommGroup V] : IsLieAbelian (AbelianLie V) := ⟨fun _ _ => rfl⟩

/-- **Humphreys §1.4 (p. 4), `D1.4b`:** Structure constants `a_{ij}^k` of a Lie algebra `L`
relative to a finite basis `b : Module.Basis ι F L`, defined by `[b i, b j] = ∑ k, a i j k • b k`. -/
noncomputable def structureConstants {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra F L]
    (b : Module.Basis ι F L) (i j k : ι) : F :=
  b.repr ⁅b i, b j⁆ k

theorem lie_basis_eq_sum_structureConstants {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra F L]
    (b : Module.Basis ι F L) (i j : ι) :
    ⁅b i, b j⁆ = ∑ k : ι, structureConstants b i j k • b k := by
  simp [structureConstants]

/-- **Humphreys §1.4 (p. 5):** Structure constants of any Lie algebra satisfy the two
defining identities `(L2)` and `(L3)`. -/
theorem structureConstants_identities {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra F L]
    (b : Module.Basis ι F L) :
    (∀ i k, structureConstants b i i k = 0) ∧
    (∀ i j k, structureConstants b i j k + structureConstants b j i k = 0) ∧
    (∀ i j l m,
      ∑ k : ι, (structureConstants b i j k * structureConstants b k l m +
        structureConstants b j l k * structureConstants b k i m +
        structureConstants b l i k * structureConstants b k j m) = 0) := by
  refine ⟨fun i k => ?_, fun i j k => ?_, fun i j l m => ?_⟩
  · simp [structureConstants]
  · simp only [structureConstants]
    have hskew : ⁅b j, b i⁆ = -⁅b i, b j⁆ := by rw [← lie_skew (b i) (b j), neg_neg]
    rw [hskew, map_neg, Finsupp.coe_neg, Pi.neg_apply, add_neg_cancel]
  · have hjac : ⁅b i, ⁅b j, b l⁆⁆ + ⁅b j, ⁅b l, b i⁆⁆ + ⁅b l, ⁅b i, b j⁆⁆ = 0 :=
      lie_jacobi (b i) (b j) (b l)
    have hfinsupp_sum : ∀ (s : Finset ι) (g : ι → ι →₀ F),
        (∑ x ∈ s, g x) m = ∑ x ∈ s, g x m := fun s g => by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha]
    have hcoeff : ∀ p q r : ι, b.repr ⁅⁅b p, b q⁆, b r⁆ m =
        ∑ k : ι, structureConstants b p q k * structureConstants b k r m := fun p q r => by
      rw [lie_basis_eq_sum_structureConstants b p q, sum_lie]
      simp only [smul_lie, map_sum, map_smul]
      rw [hfinsupp_sum]
      simp [structureConstants]
    have hjac' : ⁅⁅b i, b j⁆, b l⁆ + ⁅⁅b j, b l⁆, b i⁆ + ⁅⁅b l, b i⁆, b j⁆ = 0 := by
      have s1 : ⁅⁅b i, b j⁆, b l⁆ = -⁅b l, ⁅b i, b j⁆⁆ := by rw [← lie_skew (b l) ⁅b i, b j⁆, neg_neg]
      have s2 : ⁅⁅b j, b l⁆, b i⁆ = -⁅b i, ⁅b j, b l⁆⁆ := by rw [← lie_skew (b i) ⁅b j, b l⁆, neg_neg]
      have s3 : ⁅⁅b l, b i⁆, b j⁆ = -⁅b j, ⁅b l, b i⁆⁆ := by rw [← lie_skew (b j) ⁅b l, b i⁆, neg_neg]
      rw [s1, s2, s3]
      have := congrArg Neg.neg hjac
      simpa [neg_add, add_assoc, add_comm, add_left_comm] using this
    have := congrArg (fun v => b.repr v m) hjac'
    simp only [map_add, map_zero, Finsupp.coe_add, Finsupp.coe_zero, Pi.add_apply, Pi.zero_apply,
      hcoeff] at this
    simpa only [Finset.sum_add_distrib] using this

/-- **Humphreys §1.4 (p. 5), converse:** Any family of scalars `a : ι → ι → ι → F` satisfying
`(L2)` (`a i i k = 0`, `a i j k + a j i k = 0`) and `(L3)` defines a Lie algebra structure on
`ι → F` with structure constants `a`. -/
structure StructureConstantData (ι F : Type*) [Fintype ι] [Field F] where
  a : ι → ι → ι → F
  self_zero : ∀ i k, a i i k = 0
  skew : ∀ i j k, a i j k + a j i k = 0
  jacobi : ∀ i j l m, ∑ k : ι, (a i j k * a k l m + a j l k * a k i m + a l i k * a k j m) = 0

/-- Carrier type for the abstract Lie algebra constructed from structure constants `D`. -/
def LieOfStructureConstants {ι F : Type*} [Fintype ι] [Field F]
    (_D : StructureConstantData ι F) : Type _ := ι → F

section FromStructureConstants

variable {ι : Type*} [Fintype ι] (D : StructureConstantData ι F)

instance : AddCommGroup (LieOfStructureConstants D) := inferInstanceAs (AddCommGroup (ι → F))
instance : Module F (LieOfStructureConstants D) := inferInstanceAs (Module F (ι → F))

@[ext]
theorem lieOfStructureConstants_ext {x y : LieOfStructureConstants D} (h : ∀ m, x m = y m) :
    x = y := funext h

instance : Bracket (LieOfStructureConstants D) (LieOfStructureConstants D) :=
  ⟨fun x y m => ∑ i : ι, ∑ j : ι, x i * y j * D.a i j m⟩

theorem lieOfStructureConstants_bracket (x y : LieOfStructureConstants D) (m : ι) :
    ⁅x, y⁆ m = ∑ i : ι, ∑ j : ι, x i * y j * D.a i j m := rfl

instance : LieRing (LieOfStructureConstants D) where
  add_lie x y z := by
    ext m
    change ∑ i : ι, ∑ j : ι, (x i + y i) * z j * D.a i j m =
      (∑ i : ι, ∑ j : ι, x i * z j * D.a i j m) + (∑ i : ι, ∑ j : ι, y i * z j * D.a i j m)
    simp only [add_mul, Finset.sum_add_distrib]
  lie_add x y z := by
    ext m
    change ∑ i : ι, ∑ j : ι, x i * (y j + z j) * D.a i j m =
      (∑ i : ι, ∑ j : ι, x i * y j * D.a i j m) + (∑ i : ι, ∑ j : ι, x i * z j * D.a i j m)
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
  lie_self x := by
    ext m
    change ∑ i : ι, ∑ j : ι, x i * x j * D.a i j m = 0
    let e := Fintype.equivFin ι
    have hsum : ∑ i : ι, ∑ j : ι, x i * x j * D.a i j m =
        ∑ p : Fin (Fintype.card ι), ∑ q : Fin (Fintype.card ι),
          x (e.symm p) * x (e.symm q) * D.a (e.symm p) (e.symm q) m := by
      rw [← e.symm.sum_comp]
      apply Finset.sum_congr rfl
      intro p _
      exact (e.symm.sum_comp _).symm
    rw [hsum]
    set g : Fin (Fintype.card ι) → Fin (Fintype.card ι) → F :=
      fun p q => x (e.symm p) * x (e.symm q) * D.a (e.symm p) (e.symm q) m
    have hg_diag : ∀ p, g p p = 0 := fun p => by simp [g, D.self_zero]
    have hg_skew : ∀ p q, g q p = -g p q := fun p q => by
      have hs := D.skew (e.symm p) (e.symm q) m
      have : D.a (e.symm q) (e.symm p) m = -D.a (e.symm p) (e.symm q) m :=
        eq_neg_of_add_eq_zero_right hs
      simp only [g, this]; ring
    have hsplit : ∑ p : Fin (Fintype.card ι), ∑ q : Fin (Fintype.card ι), g p q =
        (∑ p : Fin (Fintype.card ι), ∑ q ∈ Finset.univ.filter (p < ·), g p q) +
        (∑ p : Fin (Fintype.card ι), ∑ q ∈ Finset.univ.filter (· < p), g p q) +
        (∑ p : Fin (Fintype.card ι), g p p) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      have huniv : (Finset.univ : Finset (Fin (Fintype.card ι))) =
          Finset.univ.filter (p < ·) ∪ (Finset.univ.filter (· < p) ∪ {p}) := by
        ext q; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
          Finset.mem_singleton, true_and, true_iff]
        rcases lt_trichotomy p q with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h.symm)
        · exact Or.inr (Or.inl h)
      have hd1 : Disjoint (Finset.univ.filter (p < ·)) (Finset.univ.filter (· < p) ∪ {p}) := by
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_singleton] at hq1 hq2
        rcases hq2 with hlt | rfl
        · exact absurd (lt_trans hq1 hlt) (lt_irrefl p)
        · exact lt_irrefl q hq1
      have hd2 : Disjoint (Finset.univ.filter (· < p)) {p} := by
        rw [Finset.disjoint_singleton_right]; simp
      conv_lhs => rw [huniv]
      rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton, add_assoc]
    rw [hsplit]
    have hdiag0 : ∑ p : Fin (Fintype.card ι), g p p = 0 :=
      Finset.sum_eq_zero fun p _ => hg_diag p
    rw [hdiag0, add_zero]
    have hflip : ∑ p : Fin (Fintype.card ι), ∑ q ∈ Finset.univ.filter (· < p), g p q =
        ∑ p : Fin (Fintype.card ι), ∑ q ∈ Finset.univ.filter (p < ·), g q p := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    rw [hflip, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro r _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro q _
    rw [hg_skew r q, add_neg_cancel]
  leibniz_lie x y z := by
    ext m
    change (∑ i : ι, ∑ k : ι, x i * (∑ j : ι, ∑ l : ι, y j * z l * D.a j l k) * D.a i k m) =
      (∑ k : ι, ∑ l : ι, (∑ i : ι, ∑ j : ι, x i * y j * D.a i j k) * z l * D.a k l m) +
      (∑ j : ι, ∑ k : ι, y j * (∑ i : ι, ∑ l : ι, x i * z l * D.a i l k) * D.a j k m)
    have h1 : ∑ i : ι, ∑ k : ι, x i * (∑ j : ι, ∑ l : ι, y j * z l * D.a j l k) * D.a i k m =
        ∑ i : ι, ∑ j : ι, ∑ l : ι, x i * y j * z l * (∑ k : ι, D.a j l k * D.a i k m) := by
      trans (∑ i : ι, ∑ j : ι, ∑ l : ι, ∑ k : ι, x i * y j * z l * (D.a j l k * D.a i k m))
      · apply Finset.sum_congr rfl; intro i _
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro l _
        apply Finset.sum_congr rfl; intro k _
        ring
      · simp_rw [← Finset.mul_sum]
    have h2 : ∑ k : ι, ∑ l : ι, (∑ i : ι, ∑ j : ι, x i * y j * D.a i j k) * z l * D.a k l m =
        ∑ i : ι, ∑ j : ι, ∑ l : ι, x i * y j * z l * (∑ k : ι, D.a i j k * D.a k l m) := by
      trans (∑ i : ι, ∑ j : ι, ∑ l : ι, ∑ k : ι, x i * y j * z l * (D.a i j k * D.a k l m))
      · simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro l _
        apply Finset.sum_congr rfl; intro k _
        ring
      · simp_rw [← Finset.mul_sum]
    have h3 : ∑ j : ι, ∑ k : ι, y j * (∑ i : ι, ∑ l : ι, x i * z l * D.a i l k) * D.a j k m =
        ∑ i : ι, ∑ j : ι, ∑ l : ι, x i * y j * z l * (∑ k : ι, D.a i l k * D.a j k m) := by
      trans (∑ i : ι, ∑ j : ι, ∑ l : ι, ∑ k : ι, x i * y j * z l * (D.a i l k * D.a j k m))
      · simp_rw [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro l _
        apply Finset.sum_congr rfl; intro k _
        ring
      · simp_rw [← Finset.mul_sum]
    rw [h1, h2, h3, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro l _
    rw [← mul_add]
    congr 1
    rw [← Finset.sum_add_distrib]
    have hjac := D.jacobi i j l m
    have hterm : ∀ k : ι, D.a j l k * D.a i k m =
        D.a i j k * D.a k l m + D.a i l k * D.a j k m -
        (D.a i j k * D.a k l m + D.a j l k * D.a k i m + D.a l i k * D.a k j m) := fun k => by
      have s1 : D.a k i m = -D.a i k m := eq_neg_of_add_eq_zero_right (D.skew i k m)
      have s2 : D.a l i k = -D.a i l k := eq_neg_of_add_eq_zero_right (D.skew i l k)
      have s3 : D.a k j m = -D.a j k m := eq_neg_of_add_eq_zero_right (D.skew j k m)
      rw [s1, s2, s3]; ring
    calc
      ∑ k : ι, D.a j l k * D.a i k m
          = ∑ k : ι, (D.a i j k * D.a k l m + D.a i l k * D.a j k m -
              (D.a i j k * D.a k l m + D.a j l k * D.a k i m + D.a l i k * D.a k j m)) :=
            Finset.sum_congr rfl fun k _ => hterm k
      _ = (∑ k : ι, (D.a i j k * D.a k l m + D.a i l k * D.a j k m)) -
            ∑ k : ι, (D.a i j k * D.a k l m + D.a j l k * D.a k i m + D.a l i k * D.a k j m) :=
            Finset.sum_sub_distrib ..
      _ = ∑ k : ι, (D.a i j k * D.a k l m + D.a i l k * D.a j k m) := by rw [hjac, sub_zero]

instance : LieAlgebra F (LieOfStructureConstants D) where
  lie_smul c x y := by
    ext m
    change ∑ i : ι, ∑ j : ι, x i * (c * y j) * D.a i j m =
      c * ∑ i : ι, ∑ j : ι, x i * y j * D.a i j m
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring

/-- The standard basis of `LieOfStructureConstants D`. -/
noncomputable def lieOfStructureConstantsBasis [DecidableEq ι] :
    Module.Basis ι F (LieOfStructureConstants D) :=
  Module.Basis.ofEquivFun
    { toFun := fun x => (x : ι → F)
      invFun := fun x => (x : LieOfStructureConstants D)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The standard basis of `LieOfStructureConstants D` has structure constants literally equal
to `D.a`. -/
theorem structureConstants_lieOfStructureConstants [DecidableEq ι] (i j k : ι) :
    structureConstants (lieOfStructureConstantsBasis D) i j k = D.a i j k := by
  let ei : LieOfStructureConstants D := Pi.single i (1 : F)
  let ej : LieOfStructureConstants D := Pi.single j (1 : F)
  have hbi : lieOfStructureConstantsBasis D i = ei := by
    ext m
    change (lieOfStructureConstantsBasis D).repr (lieOfStructureConstantsBasis D i) m =
      (Pi.single i (1 : F) : ι → F) m
    simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  have hbj : lieOfStructureConstantsBasis D j = ej := by
    ext m
    change (lieOfStructureConstantsBasis D).repr (lieOfStructureConstantsBasis D j) m =
      (Pi.single j (1 : F) : ι → F) m
    simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  have h1 : structureConstants (lieOfStructureConstantsBasis D) i j k = ⁅ei, ej⁆ k := by
    rw [structureConstants, hbi, hbj]
    rfl
  rw [h1, lieOfStructureConstants_bracket]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [ei, ej]
    · intro b _ hbj; simp [ei, ej, hbj]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro a _ hai
    apply Finset.sum_eq_zero
    intro b _
    simp [ei, ej, Pi.single_apply, hai]
  · intro h; exact absurd (Finset.mem_univ i) h

end FromStructureConstants

/-! ### Classification of Lie algebras of dimension `≤ 2` (p. 5) -/

/-- **Humphreys §1.4 (p. 5):** Every 1-dimensional Lie algebra is abelian. -/
theorem isLieAbelian_of_finrank_eq_one {L : Type*} [LieRing L] [LieAlgebra F L]
    (h1 : Module.finrank F L = 1) : IsLieAbelian L := by
  constructor
  intro x y
  have := LinearMap.congr_fun (ad_eq_zero_of_finrank_eq_one (F := F) h1 x) y
  simpa using this

/-- **Humphreys §1.4 (p. 5):** Any two 1-dimensional Lie algebras over `F` are isomorphic. -/
theorem nonempty_lieEquiv_of_finrank_eq_one {L₁ L₂ : Type*}
    [LieRing L₁] [LieAlgebra F L₁] [LieRing L₂] [LieAlgebra F L₂]
    (h1 : Module.finrank F L₁ = 1) (h2 : Module.finrank F L₂ = 1) :
    Nonempty (L₁ ≃ₗ⁅F⁆ L₂) := by
  have : FiniteDimensional F L₁ := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional F L₂ := Module.finite_of_finrank_pos (by omega)
  have : IsLieAbelian L₁ := isLieAbelian_of_finrank_eq_one (F := F) h1
  have : IsLieAbelian L₂ := isLieAbelian_of_finrank_eq_one (F := F) h2
  let e : L₁ ≃ₗ[F] L₂ := LinearEquiv.ofFinrankEq L₁ L₂ (h1.trans h2.symm)
  exact ⟨{ e with map_lie' := fun {x y} => by simp [trivial_lie_zero] }⟩

/-- **Humphreys §1.4 (p. 5):** The unique nonabelian 2-dimensional Lie algebra over `F`,
reusing `TauCeti.LieAlgebra.AffineLine F` (`K × K` with `[u, v] = (0, u.1 * v.2 - u.2 * v.1)`).
Its basis `x = (0, 1)`, `y = (-1, 0)` satisfies Humphreys's literal relation `[x, y] = x`. -/
abbrev nonabelianDim2 (F : Type*) : Type _ := TauCeti.LieAlgebra.AffineLine F

/-- Basis vector `x = (0, 1)` of `nonabelianDim2 F`. -/
def nonabelianDim2X (F : Type*) [CommRing F] : nonabelianDim2 F := ((0 : F), (1 : F))

/-- Basis vector `y = (-1, 0)` of `nonabelianDim2 F`. -/
def nonabelianDim2Y (F : Type*) [CommRing F] : nonabelianDim2 F := ((-1 : F), (0 : F))

/-- Humphreys's literal relation `[x, y] = x` in `nonabelianDim2 F` (p. 5). -/
@[simp]
theorem lie_nonabelianDim2X_Y :
    ⁅nonabelianDim2X F, nonabelianDim2Y F⁆ = nonabelianDim2X F := by
  ext <;> simp [nonabelianDim2X, nonabelianDim2Y]

theorem finrank_nonabelianDim2 : Module.finrank F (nonabelianDim2 F) = 2 := by
  change Module.finrank F (F × F) = 2
  rw [Module.finrank_prod, Module.finrank_self]

theorem not_isLieAbelian_nonabelianDim2 : ¬ IsLieAbelian (nonabelianDim2 F) := by
  intro h
  have h0 : ⁅nonabelianDim2X F, nonabelianDim2Y F⁆ = 0 := h.trivial _ _
  rw [lie_nonabelianDim2X_Y] at h0
  have := congrArg Prod.snd h0
  simp [nonabelianDim2X] at this

/-- **Humphreys §1.4 (p. 5):** Classification of 2-dimensional Lie algebras:
every 2-dimensional Lie algebra over an arbitrary field `F` is either abelian or isomorphic
to `nonabelianDim2 F` (with basis `(x, y)` satisfying `[x, y] = x`). -/
theorem dim_two_classification {L : Type*} [LieRing L] [LieAlgebra F L]
    (h2 : Module.finrank F L = 2) :
    IsLieAbelian L ∨ Nonempty (L ≃ₗ⁅F⁆ nonabelianDim2 F) := by
  by_cases hab : IsLieAbelian L
  · exact Or.inl hab
  · right
    have : FiniteDimensional F L := Module.finite_of_finrank_pos (by omega)
    let b := Module.finBasisOfFinrankEq F L h2
    have hrep_b : ∀ u : L, u = b.repr u 0 • b 0 + b.repr u 1 • b 1 := fun u => by
      have h := (b.sum_repr u).symm
      rwa [Fin.sum_univ_two] at h
    have hb01 : ⁅b 0, b 1⁆ ≠ 0 := by
      intro h0
      apply hab
      constructor
      intro u v
      have h10 : ⁅b 1, b 0⁆ = 0 := by rw [← lie_skew, h0, neg_zero]
      rw [hrep_b u, hrep_b v, add_lie, lie_add, lie_add, smul_lie, smul_lie, smul_lie, smul_lie,
        lie_smul, lie_smul, lie_smul, lie_smul, lie_self, lie_self, h0, h10]
      simp
    set x : L := ⁅b 0, b 1⁆
    have hex_y : ∃ y : L, LinearIndependent F ![x, y] := by
      by_cases h0 : b 0 ∈ F ∙ x
      · refine ⟨b 1, ?_⟩
        rw [Fintype.linearIndependent_iff]
        intro g hg
        rw [Fin.sum_univ_two] at hg
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hg
        rcases Submodule.mem_span_singleton.mp h0 with ⟨c, hc⟩
        have hc0 : c ≠ 0 := by
          rintro rfl; simp only [zero_smul] at hc
          exact b.ne_zero 0 hc.symm
        have hlin : (g 0 * c⁻¹) • b 0 + g 1 • b 1 = 0 := by
          have hx' : x = c⁻¹ • b 0 := by rw [← hc, inv_smul_smul₀ hc0]
          rw [hx', smul_smul] at hg; exact hg
        have hdep := Fintype.linearIndependent_iff.mp b.linearIndependent ![g 0 * c⁻¹, g 1]
          (by simpa [Fin.sum_univ_two] using hlin)
        intro i; fin_cases i
        · have := hdep 0; simp [hc0] at this; exact this
        · exact hdep 1
      · refine ⟨b 0, ?_⟩
        rw [Fintype.linearIndependent_iff]
        intro g hg
        rw [Fin.sum_univ_two] at hg
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hg
        by_cases hg1 : g 1 = 0
        · rw [hg1, zero_smul, add_zero] at hg
          have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right hb01
          intro i; fin_cases i <;> assumption
        · exfalso
          apply h0
          rw [Submodule.mem_span_singleton]
          refine ⟨-((g 1)⁻¹ * g 0), ?_⟩
          have h1 : g 1 • b 0 = -(g 0 • x) := eq_neg_of_add_eq_zero_right hg
          have h2' := congrArg ((g 1)⁻¹ • ·) h1
          simp only [inv_smul_smul₀ hg1, smul_neg, smul_smul] at h2'
          rw [neg_smul]
          exact h2'.symm
    obtain ⟨y, hli⟩ := hex_y
    let B : Module.Basis (Fin 2) F L := basisOfLinearIndependentOfCardEqFinrank hli (by simp [h2])
    have hB0 : B 0 = x := by simp [B]
    have hB1 : B 1 = y := by simp [B]
    have hrep_B : ∀ u : L, u = B.repr u 0 • x + B.repr u 1 • y := fun u => by
      have h := (B.sum_repr u).symm
      rw [Fin.sum_univ_two, hB0, hB1] at h
      exact h
    have hbr_span : ∀ u v : L, ⁅u, v⁆ ∈ F ∙ x := by
      intro u v
      have h10 : ⁅b 1, b 0⁆ = -x := by rw [← lie_skew (b 1) (b 0)]
      rw [hrep_b u, hrep_b v, add_lie, lie_add, lie_add, smul_lie, smul_lie, smul_lie, smul_lie,
        lie_smul, lie_smul, lie_smul, lie_smul, lie_self, lie_self, h10]
      simp only [smul_zero, zero_add, add_zero, smul_neg, smul_smul]
      rw [← sub_eq_add_neg, ← sub_smul]
      exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hbr_span x y)
    have hxy : ⁅x, y⁆ = a • x := ha.symm
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hxy
      apply hab
      constructor
      intro u v
      have hyx : ⁅y, x⁆ = 0 := by rw [← lie_skew y x, hxy, neg_zero]
      rw [hrep_B u, hrep_B v, add_lie, lie_add, lie_add, smul_lie, smul_lie, smul_lie, smul_lie,
        lie_smul, lie_smul, lie_smul, lie_smul, lie_self, lie_self, hxy, hyx]
      simp
    let φ : L →ₗ[F] nonabelianDim2 F :=
      B.constr F ![nonabelianDim2X F, a • nonabelianDim2Y F]
    have hφx : φ x = nonabelianDim2X F := by rw [← hB0]; simp [φ]
    have hφy : φ y = a • nonabelianDim2Y F := by rw [← hB1]; simp [φ]
    have hφ_lie : ∀ u v : L, φ ⁅u, v⁆ = ⁅φ u, φ v⁆ := by
      intro u v
      have hyx : ⁅y, x⁆ = -(a • x) := by rw [← lie_skew y x, hxy]
      rw [hrep_B u, hrep_B v]
      simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, hxy, hyx, map_add, map_smul,
        map_neg, map_zero, hφx, hφy, lie_nonabelianDim2X_Y]
      have hyx' : ⁅nonabelianDim2Y F, nonabelianDim2X F⁆ = -nonabelianDim2X F := by
        rw [← lie_skew (nonabelianDim2Y F) (nonabelianDim2X F), lie_nonabelianDim2X_Y]
      simp only [hyx', smul_zero, add_zero, zero_add, smul_neg, smul_smul]
      apply Prod.ext
      · simp [nonabelianDim2X]
      · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_neg, nonabelianDim2X, smul_eq_mul]
        ring
    have hφ_inj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu
      rw [LinearMap.mem_ker, hrep_B u, map_add, map_smul, map_smul, hφx, hφy] at hu
      have h1 := congrArg Prod.fst hu
      have h2' := congrArg Prod.snd hu
      simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Prod.fst_zero,
        Prod.snd_zero, nonabelianDim2X, nonabelianDim2Y, smul_eq_mul, mul_zero, zero_add,
        mul_one, add_zero, mul_neg] at h1 h2'
      have hb1 : B.repr u 1 = 0 := by
        have : B.repr u 1 * a = 0 := by linear_combination -h1
        exact (mul_eq_zero.mp this).resolve_right ha0
      rw [hrep_B u, h2', hb1, zero_smul, zero_smul, add_zero]
    have hφ_bij : Function.Bijective φ :=
      ⟨hφ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (h2.trans finrank_nonabelianDim2.symm)).mp hφ_inj⟩
    exact ⟨{ LinearEquiv.ofBijective φ hφ_bij with map_lie' := fun {u v} => hφ_lie u v }⟩

end Sec1_4

/-! Scoped associative-ring `LieRing` instances for `Matrix` and `Module.End` only, avoiding the
blanket `LieRing.ofAssociativeRing` diamond on `Prod` (which would hijack `nonabelianDim2`). -/
namespace AssocLie

scoped instance instLieRingMatrix {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [Ring R] :
    LieRing (Matrix n n R) := LieRing.ofAssociativeRing

scoped instance instLieRingEnd {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] :
    LieRing (Module.End R M) := LieRing.ofAssociativeRing

end AssocLie

end HumphreysCh1
