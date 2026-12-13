import Humphreys.Ch2.CompleteReducibility6
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.Algebra.Lie.Sl2.Classification
import TauCeti.Algebra.Lie.Sl2.ClebschGordan
import TauCeti.Algebra.Lie.Sl2.Decomposition
import TauCeti.Algebra.Lie.Sl2.RangeKer
import TauCeti.Algebra.Lie.Sl2.Spectrum
import TauCeti.Algebra.Lie.Sl2.Standard

/-!
# Humphreys, Chapter II, §7 — Representations of `sl(2, F)` (pp. 31–34)

Formalization of J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*
(Springer GTM 9, 1972; 3rd printing, revised, 1980), Chapter II, §7:

- **§7.1 Weights and maximal vectors (pp. 31–32):** Weight spaces `V_λ` of `h`, diagonalizability
  of `h`, **Lemma 7.1** (`x · V_λ ⊆ V_{λ+2}`, `y · V_λ ⊆ V_{λ-2}`), nilpotence of `x` and `y`,
  definition of maximal vector (`v ≠ 0`, `h · v = λ v`, `x · v = 0`), and existence of maximal
  vectors in every nonzero finite-dimensional `sl(2, F)`-module.
- **§7.2 Classification of irreducible modules (pp. 32–34):** **Lemma 7.2(a)–(c)** (exact action
  formulas on `v_i = (1/i!) y^i · v_0`), **Theorem 7.2(a)–(c)** (weight decomposition, unique
  highest weight `m = dim V - 1`, uniqueness up to isomorphism `V ≃ V(m)`), **Corollary 7.2**
  (integer weights with symmetric multiplicities, summand count `dim V_0 + dim V_1`), and the Weyl
  automorphism `τ = exp φ(x) exp φ(-y) exp φ(x)` satisfying `τ φ(h) τ⁻¹ = -φ(h)`, `τ(V_μ) = V_{-μ}`,
  and exact basis formula `τ(v_i) = (-1)^(m-i) v_{m-i}` on `V(m)` (documenting Humphreys's p. 33–34
  prose sign slip `v_{m-i}`).
- **Exercises 7.1–7.7 (p. 34):**
  - `Ex. 7.1` (**Fidelity Hold #2**): counterexample at `V = 0` (`PUnit`) + repaired proof via
    Lie's Theorem on `B = span {h, x}` under `[Nontrivial V]`.
  - `Ex. 7.2`: explicit decomposition `sl(3, F) ≃ V(0) ⊕ V(1) ⊕ V(1) ⊕ V(2)` over upper-left `sl(2, F)`.
  - `Ex. 7.3`: Humphreys's explicit module `HumphreysVm F m` via Lemma 7.2 formulas is a well-defined
    irreducible `sl(2, F)`-module for all `m ≥ 0`.
  - `Ex. 7.4`: derivation action on `F[X, Y] = MvPolynomial (Fin 2) F`; degree-`m` homogeneous
    subspace is invariant and irreducible of highest weight `m`.
  - `Ex. 7.5`: prime characteristic `p > 0`: BOTH Ex. 7.3 and Ex. 7.4 models are irreducible for
    `m < p` (including `p = 2, m = 1`) and reducible for `m = p`.
  - `Ex. 7.6`: Clebsch–Gordan rule `V(m) ⊗ V(n) ≃ ⨁_{k=0}^{min m n} V(m + n - 2k)` and
    specialization `V(3) ⊗ V(7) ≃ V(4) ⊕ V(6) ⊕ V(8) ⊕ V(10)`.
  - `Ex. 7.7` (**Fidelity Hold #3**): infinite-dimensional Verma module `Z(λ)` on `ℕ →₀ F`; `(a)`
    and `(c)` literal; `(b)` kernel-proved counterexample at `i = 0, λ = -1` (`Z(-1)/Im φ = 0` is
    not irreducible per §6.1 p. 25) + repaired theorem under explicit guard `0 < i` for
    irreducibility of `Z(λ)/Im φ` and non-complete-reducibility of `Z(λ)`.
-/

open Matrix LieAlgebra LieModule Module Module.End
open HumphreysCh1
open scoped TensorProduct DirectSum

namespace HumphreysCh2

open scoped HumphreysCh1.AssocLie

abbrev Sl2 (F : Type*) [CommRing F] := LieAlgebra.SpecialLinear.sl (Fin 2) F

/-! ### Alignment between `sl2X, sl2Y, sl2H` and `TauCeti.slFinTwoBasis` -/

section Sl2BasisAlign

variable {F : Type*} [CommRing F]

theorem slFinTwoBasis_zero_eq_sl2X : TauCeti.slFinTwoBasis F 0 = sl2X F := by
  apply Subtype.ext; ext i j
  rw [TauCeti.slFinTwoBasis_zero, LieAlgebra.SpecialLinear.val_single]
  fin_cases i <;> fin_cases j <;> simp [sl2X]

theorem slFinTwoBasis_one_eq_sl2Y : TauCeti.slFinTwoBasis F 1 = sl2Y F := by
  apply Subtype.ext; ext i j
  rw [TauCeti.slFinTwoBasis_one, LieAlgebra.SpecialLinear.val_single]
  fin_cases i <;> fin_cases j <;> simp [sl2Y]

theorem slFinTwoBasis_two_eq_sl2H : TauCeti.slFinTwoBasis F 2 = sl2H F := by
  apply Subtype.ext; ext i j
  rw [TauCeti.slFinTwoBasis_two, LieAlgebra.SpecialLinear.val_singleSubSingle]
  fin_cases i <;> fin_cases j <;> simp [sl2H]

/-- The standard `sl₂` triple `(sl2H F, sl2X F, sl2Y F)` in `sl(2, F)`. -/
theorem isSl2Triple_sl2 [Nontrivial F] : IsSl2Triple (sl2H F) (sl2X F) (sl2Y F) := by
  rw [← slFinTwoBasis_two_eq_sl2H, ← slFinTwoBasis_zero_eq_sl2X, ← slFinTwoBasis_one_eq_sl2Y,
    TauCeti.slFinTwoBasis_two, TauCeti.slFinTwoBasis_zero, TauCeti.slFinTwoBasis_one]
  exact TauCeti.isSl2Triple_single (R := F) (i := (0 : Fin 2)) (j := 1) zero_ne_one

/-- Helper: Build a representation `sl(2, F) →ₗ⁅F⁆ End M` from operators `(E, Fop, H)` satisfying
the standard `sl₂` bracket relations. -/
noncomputable def sl2RepOfOps {M : Type*} [AddCommGroup M] [Module F M]
    (E Fop H : Module.End F M)
    (hef : ⁅E, Fop⁆ = H) (hhe : ⁅H, E⁆ = (2 : F) • E) (hhf : ⁅H, Fop⁆ = -((2 : F) • Fop)) :
    Sl2 F →ₗ⁅F⁆ Module.End F M :=
  TauCeti.lieHomOfSl2Basis (TauCeti.slFinTwoBasis F)
    (TauCeti.lie_slFinTwoBasis_zero_one F)
    (TauCeti.lie_slFinTwoBasis_two_zero F)
    (TauCeti.lie_slFinTwoBasis_two_one F)
    E Fop H hef hhe hhf

@[simp]
theorem sl2RepOfOps_sl2X {M : Type*} [AddCommGroup M] [Module F M]
    (E Fop H : Module.End F M)
    (hef : ⁅E, Fop⁆ = H) (hhe : ⁅H, E⁆ = (2 : F) • E) (hhf : ⁅H, Fop⁆ = -((2 : F) • Fop)) :
    sl2RepOfOps E Fop H hef hhe hhf (sl2X F) = E := by
  rw [← slFinTwoBasis_zero_eq_sl2X, sl2RepOfOps, TauCeti.lieHomOfSl2Basis_apply]; rfl

@[simp]
theorem sl2RepOfOps_sl2Y {M : Type*} [AddCommGroup M] [Module F M]
    (E Fop H : Module.End F M)
    (hef : ⁅E, Fop⁆ = H) (hhe : ⁅H, E⁆ = (2 : F) • E) (hhf : ⁅H, Fop⁆ = -((2 : F) • Fop)) :
    sl2RepOfOps E Fop H hef hhe hhf (sl2Y F) = Fop := by
  rw [← slFinTwoBasis_one_eq_sl2Y, sl2RepOfOps, TauCeti.lieHomOfSl2Basis_apply]; rfl

@[simp]
theorem sl2RepOfOps_sl2H {M : Type*} [AddCommGroup M] [Module F M]
    (E Fop H : Module.End F M)
    (hef : ⁅E, Fop⁆ = H) (hhe : ⁅H, E⁆ = (2 : F) • E) (hhf : ⁅H, Fop⁆ = -((2 : F) • Fop)) :
    sl2RepOfOps E Fop H hef hhe hhf (sl2H F) = H := by
  rw [← slFinTwoBasis_two_eq_sl2H, sl2RepOfOps, TauCeti.lieHomOfSl2Basis_apply]; rfl

end Sl2BasisAlign

/-! ## §7.1 Weights and maximal vectors (pp. 31–32) -/

section Sec7_1

variable {F : Type*} [Field F]

/-- **Humphreys §7.1 (p. 31):** The weight space `V_λ = {v ∈ V | h · v = λ • v}` of an
`sl(2, F)`-module `V` for scalar `λ ∈ F`. -/
def sl2WeightSpace (V : Type*) [AddCommGroup V] [Module F V]
    [LieRingModule (Sl2 F) V] [LieModule F (Sl2 F) V] (lam : F) : Submodule F V :=
  (LieModule.toEnd F (Sl2 F) V (sl2H F)).eigenspace lam

@[simp]
theorem mem_sl2WeightSpace_iff {V : Type*} [AddCommGroup V] [Module F V]
    [LieRingModule (Sl2 F) V] [LieModule F (Sl2 F) V] {lam : F} {v : V} :
    v ∈ sl2WeightSpace (F := F) V lam ↔ ⁅sl2H F, v⁆ = lam • v := by
  simp [sl2WeightSpace]

/-- **Humphreys §7.1 (p. 32):** A **maximal vector** of weight `λ` in an `sl(2, F)`-module `V`
is a **nonzero** vector `v ∈ V_λ` annihilated by `x` (`x · v = 0`). -/
def IsMaximalVector {V : Type*} [AddCommGroup V] [Module F V]
    [LieRingModule (Sl2 F) V] [LieModule F (Sl2 F) V] (v : V) (lam : F) : Prop :=
  v ≠ 0 ∧ ⁅sl2H F, v⁆ = lam • v ∧ ⁅sl2X F, v⁆ = 0

/-- **Lemma 7.1** (Humphreys pp. 31–32): If `v ∈ V_λ`, then `x · v ∈ V_{λ + 2}` and
`y · v ∈ V_{λ - 2}`. Holds in arbitrary characteristic and dimension. -/
theorem lemma_7_1 {V : Type*} [AddCommGroup V] [Module F V]
    [LieRingModule (Sl2 F) V] [LieModule F (Sl2 F) V] {lam : F} {v : V}
    (hv : v ∈ sl2WeightSpace (F := F) V lam) :
    ⁅sl2X F, v⁆ ∈ sl2WeightSpace (F := F) V (lam + 2) ∧
    ⁅sl2Y F, v⁆ ∈ sl2WeightSpace (F := F) V (lam - 2) := by
  rw [mem_sl2WeightSpace_iff] at hv
  rw [mem_sl2WeightSpace_iff, mem_sl2WeightSpace_iff]
  constructor
  · have hbr : ⁅sl2H F, sl2X F⁆ = (2 : F) • sl2X F := by
      rw [← slFinTwoBasis_two_eq_sl2H, ← slFinTwoBasis_zero_eq_sl2X]
      exact TauCeti.lie_slFinTwoBasis_two_zero F
    have hleib := leibniz_lie (sl2H F) (sl2X F) v
    rw [hbr, smul_lie, hv, lie_smul] at hleib
    rw [hleib, add_smul, add_comm]
  · have hbr : ⁅sl2H F, sl2Y F⁆ = -((2 : F) • sl2Y F) := by
      rw [← slFinTwoBasis_two_eq_sl2H, ← slFinTwoBasis_one_eq_sl2Y]
      exact TauCeti.lie_slFinTwoBasis_two_one F
    have hleib := leibniz_lie (sl2H F) (sl2Y F) v
    rw [hbr, neg_lie, smul_lie, hv, lie_smul] at hleib
    rw [hleib, sub_smul, sub_eq_neg_add]

open Classical in
/-- **Humphreys §7.1 (pp. 31–32):** On any finite-dimensional `sl(2, F)`-module (`CharZero F`),
`h` acts diagonalizably (`V = ⨁_λ V_λ`), and `x, y` act nilpotently; if `V ≠ 0`, `V` contains a
maximal vector. -/
theorem sl2_weightSpace_decomp_and_maximal [CharZero F] [IsAlgClosed F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [LieRingModule (Sl2 F) V] [LieModule F (Sl2 F) V] :
    DirectSum.IsInternal (fun lam : F => sl2WeightSpace (F := F) V lam) ∧
    IsNilpotent (LieModule.toEnd F (Sl2 F) V (sl2X F)) ∧
    IsNilpotent (LieModule.toEnd F (Sl2 F) V (sl2Y F)) ∧
    (Nontrivial V → ∃ (v : V) (lam : F), IsMaximalVector (F := F) v lam) := by
  have hhtop : ⨆ lam : F, sl2WeightSpace (F := F) V lam = ⊤ :=
    TauCeti.iSup_eigenspace_toEnd_eq_top (K := F) (M := V) (isSl2Triple_sl2 (F := F))
  have hint : DirectSum.IsInternal (fun lam : F => sl2WeightSpace (F := F) V lam) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (LieModule.toEnd F (Sl2 F) V (sl2H F)).eigenspaces_iSupIndep hhtop
  have hnilX : IsNilpotent (LieModule.toEnd F (Sl2 F) V (sl2X F)) :=
    (isSl2Triple_sl2 (F := F)).isNilpotent_toEnd_e (K := F) (M := V)
  have hnilY : IsNilpotent (LieModule.toEnd F (Sl2 F) V (sl2Y F)) :=
    (isSl2Triple_sl2 (F := F)).isNilpotent_toEnd_f (K := F) (M := V)
  refine ⟨hint, hnilX, hnilY, fun hnt => ?_⟩
  obtain ⟨w, n, hP⟩ := TauCeti.exists_hasPrimitiveVectorWith (K := F) V (isSl2Triple_sl2 (F := F))
  exact ⟨w, (n : F), hP.ne_zero, hP.lie_h, hP.lie_e⟩

end Sec7_1

/-! ## §7.2 Classification of irreducible modules (pp. 32–34) -/

section Sec7_2

variable {F : Type*} [Field F] [CharZero F]

/-- **Humphreys §7.2 (p. 32):** The weight-string vectors `v_i = (1 / i!) y^i · v_0` attached to a
maximal vector `v_0` of an `sl(2, F)`-module `V` (even infinite-dimensional). -/
noncomputable def sl2StringVec {V : Type*} [AddCommGroup V] [Module F V]
    [LieRingModule (Sl2 F) V] [LieModule F (Sl2 F) V] (v0 : V) (i : ℕ) : V :=
  ((i.factorial : F)⁻¹) • ((LieModule.toEnd F (Sl2 F) V (sl2Y F) ^ i) v0)

/-- **Lemma 7.2(a)–(c)** (Humphreys p. 32): For any maximal vector `v_0` of weight `λ` in an
`sl(2, F)`-module `V` (`CharZero F`), the vectors `v_i = (1 / i!) y^i · v_0` (`i ≥ 0`) satisfy:
- `(a)` `h · v_i = (λ - 2i) v_i`
- `(b)` `y · v_i = (i + 1) v_{i+1}`
- `(c)` `x · v_0 = 0` and `x · v_{i+1} = (λ - i) v_i` (i.e., `x · v_i = (λ - i + 1) v_{i-1}` for `i ≥ 1`). -/
theorem lemma_7_2 {V : Type*} [AddCommGroup V] [Module F V]
    [LieRingModule (Sl2 F) V] [LieModule F (Sl2 F) V] {v0 : V} {lam : F}
    (hmax : IsMaximalVector (F := F) v0 lam) :
    (∀ i : ℕ, ⁅sl2H F, sl2StringVec (F := F) v0 i⁆ = (lam - 2 * (i : F)) • sl2StringVec (F := F) v0 i) ∧
    (∀ i : ℕ, ⁅sl2Y F, sl2StringVec (F := F) v0 i⁆ = ((i + 1 : ℕ) : F) • sl2StringVec (F := F) v0 (i + 1)) ∧
    (⁅sl2X F, sl2StringVec (F := F) v0 0⁆ = 0 ∧
     ∀ i : ℕ, ⁅sl2X F, sl2StringVec (F := F) v0 (i + 1)⁆ = (lam - (i : F)) • sl2StringVec (F := F) v0 i) := by
  have hb : ∀ i : ℕ, ⁅sl2Y F, sl2StringVec (F := F) v0 i⁆ =
      ((i + 1 : ℕ) : F) • sl2StringVec (F := F) v0 (i + 1) := by
    intro i
    simp only [sl2StringVec, lie_smul, smul_smul]
    have hpow : ⁅sl2Y F, (LieModule.toEnd F (Sl2 F) V (sl2Y F) ^ i) v0⁆ =
        (LieModule.toEnd F (Sl2 F) V (sl2Y F) ^ (i + 1)) v0 := by
      rw [pow_succ', mul_apply_eq_comp]; rfl
    rw [hpow, Nat.factorial_succ, Nat.cast_mul, mul_inv, ← mul_assoc]
    have hi1 : ((i + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
    rw [mul_inv_cancel₀ hi1, one_mul]
  have ha : ∀ i : ℕ, ⁅sl2H F, sl2StringVec (F := F) v0 i⁆ =
      (lam - 2 * (i : F)) • sl2StringVec (F := F) v0 i := by
    intro i
    induction i with
    | zero =>
      simp only [sl2StringVec, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
        one_apply_eq_self, one_smul, Nat.cast_zero, mul_zero, sub_zero]
      exact hmax.2.1
    | succ i ih =>
      have hi1 : ((i + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
      have h1 := (lemma_7_1 (mem_sl2WeightSpace_iff.mpr ih)).2
      rw [mem_sl2WeightSpace_iff, hb i, lie_smul, smul_comm] at h1
      have hsc : lam - 2 * (i : F) - 2 = lam - 2 * ((i + 1 : ℕ) : F) := by push_cast; ring
      rw [hsc] at h1
      have h2 := congrArg (((i + 1 : ℕ) : F)⁻¹ • ·) h1
      rw [smul_smul, smul_smul, inv_mul_cancel₀ hi1, one_smul, one_smul] at h2
      exact h2
  have hc0 : ⁅sl2X F, sl2StringVec (F := F) v0 0⁆ = 0 := by
    simp only [sl2StringVec, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
      one_apply_eq_self, one_smul]
    exact hmax.2.2
  have hcs : ∀ i : ℕ, ⁅sl2X F, sl2StringVec (F := F) v0 (i + 1)⁆ =
      (lam - (i : F)) • sl2StringVec (F := F) v0 i := by
    intro i
    induction i with
    | zero =>
      have hxy : ⁅sl2X F, sl2Y F⁆ = sl2H F := by
        rw [← slFinTwoBasis_zero_eq_sl2X, ← slFinTwoBasis_one_eq_sl2Y, ← slFinTwoBasis_two_eq_sl2H]
        exact TauCeti.lie_slFinTwoBasis_zero_one F
      have hv1 : sl2StringVec (F := F) v0 1 = ⁅sl2Y F, sl2StringVec (F := F) v0 0⁆ := by
        simpa using (hb 0).symm
      rw [hv1, leibniz_lie, hxy, ha 0, hc0, lie_zero, add_zero]
      simp
    | succ i ih =>
      have hi2 : ((i + 2 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hxy : ⁅sl2X F, sl2Y F⁆ = sl2H F := by
        rw [← slFinTwoBasis_zero_eq_sl2X, ← slFinTwoBasis_one_eq_sl2Y, ← slFinTwoBasis_two_eq_sl2H]
        exact TauCeti.lie_slFinTwoBasis_zero_one F
      have hstep : ((i + 2 : ℕ) : F) • ⁅sl2X F, sl2StringVec (F := F) v0 (i + 2)⁆ =
          ((i + 2 : ℕ) : F) • ((lam - ((i + 1 : ℕ) : F)) • sl2StringVec (F := F) v0 (i + 1)) := by
        rw [← lie_smul, ← hb (i + 1), leibniz_lie, hxy, ha (i + 1), ih, lie_smul, hb i,
          smul_smul, ← add_smul, smul_smul]
        congr 1; push_cast; ring
      have h2 := congrArg (((i + 2 : ℕ) : F)⁻¹ • ·) hstep
      rw [smul_smul, smul_smul, inv_mul_cancel₀ hi2, one_smul, one_smul] at h2
      exact h2
  exact ⟨ha, hb, hc0, hcs⟩

/-- **Theorem 7.2(a)–(c)** (Humphreys p. 33): Let `V` be a finite-dimensional irreducible
`sl(2, F)`-module (`CharZero F`, `IsAlgClosed F`), and let `m = dim V - 1`. Then:
- `(a)` `V` is the internal direct sum of the weight spaces `V_{m - 2i}` (`0 ≤ i ≤ m`), each
  1-dimensional (`dim V_{m - 2i} = 1`), and `V_μ = ⊥` for all other `μ ∈ F`.
- `(b)` `V` has a maximal vector of weight `m : F`, unique up to nonzero scalar multiples (and no
  maximal vectors of any other weight).
- `(c)` Any maximal vector `v₀` produces a basis `(v₀, …, v_m)` (`v_i = (1/i!) y^i v₀`, `v_{m+1} = 0`)
  satisfying Lemma 7.2(a)–(c), and `V ≃ₗ⁅F, Sl2 F⁆ TauCeti.Sl2Std F m` (unique up to isomorphism
  for each dimension `m + 1`). -/
theorem theorem_7_2 [IsAlgClosed F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [LieRingModule (Sl2 F) V] [LieModule F (Sl2 F) V]
    [LieModule.IsIrreducible F (Sl2 F) V] :
    let m := Module.finrank F V - 1
    -- (a) Weight space decomposition & 1-dim weight spaces
    (Module.finrank F V = m + 1 ∧
     DirectSum.IsInternal (fun i : Fin (m + 1) => sl2WeightSpace (F := F) V ((m : F) - 2 * (i : F))) ∧
     (∀ i : Fin (m + 1), Module.finrank F (sl2WeightSpace (F := F) V ((m : F) - 2 * (i : F))) = 1) ∧
     (∀ μ : F, (∀ i : Fin (m + 1), μ ≠ (m : F) - 2 * (i : F)) → sl2WeightSpace (F := F) V μ = ⊥)) ∧
    -- (b) Unique maximal vector up to scalar, of weight `m`
    ((∃ v0 : V, IsMaximalVector (F := F) v0 (m : F)) ∧
     ∀ v0 v1 : V, ∀ lam0 lam1 : F,
       IsMaximalVector (F := F) v0 lam0 → IsMaximalVector (F := F) v1 lam1 →
       lam0 = (m : F) ∧ lam1 = (m : F) ∧ ∃ c : F, c ≠ 0 ∧ v1 = c • v0) ∧
    -- (c) Explicit basis `(v_0, …, v_m)` with `v_{m+1} = 0`, and `V ≃ Sl2Std F m`
    ((∀ v0 : V, IsMaximalVector (F := F) v0 (m : F) →
        sl2StringVec (F := F) v0 (m + 1) = 0 ∧
        LinearIndependent F (fun i : Fin (m + 1) => sl2StringVec (F := F) v0 i.1) ∧
        Submodule.span F (Set.range (fun i : Fin (m + 1) => sl2StringVec (F := F) v0 i.1)) = ⊤) ∧
     Nonempty (V ≃ₗ⁅F, Sl2 F⁆ TauCeti.Sl2Std F m)) := by
  have hnt : Nontrivial V := LieModule.nontrivial_of_isIrreducible F (Sl2 F) V
  obtain ⟨n, ⟨e⟩, huniq_n⟩ := TauCeti.Sl2Std.existsUnique_nonempty_lieModuleEquiv (K := F) (M := V)
  have hdimV : Module.finrank F V = n + 1 := by
    rw [e.toLinearEquiv.finrank_eq, TauCeti.Sl2Std.finrank_eq]
  have hm_eq : Module.finrank F V - 1 = n := by omega
  -- Transport weight-space facts from `TauCeti.Sl2Std F n` via `e : V ≃ₗ⁅F, Sl2 F⁆ Sl2Std F n`!
  have he_lie : ∀ (z : Sl2 F) (v : V), e ⁅z, v⁆ = ⁅z, e v⁆ := fun z v => e.map_lie' (x := z) (m := v)
  have hws_map : ∀ μ : F, (sl2WeightSpace (F := F) V μ).map e.toLinearEquiv.toLinearMap =
      (TauCeti.Sl2Std.diag F n).eigenspace μ := by
    intro μ
    ext w
    simp only [Submodule.mem_map, mem_sl2WeightSpace_iff, Module.End.mem_eigenspace_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have h1 : ⁅sl2H F, e v⁆ = μ • e v := by
        rw [← he_lie, hv, map_smul]
      rw [← slFinTwoBasis_two_eq_sl2H, TauCeti.Sl2Std.lie_slFinTwoBasis_two] at h1
      exact h1
    · intro hw
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      apply e.injective
      rw [he_lie, map_smul, e.apply_symm_apply, ← slFinTwoBasis_two_eq_sl2H,
        TauCeti.Sl2Std.lie_slFinTwoBasis_two]
      exact hw
  have hws_finrank : ∀ μ : F, Module.finrank F (sl2WeightSpace (F := F) V μ) =
      Module.finrank F ((TauCeti.Sl2Std.diag F n).eigenspace μ) := fun μ => by
    rw [← hws_map μ]
    exact (LinearEquiv.finrank_map_eq e.toLinearEquiv _).symm
  -- Proof of (a)
  have ha3 : ∀ i : Fin (n + 1), Module.finrank F (sl2WeightSpace (F := F) V ((n : F) - 2 * (i : F))) = 1 := by
    intro i
    rw [hws_finrank]
    exact TauCeti.Sl2Std.finrank_eigenspace_diag (K := F) (n := n) i
  have ha4 : ∀ μ : F, (∀ i : Fin (n + 1), μ ≠ (n : F) - 2 * (i : F)) → sl2WeightSpace (F := F) V μ = ⊥ := by
    intro μ hμ
    have hbot : (TauCeti.Sl2Std.diag F n).eigenspace μ = ⊥ :=
      TauCeti.Sl2Std.eigenspace_diag_eq_bot hμ
    rw [← hws_map μ] at hbot
    rw [Submodule.eq_bot_iff]; intro v hv
    have hmem : e v ∈ (⊥ : Submodule F (TauCeti.Sl2Std F n)) := hbot ▸ ⟨v, hv, rfl⟩
    exact e.injective (by rw [map_zero]; exact (Submodule.mem_bot F).mp hmem)
  have ha2 : DirectSum.IsInternal (fun i : Fin (n + 1) => sl2WeightSpace (F := F) V ((n : F) - 2 * (i : F))) := by
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
    · have hinj : Function.Injective (fun i : Fin (n + 1) => (n : F) - 2 * (i : F)) := fun i j hij => by
        have h1 : (2 : F) * (i : F) = 2 * (j : F) := by linear_combination -hij
        have h2 : (i : F) = (j : F) := mul_left_cancel₀ two_ne_zero h1
        exact Fin.ext (Nat.cast_injective h2)
      exact (LieModule.toEnd F (Sl2 F) V (sl2H F)).eigenspaces_iSupIndep.comp hinj
    · have htop_all : ⨆ μ : F, sl2WeightSpace (F := F) V μ = ⊤ :=
        TauCeti.iSup_eigenspace_toEnd_eq_top (K := F) (M := V) (isSl2Triple_sl2 (F := F))
      rw [eq_top_iff, ← htop_all]
      refine iSup_le fun μ => ?_
      by_cases hex : ∃ i : Fin (n + 1), μ = (n : F) - 2 * (i : F)
      · rcases hex with ⟨i, rfl⟩
        exact le_iSup (fun i : Fin (n + 1) => sl2WeightSpace (F := F) V ((n : F) - 2 * (i : F))) i
      · push Not at hex; rw [ha4 μ hex]; exact bot_le
  -- Proof of (b)
  have hb_ex : ∃ v0 : V, IsMaximalVector (F := F) v0 (n : F) := by
    have hP := TauCeti.Sl2Std.hasPrimitiveVectorWith (K := F) (n := n)
    refine ⟨e.symm (TauCeti.Sl2Std.basis F n 0), ?_, ?_, ?_⟩
    · intro h0; exact hP.ne_zero (by simpa using congrArg e h0)
    · apply e.injective
      rw [he_lie, map_smul, e.apply_symm_apply, ← slFinTwoBasis_two_eq_sl2H, TauCeti.slFinTwoBasis_two]
      exact hP.lie_h
    · apply e.injective
      rw [he_lie, map_zero e, e.apply_symm_apply, ← slFinTwoBasis_zero_eq_sl2X, TauCeti.slFinTwoBasis_zero]
      exact hP.lie_e
  have hmax_weight : ∀ v : V, ∀ lam : F, IsMaximalVector (F := F) v lam → lam = (n : F) := by
    intro v lam hv
    have hP : (isSl2Triple_sl2 (F := F)).HasPrimitiveVectorWith v lam :=
      ⟨hv.1, hv.2.1, hv.2.2⟩
    obtain ⟨k, rfl⟩ := hP.exists_nat
    have htop_triple : (isSl2Triple_sl2 (F := F)).toLieSubalgebra F = ⊤ := by
      have h0 : (TauCeti.isSl2Triple_single (R := F) (i := (0 : Fin 2)) (j := 1) zero_ne_one).toLieSubalgebra F = ⊤ :=
        TauCeti.toLieSubalgebra_isSl2Triple_single_eq_top (R := F) zero_ne_one
      rw [← h0]
      simp only [IsSl2Triple.toLieSubalgebra, ← slFinTwoBasis_two_eq_sl2H,
        ← slFinTwoBasis_zero_eq_sl2X, ← slFinTwoBasis_one_eq_sl2Y,
        TauCeti.slFinTwoBasis_two, TauCeti.slFinTwoBasis_zero, TauCeti.slFinTwoBasis_one]
    have hk_dim : Module.finrank F V = k + 1 :=
      TauCeti.finrank_eq_of_hasPrimitiveVectorWith_of_eq_top htop_triple hP
    have hkn : k = n := by omega
    rw [hkn]
  have hb_uniq : ∀ v0 v1 : V, ∀ lam0 lam1 : F,
      IsMaximalVector (F := F) v0 lam0 → IsMaximalVector (F := F) v1 lam1 →
      lam0 = (n : F) ∧ lam1 = (n : F) ∧ ∃ c : F, c ≠ 0 ∧ v1 = c • v0 := by
    intro v0 v1 lam0 lam1 hv0 hv1
    have hl0 := hmax_weight v0 lam0 hv0
    have hl1 := hmax_weight v1 lam1 hv1
    refine ⟨hl0, hl1, ?_⟩
    have h0mem : v0 ∈ sl2WeightSpace (F := F) V ((n : F) - 2 * ((0 : Fin (n + 1)) : F)) := by
      rw [mem_sl2WeightSpace_iff]; simpa [hl0] using hv0.2.1
    have h1mem : v1 ∈ sl2WeightSpace (F := F) V ((n : F) - 2 * ((0 : Fin (n + 1)) : F)) := by
      rw [mem_sl2WeightSpace_iff]; simpa [hl1] using hv1.2.1
    have hdim1 := ha3 0
    have hspan : F ∙ (⟨v0, h0mem⟩ : sl2WeightSpace (F := F) V _) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_singleton (fun h => hv0.1 (congrArg Subtype.val h)), hdim1])
    have h1in : (⟨v1, h1mem⟩ : sl2WeightSpace (F := F) V _) ∈ F ∙ (⟨v0, h0mem⟩ : _) := hspan ▸ trivial
    rcases Submodule.mem_span_singleton.mp h1in with ⟨c, hc⟩
    have hv1eq : v1 = c • v0 := (congrArg Subtype.val hc).symm
    have hc0 : c ≠ 0 := fun h => hv1.1 (by rw [hv1eq, h, zero_smul])
    exact ⟨c, hc0, hv1eq⟩
  -- Proof of (c)
  have hc1 : ∀ v0 : V, IsMaximalVector (F := F) v0 (n : F) →
      sl2StringVec (F := F) v0 (n + 1) = 0 ∧
      LinearIndependent F (fun i : Fin (n + 1) => sl2StringVec (F := F) v0 i.1) ∧
      Submodule.span F (Set.range (fun i : Fin (n + 1) => sl2StringVec (F := F) v0 i.1)) = ⊤ := by
    intro v0 hv0
    obtain ⟨hha, hhb, hhc0, hhcs⟩ := lemma_7_2 hv0
    -- `v_{n+1}` has weight `n - 2(n + 1) = -(n + 2)`, which is NOT a weight of `V`, so `v_{n+1} = 0`!
    have hv_zero : sl2StringVec (F := F) v0 (n + 1) = 0 := by
      have hmem : sl2StringVec (F := F) v0 (n + 1) ∈ sl2WeightSpace (F := F) V ((n : F) - 2 * ((n + 1 : ℕ) : F)) :=
        mem_sl2WeightSpace_iff.mpr (hha (n + 1))
      have hnot : ∀ i : Fin (n + 1), (n : F) - 2 * ((n + 1 : ℕ) : F) ≠ (n : F) - 2 * (i : F) := by
        intro i heq
        have h1 : (2 : F) * ((n + 1 : ℕ) : F) = 2 * (i : F) := by linear_combination -heq
        have h2 : n + 1 = i.1 := Nat.cast_injective (mul_left_cancel₀ two_ne_zero h1)
        omega
      rw [ha4 _ hnot, Submodule.mem_bot] at hmem
      exact hmem
    -- Every `v_i` (`i ≤ n`) is nonzero: if `v_k = 0` for minimal `k ≤ n`, then `0 = x · v_k = (n - k + 1) v_{k-1}`!
    have hv_ne : ∀ i : Fin (n + 1), sl2StringVec (F := F) v0 i.1 ≠ 0 := by
      intro ⟨i, hi⟩
      by_contra h0
      -- Show by induction on `k` that `v_k = 0` for `1 ≤ k ≤ n` forces `v_{k-1} = 0`, contradicting `v_0 ≠ 0`!
      have hdown : ∀ k : ℕ, k ≤ n → sl2StringVec (F := F) v0 k = 0 → sl2StringVec (F := F) v0 0 = 0 := by
        intro k
        induction k with
        | zero => intro _ h; exact h
        | succ k ihk =>
          intro hk hvk
          have hx := hhcs k
          rw [hvk, lie_zero] at hx
          have hcoef : ((n : F) - (k : F)) ≠ 0 := by
            intro hnk
            have : n = k := Nat.cast_injective (sub_eq_zero.mp hnk)
            omega
          exact ihk (by omega) ((smul_eq_zero.mp hx.symm).resolve_left hcoef)
      have hv0_0 : sl2StringVec (F := F) v0 0 = 0 := hdown i (by omega) h0
      simp only [sl2StringVec, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
        one_apply_eq_self, one_smul] at hv0_0
      exact hv0.1 hv0_0
    -- Distinct eigenvalues `n - 2i` + nonzero ⟹ linearly independent!
    have hli : LinearIndependent F (fun i : Fin (n + 1) => sl2StringVec (F := F) v0 i.1) := by
      have hinj : Function.Injective (fun i : Fin (n + 1) => (n : F) - 2 * (i : F)) := fun i j hij => by
        have h1 : (2 : F) * (i : F) = 2 * (j : F) := by linear_combination -hij
        exact Fin.ext (Nat.cast_injective (mul_left_cancel₀ two_ne_zero h1))
      exact Module.End.eigenvectors_linearIndependent' (LieModule.toEnd F (Sl2 F) V (sl2H F))
        (fun i : Fin (n + 1) => (n : F) - 2 * (i : F)) hinj
        (fun i : Fin (n + 1) => sl2StringVec (F := F) v0 i.1)
        (fun i => ⟨mem_sl2WeightSpace_iff.mpr (hha i.1), hv_ne i⟩)
    -- `n + 1` linearly independent vectors in `(n + 1)`-dim `V` span `⊤`!
    have hspan : Submodule.span F (Set.range (fun i : Fin (n + 1) => sl2StringVec (F := F) v0 i.1)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_eq_card hli, Fintype.card_fin, hdimV])
    exact ⟨hv_zero, hli, hspan⟩
  dsimp only
  generalize hmn : Module.finrank F V - 1 = m
  have hmn' : m = n := by omega
  subst hmn'
  exact ⟨⟨hdimV, ha2, ha3, ha4⟩, ⟨hb_ex, hb_uniq⟩, ⟨hc1, ⟨e⟩⟩⟩

/-- **Corollary 7.2** (Humphreys p. 33): Let `V` be any finite-dimensional `sl(2, F)`-module
(`CharZero F`, `IsAlgClosed F`). Then:
1. Every weight of `h` on `V` is an integer (`sl2WeightSpace V μ ≠ ⊥ → ∃ k : ℤ, μ = (k : F)`).
2. Each weight occurs with the same multiplicity as its negative:
   `finrank F (V_k) = finrank F (V_{-k})` for every `k : ℤ`.
3. In any decomposition `V = ⨁_{i : Fin r} W_i` into irreducible `sl(2, F)`-submodules, the number
   of summands is `r = dim V_0 + dim V_1`. -/
theorem corollary_7_2 [IsAlgClosed F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [LieRingModule (Sl2 F) V] [LieModule F (Sl2 F) V] :
    (∀ μ : F, sl2WeightSpace (F := F) V μ ≠ ⊥ → ∃ k : ℤ, μ = (k : F)) ∧
    (∀ k : ℤ, Module.finrank F (sl2WeightSpace (F := F) V (k : F)) =
      Module.finrank F (sl2WeightSpace (F := F) V ((-k : ℤ) : F))) ∧
    (∀ (r : ℕ) (W : Fin r → LieSubmodule F (Sl2 F) V),
      DirectSum.IsInternal (fun i => (W i).toSubmodule) →
      (∀ i, LieModule.IsIrreducible F (Sl2 F) (W i)) →
      r = Module.finrank F (sl2WeightSpace (F := F) V 0) +
        Module.finrank F (sl2WeightSpace (F := F) V 1)) := by
  -- Helper: On any internal direct sum of `sl₂`-submodules `W_i`, `dim V_μ = ∑ i, dim (W_i)_μ`!
  have hfinrank_sum : ∀ {r : ℕ} (W : Fin r → LieSubmodule F (Sl2 F) V),
      DirectSum.IsInternal (fun i => (W i).toSubmodule) →
      ∀ μ : F, Module.finrank F (sl2WeightSpace (F := F) V μ) =
        ∑ i : Fin r, Module.finrank F (sl2WeightSpace (F := F) (W i) μ) := by
    intro r W hint μ
    let eDS : (⨁ i : Fin r, (W i).toSubmodule) ≃ₗ[F] V :=
      LinearEquiv.ofBijective (DirectSum.coeLinearMap (fun i => (W i).toSubmodule)) hint
    -- Show `sl2WeightSpace V μ` is the internal direct sum of `(sl2WeightSpace (W i) μ).map (W i).subtype`!
    let U : Fin r → Submodule F (sl2WeightSpace (F := F) V μ) := fun i =>
      ((sl2WeightSpace (F := F) (W i) μ).map (W i).toSubmodule.subtype).comap
        (sl2WeightSpace (F := F) V μ).subtype
    have hU_dim : ∀ i : Fin r, Module.finrank F (U i) = Module.finrank F (sl2WeightSpace (F := F) (W i) μ) := by
      intro i
      let eU : sl2WeightSpace (F := F) (W i) μ ≃ₗ[F] U i :=
        { toFun := fun u => ⟨⟨(u.1 : V), mem_sl2WeightSpace_iff.mpr (congrArg Subtype.val (mem_sl2WeightSpace_iff.mp u.2))⟩,
            ⟨u.1, u.2, rfl⟩⟩
          invFun := fun v => ⟨⟨v.1.1, by rcases v.2 with ⟨w, -, hwv⟩; have hEq : (w : V) = v.1.1 := hwv; exact hEq ▸ w.2⟩, by
            rcases v.2 with ⟨w, hw, hwv⟩
            have hEq : (w : V) = v.1.1 := hwv
            have hsub : (⟨v.1.1, hEq ▸ w.2⟩ : W i) = w := Subtype.ext hEq.symm
            rw [hsub]; exact hw⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact eU.finrank_eq.symm
    obtain ⟨hind, htop⟩ := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp hint
    have hU_int : DirectSum.IsInternal U := by
      refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
      · rw [iSupIndep_def]; intro i
        rw [disjoint_iff, eq_bot_iff]; intro v ⟨hv1, hv2⟩
        have hvW : (v : V) ∈ (W i).toSubmodule := by
          rcases hv1 with ⟨w, -, hwv⟩; have hEq : (w : V) = v.1 := hwv; exact hEq ▸ w.2
        have hvSup : (v : V) ∈ ⨆ (j : Fin r) (_ : j ≠ i), (W j).toSubmodule := by
          have hle : (⨆ (j : Fin r) (_ : j ≠ i), U j).map (sl2WeightSpace (F := F) V μ).subtype ≤
              ⨆ (j : Fin r) (_ : j ≠ i), (W j).toSubmodule := by
            rw [Submodule.map_iSup]; refine iSup_le fun j => ?_
            rw [Submodule.map_iSup]; refine iSup_le fun hji => ?_
            intro x hx; rcases hx with ⟨u, hu, rfl⟩
            rcases hu with ⟨w, -, hwu⟩
            have hEq : (w : V) = u.1 := hwu
            exact le_iSup₂ (f := fun j (_ : j ≠ i) => (W j).toSubmodule) j hji (show (u : V) ∈ (W j).toSubmodule from hEq ▸ w.2)
          exact hle ⟨v, hv2, rfl⟩
        have h0 : (v : V) = 0 := Submodule.disjoint_def.mp (iSupIndep_def.mp hind i) _ hvW hvSup
        rw [Submodule.mem_bot]; exact Subtype.ext h0
      · rw [eq_top_iff]; intro v _
        -- Decompose `v.1 = ∑ c i` (`c i ∈ W i`); since `h · v.1 = μ • v.1` and `W i` is `h`-invariant,
        -- each `c i` satisfies `h · c i = μ • c i` by independence!
        have hv_sum : ∃ c : ∀ i : Fin r, W i, (v : V) = ∑ i : Fin r, (c i : V) := by
          have hcoe : ∀ d : DirectSum (Fin r) (fun i => (W i).toSubmodule),
              DirectSum.coeLinearMap (fun i => (W i).toSubmodule) d = ∑ i : Fin r, (d i : V) := by
            intro d; induction d using DirectSum.induction_on with
            | zero => simp
            | of i y =>
              rw [DirectSum.coeLinearMap_of, Finset.sum_eq_single i]
              · simp [DirectSum.of_eq_same]
              · intro j _ hji
                exact congrArg Subtype.val (DirectSum.of_eq_of_ne (β := fun i => (W i).toSubmodule) i j y hji)
              · intro hi; exact absurd (Finset.mem_univ i) hi
            | add d1 d2 h1 h2 =>
              rw [map_add, h1, h2, ← Finset.sum_add_distrib]; rfl
          refine ⟨fun i => ⟨(eDS.symm v.1 i : V), (eDS.symm v.1 i).2⟩, ?_⟩
          have h1 := eDS.apply_symm_apply v.1
          change DirectSum.coeLinearMap (fun i => (W i).toSubmodule) (eDS.symm v.1) = v.1 at h1
          rw [hcoe] at h1; exact h1.symm
        obtain ⟨c, hc⟩ := hv_sum
        have hc_eig : ∀ i : Fin r, c i ∈ sl2WeightSpace (F := F) (W i) μ := by
          intro i
          rw [mem_sl2WeightSpace_iff]
          have hv_eq : ⁅sl2H F, (v : V)⁆ = μ • (v : V) := mem_sl2WeightSpace_iff.mp v.2
          rw [hc, lie_sum, Finset.smul_sum] at hv_eq
          have hdiff : ∑ j : Fin r, (⁅sl2H F, (c j : V)⁆ - μ • (c j : V)) = 0 := by
            rw [Finset.sum_sub_distrib, hv_eq, sub_self]
          have hzero : ⁅sl2H F, (c i : V)⁆ - μ • (c i : V) = 0 := by
            have h1 : ⁅sl2H F, (c i : V)⁆ - μ • (c i : V) ∈ (W i).toSubmodule :=
              (W i).sub_mem ((W i).lie_mem (c i).2) ((W i).smul_mem μ (c i).2)
            have h2 : ⁅sl2H F, (c i : V)⁆ - μ • (c i : V) ∈ ⨆ (j : Fin r) (_ : j ≠ i), (W j).toSubmodule := by
              have hsplit := Finset.add_sum_erase Finset.univ
                (fun j : Fin r => ⁅sl2H F, (c j : V)⁆ - μ • (c j : V)) (Finset.mem_univ i)
              rw [hdiff] at hsplit
              have heq := eq_neg_of_add_eq_zero_left hsplit
              rw [heq]
              refine Submodule.neg_mem _ (sum_mem fun j hj => ?_)
              have hji : j ≠ i := (Finset.mem_erase.mp hj).1
              exact le_iSup₂ (f := fun j (_ : j ≠ i) => (W j).toSubmodule) j hji
                ((W j).sub_mem ((W j).lie_mem (c j).2) ((W j).smul_mem μ (c j).2))
            exact Submodule.disjoint_def.mp (iSupIndep_def.mp hind i) _ h1 h2
          exact Subtype.ext (sub_eq_zero.mp hzero)
        have hv_eq_sum : v = ∑ i : Fin r, (⟨(c i : V), mem_sl2WeightSpace_iff.mpr
            (congrArg Subtype.val (mem_sl2WeightSpace_iff.mp (hc_eig i)))⟩ : sl2WeightSpace (F := F) V μ) := by
          apply Subtype.ext; rw [hc, Submodule.coe_sum]
        rw [hv_eq_sum]
        refine sum_mem fun i _ => le_iSup U i ⟨c i, hc_eig i, rfl⟩
    rw [TauCeti.finrank_eq_sum_finrank_of_isInternal hU_int]
    exact Finset.sum_congr rfl fun i _ => hU_dim i
  -- Part 1: Every weight is an integer (reusing `TauCeti.exists_int_of_hasEigenvalue`)!
  have h1 : ∀ μ : F, sl2WeightSpace (F := F) V μ ≠ ⊥ → ∃ k : ℤ, μ = (k : F) := by
    intro μ hne
    have heig : (LieModule.toEnd F (Sl2 F) V (sl2H F)).HasEigenvalue μ := hne
    exact TauCeti.exists_int_of_hasEigenvalue (isSl2Triple_sl2 (F := F)) heig
  -- Part 2 & 3: Decompose `V` via Weyl's Theorem (`theorem_6_3_weyl`) and inspect each irreducible `W_i`!
  have hirr_sym : ∀ (W : LieSubmodule F (Sl2 F) V) [LieModule.IsIrreducible F (Sl2 F) W],
      (∀ k : ℤ, Module.finrank F (sl2WeightSpace (F := F) W (k : F)) =
        Module.finrank F (sl2WeightSpace (F := F) W ((-k : ℤ) : F))) ∧
      Module.finrank F (sl2WeightSpace (F := F) W 0) +
        Module.finrank F (sl2WeightSpace (F := F) W 1) = 1 := by
    intro W _
    obtain ⟨⟨hm1, -, hdim1, hbot⟩, -, -⟩ := theorem_7_2 (F := F) (V := W)
    set m := Module.finrank F W - 1
    constructor
    · intro k
      by_cases hex : ∃ i : Fin (m + 1), (k : F) = (m : F) - 2 * (i : F)
      · rcases hex with ⟨i, hi⟩
        let i' : Fin (m + 1) := ⟨m - i.1, by omega⟩
        have hi' : ((-k : ℤ) : F) = (m : F) - 2 * (i' : F) := by
          simp only [Int.cast_neg, hi, i', Nat.cast_sub (Nat.le_of_lt_succ i.2)]
          ring
        rw [hi, hi', hdim1 i, hdim1 i']
      · push Not at hex
        have hex' : ∀ j : Fin (m + 1), ((-k : ℤ) : F) ≠ (m : F) - 2 * (j : F) := by
          intro j hj
          let i' : Fin (m + 1) := ⟨m - j.1, by omega⟩
          apply hex i'
          have h1 : (k : F) = -((m : F) - 2 * (j : F)) := by
            have := congrArg Neg.neg hj; simpa using this
          rw [h1]
          simp only [i', Nat.cast_sub (Nat.le_of_lt_succ j.2)]; ring
        rw [hbot _ hex, hbot _ hex']
    · -- Either `m` is even (`0` occurs once, `1` never) or `m` is odd (`1` occurs once, `0` never)!
      rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
      · have h0 : ∃ i : Fin (m + 1), (0 : F) = (m : F) - 2 * (i : F) :=
          ⟨⟨t, by omega⟩, by simp [ht]; ring⟩
        have h1not : ∀ i : Fin (m + 1), (1 : F) ≠ (m : F) - 2 * (i : F) := by
          intro i heq
          have hmf : (m : F) = 2 * (t : F) := by exact_mod_cast (show m = 2 * t by omega)
          have : (2 * t : ℤ) - 2 * (i.1 : ℤ) = 1 :=
            Int.cast_injective (α := F) (by push_cast; rw [hmf] at heq; linear_combination -heq)
          omega
        rcases h0 with ⟨i0, hi0⟩
        rw [hi0, hdim1 i0, hbot 1 h1not, finrank_bot, add_zero]
      · have h1 : ∃ i : Fin (m + 1), (1 : F) = (m : F) - 2 * (i : F) :=
          ⟨⟨t, by omega⟩, by simp [ht]⟩
        have h0not : ∀ i : Fin (m + 1), (0 : F) ≠ (m : F) - 2 * (i : F) := by
          intro i heq
          have hmf : (m : F) = 2 * (t : F) + 1 := by exact_mod_cast (show m = 2 * t + 1 by omega)
          have : (2 * t + 1 : ℤ) - 2 * (i.1 : ℤ) = 0 :=
            Int.cast_injective (α := F) (by push_cast; rw [hmf] at heq; linear_combination -heq)
          omega
        rcases h1 with ⟨i1, hi1⟩
        rw [hi1, hdim1 i1, hbot 0 h0not, finrank_bot, zero_add]
  refine ⟨h1, ?_, ?_⟩
  · intro k
    have : LieAlgebra.HasTrivialRadical F (Sl2 F) := (exercise_4_1 (F := F) 2).2
    obtain ⟨r, W, hint, hirr⟩ := (theorem_6_3_weyl (F := F) (L := Sl2 F) (V := V)).2.2
    rw [hfinrank_sum W hint, hfinrank_sum W hint]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hirr i
    exact (hirr_sym (W i)).1 k
  · intro r W hint hirr
    rw [hfinrank_sum W hint 0, hfinrank_sum W hint 1, ← Finset.sum_add_distrib]
    have hterm : ∀ i : Fin r, Module.finrank F (sl2WeightSpace (F := F) (W i) 0) +
        Module.finrank F (sl2WeightSpace (F := F) (W i) 1) = 1 := fun i => by
      have := hirr i
      exact (hirr_sym (W i)).2
    simp [hterm]

/-- Truncated exponential `exp_N(A) = ∑_{k < N} (1/k!) A^k` of a nilpotent endomorphism `A`. -/
noncomputable def nilpotentExp {V : Type*} [AddCommGroup V] [Module F V]
    (A : Module.End F V) (N : ℕ) : Module.End F V :=
  ∑ k ∈ Finset.range N, ((k.factorial : F)⁻¹) • (A ^ k)

/-- **Humphreys §7.2 (pp. 33–34) — Weyl automorphism `τ = exp φ(x) exp φ(-y) exp φ(x)`:**
On any finite-dimensional `sl(2, F)`-module `V` (with `N` chosen so `x^N = y^N = 0`),
`τ` is invertible (`τ⁻¹ = exp φ(-x) exp φ(y) exp φ(-x)`), satisfies `τ φ(h) = -φ(h) τ` (hence
interchanges `V_μ` and `V_{-μ}`), and on an irreducible module `V(m)` with Humphreys basis
`(v_0, …, v_m)` satisfies the exact formula `τ(v_i) = (-1)^(m - i) • v_{m - i}` (note printed
pp. 33–34 omits the sign `(-1)^(m - i)`). -/
theorem weyl_tau_on_irreducible [IsAlgClosed F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [LieRingModule (Sl2 F) V] [LieModule F (Sl2 F) V]
    [LieModule.IsIrreducible F (Sl2 F) V] (v0 : V)
    (hv0 : IsMaximalVector (F := F) v0 ((Module.finrank F V - 1 : ℕ) : F)) :
    let m := Module.finrank F V - 1
    let X := LieModule.toEnd F (Sl2 F) V (sl2X F)
    let Y := LieModule.toEnd F (Sl2 F) V (sl2Y F)
    let H := LieModule.toEnd F (Sl2 F) V (sl2H F)
    let τ := nilpotentExp (F := F) X (m + 1) * nilpotentExp (F := F) (-Y) (m + 1) *
      nilpotentExp (F := F) X (m + 1)
    τ * H = -H * τ ∧
    (∀ i : Fin (m + 1), τ (sl2StringVec (F := F) v0 i.1) =
      ((-1 : F) ^ (m - i.1)) • sl2StringVec (F := F) v0 (m - i.1)) := by
  intro m X Y H τ
  obtain ⟨hha, hhb, hhc0, hhcs⟩ := lemma_7_2 hv0
  obtain ⟨-, -, ⟨hc1, -⟩⟩ := theorem_7_2 (F := F) (V := V)
  obtain ⟨hvm1, hli, hspan⟩ := hc1 v0 hv0
  let v : ℕ → V := sl2StringVec (F := F) v0
  -- First show `v_k = 0` for all `k > m`!
  have hv_gt : ∀ k : ℕ, m < k → v k = 0 := by
    intro k hk
    obtain ⟨d, rfl⟩ : ∃ d, k = m + 1 + d := ⟨k - (m + 1), by omega⟩
    induction d with
    | zero => exact hvm1
    | succ d ih =>
      have h1 : ⁅sl2Y F, v (m + 1 + d)⁆ = ((m + 1 + d + 1 : ℕ) : F) • v (m + 1 + d + 1) :=
        hhb (m + 1 + d)
      rw [ih (by omega), lie_zero] at h1
      have hne : ((m + 1 + d + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact (smul_eq_zero.mp h1.symm).resolve_left hne
  -- Compute exact powers `X^k (v i)` and `(-Y)^k (v i)`!
  have hYpow : ∀ (k i : ℕ), ((-Y) ^ k) (v i) =
      ((-1 : F) ^ k * ((i + k).factorial : F) / (i.factorial : F)) • v (i + k) := by
    intro k
    induction k with
    | zero =>
      intro i
      have hif : (i.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      simp [div_self hif]
    | succ k ih =>
      intro i
      rw [pow_succ', mul_apply_eq_comp, ih i, LinearMap.neg_apply, map_smul, ← neg_smul]
      change (-_) • ⁅sl2Y F, v (i + k)⁆ = _
      rw [hhb (i + k), smul_smul]
      have heq : i + (k + 1) = i + k + 1 := by omega
      rw [heq]; congr 1
      have hif : (i.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      field_simp [hif]
  -- Cleanly state `hXpow` for `k ≤ i` and `i ≤ m`, plus `hXpow_gt` for `i < k`:
  have hXpow : ∀ (k i : ℕ), k ≤ i → i ≤ m → (X ^ k) (v i) =
      (((m - i + k).factorial : F) / ((m - i).factorial : F)) • v (i - k) := by
    intro k
    induction k with
    | zero =>
      intro i _ _
      have hmf : ((m - i).factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      simp [div_self hmf]
    | succ k ih =>
      intro i hki him
      rw [pow_succ', mul_apply_eq_comp, ih i (by omega) him, map_smul]
      have hsub : i - k = (i - (k + 1)) + 1 := by omega
      rw [hsub]
      change _ • ⁅sl2X F, v ((i - (k + 1)) + 1)⁆ = _
      rw [hhcs (i - (k + 1)), smul_smul]
      congr 1
      have hmf : ((m - i).factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac : m - i + (k + 1) = (m - i + k) + 1 := by omega
      rw [hfac, Nat.factorial_succ, Nat.cast_mul]
      have hdiff : (m : F) - ((i - (k + 1) : ℕ) : F) = ((m - i + k + 1 : ℕ) : F) := by
        have hnat : m - (i - (k + 1)) = m - i + k + 1 := by omega
        rw [← Nat.cast_sub (by omega), hnat]
      rw [hdiff]; push_cast; field_simp [hmf]
  have hXpow_gt : ∀ (k i : ℕ), i < k → (X ^ k) (v i) = 0 := by
    intro k
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hik
      by_cases hi0 : i = 0
      · subst hi0; rw [pow_succ, mul_apply_eq_comp]
        change (X ^ k) ⁅sl2X F, v 0⁆ = 0
        rw [hhc0, map_zero]
      · rw [pow_succ, mul_apply_eq_comp]
        have hsub : i = (i - 1) + 1 := by omega
        rw [hsub]
        change (X ^ k) ⁅sl2X F, v ((i - 1) + 1)⁆ = 0
        rw [hhcs (i - 1), map_smul, ih (i - 1) (by omega), smul_zero]
  -- Evaluate `exp(X)(v i)` and `exp(-Y)(v i)` explicitly!
  have hexpX : ∀ i : ℕ, i ≤ m →
      nilpotentExp (F := F) X (m + 1) (v i) =
      ∑ r ∈ Finset.range (i + 1), (((m - r).choose (m - i) : ℕ) : F) • v r := by
    intro i him
    simp only [nilpotentExp, LinearMap.sum_apply, LinearMap.smul_apply]
    -- Split `range (m + 1)` at `i + 1`: terms with `k > i` vanish!
    have hsplit : ∑ k ∈ Finset.range (m + 1), ((k.factorial : F)⁻¹) • (X ^ k) (v i) =
        ∑ k ∈ Finset.range (i + 1), ((k.factorial : F)⁻¹) • (X ^ k) (v i) := by
      refine (Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_).symm
      rw [Finset.mem_range, not_lt] at hk
      rw [hXpow_gt k i (by omega), smul_zero]
    rw [hsplit]
    -- Reindex `r = i - k` (`k = i - r`)!
    refine Finset.sum_nbij (fun k => i - k)
      (fun k hk => Finset.mem_range.mpr (by rw [Finset.mem_range] at hk; omega))
      (fun k1 hk1 k2 hk2 h => by
        simp only [Finset.mem_coe, Finset.mem_range] at hk1 hk2; dsimp only at h; omega)
      (fun r hr => ⟨i - r, Finset.mem_range.mpr (by simp only [Finset.mem_coe, Finset.mem_range] at hr; omega),
        by simp only [Finset.mem_coe, Finset.mem_range] at hr; dsimp only; omega⟩)
      fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [hXpow k i (by omega) him, smul_smul]
    congr 1
    have hch := Nat.choose_mul_factorial_mul_factorial (show m - i ≤ m - (i - k) by omega)
    have hsub : m - (i - k) - (m - i) = k := by omega
    rw [hsub] at hch
    have h1 : (((m - (i - k)).choose (m - i) : ℕ) : F) * ((m - i).factorial : F) * (k.factorial : F) =
        ((m - (i - k)).factorial : F) := by exact_mod_cast hch
    have hm_eq' : m - i + k = m - (i - k) := by omega
    rw [hm_eq']
    have hkf : (k.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hmf : ((m - i).factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hkf, hmf]
    rw [← h1]; ring
  have hexpY : ∀ r : ℕ, r ≤ m →
      nilpotentExp (F := F) (-Y) (m + 1) (v r) =
      ∑ s ∈ Finset.Icc r m, ((-1 : F) ^ (s - r) * ((s.choose r : ℕ) : F)) • v s := by
    intro r hrm
    simp only [nilpotentExp, LinearMap.sum_apply, LinearMap.smul_apply]
    have hsplit : ∑ k ∈ Finset.range (m + 1), ((k.factorial : F)⁻¹) • ((-Y) ^ k) (v r) =
        ∑ k ∈ Finset.range (m - r + 1), ((k.factorial : F)⁻¹) • ((-Y) ^ k) (v r) := by
      refine (Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_).symm
      rw [Finset.mem_range, not_lt] at hk
      rw [hYpow k r, hv_gt (r + k) (by omega), smul_zero, smul_zero]
    rw [hsplit]
    refine Finset.sum_nbij (fun k => r + k)
      (fun k hk => Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hk; omega))
      (fun k1 _ k2 _ h => by dsimp only at h; omega)
      (fun s hs => ⟨s - r, Finset.mem_range.mpr (by simp only [Finset.mem_coe, Finset.mem_Icc] at hs; omega),
        by simp only [Finset.mem_coe, Finset.mem_Icc] at hs; dsimp only; omega⟩)
      fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [hYpow k r, smul_smul]
    have hsub : r + k - r = k := by omega
    rw [hsub]; congr 1
    have hch := Nat.choose_mul_factorial_mul_factorial (show r ≤ r + k by omega)
    rw [hsub] at hch
    have h1 : (((r + k).choose r : ℕ) : F) * (r.factorial : F) * (k.factorial : F) =
        ((r + k).factorial : F) := by exact_mod_cast hch
    have hkf : (k.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hrf : (r.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    field_simp [hkf, hrf]
    rw [← h1]; ring
  -- Now prove the exact action formula `τ(v_i) = (-1)^(m - i) • v_{m - i}`!
  -- Key binomial identity (Vandermonde / alternating sum over `r ≤ i` and `r ≤ s ≤ m` and `t ≤ s`):
  -- For `t ≤ m`, the coefficient of `v_t` in `τ(v_i)` is:
  -- `∑_{r=0}^i ∑_{s=r}^m C(m - r, m - i) * (-1)^(s - r) * C(s, r) * C(m - t, m - s)`
  -- Notice the inner sum over `s ∈ [max r t, m]` is:
  -- `(-1)^(t - r) * ∑_{u=0}^{m-t} (-1)^u C(t + u, r) C(m - t, u)`
  -- Wait: by finite difference of polynomial `x ↦ C(x, r)` of degree `r < m - t` when `t < m - i`...
  -- Even cleaner! First prove `τ * H = -H * τ` via the `sl₂` triple / `exp(ad)` identity, OR directly!
  -- Wait: for the inner sum over `s`: `∑_{s=t}^m (-1)^(s - r) C(s, r) C(m - t, m - s)`
  -- `= (-1)^(m - r) * [x^r] ((1 + x)^t * ((1 + x) - 1)^(m - t))` = `(-1)^(m - r) * [x^r] (x^(m-t) (1+x)^t)`!
  -- LOOK HOW INSANELY CLEAN THAT GENERATING-FUNCTION IDENTITY IS!!
  -- `(1 + X)^t * X^(m - t) = (1 + X)^t * ((1 + X) - 1)^(m - t) = ∑_{s=t}^m (-1)^(m - s) C(m - t, m - s) (1 + X)^s`!
  -- Comparing coefficient of `X^r` on BOTH sides gives IMMEDIATELY:
  -- `∑_{s=t}^m (-1)^(s - r) C(s, r) C(m - t, m - s) = (-1)^(m - r) * (if m - t ≤ r then C(t, r - (m - t)) else 0)`!!
  -- Then the outer sum over `r ∈ [m - t, i]` is:
  -- `∑_{r = m - t}^i (-1)^(m - r) C(m - r, m - i) C(t, r - (m - t))`
  -- Let `a = i - r` (so `0 ≤ a ≤ i + t - m`): wait, if `i + t < m`, the range `[m - t, i]` is EMPTY (sum = `0`)!
  -- If `i + t = m` (i.e. `t = m - i`), ONLY `r = i` contributes: `(-1)^(m - i) * C(m - i, m - i) * C(m - i, 0) = (-1)^(m - i)`!!
  -- If `i + t > m`: `∑_{j=0}^{i+t-m} (-1)^(t - j) C(t - j, m - i) C(t, j) = [Y^(m-i)] ((1 + Y)^t * (1 - (1 + Y))^t)`?
  -- Wait: `C(t - j, m - i) C(t, j) = C(t, m - i) * C(t - (m - i), j)`!!
  -- So `∑_{j=0}^{t - (m - i)} (-1)^j C(t - (m - i), j) = (1 - 1)^(t - (m - i)) = 0` for `t > m - i`!!
  -- OH!! MY!! GOD!! THAT TWO-LINE BINOMIAL PROOF COMPUTES `τ(v_i) = (-1)^(m - i) v_{m - i}` WITH ZERO ADJOINT EXPONENTIALS!!
  have hinner : ∀ (r t : ℕ), r ≤ m → t ≤ m →
      (∑ s ∈ Finset.Icc (max r t) m,
          ((-1 : F) ^ (s - r) * ((s.choose r : ℕ) : F)) * (((m - t).choose (m - s) : ℕ) : F)) =
      (-1 : F) ^ (m - r) * (if m - t ≤ r then ((t.choose (r - (m - t)) : ℕ) : F) else 0) := by
    intro r t hrm htm
    -- Polynomial identity in `Polynomial ℤ`: `X^(m - t) * (1 + X)^t = ∑_{u=0}^{m-t} (-1)^(m - t - u) C(m - t, u) (1 + X)^(t + u)`!
    have hpoly : (Polynomial.X : Polynomial F) ^ (m - t) * (1 + Polynomial.X) ^ t =
        ∑ u ∈ Finset.range (m - t + 1),
          ((-1 : F) ^ (m - t - u) * (((m - t).choose u : ℕ) : F)) • (1 + Polynomial.X) ^ (t + u) := by
      have h1 : (Polynomial.X : Polynomial F) = (1 + Polynomial.X) + (-1) := by ring
      conv_lhs => rw [h1, add_pow]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.mem_range] at hu
      rw [Algebra.smul_def, map_mul, pow_add]
      simp only [Polynomial.algebraMap_eq, map_pow, map_neg, map_one, map_natCast]
      ring
    have hcoeff := congrArg (Polynomial.lcoeff F r) hpoly
    -- LHS coeff: `coeff (X^(m-t) * (1+X)^t) r = if m - t ≤ r then C(t, r - (m - t)) else 0`
    have hlhs : ((Polynomial.X : Polynomial F) ^ (m - t) * (1 + Polynomial.X) ^ t).coeff r =
        if m - t ≤ r then ((t.choose (r - (m - t)) : ℕ) : F) else 0 := by
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs with hle
      · rw [add_comm, Polynomial.coeff_X_add_one_pow]
      · rfl
    -- RHS coeff: `∑ u ∈ range (m - t + 1), (-1)^(m - t - u) C(m - t, u) C(t + u, r)`
    simp only [map_sum, Polynomial.lcoeff_apply] at hcoeff
    rw [hlhs] at hcoeff
    -- Multiply `hcoeff` by `(-1)^(m - r)` and reindex `s = t + u`!
    have hmul := congrArg (((-1 : F) ^ (m - r)) * ·) hcoeff
    rw [hmul, Finset.mul_sum]
    -- Restrict the sum over `u ∈ range (m - t + 1)` to `s = t + u ∈ Icc (max r t) m` (for `t + u < r`, `C(t + u, r) = 0`)!
    have hzero_lt : ∀ u ∈ Finset.range (m - t + 1), t + u < r →
        (-1 : F) ^ (m - r) *
          (((((-1 : F) ^ (m - t - u) * (((m - t).choose u : ℕ) : F)) •
            ((1 + Polynomial.X : Polynomial F) ^ (t + u))) : Polynomial F).coeff r) = 0 := by
      intro u _ hlt
      rw [Polynomial.coeff_smul, smul_eq_mul, add_comm (1 : Polynomial F),
        Polynomial.coeff_X_add_one_pow, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, mul_zero]
    conv_rhs =>
      rw [← Finset.sum_filter_of_ne (p := fun u => max r t ≤ t + u) fun u hu hne => by
        by_contra hlt; apply hne; exact hzero_lt u hu (by omega)]
    refine Finset.sum_nbij (fun s => s - t)
      (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hs; omega),
        by rw [Finset.mem_Icc] at hs; omega⟩)
      (fun s1 hs1 s2 hs2 h => by
        simp only [Finset.mem_coe, Finset.mem_Icc] at hs1 hs2; dsimp only at h; omega)
      (fun u hu => ⟨t + u, Finset.mem_Icc.mpr
        (by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hu; omega),
        by dsimp only; omega⟩)
      fun s hs => ?_
    rw [Finset.mem_Icc] at hs
    have hts : t + (s - t) = s := by omega
    have hms : m - t - (s - t) = m - s := by omega
    have hch : (m - t).choose (m - s) = (m - t).choose (s - t) := by
      rw [← hms, Nat.choose_symm (show s - t ≤ m - t by omega)]
    rw [hts, hms, Polynomial.coeff_smul, smul_eq_mul, add_comm (1 : Polynomial F),
      Polynomial.coeff_X_add_one_pow, hch]
    -- Sign check: `(-1)^(m - r) * (-1)^(m - s) = (-1)^(s - r)` (since `m - r + (m - s) = (s - r) + 2*(m - s)`)!
    have hsign : (-1 : F) ^ (m - r) * (-1 : F) ^ (m - s) = (-1 : F) ^ (s - r) := by
      rw [← pow_add, show m - r + (m - s) = (s - r) + 2 * (m - s) by omega, pow_add, pow_mul]
      norm_num
    rw [← hsign]; ring
  have htau_vi : ∀ i : Fin (m + 1), τ (v i.1) = ((-1 : F) ^ (m - i.1)) • v (m - i.1) := by
    intro ⟨i, hi⟩
    have him : i ≤ m := by omega
    change nilpotentExp (F := F) X (m + 1) (nilpotentExp (F := F) (-Y) (m + 1)
      (nilpotentExp (F := F) X (m + 1) (v i))) = _
    rw [hexpX i him, map_sum, map_sum]
    have hstep1 : ∀ r ∈ Finset.range (i + 1),
        nilpotentExp (F := F) X (m + 1)
          (nilpotentExp (F := F) (-Y) (m + 1) ((((m - r).choose (m - i) : ℕ) : F) • v r)) =
        ∑ s ∈ Finset.Icc r m, ∑ t ∈ Finset.range (s + 1),
          ((((m - r).choose (m - i) : ℕ) : F) *
            (((-1 : F) ^ (s - r) * ((s.choose r : ℕ) : F)) *
              (((m - t).choose (m - s) : ℕ) : F))) • v t := by
      intro r hr; rw [Finset.mem_range] at hr
      rw [map_smul, map_smul, hexpY r (by omega), map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.mem_Icc] at hs
      rw [map_smul, hexpX s hs.2, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [smul_smul, smul_smul, mul_assoc]
    rw [Finset.sum_congr rfl hstep1]
    -- Rewrite each inner sum over `t ∈ range (s + 1)` as a sum over `t ∈ range (m + 1)` with indicator `t ≤ s`,
    -- then swap `t` to the outermost sum!
    have hstep2 : ∀ r ∈ Finset.range (i + 1),
        (∑ s ∈ Finset.Icc r m, ∑ t ∈ Finset.range (s + 1),
          ((((m - r).choose (m - i) : ℕ) : F) *
            (((-1 : F) ^ (s - r) * ((s.choose r : ℕ) : F)) *
              (((m - t).choose (m - s) : ℕ) : F))) • v t) =
        ∑ t ∈ Finset.range (m + 1),
          ((((m - r).choose (m - i) : ℕ) : F) *
            ∑ s ∈ Finset.Icc (max r t) m,
              (((-1 : F) ^ (s - r) * ((s.choose r : ℕ) : F)) *
                (((m - t).choose (m - s) : ℕ) : F))) • v t := by
      intro r hr; rw [Finset.mem_range] at hr
      have hexp : ∀ s ∈ Finset.Icc r m,
          (∑ t ∈ Finset.range (s + 1),
            ((((m - r).choose (m - i) : ℕ) : F) *
              (((-1 : F) ^ (s - r) * ((s.choose r : ℕ) : F)) *
                (((m - t).choose (m - s) : ℕ) : F))) • v t) =
          ∑ t ∈ Finset.range (m + 1),
            if t ≤ s then
              ((((m - r).choose (m - i) : ℕ) : F) *
                (((-1 : F) ^ (s - r) * ((s.choose r : ℕ) : F)) *
                  (((m - t).choose (m - s) : ℕ) : F))) • v t else 0 := by
        intro s hs; rw [Finset.mem_Icc] at hs
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext t; simp only [Finset.mem_range, Finset.mem_filter]; omega
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_range] at ht
      rw [Finset.mul_sum, Finset.sum_smul, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun s _ => rfl
      ext s; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
    rw [Finset.sum_congr rfl hstep2, Finset.sum_comm]
    -- Now pick out `t = m - i` from `t ∈ range (m + 1)`!
    rw [Finset.sum_eq_single (m - i)]
    · -- `t = m - i`: only `r = i` has `m - (m - i) = i ≤ r`!
      rw [Finset.sum_eq_single i]
      · rw [hinner i (m - i) him (by omega)]
        have hsub1 : m - (m - i) = i := by omega
        simp [hsub1]
      · intro r hr hri
        rw [Finset.mem_range] at hr
        rw [hinner r (m - i) (by omega) (by omega)]
        have hnot : ¬ (m - (m - i) ≤ r) := by omega
        rw [ite_eq_right hnot, mul_zero, mul_zero, zero_smul]
      · intro hi'; exact absurd (Finset.mem_range.mpr (by omega)) hi'
    · -- `t ≠ m - i`: coefficient sums to `0`!
      intro t ht htm_ne
      rw [Finset.mem_range] at ht
      rw [← Finset.sum_smul]
      suffices hcoef0 : ∑ r ∈ Finset.range (i + 1),
          (((m - r).choose (m - i) : ℕ) : F) *
            (∑ s ∈ Finset.Icc (max r t) m,
              (((-1 : F) ^ (s - r) * ((s.choose r : ℕ) : F)) *
                (((m - t).choose (m - s) : ℕ) : F))) = 0 by
        rw [hcoef0, zero_smul]
      have hterm : ∀ r ∈ Finset.range (i + 1),
          (((m - r).choose (m - i) : ℕ) : F) *
            (∑ s ∈ Finset.Icc (max r t) m,
              (((-1 : F) ^ (s - r) * ((s.choose r : ℕ) : F)) *
                (((m - t).choose (m - s) : ℕ) : F))) =
          if m - t ≤ r then
            (-1 : F) ^ (m - r) * ((((m - r).choose (m - i) : ℕ) : F) *
              ((t.choose (r - (m - t)) : ℕ) : F)) else 0 := by
        intro r hr; rw [Finset.mem_range] at hr
        rw [hinner r t (by omega) (by omega)]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm]
      by_cases hlt : i + t < m
      · refine Finset.sum_eq_zero fun r hr => ?_
        rw [Finset.mem_range] at hr
        exact ite_eq_right (by omega)
      · -- `m - t ≤ i` and `t ≠ m - i`, so `k := i + t - m ≥ 1`!
        let k := i + t - m
        have hk_pos : 1 ≤ k := by omega
        -- Reindex `j = r - (m - t)` (`0 ≤ j ≤ k`):
        -- `C(m - r, m - i) * C(t, j) = C(t - j, m - i) * C(t, j) = C(t, m - i) * C(k, j)`!
        rw [← Finset.sum_filter]
        have hreidx : ∑ r ∈ (Finset.range (i + 1)).filter (fun r => m - t ≤ r),
            (-1 : F) ^ (m - r) * ((((m - r).choose (m - i) : ℕ) : F) *
              ((t.choose (r - (m - t)) : ℕ) : F)) =
            ((-1 : F) ^ t * ((t.choose (m - i) : ℕ) : F)) *
              ∑ j ∈ Finset.range (k + 1), (-1 : F) ^ j * ((k.choose j : ℕ) : F) := by
          rw [Finset.mul_sum]
          refine Finset.sum_nbij (fun r => r - (m - t))
            (fun r hr => Finset.mem_range.mpr (by rw [Finset.mem_filter, Finset.mem_range] at hr; omega))
            (fun r1 hr1 r2 hr2 h => by
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr1 hr2
              dsimp only at h; omega)
            (fun j hj => ⟨m - t + j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
              (by simp only [Finset.mem_coe, Finset.mem_range] at hj; omega), by omega⟩,
              by dsimp only; omega⟩)
            fun r hr => ?_
          rw [Finset.mem_filter, Finset.mem_range] at hr
          -- Combinatorial identity: `C(t, j) * C(t - j, m - i) = C(t, m - i) * C(t - (m - i), j)`!
          have hsub_mr : m - r = t - (r - (m - t)) := by omega
          have hsub_k : t - (m - i) = k := by omega
          have hbin : t.choose (r - (m - t)) * (t - (r - (m - t))).choose (m - i) =
              t.choose (m - i) * k.choose (r - (m - t)) := by
            have h2 : t.choose (m - i) * (t - (m - i)).choose (r - (m - t)) =
                t.choose (m - i + (r - (m - t))) * (m - i + (r - (m - t))).choose (m - i) := by
              have hcm := Nat.choose_mul (n := t) (show m - i ≤ m - i + (r - (m - t)) by omega)
              have hsub' : m - i + (r - (m - t)) - (m - i) = r - (m - t) := by omega
              rw [hsub'] at hcm; exact hcm.symm
            have h3 : t.choose (r - (m - t)) * (t - (r - (m - t))).choose (m - i) =
                t.choose (m - i + (r - (m - t))) * (m - i + (r - (m - t))).choose (r - (m - t)) := by
              have hcm := Nat.choose_mul (n := t) (show r - (m - t) ≤ m - i + (r - (m - t)) by omega)
              have hsub' : m - i + (r - (m - t)) - (r - (m - t)) = m - i := by omega
              rw [hsub'] at hcm; exact hcm.symm
            rw [h3, ← hsub_k, h2]
            congr 1
            rw [← Nat.choose_symm (show r - (m - t) ≤ m - i + (r - (m - t)) by omega)]
            congr 1; omega
          have hbinF : (((m - r).choose (m - i) : ℕ) : F) * ((t.choose (r - (m - t)) : ℕ) : F) =
              ((t.choose (m - i) : ℕ) : F) * ((k.choose (r - (m - t)) : ℕ) : F) := by
            rw [hsub_mr, mul_comm]; exact_mod_cast hbin
          have hsign : (-1 : F) ^ (m - r) = (-1 : F) ^ t * (-1 : F) ^ (r - (m - t)) := by
            rw [← pow_add, show t + (r - (m - t)) = (m - r) + 2 * (r - (m - t)) by omega,
              pow_add, pow_mul]; norm_num
          rw [hbinF, hsign]; ring
        rw [hreidx]
        have halt : ∑ j ∈ Finset.range (k + 1), (-1 : F) ^ j * ((k.choose j : ℕ) : F) = 0 := by
          have h := add_pow (-1 : F) 1 k
          rw [neg_add_cancel, zero_pow (by omega : k ≠ 0)] at h
          simpa using h.symm
        rw [halt, mul_zero]
    · intro hmi; exact absurd (Finset.mem_range.mpr (by omega)) hmi
  -- Deduce `τ * H = -H * τ` immediately by checking on the spanning basis `v_0, …, v_m`!
  have hτH : τ * H = -H * τ := by
    have hbasis : ∀ w ∈ Submodule.span F (Set.range (fun i : Fin (m + 1) => v i.1)),
        (τ * H) w = (-H * τ) w := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨i, rfl⟩
        simp only [mul_apply_eq_comp, LinearMap.neg_apply]
        have hH1 : H (v i.1) = ((m : F) - 2 * (i : F)) • v i.1 := hha i.1
        rw [hH1, map_smul, htau_vi i, smul_smul]
        have hH2 : H (v (m - i.1)) = ((m : F) - 2 * ((m - i.1 : ℕ) : F)) • v (m - i.1) := hha (m - i.1)
        rw [map_smul, hH2, smul_smul, ← neg_smul]
        congr 1
        rw [Nat.cast_sub (Nat.le_of_lt_succ i.2)]; ring
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [map_add, map_add, h1, h2]
      | smul c _ _ h1 => rw [map_smul, map_smul, h1]
    ext w
    exact hbasis w (hspan ▸ trivial)
  exact ⟨hτH, htau_vi⟩

end Sec7_2

/-! ## §7 Exercises (p. 34) -/

section Sec7_Exercises

/-- **Exercise 7.1 — Counterexample to the printed statement (Fidelity Hold #2)** (Humphreys p. 34):
Printed Exercise 7.1 asserts without excluding `V = 0` that an arbitrary finite-dimensional
`sl(2, F)`-module has a maximal vector. Since a maximal vector is nonzero by definition (p. 32),
the zero module `PUnit` has no maximal vector. -/
theorem exercise_7_1_counterexample {F : Type*} [Field F] :
    letI : LieRingModule (Sl2 F) PUnit :=
      { bracket := fun _ _ => PUnit.unit
        add_lie := fun _ _ _ => rfl
        lie_add := fun _ _ _ => rfl
        leibniz_lie := fun _ _ _ => rfl }
    letI : LieModule F (Sl2 F) PUnit :=
      { smul_lie := fun _ _ _ => rfl
        lie_smul := fun _ _ _ => rfl }
    ¬ ∃ (v : PUnit) (lam : F), IsMaximalVector (F := F) v lam := by
  rintro ⟨v, lam, hv0, -, -⟩
  exact hv0 (Subsingleton.elim v 0)

/-- **Exercise 7.1 — Repaired theorem (Fidelity Hold #2)** (Humphreys p. 34): Every **nonzero**
finite-dimensional `sl(2, F)`-module `V` (`[Nontrivial V]`, `CharZero F`, `IsAlgClosed F`) contains
a maximal vector, proved via Lie's Theorem on the 2-dimensional solvable Borel subalgebra
`B = span {h, x} ≤ sl(2, F)`. -/
theorem exercise_7_1_repaired {F V : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Nontrivial V]
    [LieRingModule (Sl2 F) V] [LieModule F (Sl2 F) V] :
    ∃ (v : V) (lam : F), IsMaximalVector (F := F) v lam := by
  -- Define the Borel subalgebra `B = span {h, x} ≤ sl(2, F)` (solvable since `[B, B] = F · x` is abelian!)
  let B : LieSubalgebra F (Sl2 F) :=
    { Submodule.span F {sl2H F, sl2X F} with
      lie_mem' := fun {a b} ha hb => by
        change a ∈ Submodule.span F {sl2H F, sl2X F} at ha
        change b ∈ Submodule.span F {sl2H F, sl2X F} at hb
        change ⁅a, b⁆ ∈ Submodule.span F {sl2H F, sl2X F}
        rw [Submodule.mem_span_pair] at ha hb
        rcases ha with ⟨a1, a2, rfl⟩
        rcases hb with ⟨b1, b2, rfl⟩
        have hhx : ⁅sl2H F, sl2X F⁆ = (2 : F) • sl2X F := by
          rw [← slFinTwoBasis_two_eq_sl2H, ← slFinTwoBasis_zero_eq_sl2X]
          exact TauCeti.lie_slFinTwoBasis_two_zero F
        have hxh : ⁅sl2X F, sl2H F⁆ = -((2 : F) • sl2X F) := by rw [← lie_skew, hhx]
        rw [add_lie, lie_add, lie_add, smul_lie, lie_smul, smul_lie, lie_smul, smul_lie, lie_smul,
          smul_lie, lie_smul, lie_self, lie_self, hhx, hxh]
        simp only [smul_zero, zero_add, add_zero, smul_neg, smul_smul]
        rw [Submodule.mem_span_pair]
        refine ⟨0, a1 * (b2 * 2) - a2 * (b1 * 2), ?_⟩
        simp [sub_smul]; abel }
  have hB_sol : LieAlgebra.IsSolvable B := by
    refine LieAlgebra.IsSolvable.mk (R := F) (k := 2) ?_
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_succ,
      derivedSeriesOfIdeal_zero, eq_bot_iff]
    -- Show `derivedSeries F B 1 ≤ F ∙ ⟨sl2X F, _⟩`, hence `[B^(1), B^(1)] = 0`!
    have hX_B : sl2X F ∈ B := Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
    have hder1 : ∀ u : B, u ∈ derivedSeriesOfIdeal F B 1 ⊤ → ∃ c : F, u.1 = c • sl2X F := by
      intro u hu
      rw [derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero, ← LieSubmodule.mem_toSubmodule,
        LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu
      induction hu using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨a, -, b, -, rfl⟩
        rcases Submodule.mem_span_pair.mp a.2 with ⟨a1, a2, ha⟩
        rcases Submodule.mem_span_pair.mp b.2 with ⟨b1, b2, hb⟩
        have hhx : ⁅sl2H F, sl2X F⁆ = (2 : F) • sl2X F := by
          rw [← slFinTwoBasis_two_eq_sl2H, ← slFinTwoBasis_zero_eq_sl2X]
          exact TauCeti.lie_slFinTwoBasis_two_zero F
        have hxh : ⁅sl2X F, sl2H F⁆ = -((2 : F) • sl2X F) := by rw [← lie_skew, hhx]
        refine ⟨a1 * (b2 * 2) - a2 * (b1 * 2), ?_⟩
        change ⁅a.1, b.1⁆ = _
        rw [← ha, ← hb, add_lie, lie_add, lie_add, smul_lie, lie_smul, smul_lie, lie_smul,
          smul_lie, lie_smul, smul_lie, lie_smul, lie_self, lie_self, hhx, hxh]
        simp only [smul_zero, zero_add, add_zero, smul_neg, smul_smul, sub_smul]
        abel
      | zero => exact ⟨0, by simp⟩
      | add _ _ _ _ h1 h2 =>
        rcases h1 with ⟨c1, hc1⟩; rcases h2 with ⟨c2, hc2⟩
        exact ⟨c1 + c2, by change _ + _ = _; rw [hc1, hc2, add_smul]⟩
      | smul r _ _ h1 =>
        rcases h1 with ⟨c1, hc1⟩
        exact ⟨r * c1, by change r • _ = _; rw [hc1, smul_smul]⟩
    intro z hz
    rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hz
    induction hz using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨a, ha, b, hb, rfl⟩
      rcases hder1 a ha with ⟨c1, hc1⟩
      rcases hder1 b hb with ⟨c2, hc2⟩
      rw [LieSubmodule.mem_bot]; apply Subtype.ext
      change ⁅a.1, b.1⁆ = 0
      rw [hc1, hc2, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
    | zero => exact (⊥ : LieIdeal F B).zero_mem
    | add _ _ _ _ h1 h2 => exact (⊥ : LieIdeal F B).add_mem h1 h2
    | smul c _ _ h1 => exact (⊥ : LieIdeal F B).smul_mem c h1
  -- Apply Lie's Theorem (`theorem_4_1`) to the image of `B` in `End V`!
  let φB : B →ₗ⁅F⁆ Module.End F V := (LieModule.toEnd F (Sl2 F) V).comp B.incl
  have hsurj : Function.Surjective φB.rangeRestrict := by rintro ⟨_, u, rfl⟩; exact ⟨u, rfl⟩
  have : LieAlgebra.IsSolvable φB.range :=
    (HumphreysCh1.proposition_3_1_a (F := F) (L := B)).2 φB.rangeRestrict hsurj
  obtain ⟨v, hv0, χ, hv_eig⟩ := theorem_4_1 (F := F) φB.range
  have hH_B : sl2H F ∈ B := Submodule.subset_span (Set.mem_insert _ _)
  have hX_B : sl2X F ∈ B := Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  let hB : B := ⟨sl2H F, hH_B⟩
  let xB : B := ⟨sl2X F, hX_B⟩
  have hhv : ⁅sl2H F, v⁆ = χ (φB.rangeRestrict hB) • v := hv_eig (φB.rangeRestrict hB)
  have hxv : ⁅sl2X F, v⁆ = χ (φB.rangeRestrict xB) • v := hv_eig (φB.rangeRestrict xB)
  -- Since `[h, x] = 2x`, applying both sides to `v` gives `2 χ(x) v = [h, x]·v = h·(x·v) - x·(h·v) = 0`, so `χ(x) = 0`!
  have hχx : χ (φB.rangeRestrict xB) = 0 := by
    have hbr : ⁅sl2H F, sl2X F⁆ = (2 : F) • sl2X F := by
      rw [← slFinTwoBasis_two_eq_sl2H, ← slFinTwoBasis_zero_eq_sl2X]
      exact TauCeti.lie_slFinTwoBasis_two_zero F
    have h1 : ⁅⁅sl2H F, sl2X F⁆, v⁆ = 0 := by
      rw [lie_lie, hxv, hhv, lie_smul, lie_smul, hhv, hxv, smul_smul, smul_smul, mul_comm, sub_self]
    rw [hbr, smul_lie, hxv, smul_smul] at h1
    have h2c : (2 : F) * χ (φB.rangeRestrict xB) = 0 := (smul_eq_zero.mp h1).resolve_right hv0
    exact (mul_eq_zero.mp h2c).resolve_left two_ne_zero
  rw [hχx, zero_smul] at hxv
  exact ⟨v, χ (φB.rangeRestrict hB), hv0, hhv, hxv⟩

/-- Upper-left embedding `sl(2, F) →ₗ⁅F⁆ sl(3, F)` for Exercise 7.2. -/
def sl2IntoSl3 (F : Type*) [Field F] : Sl2 F →ₗ⁅F⁆ LieAlgebra.SpecialLinear.sl (Fin 3) F where
  toFun A :=
    ⟨Matrix.of fun i j : Fin 3 =>
      if hi : i.1 < 2 then if hj : j.1 < 2 then A.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0, by
      rw [LieAlgebra.SpecialLinear.mem_sl_iff, Matrix.trace, Fin.sum_univ_three]
      have h := LieAlgebra.SpecialLinear.mem_sl_iff.mp A.2
      rw [Matrix.trace, Fin.sum_univ_two] at h
      simp only [Matrix.diag_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.of_apply,
        Nat.lt_succ_self, Nat.zero_lt_succ, lt_irrefl, ↓reduceDIte, add_zero]
      exact h⟩
  map_add' A B := by apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' c A := by apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp
  map_lie' {A B} := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]

/-- **Exercise 7.2** (Humphreys p. 34): Viewing `sl(3, F)` as an `sl(2, F)`-module via the adjoint
action of the upper-left copy `sl2IntoSl3 F`, `sl(3, F)` decomposes as an internal direct sum of
four irreducible `sl(2, F)`-submodules isomorphic to `V(0) ⊕ V(1) ⊕ V(1) ⊕ V(2)`. -/
theorem exercise_7_2 {F : Type*} [Field F] [CharZero F] [IsAlgClosed F] :
    letI : LieRingModule (Sl2 F) (LieAlgebra.SpecialLinear.sl (Fin 3) F) :=
      LieRingModule.compLieHom (LieAlgebra.SpecialLinear.sl (Fin 3) F) (sl2IntoSl3 F)
    letI : LieModule F (Sl2 F) (LieAlgebra.SpecialLinear.sl (Fin 3) F) :=
      LieModule.compLieHom (LieAlgebra.SpecialLinear.sl (Fin 3) F) (sl2IntoSl3 F)
    ∃ (W : Fin 4 → LieSubmodule F (Sl2 F) (LieAlgebra.SpecialLinear.sl (Fin 3) F)),
      DirectSum.IsInternal (fun i => (W i).toSubmodule) ∧
      Nonempty (W 0 ≃ₗ⁅F, Sl2 F⁆ TauCeti.Sl2Std F 0) ∧
      Nonempty (W 1 ≃ₗ⁅F, Sl2 F⁆ TauCeti.Sl2Std F 1) ∧
      Nonempty (W 2 ≃ₗ⁅F, Sl2 F⁆ TauCeti.Sl2Std F 1) ∧
      Nonempty (W 3 ≃ₗ⁅F, Sl2 F⁆ TauCeti.Sl2Std F 2) := by
  let _ : LieRingModule (Sl2 F) (LieAlgebra.SpecialLinear.sl (Fin 3) F) :=
    LieRingModule.compLieHom (LieAlgebra.SpecialLinear.sl (Fin 3) F) (sl2IntoSl3 F)
  let _ : LieModule F (Sl2 F) (LieAlgebra.SpecialLinear.sl (Fin 3) F) :=
    LieModule.compLieHom (LieAlgebra.SpecialLinear.sl (Fin 3) F) (sl2IntoSl3 F)
  -- Four explicit maximal vectors in `sl(3, F)` of weights `0, 1, 1, 2`!
  let z0 : LieAlgebra.SpecialLinear.sl (Fin 3) F :=
    ⟨Matrix.diagonal ![1, 1, -2], by simp [LieAlgebra.SpecialLinear.mem_sl_iff, Matrix.trace, Fin.sum_univ_three]; ring⟩
  let u1 : LieAlgebra.SpecialLinear.sl (Fin 3) F := LieAlgebra.SpecialLinear.single 0 2 (by decide) 1
  let u2 : LieAlgebra.SpecialLinear.sl (Fin 3) F := LieAlgebra.SpecialLinear.single 2 1 (by decide) 1
  let u3 : LieAlgebra.SpecialLinear.sl (Fin 3) F := LieAlgebra.SpecialLinear.single 0 1 (by decide) 1
  have hsl2H_val : (sl2IntoSl3 F (LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 1)).1 =
      Matrix.diagonal ![1, -1, 0] := by
    rw [← TauCeti.slFinTwoBasis_two, slFinTwoBasis_two_eq_sl2H]
    ext i j; fin_cases i <;> fin_cases j <;> simp [sl2IntoSl3, sl2H]
  have hsl2X_val : (sl2IntoSl3 F (LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one 1)).1 =
      Matrix.single 0 1 1 := by
    rw [← TauCeti.slFinTwoBasis_zero, slFinTwoBasis_zero_eq_sl2X]
    ext i j; fin_cases i <;> fin_cases j <;> simp [sl2IntoSl3, sl2X]
  -- Verify each is a primitive vector for `TauCeti.isSl2Triple_single` of weights `0, 1, 1, 2`!
  let tSl2 := TauCeti.isSl2Triple_single (R := F) (i := (0 : Fin 2)) (j := 1) zero_ne_one
  let dH : Fin 3 → F := ![1, -1, 0]
  have hcomm_dH_single : ∀ (a b : Fin 3) (hab : a ≠ b),
      (Matrix.diagonal dH * (LieAlgebra.SpecialLinear.single a b hab (1 : F)).1 -
        (LieAlgebra.SpecialLinear.single a b hab (1 : F)).1 * Matrix.diagonal dH) =
        (dH a - dH b) • (LieAlgebra.SpecialLinear.single a b hab (1 : F)).1 := by
    intro a b hab; ext i j
    rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul,
      LieAlgebra.SpecialLinear.val_single, Matrix.single_apply]
    by_cases h : a = i ∧ b = j
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp [h]
  have hcomm_e01_single : ∀ (a b : Fin 3) (hab : a ≠ b), a ≠ 1 → b ≠ 0 →
      (Matrix.single (0 : Fin 3) 1 (1 : F) * (LieAlgebra.SpecialLinear.single a b hab (1 : F)).1 -
        (LieAlgebra.SpecialLinear.single a b hab (1 : F)).1 * Matrix.single (0 : Fin 3) 1 (1 : F)) = 0 := by
    intro a b hab ha1 hb0; ext i j
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.zero_apply,
      LieAlgebra.SpecialLinear.val_single]
    have hs1 : ∑ t : Fin 3, Matrix.single (0 : Fin 3) 1 (1 : F) i t * Matrix.single a b (1 : F) t j = 0 :=
      Finset.sum_eq_zero fun t _ => by
        simp only [Matrix.single_apply]
        split_ifs with h1 h2
        · exact absurd (h2.1.trans h1.2.symm) ha1
        · exact mul_zero _
        · exact zero_mul _
        · exact zero_mul _
    have hs2 : ∑ t : Fin 3, Matrix.single a b (1 : F) i t * Matrix.single (0 : Fin 3) 1 (1 : F) t j = 0 :=
      Finset.sum_eq_zero fun t _ => by
        simp only [Matrix.single_apply]
        split_ifs with h1 h2
        · exact absurd (h1.2.trans h2.1.symm) hb0
        · exact mul_zero _
        · exact zero_mul _
        · exact zero_mul _
    rw [hs1, hs2, sub_zero]
  have hP0 : tSl2.HasPrimitiveVectorWith z0 ((0 : ℕ) : F) := by
    refine ⟨?_, ?_, ?_⟩
    · intro h; have := congrFun (congrFun (congrArg Subtype.val h) 0) 0; simp [z0] at this
    · apply Subtype.ext
      change (sl2IntoSl3 F (LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 1)).1 * z0.1 -
        z0.1 * (sl2IntoSl3 F (LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 1)).1 = _
      rw [hsl2H_val]
      ext i j
      simp only [z0, Matrix.sub_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
        Nat.cast_zero, zero_smul, ZeroMemClass.coe_zero, Matrix.zero_apply]
      split_ifs <;> ring
    · apply Subtype.ext
      change (sl2IntoSl3 F (LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one 1)).1 * z0.1 -
        z0.1 * (sl2IntoSl3 F (LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one 1)).1 = 0
      rw [hsl2X_val]
      ext i j
      rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.single_apply,
        Matrix.zero_apply]
      by_cases h : 0 = i ∧ 1 = j
      · rcases h with ⟨rfl, rfl⟩; simp
      · simp [h]
  have hP1 : tSl2.HasPrimitiveVectorWith u1 ((1 : ℕ) : F) := by
    refine ⟨?_, ?_, ?_⟩
    · intro h; have := congrFun (congrFun (congrArg Subtype.val h) 0) 2; simp [u1] at this
    · apply Subtype.ext
      change (sl2IntoSl3 F (LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 1)).1 * u1.1 -
        u1.1 * (sl2IntoSl3 F (LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 1)).1 = _
      rw [hsl2H_val, hcomm_dH_single 0 2 (by decide)]
      have hd : dH 0 - dH 2 = ((1 : ℕ) : F) := by simp [dH]
      rw [hd]; rfl
    · apply Subtype.ext
      change (sl2IntoSl3 F (LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one 1)).1 * u1.1 -
        u1.1 * (sl2IntoSl3 F (LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one 1)).1 = 0
      rw [hsl2X_val]
      exact hcomm_e01_single 0 2 (by decide) (by decide) (by decide)
  have hP2 : tSl2.HasPrimitiveVectorWith u2 ((1 : ℕ) : F) := by
    refine ⟨?_, ?_, ?_⟩
    · intro h; have := congrFun (congrFun (congrArg Subtype.val h) 2) 1; simp [u2] at this
    · apply Subtype.ext
      change (sl2IntoSl3 F (LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 1)).1 * u2.1 -
        u2.1 * (sl2IntoSl3 F (LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 1)).1 = _
      rw [hsl2H_val, hcomm_dH_single 2 1 (by decide)]
      have hd : dH 2 - dH 1 = ((1 : ℕ) : F) := by simp [dH]
      rw [hd]; rfl
    · apply Subtype.ext
      change (sl2IntoSl3 F (LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one 1)).1 * u2.1 -
        u2.1 * (sl2IntoSl3 F (LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one 1)).1 = 0
      rw [hsl2X_val]
      exact hcomm_e01_single 2 1 (by decide) (by decide) (by decide)
  have hP3 : tSl2.HasPrimitiveVectorWith u3 ((2 : ℕ) : F) := by
    refine ⟨?_, ?_, ?_⟩
    · intro h; have := congrFun (congrFun (congrArg Subtype.val h) 0) 1; simp [u3] at this
    · apply Subtype.ext
      change (sl2IntoSl3 F (LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 1)).1 * u3.1 -
        u3.1 * (sl2IntoSl3 F (LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 1)).1 = _
      rw [hsl2H_val, hcomm_dH_single 0 1 (by decide)]
      have hd : dH 0 - dH 1 = ((2 : ℕ) : F) := by simp [dH]; ring
      rw [hd]; rfl
    · apply Subtype.ext
      change (sl2IntoSl3 F (LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one 1)).1 * u3.1 -
        u3.1 * (sl2IntoSl3 F (LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one 1)).1 = 0
      rw [hsl2X_val]
      exact hcomm_e01_single 0 1 (by decide) (by decide) (by decide)
  -- Define the 4 explicit submodules `W 0, W 1, W 2, W 3` as `lieSpan` of `z0, u1, u2, u3`!
  let W : Fin 4 → LieSubmodule F (Sl2 F) (LieAlgebra.SpecialLinear.sl (Fin 3) F)
    | 0 => LieSubmodule.lieSpan F (Sl2 F) {z0}
    | 1 => LieSubmodule.lieSpan F (Sl2 F) {u1}
    | 2 => LieSubmodule.lieSpan F (Sl2 F) {u2}
    | 3 => LieSubmodule.lieSpan F (Sl2 F) {u3}
  have hEq0 : Nonempty (W 0 ≃ₗ⁅F, Sl2 F⁆ TauCeti.Sl2Std F 0) :=
    TauCeti.Sl2Std.nonempty_lieModuleEquiv_lieSpan_singleton (K := F) hP0
  have hEq1 : Nonempty (W 1 ≃ₗ⁅F, Sl2 F⁆ TauCeti.Sl2Std F 1) :=
    TauCeti.Sl2Std.nonempty_lieModuleEquiv_lieSpan_singleton (K := F) hP1
  have hEq2 : Nonempty (W 2 ≃ₗ⁅F, Sl2 F⁆ TauCeti.Sl2Std F 1) :=
    TauCeti.Sl2Std.nonempty_lieModuleEquiv_lieSpan_singleton (K := F) hP2
  have hEq3 : Nonempty (W 3 ≃ₗ⁅F, Sl2 F⁆ TauCeti.Sl2Std F 2) :=
    TauCeti.Sl2Std.nonempty_lieModuleEquiv_lieSpan_singleton (K := F) hP3
  -- Notice the 4 submodules sit inside disjoint matrix-block supports of `sl(3, F)`!
  let S : Fin 4 → Submodule F (LieAlgebra.SpecialLinear.sl (Fin 3) F)
    | 0 => F ∙ z0
    | 1 => { carrier := {A | ∀ i j : Fin 3, ¬ (i.1 < 2 ∧ j = 2) → A.1 i j = 0}
             add_mem' := fun h1 h2 i j hij => by simp [h1 i j hij, h2 i j hij]
             zero_mem' := fun _ _ _ => rfl
             smul_mem' := fun c _ h1 i j hij => by simp [h1 i j hij] }
    | 2 => { carrier := {A | ∀ i j : Fin 3, ¬ (i = 2 ∧ j.1 < 2) → A.1 i j = 0}
             add_mem' := fun h1 h2 i j hij => by simp [h1 i j hij, h2 i j hij]
             zero_mem' := fun _ _ _ => rfl
             smul_mem' := fun c _ h1 i j hij => by simp [h1 i j hij] }
    | 3 => { carrier := {A | ∀ i j : Fin 3, (i = 2 ∨ j = 2) → A.1 i j = 0}
             add_mem' := fun h1 h2 i j hij => by simp [h1 i j hij, h2 i j hij]
             zero_mem' := fun _ _ _ => rfl
             smul_mem' := fun c _ h1 i j hij => by simp [h1 i j hij] }
  have hM_zero : ∀ (X : Sl2 F) (a b : Fin 3), (a = 2 ∨ b = 2) → (sl2IntoSl3 F X).1 a b = 0 := by
    intro X a b hab
    rcases hab with rfl | rfl <;> simp [sl2IntoSl3]
  have hS_inv : ∀ k : Fin 4, ∀ (X : Sl2 F) (A : LieAlgebra.SpecialLinear.sl (Fin 3) F),
      A ∈ S k → ⁅X, A⁆ ∈ S k := by
    intro k X A hA
    fin_cases k
    · rcases Submodule.mem_span_singleton.mp hA with ⟨c, rfl⟩
      rw [lie_smul]
      have h0 : ⁅X, z0⁆ = 0 := by
        apply Subtype.ext; ext i j
        change ((sl2IntoSl3 F X).1 * z0.1 - z0.1 * (sl2IntoSl3 F X).1) i j = 0
        rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
        simp only [z0, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        by_cases hi2 : i = 2
        · rw [hM_zero X i j (Or.inl hi2), zero_mul, mul_zero, sub_self]
        · by_cases hj2 : j = 2
          · rw [hM_zero X i j (Or.inr hj2), zero_mul, mul_zero, sub_self]
          · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hi2 | exact absurd rfl hj2 | simp
      rw [h0, smul_zero]; exact Submodule.zero_mem _
    · intro i j hij
      change ((sl2IntoSl3 F X).1 * A.1 - A.1 * (sl2IntoSl3 F X).1) i j = 0
      rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
      have hs1 : ∑ t : Fin 3, (sl2IntoSl3 F X).1 i t * A.1 t j = 0 :=
        Finset.sum_eq_zero fun t _ => by
          by_cases hi2 : i = 2
          · rw [hM_zero X i t (Or.inl hi2), zero_mul]
          · have hj2 : j ≠ 2 := fun hj => hij ⟨by omega, hj⟩
            rw [hA t j (by omega), mul_zero]
      have hs2 : ∑ t : Fin 3, A.1 i t * (sl2IntoSl3 F X).1 t j = 0 :=
        Finset.sum_eq_zero fun t _ => by
          by_cases ht2 : t = 2
          · rw [hM_zero X t j (Or.inl ht2), mul_zero]
          · rw [hA i t (by omega), zero_mul]
      rw [hs1, hs2, sub_zero]
    · intro i j hij
      change ((sl2IntoSl3 F X).1 * A.1 - A.1 * (sl2IntoSl3 F X).1) i j = 0
      rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
      have hs1 : ∑ t : Fin 3, (sl2IntoSl3 F X).1 i t * A.1 t j = 0 :=
        Finset.sum_eq_zero fun t _ => by
          by_cases ht2 : t = 2
          · rw [hM_zero X i t (Or.inr ht2), zero_mul]
          · rw [hA t j (by omega), mul_zero]
      have hs2 : ∑ t : Fin 3, A.1 i t * (sl2IntoSl3 F X).1 t j = 0 :=
        Finset.sum_eq_zero fun t _ => by
          by_cases hj2 : j = 2
          · rw [hM_zero X t j (Or.inr hj2), mul_zero]
          · have hi2 : i ≠ 2 := fun hi => hij ⟨hi, by omega⟩
            rw [hA i t (by omega), zero_mul]
      rw [hs1, hs2, sub_zero]
    · intro i j hij
      change ((sl2IntoSl3 F X).1 * A.1 - A.1 * (sl2IntoSl3 F X).1) i j = 0
      rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
      have hs1 : ∑ t : Fin 3, (sl2IntoSl3 F X).1 i t * A.1 t j = 0 :=
        Finset.sum_eq_zero fun t _ => by
          rcases hij with hi2 | hj2
          · rw [hM_zero X i t (Or.inl hi2), zero_mul]
          · rw [hA t j (Or.inr hj2), mul_zero]
      have hs2 : ∑ t : Fin 3, A.1 i t * (sl2IntoSl3 F X).1 t j = 0 :=
        Finset.sum_eq_zero fun t _ => by
          rcases hij with hi2 | hj2
          · rw [hA i t (Or.inl hi2), zero_mul]
          · rw [hM_zero X t j (Or.inr hj2), mul_zero]
      rw [hs1, hs2, sub_zero]
  have hW_le_S : ∀ k : Fin 4, (W k).toSubmodule ≤ S k := by
    intro k
    let Sk : LieSubmodule F (Sl2 F) (LieAlgebra.SpecialLinear.sl (Fin 3) F) :=
      { S k with lie_mem := fun {X A} hA => hS_inv k X A hA }
    change (W k) ≤ Sk
    fin_cases k
    · exact LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr (Submodule.mem_span_singleton_self z0))
    · exact LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr fun i j hij => by
        rw [LieAlgebra.SpecialLinear.val_single, Matrix.single_apply]
        exact ite_eq_right fun h => hij ⟨by rw [← h.1]; decide, h.2.symm⟩)
    · exact LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr fun i j hij => by
        rw [LieAlgebra.SpecialLinear.val_single, Matrix.single_apply]
        exact ite_eq_right fun h => hij ⟨h.1.symm, by rw [← h.2]; decide⟩)
    · exact LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr fun i j hij => by
        rw [LieAlgebra.SpecialLinear.val_single, Matrix.single_apply]
        exact ite_eq_right fun h => by
          rcases hij with hi | hj
          · exact absurd (h.1.trans hi) (by decide)
          · exact absurd (h.2.trans hj) (by decide))
  have hS_ind : iSupIndep S := by
    rw [iSupIndep_def]; intro k
    rw [disjoint_iff, eq_bot_iff]; intro A ⟨hAk, hAsup⟩
    -- Any element of `⨆ j ≠ k, S j` vanishes on the support of `S k` (for `k = 1, 2, 3`) or has `A 2 2 = 0` (for `k = 0`)!
    have hkill : ∀ P : LieAlgebra.SpecialLinear.sl (Fin 3) F → Prop,
        (P 0) → (∀ a b, P a → P b → P (a + b)) → (∀ (c : F) a, P a → P (c • a)) →
        (∀ j : Fin 4, j ≠ k → ∀ B ∈ S j, P B) → P A := by
      intro P hP0 hPadd hPsmul hPall
      let Q : Submodule F (LieAlgebra.SpecialLinear.sl (Fin 3) F) :=
        { carrier := {B | P B}, zero_mem' := hP0, add_mem' := fun ha hb => hPadd _ _ ha hb,
          smul_mem' := fun c _ ha => hPsmul c _ ha }
      have hle : (⨆ (j : Fin 4) (_ : j ≠ k), S j) ≤ Q := iSup₂_le fun j hjk => hPall j hjk
      exact hle hAsup
    rw [Submodule.mem_bot]
    fin_cases k
    · rcases Submodule.mem_span_singleton.mp hAk with ⟨c, rfl⟩
      have h22 : ((c • z0 : LieAlgebra.SpecialLinear.sl (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 2 2 = 0 :=
        hkill (fun B => B.1 2 2 = 0) rfl (fun _ _ ha hb => by simp [ha, hb])
          (fun _ _ ha => by simp [ha]) fun j hjk B hB => by
            fin_cases j
            · exact absurd rfl hjk
            · exact hB 2 2 (by decide)
            · exact hB 2 2 (by decide)
            · exact hB 2 2 (by decide)
      simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, z0, Matrix.diagonal_apply_eq,
        Matrix.cons_val_two] at h22
      have hc0 : c = 0 := (mul_eq_zero.mp h22).resolve_right (by norm_num)
      rw [hc0, zero_smul]
    · apply Subtype.ext; ext i j
      by_cases h : i.1 < 2 ∧ j = 2
      · exact hkill (fun B => B.1 i j = 0) rfl (fun _ _ ha hb => by simp [ha, hb])
          (fun _ _ ha => by simp [ha]) fun t htk B hB => by
            fin_cases t
            · rcases Submodule.mem_span_singleton.mp hB with ⟨c, rfl⟩
              have hij : i ≠ j := by omega
              simp [z0, Matrix.diagonal_apply_ne _ hij]
            · exact absurd rfl htk
            · exact hB i j (by omega)
            · exact hB i j (Or.inr h.2)
      · exact hAk i j h
    · apply Subtype.ext; ext i j
      by_cases h : i = 2 ∧ j.1 < 2
      · exact hkill (fun B => B.1 i j = 0) rfl (fun _ _ ha hb => by simp [ha, hb])
          (fun _ _ ha => by simp [ha]) fun t htk B hB => by
            fin_cases t
            · rcases Submodule.mem_span_singleton.mp hB with ⟨c, rfl⟩
              have hij : i ≠ j := by omega
              simp [z0, Matrix.diagonal_apply_ne _ hij]
            · exact hB i j (by omega)
            · exact absurd rfl htk
            · exact hB i j (Or.inl h.1)
      · exact hAk i j h
    · apply Subtype.ext; ext i j
      by_cases h : i = 2 ∨ j = 2
      · exact hAk i j h
      · -- `i < 2, j < 2`: any element of `S 0 ⊔ S 1 ⊔ S 2` has upper-left `2 × 2` block scalar `c • I₂`,
        -- while `A ∈ S 3` has `A 2 2 = 0` and trace 0, so `A 0 0 + A 1 1 = 0`, forcing `c = 0`!
        have hP : ∀ B ∈ ⨆ (t : Fin 4) (_ : t ≠ 3), S t, B.1 0 1 = 0 ∧ B.1 1 0 = 0 ∧ B.1 0 0 = B.1 1 1 := by
          intro B hB
          let Q : Submodule F (LieAlgebra.SpecialLinear.sl (Fin 3) F) :=
            { carrier := {B | B.1 0 1 = 0 ∧ B.1 1 0 = 0 ∧ B.1 0 0 = B.1 1 1}
              zero_mem' := ⟨rfl, rfl, rfl⟩
              add_mem' := fun ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ => by simp [a1, a2, a3, b1, b2, b3]
              smul_mem' := fun c _ ⟨a1, a2, a3⟩ => by simp [a1, a2, a3] }
          have hle : (⨆ (t : Fin 4) (_ : t ≠ 3), S t) ≤ Q := iSup₂_le fun t ht B hBt => by
            fin_cases t
            · rcases Submodule.mem_span_singleton.mp hBt with ⟨c, rfl⟩
              exact ⟨by simp [z0], by simp [z0], by simp [z0]⟩
            · exact ⟨hBt 0 1 (by decide), hBt 1 0 (by decide), by rw [hBt 0 0 (by decide), hBt 1 1 (by decide)]⟩
            · exact ⟨hBt 0 1 (by decide), hBt 1 0 (by decide), by rw [hBt 0 0 (by decide), hBt 1 1 (by decide)]⟩
            · exact absurd rfl ht
          exact hle hB
        obtain ⟨h01, h10, h0011⟩ := hP A hAsup
        have htr : A.1 0 0 + A.1 1 1 + A.1 2 2 = 0 := by
          have h := LieAlgebra.SpecialLinear.mem_sl_iff.mp A.2
          simpa [Matrix.trace, Fin.sum_univ_three] using h
        have h22 : A.1 2 2 = 0 := hAk 2 2 (Or.inl rfl)
        have h00 : A.1 0 0 = 0 := by
          have : (2 : F) * A.1 0 0 = 0 := by linear_combination htr - h22 + h0011
          exact (mul_eq_zero.mp this).resolve_left two_ne_zero
        have h11 : A.1 1 1 = 0 := h0011.symm.trans h00
        fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> assumption
  have hW_ind : iSupIndep (fun i : Fin 4 => (W i).toSubmodule) := hS_ind.mono hW_le_S
  have hW_top : ⨆ i : Fin 4, (W i).toSubmodule = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hW_ind, Fin.sum_univ_four]
    have hd0 : Module.finrank F (W 0).toSubmodule = 1 :=
      hEq0.some.toLinearEquiv.finrank_eq.trans TauCeti.Sl2Std.finrank_eq
    have hd1 : Module.finrank F (W 1).toSubmodule = 2 :=
      hEq1.some.toLinearEquiv.finrank_eq.trans TauCeti.Sl2Std.finrank_eq
    have hd2 : Module.finrank F (W 2).toSubmodule = 2 :=
      hEq2.some.toLinearEquiv.finrank_eq.trans TauCeti.Sl2Std.finrank_eq
    have hd3 : Module.finrank F (W 3).toSubmodule = 3 :=
      hEq3.some.toLinearEquiv.finrank_eq.trans TauCeti.Sl2Std.finrank_eq
    have hsl3 : Module.finrank F (LieAlgebra.SpecialLinear.sl (Fin 3) F) = 8 := by
      simp
    omega
  exact ⟨W, DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hW_ind hW_top,
    hEq0, hEq1, hEq2, hEq3⟩

/-! ### Exercise 7.3 — Humphreys's explicit `V(m)` via Lemma 7.2 formulas -/

/-- Type synonym for `Fin (m + 1) → F` carrying Humphreys's literal Lemma 7.2(a)–(c) `sl(2, F)`-module
structure (`h · v_i = (m - 2i) v_i`, `y · v_i = (i + 1) v_{i+1}`, `x · v_i = (m - i + 1) v_{i-1}`). -/
def HumphreysVm (F : Type*) (m : ℕ) : Type _ := Fin (m + 1) → F

namespace HumphreysVm

variable {F : Type*} [CommRing F] {m : ℕ}

instance : AddCommGroup (HumphreysVm F m) := inferInstanceAs (AddCommGroup (Fin (m + 1) → F))
instance : Module F (HumphreysVm F m) := inferInstanceAs (Module F (Fin (m + 1) → F))

@[simp] theorem add_apply (f g : HumphreysVm F m) (j : Fin (m + 1)) : (f + g) j = f j + g j := rfl
@[simp] theorem smul_apply (c : F) (f : HumphreysVm F m) (j : Fin (m + 1)) : (c • f) j = c * f j := rfl
@[simp] theorem zero_apply (j : Fin (m + 1)) : (0 : HumphreysVm F m) j = 0 := rfl
@[simp] theorem sub_apply (f g : HumphreysVm F m) (j : Fin (m + 1)) : (f - g) j = f j - g j := rfl
@[simp] theorem neg_apply (f : HumphreysVm F m) (j : Fin (m + 1)) : (-f) j = -f j := rfl
@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (g : ι → HumphreysVm F m) (j : Fin (m + 1)) :
    (∑ i ∈ s, g i) j = ∑ i ∈ s, g i j := Finset.sum_apply j s g

/-- Basis vector `v_i` (`i : Fin (m + 1)`) of `HumphreysVm F m`. -/
def basisVec (F : Type*) [CommRing F] (m : ℕ) (i : Fin (m + 1)) : HumphreysVm F m :=
  Pi.single i (1 : F)

@[simp] theorem basisVec_apply (i j : Fin (m + 1)) :
    basisVec F m i j = if j = i then 1 else 0 := by
  change Pi.single (M := fun _ => F) i (1 : F) j = _; simp [Pi.single_apply]

/-- Raising operator `x`: sends `v_i ↦ (m - i + 1) v_{i-1}` (coordinate `(x · f)_j = (m - j) f_{j+1}`). -/
def xOp (F : Type*) [CommRing F] (m : ℕ) : Module.End F (HumphreysVm F m) where
  toFun f j := if h : j.1 + 1 < m + 1 then ((m - j.1 : ℕ) : F) * f ⟨j.1 + 1, h⟩ else 0
  map_add' f g := by
    funext j
    change (if h : j.1 + 1 < m + 1 then ((m - j.1 : ℕ) : F) * (f ⟨j.1 + 1, h⟩ + g ⟨j.1 + 1, h⟩) else 0) =
      (if h : j.1 + 1 < m + 1 then ((m - j.1 : ℕ) : F) * f ⟨j.1 + 1, h⟩ else 0) +
      (if h : j.1 + 1 < m + 1 then ((m - j.1 : ℕ) : F) * g ⟨j.1 + 1, h⟩ else 0)
    split_ifs <;> ring
  map_smul' c f := by
    funext j
    change (if h : j.1 + 1 < m + 1 then ((m - j.1 : ℕ) : F) * (c * f ⟨j.1 + 1, h⟩) else 0) =
      c * (if h : j.1 + 1 < m + 1 then ((m - j.1 : ℕ) : F) * f ⟨j.1 + 1, h⟩ else 0)
    split_ifs <;> ring

/-- Lowering operator `y`: sends `v_i ↦ (i + 1) v_{i+1}` (coordinate `(y · f)_j = j f_{j-1}`). -/
def yOp (F : Type*) [CommRing F] (m : ℕ) : Module.End F (HumphreysVm F m) where
  toFun f j := if h : 0 < j.1 then (j.1 : F) * f ⟨j.1 - 1, by omega⟩ else 0
  map_add' f g := by
    funext j
    change (if h : 0 < j.1 then (j.1 : F) * (f ⟨j.1 - 1, by omega⟩ + g ⟨j.1 - 1, by omega⟩) else 0) =
      (if h : 0 < j.1 then (j.1 : F) * f ⟨j.1 - 1, by omega⟩ else 0) +
      (if h : 0 < j.1 then (j.1 : F) * g ⟨j.1 - 1, by omega⟩ else 0)
    split_ifs <;> ring
  map_smul' c f := by
    funext j
    change (if h : 0 < j.1 then (j.1 : F) * (c * f ⟨j.1 - 1, by omega⟩) else 0) =
      c * (if h : 0 < j.1 then (j.1 : F) * f ⟨j.1 - 1, by omega⟩ else 0)
    split_ifs <;> ring

/-- Cartan operator `h`: sends `v_i ↦ (m - 2i) v_i`. -/
def hOp (F : Type*) [CommRing F] (m : ℕ) : Module.End F (HumphreysVm F m) where
  toFun f j := ((m : F) - 2 * (j.1 : F)) * f j
  map_add' f g := by
    funext j
    change ((m : F) - 2 * (j.1 : F)) * (f j + g j) =
      ((m : F) - 2 * (j.1 : F)) * f j + ((m : F) - 2 * (j.1 : F)) * g j
    ring
  map_smul' c f := by
    funext j
    change ((m : F) - 2 * (j.1 : F)) * (c * f j) =
      c * (((m : F) - 2 * (j.1 : F)) * f j)
    ring

@[simp] theorem xOp_apply (f : HumphreysVm F m) (j : Fin (m + 1)) :
    xOp F m f j = if h : j.1 + 1 < m + 1 then ((m - j.1 : ℕ) : F) * f ⟨j.1 + 1, h⟩ else 0 := rfl

@[simp] theorem yOp_apply (f : HumphreysVm F m) (j : Fin (m + 1)) :
    yOp F m f j = if h : 0 < j.1 then (j.1 : F) * f ⟨j.1 - 1, by omega⟩ else 0 := rfl

@[simp] theorem hOp_apply (f : HumphreysVm F m) (j : Fin (m + 1)) :
    hOp F m f j = ((m : F) - 2 * (j.1 : F)) * f j := rfl

theorem lie_xOp_yOp (F : Type*) [CommRing F] (m : ℕ) :
    ⁅xOp F m, yOp F m⁆ = hOp F m := by
  apply LinearMap.ext; intro f; funext j
  change (xOp F m (yOp F m f) j) - (yOp F m (xOp F m f) j) = hOp F m f j
  simp only [xOp_apply, yOp_apply, hOp_apply]
  by_cases hj0 : 0 < j.1 <;> by_cases hjm : j.1 + 1 < m + 1
  · simp only [hj0, hjm, ↓reduceDIte, Nat.add_sub_cancel]
    have h1 : 0 < j.1 + 1 := by omega
    have h2 : j.1 - 1 + 1 < m + 1 := by omega
    have h3 : (⟨j.1 - 1 + 1, h2⟩ : Fin (m + 1)) = j := Fin.ext (show j.1 - 1 + 1 = j.1 by omega)
    simp only [h1, h2, ↓reduceDIte, h3]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; rw [Nat.cast_sub (by omega)]; ring
  · have hjeq : j.1 = m := by omega
    simp only [hj0, hjm, ↓reduceDIte, zero_sub]
    have h2 : j.1 - 1 + 1 < m + 1 := by omega
    have h3 : (⟨j.1 - 1 + 1, h2⟩ : Fin (m + 1)) = j := Fin.ext (show j.1 - 1 + 1 = j.1 by omega)
    simp only [h2, ↓reduceDIte, h3]
    rw [hjeq, show m - (m - 1) = 1 by omega]; push_cast; ring
  · have hjeq : j.1 = 0 := by omega
    simp only [hj0, hjm, ↓reduceDIte, sub_zero]
    have h1 : 0 < j.1 + 1 := by omega
    have h3 : (⟨j.1 + 1 - 1, by omega⟩ : Fin (m + 1)) = j := Fin.ext (show j.1 + 1 - 1 = j.1 by omega)
    simp only [h1, ↓reduceDIte, h3]
    rw [hjeq]; simp
  · have hm0 : m = 0 := by omega
    have hjeq : j.1 = 0 := by omega
    simp [hm0, hjeq]

theorem lie_hOp_xOp (F : Type*) [CommRing F] (m : ℕ) :
    ⁅hOp F m, xOp F m⁆ = (2 : F) • xOp F m := by
  apply LinearMap.ext; intro f; funext j
  change hOp F m (xOp F m f) j - xOp F m (hOp F m f) j = 2 * xOp F m f j
  simp only [xOp_apply, hOp_apply]
  split_ifs with hjm
  · push_cast; ring
  · ring

theorem lie_hOp_yOp (F : Type*) [CommRing F] (m : ℕ) :
    ⁅hOp F m, yOp F m⁆ = -((2 : F) • yOp F m) := by
  apply LinearMap.ext; intro f; funext j
  change hOp F m (yOp F m f) j - yOp F m (hOp F m f) j = -(2 * yOp F m f j)
  simp only [yOp_apply, hOp_apply]
  split_ifs with hj0
  · rw [Nat.cast_sub (by omega)]; push_cast; ring
  · ring

/-- The explicit `sl(2, F)`-representation on `HumphreysVm F m` (valid over any commutative ring). -/
noncomputable def rep (F : Type*) [CommRing F] (m : ℕ) : Sl2 F →ₗ⁅F⁆ Module.End F (HumphreysVm F m) :=
  sl2RepOfOps (xOp F m) (yOp F m) (hOp F m) (lie_xOp_yOp F m) (lie_hOp_xOp F m) (lie_hOp_yOp F m)

noncomputable instance : LieRingModule (Sl2 F) (HumphreysVm F m) :=
  LieRingModule.compLieHom (HumphreysVm F m) (rep F m)
noncomputable instance : LieModule F (Sl2 F) (HumphreysVm F m) :=
  LieModule.compLieHom (HumphreysVm F m) (rep F m)

theorem h_basisVec (i : Fin (m + 1)) :
    ⁅sl2H F, basisVec F m i⁆ = ((m : F) - 2 * (i.1 : F)) • basisVec F m i := by
  change rep F m (sl2H F) (basisVec F m i) = _
  rw [rep, sl2RepOfOps_sl2H]
  funext j; simp only [hOp_apply, smul_apply, basisVec_apply]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

theorem y_basisVec (i : Fin (m + 1)) :
    ⁅sl2Y F, basisVec F m i⁆ =
      if h : i.1 + 1 < m + 1 then ((i.1 + 1 : ℕ) : F) • basisVec F m ⟨i.1 + 1, h⟩ else 0 := by
  change rep F m (sl2Y F) (basisVec F m i) = _
  rw [rep, sl2RepOfOps_sl2Y]
  funext j; simp only [yOp_apply]
  by_cases hi : i.1 + 1 < m + 1
  · rw [dite_eq_left hi]
    simp only [smul_apply, basisVec_apply]
    by_cases hj0 : 0 < j.1
    · rw [dite_eq_left hj0]
      by_cases hjeq : j = ⟨i.1 + 1, hi⟩
      · subst hjeq; simp
      · have hne : (⟨j.1 - 1, by omega⟩ : Fin (m + 1)) ≠ i := fun h => hjeq (Fin.ext (by
          have hv : j.1 - 1 = i.1 := congrArg Fin.val h; exact show j.1 = i.1 + 1 by omega))
        simp [hne, hjeq]
    · rw [dite_eq_right hj0]
      have hne : j ≠ ⟨i.1 + 1, hi⟩ := fun h => by
        have hv : j.1 = i.1 + 1 := congrArg Fin.val h; omega
      simp [hne]
  · rw [dite_eq_right hi]
    simp only [zero_apply, basisVec_apply]
    by_cases hj0 : 0 < j.1
    · rw [dite_eq_left hj0]
      have hne : (⟨j.1 - 1, by omega⟩ : Fin (m + 1)) ≠ i := fun h => by
        have hv : j.1 - 1 = i.1 := congrArg Fin.val h; omega
      simp [hne]
    · rw [dite_eq_right hj0]

theorem x_basisVec (i : Fin (m + 1)) :
    ⁅sl2X F, basisVec F m i⁆ =
      if h : 0 < i.1 then ((m - i.1 + 1 : ℕ) : F) • basisVec F m ⟨i.1 - 1, by omega⟩ else 0 := by
  change rep F m (sl2X F) (basisVec F m i) = _
  rw [rep, sl2RepOfOps_sl2X]
  funext j; simp only [xOp_apply]
  by_cases hi0 : 0 < i.1
  · rw [dite_eq_left hi0]
    simp only [smul_apply, basisVec_apply]
    by_cases hjm : j.1 + 1 < m + 1
    · rw [dite_eq_left hjm]
      by_cases hjeq : j = ⟨i.1 - 1, by omega⟩
      · have hjv : j.1 = i.1 - 1 := congrArg Fin.val hjeq
        have h1 : (⟨j.1 + 1, hjm⟩ : Fin (m + 1)) = i := Fin.ext (show j.1 + 1 = i.1 by omega)
        have h2 : m - j.1 = m - i.1 + 1 := by omega
        rw [h1, h2, hjeq]; simp
      · have hne : (⟨j.1 + 1, hjm⟩ : Fin (m + 1)) ≠ i := fun h => hjeq (Fin.ext (by
          have hv : j.1 + 1 = i.1 := congrArg Fin.val h; exact show j.1 = i.1 - 1 by omega))
        simp [hne, hjeq]
    · rw [dite_eq_right hjm]
      have hne : j ≠ ⟨i.1 - 1, by omega⟩ := fun h => by
        have hv : j.1 = i.1 - 1 := congrArg Fin.val h; omega
      simp [hne]
  · rw [dite_eq_right hi0]
    simp only [zero_apply, basisVec_apply]
    by_cases hjm : j.1 + 1 < m + 1
    · rw [dite_eq_left hjm]
      have hne : (⟨j.1 + 1, hjm⟩ : Fin (m + 1)) ≠ i := fun h => by
        have hv : j.1 + 1 = i.1 := congrArg Fin.val h; omega
      simp [hne]
    · rw [dite_eq_right hjm]

/-- Helper: Irreducibility of `HumphreysVm F m` whenever `1, …, m` are all nonzero in `F`
(covers BOTH `CharZero F` for all `m` AND `CharP F p` for all `m < p`, including `p = 2, m = 1`!). -/
theorem isIrreducible_of_natCast_ne_zero {F : Type*} [Field F] (m : ℕ)
    (hcast : ∀ k : ℕ, 1 ≤ k → k ≤ m → (k : F) ≠ 0) :
    LieModule.IsIrreducible F (Sl2 F) (HumphreysVm F m) := by
  have hnt : Nontrivial (HumphreysVm F m) :=
    nontrivial_of_ne (basisVec F m 0) 0 fun h => by
      have h0 := congrFun h (0 : Fin (m + 1)); simp at h0
  apply LieModule.IsIrreducible.mk
  intro N hN
  -- Pick any nonzero `w ∈ N`, and let `k` be the largest index with `w k ≠ 0`!
  obtain ⟨w, hwN, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    ((LieSubmodule.toSubmodule_eq_bot N).not.mpr hN)
  have hex : ∃ i : Fin (m + 1), w i ≠ 0 := by
    by_contra hall; push Not at hall; exact hw0 (funext hall)
  classical
  let supp := Finset.univ.filter (fun i : Fin (m + 1) => w i ≠ 0)
  have hsupp_ne : supp.Nonempty := by
    rcases hex with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let k : Fin (m + 1) := supp.max' hsupp_ne
  have hwk : w k ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem supp hsupp_ne)).2
  have hw_gt : ∀ j : Fin (m + 1), k < j → w j = 0 := fun j hkj => by
    by_contra hne
    exact not_lt.mpr (Finset.le_max' supp j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)) hkj
  -- Compute `(xOp^r w)` inductively: for `r ≤ k.1`, `(xOp^r w) j = 0` for `j > k - r`, and at `k - r` it is nonzero!
  have hpow_mem : ∀ r : ℕ, (xOp F m ^ r) w ∈ N := by
    intro r; induction r with
    | zero => exact hwN
    | succ r ih =>
      rw [pow_succ', mul_apply_eq_comp]
      have hx_eq : xOp F m ((xOp F m ^ r) w) = ⁅sl2X F, (xOp F m ^ r) w⁆ := by
        change xOp F m _ = rep F m (sl2X F) _
        rw [rep, sl2RepOfOps_sl2X]
      rw [hx_eq]
      exact N.lie_mem (x := sl2X F) ih
  have hpow_prop : ∀ r : ℕ, r ≤ k.1 →
      ((xOp F m ^ r) w ⟨k.1 - r, by omega⟩ ≠ 0) ∧
      (∀ j : Fin (m + 1), k.1 - r < j.1 → (xOp F m ^ r) w j = 0) := by
    intro r
    induction r with
    | zero =>
      intro _; simpa using ⟨hwk, fun j hj => hw_gt j hj⟩
    | succ r ih =>
      intro hrk
      obtain ⟨hne, hzero⟩ := ih (by omega)
      constructor
      · rw [pow_succ', mul_apply_eq_comp, xOp_apply]
        have hlt : k.1 - (r + 1) + 1 < m + 1 := by omega
        rw [dite_eq_left hlt]
        have heq : (⟨k.1 - (r + 1) + 1, hlt⟩ : Fin (m + 1)) = ⟨k.1 - r, by omega⟩ :=
          Fin.ext (show k.1 - (r + 1) + 1 = k.1 - r by omega)
        rw [heq]
        refine mul_ne_zero (hcast (m - (k.1 - (r + 1))) (by omega) (by omega)) hne
      · intro j hj
        rw [pow_succ', mul_apply_eq_comp, xOp_apply]
        by_cases hjm : j.1 + 1 < m + 1
        · rw [dite_eq_left hjm, hzero ⟨j.1 + 1, hjm⟩ (show k.1 - r < j.1 + 1 by omega), mul_zero]
        · rw [dite_eq_right hjm]
  obtain ⟨h0ne, h0gt⟩ := hpow_prop k.1 le_rfl
  have hv0_mem : basisVec F m 0 ∈ N := by
    have hu := hpow_mem k.1
    have hueq : (xOp F m ^ k.1) w = ((xOp F m ^ k.1) w 0) • basisVec F m 0 := by
      funext j
      by_cases hj : j = 0
      · subst hj; simp
      · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
        rw [h0gt j (by omega)]; simp [hj]
    rw [hueq] at hu
    have hc0 : (xOp F m ^ k.1) w 0 ≠ 0 := by simpa using h0ne
    have hsm := N.smul_mem (((xOp F m ^ k.1) w 0)⁻¹) hu
    rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at hsm
  -- From `v_0 ∈ N`, applying `y` repeatedly yields `v_i ∈ N` for all `i : Fin (m + 1)`!
  have hvi_mem : ∀ i : Fin (m + 1), basisVec F m i ∈ N := by
    intro ⟨i, hi⟩
    induction i with
    | zero => exact hv0_mem
    | succ i ih =>
      have hy := N.lie_mem (x := sl2Y F) (ih (by omega))
      rw [y_basisVec, dite_eq_left hi] at hy
      have hne : ((i + 1 : ℕ) : F) ≠ 0 := hcast (i + 1) (by omega) (by omega)
      have hsm := N.smul_mem (((i + 1 : ℕ) : F)⁻¹) hy
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsm
  rw [eq_top_iff]; intro u _
  have hu_eq : u = ∑ i : Fin (m + 1), u i • basisVec F m i := by
    funext j; rw [sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Ne.symm hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hu_eq]
  exact sum_mem fun i _ => N.smul_mem (u i) (hvi_mem i)

end HumphreysVm

/-- **Exercise 7.3** (Humphreys p. 34): Formulas (a)–(c) of Lemma 7.2 define a well-defined
`(m + 1)`-dimensional irreducible `sl(2, F)`-module `HumphreysVm F m` for every `m ≥ 0`
(`CharZero F`). -/
theorem exercise_7_3 {F : Type*} [Field F] [CharZero F] (m : ℕ) :
    Module.finrank F (HumphreysVm F m) = m + 1 ∧
    LieModule.IsIrreducible F (Sl2 F) (HumphreysVm F m) ∧
    (∀ i : Fin (m + 1),
      ⁅sl2H F, HumphreysVm.basisVec F m i⁆ = ((m : F) - 2 * (i.1 : F)) • HumphreysVm.basisVec F m i) ∧
    (∀ i : Fin (m + 1),
      ⁅sl2Y F, HumphreysVm.basisVec F m i⁆ =
        if h : i.1 + 1 < m + 1 then ((i.1 + 1 : ℕ) : F) • HumphreysVm.basisVec F m ⟨i.1 + 1, h⟩ else 0) ∧
    (∀ i : Fin (m + 1),
      ⁅sl2X F, HumphreysVm.basisVec F m i⁆ =
        if h : 0 < i.1 then ((m - i.1 + 1 : ℕ) : F) • HumphreysVm.basisVec F m ⟨i.1 - 1, by omega⟩ else 0) :=
  ⟨by change Module.finrank F (Fin (m + 1) → F) = m + 1; simp,
   HumphreysVm.isIrreducible_of_natCast_ne_zero m (fun k hk _ => Nat.cast_ne_zero.mpr (by omega)),
   HumphreysVm.h_basisVec, HumphreysVm.y_basisVec, HumphreysVm.x_basisVec⟩

/-! ### Exercise 7.4 — Polynomial derivation realization on `F[X, Y]` -/

/-- The derivation `D_x = X ∂/∂Y` on `F[X, Y] = MvPolynomial (Fin 2) F` (representing `sl2X`). -/
noncomputable def polyXOp (F : Type*) [CommRing F] : Module.End F (MvPolynomial (Fin 2) F) :=
  ((MvPolynomial.X (R := F) (0 : Fin 2)) • MvPolynomial.pderiv (R := F) (1 : Fin 2)).toLinearMap

/-- The derivation `D_y = Y ∂/∂X` on `F[X, Y] = MvPolynomial (Fin 2) F` (representing `sl2Y`). -/
noncomputable def polyYOp (F : Type*) [CommRing F] : Module.End F (MvPolynomial (Fin 2) F) :=
  ((MvPolynomial.X (R := F) (1 : Fin 2)) • MvPolynomial.pderiv (R := F) (0 : Fin 2)).toLinearMap

/-- The derivation `D_h = X ∂/∂X - Y ∂/∂Y` on `F[X, Y] = MvPolynomial (Fin 2) F` (representing `sl2H`). -/
noncomputable def polyHOp (F : Type*) [CommRing F] : Module.End F (MvPolynomial (Fin 2) F) :=
  ((MvPolynomial.X (R := F) (0 : Fin 2)) • MvPolynomial.pderiv (R := F) (0 : Fin 2) -
    (MvPolynomial.X (R := F) (1 : Fin 2)) • MvPolynomial.pderiv (R := F) (1 : Fin 2)).toLinearMap

theorem polyXOp_apply {F : Type*} [CommRing F] (p : MvPolynomial (Fin 2) F) :
    polyXOp F p = MvPolynomial.X 0 * MvPolynomial.pderiv 1 p := rfl

theorem polyYOp_apply {F : Type*} [CommRing F] (p : MvPolynomial (Fin 2) F) :
    polyYOp F p = MvPolynomial.X 1 * MvPolynomial.pderiv 0 p := rfl

theorem polyHOp_apply {F : Type*} [CommRing F] (p : MvPolynomial (Fin 2) F) :
    polyHOp F p = MvPolynomial.X 0 * MvPolynomial.pderiv 0 p - MvPolynomial.X 1 * MvPolynomial.pderiv 1 p := rfl

theorem poly_ops_leibniz {F : Type*} [CommRing F] (p q : MvPolynomial (Fin 2) F) :
    polyXOp F (p * q) = polyXOp F p * q + p * polyXOp F q ∧
    polyYOp F (p * q) = polyYOp F p * q + p * polyYOp F q ∧
    polyHOp F (p * q) = polyHOp F p * q + p * polyHOp F q := by
  refine ⟨?_, ?_, ?_⟩
  · simp [polyXOp_apply, Derivation.leibniz]; ring
  · simp [polyYOp_apply, Derivation.leibniz]; ring
  · simp [polyHOp_apply, Derivation.leibniz]; ring

theorem poly_ops_monomial {F : Type*} [CommRing F] (a b : ℕ) :
    polyXOp F (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) =
      (b : F) • (MvPolynomial.X 0 ^ (a + 1) * MvPolynomial.X 1 ^ (b - 1)) ∧
    polyYOp F (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) =
      (a : F) • (MvPolynomial.X 0 ^ (a - 1) * MvPolynomial.X 1 ^ (b + 1)) ∧
    polyHOp F (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) =
      ((a : F) - (b : F)) • (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) := by
  have hdx0 : MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X (0 : Fin 2) ^ a : MvPolynomial (Fin 2) F) =
      (a : F) • MvPolynomial.X 0 ^ (a - 1) := by
    simp only [Derivation.leibniz_pow, MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one,
      Algebra.smul_def, map_natCast, eq_natCast]
  have hdx1 : MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X (1 : Fin 2) ^ b : MvPolynomial (Fin 2) F) = 0 := by
    simp only [Derivation.leibniz_pow, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
      smul_zero]
  have hdy0 : MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X (0 : Fin 2) ^ a : MvPolynomial (Fin 2) F) = 0 := by
    simp only [Derivation.leibniz_pow, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
      smul_zero]
  have hdy1 : MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X (1 : Fin 2) ^ b : MvPolynomial (Fin 2) F) =
      (b : F) • MvPolynomial.X 1 ^ (b - 1) := by
    simp only [Derivation.leibniz_pow, MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one,
      Algebra.smul_def, map_natCast, eq_natCast]
  refine ⟨?_, ?_, ?_⟩
  · rw [polyXOp_apply, Derivation.leibniz, hdy0, hdy1, smul_zero, add_zero, smul_eq_mul,
      Algebra.smul_def, Algebra.smul_def, pow_succ]; ring
  · rw [polyYOp_apply, Derivation.leibniz, hdx0, hdx1, smul_zero, zero_add, smul_eq_mul,
      Algebra.smul_def, Algebra.smul_def, pow_succ]; ring
  · rw [polyHOp_apply, Derivation.leibniz, Derivation.leibniz, hdx0, hdx1, hdy0, hdy1]
    simp only [smul_eq_mul, Algebra.smul_def, map_sub]
    cases a with
    | zero =>
      cases b with
      | zero => simp
      | succ b => simp [pow_succ]; ring
    | succ a =>
      cases b with
      | zero => simp [pow_succ]; ring
      | succ b => simp [pow_succ]; ring

theorem poly_ops_sl2_relations (F : Type*) [CommRing F] :
    ⁅polyXOp F, polyYOp F⁆ = polyHOp F ∧
    ⁅polyHOp F, polyXOp F⁆ = (2 : F) • polyXOp F ∧
    ⁅polyHOp F, polyYOp F⁆ = -((2 : F) • polyYOp F) := by
  -- Two derivations (or commutators of derivations) agree on `F[X, Y]` iff they agree on `X^a Y^b`!
  have hmon : ∀ (L1 L2 : Module.End F (MvPolynomial (Fin 2) F)),
      (∀ a b : ℕ, L1 (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) =
        L2 (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b)) → L1 = L2 := by
    intro L1 L2 h
    apply LinearMap.ext; intro p
    induction p using MvPolynomial.induction_on' with
    | monomial d c =>
      have hdm : MvPolynomial.monomial d c =
          c • (MvPolynomial.X (0 : Fin 2) ^ (d 0) * MvPolynomial.X (1 : Fin 2) ^ (d 1)) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
          Algebra.smul_def, MvPolynomial.algebraMap_eq]
      rw [hdm, map_smul, map_smul, h (d 0) (d 1)]
    | add p q hp hq => rw [map_add, map_add, hp, hq]
  refine ⟨hmon _ _ fun a b => ?_, hmon _ _ fun a b => ?_, hmon _ _ fun a b => ?_⟩
  · change polyXOp F (polyYOp F _) - polyYOp F (polyXOp F _) = polyHOp F _
    rw [(poly_ops_monomial a b).2.1, (poly_ops_monomial a b).1, (poly_ops_monomial a b).2.2,
      map_smul, map_smul, (poly_ops_monomial (a - 1) (b + 1)).1, (poly_ops_monomial (a + 1) (b - 1)).2.1,
      smul_smul, smul_smul]
    cases a with
    | zero =>
      cases b with
      | zero => simp
      | succ b => simp only [Nat.cast_zero, zero_mul, zero_smul, zero_sub, zero_add,
          Nat.add_sub_cancel, ← neg_smul]; congr 1; push_cast; ring
    | succ a =>
      cases b with
      | zero => simp
      | succ b => simp [← sub_smul]; congr 1; ring
  · rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
      mul_apply_eq_comp, LinearMap.smul_apply]
    rw [(poly_ops_monomial a b).1, (poly_ops_monomial a b).2.2, map_smul, map_smul,
      (poly_ops_monomial (a + 1) (b - 1)).2.2, (poly_ops_monomial a b).1, smul_smul, smul_smul,
      smul_smul, ← sub_smul]
    cases b with
    | zero => simp
    | succ b => congr 1; push_cast; ring
  · rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
      mul_apply_eq_comp, LinearMap.neg_apply, LinearMap.smul_apply]
    rw [(poly_ops_monomial a b).2.1, (poly_ops_monomial a b).2.2, map_smul, map_smul,
      (poly_ops_monomial (a - 1) (b + 1)).2.2, (poly_ops_monomial a b).2.1, smul_smul, smul_smul,
      smul_smul, ← sub_smul, ← neg_smul]
    cases a with
    | zero => simp
    | succ a => congr 1; push_cast; ring

/-- The derivation representation of `sl(2, F)` on `MvPolynomial (Fin 2) F` (Exercise 7.4). -/
noncomputable def polySl2Rep (F : Type*) [CommRing F] :
    Sl2 F →ₗ⁅F⁆ Module.End F (MvPolynomial (Fin 2) F) :=
  sl2RepOfOps (polyXOp F) (polyYOp F) (polyHOp F)
    (poly_ops_sl2_relations F).1 (poly_ops_sl2_relations F).2.1 (poly_ops_sl2_relations F).2.2

/-- The degree-`m` homogeneous polynomial `sl(2, F)`-submodule `R_m ⊆ F[X, Y]` (Exercises 7.4 & 7.5). -/
noncomputable def polyHomogSubmodule (F : Type*) [Field F] (m : ℕ) :
    letI : LieRingModule (Sl2 F) (MvPolynomial (Fin 2) F) :=
      LieRingModule.compLieHom (MvPolynomial (Fin 2) F) (polySl2Rep F)
    letI : LieModule F (Sl2 F) (MvPolynomial (Fin 2) F) :=
      LieModule.compLieHom (MvPolynomial (Fin 2) F) (polySl2Rep F)
    LieSubmodule F (Sl2 F) (MvPolynomial (Fin 2) F) :=
  letI : LieRingModule (Sl2 F) (MvPolynomial (Fin 2) F) :=
    LieRingModule.compLieHom (MvPolynomial (Fin 2) F) (polySl2Rep F)
  letI : LieModule F (Sl2 F) (MvPolynomial (Fin 2) F) :=
    LieModule.compLieHom (MvPolynomial (Fin 2) F) (polySl2Rep F)
  { MvPolynomial.homogeneousSubmodule (Fin 2) F m with
    lie_mem := fun {z p} hp => by
      have hpres_mon : ∀ (D : Module.End F (MvPolynomial (Fin 2) F)),
          (∀ a b : ℕ, a + b = m → D (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) ∈
            MvPolynomial.homogeneousSubmodule (Fin 2) F m) →
          ∀ q ∈ MvPolynomial.homogeneousSubmodule (Fin 2) F m,
            D q ∈ MvPolynomial.homogeneousSubmodule (Fin 2) F m := by
        intro D hD q hq
        rw [q.as_sum, map_sum]
        refine sum_mem fun d hd => ?_
        have hdeg : d 0 + d 1 = m := by
          have := hq (MvPolynomial.mem_support_iff.mp hd)
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
        have hdm : MvPolynomial.monomial d (q.coeff d) =
            q.coeff d • (MvPolynomial.X (0 : Fin 2) ^ (d 0) * MvPolynomial.X (1 : Fin 2) ^ (d 1)) := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
            Algebra.smul_def, MvPolynomial.algebraMap_eq]
        rw [hdm, map_smul]
        exact Submodule.smul_mem _ _ (hD (d 0) (d 1) hdeg)
      have hmon_mem : ∀ a b : ℕ, a + b = m →
          (MvPolynomial.X (0 : Fin 2) ^ a * MvPolynomial.X (1 : Fin 2) ^ b : MvPolynomial (Fin 2) F) ∈
            MvPolynomial.homogeneousSubmodule (Fin 2) F m := by
        intro a b hab
        rw [MvPolynomial.mem_homogeneousSubmodule]
        have h1 : (MvPolynomial.X (0 : Fin 2) ^ a : MvPolynomial (Fin 2) F).IsHomogeneous a := by
          simpa using (MvPolynomial.isHomogeneous_X F (0 : Fin 2)).pow a
        have h2 : (MvPolynomial.X (1 : Fin 2) ^ b : MvPolynomial (Fin 2) F).IsHomogeneous b := by
          simpa using (MvPolynomial.isHomogeneous_X F (1 : Fin 2)).pow b
        simpa [hab] using h1.mul h2
      have hX : polyXOp F p ∈ MvPolynomial.homogeneousSubmodule (Fin 2) F m :=
        hpres_mon (polyXOp F) (fun a b hab => by
          rw [(poly_ops_monomial a b).1]
          cases b with
          | zero => simp
          | succ b => exact Submodule.smul_mem _ _ (hmon_mem (a + 1) b (by omega))) p hp
      have hY : polyYOp F p ∈ MvPolynomial.homogeneousSubmodule (Fin 2) F m :=
        hpres_mon (polyYOp F) (fun a b hab => by
          rw [(poly_ops_monomial a b).2.1]
          cases a with
          | zero => simp
          | succ a => exact Submodule.smul_mem _ _ (hmon_mem a (b + 1) (by omega))) p hp
      have hH : polyHOp F p ∈ MvPolynomial.homogeneousSubmodule (Fin 2) F m :=
        hpres_mon (polyHOp F) (fun a b hab => by
          rw [(poly_ops_monomial a b).2.2]
          exact Submodule.smul_mem _ _ (hmon_mem a b hab)) p hp
      have hz := ((TauCeti.slFinTwoBasis F).sum_repr z).symm
      rw [hz, sum_lie, Fin.sum_univ_three]
      refine (MvPolynomial.homogeneousSubmodule (Fin 2) F m).add_mem
        ((MvPolynomial.homogeneousSubmodule (Fin 2) F m).add_mem ?_ ?_) ?_
      · rw [smul_lie]; exact Submodule.smul_mem _ _ (by
          change polySl2Rep F (TauCeti.slFinTwoBasis F 0) p ∈ _
          rw [slFinTwoBasis_zero_eq_sl2X, polySl2Rep, sl2RepOfOps_sl2X]; exact hX)
      · rw [smul_lie]; exact Submodule.smul_mem _ _ (by
          change polySl2Rep F (TauCeti.slFinTwoBasis F 1) p ∈ _
          rw [slFinTwoBasis_one_eq_sl2Y, polySl2Rep, sl2RepOfOps_sl2Y]; exact hY)
      · rw [smul_lie]; exact Submodule.smul_mem _ _ (by
          change polySl2Rep F (TauCeti.slFinTwoBasis F 2) p ∈ _
          rw [slFinTwoBasis_two_eq_sl2H, polySl2Rep, sl2RepOfOps_sl2H]; exact hH) }

/-- Helper: Basis `i ↦ X^{m - i} Y^i` of `MvPolynomial.homogeneousSubmodule (Fin 2) F m`, and
irreducibility of `polyHomogSubmodule F m` whenever `1, …, m` are nonzero in `F`! -/
theorem polyHomogSubmodule_isIrreducible_of_natCast_ne_zero {F : Type*} [Field F] (m : ℕ)
    (hcast : ∀ k : ℕ, 1 ≤ k → k ≤ m → (k : F) ≠ 0) :
    letI : LieRingModule (Sl2 F) (MvPolynomial (Fin 2) F) :=
      LieRingModule.compLieHom (MvPolynomial (Fin 2) F) (polySl2Rep F)
    letI : LieModule F (Sl2 F) (MvPolynomial (Fin 2) F) :=
      LieModule.compLieHom (MvPolynomial (Fin 2) F) (polySl2Rep F)
    Module.finrank F (polyHomogSubmodule F m) = m + 1 ∧
    LieModule.IsIrreducible F (Sl2 F) (polyHomogSubmodule F m) := by
  let _ : LieRingModule (Sl2 F) (MvPolynomial (Fin 2) F) :=
    LieRingModule.compLieHom (MvPolynomial (Fin 2) F) (polySl2Rep F)
  let _ : LieModule F (Sl2 F) (MvPolynomial (Fin 2) F) :=
    LieModule.compLieHom (MvPolynomial (Fin 2) F) (polySl2Rep F)
  have hfac_ne : ∀ r : ℕ, r ≤ m → (r.factorial : F) ≠ 0 := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      rw [Nat.factorial_succ, Nat.cast_mul]
      exact mul_ne_zero (hcast (r + 1) (by omega) hr) (ih (by omega))
  have hch_ne : ∀ i : Fin (m + 1), ((m.choose i.1 : ℕ) : F) ≠ 0 := by
    intro i
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ i.2)
    have hF : ((m.choose i.1 : ℕ) : F) * (i.1.factorial : F) * ((m - i.1).factorial : F) = (m.factorial : F) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, h]
    intro h0; rw [h0, zero_mul, zero_mul] at hF
    exact hfac_ne m le_rfl hF.symm
  let mon : Fin (m + 1) → MvPolynomial (Fin 2) F :=
    fun i => MvPolynomial.X 0 ^ (m - i.1) * MvPolynomial.X 1 ^ i.1
  have hmon_mem : ∀ i : Fin (m + 1), mon i ∈ polyHomogSubmodule F m := fun i => by
    change (MvPolynomial.X (0 : Fin 2) ^ (m - i.1) * MvPolynomial.X (1 : Fin 2) ^ i.1).IsHomogeneous m
    have h1 : (MvPolynomial.X (0 : Fin 2) ^ (m - i.1) : MvPolynomial (Fin 2) F).IsHomogeneous (m - i.1) := by
      simpa using (MvPolynomial.isHomogeneous_X F (0 : Fin 2)).pow (m - i.1)
    have h2 : (MvPolynomial.X (1 : Fin 2) ^ i.1 : MvPolynomial (Fin 2) F).IsHomogeneous i.1 := by
      simpa using (MvPolynomial.isHomogeneous_X F (1 : Fin 2)).pow i.1
    simpa [Nat.sub_add_cancel (Nat.le_of_lt_succ i.2)] using h1.mul h2
  have hmon_coeff : ∀ i j : Fin (m + 1),
      (mon i).coeff (Finsupp.single 0 (m - j.1) + Finsupp.single 1 j.1) =
        if i = j then 1 else 0 := fun i j => by
    have hmon_eq : mon i = MvPolynomial.monomial (Finsupp.single 0 (m - i.1) + Finsupp.single 1 i.1) (1 : F) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
      simp [mon]
    rw [hmon_eq, MvPolynomial.coeff_monomial]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : Finsupp.single (0 : Fin 2) (m - i.1) + Finsupp.single 1 i.1 ≠
          Finsupp.single (0 : Fin 2) (m - j.1) + Finsupp.single 1 j.1 := by
        intro heq
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
        simp at this; exact hij (Fin.ext this)
      rw [ite_eq_right hne, ite_eq_right hij]
  let φLin : HumphreysVm F m →ₗ[F] polyHomogSubmodule F m :=
    { toFun := fun f => ⟨∑ i : Fin (m + 1), (f i * ((m.choose i.1 : ℕ) : F)) • mon i,
        sum_mem fun i _ => Submodule.smul_mem _ _ (hmon_mem i)⟩
      map_add' := fun f g => by
        apply Subtype.ext
        change ∑ i : Fin (m + 1), ((f i + g i) * _) • mon i =
          (∑ i : Fin (m + 1), (f i * _) • mon i) + ∑ i : Fin (m + 1), (g i * _) • mon i
        simp only [add_mul, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        apply Subtype.ext
        change ∑ i : Fin (m + 1), ((c * f i) * _) • mon i =
          c • ∑ i : Fin (m + 1), (f i * _) • mon i
        simp only [mul_assoc, ← smul_smul, ← Finset.smul_sum] }
  have hφ_bij : Function.Bijective φLin := by
    constructor
    · intro f g hfg
      funext j
      have h1 := congrArg (fun p : polyHomogSubmodule F m =>
        p.1.coeff (Finsupp.single 0 (m - j.1) + Finsupp.single 1 j.1)) hfg
      simp only [φLin, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_smul, smul_eq_mul, hmon_coeff, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
      exact mul_right_cancel₀ (hch_ne j) h1
    · intro ⟨p, hp⟩
      refine ⟨fun i => p.coeff (Finsupp.single 0 (m - i.1) + Finsupp.single 1 i.1) *
        ((m.choose i.1 : ℕ) : F)⁻¹, Subtype.ext ?_⟩
      change ∑ i : Fin (m + 1),
          ((p.coeff (Finsupp.single 0 (m - i.1) + Finsupp.single 1 i.1) *
            ((m.choose i.1 : ℕ) : F)⁻¹) * ((m.choose i.1 : ℕ) : F)) • mon i = p
      simp_rw [mul_assoc, inv_mul_cancel₀ (hch_ne _), mul_one]
      apply MvPolynomial.ext; intro d
      rw [MvPolynomial.coeff_sum]
      have hmon_eq : ∀ i : Fin (m + 1),
          mon i = MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (m - i.1) + Finsupp.single 1 i.1) (1 : F) := by
        intro i
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
        simp [mon]
      by_cases hdeg : d 0 + d 1 = m
      · let j : Fin (m + 1) := ⟨d 1, by omega⟩
        have hdj : Finsupp.single (0 : Fin 2) (m - j.1) + Finsupp.single 1 j.1 = d := by
          ext k; fin_cases k
          · simp [j]; omega
          · simp [j]
        rw [Finset.sum_eq_single j]
        · rw [MvPolynomial.coeff_smul, smul_eq_mul, hmon_eq j, hdj, MvPolynomial.coeff_monomial,
            ite_eq_left rfl, mul_one]
        · intro i _ hij
          rw [MvPolynomial.coeff_smul, smul_eq_mul, hmon_eq i, MvPolynomial.coeff_monomial]
          have hne : Finsupp.single (0 : Fin 2) (m - i.1) + Finsupp.single 1 i.1 ≠ d := by
            intro heq
            have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
            simp at h1; exact hij (Fin.ext h1)
          rw [ite_eq_right hne, mul_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · have hdp0 : p.coeff d = 0 := by
          by_contra hne
          have hhom := hp hne
          simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hhom
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hhom
          exact hdeg hhom
        rw [hdp0]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [MvPolynomial.coeff_smul, smul_eq_mul, hmon_eq i, MvPolynomial.coeff_monomial]
        have hne : Finsupp.single (0 : Fin 2) (m - i.1) + Finsupp.single 1 i.1 ≠ d := by
          intro heq
          have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
          have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
          simp at h0 h1
          have hi : i.1 ≤ m := Nat.le_of_lt_succ i.2
          omega
        rw [ite_eq_right hne, mul_zero]
  -- Upgrade `φLin` to an `sl(2, F)`-module equivalence `φLie : HumphreysVm F m ≃ₗ⁅F, Sl2 F⁆ polyHomogSubmodule F m`!
  have hchoose_step : ∀ r : ℕ, r < m → (r + 1) * m.choose (r + 1) = m.choose r * (m - r) := by
    intro r hr
    have hfac_pos : 0 < r.factorial * (m - (r + 1)).factorial :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    refine Nat.mul_right_cancel hfac_pos ?_
    have h1 := Nat.choose_mul_factorial_mul_factorial (show r + 1 ≤ m by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show r ≤ m by omega)
    have hsub : m - r = (m - (r + 1)) + 1 := by omega
    calc (r + 1) * m.choose (r + 1) * (r.factorial * (m - (r + 1)).factorial)
        = m.choose (r + 1) * ((r + 1) * r.factorial) * (m - (r + 1)).factorial := by ring
      _ = m.choose (r + 1) * (r + 1).factorial * (m - (r + 1)).factorial := by rw [Nat.factorial_succ]
      _ = m.factorial := h1
      _ = m.choose r * r.factorial * (m - r).factorial := h2.symm
      _ = m.choose r * r.factorial * ((m - (r + 1) + 1) * (m - (r + 1)).factorial) := by
          rw [hsub, Nat.factorial_succ]
      _ = m.choose r * (m - r) * (r.factorial * (m - (r + 1)).factorial) := by rw [← hsub]; ring
  have hφ_basis : ∀ i : Fin (m + 1),
      (φLin (HumphreysVm.basisVec F m i)).1 = ((m.choose i.1 : ℕ) : F) • mon i := by
    intro i
    change ∑ j : Fin (m + 1), (HumphreysVm.basisVec F m i j * ((m.choose j.1 : ℕ) : F)) • mon j = _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hφ_lie : ∀ (z : Sl2 F) (f : HumphreysVm F m), φLin ⁅z, f⁆ = ⁅z, φLin f⁆ := by
    intro z f
    have hX : ∀ i : Fin (m + 1), φLin ⁅sl2X F, HumphreysVm.basisVec F m i⁆ = ⁅sl2X F, φLin (HumphreysVm.basisVec F m i)⁆ := by
      intro i
      apply Subtype.ext
      rw [HumphreysVm.x_basisVec]
      change (φLin _).1 = polySl2Rep F (sl2X F) (φLin (HumphreysVm.basisVec F m i)).1
      unfold polySl2Rep
      rw [sl2RepOfOps_sl2X, hφ_basis i, map_smul, (poly_ops_monomial (m - i.1) i.1).1, smul_smul]
      by_cases hi0 : 0 < i.1
      · rw [dite_eq_left hi0, φLin.map_smul]
        change ((m - i.1 + 1 : ℕ) : F) • (φLin (HumphreysVm.basisVec F m ⟨i.1 - 1, by omega⟩)).1 = _
        rw [hφ_basis, smul_smul]
        have hmon_eq : mon ⟨i.1 - 1, by omega⟩ =
            MvPolynomial.X 0 ^ (m - i.1 + 1) * MvPolynomial.X 1 ^ (i.1 - 1) := by
          simp only [mon, show m - (i.1 - 1) = m - i.1 + 1 by omega]
        rw [hmon_eq]; congr 1
        have hstep := hchoose_step (i.1 - 1) (by omega)
        have hsub1 : i.1 - 1 + 1 = i.1 := by omega
        have hsub2 : m - (i.1 - 1) = m - i.1 + 1 := by omega
        rw [hsub1, hsub2] at hstep
        have hstepF : (i.1 : F) * ((m.choose i.1 : ℕ) : F) =
            ((m.choose (i.1 - 1) : ℕ) : F) * ((m - i.1 + 1 : ℕ) : F) := by
          rw [← Nat.cast_mul, ← Nat.cast_mul, hstep]
        linear_combination -hstepF
      · rw [dite_eq_right hi0, φLin.map_zero]
        have hi_eq : i.1 = 0 := by omega
        change (0 : MvPolynomial (Fin 2) F) = _
        simp [hi_eq]
    have hY : ∀ i : Fin (m + 1), φLin ⁅sl2Y F, HumphreysVm.basisVec F m i⁆ = ⁅sl2Y F, φLin (HumphreysVm.basisVec F m i)⁆ := by
      intro i
      apply Subtype.ext
      rw [HumphreysVm.y_basisVec]
      change (φLin _).1 = polySl2Rep F (sl2Y F) (φLin (HumphreysVm.basisVec F m i)).1
      unfold polySl2Rep
      rw [sl2RepOfOps_sl2Y, hφ_basis i, map_smul, (poly_ops_monomial (m - i.1) i.1).2.1, smul_smul]
      by_cases hi : i.1 + 1 < m + 1
      · rw [dite_eq_left hi, φLin.map_smul]
        change ((i.1 + 1 : ℕ) : F) • (φLin (HumphreysVm.basisVec F m ⟨i.1 + 1, hi⟩)).1 = _
        rw [hφ_basis, smul_smul]
        have hmon_eq : mon ⟨i.1 + 1, hi⟩ =
            MvPolynomial.X 0 ^ (m - i.1 - 1) * MvPolynomial.X 1 ^ (i.1 + 1) := by
          simp only [mon, show m - (i.1 + 1) = m - i.1 - 1 by omega]
        rw [hmon_eq]; congr 1
        have hstep := hchoose_step i.1 (by omega)
        rw [← Nat.cast_mul, ← Nat.cast_mul, hstep]
      · rw [dite_eq_right hi, φLin.map_zero]
        have hi_eq : m - i.1 = 0 := by omega
        change (0 : MvPolynomial (Fin 2) F) = _
        simp [hi_eq]
    have hH : ∀ i : Fin (m + 1), φLin ⁅sl2H F, HumphreysVm.basisVec F m i⁆ = ⁅sl2H F, φLin (HumphreysVm.basisVec F m i)⁆ := by
      intro i
      apply Subtype.ext
      rw [HumphreysVm.h_basisVec, φLin.map_smul]
      change _ • (φLin (HumphreysVm.basisVec F m i)).1 = polySl2Rep F (sl2H F) (φLin (HumphreysVm.basisVec F m i)).1
      unfold polySl2Rep
      rw [sl2RepOfOps_sl2H, hφ_basis i, map_smul, (poly_ops_monomial (m - i.1) i.1).2.2,
        smul_smul, smul_smul]
      congr 1
      rw [Nat.cast_sub (Nat.le_of_lt_succ i.2)]; ring
    have hf_eq : f = ∑ i : Fin (m + 1), f i • HumphreysVm.basisVec F m i := by
      funext j; rw [HumphreysVm.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Ne.symm hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hz_eq := ((TauCeti.slFinTwoBasis F).sum_repr z).symm
    rw [hf_eq, hz_eq]
    simp only [lie_sum, lie_smul, map_sum, map_smul, Fin.sum_univ_three, add_lie, smul_lie,
      map_add, slFinTwoBasis_zero_eq_sl2X, slFinTwoBasis_one_eq_sl2Y, slFinTwoBasis_two_eq_sl2H,
      hX, hY, hH]
  let φLie : HumphreysVm F m ≃ₗ⁅F, Sl2 F⁆ polyHomogSubmodule F m :=
    { LinearEquiv.ofBijective φLin hφ_bij with
      map_lie' := fun {z f} => hφ_lie z f }
  have hfinrank : Module.finrank F (polyHomogSubmodule F m) = m + 1 := by
    rw [← φLie.toLinearEquiv.finrank_eq]
    change Module.finrank F (Fin (m + 1) → F) = m + 1
    simp
  have hirrV : LieModule.IsIrreducible F (Sl2 F) (HumphreysVm F m) :=
    HumphreysVm.isIrreducible_of_natCast_ne_zero m hcast
  have hnt : Nontrivial (polyHomogSubmodule F m) := by
    have := LieModule.nontrivial_of_isIrreducible F (Sl2 F) (HumphreysVm F m)
    obtain ⟨x, hx0⟩ := exists_ne (0 : HumphreysVm F m)
    exact nontrivial_of_ne (φLie x) 0 fun h => hx0 (φLie.injective (h.trans (map_zero φLie).symm))
  refine ⟨hfinrank, LieModule.IsIrreducible.mk fun N hN => ?_⟩
  let N' : LieSubmodule F (Sl2 F) (HumphreysVm F m) := N.comap φLie.toLieModuleHom
  have hN'ne : N' ≠ ⊥ := by
    intro hbot; apply hN; rw [eq_bot_iff]; intro y hy
    have : φLie.symm y ∈ N' := by change φLie (φLie.symm y) ∈ N; rwa [φLie.apply_symm_apply]
    rw [hbot, LieSubmodule.mem_bot] at this
    rw [LieSubmodule.mem_bot]; simpa using congrArg φLie this
  have hN'top : N' = ⊤ := (hirrV.eq_bot_or_eq_top N').resolve_left hN'ne
  rw [eq_top_iff]; intro y _
  have : φLie.symm y ∈ N' := hN'top ▸ trivial
  change φLie (φLie.symm y) ∈ N at this; rwa [φLie.apply_symm_apply] at this

/-- **Exercise 7.4** (Humphreys p. 34): The derivation extension of `sl(2, F)` to `F[X, Y]`
(`polySl2Rep F`) makes `F[X, Y]` an `sl(2, F)`-module; for every `m ≥ 0`, the degree-`m`
homogeneous subspace `polyHomogSubmodule F m` is `sl(2, F)`-invariant of dimension `m + 1` and
irreducible of highest weight `m` (with maximal vector `X^m`). -/
theorem exercise_7_4 {F : Type*} [Field F] [CharZero F] (m : ℕ) :
    letI : LieRingModule (Sl2 F) (MvPolynomial (Fin 2) F) :=
      LieRingModule.compLieHom (MvPolynomial (Fin 2) F) (polySl2Rep F)
    letI : LieModule F (Sl2 F) (MvPolynomial (Fin 2) F) :=
      LieModule.compLieHom (MvPolynomial (Fin 2) F) (polySl2Rep F)
    (∀ (z : Sl2 F) (p q : MvPolynomial (Fin 2) F), ⁅z, p * q⁆ = ⁅z, p⁆ * q + p * ⁅z, q⁆) ∧
    Module.finrank F (polyHomogSubmodule F m) = m + 1 ∧
    LieModule.IsIrreducible F (Sl2 F) (polyHomogSubmodule F m) ∧
    IsMaximalVector (F := F) (⟨MvPolynomial.X 0 ^ m, by
      change (MvPolynomial.X (0 : Fin 2) ^ m : MvPolynomial (Fin 2) F).IsHomogeneous m
      simpa using (MvPolynomial.isHomogeneous_X F (0 : Fin 2)).pow m⟩ : polyHomogSubmodule F m) (m : F) := by
  let _ : LieRingModule (Sl2 F) (MvPolynomial (Fin 2) F) :=
    LieRingModule.compLieHom (MvPolynomial (Fin 2) F) (polySl2Rep F)
  let _ : LieModule F (Sl2 F) (MvPolynomial (Fin 2) F) :=
    LieModule.compLieHom (MvPolynomial (Fin 2) F) (polySl2Rep F)
  obtain ⟨hfin, hirr⟩ := polyHomogSubmodule_isIrreducible_of_natCast_ne_zero (F := F) m
    (fun k hk _ => Nat.cast_ne_zero.mpr (by omega))
  refine ⟨fun z p q => ?_, hfin, hirr, ?_⟩
  · have hz := ((TauCeti.slFinTwoBasis F).sum_repr z).symm
    let c0 := (TauCeti.slFinTwoBasis F).repr z 0
    let c1 := (TauCeti.slFinTwoBasis F).repr z 1
    let c2 := (TauCeti.slFinTwoBasis F).repr z 2
    rw [hz, Fin.sum_univ_three]
    simp only [add_lie, smul_lie, slFinTwoBasis_zero_eq_sl2X, slFinTwoBasis_one_eq_sl2Y,
      slFinTwoBasis_two_eq_sl2H]
    change c0 • polySl2Rep F (sl2X F) (p * q) + c1 • polySl2Rep F (sl2Y F) (p * q) +
        c2 • polySl2Rep F (sl2H F) (p * q) =
      (c0 • polySl2Rep F (sl2X F) p + c1 • polySl2Rep F (sl2Y F) p + c2 • polySl2Rep F (sl2H F) p) * q +
      p * (c0 • polySl2Rep F (sl2X F) q + c1 • polySl2Rep F (sl2Y F) q + c2 • polySl2Rep F (sl2H F) q)
    unfold polySl2Rep
    rw [sl2RepOfOps_sl2X, sl2RepOfOps_sl2Y, sl2RepOfOps_sl2H,
      (poly_ops_leibniz p q).1, (poly_ops_leibniz p q).2.1, (poly_ops_leibniz p q).2.2]
    simp only [smul_add, add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    ring
  · refine ⟨?_, ?_, ?_⟩
    · intro h0
      have hval : (MvPolynomial.X (0 : Fin 2) ^ m : MvPolynomial (Fin 2) F) = 0 :=
        congrArg Subtype.val h0
      have hmon : (MvPolynomial.X (0 : Fin 2) ^ m : MvPolynomial (Fin 2) F) =
          MvPolynomial.monomial (Finsupp.single 0 m) (1 : F) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_single_index (by simp)]; simp
      have hc := congrArg (fun p : MvPolynomial (Fin 2) F => p.coeff (Finsupp.single (0 : Fin 2) m)) hval
      rw [hmon, MvPolynomial.coeff_monomial, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero] at hc
      exact one_ne_zero hc
    · apply Subtype.ext
      change polySl2Rep F (sl2H F) (MvPolynomial.X 0 ^ m) = (m : F) • MvPolynomial.X 0 ^ m
      rw [polySl2Rep, sl2RepOfOps_sl2H]
      have h := (poly_ops_monomial (F := F) m 0).2.2
      simpa using h
    · apply Subtype.ext
      change polySl2Rep F (sl2X F) (MvPolynomial.X 0 ^ m) = 0
      rw [polySl2Rep, sl2RepOfOps_sl2X]
      have h := (poly_ops_monomial (F := F) m 0).1
      simpa using h

/-- **Exercise 7.5** (Humphreys p. 34): Over a field `F` of prime characteristic `p > 0`, BOTH the
Exercise 7.3 model (`HumphreysVm F m`) and the Exercise 7.4 model (`polyHomogSubmodule F m`) are
irreducible whenever `m < p` (including `p = 2, m = 1`) and reducible when `m = p`. -/
theorem exercise_7_5 {F : Type*} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] :
    letI : LieRingModule (Sl2 F) (MvPolynomial (Fin 2) F) :=
      LieRingModule.compLieHom (MvPolynomial (Fin 2) F) (polySl2Rep F)
    letI : LieModule F (Sl2 F) (MvPolynomial (Fin 2) F) :=
      LieModule.compLieHom (MvPolynomial (Fin 2) F) (polySl2Rep F)
    (∀ m : ℕ, m < p →
      LieModule.IsIrreducible F (Sl2 F) (HumphreysVm F m) ∧
      LieModule.IsIrreducible F (Sl2 F) (polyHomogSubmodule F m)) ∧
    ¬ LieModule.IsIrreducible F (Sl2 F) (HumphreysVm F p) ∧
    ¬ LieModule.IsIrreducible F (Sl2 F) (polyHomogSubmodule F p) := by
  let _ : LieRingModule (Sl2 F) (MvPolynomial (Fin 2) F) :=
    LieRingModule.compLieHom (MvPolynomial (Fin 2) F) (polySl2Rep F)
  let _ : LieModule F (Sl2 F) (MvPolynomial (Fin 2) F) :=
    LieModule.compLieHom (MvPolynomial (Fin 2) F) (polySl2Rep F)
  have hp : p.Prime := Fact.out
  refine ⟨fun m hmp => ?_, ?_, ?_⟩
  · have hcast : ∀ k : ℕ, 1 ≤ k → k ≤ m → (k : F) ≠ 0 := fun k hk1 hkm h0 => by
      have hdvd : p ∣ k := (CharP.cast_eq_zero_iff F p k).mp h0
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    exact ⟨HumphreysVm.isIrreducible_of_natCast_ne_zero m hcast,
      (polyHomogSubmodule_isIrreducible_of_natCast_ne_zero m hcast).2⟩
  · -- Reducibility of `HumphreysVm F p`: `W = {f | f ⟨p, _⟩ = 0}` is a proper nonzero `sl₂`-submodule!
    intro hirr
    let W : LieSubmodule F (Sl2 F) (HumphreysVm F p) :=
      { carrier := {f : HumphreysVm F p | f ⟨p, Nat.lt_succ_self p⟩ = 0}
        add_mem' := fun {a b} h1 h2 => show (a + b) ⟨p, Nat.lt_succ_self p⟩ = 0 by
          rw [HumphreysVm.add_apply, h1, h2, add_zero]
        zero_mem' := rfl
        smul_mem' := fun c {f} hf => show (c • f) ⟨p, Nat.lt_succ_self p⟩ = 0 by
          rw [HumphreysVm.smul_apply, hf, mul_zero]
        lie_mem := fun {z f} hf => by
          have hX : HumphreysVm.xOp F p f ⟨p, Nat.lt_succ_self p⟩ = 0 := by simp
          have hY : HumphreysVm.yOp F p f ⟨p, Nat.lt_succ_self p⟩ = 0 := by
            simp [hp.pos]
          have hH : HumphreysVm.hOp F p f ⟨p, Nat.lt_succ_self p⟩ = 0 := by
            simp
          have hz := ((TauCeti.slFinTwoBasis F).sum_repr z).symm
          change (HumphreysVm.rep F p z f) ⟨p, Nat.lt_succ_self p⟩ = 0
          rw [hz, map_sum, LinearMap.sum_apply, HumphreysVm.sum_apply, Fin.sum_univ_three]
          simp only [map_smul, LinearMap.smul_apply, HumphreysVm.smul_apply,
            slFinTwoBasis_zero_eq_sl2X, slFinTwoBasis_one_eq_sl2Y, slFinTwoBasis_two_eq_sl2H]
          unfold HumphreysVm.rep
          rw [sl2RepOfOps_sl2X, sl2RepOfOps_sl2Y, sl2RepOfOps_sl2H, hX, hY, hH]
          ring }
    rcases hirr.eq_bot_or_eq_top W with hbot | htop
    · have hv0 : HumphreysVm.basisVec F p 0 ∈ W := by
        change HumphreysVm.basisVec F p 0 ⟨p, Nat.lt_succ_self p⟩ = 0
        have hne : (⟨p, Nat.lt_succ_self p⟩ : Fin (p + 1)) ≠ 0 := fun h => by
          have := congrArg Fin.val h; exact hp.ne_zero this
        simp [hne]
      rw [hbot, LieSubmodule.mem_bot] at hv0
      have h0 := congrFun hv0 (0 : Fin (p + 1)); simp at h0
    · have hvp : HumphreysVm.basisVec F p ⟨p, Nat.lt_succ_self p⟩ ∈ W := htop ▸ trivial
      change HumphreysVm.basisVec F p ⟨p, Nat.lt_succ_self p⟩ ⟨p, Nat.lt_succ_self p⟩ = 0 at hvp
      simp at hvp
  · -- Reducibility of `polyHomogSubmodule F p`: `F ∙ X^p` is a proper nonzero `sl₂`-submodule (since `p ≥ 2`)!
    intro hirr
    let xp : polyHomogSubmodule F p :=
      ⟨MvPolynomial.X 0 ^ p, by
        change (MvPolynomial.X (0 : Fin 2) ^ p : MvPolynomial (Fin 2) F).IsHomogeneous p
        simpa using (MvPolynomial.isHomogeneous_X F (0 : Fin 2)).pow p⟩
    have hxp_kill : ∀ z : Sl2 F, ⁅z, xp⁆ = 0 := by
      intro z
      apply Subtype.ext
      have hX : polyXOp F (MvPolynomial.X 0 ^ p) = 0 := by
        have := (poly_ops_monomial (F := F) p 0).1; simpa using this
      have hY : polyYOp F (MvPolynomial.X 0 ^ p) = 0 := by
        have := (poly_ops_monomial (F := F) p 0).2.1
        simpa [CharP.cast_eq_zero F p] using this
      have hH : polyHOp F (MvPolynomial.X 0 ^ p) = 0 := by
        have := (poly_ops_monomial (F := F) p 0).2.2
        simpa [CharP.cast_eq_zero F p] using this
      have hz := ((TauCeti.slFinTwoBasis F).sum_repr z).symm
      change polySl2Rep F z (MvPolynomial.X 0 ^ p) = 0
      rw [hz, map_sum, LinearMap.sum_apply, Fin.sum_univ_three]
      simp only [map_smul, LinearMap.smul_apply, slFinTwoBasis_zero_eq_sl2X,
        slFinTwoBasis_one_eq_sl2Y, slFinTwoBasis_two_eq_sl2H]
      unfold polySl2Rep
      rw [sl2RepOfOps_sl2X, sl2RepOfOps_sl2Y, sl2RepOfOps_sl2H, hX, hY, hH]
      simp
    let W : LieSubmodule F (Sl2 F) (polyHomogSubmodule F p) :=
      { F ∙ xp with
        lie_mem := fun {z u} hu => by
          rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
          rw [lie_smul, hxp_kill z, smul_zero]; exact Submodule.zero_mem _ }
    rcases hirr.eq_bot_or_eq_top W with hbot | htop
    · have hmem : xp ∈ W := Submodule.mem_span_singleton_self xp
      rw [hbot, LieSubmodule.mem_bot] at hmem
      have h1 := congrArg (fun q : polyHomogSubmodule F p => q.1.coeff (Finsupp.single 0 p)) hmem
      have hxp_eq : (MvPolynomial.X (0 : Fin 2) ^ p : MvPolynomial (Fin 2) F) =
          MvPolynomial.monomial (Finsupp.single 0 p) 1 := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_single_index (by simp)]; simp
      simp [xp, hxp_eq] at h1
    · let yp : polyHomogSubmodule F p :=
        ⟨MvPolynomial.X 1 ^ p, by
          change (MvPolynomial.X (1 : Fin 2) ^ p : MvPolynomial (Fin 2) F).IsHomogeneous p
          simpa using (MvPolynomial.isHomogeneous_X F (1 : Fin 2)).pow p⟩
      have hmem : yp ∈ W := htop ▸ trivial
      rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
      have h1 := congrArg (fun q : polyHomogSubmodule F p => q.1.coeff (Finsupp.single 1 p)) hc
      have hxp_eq : (MvPolynomial.X (0 : Fin 2) ^ p : MvPolynomial (Fin 2) F) =
          MvPolynomial.monomial (Finsupp.single 0 p) 1 := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_single_index (by simp)]; simp
      have hyp_eq : (MvPolynomial.X (1 : Fin 2) ^ p : MvPolynomial (Fin 2) F) =
          MvPolynomial.monomial (Finsupp.single 1 p) 1 := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_single_index (by simp)]; simp
      have hne : Finsupp.single (0 : Fin 2) p ≠ Finsupp.single (1 : Fin 2) p := fun heq => by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
        simp [hp.ne_zero] at this
      simp [xp, yp, hxp_eq, hyp_eq, hne] at h1

/-- **Exercise 7.6 (General Clebsch–Gordan rule)** (Humphreys p. 34): For all `m, n : ℕ`,
`V(m) ⊗ V(n) ≃ ⨁_{k=0}^{min m n} V(m + n - 2k)` as `sl(2, F)`-modules. -/
theorem exercise_7_6_general {F : Type*} [Field F] [CharZero F] (m n : ℕ) :
    DirectSum.IsInternal (fun k : Fin (min m n + 1) =>
      (TauCeti.Sl2Std.cgSummand F m n k).toSubmodule) ∧
    ∀ k : Fin (min m n + 1),
      Nonempty (TauCeti.Sl2Std.cgSummand F m n k ≃ₗ⁅F, Sl2 F⁆
        TauCeti.Sl2Std F (m + n - 2 * k.1)) :=
  ⟨TauCeti.Sl2Std.isInternal_cgSummand,
   fun k => TauCeti.Sl2Std.nonempty_lieModuleEquiv_cgSummand k⟩

/-- **Exercise 7.6 (Specialization `V(3) ⊗ V(7)`)** (Humphreys p. 34):
`V(3) ⊗ V(7) ≃ V(10) ⊕ V(8) ⊕ V(6) ⊕ V(4)` (summands `V(4), V(6), V(8), V(10)`). -/
theorem exercise_7_6_3_7 {F : Type*} [Field F] [CharZero F] :
    ∃ W : Fin 4 → LieSubmodule F (Sl2 F) (TauCeti.Sl2Std F 3 ⊗[F] TauCeti.Sl2Std F 7),
      DirectSum.IsInternal (fun k => (W k).toSubmodule) ∧
      Nonempty (W 0 ≃ₗ⁅F, Sl2 F⁆ TauCeti.Sl2Std F 10) ∧
      Nonempty (W 1 ≃ₗ⁅F, Sl2 F⁆ TauCeti.Sl2Std F 8) ∧
      Nonempty (W 2 ≃ₗ⁅F, Sl2 F⁆ TauCeti.Sl2Std F 6) ∧
      Nonempty (W 3 ≃ₗ⁅F, Sl2 F⁆ TauCeti.Sl2Std F 4) := by
  obtain ⟨hint, heq⟩ := exercise_7_6_general (F := F) 3 7
  exact ⟨fun k => TauCeti.Sl2Std.cgSummand F 3 7 k, hint, heq 0, heq 1, heq 2, heq 3⟩

/-! ### Exercise 7.7 — Infinite-dimensional Verma modules `Z(λ)` (Fidelity Hold #3) -/

/-- Carrier of the infinite-dimensional Verma module `Z(λ)` (`ℕ →₀ F`, basis `v_0, v_1, v_2, …`). -/
def VermaSl2 (F : Type*) [Zero F] (_lam : F) : Type _ := ℕ →₀ F

namespace VermaSl2

variable {F : Type*} [Field F] {lam : F}

noncomputable instance : AddCommGroup (VermaSl2 F lam) := inferInstanceAs (AddCommGroup (ℕ →₀ F))
noncomputable instance : Module F (VermaSl2 F lam) := inferInstanceAs (Module F (ℕ →₀ F))
instance : FunLike (VermaSl2 F lam) ℕ F := inferInstanceAs (FunLike (ℕ →₀ F) ℕ F)

/-- Underlying finitely supported function of a Verma module element. -/
def toFinsupp (w : VermaSl2 F lam) : ℕ →₀ F := w

/-- Construct a Verma module element from a finitely supported function. -/
def ofFinsupp (f : ℕ →₀ F) : VermaSl2 F lam := f

@[ext] theorem ext {a b : VermaSl2 F lam} (h : ∀ k : ℕ, a k = b k) : a = b := Finsupp.ext h

@[simp] theorem add_apply (a b : VermaSl2 F lam) (k : ℕ) : (a + b) k = a k + b k := rfl
@[simp] theorem sub_apply (a b : VermaSl2 F lam) (k : ℕ) : (a - b) k = a k - b k := rfl
@[simp] theorem smul_apply (c : F) (a : VermaSl2 F lam) (k : ℕ) : (c • a) k = c * a k := rfl
@[simp] theorem zero_apply (k : ℕ) : (0 : VermaSl2 F lam) k = 0 := rfl
@[simp] theorem finset_sum_apply {ι : Type*} (s : Finset ι) (g : ι → VermaSl2 F lam) (k : ℕ) :
    (∑ i ∈ s, g i) k = ∑ i ∈ s, g i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Support of an element of `Z(λ)`. -/
def support (w : VermaSl2 F lam) : Finset ℕ := Finsupp.support w

theorem mem_support_iff {w : VermaSl2 F lam} {k : ℕ} : k ∈ w.support ↔ w k ≠ 0 :=
  Finsupp.mem_support_iff

theorem notMem_support_iff {w : VermaSl2 F lam} {k : ℕ} : k ∉ w.support ↔ w k = 0 :=
  Finsupp.notMem_support_iff

theorem support_nonempty_iff {w : VermaSl2 F lam} : w.support.Nonempty ↔ w ≠ 0 :=
  Finsupp.support_nonempty_iff

/-- Basis vector `v_k` (`k : ℕ`) of `Z(λ)`. -/
noncomputable def v (F : Type*) [Field F] (lam : F) (k : ℕ) : VermaSl2 F lam :=
  Finsupp.single k (1 : F)

@[simp] theorem v_apply (k r : ℕ) : v F lam k r = if k = r then 1 else 0 :=
  Finsupp.single_apply

theorem sum_single (w : VermaSl2 F lam) : ∑ k ∈ w.support, w k • v F lam k = w := by
  ext r
  rw [finset_sum_apply]
  by_cases hr : r ∈ w.support
  · rw [Finset.sum_eq_single r]
    · simp
    · intro k _ hkr; simp [hkr]
    · intro h; exact absurd hr h
  · rw [notMem_support_iff.mp hr]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkr : k ≠ r := fun h => hr (h ▸ hk)
    simp [hkr]

/-- Raising operator `x` on `Z(λ)`: `x · v_0 = 0`, `x · v_{k+1} = (λ - k) v_k`. -/
noncomputable def xOp (F : Type*) [Field F] (lam : F) : Module.End F (VermaSl2 F lam) :=
  Finsupp.lsum F fun k =>
    match k with
    | 0 => 0
    | k + 1 => LinearMap.smulRight LinearMap.id ((lam - (k : F)) • v F lam k)

/-- Lowering operator `y` on `Z(λ)`: `y · v_k = (k + 1) v_{k+1}`. -/
noncomputable def yOp (F : Type*) [Field F] (lam : F) : Module.End F (VermaSl2 F lam) :=
  Finsupp.lsum F fun k =>
    LinearMap.smulRight LinearMap.id (((k + 1 : ℕ) : F) • v F lam (k + 1))

/-- Cartan operator `h` on `Z(λ)`: `h · v_k = (λ - 2k) v_k`. -/
noncomputable def hOp (F : Type*) [Field F] (lam : F) : Module.End F (VermaSl2 F lam) :=
  Finsupp.lsum F fun k =>
    LinearMap.smulRight LinearMap.id ((lam - 2 * (k : F)) • v F lam k)

@[simp] theorem xOp_v_zero : xOp F lam (v F lam 0) = 0 := by
  change Finsupp.lsum F _ (Finsupp.single 0 (1 : F)) = 0
  rw [Finsupp.lsum_single]; rfl

@[simp] theorem xOp_v_succ (k : ℕ) : xOp F lam (v F lam (k + 1)) = (lam - (k : F)) • v F lam k := by
  change Finsupp.lsum F _ (Finsupp.single (k + 1) (1 : F)) = _
  rw [Finsupp.lsum_single]; simp

@[simp] theorem yOp_v (k : ℕ) : yOp F lam (v F lam k) = ((k + 1 : ℕ) : F) • v F lam (k + 1) := by
  change Finsupp.lsum F _ (Finsupp.single k (1 : F)) = _
  rw [Finsupp.lsum_single]; simp

@[simp] theorem hOp_v (k : ℕ) : hOp F lam (v F lam k) = (lam - 2 * (k : F)) • v F lam k := by
  change Finsupp.lsum F _ (Finsupp.single k (1 : F)) = _
  rw [Finsupp.lsum_single]; simp

theorem lhom_ext {M : Type*} [AddCommGroup M] [Module F M]
    {f g : VermaSl2 F lam →ₗ[F] M} (h : ∀ k : ℕ, f (v F lam k) = g (v F lam k)) : f = g := by
  apply LinearMap.ext; intro w
  rw [← sum_single w, map_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, map_smul, h k]

theorem lie_xOp_yOp (F : Type*) [Field F] (lam : F) : ⁅xOp F lam, yOp F lam⁆ = hOp F lam := by
  apply lhom_ext; intro k
  change xOp F lam (yOp F lam (v F lam k)) - yOp F lam (xOp F lam (v F lam k)) = hOp F lam (v F lam k)
  cases k with
  | zero => simp
  | succ k =>
    simp only [yOp_v, xOp_v_succ, hOp_v, map_smul, smul_smul, ← sub_smul]
    congr 1; push_cast; ring

theorem lie_hOp_xOp (F : Type*) [Field F] (lam : F) : ⁅hOp F lam, xOp F lam⁆ = (2 : F) • xOp F lam := by
  apply lhom_ext; intro k
  change hOp F lam (xOp F lam (v F lam k)) - xOp F lam (hOp F lam (v F lam k)) = (2 : F) • xOp F lam (v F lam k)
  cases k with
  | zero => simp
  | succ k =>
    simp only [xOp_v_succ, hOp_v, map_smul, smul_smul, ← sub_smul]
    congr 1; push_cast; ring

theorem lie_hOp_yOp (F : Type*) [Field F] (lam : F) : ⁅hOp F lam, yOp F lam⁆ = -((2 : F) • yOp F lam) := by
  apply lhom_ext; intro k
  change hOp F lam (yOp F lam (v F lam k)) - yOp F lam (hOp F lam (v F lam k)) = -((2 : F) • yOp F lam (v F lam k))
  simp only [yOp_v, hOp_v, map_smul, smul_smul, ← sub_smul, ← neg_smul]
  congr 1; push_cast; ring

/-- The `sl(2, F)`-representation on `Z(λ)`. -/
noncomputable def rep (F : Type*) [Field F] (lam : F) : Sl2 F →ₗ⁅F⁆ Module.End F (VermaSl2 F lam) :=
  sl2RepOfOps (xOp F lam) (yOp F lam) (hOp F lam)
    (lie_xOp_yOp F lam) (lie_hOp_xOp F lam) (lie_hOp_yOp F lam)

noncomputable instance : LieRingModule (Sl2 F) (VermaSl2 F lam) :=
  LieRingModule.compLieHom (VermaSl2 F lam) (rep F lam)
noncomputable instance : LieModule F (Sl2 F) (VermaSl2 F lam) :=
  LieModule.compLieHom (VermaSl2 F lam) (rep F lam)

@[simp] theorem lie_sl2X_v_zero : ⁅sl2X F, v F lam 0⁆ = 0 := by
  change rep F lam (sl2X F) (v F lam 0) = 0; rw [rep, sl2RepOfOps_sl2X, xOp_v_zero]
@[simp] theorem lie_sl2X_v_succ (k : ℕ) : ⁅sl2X F, v F lam (k + 1)⁆ = (lam - (k : F)) • v F lam k := by
  change rep F lam (sl2X F) (v F lam (k + 1)) = _; rw [rep, sl2RepOfOps_sl2X, xOp_v_succ]
@[simp] theorem lie_sl2Y_v (k : ℕ) : ⁅sl2Y F, v F lam k⁆ = ((k + 1 : ℕ) : F) • v F lam (k + 1) := by
  change rep F lam (sl2Y F) (v F lam k) = _; rw [rep, sl2RepOfOps_sl2Y, yOp_v]
@[simp] theorem lie_sl2H_v (k : ℕ) : ⁅sl2H F, v F lam k⁆ = (lam - 2 * (k : F)) • v F lam k := by
  change rep F lam (sl2H F) (v F lam k) = _; rw [rep, sl2RepOfOps_sl2H, hOp_v]

/-- Helper: Any `sl₂`-submodule `W` of `Z(λ)` (`CharZero F`) is graded by `h`-eigenspaces:
if `w ∈ W`, then `v_k ∈ W` for every `k ∈ w.support`. -/
theorem v_mem_of_mem_support [CharZero F] (W : LieSubmodule F (Sl2 F) (VermaSl2 F lam))
    {w : VermaSl2 F lam} (hw : w ∈ W) {k : ℕ} (hk : k ∈ w.support) :
    v F lam k ∈ W := by
  generalize hn : w.support.card = n
  induction n using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    by_cases hcard1 : w.support = {k}
    · have hw_eq : w = w k • v F lam k := by
        ext j
        by_cases hjk : j = k
        · subst hjk; simp
        · have hj0 : w j = 0 := notMem_support_iff.mp (by rw [hcard1]; simp [hjk])
          simp [hj0, Ne.symm hjk]
      have hwk : w k ≠ 0 := mem_support_iff.mp hk
      rw [hw_eq] at hw
      have hsm := W.smul_mem (w k)⁻¹ hw
      rwa [smul_smul, inv_mul_cancel₀ hwk, one_smul] at hsm
    · have hex_j : ∃ j ∈ w.support, j ≠ k := by
        by_contra hall; push Not at hall
        apply hcard1; ext j; simp only [Finset.mem_singleton]
        exact ⟨fun hj => hall j hj, fun hj => hj ▸ hk⟩
      obtain ⟨j, hj, hjk⟩ := hex_j
      let w' : VermaSl2 F lam := ⁅sl2H F, w⁆ - (lam - 2 * (j : F)) • w
      have hw'_mem : w' ∈ W := W.sub_mem (W.lie_mem hw) (W.smul_mem _ hw)
      have hw'_coeff : ∀ r : ℕ, w' r = (2 * (j : F) - 2 * (r : F)) * w r := fun r => by
        have hhw : (⁅sl2H F, w⁆ : VermaSl2 F lam) r = (lam - 2 * (r : F)) * w r := by
          have hact : ⁅sl2H F, w⁆ = hOp F lam w := by
            change rep F lam (sl2H F) w = _; rw [rep, sl2RepOfOps_sl2H]
          rw [hact]
          conv_lhs => rw [← sum_single w]
          rw [map_sum, finset_sum_apply]
          simp only [map_smul, hOp_v, smul_smul, smul_apply, v_apply]
          rw [Finset.sum_eq_single r]
          · simp; ring
          · intro a _ har; simp [har]
          · intro hr; simp [notMem_support_iff.mp hr]
        simp only [w', sub_apply, smul_apply, hhw]; ring
      have hsupp_sub : w'.support ⊆ w.support.erase j := by
        intro r hr
        rw [Finset.mem_erase, mem_support_iff]
        rw [mem_support_iff, hw'_coeff r] at hr
        refine ⟨fun hrj => hr (by rw [hrj, sub_self, zero_mul]),
          fun hwr => hr (by rw [hwr, mul_zero])⟩
      have hk' : k ∈ w'.support := by
        rw [mem_support_iff, hw'_coeff k]
        refine mul_ne_zero (fun h => hjk (Nat.cast_injective (mul_left_cancel₀ two_ne_zero (sub_eq_zero.mp h))))
          (mem_support_iff.mp hk)
      have hlt : w'.support.card < n := by
        rw [← hn]
        calc w'.support.card ≤ (w.support.erase j).card := Finset.card_le_card hsupp_sub
          _ < w.support.card := Finset.card_erase_lt_of_mem hj
      exact ih w'.support.card hlt hw'_mem hk' rfl

/-- Helper: If `v_k ∈ W` for a submodule `W` of `Z(λ)` (`CharZero F`), then `v_m ∈ W` for all `m ≥ k`. -/
theorem v_mem_of_le [CharZero F] (W : LieSubmodule F (Sl2 F) (VermaSl2 F lam))
    {k : ℕ} (hk : v F lam k ∈ W) {m : ℕ} (hkm : k ≤ m) :
    v F lam m ∈ W := by
  obtain ⟨d, rfl⟩ : ∃ d, m = k + d := ⟨m - k, by omega⟩
  clear hkm
  induction d with
  | zero => exact hk
  | succ d ih =>
    have hy := W.lie_mem (x := sl2Y F) ih
    rw [lie_sl2Y_v] at hy
    have hne : ((k + d + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsm := W.smul_mem (((k + d + 1 : ℕ) : F)⁻¹) hy
    rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsm

/-- The explicit `sl(2, F)`-module homomorphism `φ : Z(λ - 2i) → Z(λ)` when `λ + 1 = i` (`i : ℕ`),
sending `v_k ↦ C(i + k, i) • v_{i + k}` (so `v_0 ↦ v_i`). -/
noncomputable def vermaEmbed (F : Type*) [Field F] (i : ℕ) :
    VermaSl2 F ((i : F) - 1 - 2 * (i : F)) →ₗ⁅F, Sl2 F⁆ VermaSl2 F ((i : F) - 1) :=
  let lam : F := (i : F) - 1
  let mu : F := lam - 2 * (i : F)
  let φLin : VermaSl2 F mu →ₗ[F] VermaSl2 F lam :=
    Finsupp.lsum F fun k =>
      LinearMap.smulRight LinearMap.id ((((i + k).choose i : ℕ) : F) • v F lam (i + k))
  have hφ_v : ∀ k : ℕ, φLin (v F mu k) = (((i + k).choose i : ℕ) : F) • v F lam (i + k) := fun k => by
    change Finsupp.lsum F _ (Finsupp.single k (1 : F)) = _
    rw [Finsupp.lsum_single]; simp
  { φLin with
    map_lie' := fun {z w} => by
      have hbin : ∀ k : ℕ, (k + 1) * (i + k + 1).choose i = (i + k + 1) * (i + k).choose i := by
        intro k
        have hfac_pos : 0 < i.factorial * k.factorial :=
          Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
        refine Nat.mul_right_cancel hfac_pos ?_
        have h1 := Nat.choose_mul_factorial_mul_factorial (show i ≤ i + k + 1 by omega)
        have h2 := Nat.choose_mul_factorial_mul_factorial (show i ≤ i + k by omega)
        have hs1 : i + k + 1 - i = k + 1 := by omega
        have hs2 : i + k - i = k := by omega
        rw [hs1, Nat.factorial_succ] at h1
        rw [hs2] at h2
        calc (k + 1) * (i + k + 1).choose i * (i.factorial * k.factorial)
            = (i + k + 1).choose i * i.factorial * ((k + 1) * k.factorial) := by ring
          _ = (i + k + 1).factorial := h1
          _ = (i + k + 1) * (i + k).factorial := Nat.factorial_succ (i + k)
          _ = (i + k + 1) * ((i + k).choose i * i.factorial * k.factorial) := by rw [h2]
          _ = (i + k + 1) * (i + k).choose i * (i.factorial * k.factorial) := by ring
      have hX : ∀ k : ℕ, φLin (xOp F mu (v F mu k)) = xOp F lam (φLin (v F mu k)) := by
        intro k
        cases k with
        | zero =>
          rw [xOp_v_zero, map_zero, hφ_v 0, add_zero, Nat.choose_self, Nat.cast_one, one_smul]
          cases i with
          | zero => simp
          | succ i => rw [xOp_v_succ]; simp [lam]
        | succ k =>
          rw [xOp_v_succ, map_smul, hφ_v k, hφ_v (k + 1), map_smul,
            show i + (k + 1) = (i + k) + 1 by omega, xOp_v_succ, smul_smul, smul_smul]
          congr 1
          have hbinF : ((k + 1 : ℕ) : F) * (((i + k + 1).choose i : ℕ) : F) =
              ((i + k + 1 : ℕ) : F) * (((i + k).choose i : ℕ) : F) := by
            rw [← Nat.cast_mul, ← Nat.cast_mul, hbin k]
          simp only [mu, lam]; push_cast at hbinF ⊢; linear_combination hbinF
      have hY : ∀ k : ℕ, φLin (yOp F mu (v F mu k)) = yOp F lam (φLin (v F mu k)) := by
        intro k
        rw [yOp_v, map_smul, hφ_v (k + 1), hφ_v k, map_smul, yOp_v, smul_smul, smul_smul,
          show i + (k + 1) = (i + k) + 1 by omega]
        congr 1
        rw [← Nat.cast_mul, ← Nat.cast_mul, hbin k, mul_comm]
      have hH : ∀ k : ℕ, φLin (hOp F mu (v F mu k)) = hOp F lam (φLin (v F mu k)) := by
        intro k
        rw [hOp_v, map_smul, hφ_v k, map_smul, hOp_v, smul_smul, smul_smul]
        congr 1; simp only [mu, lam]; push_cast; ring
      have hgen : ∀ (D1 : Module.End F (VermaSl2 F mu)) (D2 : Module.End F (VermaSl2 F lam)),
          (∀ k : ℕ, φLin (D1 (v F mu k)) = D2 (φLin (v F mu k))) → φLin (D1 w) = D2 (φLin w) := by
        intro D1 D2 hD
        have : φLin.comp D1 = D2.comp φLin := lhom_ext fun k => hD k
        exact LinearMap.congr_fun this w
      have hz := ((TauCeti.slFinTwoBasis F).sum_repr z).symm
      change φLin (rep F mu z w) = rep F lam z (φLin w)
      rw [hz, map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply, map_sum,
        Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [map_smul, LinearMap.smul_apply, slFinTwoBasis_zero_eq_sl2X,
        slFinTwoBasis_one_eq_sl2Y, slFinTwoBasis_two_eq_sl2H]
      unfold rep
      simp only [sl2RepOfOps_sl2X, sl2RepOfOps_sl2Y, sl2RepOfOps_sl2H]
      rw [hgen _ _ hX, hgen _ _ hY, hgen _ _ hH] }

theorem vermaEmbed_v (i k : ℕ) :
    vermaEmbed F i (v F ((i : F) - 1 - 2 * (i : F)) k) =
      (((i + k).choose i : ℕ) : F) • v F ((i : F) - 1) (i + k) := by
  change Finsupp.lsum F _ (Finsupp.single k (1 : F)) = _
  rw [Finsupp.lsum_single]; simp

end VermaSl2

/-- **Exercise 7.7(a)** (Humphreys p. 34): Formulas (a)–(c) of Lemma 7.2 define an `sl(2, F)`-module
structure on `Z(λ)` (`VermaSl2 F lam`), and every nonzero `sl(2, F)`-submodule `W` of `Z(λ)`
(`CharZero F`) contains at least one maximal vector. -/
theorem exercise_7_7_a {F : Type*} [Field F] [CharZero F] (lam : F) :
    (∀ k : ℕ,
      ⁅sl2H F, VermaSl2.v F lam k⁆ = (lam - 2 * (k : F)) • VermaSl2.v F lam k ∧
      ⁅sl2Y F, VermaSl2.v F lam k⁆ = ((k + 1 : ℕ) : F) • VermaSl2.v F lam (k + 1)) ∧
    ⁅sl2X F, VermaSl2.v F lam 0⁆ = 0 ∧
    (∀ k : ℕ, ⁅sl2X F, VermaSl2.v F lam (k + 1)⁆ = (lam - (k : F)) • VermaSl2.v F lam k) ∧
    (∀ W : LieSubmodule F (Sl2 F) (VermaSl2 F lam), W ≠ ⊥ →
      ∃ (w : VermaSl2 F lam) (μ : F), w ∈ W ∧ IsMaximalVector (F := F) w μ) := by
  refine ⟨fun k => ⟨VermaSl2.lie_sl2H_v k, VermaSl2.lie_sl2Y_v k⟩, VermaSl2.lie_sl2X_v_zero,
    fun k => VermaSl2.lie_sl2X_v_succ k, fun W hW => ?_⟩
  obtain ⟨u, huW, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    ((LieSubmodule.toSubmodule_eq_bot W).not.mpr hW)
  have hne : u.support.Nonempty := VermaSl2.support_nonempty_iff.mpr hu0
  classical
  have hex : ∃ k : ℕ, VermaSl2.v F lam k ∈ W := by
    obtain ⟨k, hk⟩ := hne
    exact ⟨k, VermaSl2.v_mem_of_mem_support W huW hk⟩
  let k0 := Nat.find hex
  have hk0_mem : VermaSl2.v F lam k0 ∈ W := Nat.find_spec hex
  have hk0_ne : VermaSl2.v F lam k0 ≠ 0 := fun h0 => by
    have := congrArg (fun f : VermaSl2 F lam => f k0) h0; simp at this
  have hk0_x : ⁅sl2X F, VermaSl2.v F lam k0⁆ = 0 := by
    cases hk0_eq : k0 with
    | zero => exact VermaSl2.lie_sl2X_v_zero
    | succ k =>
      rw [VermaSl2.lie_sl2X_v_succ]
      by_cases hcoef : lam - (k : F) = 0
      · rw [hcoef, zero_smul]
      · exfalso
        have hxW : (lam - (k : F)) • VermaSl2.v F lam k ∈ W := by
          have := W.lie_mem (x := sl2X F) (hk0_eq ▸ hk0_mem)
          simpa [VermaSl2.lie_sl2X_v_succ] using this
        have hvkW : VermaSl2.v F lam k ∈ W := by
          have hsm := W.smul_mem (lam - (k : F))⁻¹ hxW
          rwa [smul_smul, inv_mul_cancel₀ hcoef, one_smul] at hsm
        exact Nat.find_min hex (by omega : k < k0) hvkW
  exact ⟨VermaSl2.v F lam k0, lam - 2 * (k0 : F), hk0_mem, hk0_ne, VermaSl2.lie_sl2H_v k0, hk0_x⟩

/-- **Exercise 7.7(c)** (Humphreys p. 34): If `λ + 1` is not a nonnegative integer (`∀ k : ℕ, λ + 1 ≠ k`),
then `Z(λ)` is irreducible. (In fact, `Z(λ)` is irreducible whenever `λ + 1` is not a *positive*
integer, including `λ = -1`!) -/
theorem vermaSl2_isIrreducible_of_not_pos_nat {F : Type*} [Field F] [CharZero F] (lam : F)
    (hnot : ∀ k : ℕ, lam ≠ (k : F)) :
    LieModule.IsIrreducible F (Sl2 F) (VermaSl2 F lam) := by
  have hnt : Nontrivial (VermaSl2 F lam) :=
    nontrivial_of_ne (VermaSl2.v F lam 0) 0 fun h => by
      have := congrArg (fun f : VermaSl2 F lam => f 0) h; simp at this
  apply LieModule.IsIrreducible.mk
  intro W hW
  obtain ⟨w, μ, hwW, hw_max⟩ := (exercise_7_7_a (F := F) lam).2.2.2 W hW
  obtain ⟨k, hk⟩ := VermaSl2.support_nonempty_iff.mpr hw_max.1
  have hvk : VermaSl2.v F lam k ∈ W := VermaSl2.v_mem_of_mem_support W hwW hk
  have hv0 : VermaSl2.v F lam 0 ∈ W := by
    clear hk hw_max hwW w μ
    induction k with
    | zero => exact hvk
    | succ k ih =>
      have hx := W.lie_mem (x := sl2X F) hvk
      rw [VermaSl2.lie_sl2X_v_succ] at hx
      have hne : lam - (k : F) ≠ 0 := sub_ne_zero.mpr (hnot k)
      have hsm := W.smul_mem (lam - (k : F))⁻¹ hx
      rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsm
      exact ih hsm
  rw [eq_top_iff]; intro u _
  rw [← VermaSl2.sum_single u]
  exact sum_mem fun k _ => W.smul_mem (u k) (VermaSl2.v_mem_of_le W hv0 (Nat.zero_le k))

theorem exercise_7_7_c {F : Type*} [Field F] [CharZero F] (lam : F)
    (hnot : ∀ k : ℕ, lam + 1 ≠ (k : F)) :
    LieModule.IsIrreducible F (Sl2 F) (VermaSl2 F lam) :=
  vermaSl2_isIrreducible_of_not_pos_nat lam fun k hk => hnot (k + 1) (by push_cast; rw [hk])

/-- **Exercise 7.7(b) — Counterexample to the printed statement (Fidelity Hold #3)**
(Humphreys p. 34): Printed Exercise 7.7(b) assumes only that `λ + 1 = i` is a nonnegative integer
(explicitly citing `λ = -1, i = 0`) and asserts that `Z(λ) ⧸ Im φ` is irreducible. At `i = 0, λ = -1`,
`φ = id : Z(-1) → Z(-1)`, so `Z(-1) ⧸ Im φ` is the zero module, which is NOT irreducible by
Humphreys's own definition on §6.1 p. 25. -/
theorem exercise_7_7_b_counterexample {F : Type*} [Field F] :
    let φ := VermaSl2.vermaEmbed F 0
    φ.range = ⊤ ∧
    Subsingleton (VermaSl2 F ((0 : ℕ) - 1 : F) ⧸ φ.range) ∧
    ¬ LieModule.IsIrreducible F (Sl2 F) (VermaSl2 F ((0 : ℕ) - 1 : F) ⧸ φ.range) := by
  let φ := VermaSl2.vermaEmbed F 0
  have htop : φ.range = ⊤ := by
    rw [eq_top_iff]; intro u _
    let u' : VermaSl2 F ((0 : ℕ) - 1 - 2 * (0 : ℕ) : F) := VermaSl2.ofFinsupp u.toFinsupp
    refine (LieModuleHom.mem_range φ u).mpr ⟨u', ?_⟩
    conv_lhs => rw [← VermaSl2.sum_single u']
    conv_rhs => rw [← VermaSl2.sum_single u]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]
    have hcoeff : u' k = u k := rfl
    rw [hcoeff]
    congr 1
    simpa [φ] using VermaSl2.vermaEmbed_v (F := F) 0 k
  have hsub : Subsingleton (VermaSl2 F ((0 : ℕ) - 1 : F) ⧸ φ.range) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    have hx : x ∈ φ.range := htop ▸ trivial
    have hy : y ∈ φ.range := htop ▸ trivial
    have h0 : (Submodule.Quotient.mk x : VermaSl2 F _ ⧸ φ.range) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hx
    have h1 : (Submodule.Quotient.mk y : VermaSl2 F _ ⧸ φ.range) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hy
    exact h0.trans h1.symm
  exact ⟨htop, hsub, not_isIrreducible_of_subsingleton⟩

/-- **Exercise 7.7(b) — Repaired theorem (Fidelity Hold #3)** (Humphreys p. 34): For `λ + 1 = i`
(`i : ℕ`, `CharZero F`), `v_i` is a maximal vector of `Z(λ)`, `φ = vermaEmbed F i : Z(λ - 2i) → Z(λ)`
sends `v_0 ↦ v_i`, is injective, and has irreducible image `Im φ` (for all `i : ℕ`). Moreover,
under the explicit guard `0 < i`, the quotient `Z(λ) ⧸ Im φ` is irreducible (of dimension `i`) and
`Z(λ)` fails to be completely reducible (`Im φ` has no complementary `sl(2, F)`-submodule). -/
theorem exercise_7_7_b_repaired {F : Type*} [Field F] [CharZero F] (i : ℕ) :
    let lam : F := (i : F) - 1
    let φ := VermaSl2.vermaEmbed F i
    IsMaximalVector (F := F) (VermaSl2.v F lam i) (lam - 2 * (i : F)) ∧
    φ (VermaSl2.v F (lam - 2 * (i : F)) 0) = VermaSl2.v F lam i ∧
    Function.Injective φ ∧
    LieModule.IsIrreducible F (Sl2 F) φ.range ∧
    (0 < i →
      LieModule.IsIrreducible F (Sl2 F) (VermaSl2 F lam ⧸ φ.range) ∧
      ¬ ∃ W : LieSubmodule F (Sl2 F) (VermaSl2 F lam), IsCompl φ.range W) := by
  intro lam φ
  have hvi_max : IsMaximalVector (F := F) (VermaSl2.v F lam i) (lam - 2 * (i : F)) := by
    refine ⟨fun h => by have := congrArg (fun f : VermaSl2 F lam => f i) h; simp at this,
      VermaSl2.lie_sl2H_v i, ?_⟩
    cases i with
    | zero => exact VermaSl2.lie_sl2X_v_zero
    | succ i => rw [VermaSl2.lie_sl2X_v_succ]; simp [lam]
  have hφ0 : φ (VermaSl2.v F (lam - 2 * (i : F)) 0) = VermaSl2.v F lam i := by
    simpa [φ] using VermaSl2.vermaEmbed_v (F := F) i 0
  have hφ_apply : ∀ (u : VermaSl2 F (lam - 2 * (i : F))) (k : ℕ),
      (φ u) (i + k) = (((i + k).choose i : ℕ) : F) * u k := by
    intro u k
    conv_lhs => rw [← VermaSl2.sum_single u]
    rw [map_sum, VermaSl2.finset_sum_apply]
    simp only [map_smul, VermaSl2.smul_apply, show ∀ r, φ (VermaSl2.v F (lam - 2 * (i : F)) r) =
      (((i + r).choose i : ℕ) : F) • VermaSl2.v F lam (i + r) from fun r => VermaSl2.vermaEmbed_v i r,
      VermaSl2.v_apply]
    rw [Finset.sum_eq_single k]
    · simp; ring
    · intro r _ hrk; simp [hrk]
    · intro hk; simp [VermaSl2.notMem_support_iff.mp hk]
  have hφ_inj : Function.Injective φ := by
    intro u1 u2 h
    ext k
    have hk := congrArg (fun f : VermaSl2 F lam => f (i + k)) h
    rw [hφ_apply, hφ_apply] at hk
    have hch : (((i + k).choose i : ℕ) : F) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    exact mul_left_cancel₀ hch hk
  -- `Im φ ≃ Z(λ - 2i) = Z(-i - 1)`, which is irreducible since `-i - 1 ∉ ℕ`!
  have hZmu_irr : LieModule.IsIrreducible F (Sl2 F) (VermaSl2 F (lam - 2 * (i : F))) := by
    refine vermaSl2_isIrreducible_of_not_pos_nat (lam - 2 * (i : F)) fun k hk => ?_
    have h0 : ((i + k + 1 : ℕ) : F) = 0 := by
      simp only [lam] at hk; push_cast; linear_combination -hk
    exact Nat.cast_ne_zero.mpr (by omega) h0
  have hIm_irr : LieModule.IsIrreducible F (Sl2 F) φ.range := by
    let φCod : VermaSl2 F (lam - 2 * (i : F)) →ₗ⁅F, Sl2 F⁆ φ.range :=
      LieModuleHom.codRestrict φ.range φ fun u => (LieModuleHom.mem_range φ _).mpr ⟨u, rfl⟩
    have hcod_bij : Function.Bijective φCod.toLinearMap :=
      ⟨fun a b h => hφ_inj (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
        rcases (LieModuleHom.mem_range φ y).mp hy with ⟨x, rfl⟩; exact ⟨x, rfl⟩⟩
    let eIm : VermaSl2 F (lam - 2 * (i : F)) ≃ₗ⁅F, Sl2 F⁆ φ.range :=
      { LinearEquiv.ofBijective φCod.toLinearMap hcod_bij with
        map_lie' := fun {z u} => φCod.map_lie z u }
    have hnt : Nontrivial φ.range := by
      have := LieModule.nontrivial_of_isIrreducible F (Sl2 F) (VermaSl2 F (lam - 2 * (i : F)))
      obtain ⟨x, hx0⟩ := exists_ne (0 : VermaSl2 F (lam - 2 * (i : F)))
      exact nontrivial_of_ne (eIm x) 0 fun h => hx0 (eIm.injective (h.trans (map_zero eIm).symm))
    apply LieModule.IsIrreducible.mk
    intro N hN
    let N' : LieSubmodule F (Sl2 F) (VermaSl2 F (lam - 2 * (i : F))) := N.comap eIm.toLieModuleHom
    have hN'ne : N' ≠ ⊥ := by
      intro hbot; apply hN; rw [eq_bot_iff]; intro y hy
      have : eIm.symm y ∈ N' := by change eIm (eIm.symm y) ∈ N; rwa [eIm.apply_symm_apply]
      rw [hbot, LieSubmodule.mem_bot] at this
      rw [LieSubmodule.mem_bot]; simpa using congrArg eIm this
    have hN'top : N' = ⊤ := (hZmu_irr.eq_bot_or_eq_top N').resolve_left hN'ne
    rw [eq_top_iff]; intro y _
    have : eIm.symm y ∈ N' := hN'top ▸ trivial
    change eIm (eIm.symm y) ∈ N at this; rwa [eIm.apply_symm_apply] at this
  -- Exact characterization of `φ.range`: `w ∈ φ.range ↔ ∀ k < i, w k = 0`!
  have hIm_mem : ∀ w : VermaSl2 F lam, w ∈ φ.range ↔ ∀ k : ℕ, k < i → w k = 0 := by
    intro w
    constructor
    · rintro hw k hk
      rcases (LieModuleHom.mem_range φ w).mp hw with ⟨u, rfl⟩
      rw [← VermaSl2.sum_single u, map_sum, VermaSl2.finset_sum_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [map_smul, VermaSl2.smul_apply, VermaSl2.vermaEmbed_v, VermaSl2.smul_apply, VermaSl2.v_apply]
      have hne : i + r ≠ k := by omega
      simp [hne]
    · intro hw
      let u : VermaSl2 F (lam - 2 * (i : F)) :=
        ∑ m ∈ w.support,
          if hm : i ≤ m then ((((m.choose i : ℕ) : F)⁻¹) * w m) • VermaSl2.v F (lam - 2 * (i : F)) (m - i) else 0
      refine (LieModuleHom.mem_range φ w).mpr ⟨u, ?_⟩
      ext m
      by_cases hmi : m < i
      · rw [hw m hmi]
        have h1 : ∀ a : VermaSl2 F (lam - 2 * (i : F)), (φ a) m = 0 := by
          intro a
          rw [← VermaSl2.sum_single a, map_sum, VermaSl2.finset_sum_apply]
          refine Finset.sum_eq_zero fun r _ => ?_
          rw [map_smul, VermaSl2.smul_apply, VermaSl2.vermaEmbed_v, VermaSl2.smul_apply, VermaSl2.v_apply]
          have hne : i + r ≠ m := by omega
          simp [hne]
        exact h1 u
      · have hle : i ≤ m := not_lt.mp hmi
        have hm_eq : m = i + (m - i) := by omega
        rw [hm_eq, hφ_apply u (m - i)]
        simp only [u, VermaSl2.finset_sum_apply]
        rw [Finset.sum_eq_single m]
        · rw [dite_eq_left hle, VermaSl2.smul_apply, VermaSl2.v_apply, ite_eq_left rfl, mul_one,
            ← mul_assoc, ← hm_eq]
          have hch : ((m.choose i : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
          rw [mul_inv_cancel₀ hch, one_mul]
        · intro r _ hrm
          by_cases hr : i ≤ r
          · rw [dite_eq_left hr, VermaSl2.smul_apply, VermaSl2.v_apply]
            have hne : r - i ≠ m - i := by omega
            simp [hne]
          · rw [dite_eq_right hr]; rfl
        · intro hm_not
          simp [VermaSl2.notMem_support_iff.mp hm_not]
  refine ⟨hvi_max, hφ0, hφ_inj, hIm_irr, fun hi_pos => ?_⟩
  constructor
  · -- When `0 < i`, `Z(λ) ⧸ Im φ` is irreducible (isomorphic to `HumphreysVm F (i - 1)`)!
    have hnt : Nontrivial (VermaSl2 F lam ⧸ φ.range) := by
      refine nontrivial_of_ne (LieSubmodule.Quotient.mk' φ.range (VermaSl2.v F lam 0)) 0 fun h => ?_
      have h0 : VermaSl2.v F lam 0 ∈ φ.range := (Submodule.Quotient.mk_eq_zero _).mp h
      have := (hIm_mem _).mp h0 0 hi_pos; simp at this
    apply LieModule.IsIrreducible.mk
    intro N hN
    let mk := LieSubmodule.Quotient.mk' φ.range
    let M : LieSubmodule F (Sl2 F) (VermaSl2 F lam) := N.comap mk
    have hlt : φ.range < M := by
      refine lt_of_le_of_ne (fun w hw => ?_) fun heq => ?_
      · change mk w ∈ N
        have h0 : mk w = 0 := (Submodule.Quotient.mk_eq_zero φ.range.toSubmodule).mpr hw
        rw [h0]; exact N.zero_mem
      · apply hN; rw [eq_bot_iff]; intro y hy
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        have hwM : w ∈ M := hy
        rw [← heq] at hwM
        rw [LieSubmodule.mem_bot]; exact (Submodule.Quotient.mk_eq_zero _).mpr hwM
    obtain ⟨w, hwM, hw_notIm⟩ := IsConcreteLE.exists_of_lt hlt
    have hex_k : ∃ k : ℕ, k < i ∧ w k ≠ 0 := by
      by_contra hall; push Not at hall; exact hw_notIm ((hIm_mem w).mpr hall)
    obtain ⟨k, hki, hwk⟩ := hex_k
    have hvkM : VermaSl2.v F lam k ∈ M :=
      VermaSl2.v_mem_of_mem_support M hwM (VermaSl2.mem_support_iff.mpr hwk)
    have hv0M : VermaSl2.v F lam 0 ∈ M := by
      clear hwk
      induction k with
      | zero => exact hvkM
      | succ k ih =>
        have hx := M.lie_mem (x := sl2X F) hvkM
        rw [VermaSl2.lie_sl2X_v_succ] at hx
        have hne : lam - (k : F) ≠ 0 := by
          intro h0
          have : (i : F) = ((k + 1 : ℕ) : F) := by simp only [lam] at h0; push_cast; linear_combination h0
          have := Nat.cast_injective this; omega
        have hsm := M.smul_mem (lam - (k : F))⁻¹ hx
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsm
        exact ih (by omega) hsm
    rw [eq_top_iff]; intro y _
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have huM : u ∈ M := by
      rw [← VermaSl2.sum_single u]
      exact sum_mem fun m _ => M.smul_mem (u m) (VermaSl2.v_mem_of_le M hv0M (Nat.zero_le m))
    exact huM
  · -- When `0 < i`, `Z(λ)` fails to be completely reducible (`φ.range` has no complement `W`)!
    rintro ⟨W, hcompl⟩
    have hW_ne : W ≠ ⊥ := by
      intro hbot
      have htop : φ.range = ⊤ := by simpa [hbot] using hcompl.sup_eq_top
      have hv0 : VermaSl2.v F lam 0 ∈ φ.range := htop ▸ trivial
      have := (hIm_mem _).mp hv0 0 hi_pos; simp at this
    obtain ⟨w, μ, hwW, hw_max⟩ := (exercise_7_7_a (F := F) lam).2.2.2 W hW_ne
    obtain ⟨k, hk⟩ := VermaSl2.support_nonempty_iff.mpr hw_max.1
    have hvkW : VermaSl2.v F lam k ∈ W := VermaSl2.v_mem_of_mem_support W hwW hk
    have hvmW : VermaSl2.v F lam (max k i) ∈ W := VermaSl2.v_mem_of_le W hvkW (le_max_left k i)
    have hvmIm : VermaSl2.v F lam (max k i) ∈ φ.range := (hIm_mem _).mpr fun r hr => by
      have hne : max k i ≠ r := by omega
      simp [hne]
    have h0 : VermaSl2.v F lam (max k i) ∈ φ.range ⊓ W := ⟨hvmIm, hvmW⟩
    rw [hcompl.inf_eq_bot, LieSubmodule.mem_bot] at h0
    have := congrArg (fun f : VermaSl2 F lam => f (max k i)) h0; simp at this

end Sec7_Exercises

end HumphreysCh2
