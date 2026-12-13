import Humphreys.Ch1.Definitions1
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Humphreys, Chapter I, §1 Exercises (`Ex. 1.1`–`Ex. 1.12`, pp. 5–6)

Formalization of all twelve exercises of Chapter I, §1 of J. E. Humphreys,
*Introduction to Lie Algebras and Representation Theory* (Springer GTM 9, 1972; 3rd printing,
revised, 1980):

- `Ex. 1.1` (p. 5): `ℝ³` under cross product is a Lie algebra + Levi-Civita structure constants.
- `Ex. 1.2` (p. 5): 3-dimensional Lie algebra `(x, y, z)` with `[xy] = z, [xz] = y, [yz] = 0`
  and uniqueness from `(L1)`, `(L2)`.
- `Ex. 1.3` (p. 5): Standard ordered basis `(x, h, y)` of `sl(2, F)` and matrices of
  `ad x`, `ad h`, `ad y`.
- `Ex. 1.4` (p. 5): Linear Lie algebra in `gl(2, F)` isomorphic to the 2-dimensional nonabelian
  Lie algebra via its adjoint representation.
- `Ex. 1.5` (p. 5): Verification of §1.2 assertions on `t(n, F)`, `d(n, F)`, `n(n, F)`, plus
  explicit bases and exact dimensions `n(n+1)/2`, `n`, `n(n-1)/2`.
- `Ex. 1.6` (p. 5): If `x ∈ gl(n, F)` has `n` distinct eigenvalues `a_1, ..., a_n ∈ F`, then
  `ad x` has eigenbasis `{P e_{ij} P⁻¹}` with eigenvalues `a_i - a_j` (`1 ≤ i, j ≤ n`).
- `Ex. 1.7` (p. 5): Scalar matrices `s(n, F)`; when `char F = 0` or `char F ∤ n`,
  `gl(n, F) = sl(n, F) ⊕ s(n, F)` and `[s(n, F), gl(n, F)] = 0`.
- `Ex. 1.8` (p. 5, **fidelity hold in `QUEUE.md`**): `dim o(2ℓ, F) = 2ℓ² - ℓ` fails when
  `char F = 2` (counterexample over `ZMod 2`: `dim = 2ℓ² + ℓ`); repaired basis and dimension
  proved for all `char F ≠ 2`.
- `Ex. 1.9` (p. 5, **fidelity hold in `QUEUE.md`**): `[L, L] = L` fails at `D_1 = o(2, F)`
  (1-dimensional abelian, `[D_1, D_1] = 0 ≠ D_1`); repaired `[L, L] = L` proved for `A_ℓ, B_ℓ, C_ℓ`
  (`ℓ ≥ 1`) and `D_ℓ` (`ℓ ≥ 2`) whenever `char F ≠ 2` (hence a fortiori `char F = 0`).
- `Ex. 1.10` (p. 6, **fidelity hold in `QUEUE.md`**): Low-rank classical isomorphisms fail in
  `char F = 2` (counterexamples over `ZMod 2`) and the final question on `D_2` is open-ended;
  repaired `A_1 ≃ C_1` (all chars), `A_1 ≃ B_1`, `dim D_1 = 1`, `B_2 ≃ C_2`, `D_3 ≃ A_3`, and
  `D_2 ≃ A_1 × A_1` proved over every field `F` with `char F ≠ 2`.
- `Ex. 1.11` (p. 6): Commutator of two derivations of an `F`-algebra is a derivation, whereas the
  ordinary composition need not be (characteristic-independent 4-dimensional counterexample).
- `Ex. 1.12` (p. 6): Span of the eigenvectors of `ad x` is a Lie subalgebra (proved over an
  arbitrary field `F`, hence a fortiori over an algebraically closed field).
-/

open LieAlgebra LieAlgebra.SpecialLinear LieAlgebra.Symplectic LieAlgebra.Orthogonal
open Matrix Module TauCeti
open scoped Matrix

namespace HumphreysCh1

local instance {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [Ring R] :
    LieRing (Matrix n n R) := LieRing.ofAssociativeRing

local instance {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] :
    LieRing (Module.End R M) := LieRing.ofAssociativeRing

/-! ## Exercise 1.1 (p. 5): `ℝ³` with cross product and structure constants -/

section Ex1_1

/-- **Humphreys Exercise 1.1 (p. 5):** `ℝ³` equipped with the cross-product bracket `[x, y] = x × y`. -/
def CrossR3 : Type := Fin 3 → ℝ

instance : AddCommGroup CrossR3 := inferInstanceAs (AddCommGroup (Fin 3 → ℝ))
instance : Module ℝ CrossR3 := inferInstanceAs (Module ℝ (Fin 3 → ℝ))

instance : Bracket CrossR3 CrossR3 := ⟨fun u v => crossProduct u v⟩

instance : LieRing CrossR3 where
  add_lie u v w := LinearMap.map_add₂ crossProduct u v w
  lie_add u v w := map_add (crossProduct u) v w
  lie_self u := cross_self u
  leibniz_lie u v w := leibniz_cross u v w

instance : LieAlgebra ℝ CrossR3 where
  lie_smul c u v := map_smul (crossProduct u) c v

/-- Standard basis `(e₁, e₂, e₃)` of `CrossR3`. -/
noncomputable def crossR3Basis : Module.Basis (Fin 3) ℝ CrossR3 :=
  Module.Basis.ofEquivFun
    { toFun := fun x => (x : Fin 3 → ℝ)
      invFun := fun x => (x : CrossR3)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The Levi-Civita symbol `ε_{ijk}` on `Fin 3`. -/
def leviCivita (i j k : Fin 3) : ℝ :=
  if (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 0 ∧ k = 1) then 1
  else if (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 2 ∧ j = 1 ∧ k = 0) ∨ (i = 0 ∧ j = 2 ∧ k = 1) then -1
  else 0

/-- **Humphreys Exercise 1.1 (p. 5):** The structure constants of `(ℝ³, ×)` relative to the
standard basis are literally the Levi-Civita symbol `ε_{ijk}`. -/
theorem exercise_1_1_structureConstants (i j k : Fin 3) :
    structureConstants crossR3Basis i j k = leviCivita i j k := by
  have hb : ∀ a : Fin 3, (crossR3Basis a : Fin 3 → ℝ) = Pi.single a (1 : ℝ) := fun a => by
    funext m
    change crossR3Basis.repr (crossR3Basis a) m = (Pi.single a (1 : ℝ) : Fin 3 → ℝ) m
    simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  have h1 : structureConstants crossR3Basis i j k =
      crossProduct (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) k := by
    change crossProduct (crossR3Basis i : Fin 3 → ℝ) (crossR3Basis j : Fin 3 → ℝ) k = _
    rw [hb i, hb j]
  rw [h1]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [cross_apply, leviCivita]

end Ex1_1

/-! ## Exercise 1.2 (p. 5): 3-dimensional Lie algebra `[xy] = z, [xz] = y, [yz] = 0` -/

section Ex1_2

variable {F : Type*} [Field F]

/-- **Humphreys Exercise 1.2 (p. 5):** The 3-dimensional vector space `F³` with basis `(x, y, z)`
and bracket `[x, y] = z`, `[x, z] = y`, `[y, z] = 0`. -/
def Ex1_2Lie (F : Type*) : Type _ := Fin 3 → F

instance : AddCommGroup (Ex1_2Lie F) := inferInstanceAs (AddCommGroup (Fin 3 → F))
instance : Module F (Ex1_2Lie F) := inferInstanceAs (Module F (Fin 3 → F))

omit [Field F] in
@[ext]
theorem ex1_2Lie_ext {u v : Ex1_2Lie F} (h : ∀ i, u i = v i) : u = v := funext h

instance : Bracket (Ex1_2Lie F) (Ex1_2Lie F) :=
  ⟨fun u v => ![0, u 0 * v 2 - u 2 * v 0, u 0 * v 1 - u 1 * v 0]⟩

@[simp] lemma ex1_2Lie_add (u v : Ex1_2Lie F) (i : Fin 3) : (u + v) i = u i + v i := rfl
@[simp] lemma ex1_2Lie_smul (c : F) (u : Ex1_2Lie F) (i : Fin 3) : (c • u) i = c * u i := rfl
@[simp] lemma ex1_2Lie_zero (i : Fin 3) : (0 : Ex1_2Lie F) i = 0 := rfl
@[simp] lemma ex1_2Lie_bracket_apply (u v : Ex1_2Lie F) (i : Fin 3) :
    ⁅u, v⁆ i = (![0, u 0 * v 2 - u 2 * v 0, u 0 * v 1 - u 1 * v 0] : Fin 3 → F) i := rfl

instance : LieRing (Ex1_2Lie F) where
  add_lie u v w := by ext i; fin_cases i <;> simp <;> ring
  lie_add u v w := by ext i; fin_cases i <;> simp <;> ring
  lie_self u := by ext i; fin_cases i <;> simp <;> ring
  leibniz_lie u v w := by ext i; fin_cases i <;> simp <;> ring

instance : LieAlgebra F (Ex1_2Lie F) where
  lie_smul c u v := by ext i; fin_cases i <;> simp <;> ring

/-- Basis vectors `x, y, z` of `Ex1_2Lie F`. -/
def ex1_2X (F : Type*) [CommRing F] : Ex1_2Lie F := ![1, 0, 0]
def ex1_2Y (F : Type*) [CommRing F] : Ex1_2Lie F := ![0, 1, 0]
def ex1_2Z (F : Type*) [CommRing F] : Ex1_2Lie F := ![0, 0, 1]

@[simp] lemma ex1_2X_apply (i : Fin 3) : ex1_2X F i = (![1, 0, 0] : Fin 3 → F) i := rfl
@[simp] lemma ex1_2Y_apply (i : Fin 3) : ex1_2Y F i = (![0, 1, 0] : Fin 3 → F) i := rfl
@[simp] lemma ex1_2Z_apply (i : Fin 3) : ex1_2Z F i = (![0, 0, 1] : Fin 3 → F) i := rfl

/-- **Humphreys Exercise 1.2 (p. 5):** Dimension `3` and defining relations
`[x, y] = z`, `[x, z] = y`, `[y, z] = 0`. -/
theorem exercise_1_2 :
    Module.finrank F (Ex1_2Lie F) = 3 ∧
    ⁅ex1_2X F, ex1_2Y F⁆ = ex1_2Z F ∧
    ⁅ex1_2X F, ex1_2Z F⁆ = ex1_2Y F ∧
    ⁅ex1_2Y F, ex1_2Z F⁆ = 0 := by
  refine ⟨by change Module.finrank F (Fin 3 → F) = 3; simp, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp

/-- **Humphreys Exercise 1.2 (p. 5), uniqueness:** Any Lie algebra on a 3-dimensional vector space
with basis `b` satisfying `[b 0, b 1] = b 2`, `[b 0, b 2] = b 1`, `[b 1, b 2] = 0` is isomorphic
to `Ex1_2Lie F`. -/
noncomputable def exercise_1_2_unique {L : Type*} [LieRing L] [LieAlgebra F L]
    (b : Module.Basis (Fin 3) F L)
    (h01 : ⁅b 0, b 1⁆ = b 2) (h02 : ⁅b 0, b 2⁆ = b 1) (h12 : ⁅b 1, b 2⁆ = 0) :
    L ≃ₗ⁅F⁆ Ex1_2Lie F := by
  let e : L ≃ₗ[F] Ex1_2Lie F := b.equivFun.trans (LinearEquiv.refl F (Fin 3 → F))
  have h10 : ⁅b 1, b 0⁆ = -b 2 := by rw [← lie_skew (b 1) (b 0), h01]
  have h20 : ⁅b 2, b 0⁆ = -b 1 := by rw [← lie_skew (b 2) (b 0), h02]
  have h21 : ⁅b 2, b 1⁆ = 0 := by rw [← lie_skew (b 2) (b 1), h12, neg_zero]
  refine { e with map_lie' := fun {u v} => ?_ }
  have hrep : ∀ w : L, w = b.repr w 0 • b 0 + b.repr w 1 • b 1 + b.repr w 2 • b 2 := fun w => by
    have h := (b.sum_repr w).symm
    rw [Fin.sum_univ_three] at h
    exact h
  have hbr : ⁅u, v⁆ =
      (b.repr u 0 * b.repr v 2 - b.repr u 2 * b.repr v 0) • b 1 +
      (b.repr u 0 * b.repr v 1 - b.repr u 1 * b.repr v 0) • b 2 := by
    conv_lhs => rw [hrep u, hrep v]
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, h01, h02, h12, h10, h20, h21,
      smul_zero, add_zero, zero_add, smul_neg, smul_smul]
    module
  ext i
  change b.repr ⁅u, v⁆ i = ![0, b.repr u 0 * b.repr v 2 - b.repr u 2 * b.repr v 0,
    b.repr u 0 * b.repr v 1 - b.repr u 1 * b.repr v 0] i
  rw [hbr]
  fin_cases i <;> simp

end Ex1_2

/-! ## Exercise 1.3 (p. 5): Matrices of `ad x`, `ad h`, `ad y` for `sl(2, F)` -/

section Ex1_3

variable {F : Type*} [Field F]

/-- Humphreys's standard generators `x, h, y` of `sl(2, F)` (p. 5). -/
def sl2X (F : Type*) [CommRing F] : sl (Fin 2) F :=
  ⟨!![0, 1; 0, 0], by rw [LieAlgebra.SpecialLinear.mem_sl_iff]; simp [Matrix.trace]⟩

def sl2H (F : Type*) [CommRing F] : sl (Fin 2) F :=
  ⟨!![1, 0; 0, -1], by rw [LieAlgebra.SpecialLinear.mem_sl_iff]; simp [Matrix.trace]⟩

def sl2Y (F : Type*) [CommRing F] : sl (Fin 2) F :=
  ⟨!![0, 0; 1, 0], by rw [LieAlgebra.SpecialLinear.mem_sl_iff]; simp [Matrix.trace]⟩

@[simp] theorem lie_sl2X_sl2Y : ⁅sl2X F, sl2Y F⁆ = sl2H F := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, sl2X, sl2Y, sl2H]

@[simp] theorem lie_sl2H_sl2X : ⁅sl2H F, sl2X F⁆ = (2 : F) • sl2X F := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, sl2X, sl2H]
  ring

@[simp] theorem lie_sl2H_sl2Y : ⁅sl2H F, sl2Y F⁆ = -(2 : F) • sl2Y F := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, sl2Y, sl2H]
  ring

/-- Coordinate equivalence `sl(2, F) ≃ₗ[F] (Fin 3 → F)` relative to the ordered basis `(x, h, y)`
of Exercise 1.3 (valid in every characteristic). -/
def sl2CoordEquiv (F : Type*) [Field F] : sl (Fin 2) F ≃ₗ[F] (Fin 3 → F) where
  toFun A := ![A.1 0 1, A.1 0 0, A.1 1 0]
  map_add' A B := by ext i; fin_cases i <;> rfl
  map_smul' c A := by ext i; fin_cases i <;> rfl
  invFun v := ⟨!![v 1, v 0; v 2, -v 1], by
    rw [LieAlgebra.SpecialLinear.mem_sl_iff]; simp [Matrix.trace, Fin.sum_univ_two]⟩
  left_inv A := by
    have htr : A.1 0 0 + A.1 1 1 = 0 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using LieAlgebra.SpecialLinear.mem_sl_iff.mp A.2
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · rfl
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero]
      exact (eq_neg_of_add_eq_zero_right htr).symm
  right_inv v := by ext i; fin_cases i <;> rfl

/-- Ordered basis `(x, h, y)` of `sl(2, F)` from Exercise 1.3. -/
noncomputable def sl2OrderedBasis (F : Type*) [Field F] : Module.Basis (Fin 3) F (sl (Fin 2) F) :=
  Module.Basis.ofEquivFun (sl2CoordEquiv F)

theorem sl2OrderedBasis_zero : sl2OrderedBasis F 0 = sl2X F := by
  apply (sl2CoordEquiv F).injective; ext i; fin_cases i <;> simp [sl2OrderedBasis, sl2CoordEquiv, sl2X]

theorem sl2OrderedBasis_one : sl2OrderedBasis F 1 = sl2H F := by
  apply (sl2CoordEquiv F).injective; ext i; fin_cases i <;> simp [sl2OrderedBasis, sl2CoordEquiv, sl2H]

theorem sl2OrderedBasis_two : sl2OrderedBasis F 2 = sl2Y F := by
  apply (sl2CoordEquiv F).injective; ext i; fin_cases i <;> simp [sl2OrderedBasis, sl2CoordEquiv, sl2Y]

/-- **Humphreys Exercise 1.3 (p. 5):** Matrices of `ad x`, `ad h`, `ad y` relative to the ordered
basis `(x, h, y)` of `sl(2, F)`:
`ad x ↦ [[0, -2, 0], [0, 0, 1], [0, 0, 0]]`,
`ad h ↦ [[2, 0, 0], [0, 0, 0], [0, 0, -2]]`,
`ad y ↦ [[0, 0, 0], [-1, 0, 0], [0, 2, 0]]`. -/
theorem exercise_1_3 :
    LinearMap.toMatrix (sl2OrderedBasis F) (sl2OrderedBasis F) (LieAlgebra.ad F (sl (Fin 2) F) (sl2X F)) =
      !![0, -2, 0; 0, 0, 1; 0, 0, 0] ∧
    LinearMap.toMatrix (sl2OrderedBasis F) (sl2OrderedBasis F) (LieAlgebra.ad F (sl (Fin 2) F) (sl2H F)) =
      !![2, 0, 0; 0, 0, 0; 0, 0, -2] ∧
    LinearMap.toMatrix (sl2OrderedBasis F) (sl2OrderedBasis F) (LieAlgebra.ad F (sl (Fin 2) F) (sl2Y F)) =
      !![0, 0, 0; -1, 0, 0; 0, 2, 0] := by
  have hxh : ⁅sl2X F, sl2H F⁆ = -(2 : F) • sl2X F := by
    rw [← lie_skew (sl2X F) (sl2H F), lie_sl2H_sl2X, neg_smul]
  have hyx : ⁅sl2Y F, sl2X F⁆ = -sl2H F := by
    rw [← lie_skew (sl2Y F) (sl2X F), lie_sl2X_sl2Y]
  have hyh : ⁅sl2Y F, sl2H F⁆ = (2 : F) • sl2Y F := by
    rw [← lie_skew (sl2Y F) (sl2H F), lie_sl2H_sl2Y, neg_smul, neg_neg]
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    rw [LinearMap.toMatrix_apply, LieAlgebra.ad_apply]
    fin_cases j
    · change (sl2OrderedBasis F).repr ⁅sl2X F, sl2OrderedBasis F 0⁆ i = _
      rw [sl2OrderedBasis_zero, lie_self, map_zero]; fin_cases i <;> simp
    · change (sl2OrderedBasis F).repr ⁅sl2X F, sl2OrderedBasis F 1⁆ i = _
      rw [sl2OrderedBasis_one, hxh, ← sl2OrderedBasis_zero, map_smul]; fin_cases i <;> simp
    · change (sl2OrderedBasis F).repr ⁅sl2X F, sl2OrderedBasis F 2⁆ i = _
      rw [sl2OrderedBasis_two, lie_sl2X_sl2Y, ← sl2OrderedBasis_one]; fin_cases i <;> simp
  · ext i j
    rw [LinearMap.toMatrix_apply, LieAlgebra.ad_apply]
    fin_cases j
    · change (sl2OrderedBasis F).repr ⁅sl2H F, sl2OrderedBasis F 0⁆ i = _
      rw [sl2OrderedBasis_zero, lie_sl2H_sl2X, ← sl2OrderedBasis_zero, map_smul]
      fin_cases i <;> simp
    · change (sl2OrderedBasis F).repr ⁅sl2H F, sl2OrderedBasis F 1⁆ i = _
      rw [sl2OrderedBasis_one, lie_self, map_zero]; fin_cases i <;> simp
    · change (sl2OrderedBasis F).repr ⁅sl2H F, sl2OrderedBasis F 2⁆ i = _
      rw [sl2OrderedBasis_two, lie_sl2H_sl2Y, ← sl2OrderedBasis_two, map_smul]
      fin_cases i <;> simp
  · ext i j
    rw [LinearMap.toMatrix_apply, LieAlgebra.ad_apply]
    fin_cases j
    · change (sl2OrderedBasis F).repr ⁅sl2Y F, sl2OrderedBasis F 0⁆ i = _
      rw [sl2OrderedBasis_zero, hyx, ← sl2OrderedBasis_one, map_neg]; fin_cases i <;> simp
    · change (sl2OrderedBasis F).repr ⁅sl2Y F, sl2OrderedBasis F 1⁆ i = _
      rw [sl2OrderedBasis_one, hyh, ← sl2OrderedBasis_two, map_smul]; fin_cases i <;> simp
    · change (sl2OrderedBasis F).repr ⁅sl2Y F, sl2OrderedBasis F 2⁆ i = _
      rw [sl2OrderedBasis_two, lie_self, map_zero]; fin_cases i <;> simp

end Ex1_3

/-! ## Exercise 1.4 (p. 5): Linear realization of the 2-dim nonabelian Lie algebra -/

section Ex1_4

variable {F : Type*} [Field F]

/-- Linear Lie subalgebra of `gl(2, F)` consisting of matrices `[[a, b], [0, 0]]`, realizing the
adjoint representation of `nonabelianDim2 F`. -/
def linearNonabelianDim2 (F : Type*) [Field F] :
    LieSubalgebra F (Matrix (Fin 2) (Fin 2) F) where
  carrier := { A | A 1 0 = 0 ∧ A 1 1 = 0 }
  add_mem' := fun ⟨h1, h2⟩ ⟨h3, h4⟩ => ⟨by simp [h1, h3], by simp [h2, h4]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := fun c _ ⟨h1, h2⟩ => ⟨by simp [h1], by simp [h2]⟩
  lie_mem' := fun {A B} ⟨hA0, hA1⟩ ⟨hB0, hB1⟩ => by
    constructor <;>
      simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply, Fin.sum_univ_two,
        hA0, hA1, hB0, hB1]

/-- **Humphreys Exercise 1.4 (p. 5):** Explicit Lie algebra isomorphism between `nonabelianDim2 F`
and the linear Lie subalgebra `linearNonabelianDim2 F ⊆ gl(2, F)` (sending `(a, b)` to
`[[a, b], [0, 0]]`, which is the matrix of `ad (a, b)` in the basis `(x, y)`). -/
def exercise_1_4_equiv : nonabelianDim2 F ≃ₗ⁅F⁆ linearNonabelianDim2 F where
  toFun u := ⟨!![u.1, u.2; 0, 0], ⟨rfl, rfl⟩⟩
  invFun A := (A.1 0 0, A.1 0 1)
  left_inv u := by cases u; rfl
  right_inv A := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · exact A.2.1.symm
    · exact A.2.2.symm
  map_add' u v := by apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' c u := by apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp
  map_lie' {u v} := by
    apply Subtype.ext; ext i j
    conv_rhs => rw [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket]
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Existential statement of Exercise 1.4: there exists a linear Lie subalgebra of `gl(2, F)`
isomorphic to `nonabelianDim2 F`. -/
theorem exercise_1_4 :
    ∃ K : LieSubalgebra F (Matrix (Fin 2) (Fin 2) F), Nonempty (nonabelianDim2 F ≃ₗ⁅F⁆ K) :=
  ⟨linearNonabelianDim2 F, ⟨exercise_1_4_equiv⟩⟩

end Ex1_4

/-! ## Exercise 1.5 (p. 5): Bases and dimensions of `t(n, F)`, `d(n, F)`, `n(n, F)` -/

section Ex1_5

variable {F : Type*} [Field F]

/-- Coordinate equivalence `d(n, F) ≃ₗ[F] (Fin n → F)`. -/
def diagonalCoordEquiv (n : ℕ) (F : Type*) [Field F] : diagonalLie n F ≃ₗ[F] (Fin n → F) where
  toFun A i := A.1 i i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨Matrix.diagonal v, by
    rw [TauCeti.mem_diagonalCartan_iff_isDiag]; exact Matrix.isDiag_diagonal v⟩
  left_inv A := by
    apply Subtype.ext; ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h, TauCeti.mem_diagonalCartan_iff_isDiag.mp A.2 h]
  right_inv v := by ext i; simp

/-- Coordinate equivalence `n(n, F) ≃ₗ[F] ({ p : Fin n × Fin n // p.1 < p.2 } → F)`. -/
def strictUpperTriangularCoordEquiv (n : ℕ) (F : Type*) [Field F] :
    strictUpperTriangularLie n F ≃ₗ[F] ({ p : Fin n × Fin n // p.1 < p.2 } → F) where
  toFun A p := A.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨Matrix.of fun i j => if h : i < j then v ⟨(i, j), h⟩ else 0, by
    rw [TauCeti.mem_strictUpperTriangular_iff]
    intro i j hij
    simp [not_lt.mpr hij]⟩
  left_inv A := by
    apply Subtype.ext; ext i j
    by_cases h : i < j
    · simp [h]
    · simp [h, (TauCeti.mem_strictUpperTriangular_iff.mp A.2) i j (not_lt.mp h)]
  right_inv v := by ext ⟨⟨i, j⟩, hij⟩; simp [hij]

/-- Coordinate equivalence `t(n, F) ≃ₗ[F] ({ p : Fin n × Fin n // p.1 ≤ p.2 } → F)`. -/
def upperTriangularCoordEquiv (n : ℕ) (F : Type*) [Field F] :
    upperTriangularLie n F ≃ₗ[F] ({ p : Fin n × Fin n // p.1 ≤ p.2 } → F) where
  toFun A p := A.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨Matrix.of fun i j => if h : i ≤ j then v ⟨(i, j), h⟩ else 0, by
    rw [TauCeti.mem_upperTriangular_iff]
    intro i j hij
    simp [not_le.mpr hij]⟩
  left_inv A := by
    apply Subtype.ext; ext i j
    by_cases h : i ≤ j
    · simp [h]
    · simp [h, (TauCeti.mem_upperTriangular_iff.mp A.2) i j (not_le.mp h)]
  right_inv v := by ext ⟨⟨i, j⟩, hij⟩; simp [hij]

/-- Standard bases of `d(n, F)`, `n(n, F)`, `t(n, F)`. -/
noncomputable def diagonalBasis (n : ℕ) (F : Type*) [Field F] :
    Module.Basis (Fin n) F (diagonalLie n F) :=
  Module.Basis.ofEquivFun (diagonalCoordEquiv n F)

noncomputable def strictUpperTriangularBasis (n : ℕ) (F : Type*) [Field F] :
    Module.Basis { p : Fin n × Fin n // p.1 < p.2 } F (strictUpperTriangularLie n F) :=
  Module.Basis.ofEquivFun (strictUpperTriangularCoordEquiv n F)

noncomputable def upperTriangularBasis (n : ℕ) (F : Type*) [Field F] :
    Module.Basis { p : Fin n × Fin n // p.1 ≤ p.2 } F (upperTriangularLie n F) :=
  Module.Basis.ofEquivFun (upperTriangularCoordEquiv n F)

/-- **Humphreys Exercise 1.5 (p. 5):** All §1.2 assertions about `t(n, F)`, `d(n, F)`, `n(n, F)`
together with their dimensions `n(n+1)/2`, `n`, `n(n-1)/2`. -/
theorem exercise_1_5 (n : ℕ) :
    Disjoint (diagonalLie n F).toSubmodule (strictUpperTriangularLie n F).toSubmodule ∧
    (upperTriangularLie n F).toSubmodule =
      (diagonalLie n F).toSubmodule ⊔ (strictUpperTriangularLie n F).toSubmodule ∧
    commutatorSubmodule (F := F) (diagonalLie n F).toSubmodule
      (strictUpperTriangularLie n F).toSubmodule = (strictUpperTriangularLie n F).toSubmodule ∧
    commutatorSubmodule (F := F) (upperTriangularLie n F).toSubmodule
      (upperTriangularLie n F).toSubmodule = (strictUpperTriangularLie n F).toSubmodule ∧
    Module.finrank F (diagonalLie n F) = n ∧
    Module.finrank F (strictUpperTriangularLie n F) = n * (n - 1) / 2 ∧
    Module.finrank F (upperTriangularLie n F) = n * (n + 1) / 2 := by
  refine ⟨(upperTriangular_directSum_diagonal_strictUpperTriangular n).1,
    (upperTriangular_directSum_diagonal_strictUpperTriangular n).2,
    commutator_diagonal_strictUpperTriangular n,
    commutator_upperTriangular_self n, ?_, ?_, ?_⟩
  · rw [Module.finrank_eq_card_basis (diagonalBasis n F), Fintype.card_fin]
  · rw [Module.finrank_eq_card_basis (strictUpperTriangularBasis n F)]
    have hlt := card_lt_pairs n
    omega
  · rw [Module.finrank_eq_card_basis (upperTriangularBasis n F)]
    have hle := card_le_pairs n
    omega

end Ex1_5

/-! ## Exercise 1.6 (p. 5): Eigenvalues of `ad x` when `x ∈ gl(n, F)` has `n` distinct eigenvalues -/

section Ex1_6

variable {F : Type*} [Field F]

/-- **Humphreys Exercise 1.6 (p. 5):** Let `x ∈ gl(n, F)` have `n` distinct eigenvalues
`a₁, ..., aₙ ∈ F` (witnessed by nonzero eigenvectors `v₁, ..., vₙ`). Then `ad x` is diagonalizable
with an eigenbasis `{b_{ij}}` of `n²` vectors having eigenvalues `a_i - a_j` (`1 ≤ i, j ≤ n`), and
in particular the eigenvalues of `ad x` are precisely the scalars `a_i - a_j`. -/
theorem exercise_1_6 {n : ℕ} (x : Matrix (Fin n) (Fin n) F) (a : Fin n → F)
    (hinj : Function.Injective a)
    (heig : ∀ i : Fin n, ∃ v : Fin n → F, v ≠ 0 ∧ x *ᵥ v = a i • v) :
    (∃ B : Module.Basis (Fin n × Fin n) F (Matrix (Fin n) (Fin n) F),
      ∀ i j : Fin n, LieAlgebra.ad F (Matrix (Fin n) (Fin n) F) x (B (i, j)) =
        (a i - a j) • B (i, j)) ∧
    (∀ μ : F, Module.End.HasEigenvalue (LieAlgebra.ad F (Matrix (Fin n) (Fin n) F) x) μ ↔
      ∃ i j : Fin n, μ = a i - a j) := by
  choose v hv0 hxv using heig
  -- Eigenvectors for distinct eigenvalues of `x.mulVecLin` are linearly independent, hence a basis.
  have hv_mem : ∀ i : Fin n, v i ∈ Module.End.eigenspace (Matrix.mulVecLin x) (a i) := fun i =>
    Module.End.mem_eigenspace_iff.mpr (by simpa [Matrix.mulVecLin_apply] using hxv i)
  have hv_li : LinearIndependent F v :=
    Module.End.eigenvectors_linearIndependent' (Matrix.mulVecLin x) a hinj v fun i =>
      ⟨hv_mem i, hv0 i⟩
  -- Change-of-basis matrix `P` whose `j`-th column is `v j`, so `x * P = P * diagonal a`.
  let P : Matrix (Fin n) (Fin n) F := Matrix.of fun r j => v j r
  have hP_mul : x * P = P * Matrix.diagonal a := by
    ext r j
    rw [Matrix.mul_diagonal]
    have hj := congrFun (hxv j) r
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, P, Matrix.of_apply,
      Pi.smul_apply, smul_eq_mul] at hj ⊢
    rw [hj, mul_comm]
  -- `P` is invertible because its columns form a basis `v`.
  have hP_inj : Function.Injective (Matrix.mulVecLin P) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
    have hsum : ∑ j : Fin n, w j • v j = 0 := by
      ext r
      have hr := congrFun hw r
      simpa [Matrix.mulVec, dotProduct, P, mul_comm] using hr
    have := Fintype.linearIndependent_iff.mp hv_li w hsum
    ext j; exact this j
  have hP_unit : IsUnit P.det := by
    have hbij : Function.Bijective (Matrix.mulVecLin P) :=
      ⟨hP_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hP_inj⟩
    let e := LinearEquiv.ofBijective (Matrix.mulVecLin P) hbij
    have hinv : P * LinearMap.toMatrix' (e.symm : (Fin n → F) →ₗ[F] (Fin n → F)) = 1 := by
      have hPmat : LinearMap.toMatrix' (Matrix.mulVecLin P) = P := by
        ext r c
        simp [LinearMap.toMatrix'_apply, Matrix.mulVec, dotProduct,
          Pi.single_apply]
      conv_lhs => rw [← hPmat]
      rw [← LinearMap.toMatrix'_comp]
      change LinearMap.toMatrix' (e.toLinearMap.comp e.symm.toLinearMap) = 1
      simp
    exact isUnit_iff_exists_inv.mpr ⟨(LinearMap.toMatrix' e.symm.toLinearMap).det,
      by rw [← Matrix.det_mul, hinv, Matrix.det_one]⟩
  let _ : Invertible P := Matrix.invertibleOfIsUnitDet P hP_unit
  have hx_conj : x = P * Matrix.diagonal a * ⅟P := by
    rw [← hP_mul, Matrix.mul_assoc, mul_invOf_self, Matrix.mul_one]
  -- Conjugation by `P` is a linear automorphism of `Matrix (Fin n) (Fin n) F`.
  let conjP : Matrix (Fin n) (Fin n) F ≃ₗ[F] Matrix (Fin n) (Fin n) F :=
    { toFun := fun A => P * A * ⅟P
      invFun := fun A => ⅟P * A * P
      map_add' := fun A B => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c A => by simp
      left_inv := fun A => by
        simp [Matrix.mul_assoc]
      right_inv := fun A => by
        simp [Matrix.mul_assoc] }
  let B : Module.Basis (Fin n × Fin n) F (Matrix (Fin n) (Fin n) F) :=
    (Matrix.stdBasis F (Fin n) (Fin n)).map conjP
  have hB_eig : ∀ i j : Fin n,
      LieAlgebra.ad F (Matrix (Fin n) (Fin n) F) x (B (i, j)) = (a i - a j) • B (i, j) := by
    intro i j
    have hBval : B (i, j) = P * Matrix.single i j (1 : F) * ⅟P := by
      simp [B, conjP, Matrix.stdBasis_eq_single]
    rw [hBval, LieAlgebra.ad_apply, LieRing.of_associative_ring_bracket, hx_conj]
    have hdiag_e : Matrix.diagonal a * Matrix.single i j (1 : F) -
        Matrix.single i j (1 : F) * Matrix.diagonal a =
        (a i - a j) • Matrix.single i j (1 : F) := by
      ext r c
      simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
        Matrix.single_apply, smul_eq_mul]
      by_cases h : i = r ∧ j = c
      · rcases h with ⟨rfl, rfl⟩; simp
      · simp [h]
    calc
      P * Matrix.diagonal a * ⅟P * (P * Matrix.single i j 1 * ⅟P) -
        P * Matrix.single i j 1 * ⅟P * (P * Matrix.diagonal a * ⅟P)
          = P * (Matrix.diagonal a * Matrix.single i j 1 -
              Matrix.single i j 1 * Matrix.diagonal a) * ⅟P := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
              invOf_mul_cancel_left]
      _ = P * ((a i - a j) • Matrix.single i j 1) * ⅟P := by rw [hdiag_e]
      _ = (a i - a j) • (P * Matrix.single i j 1 * ⅟P) := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨⟨B, hB_eig⟩, fun μ => ⟨?_, ?_⟩⟩
  · intro hμ
    obtain ⟨w, hw_mem, hw0⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
    have hw_eq : LieAlgebra.ad F (Matrix (Fin n) (Fin n) F) x w = μ • w :=
      Module.End.mem_eigenspace_iff.mp hw_mem
    have hex : ∃ p : Fin n × Fin n, B.repr w p ≠ 0 := by
      by_contra h
      push Not at h
      apply hw0
      rw [← B.sum_repr w]
      exact Finset.sum_eq_zero fun p _ => by rw [h p, zero_smul]
    obtain ⟨⟨i, j⟩, hij⟩ := hex
    refine ⟨i, j, ?_⟩
    have h1 := congrArg (fun M => B.repr M (i, j)) hw_eq
    have hsum : LieAlgebra.ad F (Matrix (Fin n) (Fin n) F) x w =
        ∑ p : Fin n × Fin n, (B.repr w p * (a p.1 - a p.2)) • B p := by
      conv_lhs => rw [← B.sum_repr w]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro ⟨r, c⟩ _
      rw [map_smul, hB_eig r c, smul_smul]
    rw [hsum] at h1
    have hcoeff : B.repr (∑ p : Fin n × Fin n, (B.repr w p * (a p.1 - a p.2)) • B p) (i, j) =
        B.repr w (i, j) * (a i - a j) := by
      rw [map_sum]
      have hfs : ∀ (s : Finset (Fin n × Fin n)) (g : Fin n × Fin n → (Fin n × Fin n) →₀ F),
          (∑ p ∈ s, g p) (i, j) = ∑ p ∈ s, g p (i, j) := fun s g => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert q s hq ih => simp [Finset.sum_insert hq]
      rw [hfs, Finset.sum_eq_single (i, j)]
      · simp
      · intro p _ hp; simp [hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcoeff, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h1
    exact mul_left_cancel₀ hij (by rw [mul_comm, h1])
  · rintro ⟨i, j, rfl⟩
    rw [Module.End.hasEigenvalue_iff]
    intro hbot
    have hmem : B (i, j) ∈ Module.End.eigenspace (LieAlgebra.ad F (Matrix (Fin n) (Fin n) F) x)
        (a i - a j) := Module.End.mem_eigenspace_iff.mpr (hB_eig i j)
    rw [hbot, Submodule.mem_bot] at hmem
    exact B.ne_zero (i, j) hmem

end Ex1_6

/-! ## Exercise 1.7 (p. 5): Scalar matrices `s(n, F)` and `gl(n, F) = sl(n, F) ⊕ s(n, F)` -/

section Ex1_7

variable {F : Type*} [Field F]

/-- **Humphreys Exercise 1.7 (p. 5):** The Lie subalgebra `s(n, F)` of scalar matrices
`F · I_n` in `gl(n, F)`. -/
def scalarLie (n : ℕ) (F : Type*) [Field F] :
    LieSubalgebra F (Matrix (Fin n) (Fin n) F) where
  toSubmodule := F ∙ (1 : Matrix (Fin n) (Fin n) F)
  lie_mem' := by
    intro u v hu hv
    rcases Submodule.mem_span_singleton.mp hu with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hv with ⟨b, rfl⟩
    rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
    exact Submodule.zero_mem _

/-- **Humphreys Exercise 1.7 (p. 5), second claim:** `[s(n, F), gl(n, F)] = 0` unconditionally. -/
theorem exercise_1_7_central (n : ℕ) :
    commutatorSubmodule (F := F) (scalarLie n F).toSubmodule ⊤ = ⊥ := by
  rw [eq_bot_iff, commutatorSubmodule, Submodule.span_le]
  rintro z ⟨x, hx, y, -, rfl⟩
  rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_bot, smul_lie, LieRing.of_associative_ring_bracket,
    Matrix.one_mul, Matrix.mul_one, sub_self, smul_zero]

/-- **Humphreys Exercise 1.7 (p. 5), direct sum:** If `char F = 0` or `char F ∤ n`, then
`gl(n, F) = sl(n, F) ⊕ s(n, F)` (direct sum of vector spaces) and `[s(n, F), gl(n, F)] = 0`. -/
theorem exercise_1_7 (n : ℕ) (hchar : ringChar F = 0 ∨ ¬ ringChar F ∣ n) :
    IsCompl (sl (Fin n) F).toSubmodule (scalarLie n F).toSubmodule ∧
    commutatorSubmodule (F := F) (scalarLie n F).toSubmodule ⊤ = ⊥ := by
  refine ⟨?_, exercise_1_7_central n⟩
  by_cases hn : n = 0
  · subst hn
    have htop : (sl (Fin 0) F).toSubmodule = ⊤ := by
      rw [eq_top_iff]; intro A _; rw [LieSubalgebra.mem_toSubmodule,
        LieAlgebra.SpecialLinear.mem_sl_iff]; simp [Matrix.trace]
    have hbot : (scalarLie 0 F).toSubmodule = ⊥ := by
      rw [eq_bot_iff]; intro A _; rw [Submodule.mem_bot]; ext i; exact Fin.elim0 i
    rw [htop, hbot]
    exact isCompl_top_bot
  · have hne : (n : F) ≠ 0 := by
      intro h0
      have hdvd : ringChar F ∣ n := (CharP.cast_eq_zero_iff F (ringChar F) n).mp h0
      rcases hchar with h0' | hndvd
      · rw [h0', zero_dvd_iff] at hdvd; exact hn hdvd
      · exact hndvd hdvd
    let _ : Invertible (Fintype.card (Fin n) : F) := invertibleOfNonzero (by simpa using hne)
    have hc := TauCeti.isCompl_center_derivedSeries_one_matrix (R := F) (n := Fin n)
    have hcenter : (LieAlgebra.center F (Matrix (Fin n) (Fin n) F)).toSubmodule =
        (scalarLie n F).toSubmodule :=
      TauCeti.center_matrix_toSubmodule_eq_span_one (R := F) (n := Fin n)
    have hsl : (LieAlgebra.derivedSeries F (Matrix (Fin n) (Fin n) F) 1).toSubmodule =
        (sl (Fin n) F).toSubmodule := by
      rw [TauCeti.derivedSeries_one_eq_slIdeal]
      rfl
    rw [hcenter, hsl] at hc
    exact hc.symm

end Ex1_7

/-! ## Exercise 1.8 (p. 5, FIDELITY HOLD): Dimension of `D_ℓ = o(2ℓ, F)` -/

section Ex1_8

variable {F : Type*} [Field F]

/-- **Humphreys Exercise 1.8 (p. 5), fidelity-hold counterexample in `char F = 2`:**
Over `F = ZMod 2`, for every `ℓ ≥ 1`, `dim o(2ℓ, ZMod 2) = 2ℓ² + ℓ ≠ 2ℓ² - ℓ`. -/
theorem exercise_1_8_charTwo_counterexample (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    Module.finrank (ZMod 2) (typeD (Fin ℓ) (ZMod 2)) = 2 * ℓ ^ 2 + ℓ ∧
    Module.finrank (ZMod 2) (typeD (Fin ℓ) (ZMod 2)) ≠ 2 * ℓ ^ 2 - ℓ := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hdim := finrank_typeD_of_charTwo (F := ZMod 2) (ℓ := ℓ) h2
  refine ⟨hdim, ?_⟩
  rw [hdim]
  omega

/-- **Humphreys Exercise 1.8 (p. 5), repaired theorem (`char F ≠ 2`):**
When `(2 : F) ≠ 0`, `typeDStdBasis ℓ F h2` is an explicit basis of `D_ℓ = o(2ℓ, F)` and
`dim o(2ℓ, F) = 2ℓ² - ℓ`. -/
theorem exercise_1_8 (ℓ : ℕ) (h2 : (2 : F) ≠ 0) :
    Module.finrank F (typeD (Fin ℓ) F) = 2 * ℓ ^ 2 - ℓ :=
  finrank_typeD ℓ h2

end Ex1_8

/-! ## Exercise 1.9 (p. 5, FIDELITY HOLD): `[L, L] = L` for the classical algebras -/

section Ex1_9

variable {F : Type*} [Field F]

/-- **Humphreys Exercise 1.9 (p. 5), fidelity-hold counterexample at `D_1 = o(2, F)`:**
Over any field of characteristic `≠ 2` (in particular `ℚ`), `D_1 = o(2, F)` is 1-dimensional
abelian, so `[D_1, D_1] = ⊥ ≠ ⊤`. -/
theorem exercise_1_9_typeD1_counterexample (h2 : (2 : F) ≠ 0) :
    LieAlgebra.derivedSeries F (typeD (Fin 1) F) 1 = ⊥ ∧
    LieAlgebra.derivedSeries F (typeD (Fin 1) F) 1 ≠ ⊤ := by
  have hdim : Module.finrank F (typeD (Fin 1) F) = 1 := by
    simpa using finrank_typeD (F := F) 1 h2
  have _ : IsLieAbelian (typeD (Fin 1) F) := isLieAbelian_of_finrank_eq_one (F := F) hdim
  have hbot : LieAlgebra.derivedSeries F (typeD (Fin 1) F) 1 = ⊥ := by
    rw [LieAlgebra.derivedSeries_def, ← LieAlgebra.abelian_iff_derived_one_eq_bot]
    exact (lie_abelian_iff_equiv_lie_abelian LieIdeal.topEquiv).mpr inferInstance
  have hnt : Nontrivial (typeD (Fin 1) F) :=
    Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank F (typeD (Fin 1) F))
  exact ⟨hbot, by rw [hbot]; exact bot_ne_top⟩

private lemma mem_derived_one_of_bracket {L : Type*} [LieRing L] [LieAlgebra F L] (x y : L) :
    ⁅x, y⁆ ∈ LieAlgebra.derivedSeries F L 1 := by
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero]
  exact LieSubmodule.lie_mem_lie trivial trivial

/-- **Humphreys Exercise 1.9 (p. 5), type `A_ℓ` (`ℓ ≥ 1`, `char F ≠ 2`):**
`[sl(ℓ + 1, F), sl(ℓ + 1, F)] = sl(ℓ + 1, F)`. -/
theorem exercise_1_9_typeA {ℓ : ℕ} (_hℓ : 1 ≤ ℓ) (h2 : (2 : F) ≠ 0) :
    LieAlgebra.derivedSeries F (sl (Fin (ℓ + 1)) F) 1 = ⊤ := by
  rw [eq_top_iff]
  intro A _
  have hspan : (A : sl (Fin (ℓ + 1)) F) =
      ∑ idx : SlStdIdx ℓ, (slStdBasis ℓ F).repr A idx • slStdBasis ℓ F idx :=
    ((slStdBasis ℓ F).sum_repr A).symm
  rw [hspan]
  refine Submodule.sum_mem _ fun idx _ => Submodule.smul_mem _ _ ?_
  rw [slStdBasis_apply]
  cases idx with
  | inl p =>
    rcases p with ⟨⟨i, j⟩, hij⟩
    have hbr : ⁅LieAlgebra.SpecialLinear.singleSubSingle i j (1 : F),
        LieAlgebra.SpecialLinear.single i j hij (1 : F)⁆ =
        (2 : F) • LieAlgebra.SpecialLinear.single i j hij (1 : F) := by
      apply Subtype.ext
      simp only [LieSubalgebra.coe_bracket, val_singleSubSingle, val_single, SetLike.val_smul,
        Matrix.lie_single_self_sub_single_self_single hij (1 : F), mul_one, Matrix.smul_single,
        smul_eq_mul]
    have hmem := mem_derived_one_of_bracket (F := F)
      (LieAlgebra.SpecialLinear.singleSubSingle i j (1 : F))
      (LieAlgebra.SpecialLinear.single i j hij (1 : F))
    rw [hbr] at hmem
    simp only [slStdVec]
    simpa [smul_smul, inv_mul_cancel₀ h2] using Submodule.smul_mem _ (2 : F)⁻¹ hmem
  | inr k =>
    have hne : k.castSucc ≠ k.succ := by
      intro h; have := congrArg Fin.val h; simp at this
    have hbr : ⁅LieAlgebra.SpecialLinear.single k.castSucc k.succ hne (1 : F),
        LieAlgebra.SpecialLinear.single k.succ k.castSucc hne.symm (1 : F)⁆ =
        LieAlgebra.SpecialLinear.singleSubSingle k.castSucc k.succ (1 : F) := by
      apply Subtype.ext
      simp [LieSubalgebra.coe_bracket]
    rw [slStdVec, ← hbr]
    exact mem_derived_one_of_bracket _ _

/-- **Humphreys Exercise 1.9 (p. 5), type `C_ℓ` (`ℓ ≥ 1`, `char F ≠ 2`):**
`[sp(2ℓ, F), sp(2ℓ, F)] = sp(2ℓ, F)`. -/
theorem exercise_1_9_typeC {ℓ : ℕ} (h2 : (2 : F) ≠ 0) :
    LieAlgebra.derivedSeries F (sp (Fin ℓ) F) 1 = ⊤ := by
  rw [eq_top_iff]
  intro A _
  have hspan := ((spStdBasis ℓ F).sum_repr A).symm
  rw [hspan]
  refine Submodule.sum_mem _ fun idx _ => Submodule.smul_mem _ _ ?_
  -- Helper: diagonal `H_i = e_{i,i} - e_{ℓ+i, ℓ+i} ∈ sp(2ℓ, F)`.
  let H : Fin ℓ → sp (Fin ℓ) F := fun i => spStdBasis ℓ F (Sum.inl (i, i))
  have hH_val : ∀ i : Fin ℓ, (H i : Matrix _ _ F) =
      Matrix.single (Sum.inl i) (Sum.inl i) (1 : F) -
      Matrix.single (Sum.inr i) (Sum.inr i) (1 : F) := fun i => coe_spStdBasis_apply ℓ (Sum.inl (i, i))
  cases idx with
  | inl ij =>
    rcases ij with ⟨i, j⟩
    by_cases hij : i = j
    · subst hij
      -- `H_i = [e_{i, ℓ+i}, e_{ℓ+i, i}]`
      let epos := spStdBasis ℓ F (Sum.inr (Sum.inl ⟨(i, i), le_rfl⟩))
      let eneg := spStdBasis ℓ F (Sum.inr (Sum.inr ⟨(i, i), le_rfl⟩))
      have hbr : ⁅epos, eneg⁆ = spStdBasis ℓ F (Sum.inl (i, i)) := by
        apply Subtype.ext
        rw [LieSubalgebra.coe_bracket, coe_spStdBasis_apply, coe_spStdBasis_apply,
          coe_spStdBasis_apply]
        simp [spStdMat]
      rw [← hbr]
      exact mem_derived_one_of_bracket epos eneg
    · -- `e_{ij} - e_{ℓ+j, ℓ+i} = [H_i, e_{ij} - e_{ℓ+j, ℓ+i}]`
      have hbr : ⁅H i, spStdBasis ℓ F (Sum.inl (i, j))⁆ = spStdBasis ℓ F (Sum.inl (i, j)) := by
        apply Subtype.ext
        rw [LieSubalgebra.coe_bracket, hH_val i, coe_spStdBasis_apply]
        simp [spStdMat, sub_lie, lie_sub, Matrix.lie_single_single, hij, Ne.symm hij]
      rw [← hbr]
      exact mem_derived_one_of_bracket (H i) (spStdBasis ℓ F (Sum.inl (i, j)))
  | inr rest =>
    cases rest with
    | inl p =>
      rcases p with ⟨⟨i, j⟩, hij⟩
      by_cases heq : i = j
      · subst heq
        have hbr : ⁅H i, spStdBasis ℓ F (Sum.inr (Sum.inl ⟨(i, i), hij⟩))⁆ =
            (2 : F) • spStdBasis ℓ F (Sum.inr (Sum.inl ⟨(i, i), hij⟩)) := by
          apply Subtype.ext
          rw [LieSubalgebra.coe_bracket, hH_val i, SetLike.val_smul, coe_spStdBasis_apply]
          simp [spStdMat, sub_lie, Matrix.lie_single_single, two_smul]
        have hmem := mem_derived_one_of_bracket (F := F) (H i)
          (spStdBasis ℓ F (Sum.inr (Sum.inl ⟨(i, i), hij⟩)))
        rw [hbr] at hmem
        simpa [smul_smul, inv_mul_cancel₀ h2] using Submodule.smul_mem _ (2 : F)⁻¹ hmem
      · have hbr : ⁅H i, spStdBasis ℓ F (Sum.inr (Sum.inl ⟨(i, j), hij⟩))⁆ =
            spStdBasis ℓ F (Sum.inr (Sum.inl ⟨(i, j), hij⟩)) := by
          apply Subtype.ext
          rw [LieSubalgebra.coe_bracket, hH_val i, coe_spStdBasis_apply]
          simp [spStdMat, heq, Ne.symm heq, sub_lie, lie_add, Matrix.lie_single_single]
        rw [← hbr]
        exact mem_derived_one_of_bracket (H i) (spStdBasis ℓ F (Sum.inr (Sum.inl ⟨(i, j), hij⟩)))
    | inr p =>
      rcases p with ⟨⟨i, j⟩, hij⟩
      by_cases heq : i = j
      · subst heq
        have hbr : ⁅H i, spStdBasis ℓ F (Sum.inr (Sum.inr ⟨(i, i), hij⟩))⁆ =
            -(2 : F) • spStdBasis ℓ F (Sum.inr (Sum.inr ⟨(i, i), hij⟩)) := by
          apply Subtype.ext
          rw [LieSubalgebra.coe_bracket, hH_val i, SetLike.val_smul, coe_spStdBasis_apply]
          simp [spStdMat, Matrix.lie_single_single, neg_smul, two_smul, sub_eq_add_neg]
        have hmem := mem_derived_one_of_bracket (F := F) (H i)
          (spStdBasis ℓ F (Sum.inr (Sum.inr ⟨(i, i), hij⟩)))
        rw [hbr] at hmem
        have h1 := Submodule.smul_mem _ (-(2 : F)⁻¹) hmem
        rwa [smul_smul, neg_mul, mul_neg, neg_neg, inv_mul_cancel₀ h2, one_smul] at h1
      · have hbr : ⁅H i, spStdBasis ℓ F (Sum.inr (Sum.inr ⟨(i, j), hij⟩))⁆ =
            -(spStdBasis ℓ F (Sum.inr (Sum.inr ⟨(i, j), hij⟩))) := by
          apply Subtype.ext
          rw [LieSubalgebra.coe_bracket, hH_val i, NegMemClass.coe_neg, coe_spStdBasis_apply]
          simp [spStdMat, heq, Ne.symm heq, lie_add, Matrix.lie_single_single,
            sub_eq_add_neg]
          abel
        have hmem := mem_derived_one_of_bracket (F := F) (H i)
          (spStdBasis ℓ F (Sum.inr (Sum.inr ⟨(i, j), hij⟩)))
        rw [hbr] at hmem
        simpa using Submodule.neg_mem _ hmem

/-- **Humphreys Exercise 1.9 (p. 5), type `D_ℓ` (`ℓ ≥ 2`, `char F ≠ 2`):**
`[o(2ℓ, F), o(2ℓ, F)] = o(2ℓ, F)`. -/
theorem exercise_1_9_typeD {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (h2 : (2 : F) ≠ 0) :
    LieAlgebra.derivedSeries F (typeD (Fin ℓ) F) 1 = ⊤ := by
  rw [eq_top_iff]
  intro A _
  have hspan := ((typeDStdBasis ℓ F h2).sum_repr A).symm
  rw [hspan]
  refine Submodule.sum_mem _ fun idx _ => Submodule.smul_mem _ _ ?_
  let H : Fin ℓ → typeD (Fin ℓ) F := fun i => typeDStdBasis ℓ F h2 (Sum.inl (i, i))
  have hH_val : ∀ i : Fin ℓ, (H i : Matrix _ _ F) =
      Matrix.single (Sum.inl i) (Sum.inl i) (1 : F) -
      Matrix.single (Sum.inr i) (Sum.inr i) (1 : F) :=
    fun i => coe_typeDStdBasis_apply ℓ h2 (Sum.inl (i, i))
  cases idx with
  | inl ij =>
    rcases ij with ⟨i, j⟩
    by_cases hij : i = j
    · subst hij
      -- Pick any `k ≠ i` (exists since `ℓ ≥ 2`).
      have hex_k : ∃ k : Fin ℓ, k ≠ i := by
        by_cases h0 : (⟨0, by omega⟩ : Fin ℓ) = i
        · exact ⟨⟨1, by omega⟩, fun h => by
            have := congrArg Fin.val (h.trans h0.symm); simp at this⟩
        · exact ⟨⟨0, by omega⟩, h0⟩
      obtain ⟨k, hki⟩ := hex_k
      -- `[e_{ik} - e_{ℓ+k, ℓ+i}, e_{ki} - e_{ℓ+i, ℓ+k}] = H_i - H_k`
      have hdiff : ⁅typeDStdBasis ℓ F h2 (Sum.inl (i, k)),
          typeDStdBasis ℓ F h2 (Sum.inl (k, i))⁆ = H i - H k := by
        apply Subtype.ext
        rw [LieSubalgebra.coe_bracket, AddSubgroupClass.coe_sub, coe_typeDStdBasis_apply,
          coe_typeDStdBasis_apply, hH_val i, hH_val k]
        simp only [typeDStdMat, sub_lie, lie_sub, Matrix.lie_single_single, reduceCtorEq,
          ↓reduceIte, mul_one, sub_zero, zero_sub]
        abel
      -- Depending on `i < k` or `k < i`, `[N_{ik}, P_{ki}] = H_i + H_k`.
      have hsum_mem : H i + H k ∈ LieAlgebra.derivedSeries F (typeD (Fin ℓ) F) 1 := by
        rcases lt_or_gt_of_ne hki.symm with hik | hki_lt
        · have hplus : ⁅typeDStdBasis ℓ F h2 (Sum.inr (Sum.inl ⟨(i, k), hik⟩)),
              typeDStdBasis ℓ F h2 (Sum.inr (Sum.inr ⟨(i, k), hik⟩))⁆ = -(H i + H k) := by
            apply Subtype.ext
            rw [LieSubalgebra.coe_bracket, NegMemClass.coe_neg, AddMemClass.coe_add,
              coe_typeDStdBasis_apply, coe_typeDStdBasis_apply, hH_val i, hH_val k]
            simp only [typeDStdMat, sub_lie, lie_sub, Matrix.lie_single_single, Sum.inl.injEq,
              Sum.inr.injEq, ne_of_lt hik, ne_of_gt hik, ↓reduceIte, mul_one,
              sub_zero, zero_sub]
            abel
          have hm := mem_derived_one_of_bracket (F := F)
            (typeDStdBasis ℓ F h2 (Sum.inr (Sum.inl ⟨(i, k), hik⟩)))
            (typeDStdBasis ℓ F h2 (Sum.inr (Sum.inr ⟨(i, k), hik⟩)))
          rw [hplus] at hm
          simpa using Submodule.neg_mem _ hm
        · have hplus : ⁅typeDStdBasis ℓ F h2 (Sum.inr (Sum.inl ⟨(k, i), hki_lt⟩)),
              typeDStdBasis ℓ F h2 (Sum.inr (Sum.inr ⟨(k, i), hki_lt⟩))⁆ = -(H i + H k) := by
            apply Subtype.ext
            rw [LieSubalgebra.coe_bracket, NegMemClass.coe_neg, AddMemClass.coe_add,
              coe_typeDStdBasis_apply, coe_typeDStdBasis_apply, hH_val i, hH_val k]
            simp only [typeDStdMat, sub_lie, lie_sub, Matrix.lie_single_single, Sum.inl.injEq,
              Sum.inr.injEq, ne_of_lt hki_lt, ne_of_gt hki_lt, ↓reduceIte, mul_one,
              sub_zero, zero_sub]
            abel
          have hm := mem_derived_one_of_bracket (F := F)
            (typeDStdBasis ℓ F h2 (Sum.inr (Sum.inl ⟨(k, i), hki_lt⟩)))
            (typeDStdBasis ℓ F h2 (Sum.inr (Sum.inr ⟨(k, i), hki_lt⟩)))
          rw [hplus] at hm
          simpa using Submodule.neg_mem _ hm
      have hdiff_mem : H i - H k ∈ LieAlgebra.derivedSeries F (typeD (Fin ℓ) F) 1 := by
        rw [← hdiff]; exact mem_derived_one_of_bracket _ _
      have h2Hi : (2 : F) • H i ∈ LieAlgebra.derivedSeries F (typeD (Fin ℓ) F) 1 := by
        have hadd := Submodule.add_mem _ hdiff_mem hsum_mem
        have heq : (H i - H k) + (H i + H k) = (2 : F) • H i := by rw [two_smul]; abel
        rwa [heq] at hadd
      simpa [H, smul_smul, inv_mul_cancel₀ h2] using Submodule.smul_mem _ (2 : F)⁻¹ h2Hi
    · have hbr : ⁅H i, typeDStdBasis ℓ F h2 (Sum.inl (i, j))⁆ =
          typeDStdBasis ℓ F h2 (Sum.inl (i, j)) := by
        apply Subtype.ext
        rw [LieSubalgebra.coe_bracket, hH_val i, coe_typeDStdBasis_apply]
        simp [typeDStdMat, sub_lie, lie_sub, Matrix.lie_single_single, hij, Ne.symm hij]
      rw [← hbr]
      exact mem_derived_one_of_bracket (H i) _
  | inr rest =>
    cases rest with
    | inl p =>
      rcases p with ⟨⟨i, j⟩, hij⟩
      have hbr : ⁅H i, typeDStdBasis ℓ F h2 (Sum.inr (Sum.inl ⟨(i, j), hij⟩))⁆ =
          typeDStdBasis ℓ F h2 (Sum.inr (Sum.inl ⟨(i, j), hij⟩)) := by
        apply Subtype.ext
        rw [LieSubalgebra.coe_bracket, hH_val i, coe_typeDStdBasis_apply]
        simp [typeDStdMat, ne_of_lt hij, ne_of_gt hij, sub_lie, lie_sub, Matrix.lie_single_single]
      rw [← hbr]
      exact mem_derived_one_of_bracket (H i) _
    | inr p =>
      rcases p with ⟨⟨i, j⟩, hij⟩
      have hbr : ⁅H i, typeDStdBasis ℓ F h2 (Sum.inr (Sum.inr ⟨(i, j), hij⟩))⁆ =
          -(typeDStdBasis ℓ F h2 (Sum.inr (Sum.inr ⟨(i, j), hij⟩))) := by
        apply Subtype.ext
        rw [LieSubalgebra.coe_bracket, hH_val i, NegMemClass.coe_neg, coe_typeDStdBasis_apply]
        simp [typeDStdMat, ne_of_lt hij, ne_of_gt hij, sub_lie, lie_sub, Matrix.lie_single_single]
        abel
      have hm := mem_derived_one_of_bracket (F := F) (H i)
        (typeDStdBasis ℓ F h2 (Sum.inr (Sum.inr ⟨(i, j), hij⟩)))
      rw [hbr] at hm
      simpa using Submodule.neg_mem _ hm

/-- **Humphreys Exercise 1.9 (p. 5), type `B_ℓ` (`ℓ ≥ 1`, `char F ≠ 2`):**
`[o(2ℓ + 1, F), o(2ℓ + 1, F)] = o(2ℓ + 1, F)`. -/
theorem exercise_1_9_typeB {ℓ : ℕ} (h2 : (2 : F) ≠ 0) :
    LieAlgebra.derivedSeries F (humphreysTypeB ℓ F) 1 = ⊤ := by
  -- Helper: embed `D_ℓ` into `B_ℓ`, and construct the `2ℓ` row-1/col-1 basis elements `U_i, V_i`.
  let embD : typeD (Fin ℓ) F →ₗ⁅F⁆ humphreysTypeB ℓ F :=
    { toFun := fun D => ⟨Matrix.fromBlocks 0 0 0 D.1,
        (mem_humphreysTypeB_fromBlocks_iff 0 0 0 D.1).mpr ⟨neg_zero.symm, by simp, D.2⟩⟩
      map_add' := fun A B => by apply Subtype.ext; simp [Matrix.fromBlocks_add]
      map_smul' := fun c A => by apply Subtype.ext; simp [Matrix.fromBlocks_smul]
      map_lie' := fun {A B} => by
        apply Subtype.ext; ext a b
        simp only [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
          Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero]
        rcases a with ⟨⟩ | a <;> rcases b with ⟨⟩ | b <;> simp }
  let U : Fin ℓ → humphreysTypeB ℓ F := fun i =>
    ⟨Matrix.single (Sum.inl ()) (Sum.inr (Sum.inl i)) (1 : F) -
     Matrix.single (Sum.inr (Sum.inr i)) (Sum.inl ()) (1 : F), by
      simp only [humphreysTypeB, mem_skewAdjointMatricesLieSubalgebra,
        mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
      ext a b
      rcases a with ⟨⟩ | a | a <;> rcases b with ⟨⟩ | b | b <;>
        simp [humphreysSB, JD, Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply,
          Matrix.fromBlocks, Fintype.sum_sum_type, eq_comm]⟩
  let V : Fin ℓ → humphreysTypeB ℓ F := fun i =>
    ⟨Matrix.single (Sum.inl ()) (Sum.inr (Sum.inr i)) (1 : F) -
     Matrix.single (Sum.inr (Sum.inl i)) (Sum.inl ()) (1 : F), by
      simp only [humphreysTypeB, mem_skewAdjointMatricesLieSubalgebra,
        mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
      ext a b
      rcases a with ⟨⟩ | a | a <;> rcases b with ⟨⟩ | b | b <;>
        simp [humphreysSB, JD, Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply,
          Matrix.fromBlocks, Fintype.sum_sum_type, eq_comm]⟩
  let H : Fin ℓ → humphreysTypeB ℓ F := fun i => embD (typeDStdBasis ℓ F h2 (Sum.inl (i, i)))
  have hH_val : ∀ i : Fin ℓ, (H i).1 =
      Matrix.single (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) (1 : F) -
      Matrix.single (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr i)) (1 : F) := fun i => by
    ext a b
    change Matrix.fromBlocks (0 : Matrix Unit Unit F) 0 0
        (typeDStdBasis ℓ F h2 (Sum.inl (i, i)) : Matrix _ _ F) a b = _
    rw [coe_typeDStdBasis_apply]
    rcases a with ⟨⟩ | a | a <;> rcases b with ⟨⟩ | b | b <;>
      simp [typeDStdMat, Matrix.single_apply]
  -- Step 1: `[U i, V i] = H i`, so every `H i ∈ [B_ℓ, B_ℓ]`.
  have hUV : ∀ i : Fin ℓ, ⁅U i, V i⁆ = H i := fun i => by
    apply Subtype.ext
    rw [LieSubalgebra.coe_bracket, hH_val i]
    simp [U, V, sub_lie, lie_sub, Matrix.lie_single_single]
  -- Step 2: `[H i, U i] = -U i` and `[H i, V i] = V i`, so all `U i, V i ∈ [B_ℓ, B_ℓ]`.
  have hHU : ∀ i : Fin ℓ, ⁅H i, U i⁆ = -U i := fun i => by
    apply Subtype.ext
    rw [LieSubalgebra.coe_bracket, NegMemClass.coe_neg, hH_val i]
    simp [U, sub_lie, lie_sub, Matrix.lie_single_single]
    abel
  have hHV : ∀ i : Fin ℓ, ⁅H i, V i⁆ = V i := fun i => by
    apply Subtype.ext
    rw [LieSubalgebra.coe_bracket, hH_val i]
    simp [V, sub_lie, lie_sub, Matrix.lie_single_single]
  -- Step 3: Every `embD (typeDStdBasis idx) ∈ [B_ℓ, B_ℓ]`.
  have hD_mem : ∀ idx : TypeDStdIdx ℓ,
      embD (typeDStdBasis ℓ F h2 idx) ∈ LieAlgebra.derivedSeries F (humphreysTypeB ℓ F) 1 := by
    intro idx
    cases idx with
    | inl ij =>
      rcases ij with ⟨i, j⟩
      by_cases hij : i = j
      · subst hij
        change H i ∈ _
        rw [← hUV i]; exact mem_derived_one_of_bracket (U i) (V i)
      · have hbr : ⁅H i, embD (typeDStdBasis ℓ F h2 (Sum.inl (i, j)))⁆ =
            embD (typeDStdBasis ℓ F h2 (Sum.inl (i, j))) := by
          rw [← embD.map_lie]
          congr 1
          apply Subtype.ext
          rw [LieSubalgebra.coe_bracket, coe_typeDStdBasis_apply, coe_typeDStdBasis_apply]
          simp [typeDStdMat, sub_lie, lie_sub, Matrix.lie_single_single, hij, Ne.symm hij]
        rw [← hbr]
        exact mem_derived_one_of_bracket (H i) _
    | inr rest =>
      cases rest with
      | inl p =>
        rcases p with ⟨⟨i, j⟩, hij⟩
        have hbr : ⁅H i, embD (typeDStdBasis ℓ F h2 (Sum.inr (Sum.inl ⟨(i, j), hij⟩)))⁆ =
            embD (typeDStdBasis ℓ F h2 (Sum.inr (Sum.inl ⟨(i, j), hij⟩))) := by
          rw [← embD.map_lie]
          congr 1
          apply Subtype.ext
          rw [LieSubalgebra.coe_bracket, coe_typeDStdBasis_apply, coe_typeDStdBasis_apply]
          simp [typeDStdMat, ne_of_lt hij, ne_of_gt hij, sub_lie, lie_sub, Matrix.lie_single_single]
        rw [← hbr]
        exact mem_derived_one_of_bracket (H i) _
      | inr p =>
        rcases p with ⟨⟨i, j⟩, hij⟩
        have hbr : ⁅H i, embD (typeDStdBasis ℓ F h2 (Sum.inr (Sum.inr ⟨(i, j), hij⟩)))⁆ =
            -(embD (typeDStdBasis ℓ F h2 (Sum.inr (Sum.inr ⟨(i, j), hij⟩)))) := by
          rw [← embD.map_lie, ← map_neg]
          congr 1
          apply Subtype.ext
          rw [LieSubalgebra.coe_bracket, NegMemClass.coe_neg, coe_typeDStdBasis_apply,
            coe_typeDStdBasis_apply]
          simp [typeDStdMat, ne_of_lt hij, ne_of_gt hij, sub_lie, lie_sub, Matrix.lie_single_single]
          abel
        have hm := mem_derived_one_of_bracket (F := F) (H i)
          (embD (typeDStdBasis ℓ F h2 (Sum.inr (Sum.inr ⟨(i, j), hij⟩))))
        rw [hbr] at hm
        simpa using Submodule.neg_mem _ hm
  -- Step 4: Any `A ∈ humphreysTypeB ℓ F` decomposes as `embD D + ∑ c_i U_i + ∑ d_i V_i`.
  rw [eq_top_iff]
  intro A _
  let p := humphreysTypeBEquivProd ℓ F h2 A
  have hdecomp : A = embD p.1 +
      (∑ i : Fin ℓ, p.2 (Sum.inl i) • U i) + (∑ i : Fin ℓ, p.2 (Sum.inr i) • V i) := by
    apply (humphreysTypeBEquivProd ℓ F h2).injective
    ext i j
    · simp [humphreysTypeBEquivProd, embD, U, V, p, Matrix.toBlocks₂₂, Matrix.sum_apply,
        Matrix.single_apply]
    · have hcoe_sum : ∀ f : Fin ℓ → humphreysTypeB ℓ F,
          (∑ x : Fin ℓ, f x).1 = ∑ x : Fin ℓ, (f x).1 :=
        fun f => map_sum (humphreysTypeB ℓ F).incl.toLinearMap f _
      change A.1 (Sum.inl ()) (Sum.inr i) =
        (embD p.1 + (∑ x : Fin ℓ, p.2 (Sum.inl x) • U x) +
          ∑ x : Fin ℓ, p.2 (Sum.inr x) • V x).1 (Sum.inl ()) (Sum.inr i)
      simp only [AddMemClass.coe_add, hcoe_sum, SetLike.val_smul,
        Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      have hemb0 : (embD p.1).1 (Sum.inl ()) (Sum.inr i) = 0 := rfl
      rw [hemb0, zero_add]
      rcases i with k | k
      · have hV0 : ∑ x : Fin ℓ, p.2 (Sum.inr x) * (V x).1 (Sum.inl ()) (Sum.inr (Sum.inl k)) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp [V]
        rw [hV0, add_zero, Finset.sum_eq_single k]
        · simp [U, p, humphreysTypeBEquivProd]
        · intro x _ hxk; simp [U, hxk]
        · intro h; exact absurd (Finset.mem_univ k) h
      · have hU0 : ∑ x : Fin ℓ, p.2 (Sum.inl x) * (U x).1 (Sum.inl ()) (Sum.inr (Sum.inr k)) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp [U]
        rw [hU0, zero_add, Finset.sum_eq_single k]
        · simp [V, p, humphreysTypeBEquivProd]
        · intro x _ hxk; simp [V, hxk]
        · intro h; exact absurd (Finset.mem_univ k) h
  rw [hdecomp]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · rw [← (typeDStdBasis ℓ F h2).sum_repr p.1, map_sum]
    exact Submodule.sum_mem _ fun idx _ => by
      rw [map_smul]; exact Submodule.smul_mem _ _ (hD_mem idx)
  · refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    have hm := mem_derived_one_of_bracket (F := F) (H i) (U i)
    rw [hHU i] at hm
    simpa using Submodule.neg_mem _ hm
  · refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    rw [← hHV i]; exact mem_derived_one_of_bracket (H i) (V i)

end Ex1_9

/-! ## Exercise 1.10 (p. 6, FIDELITY HOLD): Low-rank classical Lie algebra isomorphisms -/

section Ex1_10

variable {F : Type*} [Field F]

/-- **Humphreys Exercise 1.10 (p. 6), fidelity-hold counterexamples in `char F = 2`:**
Over `ZMod 2`, the orthogonal algebras `B_ℓ` and `D_ℓ` have strictly larger dimensions than over
fields of characteristic `≠ 2`, breaking every low-rank orthogonal isomorphism:
`dim B_1 = 6 ≠ 3 = dim A_1`, `dim D_1 = 3 ≠ 1`, `dim B_2 = 15 ≠ 10 = dim C_2`,
`dim D_3 = 21 ≠ 15 = dim A_3`, and `dim D_2 = 10 ≠ 6 = dim (A_1 × A_1)`. -/
theorem exercise_1_10_charTwo_counterexamples :
    Module.finrank (ZMod 2) (humphreysTypeB 1 (ZMod 2)) ≠
      Module.finrank (ZMod 2) (sl (Fin 2) (ZMod 2)) ∧
    Module.finrank (ZMod 2) (typeD (Fin 1) (ZMod 2)) ≠ 1 ∧
    Module.finrank (ZMod 2) (humphreysTypeB 2 (ZMod 2)) ≠
      Module.finrank (ZMod 2) (sp (Fin 2) (ZMod 2)) ∧
    Module.finrank (ZMod 2) (typeD (Fin 3) (ZMod 2)) ≠
      Module.finrank (ZMod 2) (sl (Fin 4) (ZMod 2)) ∧
    Module.finrank (ZMod 2) (typeD (Fin 2) (ZMod 2)) ≠
      Module.finrank (ZMod 2) (sl (Fin 2) (ZMod 2) × sl (Fin 2) (ZMod 2)) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [finrank_humphreysTypeB_of_charTwo 1 h2, finrank_sl_succ 1,
    finrank_typeD_of_charTwo (ℓ := 1) h2, finrank_humphreysTypeB_of_charTwo 2 h2,
    finrank_sp 2, finrank_typeD_of_charTwo (ℓ := 3) h2, finrank_sl_succ 3,
    finrank_typeD_of_charTwo (ℓ := 2) h2, Module.finrank_prod, finrank_sl_succ 1]
  decide

/-- **Humphreys Exercise 1.10 (p. 6): `A_1 = sl(2, F) ≃ C_1 = sp(2, F)`** (valid in ALL
characteristics!). -/
def exercise_1_10_A1_equiv_C1 : sl (Fin 2) F ≃ₗ⁅F⁆ sp (Fin 1) F := by
  let e : Fin 2 ≃ Fin 1 ⊕ Fin 1 :=
    { toFun := fun i => if i = 0 then Sum.inl 0 else Sum.inr 0
      invFun := fun s => match s with | Sum.inl _ => 0 | Sum.inr _ => 1
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun s => by rcases s with a | a <;> fin_cases a <;> rfl }
  refine
    { toFun := fun A => ⟨Matrix.reindex e e A.1, by
        rw [LieAlgebra.Symplectic.mem_sp]
        have htr : A.1 0 0 + A.1 1 1 = 0 := by
          simpa [Matrix.trace, Fin.sum_univ_two] using LieAlgebra.SpecialLinear.mem_sl_iff.mp A.2
        ext a b
        rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
          simp [Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.reindex_apply, e]
        · linear_combination -htr
        · linear_combination htr⟩
      invFun := fun B => ⟨Matrix.reindex e.symm e.symm B.1, by
        rw [LieAlgebra.SpecialLinear.mem_sl_iff]
        have htr := trace_eq_zero_of_mem_sp_humphreys B.2
        simpa [Matrix.trace, Fin.sum_univ_two, Fintype.sum_sum_type, Matrix.reindex_apply, e] using htr⟩
      left_inv := fun A => by apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [e]
      right_inv := fun B => by
        apply Subtype.ext; ext a b
        rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;> simp [e]
      map_add' := fun A B => by apply Subtype.ext; ext a b; simp [Matrix.reindex_apply]
      map_smul' := fun c A => by apply Subtype.ext; ext a b; simp [Matrix.reindex_apply]
      map_lie' := fun {A B} => by
        apply Subtype.ext; ext a b
        rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
          simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
            Matrix.mul_apply, Fin.sum_univ_two, Fintype.sum_sum_type, Matrix.reindex_apply, e] }

private def phiA1B1Mat (A : Matrix (Fin 2) (Fin 2) F) :
    Matrix (Unit ⊕ (Fin 1 ⊕ Fin 1)) (Unit ⊕ (Fin 1 ⊕ Fin 1)) F :=
  Matrix.of fun a b =>
    match a, b with
    | Sum.inl _, Sum.inr (Sum.inl _) => -(2 : F) * A 1 0
    | Sum.inl _, Sum.inr (Sum.inr _) => A 0 1
    | Sum.inr (Sum.inl _), Sum.inl _ => -A 0 1
    | Sum.inr (Sum.inr _), Sum.inl _ => (2 : F) * A 1 0
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => (2 : F) * A 0 0
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => -(2 : F) * A 0 0
    | _, _ => 0

private lemma fromBlocks_sub {l m n o : Type*}
    (A₁ A₂ : Matrix l n F) (B₁ B₂ : Matrix l o F)
    (C₁ C₂ : Matrix m n F) (D₁ D₂ : Matrix m o F) :
    Matrix.fromBlocks A₁ B₁ C₁ D₁ - Matrix.fromBlocks A₂ B₂ C₂ D₂ =
      Matrix.fromBlocks (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp

private lemma phiA1B1Mat_mem (A : Matrix (Fin 2) (Fin 2) F) :
    phiA1B1Mat A ∈ humphreysTypeB 1 F := by
  simp only [humphreysTypeB, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
  ext a b
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;>
    simp [phiA1B1Mat, humphreysSB, JD, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.eq_zero]

private lemma phiA1B1Mat_lie (A B : Matrix (Fin 2) (Fin 2) F)
    (hA11 : A 1 1 = -A 0 0) (hB11 : B 1 1 = -B 0 0) :
    phiA1B1Mat (A * B - B * A) =
      phiA1B1Mat A * phiA1B1Mat B - phiA1B1Mat B * phiA1B1Mat A := by
  ext a b
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;>
    simp [phiA1B1Mat, Matrix.mul_apply, Fin.sum_univ_two, Fintype.sum_sum_type,
      hA11, hB11] <;> ring

/-- **Humphreys Exercise 1.10 (p. 6): `A_1 = sl(2, F) ≃ B_1 = o(3, F)`** for every field `F` with
`char F ≠ 2` (no square roots needed!). Sends `h ↦ 2(e₂₂ - e₃₃)`, `x ↦ e₁₃ - e₂₁`,
`y ↦ -2(e₁₂ - e₃₁)`. -/
def exercise_1_10_A1_equiv_B1 (h2 : (2 : F) ≠ 0) :
    sl (Fin 2) F ≃ₗ⁅F⁆ humphreysTypeB 1 F where
  toFun A := ⟨phiA1B1Mat A.1, phiA1B1Mat_mem A.1⟩
  invFun B :=
    ⟨!![(2 : F)⁻¹ * B.1 (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inl 0)),
        B.1 (Sum.inl ()) (Sum.inr (Sum.inr 0));
        -(2 : F)⁻¹ * B.1 (Sum.inl ()) (Sum.inr (Sum.inl 0)),
        -(2 : F)⁻¹ * B.1 (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inl 0))], by
      rw [LieAlgebra.SpecialLinear.mem_sl_iff]; simp [Matrix.trace, Fin.sum_univ_two]⟩
  left_inv A := by
    have htr : A.1 0 0 + A.1 1 1 = 0 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using LieAlgebra.SpecialLinear.mem_sl_iff.mp A.2
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [phiA1B1Mat, inv_mul_cancel_left₀ h2]
    · exact (eq_neg_of_add_eq_zero_right htr).symm
  right_inv B := by
    have hB' : B.1 = Matrix.fromBlocks B.1.toBlocks₁₁ B.1.toBlocks₁₂
        B.1.toBlocks₂₁ B.1.toBlocks₂₂ := (Matrix.fromBlocks_toBlocks B.1).symm
    have ⟨ha, hc, hD⟩ := (mem_humphreysTypeB_fromBlocks_iff B.1.toBlocks₁₁ B.1.toBlocks₁₂
      B.1.toBlocks₂₁ B.1.toBlocks₂₂).mp (hB' ▸ B.2)
    have hD' : B.1.toBlocks₂₂ = Matrix.fromBlocks B.1.toBlocks₂₂.toBlocks₁₁ B.1.toBlocks₂₂.toBlocks₁₂
        B.1.toBlocks₂₂.toBlocks₂₁ B.1.toBlocks₂₂.toBlocks₂₂ := (Matrix.fromBlocks_toBlocks _).symm
    have ⟨hq, hn, hp⟩ := (mem_typeD_fromBlocks_iff B.1.toBlocks₂₂.toBlocks₁₁
      B.1.toBlocks₂₂.toBlocks₁₂ B.1.toBlocks₂₂.toBlocks₂₁ B.1.toBlocks₂₂.toBlocks₂₂).mp (hD' ▸ hD)
    have ha0 : B.1 (Sum.inl ()) (Sum.inl ()) = 0 :=
      eq_zero_of_eq_neg h2 (congrFun (congrFun ha ()) ())
    have hn0 : B.1 (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inr 0)) = 0 :=
      eq_zero_of_eq_neg h2 (by simpa [Matrix.toBlocks₂₂, Matrix.toBlocks₁₂] using congrFun (congrFun hn 0) 0)
    have hp0 : B.1 (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inl 0)) = 0 :=
      eq_zero_of_eq_neg h2 (by simpa [Matrix.toBlocks₂₂, Matrix.toBlocks₂₁] using congrFun (congrFun hp 0) 0)
    have hq0 : B.1 (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 0)) =
        -B.1 (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inl 0)) := by
      simpa [Matrix.toBlocks₂₂, Matrix.toBlocks₁₁] using congrFun (congrFun hq 0) 0
    have hc1 : B.1 (Sum.inr (Sum.inl 0)) (Sum.inl ()) = -B.1 (Sum.inl ()) (Sum.inr (Sum.inr 0)) := by
      have := congrFun (congrFun hc (Sum.inl 0)) ()
      simpa [JD, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂] using this
    have hc2 : B.1 (Sum.inr (Sum.inr 0)) (Sum.inl ()) = -B.1 (Sum.inl ()) (Sum.inr (Sum.inl 0)) := by
      have := congrFun (congrFun hc (Sum.inr 0)) ()
      simpa [JD, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂] using this
    apply Subtype.ext; ext a b
    rcases a with ⟨⟩ | a | a <;> rcases b with ⟨⟩ | b | b
    · simpa [phiA1B1Mat] using ha0.symm
    · fin_cases b; simp [phiA1B1Mat, mul_inv_cancel_left₀ h2]
    · fin_cases b; simp [phiA1B1Mat]
    · fin_cases a; simpa [phiA1B1Mat] using hc1.symm
    · fin_cases a; fin_cases b; simp [phiA1B1Mat, mul_inv_cancel_left₀ h2]
    · fin_cases a; fin_cases b; simpa [phiA1B1Mat] using hn0.symm
    · fin_cases a; simp [phiA1B1Mat, mul_inv_cancel_left₀ h2, hc2]
    · fin_cases a; fin_cases b; simpa [phiA1B1Mat] using hp0.symm
    · fin_cases a; fin_cases b; simp [phiA1B1Mat, mul_inv_cancel_left₀ h2, hq0]
  map_add' A B := by
    apply Subtype.ext; ext a b
    rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;>
      simp [phiA1B1Mat] <;> ring
  map_smul' c A := by
    apply Subtype.ext; ext a b
    rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;>
      simp [phiA1B1Mat] <;> ring
  map_lie' {A B} := by
    have hA11 : A.1 1 1 = -A.1 0 0 := eq_neg_of_add_eq_zero_right (by
      simpa [Matrix.trace, Fin.sum_univ_two] using LieAlgebra.SpecialLinear.mem_sl_iff.mp A.2)
    have hB11 : B.1 1 1 = -B.1 0 0 := eq_neg_of_add_eq_zero_right (by
      simpa [Matrix.trace, Fin.sum_univ_two] using LieAlgebra.SpecialLinear.mem_sl_iff.mp B.2)
    apply Subtype.ext
    simpa [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket] using
      phiA1B1Mat_lie A.1 B.1 hA11 hB11

/-- **Humphreys Exercise 1.10 (p. 6): `D_1 = o(2, F)` is the 1-dimensional (abelian) Lie algebra**
when `char F ≠ 2`. -/
theorem exercise_1_10_D1 (h2 : (2 : F) ≠ 0) :
    Module.finrank F (typeD (Fin 1) F) = 1 ∧ IsLieAbelian (typeD (Fin 1) F) :=
  have hd : Module.finrank F (typeD (Fin 1) F) = 1 := by simpa using finrank_typeD (F := F) 1 h2
  ⟨hd, isLieAbelian_of_finrank_eq_one hd⟩

private def phiD2M (A B : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin 2) (Fin 2) F :=
  !![A 0 0 + B 0 0, A 0 1; A 1 0, B 0 0 - A 0 0]

private def phiD2N (B : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin 2) (Fin 2) F :=
  !![0, B 0 1; -B 0 1, 0]

private def phiD2P (B : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin 2) (Fin 2) F :=
  !![0, -B 1 0; B 1 0, 0]

private def phiD2Mat (A B : Matrix (Fin 2) (Fin 2) F) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F :=
  Matrix.fromBlocks (phiD2M A B) (phiD2N B) (phiD2P B) (-(phiD2M A B)ᵀ)

private lemma phiD2N_transpose (B : Matrix (Fin 2) (Fin 2) F) : (phiD2N B)ᵀ = -phiD2N B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [phiD2N]

private lemma phiD2P_transpose (B : Matrix (Fin 2) (Fin 2) F) : (phiD2P B)ᵀ = -phiD2P B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [phiD2P]

private lemma phiD2M_lie (A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) F)
    (hA₁ : A₁ 1 1 = -A₁ 0 0) (hA₂ : A₂ 1 1 = -A₂ 0 0) :
    phiD2M (A₁ * A₂ - A₂ * A₁) (B₁ * B₂ - B₂ * B₁) =
      (phiD2M A₁ B₁ * phiD2M A₂ B₂ + phiD2N B₁ * phiD2P B₂) -
      (phiD2M A₂ B₂ * phiD2M A₁ B₁ + phiD2N B₂ * phiD2P B₁) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [phiD2M, phiD2N, phiD2P, Matrix.mul_apply, Fin.sum_univ_two, hA₁, hA₂] <;> ring

private lemma phiD2N_lie (A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) F)
    (hB₁ : B₁ 1 1 = -B₁ 0 0) (hB₂ : B₂ 1 1 = -B₂ 0 0) :
    phiD2N (B₁ * B₂ - B₂ * B₁) =
      (phiD2M A₁ B₁ * phiD2N B₂ + phiD2N B₁ * (-(phiD2M A₂ B₂)ᵀ)) -
      (phiD2M A₂ B₂ * phiD2N B₁ + phiD2N B₂ * (-(phiD2M A₁ B₁)ᵀ)) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply,
      Matrix.transpose_apply] <;>
    simp [phiD2M, phiD2N, Matrix.mul_apply, Fin.sum_univ_two, hB₁, hB₂] <;> ring

private lemma phiD2P_lie (A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) F)
    (hB₁ : B₁ 1 1 = -B₁ 0 0) (hB₂ : B₂ 1 1 = -B₂ 0 0) :
    phiD2P (B₁ * B₂ - B₂ * B₁) =
      (phiD2P B₁ * phiD2M A₂ B₂ + (-(phiD2M A₁ B₁)ᵀ) * phiD2P B₂) -
      (phiD2P B₂ * phiD2M A₁ B₁ + (-(phiD2M A₂ B₂)ᵀ) * phiD2P B₁) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply,
      Matrix.transpose_apply] <;>
    simp [phiD2M, phiD2P, Matrix.mul_apply, Fin.sum_univ_two, hB₁, hB₂] <;> ring

private lemma phiD2Mat_lie (A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) F)
    (hA₁ : A₁ 1 1 = -A₁ 0 0) (hB₁ : B₁ 1 1 = -B₁ 0 0)
    (hA₂ : A₂ 1 1 = -A₂ 0 0) (hB₂ : B₂ 1 1 = -B₂ 0 0) :
    phiD2Mat (A₁ * A₂ - A₂ * A₁) (B₁ * B₂ - B₂ * B₁) =
      phiD2Mat A₁ B₁ * phiD2Mat A₂ B₂ - phiD2Mat A₂ B₂ * phiD2Mat A₁ B₁ := by
  simp only [phiD2Mat, Matrix.fromBlocks_multiply, fromBlocks_sub]
  congr 1
  · exact phiD2M_lie A₁ B₁ A₂ B₂ hA₁ hA₂
  · exact phiD2N_lie A₁ B₁ A₂ B₂ hB₁ hB₂
  · exact phiD2P_lie A₁ B₁ A₂ B₂ hB₁ hB₂
  · rw [phiD2M_lie A₁ B₁ A₂ B₂ hA₁ hA₂]
    simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
      phiD2N_transpose, phiD2P_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    abel

/-- **Humphreys Exercise 1.10 (p. 6): `D_2 = o(4, F) ≃ A_1 × A_1 = sl(2, F) × sl(2, F)`**
for every field `F` with `char F ≠ 2`. -/
def exercise_1_10_D2_equiv_A1_prod_A1 (h2 : (2 : F) ≠ 0) :
    (sl (Fin 2) F × sl (Fin 2) F) ≃ₗ⁅F⁆ typeD (Fin 2) F where
  toFun p := ⟨phiD2Mat p.1.1 p.2.1, (mem_typeD_fromBlocks_iff _ _ _ _).mpr
    ⟨rfl, phiD2N_transpose p.2.1, phiD2P_transpose p.2.1⟩⟩
  invFun D :=
    let m00 := D.1 (Sum.inl 0) (Sum.inl 0)
    let m11 := D.1 (Sum.inl 1) (Sum.inl 1)
    let m01 := D.1 (Sum.inl 0) (Sum.inl 1)
    let m10 := D.1 (Sum.inl 1) (Sum.inl 0)
    let n01 := D.1 (Sum.inl 0) (Sum.inr 1)
    let p10 := D.1 (Sum.inr 1) (Sum.inl 0)
    (⟨!![(2 : F)⁻¹ * (m00 - m11), m01; m10, -((2 : F)⁻¹ * (m00 - m11))], by
        rw [LieAlgebra.SpecialLinear.mem_sl_iff]; simp [Matrix.trace, Fin.sum_univ_two]⟩,
     ⟨!![(2 : F)⁻¹ * (m00 + m11), n01; p10, -((2 : F)⁻¹ * (m00 + m11))], by
        rw [LieAlgebra.SpecialLinear.mem_sl_iff]; simp [Matrix.trace, Fin.sum_univ_two]⟩)
  left_inv p := by
    have h11 : p.1.1 1 1 = -p.1.1 0 0 := eq_neg_of_add_eq_zero_right (by
      simpa [Matrix.trace, Fin.sum_univ_two] using LieAlgebra.SpecialLinear.mem_sl_iff.mp p.1.2)
    have h22 : p.2.1 1 1 = -p.2.1 0 0 := eq_neg_of_add_eq_zero_right (by
      simpa [Matrix.trace, Fin.sum_univ_two] using LieAlgebra.SpecialLinear.mem_sl_iff.mp p.2.2)
    apply Prod.ext <;> apply Subtype.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [phiD2Mat, phiD2M, phiD2N, phiD2P, h11, h22] <;> field_simp [h2] <;> ring
  right_inv D := by
    have hD : D.1 = Matrix.fromBlocks D.1.toBlocks₁₁ D.1.toBlocks₁₂
        D.1.toBlocks₂₁ D.1.toBlocks₂₂ := (Matrix.fromBlocks_toBlocks D.1).symm
    have ⟨hq, hn, hp⟩ := (mem_typeD_fromBlocks_iff D.1.toBlocks₁₁ D.1.toBlocks₁₂
      D.1.toBlocks₂₁ D.1.toBlocks₂₂).mp (hD ▸ D.2)
    have hn00 : D.1 (Sum.inl 0) (Sum.inr 0) = 0 :=
      eq_zero_of_eq_neg h2 (by simpa [Matrix.toBlocks₁₂] using congrFun (congrFun hn 0) 0)
    have hn11 : D.1 (Sum.inl 1) (Sum.inr 1) = 0 :=
      eq_zero_of_eq_neg h2 (by simpa [Matrix.toBlocks₁₂] using congrFun (congrFun hn 1) 1)
    have hn10 : D.1 (Sum.inl 1) (Sum.inr 0) = -D.1 (Sum.inl 0) (Sum.inr 1) := by
      simpa [Matrix.toBlocks₁₂] using congrFun (congrFun hn 0) 1
    have hp00 : D.1 (Sum.inr 0) (Sum.inl 0) = 0 :=
      eq_zero_of_eq_neg h2 (by simpa [Matrix.toBlocks₂₁] using congrFun (congrFun hp 0) 0)
    have hp11 : D.1 (Sum.inr 1) (Sum.inl 1) = 0 :=
      eq_zero_of_eq_neg h2 (by simpa [Matrix.toBlocks₂₁] using congrFun (congrFun hp 1) 1)
    have hp01 : D.1 (Sum.inr 0) (Sum.inl 1) = -D.1 (Sum.inr 1) (Sum.inl 0) := by
      simpa [Matrix.toBlocks₂₁] using congrFun (congrFun hp 1) 0
    have hqe : ∀ i j : Fin 2, D.1 (Sum.inr i) (Sum.inr j) = -D.1 (Sum.inl j) (Sum.inl i) :=
      fun i j => by simpa [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂] using congrFun (congrFun hq i) j
    apply Subtype.ext; ext a b
    rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [phiD2Mat, phiD2M, phiD2N, phiD2P, hn00, hn11, hn10, hp00, hp11, hp01, hqe] <;>
      field_simp [h2] <;> ring
  map_add' p q := by
    apply Subtype.ext; ext a b
    rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [phiD2Mat, phiD2M, phiD2N, phiD2P] <;> ring
  map_smul' c p := by
    apply Subtype.ext; ext a b
    rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [phiD2Mat, phiD2M, phiD2N, phiD2P] <;> ring
  map_lie' {p q} := by
    have htrp1 : p.1.1 1 1 = -p.1.1 0 0 := eq_neg_of_add_eq_zero_right (by
      simpa [Matrix.trace, Fin.sum_univ_two] using LieAlgebra.SpecialLinear.mem_sl_iff.mp p.1.2)
    have htrp2 : p.2.1 1 1 = -p.2.1 0 0 := eq_neg_of_add_eq_zero_right (by
      simpa [Matrix.trace, Fin.sum_univ_two] using LieAlgebra.SpecialLinear.mem_sl_iff.mp p.2.2)
    have htrq1 : q.1.1 1 1 = -q.1.1 0 0 := eq_neg_of_add_eq_zero_right (by
      simpa [Matrix.trace, Fin.sum_univ_two] using LieAlgebra.SpecialLinear.mem_sl_iff.mp q.1.2)
    have htrq2 : q.2.1 1 1 = -q.2.1 0 0 := eq_neg_of_add_eq_zero_right (by
      simpa [Matrix.trace, Fin.sum_univ_two] using LieAlgebra.SpecialLinear.mem_sl_iff.mp q.2.2)
    apply Subtype.ext
    simpa [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket] using
      phiD2Mat_lie p.1.1 p.2.1 q.1.1 q.2.1 htrp1 htrp2 htrq1 htrq2

private def phiA3D3M (a : Matrix (Fin 4) (Fin 4) F) : Matrix (Fin 3) (Fin 3) F :=
  !![a 0 0 + a 1 1, a 1 2, a 1 3;
     a 2 1, a 0 0 + a 2 2, a 2 3;
     a 3 1, a 3 2, a 0 0 + a 3 3]

private def phiA3D3N (a : Matrix (Fin 4) (Fin 4) F) : Matrix (Fin 3) (Fin 3) F :=
  !![0, a 0 3, -a 0 2;
     -a 0 3, 0, a 0 1;
     a 0 2, -a 0 1, 0]

private def phiA3D3P (a : Matrix (Fin 4) (Fin 4) F) : Matrix (Fin 3) (Fin 3) F :=
  !![0, -a 3 0, a 2 0;
     a 3 0, 0, -a 1 0;
     -a 2 0, a 1 0, 0]

private def phiA3D3Mat (a : Matrix (Fin 4) (Fin 4) F) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F :=
  Matrix.fromBlocks (phiA3D3M a) (phiA3D3N a) (phiA3D3P a) (-(phiA3D3M a)ᵀ)

private lemma phiA3D3N_transpose (a : Matrix (Fin 4) (Fin 4) F) : (phiA3D3N a)ᵀ = -phiA3D3N a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [phiA3D3N]

private lemma phiA3D3P_transpose (a : Matrix (Fin 4) (Fin 4) F) : (phiA3D3P a)ᵀ = -phiA3D3P a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [phiA3D3P]

private lemma phiA3D3M_lie (A B : Matrix (Fin 4) (Fin 4) F) :
    phiA3D3M (A * B - B * A) =
      (phiA3D3M A * phiA3D3M B + phiA3D3N A * phiA3D3P B) -
      (phiA3D3M B * phiA3D3M A + phiA3D3N B * phiA3D3P A) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [phiA3D3M, phiA3D3N, phiA3D3P, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private lemma phiA3D3N_lie (A B : Matrix (Fin 4) (Fin 4) F)
    (hA : A 3 3 = -(A 0 0 + A 1 1 + A 2 2)) (hB : B 3 3 = -(B 0 0 + B 1 1 + B 2 2)) :
    phiA3D3N (A * B - B * A) =
      (phiA3D3M A * phiA3D3N B + phiA3D3N A * (-(phiA3D3M B)ᵀ)) -
      (phiA3D3M B * phiA3D3N A + phiA3D3N B * (-(phiA3D3M A)ᵀ)) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply,
      Matrix.transpose_apply] <;>
    simp [phiA3D3M, phiA3D3N, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three,
      hA, hB] <;> ring

private lemma phiA3D3P_lie (A B : Matrix (Fin 4) (Fin 4) F)
    (hA : A 3 3 = -(A 0 0 + A 1 1 + A 2 2)) (hB : B 3 3 = -(B 0 0 + B 1 1 + B 2 2)) :
    phiA3D3P (A * B - B * A) =
      (phiA3D3P A * phiA3D3M B + (-(phiA3D3M A)ᵀ) * phiA3D3P B) -
      (phiA3D3P B * phiA3D3M A + (-(phiA3D3M B)ᵀ) * phiA3D3P A) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply,
      Matrix.transpose_apply] <;>
    simp [phiA3D3M, phiA3D3P, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three,
      hA, hB] <;> ring

private lemma phiA3D3Mat_lie (A B : Matrix (Fin 4) (Fin 4) F)
    (hA : A 3 3 = -(A 0 0 + A 1 1 + A 2 2)) (hB : B 3 3 = -(B 0 0 + B 1 1 + B 2 2)) :
    phiA3D3Mat (A * B - B * A) =
      phiA3D3Mat A * phiA3D3Mat B - phiA3D3Mat B * phiA3D3Mat A := by
  simp only [phiA3D3Mat, Matrix.fromBlocks_multiply, fromBlocks_sub]
  congr 1
  · exact phiA3D3M_lie A B
  · exact phiA3D3N_lie A B hA hB
  · exact phiA3D3P_lie A B hA hB
  · rw [phiA3D3M_lie A B]
    simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
      phiA3D3N_transpose, phiA3D3P_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    abel

private def phiA3D3InvMat (D : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F) :
    Matrix (Fin 4) (Fin 4) F :=
  let M := D.toBlocks₁₁
  let N := D.toBlocks₁₂
  let P := D.toBlocks₂₁
  let a00 : F := (2 : F)⁻¹ * (M 0 0 + M 1 1 + M 2 2)
  !![a00, N 1 2, N 2 0, N 0 1;
     P 2 1, M 0 0 - a00, M 0 1, M 0 2;
     P 0 2, M 1 0, M 1 1 - a00, M 1 2;
     P 1 0, M 2 0, M 2 1, M 2 2 - a00]

private lemma phiA3D3InvMat_trace (h2 : (2 : F) ≠ 0)
    (D : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F) :
    Matrix.trace (phiA3D3InvMat D) = 0 := by
  simp [phiA3D3InvMat, Matrix.trace, Fin.sum_univ_four]
  field_simp [h2]
  ring

private lemma phiA3D3_right_inv (h2 : (2 : F) ≠ 0) (D : typeD (Fin 3) F) :
    phiA3D3Mat (phiA3D3InvMat D.1) = D.1 := by
  have hD : D.1 = Matrix.fromBlocks D.1.toBlocks₁₁ D.1.toBlocks₁₂
      D.1.toBlocks₂₁ D.1.toBlocks₂₂ := (Matrix.fromBlocks_toBlocks D.1).symm
  have ⟨hq, hn, hp⟩ := (mem_typeD_fromBlocks_iff D.1.toBlocks₁₁ D.1.toBlocks₁₂
    D.1.toBlocks₂₁ D.1.toBlocks₂₂).mp (hD ▸ D.2)
  have hnd : ∀ i : Fin 3, D.1 (Sum.inl i) (Sum.inr i) = 0 := fun i =>
    eq_zero_of_eq_neg h2 (by simpa [Matrix.toBlocks₁₂] using congrFun (congrFun hn i) i)
  have hpd : ∀ i : Fin 3, D.1 (Sum.inr i) (Sum.inl i) = 0 := fun i =>
    eq_zero_of_eq_neg h2 (by simpa [Matrix.toBlocks₂₁] using congrFun (congrFun hp i) i)
  have hns : ∀ i j : Fin 3, D.1 (Sum.inl j) (Sum.inr i) = -D.1 (Sum.inl i) (Sum.inr j) :=
    fun i j => by simpa [Matrix.toBlocks₁₂] using congrFun (congrFun hn i) j
  have hps : ∀ i j : Fin 3, D.1 (Sum.inr j) (Sum.inl i) = -D.1 (Sum.inr i) (Sum.inl j) :=
    fun i j => by simpa [Matrix.toBlocks₂₁] using congrFun (congrFun hp i) j
  have hqe : ∀ i j : Fin 3, D.1 (Sum.inr i) (Sum.inr j) = -D.1 (Sum.inl j) (Sum.inl i) :=
    fun i j => by simpa [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂] using congrFun (congrFun hq i) j
  ext a b
  rcases a with i | i <;> rcases b with j | j
  · fin_cases i <;> fin_cases j <;>
      simp [phiA3D3Mat, phiA3D3M, phiA3D3InvMat, Matrix.toBlocks₁₁]
  · fin_cases i <;> fin_cases j <;>
      simp [phiA3D3Mat, phiA3D3N, phiA3D3InvMat, Matrix.toBlocks₁₂, hnd,
        hns 0 1, hns 1 2, hns 2 0]
  · fin_cases i <;> fin_cases j <;>
      simp [phiA3D3Mat, phiA3D3P, phiA3D3InvMat, Matrix.toBlocks₂₁, hpd,
        hps 0 2, hps 1 0, hps 2 1]
  · fin_cases i <;> fin_cases j <;>
      simp [phiA3D3Mat, phiA3D3M, phiA3D3InvMat, Matrix.toBlocks₁₁, hqe]

/-- **Humphreys Exercise 1.10 (p. 6): `A_3 = sl(4, F) ≃ D_3 = o(6, F)`** for every field `F` with
`char F ≠ 2`, realized explicitly by the exterior-square action of `sl(4, F)` on `Λ²(F⁴)`. -/
def exercise_1_10_A3_equiv_D3 (h2 : (2 : F) ≠ 0) :
    sl (Fin 4) F ≃ₗ⁅F⁆ typeD (Fin 3) F where
  toFun A := ⟨phiA3D3Mat A.1, (mem_typeD_fromBlocks_iff _ _ _ _).mpr
    ⟨rfl, phiA3D3N_transpose A.1, phiA3D3P_transpose A.1⟩⟩
  invFun D := ⟨phiA3D3InvMat D.1, LieAlgebra.SpecialLinear.mem_sl_iff.mpr (phiA3D3InvMat_trace h2 D.1)⟩
  left_inv A := by
    have h33 : A.1 3 3 = -(A.1 0 0 + A.1 1 1 + A.1 2 2) := by
      have := LieAlgebra.SpecialLinear.mem_sl_iff.mp A.2
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four] at this
      linear_combination this
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [phiA3D3InvMat, phiA3D3Mat, phiA3D3M, phiA3D3N, phiA3D3P,
        Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, h33] <;>
      field_simp [h2] <;> ring
  right_inv D := Subtype.ext (phiA3D3_right_inv h2 D)
  map_add' A B := by
    apply Subtype.ext; ext a b
    rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [phiA3D3Mat, phiA3D3M, phiA3D3N, phiA3D3P] <;> ring
  map_smul' c A := by
    apply Subtype.ext; ext a b
    rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [phiA3D3Mat, phiA3D3M, phiA3D3N, phiA3D3P] <;> ring
  map_lie' {A B} := by
    have htrA : A.1 3 3 = -(A.1 0 0 + A.1 1 1 + A.1 2 2) := by
      have := LieAlgebra.SpecialLinear.mem_sl_iff.mp A.2
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four] at this
      linear_combination this
    have htrB : B.1 3 3 = -(B.1 0 0 + B.1 1 1 + B.1 2 2) := by
      have := LieAlgebra.SpecialLinear.mem_sl_iff.mp B.2
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four] at this
      linear_combination this
    apply Subtype.ext
    simpa [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket] using
      phiA3D3Mat_lie A.1 B.1 htrA htrB

private def phiC2B2b (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) :
    Matrix Unit (Fin 2 ⊕ Fin 2) F :=
  Matrix.of fun _ k =>
    match k with
    | Sum.inl 0 => (2 : F) * A (Sum.inr 0) (Sum.inl 1)
    | Sum.inl 1 => -(2 : F) * A (Sum.inl 1) (Sum.inl 0)
    | Sum.inr 0 => -A (Sum.inl 0) (Sum.inr 1)
    | Sum.inr 1 => A (Sum.inl 0) (Sum.inl 1)

private def phiC2B2c (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) :
    Matrix (Fin 2 ⊕ Fin 2) Unit F :=
  Matrix.of fun k _ =>
    match k with
    | Sum.inl 0 => A (Sum.inl 0) (Sum.inr 1)
    | Sum.inl 1 => -A (Sum.inl 0) (Sum.inl 1)
    | Sum.inr 0 => -(2 : F) * A (Sum.inr 0) (Sum.inl 1)
    | Sum.inr 1 => (2 : F) * A (Sum.inl 1) (Sum.inl 0)

private def phiC2B2M (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) : Matrix (Fin 2) (Fin 2) F :=
  !![A (Sum.inl 0) (Sum.inl 0) + A (Sum.inl 1) (Sum.inl 1), A (Sum.inl 1) (Sum.inr 1);
     A (Sum.inr 1) (Sum.inl 1), A (Sum.inl 0) (Sum.inl 0) - A (Sum.inl 1) (Sum.inl 1)]

private def phiC2B2N (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) : Matrix (Fin 2) (Fin 2) F :=
  !![0, -(2 : F)⁻¹ * A (Sum.inl 0) (Sum.inr 0); (2 : F)⁻¹ * A (Sum.inl 0) (Sum.inr 0), 0]

private def phiC2B2P (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) : Matrix (Fin 2) (Fin 2) F :=
  !![0, (2 : F) * A (Sum.inr 0) (Sum.inl 0); -(2 : F) * A (Sum.inr 0) (Sum.inl 0), 0]

private def phiC2B2D (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F :=
  Matrix.fromBlocks (phiC2B2M A) (phiC2B2N A) (phiC2B2P A) (-(phiC2B2M A)ᵀ)

private def phiC2B2Mat (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) :
    Matrix (Unit ⊕ (Fin 2 ⊕ Fin 2)) (Unit ⊕ (Fin 2 ⊕ Fin 2)) F :=
  Matrix.fromBlocks 0 (phiC2B2b A) (phiC2B2c A) (phiC2B2D A)

private lemma phiC2B2c_eq (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) :
    phiC2B2c A = -(JD (Fin 2) F * (phiC2B2b A)ᵀ) := by
  ext k ⟨⟩
  rcases k with i | i <;> fin_cases i <;>
    simp [phiC2B2c, phiC2B2b, JD, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

private lemma phiC2B2N_transpose (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) :
    (phiC2B2N A)ᵀ = -phiC2B2N A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [phiC2B2N]

private lemma phiC2B2P_transpose (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) :
    (phiC2B2P A)ᵀ = -phiC2B2P A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [phiC2B2P]

private lemma phiC2B2_lie_11 (A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) :
    (0 : Matrix Unit Unit F) =
      phiC2B2b A * phiC2B2c B - phiC2B2b B * phiC2B2c A := by
  ext ⟨⟩ ⟨⟩
  simp [phiC2B2b, phiC2B2c, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  ring

private lemma phiC2B2_lie_12 (h2 : (2 : F) ≠ 0) (A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F)
    (hnA : A (Sum.inl 1) (Sum.inr 0) = A (Sum.inl 0) (Sum.inr 1))
    (hpA : A (Sum.inr 1) (Sum.inl 0) = A (Sum.inr 0) (Sum.inl 1))
    (hqA : ∀ i j : Fin 2, A (Sum.inr i) (Sum.inr j) = -A (Sum.inl j) (Sum.inl i))
    (hnB : B (Sum.inl 1) (Sum.inr 0) = B (Sum.inl 0) (Sum.inr 1))
    (hpB : B (Sum.inr 1) (Sum.inl 0) = B (Sum.inr 0) (Sum.inl 1))
    (hqB : ∀ i j : Fin 2, B (Sum.inr i) (Sum.inr j) = -B (Sum.inl j) (Sum.inl i)) :
    phiC2B2b (A * B - B * A) =
      phiC2B2b A * phiC2B2D B - phiC2B2b B * phiC2B2D A := by
  ext ⟨⟩ k
  rcases k with j | j <;> fin_cases j <;>
    simp [phiC2B2b, phiC2B2D, phiC2B2M, phiC2B2N, phiC2B2P, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two, hnA, hpA, hqA, hnB, hpB, hqB] <;>
    field_simp [h2] <;> ring

private lemma phiC2B2_lie_21 (h2 : (2 : F) ≠ 0) (A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F)
    (hnA : A (Sum.inl 1) (Sum.inr 0) = A (Sum.inl 0) (Sum.inr 1))
    (hpA : A (Sum.inr 1) (Sum.inl 0) = A (Sum.inr 0) (Sum.inl 1))
    (hqA : ∀ i j : Fin 2, A (Sum.inr i) (Sum.inr j) = -A (Sum.inl j) (Sum.inl i))
    (hnB : B (Sum.inl 1) (Sum.inr 0) = B (Sum.inl 0) (Sum.inr 1))
    (hpB : B (Sum.inr 1) (Sum.inl 0) = B (Sum.inr 0) (Sum.inl 1))
    (hqB : ∀ i j : Fin 2, B (Sum.inr i) (Sum.inr j) = -B (Sum.inl j) (Sum.inl i)) :
    phiC2B2c (A * B - B * A) =
      phiC2B2D A * phiC2B2c B - phiC2B2D B * phiC2B2c A := by
  ext k ⟨⟩
  rcases k with i | i <;> fin_cases i <;>
    simp [phiC2B2c, phiC2B2D, phiC2B2M, phiC2B2N, phiC2B2P, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two, hnA, hpA, hqA, hnB, hpB, hqB] <;>
    field_simp [h2] <;> ring

private lemma phiC2B2_lie_22_11 (h2 : (2 : F) ≠ 0) (A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F)
    (hnA : A (Sum.inl 1) (Sum.inr 0) = A (Sum.inl 0) (Sum.inr 1))
    (hpA : A (Sum.inr 1) (Sum.inl 0) = A (Sum.inr 0) (Sum.inl 1))
    (hqA : ∀ i j : Fin 2, A (Sum.inr i) (Sum.inr j) = -A (Sum.inl j) (Sum.inl i))
    (hnB : B (Sum.inl 1) (Sum.inr 0) = B (Sum.inl 0) (Sum.inr 1))
    (hpB : B (Sum.inr 1) (Sum.inl 0) = B (Sum.inr 0) (Sum.inl 1))
    (hqB : ∀ i j : Fin 2, B (Sum.inr i) (Sum.inr j) = -B (Sum.inl j) (Sum.inl i)) :
    ∀ i j : Fin 2, phiC2B2D (A * B - B * A) (Sum.inl i) (Sum.inl j) =
      ((phiC2B2c A * phiC2B2b B + phiC2B2D A * phiC2B2D B) -
       (phiC2B2c B * phiC2B2b A + phiC2B2D B * phiC2B2D A)) (Sum.inl i) (Sum.inl j) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [phiC2B2b, phiC2B2c, phiC2B2D, phiC2B2M, phiC2B2N, phiC2B2P, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two,
      hnA, hpA, hqA, hnB, hpB, hqB] <;>
    field_simp [h2] <;> ring

private lemma phiC2B2_lie_22_12 (h2 : (2 : F) ≠ 0) (A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F)
    (hnA : A (Sum.inl 1) (Sum.inr 0) = A (Sum.inl 0) (Sum.inr 1))
    (hpA : A (Sum.inr 1) (Sum.inl 0) = A (Sum.inr 0) (Sum.inl 1))
    (hqA : ∀ i j : Fin 2, A (Sum.inr i) (Sum.inr j) = -A (Sum.inl j) (Sum.inl i))
    (hnB : B (Sum.inl 1) (Sum.inr 0) = B (Sum.inl 0) (Sum.inr 1))
    (hpB : B (Sum.inr 1) (Sum.inl 0) = B (Sum.inr 0) (Sum.inl 1))
    (hqB : ∀ i j : Fin 2, B (Sum.inr i) (Sum.inr j) = -B (Sum.inl j) (Sum.inl i)) :
    ∀ i j : Fin 2, phiC2B2D (A * B - B * A) (Sum.inl i) (Sum.inr j) =
      ((phiC2B2c A * phiC2B2b B + phiC2B2D A * phiC2B2D B) -
       (phiC2B2c B * phiC2B2b A + phiC2B2D B * phiC2B2D A)) (Sum.inl i) (Sum.inr j) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [phiC2B2b, phiC2B2c, phiC2B2D, phiC2B2M, phiC2B2N, phiC2B2P, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two,
      hnA, hpA, hqA, hnB, hpB, hqB] <;>
    field_simp [h2] <;> ring

private lemma phiC2B2_lie_22_21 (h2 : (2 : F) ≠ 0) (A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F)
    (hnA : A (Sum.inl 1) (Sum.inr 0) = A (Sum.inl 0) (Sum.inr 1))
    (hpA : A (Sum.inr 1) (Sum.inl 0) = A (Sum.inr 0) (Sum.inl 1))
    (hqA : ∀ i j : Fin 2, A (Sum.inr i) (Sum.inr j) = -A (Sum.inl j) (Sum.inl i))
    (hnB : B (Sum.inl 1) (Sum.inr 0) = B (Sum.inl 0) (Sum.inr 1))
    (hpB : B (Sum.inr 1) (Sum.inl 0) = B (Sum.inr 0) (Sum.inl 1))
    (hqB : ∀ i j : Fin 2, B (Sum.inr i) (Sum.inr j) = -B (Sum.inl j) (Sum.inl i)) :
    ∀ i j : Fin 2, phiC2B2D (A * B - B * A) (Sum.inr i) (Sum.inl j) =
      ((phiC2B2c A * phiC2B2b B + phiC2B2D A * phiC2B2D B) -
       (phiC2B2c B * phiC2B2b A + phiC2B2D B * phiC2B2D A)) (Sum.inr i) (Sum.inl j) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [phiC2B2b, phiC2B2c, phiC2B2D, phiC2B2M, phiC2B2N, phiC2B2P, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two,
      hnA, hpA, hqA, hnB, hpB, hqB] <;>
    field_simp [h2] <;> ring

private lemma phiC2B2_lie_22_22 (h2 : (2 : F) ≠ 0) (A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F)
    (hnA : A (Sum.inl 1) (Sum.inr 0) = A (Sum.inl 0) (Sum.inr 1))
    (hpA : A (Sum.inr 1) (Sum.inl 0) = A (Sum.inr 0) (Sum.inl 1))
    (hqA : ∀ i j : Fin 2, A (Sum.inr i) (Sum.inr j) = -A (Sum.inl j) (Sum.inl i))
    (hnB : B (Sum.inl 1) (Sum.inr 0) = B (Sum.inl 0) (Sum.inr 1))
    (hpB : B (Sum.inr 1) (Sum.inl 0) = B (Sum.inr 0) (Sum.inl 1))
    (hqB : ∀ i j : Fin 2, B (Sum.inr i) (Sum.inr j) = -B (Sum.inl j) (Sum.inl i)) :
    ∀ i j : Fin 2, phiC2B2D (A * B - B * A) (Sum.inr i) (Sum.inr j) =
      ((phiC2B2c A * phiC2B2b B + phiC2B2D A * phiC2B2D B) -
       (phiC2B2c B * phiC2B2b A + phiC2B2D B * phiC2B2D A)) (Sum.inr i) (Sum.inr j) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [phiC2B2b, phiC2B2c, phiC2B2D, phiC2B2M, phiC2B2N, phiC2B2P, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two,
      hnA, hpA, hqA, hnB, hpB, hqB] <;>
    field_simp [h2] <;> ring

private lemma phiC2B2Mat_lie (h2 : (2 : F) ≠ 0) (A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F)
    (hnA : A (Sum.inl 1) (Sum.inr 0) = A (Sum.inl 0) (Sum.inr 1))
    (hpA : A (Sum.inr 1) (Sum.inl 0) = A (Sum.inr 0) (Sum.inl 1))
    (hqA : ∀ i j : Fin 2, A (Sum.inr i) (Sum.inr j) = -A (Sum.inl j) (Sum.inl i))
    (hnB : B (Sum.inl 1) (Sum.inr 0) = B (Sum.inl 0) (Sum.inr 1))
    (hpB : B (Sum.inr 1) (Sum.inl 0) = B (Sum.inr 0) (Sum.inl 1))
    (hqB : ∀ i j : Fin 2, B (Sum.inr i) (Sum.inr j) = -B (Sum.inl j) (Sum.inl i)) :
    phiC2B2Mat (A * B - B * A) =
      phiC2B2Mat A * phiC2B2Mat B - phiC2B2Mat B * phiC2B2Mat A := by
  simp only [phiC2B2Mat, Matrix.fromBlocks_multiply, fromBlocks_sub,
    Matrix.zero_mul, Matrix.mul_zero, zero_add]
  congr 1
  · exact phiC2B2_lie_11 A B
  · exact phiC2B2_lie_12 h2 A B hnA hpA hqA hnB hpB hqB
  · exact phiC2B2_lie_21 h2 A B hnA hpA hqA hnB hpB hqB
  · ext a b
    rcases a with i | i <;> rcases b with j | j
    · exact phiC2B2_lie_22_11 h2 A B hnA hpA hqA hnB hpB hqB i j
    · exact phiC2B2_lie_22_12 h2 A B hnA hpA hqA hnB hpB hqB i j
    · exact phiC2B2_lie_22_21 h2 A B hnA hpA hqA hnB hpB hqB i j
    · exact phiC2B2_lie_22_22 h2 A B hnA hpA hqA hnB hpB hqB i j

/-- **Humphreys Exercise 1.10 (p. 6): `C_2 = sp(4, F) ≃ B_2 = o(5, F)`** for every field `F` with
`char F ≠ 2` (no square root of `2` needed!), realized explicitly by the exterior-square action of
`sp(4, F)` on the 5-dimensional orthogonal complement `Ω^⊥ ⊂ Λ²(F⁴)` equipped with `(1/2) B`. -/
def exercise_1_10_C2_equiv_B2 (h2 : (2 : F) ≠ 0) :
    sp (Fin 2) F ≃ₗ⁅F⁆ humphreysTypeB 2 F where
  toFun A := ⟨phiC2B2Mat A.1,
    (mem_humphreysTypeB_fromBlocks_iff 0 (phiC2B2b A.1) (phiC2B2c A.1) (phiC2B2D A.1)).mpr
      ⟨neg_zero.symm, phiC2B2c_eq A.1, (mem_typeD_fromBlocks_iff _ _ _ _).mpr
        ⟨rfl, phiC2B2N_transpose A.1, phiC2B2P_transpose A.1⟩⟩⟩
  invFun B :=
    let b0 := B.1 (Sum.inl ()) (Sum.inr (Sum.inl 0))
    let b1 := B.1 (Sum.inl ()) (Sum.inr (Sum.inl 1))
    let b2 := B.1 (Sum.inl ()) (Sum.inr (Sum.inr 0))
    let b3 := B.1 (Sum.inl ()) (Sum.inr (Sum.inr 1))
    let M := B.1.toBlocks₂₂.toBlocks₁₁
    let N := B.1.toBlocks₂₂.toBlocks₁₂
    let P := B.1.toBlocks₂₂.toBlocks₂₁
    let m : Matrix (Fin 2) (Fin 2) F :=
      !![(2 : F)⁻¹ * (M 0 0 + M 1 1), b3;
         -(2 : F)⁻¹ * b1, (2 : F)⁻¹ * (M 0 0 - M 1 1)]
    let n : Matrix (Fin 2) (Fin 2) F :=
      !![(2 : F) * N 1 0, -b2; -b2, M 0 1]
    let p : Matrix (Fin 2) (Fin 2) F :=
      !![(2 : F)⁻¹ * P 0 1, (2 : F)⁻¹ * b0; (2 : F)⁻¹ * b0, M 1 0]
    ⟨Matrix.fromBlocks m n p (-mᵀ), (mem_sp_fromBlocks_iff m n p (-mᵀ)).mpr
      ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [n],
       by ext i j; fin_cases i <;> fin_cases j <;> simp [p],
       by simp⟩⟩
  left_inv A := by
    have hA : A.1 = Matrix.fromBlocks A.1.toBlocks₁₁ A.1.toBlocks₁₂
        A.1.toBlocks₂₁ A.1.toBlocks₂₂ := (Matrix.fromBlocks_toBlocks A.1).symm
    have ⟨hn, hp, hmq⟩ := (mem_sp_fromBlocks_iff A.1.toBlocks₁₁ A.1.toBlocks₁₂
      A.1.toBlocks₂₁ A.1.toBlocks₂₂).mp (hA ▸ A.2)
    have hn10 : A.1 (Sum.inl 1) (Sum.inr 0) = A.1 (Sum.inl 0) (Sum.inr 1) := by
      simpa [Matrix.toBlocks₁₂] using congrFun (congrFun hn 0) 1
    have hp10 : A.1 (Sum.inr 1) (Sum.inl 0) = A.1 (Sum.inr 0) (Sum.inl 1) := by
      simpa [Matrix.toBlocks₂₁] using congrFun (congrFun hp 0) 1
    have hq : ∀ i j : Fin 2, A.1 (Sum.inr i) (Sum.inr j) = -A.1 (Sum.inl j) (Sum.inl i) :=
      fun i j => by
        have := congrFun (congrFun hmq i) j
        simpa [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, neg_eq_iff_eq_neg] using this.symm
    apply Subtype.ext; ext a b
    rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [phiC2B2Mat, phiC2B2b, phiC2B2c, phiC2B2D, phiC2B2M, phiC2B2N, phiC2B2P,
        Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂,
        hn10, hp10, hq] <;> field_simp [h2] <;> ring
  right_inv B := by
    have hB : B.1 = Matrix.fromBlocks B.1.toBlocks₁₁ B.1.toBlocks₁₂
        B.1.toBlocks₂₁ B.1.toBlocks₂₂ := (Matrix.fromBlocks_toBlocks B.1).symm
    have ⟨ha, hc, hD⟩ := (mem_humphreysTypeB_fromBlocks_iff B.1.toBlocks₁₁ B.1.toBlocks₁₂
      B.1.toBlocks₂₁ B.1.toBlocks₂₂).mp (hB ▸ B.2)
    have hD' : B.1.toBlocks₂₂ = Matrix.fromBlocks B.1.toBlocks₂₂.toBlocks₁₁
        B.1.toBlocks₂₂.toBlocks₁₂ B.1.toBlocks₂₂.toBlocks₂₁ B.1.toBlocks₂₂.toBlocks₂₂ :=
      (Matrix.fromBlocks_toBlocks _).symm
    have ⟨hq, hn, hp⟩ := (mem_typeD_fromBlocks_iff B.1.toBlocks₂₂.toBlocks₁₁
      B.1.toBlocks₂₂.toBlocks₁₂ B.1.toBlocks₂₂.toBlocks₂₁ B.1.toBlocks₂₂.toBlocks₂₂).mp (hD' ▸ hD)
    have ha0 : B.1 (Sum.inl ()) (Sum.inl ()) = 0 :=
      eq_zero_of_eq_neg h2 (congrFun (congrFun ha ()) ())
    have hnd : ∀ i : Fin 2, B.1 (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr i)) = 0 := fun i =>
      eq_zero_of_eq_neg h2 (by simpa [Matrix.toBlocks₂₂, Matrix.toBlocks₁₂] using congrFun (congrFun hn i) i)
    have hpd : ∀ i : Fin 2, B.1 (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl i)) = 0 := fun i =>
      eq_zero_of_eq_neg h2 (by simpa [Matrix.toBlocks₂₂, Matrix.toBlocks₂₁] using congrFun (congrFun hp i) i)
    have hn01 : B.1 (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inr 1)) =
        -B.1 (Sum.inr (Sum.inl 1)) (Sum.inr (Sum.inr 0)) := by
      simpa [Matrix.toBlocks₂₂, Matrix.toBlocks₁₂] using congrFun (congrFun hn 1) 0
    have hp10 : B.1 (Sum.inr (Sum.inr 1)) (Sum.inr (Sum.inl 0)) =
        -B.1 (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inl 1)) := by
      simpa [Matrix.toBlocks₂₂, Matrix.toBlocks₂₁] using congrFun (congrFun hp 0) 1
    have hqe : ∀ i j : Fin 2,
        B.1 (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)) =
          -B.1 (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl i)) := fun i j => by
      simpa [Matrix.toBlocks₂₂, Matrix.toBlocks₁₁] using congrFun (congrFun hq i) j
    have hce : ∀ k : Fin 2 ⊕ Fin 2,
        B.1 (Sum.inr k) (Sum.inl ()) =
          -(JD (Fin 2) F * B.1.toBlocks₁₂ᵀ) k () := fun k => by
      simpa [Matrix.toBlocks₂₁] using congrFun (congrFun hc k) ()
    apply Subtype.ext; ext a b
    rcases a with ⟨⟩ | i | i <;> rcases b with ⟨⟩ | j | j
    · simpa [phiC2B2Mat] using ha0.symm
    · fin_cases j <;> simp [phiC2B2Mat, phiC2B2b, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
        Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, mul_inv_cancel_left₀ h2]
    · fin_cases j <;> simp [phiC2B2Mat, phiC2B2b, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
        Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]
    · fin_cases i <;> simp [phiC2B2Mat, phiC2B2c, hce, JD, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]
    · fin_cases i <;> fin_cases j <;>
        simp [phiC2B2Mat, phiC2B2D, phiC2B2M, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
          Matrix.toBlocks₂₁, Matrix.toBlocks₂₂] <;>
        field_simp [h2] <;> ring
    · fin_cases i <;> fin_cases j <;>
        simp [phiC2B2Mat, phiC2B2D, phiC2B2N, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
          Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, hnd, hn01, inv_mul_cancel_left₀ h2]
    · fin_cases i <;> simp [phiC2B2Mat, phiC2B2c, hce, JD, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂,
        mul_inv_cancel_left₀ h2]
    · fin_cases i <;> fin_cases j <;>
        simp [phiC2B2Mat, phiC2B2D, phiC2B2P, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
          Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, hpd, hp10, mul_inv_cancel_left₀ h2]
    · fin_cases i <;> fin_cases j <;>
        simp [phiC2B2Mat, phiC2B2D, phiC2B2M, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
          Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, hqe] <;> field_simp [h2] <;> ring
  map_add' A B := by
    apply Subtype.ext; ext a b
    rcases a with ⟨⟩ | i | i <;> rcases b with ⟨⟩ | j | j
    · simp [phiC2B2Mat]
    · fin_cases j <;> simp [phiC2B2Mat, phiC2B2b] <;> ring
    · fin_cases j <;> simp [phiC2B2Mat, phiC2B2b]; ring
    · fin_cases i <;> simp [phiC2B2Mat, phiC2B2c]; ring
    · fin_cases i <;> fin_cases j <;> simp [phiC2B2Mat, phiC2B2D, phiC2B2M] <;> ring
    · fin_cases i <;> fin_cases j <;> simp [phiC2B2Mat, phiC2B2D, phiC2B2N] <;> ring
    · fin_cases i <;> simp [phiC2B2Mat, phiC2B2c] <;> ring
    · fin_cases i <;> fin_cases j <;> simp [phiC2B2Mat, phiC2B2D, phiC2B2P] <;> ring
    · fin_cases i <;> fin_cases j <;> simp [phiC2B2Mat, phiC2B2D, phiC2B2M] <;> ring
  map_smul' c A := by
    apply Subtype.ext; ext a b
    rcases a with ⟨⟩ | i | i <;> rcases b with ⟨⟩ | j | j
    · simp [phiC2B2Mat]
    · fin_cases j <;> simp [phiC2B2Mat, phiC2B2b] <;> ring
    · fin_cases j <;> simp [phiC2B2Mat, phiC2B2b]
    · fin_cases i <;> simp [phiC2B2Mat, phiC2B2c]
    · fin_cases i <;> fin_cases j <;> simp [phiC2B2Mat, phiC2B2D, phiC2B2M] <;> ring
    · fin_cases i <;> fin_cases j <;> simp [phiC2B2Mat, phiC2B2D, phiC2B2N] <;> ring
    · fin_cases i <;> simp [phiC2B2Mat, phiC2B2c] <;> ring
    · fin_cases i <;> fin_cases j <;> simp [phiC2B2Mat, phiC2B2D, phiC2B2P] <;> ring
    · fin_cases i <;> fin_cases j <;> simp [phiC2B2Mat, phiC2B2D, phiC2B2M] <;> ring
  map_lie' {A B} := by
    have hA : A.1 = Matrix.fromBlocks A.1.toBlocks₁₁ A.1.toBlocks₁₂
        A.1.toBlocks₂₁ A.1.toBlocks₂₂ := (Matrix.fromBlocks_toBlocks A.1).symm
    have hB : B.1 = Matrix.fromBlocks B.1.toBlocks₁₁ B.1.toBlocks₁₂
        B.1.toBlocks₂₁ B.1.toBlocks₂₂ := (Matrix.fromBlocks_toBlocks B.1).symm
    have ⟨hnA, hpA, hmqA⟩ := (mem_sp_fromBlocks_iff A.1.toBlocks₁₁ A.1.toBlocks₁₂
      A.1.toBlocks₂₁ A.1.toBlocks₂₂).mp (hA ▸ A.2)
    have ⟨hnB, hpB, hmqB⟩ := (mem_sp_fromBlocks_iff B.1.toBlocks₁₁ B.1.toBlocks₁₂
      B.1.toBlocks₂₁ B.1.toBlocks₂₂).mp (hB ▸ B.2)
    have hnA10 : A.1 (Sum.inl 1) (Sum.inr 0) = A.1 (Sum.inl 0) (Sum.inr 1) := by
      simpa [Matrix.toBlocks₁₂] using congrFun (congrFun hnA 0) 1
    have hpA10 : A.1 (Sum.inr 1) (Sum.inl 0) = A.1 (Sum.inr 0) (Sum.inl 1) := by
      simpa [Matrix.toBlocks₂₁] using congrFun (congrFun hpA 0) 1
    have hqA : ∀ i j : Fin 2, A.1 (Sum.inr i) (Sum.inr j) = -A.1 (Sum.inl j) (Sum.inl i) :=
      fun i j => by
        have := congrFun (congrFun hmqA i) j
        simpa [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, neg_eq_iff_eq_neg] using this.symm
    have hnB10 : B.1 (Sum.inl 1) (Sum.inr 0) = B.1 (Sum.inl 0) (Sum.inr 1) := by
      simpa [Matrix.toBlocks₁₂] using congrFun (congrFun hnB 0) 1
    have hpB10 : B.1 (Sum.inr 1) (Sum.inl 0) = B.1 (Sum.inr 0) (Sum.inl 1) := by
      simpa [Matrix.toBlocks₂₁] using congrFun (congrFun hpB 0) 1
    have hqB : ∀ i j : Fin 2, B.1 (Sum.inr i) (Sum.inr j) = -B.1 (Sum.inl j) (Sum.inl i) :=
      fun i j => by
        have := congrFun (congrFun hmqB i) j
        simpa [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, neg_eq_iff_eq_neg] using this.symm
    apply Subtype.ext
    simpa [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket] using
      phiC2B2Mat_lie h2 A.1 B.1 hnA10 hpA10 hqA hnB10 hpB10 hqB

end Ex1_10

/-! ## Exercise 1.11 (p. 6): Commutator of derivations vs ordinary composition -/

section Ex1_11

variable {F : Type*} [Field F]

/-- **Humphreys Exercise 1.11 (p. 6), Part 1:** The commutator `[δ, δ'] = δ ∘ δ' - δ' ∘ δ` of two
derivations of a (not necessarily associative) `F`-algebra `A` is again a derivation. -/
theorem exercise_1_11_commutator {A : Type*} [NonUnitalNonAssocRing A] [Module F A]
    [SMulCommClass F A A] [IsScalarTower F A A]
    {δ₁ δ₂ : Module.End F A}
    (h1 : ∀ x y : A, δ₁ (x * y) = δ₁ x * y + x * δ₁ y)
    (h2 : ∀ x y : A, δ₂ (x * y) = δ₂ x * y + x * δ₂ y) :
    ∀ x y : A, ⁅δ₁, δ₂⁆ (x * y) = ⁅δ₁, δ₂⁆ x * y + x * ⁅δ₁, δ₂⁆ y := by
  have hmem : ⁅(⟨δ₁, h1⟩ : derLieAlgebra F A), (⟨δ₂, h2⟩ : derLieAlgebra F A)⁆ ∈
      (⊤ : LieSubalgebra F (derLieAlgebra F A)) := trivial
  exact (⁅(⟨δ₁, h1⟩ : derLieAlgebra F A), (⟨δ₂, h2⟩ : derLieAlgebra F A)⁆).2

/-- **Humphreys Exercise 1.11 (p. 6), Part 2:** Over ANY field `F` (including `char F = 2`),
there exist derivations `δ₁, δ₂` of a finite-dimensional `F`-algebra (`M₂(F)`, namely
`δ₁ = ad(e₁₂)` and `δ₂ = ad(e₂₁)`) whose ordinary product `δ₁ ∘ δ₂` is NOT a derivation. -/
theorem exercise_1_11_product_not_derivation :
    ∃ δ₁ δ₂ : Module.End F (Matrix (Fin 2) (Fin 2) F),
      (∀ u v, δ₁ (u * v) = δ₁ u * v + u * δ₁ v) ∧
      (∀ u v, δ₂ (u * v) = δ₂ u * v + u * δ₂ v) ∧
      ¬ (∀ u v, (δ₁ * δ₂) (u * v) = (δ₁ * δ₂) u * v + u * (δ₁ * δ₂) v) := by
  let E01 : Matrix (Fin 2) (Fin 2) F := Matrix.single 0 1 1
  let E10 : Matrix (Fin 2) (Fin 2) F := Matrix.single 1 0 1
  let δ₁ : Module.End F (Matrix (Fin 2) (Fin 2) F) :=
    { toFun := fun A => E01 * A - A * E01
      map_add' := fun A B => by noncomm_ring
      map_smul' := fun c A => by simp [smul_sub] }
  let δ₂ : Module.End F (Matrix (Fin 2) (Fin 2) F) :=
    { toFun := fun A => E10 * A - A * E10
      map_add' := fun A B => by noncomm_ring
      map_smul' := fun c A => by simp [smul_sub] }
  refine ⟨δ₁, δ₂, fun u v => ?_, fun u v => ?_, fun h => ?_⟩
  · change E01 * (u * v) - u * v * E01 = (E01 * u - u * E01) * v + u * (E01 * v - v * E01)
    noncomm_ring
  · change E10 * (u * v) - u * v * E10 = (E10 * u - u * E10) * v + u * (E10 * v - v * E10)
    noncomm_ring
  · have h11 := congrFun (congrFun (h E01 E10) 1) 1
    simp only [mul_apply_eq_comp, δ₁, δ₂, E01, E10, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.single_apply] at h11
    simp at h11

end Ex1_11

/-! ## Exercise 1.12 (p. 6): Span of eigenvectors of `ad x` is a Lie subalgebra -/

section Ex1_12

variable {F : Type*} [Field F]

/-- **Humphreys Exercise 1.12 (p. 6):** For any Lie algebra `L` over an arbitrary field `F` (hence
a fortiori over an algebraically closed field) and any `x ∈ L`, the subspace spanned by the
eigenvectors of `ad x` (equivalently `⨆ a : F, eigenspace (ad x) a`) is a Lie subalgebra of `L`. -/
def eigenvectorSpanSubalgebra {L : Type*} [LieRing L] [LieAlgebra F L] (x : L) :
    LieSubalgebra F L where
  toSubmodule := Submodule.span F { v : L | ∃ a : F, v ≠ 0 ∧ LieAlgebra.ad F L x v = a • v }
  lie_mem' := by
    set S : Set L := { v : L | ∃ a : F, v ≠ 0 ∧ LieAlgebra.ad F L x v = a • v }
    intro u v hu hv
    -- First show `[u, w] ∈ span S` for every eigenvector `u ∈ S` and `w ∈ span S`.
    have h_eig_left : ∀ u ∈ S, ∀ w ∈ Submodule.span F S, ⁅u, w⁆ ∈ Submodule.span F S := by
      intro u hu w hw
      rcases hu with ⟨a, _, hau⟩
      induction hw using Submodule.span_induction with
      | mem w hw =>
        rcases hw with ⟨b, _, hbw⟩
        by_cases huv : ⁅u, w⁆ = 0
        · rw [huv]; exact Submodule.zero_mem _
        · refine Submodule.subset_span ⟨a + b, huv, ?_⟩
          simp only [LieAlgebra.ad_apply] at hau hbw ⊢
          rw [leibniz_lie, hau, hbw, smul_lie, lie_smul, add_smul]
      | zero => rw [lie_zero]; exact Submodule.zero_mem _
      | add w₁ w₂ _ _ ih₁ ih₂ => rw [lie_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul c w _ ih => rw [lie_smul]; exact Submodule.smul_mem _ c ih
    induction hu using Submodule.span_induction with
    | mem u hu => exact h_eig_left u hu v hv
    | zero => rw [zero_lie]; exact Submodule.zero_mem _
    | add u₁ u₂ _ _ ih₁ ih₂ => rw [add_lie]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c u _ ih => rw [smul_lie]; exact Submodule.smul_mem _ c ih

/-- Equivalence of the eigenvector span with `⨆ a : F, eigenspace (ad x) a`. -/
theorem eigenvectorSpanSubalgebra_eq_iSup_eigenspace {L : Type*} [LieRing L] [LieAlgebra F L]
    (x : L) :
    (eigenvectorSpanSubalgebra (F := F) x).toSubmodule =
      ⨆ a : F, Module.End.eigenspace (LieAlgebra.ad F L x) a := by
  apply le_antisymm
  · rw [eigenvectorSpanSubalgebra, Submodule.span_le]
    rintro v ⟨a, -, hav⟩
    exact Submodule.mem_iSup_of_mem a (Module.End.mem_eigenspace_iff.mpr hav)
  · rw [iSup_le_iff]
    intro a v hv
    by_cases hv0 : v = 0
    · subst hv0; exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨a, hv0, Module.End.mem_eigenspace_iff.mp hv⟩

/-- **Humphreys Exercise 1.12 (p. 6):** Explicit statement over an algebraically closed field
(immediate specialization of `eigenvectorSpanSubalgebra`). -/
theorem exercise_1_12 {L : Type*} [LieRing L] [LieAlgebra F L] [IsAlgClosed F] (x : L) :
    ∃ K : LieSubalgebra F L,
      K.toSubmodule = Submodule.span F { v : L | ∃ a : F, v ≠ 0 ∧ LieAlgebra.ad F L x v = a • v } :=
  ⟨eigenvectorSpanSubalgebra (F := F) x, rfl⟩

end Ex1_12

end HumphreysCh1
