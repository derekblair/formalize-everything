import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! # The standard ordered basis and adjoint matrices of sl₂ (Humphreys Exercise 1.3) -/

open LieAlgebra LieAlgebra.SpecialLinear Matrix Module
open scoped Matrix

namespace HumphreysCh1

/-! ## Exercise 1.3 (p. 5): Matrices of `ad x`, `ad h`, `ad y` for `sl(2, F)` -/

section Ex1_3

variable {F : Type*} [Field F]

/-- Humphreys's standard generators `x, h, y` of `sl(2, F)` (p. 5). -/
def sl2X (F : Type*) [CommRing F] : sl (Fin 2) F :=
  ⟨!![0, 1; 0, 0], by change Matrix.trace (_ : Matrix (Fin 2) (Fin 2) F) = 0; simp [Matrix.trace]⟩

def sl2H (F : Type*) [CommRing F] : sl (Fin 2) F :=
  ⟨!![1, 0; 0, -1], by change Matrix.trace (_ : Matrix (Fin 2) (Fin 2) F) = 0; simp [Matrix.trace]⟩

def sl2Y (F : Type*) [CommRing F] : sl (Fin 2) F :=
  ⟨!![0, 0; 1, 0], by change Matrix.trace (_ : Matrix (Fin 2) (Fin 2) F) = 0; simp [Matrix.trace]⟩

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
    change Matrix.trace (_ : Matrix (Fin 2) (Fin 2) F) = 0; simp [Matrix.trace, Fin.sum_univ_two]⟩
  left_inv A := by
    have htr : A.1 0 0 + A.1 1 1 = 0 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using (show Matrix.trace A.1 = 0 from A.2)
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

end HumphreysCh1
