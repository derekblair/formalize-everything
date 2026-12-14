import Humphreys.Ch5.Chain19
import Humphreys.Ch1.Definitions1
import TauCeti.Algebra.Lie.SpecialLinear.Root.Generation

/-! # §19.2. Type A -/
noncomputable section
namespace HumphreysCh5
open LieAlgebra SpecialLinear TauCeti Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable (K : Type*) [Field K] [CharZero K] (n : ℕ)

theorem naturalA : LieModule.IsIrreducible K (sl (Fin (n+1)) K) (Fin (n+1) → K) := by
  apply LieModule.IsIrreducible.mk
  intro N hN
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    ((LieSubmodule.toSubmodule_eq_bot N).not.mpr hN)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv0
  change v i ≠ 0 at hi
  apply top_unique
  intro w _
  let M : Matrix (Fin (n+1)) (Fin (n+1)) K :=
    Matrix.of fun j k => if k = i then w j / v i else 0
  have eq : M *ᵥ v = w := by
    ext j
    simp [M,mulVec,dotProduct,ite_mul,div_mul_cancel₀ _ hi]
  obtain ⟨x,r,hx⟩ := exists_sl_add_smul_one_eq
    (fun _ => isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) M
  have h := N.lie_mem (x := x) hv
  rw [LieSubalgebra.coe_bracket_of_module, Matrix.lie_apply] at h
  rw [← eq,← hx,add_mulVec,smul_mulVec,one_mulVec]
  exact N.add_mem h (N.smul_mem r hv)

theorem diagonal_commute {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [Field R]
    (i j : ι) : ⁅Matrix.single i i (1 : R), Matrix.single j j (1 : R)⁆ = 0 := by
  by_cases h : i = j
  · simp [h]
  · simp [h,Ne.symm h]

namespace Linear19
variable {n} in
def E (i : Fin n) := SpecialLinear.single i.castSucc i.succ
  (Fin.castSucc_lt_succ (i := i)).ne (1 : K)
variable {n} in
def F (i : Fin n) := SpecialLinear.single i.succ i.castSucc
  (Fin.castSucc_lt_succ (i := i)).ne' (1 : K)
variable {n} in
def H (i : Fin n) := ⁅E K i,F K i⁆

omit [CharZero K] in
theorem diag (i : Fin n) : (H K i).val =
    Matrix.single i.castSucc i.castSucc (1 : K) - Matrix.single i.succ i.succ 1 := by
  exact Matrix.lie_single_single_eq_sub _ _ _

set_option maxHeartbeats 1000000 in
omit [CharZero K] in
theorem rel : Initial (CartanMatrix.A n)ᵀ (H K) (E K) (F K) where
  hh i j := by
    apply Subtype.ext
    rw [LieSubalgebra.coe_bracket,diag,diag]
    simp only [sub_lie,lie_sub,diagonal_commute,sub_zero,ZeroMemClass.coe_zero]
  ef i := rfl
  off i j hij := by
    apply Subtype.ext
    simp [E,F,LieSubalgebra.coe_bracket,hij,Ne.symm hij]
  he i j := by
    apply Subtype.ext
    rw [LieSubalgebra.coe_bracket,diag]
    simp [E,sub_lie,CartanMatrix.A]
    split_ifs <;> first | omega | simp [two_smul,sub_neg_eq_add,neg_sub_left]
    all_goals grind
  hf i j := by
    apply Subtype.ext
    rw [LieSubalgebra.coe_bracket,diag]
    simp [F,sub_lie,CartanMatrix.A]
    split_ifs <;> first | omega | simp [two_smul,sub_neg_eq_add,neg_sub_left]
    all_goals grind

def basisA := (rel K n).basis (K := K)
  (by rw [nondegenerate_iff_det_ne_zero,det_transpose,CartanMatrix.A_det]; omega)
  (by simp [CartanMatrix.A])
  (by
    intro i hi
    have h := diag K n i
    rw [hi] at h
    have := congrArg (fun m => m i.castSucc i.castSucc) h
    simp [(Fin.castSucc_lt_succ (i := i)).ne'] at this)
  (lieSpan_specialLinear_adjacent_single_eq_top n K)
end Linear19
end HumphreysCh5
