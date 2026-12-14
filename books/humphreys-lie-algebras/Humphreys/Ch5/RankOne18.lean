import Humphreys.Ch5.Words18
import Humphreys.Ch2.Sl2Representations7
import Mathlib.LinearAlgebra.Basis.SMul

/-! # Exercise 18.2. The one-letter word model of Z(0) -/
noncomputable section
namespace HumphreysCh5
open HumphreysCh2 HumphreysCh2.VermaSl2 Words
variable (K : Type*) [Field K] [CharZero K]

private def lengths : List Unit ≃ ℕ where
  toFun := List.length
  invFun n := List.replicate n ()
  right_inv := fun _ => List.length_replicate
  left_inv w := by
    induction w with
    | nil => rfl
    | cons a w ih => simp [List.replicate_succ,ih]

private def dividedBasis : Module.Basis ℕ K (VermaSl2 K 0) :=
  (Finsupp.basisSingleOne (R := K) (ι := ℕ)).unitsSMul
    (fun n => Units.mk0 (n.factorial : K) (by exact_mod_cast n.factorial_ne_zero))

def wordToVerma : Words K Unit ≃ₗ[K] VermaSl2 K 0 :=
  (Finsupp.basisSingleOne (R := K) (ι := List Unit)).equiv (dividedBasis K) lengths

theorem wordToVerma_vector (w : List Unit) :
    wordToVerma K (vector K w) = (w.length.factorial : K) • v K 0 w.length := by
  change wordToVerma K (Finsupp.basisSingleOne w) = _
  rw [wordToVerma,Module.Basis.equiv_apply]
  change ((Finsupp.basisSingleOne (R := K) (ι := ℕ)).unitsSMul _) _ = _
  rw [Module.Basis.unitsSMul_apply]
  rfl

local notation "A" => (Matrix.of fun _ _ : Unit => (2 : ℤ))

private theorem intertwineY (u : Words K Unit) :
    wordToVerma K (lower K () u) = yOp K 0 (wordToVerma K u) := by
  suffices (wordToVerma K).toLinearMap.comp (lower K ()) =
      (yOp K 0).comp (wordToVerma K).toLinearMap from DFunLike.congr_fun this u
  apply (Finsupp.basisSingleOne (R := K) (ι := List Unit)).ext
  intro w
  change wordToVerma K (lower K () (vector K w)) = yOp K 0 (wordToVerma K (vector K w))
  rw [lower_vector,wordToVerma_vector,wordToVerma_vector,map_smul,yOp_v,smul_smul,
    List.length_cons,Nat.factorial_succ,Nat.cast_mul,mul_comm]

private theorem intertwineH (w : List Unit) :
    wordToVerma K (diagonal K A () (vector K w)) = hOp K 0 (wordToVerma K (vector K w)) := by
  have hw : weight K A () w = -2 * (w.length : K) := by
    induction w with
    | nil => simp [weight]
    | cons _ w ih => rw [weight,ih,List.length_cons,Matrix.of_apply]; push_cast; ring
  rw [diagonal_vector,map_smul,wordToVerma_vector,map_smul,hOp_v,hw]
  simp; exact smul_comm _ _ _

private theorem intertwineX (w : List Unit) :
    wordToVerma K (raiseWord K A () w) = xOp K 0 (wordToVerma K (vector K w)) := by
  induction w with
  | nil => simp [raiseWord,wordToVerma_vector]
  | cons a w ih =>
    cases a
    have h := DFunLike.congr_fun (lie_xOp_yOp K 0) (wordToVerma K (vector K w))
    change xOp K 0 (yOp K 0 _) - yOp K 0 (xOp K 0 _) = hOp K 0 _ at h
    rw [raiseWord,ite_eq_left rfl,map_add,intertwineY,ih,intertwineH,
      ← lower_vector,intertwineY,sub_eq_iff_eq_add.mp h,add_comm]

/-- Simultaneous intertwining of the three standard generators. -/
theorem exercise_18_2 :
    ∃ T : Words K Unit ≃ₗ[K] VermaSl2 K 0, ∀ u,
      T (lower K () u) = yOp K 0 (T u) ∧
      T (diagonal K A () u) = hOp K 0 (T u) ∧
      T (raise K A () u) = xOp K 0 (T u) := by
  let T := wordToVerma K
  have h : T.toLinearMap.comp (diagonal K A ()) = (hOp K 0).comp T.toLinearMap := by
    apply (Finsupp.basisSingleOne (R := K) (ι := List Unit)).ext
    exact intertwineH K
  have x : T.toLinearMap.comp (raise K A ()) = (xOp K 0).comp T.toLinearMap := by
    apply (Finsupp.basisSingleOne (R := K) (ι := List Unit)).ext
    intro w
    change T (raise K A () (vector K w)) = xOp K 0 (T (vector K w))
    rw [raise_vector]
    exact intertwineX K w
  exact ⟨T,fun u => ⟨intertwineY K u,DFunLike.congr_fun h u,DFunLike.congr_fun x u⟩⟩
end HumphreysCh5
