import TauCeti.Algebra.Lie.Presentation.Serre
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic.Module

/-! # Humphreys §18.2. Presentation before the Serre relations and word module -/
noncomputable section
namespace HumphreysCh5
open CartanMatrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable (K : Type*) [Field K] {I : Type*} [DecidableEq I] (A : Matrix I I ℤ)

/-- Rows of A correspond to the acting h. -/
def firstRelations : LieIdeal K (FreeLieAlgebra K (Generators I)) :=
  LieSubmodule.lieSpan K _ (Set.range (Relations.HH K) ∪ Set.range (Relations.EF K) ∪
    Set.range (Relations.HE K A) ∪ Set.range (Relations.HF K A))

abbrev PreSerre := FreeLieAlgebra K (Generators I) ⧸ firstRelations K A
abbrev Words (I : Type*) := List I →₀ K

namespace Words
local notation "V" => Words K I
def vector (w : List I) : V := Finsupp.single w 1

def weight (i : I) : List I → K
  | [] => 0
  | j :: w => weight i w - A i j

def lower (j : I) : Module.End K V :=
  Finsupp.linearCombination K (fun w => vector K (j :: w))

def diagonal (i : I) : Module.End K V :=
  Finsupp.linearCombination K (fun w => weight K A i w • vector K w)

def raiseWord (i : I) : List I → V
  | [] => 0
  | j :: w => lower K j (raiseWord i w) + if i = j then diagonal K A i (vector K w) else 0

def raise (i : I) : Module.End K V := Finsupp.linearCombination K (raiseWord K A i)

omit [DecidableEq I] in
@[simp] theorem lower_vector (j : I) (w : List I) :
    lower K j (vector K w) = vector K (j :: w) := by simp [lower,vector]
omit [DecidableEq I] in
@[simp] theorem diagonal_vector (i : I) (w : List I) :
    diagonal K A i (vector K w) = weight K A i w • vector K w := by simp [diagonal,vector]
@[simp] theorem raise_vector (i : I) (w : List I) :
    raise K A i (vector K w) = raiseWord K A i w := by simp [raise,vector]

omit [DecidableEq I] in
private theorem ext_word {f g : Module.End K V}
    (h : ∀ w, f (vector K w) = g (vector K w)) : f = g := by
  apply (Finsupp.basisSingleOne (R := K) (ι := List I)).ext
  exact h

omit [DecidableEq I] in
theorem hh (i j : I) : ⁅diagonal K A i,diagonal K A j⁆ = 0 := by
  apply ext_word
  intro w
  simp [smul_comm (weight K A i w) (weight K A j w)]

theorem ef (i j : I) : ⁅raise K A i,lower K j⁆ =
    if i = j then diagonal K A i else 0 := by
  apply ext_word
  intro w
  split <;> simp_all [raiseWord]

omit [DecidableEq I] in
theorem hf (i j : I) : ⁅diagonal K A i,lower K j⁆ = -(A i j • lower K j) := by
  apply ext_word
  intro w
  simp [weight,sub_smul,← Int.cast_smul_eq_zsmul K]

private theorem eigen (i j : I) (w : List I) :
    diagonal K A i (raiseWord K A j w) =
      (weight K A i w + A i j) • raiseWord K A j w := by
  induction w with
  | nil => simp [raiseWord]
  | cons k w ih =>
    have h := DFunLike.congr_fun (hf K A i k) (raiseWord K A j w)
    change diagonal K A i (lower K k (raiseWord K A j w)) -
      lower K k (diagonal K A i (raiseWord K A j w)) = -(A i k • lower K k (raiseWord K A j w)) at h
    rw [ih,map_smul,← Int.cast_smul_eq_zsmul K] at h
    rw [raiseWord,map_add,sub_eq_iff_eq_add.mp h,weight]
    split
    · subst k
      simp only [diagonal_vector,map_smul]
      module
    · simp only [map_zero,add_zero]
      module

theorem he (i j : I) : ⁅diagonal K A i,raise K A j⁆ = A i j • raise K A j := by
  apply ext_word
  intro w
  simp [eigen,add_smul,← Int.cast_smul_eq_zsmul K]

def action : Generators I → Module.End K V
  | .H i => diagonal K A i
  | .E i => raise K A i
  | .F i => lower K i

theorem factors : firstRelations K A ≤ (FreeLieAlgebra.lift K (action K A)).ker := by
  apply LieSubmodule.lieSpan_le.mpr
  simp only [Set.union_subset_iff,Set.range_subset_iff,SetLike.mem_coe,LieHom.mem_ker,Prod.forall]
  and_intros
  · intro i j; simp [Relations.HH,action,hh]
  · intro i j; by_cases e : i = j <;> simp [Relations.EF,action,ef,e]
  · intro i j; simp [Relations.HE,action,he]
  · intro i j
    simp only [Relations.HF,Function.uncurry,Function.comp_apply,map_add,map_zsmul,LieHom.map_lie,FreeLieAlgebra.lift_of_apply,action]
    rw [hf]
    exact neg_add_cancel (A i j • lower K j)
end Words

theorem proposition_18_2 :
    ∃ ρ : PreSerre K A →ₗ⁅K⁆ Module.End K (Words K I),
      ∀ t, ρ ((firstRelations K A).mkQ t) = FreeLieAlgebra.lift K (Words.action K A) t :=
  ⟨(firstRelations K A).liftQ _ (Words.factors K A),fun t => DFunLike.congr_fun ((firstRelations K A).liftQ_mkQ _ (Words.factors K A)) t⟩

end HumphreysCh5
