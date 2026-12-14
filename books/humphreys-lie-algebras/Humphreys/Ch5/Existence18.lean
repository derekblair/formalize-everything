import Humphreys.Ch5.Rigidity18
import Humphreys.Ch5.Generators18

/-! # §§18.3–4. Serre's theorem, existence, and inclusions -/
noncomputable section
namespace HumphreysCh5
open LieAlgebra LieAlgebra.IsKilling LieSubalgebra TauCeti Matrix
variable (K : Type*) [Field K] [CharZero K]
  {I R M N : Type*} [Fintype I] [DecidableEq I] [CommRing R] [IsDomain R] [CharZero R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing I R M N} [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
local notation "A" => b.cartanMatrixᵀ
local notation "L" => Matrix.ToLieAlgebra K A

def presentedCartan := lieSpan K L (Set.range (serreH K A))

def presentedBasis : LieAlgebra.Basis b.support (presentedCartan K b) :=
  systemBasis (isSerreSystem_serre K A)
    (by rw [nondegenerate_iff_det_ne_zero,det_transpose]; exact b.cartanMatrix_nondegenerate.det_ne_zero)
    (fun i => b.cartanMatrix_apply_same i) (serre_independent K b).ne_zero
    (lieSpan_serreE_union_serreF_eq_top K A)

private theorem trivial_radical {J : Type*} [Fintype J] [DecidableEq J] (B : Matrix J J ℤ)
    [FiniteDimensional K (Matrix.ToLieAlgebra K B)]
    (hn : B.Nondegenerate) (hd : ∀ j, B j j = 2)
    (t : ∀ j, IsSl2Triple (serreH K B j) (serreE K B j) (serreF K B j)) :
    HasTrivialRadical K (Matrix.ToLieAlgebra K B) := by
  let D := radical K (Matrix.ToLieAlgebra K B)
  have inj := presentation_injective hn hd D.mkQ (fun i => neutral_survives (t i) D)
  refine ⟨eq_bot_iff.mpr ?_⟩
  intro x hx
  exact inj ((D.mkQ_eq_zero.mpr hx).trans (map_zero D.mkQ).symm)

theorem serre_semisimple : HasTrivialRadical K L := by
  let := serre_finite K b
  exact trivial_radical K A
    (by rw [nondegenerate_iff_det_ne_zero,det_transpose]; exact b.cartanMatrix_nondegenerate.det_ne_zero)
    (fun i => b.cartanMatrix_apply_same i) (presentedBasis K b).sl2

/-- Over different ground fields the root system is identified by its
based Cartan matrix. The indexing equivalence matches each simple root. -/
theorem theorem_18_3 :
    letI := serre_finite K b
    letI := serre_semisimple K b
    let H := presentedCartan K b
    letI : H.IsCartanSubalgebra := (presentedBasis K b).isCartanSubalgebra
    letI : LieModule.IsTriangularizable K H L := (presentedBasis K b).isTriangularizable
    FiniteDimensional K L ∧ HasTrivialRadical K L ∧ H.IsCartanSubalgebra ∧
      (H : Submodule K L) = Submodule.span K (Set.range (serreH K A)) ∧
      ∃ c : (rootSystem H).Base, ∃ e : b.support ≃ c.support,
        ∀ i j, c.cartanMatrix (e i) (e j) = b.cartanMatrix i j := by
  let d := presentedBasis K b
  intro H
  let := serre_finite K b
  let := serre_semisimple K b
  let := d.isCartanSubalgebra
  let := d.isTriangularizable
  refine ⟨inferInstance,inferInstance,inferInstance,d.coe_cartan_eq_span,
    d.base,d.baseSupportEquiv,?_⟩
  intro i j
  simp [d.cartanMatrix_base_eq]
  rfl

/-- For a root pairing over the same field this gives an actual root pairing equivalence. -/
theorem theorem_18_4a {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    (Q : RootPairing I K U V) [Q.IsRootSystem] [Q.IsCrystallographic] [Q.IsReduced] (c : Q.Base) :
    letI := serre_finite K c
    letI := serre_semisimple K c
    let H := presentedCartan K c
    letI : H.IsCartanSubalgebra := (presentedBasis K c).isCartanSubalgebra
    letI : LieModule.IsTriangularizable K H (Matrix.ToLieAlgebra K c.cartanMatrixᵀ) :=
      (presentedBasis K c).isTriangularizable
    Nonempty (Q.Equiv (rootSystem H)) := by
  intro H
  let := serre_finite K c
  let := serre_semisimple K c
  let := (presentedBasis K c).isCartanSubalgebra
  let := (presentedBasis K c).isTriangularizable
  obtain ⟨_,_,_,_,d,e,he⟩ := theorem_18_3 K c
  exact ⟨c.equivOfCartanMatrixEq d e he⟩

/-- Diagram inclusions preserve the full Cartan entries, including bond orientation. -/
theorem exercise_18_4 {J : Type*} [Fintype J] [DecidableEq J]
    (B : Matrix J J ℤ) (hB : B.Nondegenerate) (hd : ∀ i, B i i = 2)
    (j : J ↪ b.support) (hj : (A).submatrix j j = B) :
    ∃ p : Matrix.ToLieAlgebra K B →ₗ⁅K⁆ L, Function.Injective p ∧
      ∀ i, p (serreH K B i) = serreH K A (j i) ∧
        p (serreE K B i) = serreE K A (j i) ∧ p (serreF K B i) = serreF K A (j i) := by
  let := serre_finite K b
  have sys := (isSerreSystem_serre K A).submatrix j.injective
  rw [hj] at sys
  refine ⟨serreLift sys,presentation_injective hB hd _ ?_,fun i =>
    ⟨serreLift_serreH sys i,serreLift_serreE sys i,serreLift_serreF sys i⟩⟩
  intro i
  rw [serreLift_serreH]
  exact (serre_independent K b).ne_zero (j i)

end HumphreysCh5
