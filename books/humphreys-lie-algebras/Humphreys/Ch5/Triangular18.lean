import Humphreys.Ch5.Relations18
import Mathlib.Algebra.Lie.Basis.Basic

/-! # §18.2. The triangular decomposition before imposing the Serre relations -/
noncomputable section
namespace HumphreysCh5
open LieSubalgebra CartanMatrix PreSerre
attribute [local instance 100] LieRing.ofAssociativeRing
variable (K : Type*) [Field K] {I : Type*} [DecidableEq I] (A : Matrix I I ℤ)

theorem preSerre_span :
    lieSpan K (PreSerre K A) (Set.range (X K A) ∪ Set.range (Y K A)) = ⊤ := by
  let S := lieSpan K (PreSerre K A) (Set.range (X K A) ∪ Set.range (Y K A))
  have ex (i : I) : X K A i ∈ S := subset_lieSpan (.inl ⟨i,rfl⟩)
  have ey (i : I) : Y K A i ∈ S := subset_lieSpan (.inr ⟨i,rfl⟩)
  have hle : lieSpan K _ (Set.range (FreeLieAlgebra.of K (X := Generators I))) ≤
      S.comap (firstRelations K A).mkQ := by
    apply lieSpan_le.mpr
    rintro _ ⟨(i|i|i),rfl⟩
    · change H K A i ∈ S
      rw [← (initial K A).ef]
      exact S.lie_mem (ex i) (ey i)
    · exact ex i
    · exact ey i
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨t,rfl⟩ := (firstRelations K A).surjective_mkQ x
  exact hle (by rw [TauCeti.FreeLieAlgebra.lieSpan_range_of_eq_top]; trivial)

variable [Fintype I] [CharZero K]

theorem preSerre_independent (ha : A.Nondegenerate) : LinearIndependent K (H K A) := by
  obtain ⟨ρ,hρ⟩ := proposition_18_2 K A
  let test : PreSerre K A →ₗ[K] I → K := LinearMap.pi fun j =>
    -((Finsupp.lapply [j]).comp ((LinearMap.applyₗ (Words.vector K [j])).comp ρ.toLinearMap))
  have he : test ∘ H K A = fun i => ((Int.castRingHom K).mapMatrix A) i := by
    funext i j
    change -(ρ ((firstRelations K A).mkQ (FreeLieAlgebra.of K (.H i)))
      (Words.vector K [j]) [j]) = (A i j : K)
    rw [hρ,FreeLieAlgebra.lift_of_apply]
    simp [Words.action,Words.weight,Words.vector,Words.diagonal]
  apply LinearIndependent.of_comp test
  rw [he]
  apply Matrix.linearIndependent_rows_of_det_ne_zero
  rw [← RingHom.map_det]
  simpa using! ha.det_ne_zero

def preBasis (ha : A.Nondegenerate) (hd : ∀ i, A i i = 2) :
    LieAlgebra.Basis I (lieSpan K (PreSerre K A) (Set.range (H K A))) where
  A := A.transpose
  h := H K A
  e := X K A
  f := Y K A
  cartan_eq_lieSpan := rfl
  span_ef := preSerre_span K A
  linInd := preSerre_independent K A ha
  nondegen := by rw [Matrix.nondegenerate_iff_det_ne_zero,Matrix.det_transpose]; exact ha.det_ne_zero
  sl2 i := (initial K A).triple (hd i) ((preSerre_independent K A ha).ne_zero i)
  lie_h_h := (initial K A).hh
  lie_h_e i j := (initial K A).he j i
  lie_h_f i j := by rw [Matrix.transpose_apply,neg_smul]; exact (initial K A).hf j i
  lie_e_f_ne := (initial K A).off

theorem theorem_18_2 (ha : A.Nondegenerate) (hd : ∀ i, A i i = 2) :
    let b := preBasis K A ha hd
    let C := lieSpan K (PreSerre K A) (Set.range (H K A))
    LinearIndependent K (H K A) ∧ IsLieAbelian C ∧
      (C : Submodule K (PreSerre K A)) = Submodule.span K (Set.range (H K A)) ∧
      iSupIndep ![C.toLieSubmodule,b.borelLower,b.borelUpper] ∧
      iSup ![C.toLieSubmodule,b.borelLower,b.borelUpper] = ⊤ := by
  intro b C
  refine ⟨b.linInd,b.isLieAbelian_cartan,b.coe_cartan_eq_span,?_,
    b.iSup_cartan_borelLower_borelUpper_eq_top⟩
  let := b.isLieAbelian_cartan
  rw [b.cartan_eq,b.borelLower_eq,b.borelUpper_eq]
  exact b.iSupIndep_rootSpace
end HumphreysCh5
