import Humphreys.Ch5.Finite18
import TauCeti.Algebra.Lie.Solvable.Basic
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # §18.3. Semisimplicity via the quotient by the radical -/
noncomputable section
namespace HumphreysCh5
open LieAlgebra LieSubalgebra TauCeti Matrix
variable {K I L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [Fintype I] [DecidableEq I] {A : Matrix I I ℤ}

/-- No solvable ideal contains the neutral element of an sl₂ triple. -/
theorem neutral_survives {h e f : L} (t : IsSl2Triple h e f) (J : LieIdeal K L)
    [IsSolvable J] : J.mkQ h ≠ 0 := by
  intro hz
  obtain ⟨n,hn⟩ := IsSolvable.solvable K J
  have keep (k : ℕ) : h ∈ derivedSeriesOfIdeal K L k J := by
    induction k with
    | zero => exact J.mkQ_eq_zero.mp hz
    | succ k ih =>
      let D : LieIdeal K L := derivedSeriesOfIdeal K L k J
      have he := lie_mem_left K L D h e ih
      have hf := lie_mem_left K L D h f ih
      rw [t.lie_h_e_smul K] at he
      rw [t.lie_lie_smul_f K,neg_mem_iff] at hf
      rw [derivedSeriesOfIdeal_succ,← t.lie_e_f]
      exact LieSubmodule.lie_mem_lie ((D.toSubmodule.smul_mem_iff two_ne_zero).mp he)
        ((D.toSubmodule.smul_mem_iff two_ne_zero).mp hf)
  have hmem := keep n
  rw [(LieIdeal.derivedSeries_eq_bot_iff J n).mp hn] at hmem
  exact t.h_ne_zero hmem

variable {H E Y : I → L}

attribute [local instance 100] LieRing.ofAssociativeRing
private theorem independent_of_nonzero (sys : Initial A H E Y)
    (ha : A.Nondegenerate) (hn : ∀ i, H i ≠ 0) : LinearIndependent K H := by
  have he (i : I) : E i ≠ 0 := by
    intro h
    exact hn i (by rw [← sys.ef,h,zero_lie])
  choose φ hφ using fun i => Module.Projective.exists_dual_eq_one K (he i)
  let eval : L →ₗ[K] I → K := LinearMap.pi fun i =>
    (φ i).comp ((LinearMap.applyₗ (E i)).comp (ad K L).toLinearMap)
  have eq : eval ∘ H = fun i => ((Int.castRingHom K).mapMatrix A) i := by
    funext i j
    change φ j ⁅H i,E j⁆ = (A i j : K)
    rw [sys.he,← Int.cast_smul_eq_zsmul K,map_smul,hφ,smul_eq_mul,mul_one]
  apply LinearIndependent.of_comp eval
  rw [eq]
  apply Matrix.linearIndependent_rows_of_det_ne_zero
  rw [← RingHom.map_det]
  simpa using! ha.det_ne_zero

def Initial.basis (sys : Initial A H E Y) (ha : A.Nondegenerate)
    (hd : ∀ i, A i i = 2) (hn : ∀ i, H i ≠ 0)
    (span : lieSpan K L (Set.range E ∪ Set.range Y) = ⊤) :
    LieAlgebra.Basis I (lieSpan K L (Set.range H)) where
  A := Aᵀ
  h := H
  e := E
  f := Y
  cartan_eq_lieSpan := rfl
  span_ef := span
  linInd := independent_of_nonzero sys ha hn
  nondegen := by rw [nondegenerate_iff_det_ne_zero,det_transpose]; exact ha.det_ne_zero
  sl2 i := Initial.triple (A := A) (h := H) (e := E) (f := Y)
    sys (hd i) (hn i)
  lie_h_h := sys.hh
  lie_h_e i j := sys.he j i
  lie_h_f i j := by rw [transpose_apply,neg_smul]; exact sys.hf j i
  lie_e_f_ne := sys.off

def systemBasis (sys : IsSerreSystem K A H E Y) (ha : A.Nondegenerate)
    (hd : ∀ i, A i i = 2) (hn : ∀ i, H i ≠ 0)
    (span : lieSpan K L (Set.range E ∪ Set.range Y) = ⊤) :
    LieAlgebra.Basis I (lieSpan K L (Set.range H)) :=
  Initial.basis (A := A) (H := H) (E := E) (Y := Y)
    ⟨sys.lie_H_H,sys.lie_E_F_self,sys.lie_E_F_of_ne,sys.lie_H_E,sys.lie_H_F⟩ ha hd hn span

omit [CharZero K] [Fintype I] in
private theorem image_span (p : Matrix.ToLieAlgebra K A →ₗ⁅K⁆ L)
    (hp : Function.Surjective p) :
    lieSpan K L (Set.range (p ∘ serreE K A) ∪ Set.range (p ∘ serreF K A)) = ⊤ := by
  rw [Set.range_comp,Set.range_comp,← Set.image_union,← map_lieSpan,
    lieSpan_serreE_union_serreF_eq_top,← LieHom.range_eq_map,LieHom.range_eq_top]
  exact hp

private theorem onto_killing [FiniteDimensional K L] [IsKilling K L]
    (ha : A.Nondegenerate) (hd : ∀ i, A i i = 2)
    (p : Matrix.ToLieAlgebra K A →ₗ⁅K⁆ L) (hp : Function.Surjective p)
    (hn : ∀ i, p (serreH K A i) ≠ 0) : Function.Injective p := by
  let b := systemBasis ((isSerreSystem_serre K A).map p) ha hd hn (image_span p hp)
  have he : p = serreLift (isSerreSystem_lieBasis b) := by
    apply serre_hom_ext
    · intro i; exact (serreLift_serreH (isSerreSystem_lieBasis b) i).symm
    · intro i; exact (serreLift_serreE (isSerreSystem_lieBasis b) i).symm
    · intro i; exact (serreLift_serreF (isSerreSystem_lieBasis b) i).symm
  rw [he]
  exact b.serreLift_injective

/-- A representation of the presentation with finite-dimensional image and
nonzero Cartan generators has zero kernel. Apply the basis version of Serre
only *after* removing the image's radical. -/
theorem presentation_injective [FiniteDimensional K L] (ha : A.Nondegenerate)
    (hd : ∀ i, A i i = 2) (p : Matrix.ToLieAlgebra K A →ₗ⁅K⁆ L)
    (hn : ∀ i, p (serreH K A i) ≠ 0) : Function.Injective p := by
  let q := p.rangeRestrict
  let J := radical K p.range
  have hq : Function.Surjective q := p.surjective_rangeRestrict
  have hne (i) : q (serreH K A i) ≠ 0 := fun h => hn i (congrArg Subtype.val h)
  let b := systemBasis ((isSerreSystem_serre K A).map q) ha hd hne (image_span q hq)
  have inj := onto_killing ha hd (J.mkQ.comp q) (J.surjective_mkQ.comp hq)
    (fun i => neutral_survives (b.sl2 i) J)
  intro x y he
  exact inj (congrArg J.mkQ (show q x = q y from Subtype.ext he))

end HumphreysCh5
