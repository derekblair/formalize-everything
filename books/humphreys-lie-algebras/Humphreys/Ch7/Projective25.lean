import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
import Humphreys.Ch1.IdealsAndHomomorphisms2
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Exercise 25.9 in the trace-zero realization, valid also in bad characteristic. -/
open Matrix LieAlgebra.SpecialLinear
noncomputable section
namespace HumphreysCh7.TypeA
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

def conjugation : SpecialLinearGroup ι K →* Equiv.Perm (sl ι K) where
  toFun g := (HumphreysCh1.slConjLieEquiv g.toGL).toLinearEquiv.toEquiv
  map_one' := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    change (1 : SpecialLinearGroup ι K).val * x.val * ((1 : SpecialLinearGroup ι K)⁻¹).val = x.val
    simp
  map_mul' g h := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    change (g*h).val * x.val * ((g*h)⁻¹).val =
      g.val * (h.val * x.val * (h⁻¹).val) * (g⁻¹).val
    simp only [_root_.mul_inv_rev, SpecialLinearGroup.coe_mul, mul_assoc]

/-- The quadratic term is the integral second divided power. -/
theorem elementary {i j : ι} (h : i ≠ j) (c : K) (x : sl ι K) :
    (conjugation (SpecialLinearGroup.transvection h c) x).val =
    x.val + (single i j c * x.val - x.val * single i j c) -
      single i j c * x.val * single i j c := by
  let g := SpecialLinearGroup.transvection h c
  change g.val * x.val * (g⁻¹).val = _
  unfold g
  rw [SpecialLinearGroup.transvection_inv, SpecialLinearGroup.transvection_coe,
    SpecialLinearGroup.transvection_coe, ← single_neg]
  noncomm_ring

theorem kernel : (conjugation (ι := ι) (K := K)).ker = Subgroup.center _ := by
  ext g
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    obtain ⟨r, hr⟩ := mem_range_scalar_of_commute_transvectionStruct (M := g.val) fun t ↦ by
      let x : sl ι K := ⟨single t.i t.j t.c, by
        rw [mem_sl_iff, trace]
        exact Finset.sum_eq_zero fun k _ ↦ by
          simp [diag_apply, show ¬(t.i = k ∧ t.j = k) from
            fun e ↦ t.hij (e.1.trans e.2.symm)]⟩
      have e : g.val * x.val * (g⁻¹).val = x.val :=
        congrArg (fun p : Equiv.Perm (sl ι K) ↦ (p x).val) h
      have d := congrArg (· * g.val) e
      rw [mul_assoc, ← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one,
        mul_one] at d
      change (1 + x.val) * g.val = g.val * (1 + x.val)
      rw [add_mul, mul_add, one_mul, mul_one, d]
    apply Subgroup.mem_center_iff.mpr
    intro a
    apply Subtype.ext
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, ← hr]
    exact (scalar_commute r (Commute.all r) a.val).symm
  · intro h
    obtain ⟨r, _, hr⟩ := SpecialLinearGroup.mem_center_iff.mp h
    apply Equiv.ext
    intro x
    apply Subtype.ext
    change g.val * x.val * (g⁻¹).val = x.val
    have e := (scalar_commute r (Commute.all r) x.val).eq
    rw [hr] at e
    rw [e, mul_assoc, ← SpecialLinearGroup.coe_mul, mul_inv_cancel,
      SpecialLinearGroup.coe_one, mul_one]

def elementaryGroup : Subgroup (Equiv.Perm (sl ι K)) :=
  Subgroup.closure (conjugation '' Set.range (TransvectionStruct.toSpecialLinearGroup :
    TransvectionStruct ι K → SpecialLinearGroup ι K))

def projective :
    (SpecialLinearGroup ι K ⧸ Subgroup.center _) ≃* ↥(elementaryGroup (ι := ι) (K := K)) := by
  unfold elementaryGroup
  rw [← MonoidHom.map_closure, SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top_of_field, Subgroup.map_top]
  exact (QuotientGroup.quotientMulEquivOfEq kernel.symm).trans
    (QuotientGroup.quotientKerEquivRange conjugation)

end HumphreysCh7.TypeA
