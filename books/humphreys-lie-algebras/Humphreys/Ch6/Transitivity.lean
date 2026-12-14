import Humphreys.Ch6.Fundamental
import TauCeti.Algebra.Lie.HighestWeight.Reflection

/-! # Exercise 21.1. Triviality of the stabilizer of a base via weights -/
namespace HumphreysCh6
open LieAlgebra Module TauCeti RootPairing
open scoped Classical
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  (b : (IsKilling.rootSystem H).Base)
local notation "P" => IsKilling.rootSystem H

theorem exercise_21_1 (w : (P).weylGroup)
    (hw : ∀ i ∈ b.support, w.val.indexEquiv i ∈ b.support) : w = 1 := by
  let e := Fintype.equivFin b.support
  let c := fun i => (e i).val + 1
  let lam := b.toCoweightBasis.dualBasis.equivFun.symm (fun i => (c i : K))
  have hc (i : b.support) : (P).coroot' i lam = c i := by
    rw [rootSystem_coroot'_apply, ← b.toCoweightBasis_apply, ← Basis.dualBasis_repr,
      ← Basis.equivFun_apply]
    exact congrFun (b.toCoweightBasis.dualBasis.equivFun.apply_symm_apply (fun j => (c j : K))) i
  have hd : IsDominantIntegral b lam :=
    isDominantIntegral_iff_forall_coroot'.mpr fun i hi => ⟨_, hc ⟨i, hi⟩⟩
  have hv := isHighestWeightVector_irreducibleQuotientGenerator b lam
  let _ := isIrreducible_irreducibleQuotient b lam
  have hu := fun g => sub_weylGroup_smul_mem_posRootCone_of_genWeightSpace_ne_bot_of_isHighestWeightVector
    hv hd g hv.genWeightSpace_ne_bot
  have hr (i : H.root) : w • (P).root i = (P).root (w.val.indexEquiv i) :=
    (RootPairing.Equiv.root_indexEquiv_eq_smul P i w.val).symm
  have ht : w • lam - lam ∈ posRootCone P b := by
    obtain ⟨f, hf⟩ := (mem_posRootCone P b).mp (hu w⁻¹)
    have he := congrArg (fun x : Dual K H => w • x) hf
    simp only [smul_sub, smul_inv_smul, Finset.smul_sum] at he
    rw [he]
    refine AddSubmonoid.sum_mem _ fun i hi => ?_
    rw [smul_comm w, hr]
    apply AddSubmonoid.nsmul_mem
    exact AddSubmonoid.subset_closure (s := (P).root '' b.support) ⟨_, hw i hi, rfl⟩
  have he := sub_eq_zero.mp (eq_zero_of_add_eq_zero_of_mem_posRootCone P b ht (hu w) (by abel))
  have fixed (i : b.support) : w • (P).root i = (P).root i := by
    let j : b.support := ⟨_, hw i i.property⟩
    have h : (c j : K) = c i := by
      rw [← hc, ← hc]
      have hh := (P).coroot'_weylGroupToPerm_smul w i lam
      rw [he] at hh
      exact hh
    have hij : j = i := e.injective (Fin.ext (Nat.add_right_cancel (Nat.cast_injective h)))
    rw [hr]
    exact congrArg (fun t : b.support => (P).root t) hij
  have hspan : ∀ x ∈ Submodule.span ℤ ((P).root '' b.support), w • x = x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨j, hj, rfl⟩ := hx; exact fixed ⟨j,hj⟩
    | zero => exact smul_zero w
    | add x y _ _ hx hy => rw [smul_add, hx, hy]
    | smul n x _ hx => rw [smul_comm w n x, hx]
  exact weylGroup.eq_one_of_forall_smul_root_eq fun i => hspan _ (b.root_mem_span_int i)
end HumphreysCh6
