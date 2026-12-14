/-
Copyright (c) 2026 Formalize Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Humphreys.Ch4.AdjointEigenspaces15
import Mathlib.Algebra.Lie.Derivation.Killing
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.JordanChevalley

/-! # Abstract Jordan decomposition in the Borel conjugacy argument -/

open LieAlgebra LieSubalgebra Module
noncomputable section
namespace HumphreysCh4
variable {F L : Type*} [Field F] [CharZero F] [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]

/-- The semisimple and nilpotent parts of an element of a self-normalizing subalgebra
belong to that subalgebra. -/
theorem jordan_parts_mem_self_normalizing (B : LieSubalgebra F L) (hB : B.normalizer = B)
    {s n : L} (hx : s+n ∈ B) (hs : (ad F L s).IsSemisimple)
    (hn : IsNilpotent (ad F L n)) (hcomm : ⁅s,n⁆ = 0) : s ∈ B ∧ n ∈ B := by
  let D := ad F L (s+n)
  obtain ⟨v,hv,w,hw,vnil,wss,hsum⟩ := D.exists_isNilpotent_isSemisimple
  let _ : LieRing (Module.End F L) := LieRing.ofAssociativeRing
  have hcomm' : Commute (ad F L n) (ad F L s) := by
    apply Commute.symm
    rw [commute_iff_lie_eq, ← LieHom.map_lie,hcomm,map_zero]
  have hvw : Commute v w := Algebra.commute_of_mem_adjoin_singleton_of_commute hw
    (Algebra.commute_of_mem_adjoin_self hv).symm
  have he : ad F L n + ad F L s = v + w := by rw [add_comm, ← map_add]; exact hsum
  obtain ⟨rfl,rfl⟩ := Module.End.isNilpotent_isSemisimple_unique hn hs vnil wss hcomm' hvw he
  have stable (f : Module.End F L) (hf : f ∈ Algebra.adjoin F {D}) : ∀ u ∈ B, f u ∈ B := by
    induction hf using Algebra.adjoin_induction with
    | mem f hf => obtain rfl := Set.mem_singleton_iff.mp hf; exact fun _ hu => B.lie_mem hx hu
    | algebraMap r => exact fun u hu => B.smul_mem r hu
    | add f g _ _ hf hg => exact fun u hu => B.add_mem (hf u hu) (hg u hu)
    | mul f g _ _ hf hg => exact fun u hu => hf _ (hg u hu)
  rw [← hB, LieSubalgebra.mem_normalizer_iff, LieSubalgebra.mem_normalizer_iff]
  exact ⟨stable _ hw,stable _ hv⟩

/-- Every element of a finite-dimensional Killing Lie algebra over an algebraically closed
field of characteristic zero has commuting semisimple and nilpotent parts. -/
theorem exists_jordan_parts [IsAlgClosed F] [LieAlgebra.IsKilling F L] (x : L) :
    ∃ s n : L, (ad F L s).IsSemisimple ∧ IsNilpotent (ad F L n) ∧ ⁅s,n⁆ = 0 ∧ x = s+n := by
  let _ : LieRing (Module.End F L) := LieRing.ofAssociativeRing
  let D := ad F L x
  obtain ⟨N,hN,S,hS,nNil,sSS,hDS⟩ := D.exists_isNilpotent_isSemisimple
  have hcomm : Commute D S := Algebra.commute_of_mem_adjoin_self hS
  have hsub : D - S = N := by rw [hDS, add_sub_cancel_right]
  have heigen {a : F} {u : L} (hu : u ∈ adGenEigenspace x a) : S u = a • u :=
    Module.End.apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil hu hcomm
      sSS.isFinitelySemisimple (hsub.symm ▸ nNil)
  have hleib (u v : L) : S ⁅u,v⁆ = ⁅u,S v⁆ + ⁅S u,v⁆ := by
    have htop : (⨆ a : F, adGenEigenspace x a) = ⊤ := Module.End.iSup_maxGenEigenspace_eq_top D
    have hu : u ∈ ⨆ a : F, adGenEigenspace x a := htop.symm ▸ Submodule.mem_top
    have hv : v ∈ ⨆ a : F, adGenEigenspace x a := htop.symm ▸ Submodule.mem_top
    induction hu using Submodule.iSup_induction' with
    | mem a u hu =>
      induction hv using Submodule.iSup_induction' with
      | mem b v hv =>
        rw [heigen hu,heigen hv,heigen ((lemma_15_1_bracket x).1 a b u hu v hv),
          smul_lie,lie_smul,add_smul,add_comm]
      | zero => simp
      | add _ _ _ _ h h' => simp only [lie_add,map_add,h,h']; abel
    | zero => simp
    | add _ _ _ _ h h' => simp only [add_lie,map_add,h,h']; abel
  let ds : LieDerivation F L L :=
    { toLinearMap := S
      leibniz' := fun u v => by rw [hleib,← lie_skew v,sub_neg_eq_add] }
  obtain ⟨s,hs⟩ := LieDerivation.IsKilling.exists_eq_ad ds
  have he : ad F L s = S := by
    simpa only [LieDerivation.coe_ad_apply_eq_ad_apply] using
      congrArg (fun d : LieDerivation F L L => (d : Module.End F L)) hs
  refine ⟨s,x-s,he ▸ sSS,?_,?_,by abel⟩
  · rw [map_sub,he]; exact hsub.symm ▸ nNil
  · have hxs : ⁅x,s⁆ = 0 := by
      apply (LieDerivation.IsKilling.ad_apply_eq_zero_iff F L _).mp
      ext z
      change ((LieDerivation.ad F L ⁅x,s⁆ : Module.End F L) z) = 0
      rw [LieDerivation.coe_ad_apply_eq_ad_apply, (ad F L).map_lie, he]
      change ((D*S-S*D) z) = 0
      rw [hcomm.eq, sub_self, LinearMap.zero_apply]
    rw [lie_sub,lie_self,← lie_skew s x,hxs,neg_zero,sub_zero]

end HumphreysCh4
