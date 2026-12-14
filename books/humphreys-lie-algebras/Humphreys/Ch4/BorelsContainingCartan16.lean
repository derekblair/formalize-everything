/-
Copyright (c) 2026 Formalize-Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Humphreys.Ch4.ClosedRoots16
import Humphreys.Ch4.ParabolicSubalgebras16

/-! # Borel subalgebras containing a fixed Cartan subalgebra -/

open LieAlgebra LieModule
noncomputable section
namespace HumphreysCh4
variable {F L : Type*} [Field F] [CharZero F] [IsAlgClosed F]
  [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [LieAlgebra.IsKilling F L]

/-- **Byproduct of Theorem 16.4** (Humphreys, pp. 86–87). Every Borel containing a Cartan
subalgebra is standard relative to that Cartan. -/
theorem isStandardBorel_of_le
    (H : LieSubalgebra F L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L]
    (B : LieSubalgebra F L) (hB : IsBorelSubalgebra B) (hHB : H ≤ B) :
    ∃ b : (IsKilling.rootSystem H).Base, B = TauCeti.borelSubalgebra H b := by
  let P := IsKilling.rootSystem H
  let S : Set H.root := {i | (rootSpace H (i.1 : H → F)).toSubmodule ≤ B.toSubmodule}
  have hclosed : ∀ i ∈ S, ∀ j ∈ S, ∀ k, P.root i + P.root j = P.root k → k ∈ S := by
    intro i hi j hj k hijk z hz
    have heq : (i.1 : H → F) + (j.1 : H → F) = (k.1 : H → F) := funext fun h => LinearMap.congr_fun hijk h
    have hn : (i.1 : H → F) + (j.1 : H → F) ≠ 0 := heq.symm ▸ H.isNonZero_coe_root k
    obtain ⟨e, he, he0⟩ := i.1.exists_ne_zero
    obtain ⟨f, hf, rfl⟩ := TauCeti.exists_mem_rootSpace_lie_eq (H.isNonZero_coe_root i)
      (H.isNonZero_coe_root j) hn (heq.symm ▸ k.1.genWeightSpace_ne_bot) he he0 (heq.symm ▸ hz)
    exact B.lie_mem (hi he) (hj hf)
  have hasym : ∀ i ∈ S, ∀ j ∈ S, P.root i + P.root j ≠ 0 := by
    intro i hi j hj hij
    have hneg : (j.1 : H → F) = -(i.1 : H → F) := by
      ext h
      have hk := LinearMap.congr_fun (eq_neg_of_add_eq_zero_right hij) h
      exact hk
    obtain ⟨h, e, f, t, he, hf⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero (H.isNonZero_coe_root i)
    have hf' : f ∈ rootSpace H (j.1 : H → F) := hneg.symm ▸ hf
    exact not_isSolvable_of_isSl2Triple_mem B t (hi he) (hj hf') hB.1
  obtain ⟨b, hs⟩ := exists_base_of_closed_asymmetric_roots P S hclosed hasym
  refine ⟨b, hB.2 _ (isBorelSubalgebra_standard H b).1 ?_⟩
  change B.toSubmodule ≤ (TauCeti.borelSubalgebra H b).toSubmodule
  rw [submodule_eq_iSup_inf_rootSpace_of_triangularizable H B.toSubmodule
    (fun _ hh _ hz => B.lie_mem (hHB hh) hz)]
  refine iSup_le fun w z hz => ?_
  by_cases hw : w.IsZero
  · have hmem := hz.2
    rw [show (w : H → F) = 0 from hw, LieAlgebra.rootSpace_zero_eq F L H] at hmem
    exact TauCeti.le_borelSubalgebra H b hmem
  · by_cases hz0 : z = 0
    · exact hz0 ▸ (TauCeti.borelSubalgebra H b).zero_mem
    let i : H.root := ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
    have hi : i ∈ S := by
      have hspan : Submodule.span F {z} = (rootSpace H (w : H → F)).toSubmodule :=
        Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 hz.2)
          ((finrank_span_singleton hz0).trans (IsKilling.finrank_rootSpace_eq_one w hw).symm)
      change (rootSpace H (w : H → F)).toSubmodule ≤ B.toSubmodule
      rw [← hspan]
      exact (Submodule.span_singleton_le_iff_mem _ _).2 hz.1
    exact TauCeti.positiveNilradical_le_borelSubalgebra H b
      (TauCeti.mem_positiveNilradical_of_mem_rootSpace H b (hs hi) hz.2)

end HumphreysCh4
