import Humphreys.Ch6.Saturation
import TauCeti.LinearAlgebra.RootSystem.Weyl.Bases
import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.Linear
import TauCeti.Algebra.Lie.HighestWeight.Existence

/-! # Exercise 23.10. Independence of the linear Harish-Chandra map -/
namespace HumphreysCh6
open LieAlgebra LieModule Module TauCeti
open scoped Classical
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  (b c : (IsKilling.rootSystem H).Base)
local notation "P" => IsKilling.rootSystem H

set_option maxHeartbeats 500000 in
theorem exercise_23_10 : hcProjectionLinear b = hcProjectionLinear c := by
  obtain ⟨w,hw,-⟩ := c.existsUnique_map_eq b
  have hp := map_eq_iff_mapsTo_posRoots.mp hw
  have hr : w⁻¹ • weylVector P b = weylVector P c := by
    apply c.toCoweightBasis.ext
    intro i
    have ht : (P).weylGroupToPerm w i ∈ b.support := by
      rw [← hw, RootPairing.Base.support_map_eq, RootPairing.weylGroupToPerm_apply]
      exact Finset.mem_image_of_mem _ i.property
    rw [c.toCoweightBasis_apply, ← rootSystem_coroot'_apply, ← rootSystem_coroot'_apply,
      coroot'_weylVector P c i.property]
    have he := (P).coroot'_weylGroupToPerm_smul w i (w⁻¹ • weylVector P b)
    rw [smul_inv_smul] at he
    exact he.symm.trans (coroot'_weylVector P b ht)
  apply AlgHom.ext
  intro z
  apply (_root_.SymmetricAlgebra.translation (weylVector P b)).injective
  apply sub_eq_zero.mp
  apply polynomial_eq_zero_of_dominantIntegral b
  intro lam hl
  let _ := finiteDimensional_irreducibleQuotient_of_isDominantIntegral hl
  let _ := isIrreducible_irreducibleQuotient b lam
  have hv := isHighestWeightVector_irreducibleQuotientGenerator b lam
  have hne := genWeightSpace_weylGroup_smul_ne_bot hv hl w⁻¹ hv.genWeightSpace_ne_bot
  rw [ne_eq, ← LieSubmodule.toSubmodule_eq_bot] at hne
  obtain ⟨x,hx,hx0⟩ := (Submodule.ne_bot_iff _).mp hne
  have hv' : IsHighestWeightVector c (w⁻¹ • lam) x := by
    refine isHighestWeightVector_of_forall_genWeightSpace_add_eq_bot c ?_ hx hx0
    intro i hi
    by_contra hn
    have hd := sub_weylGroup_smul_mem_posRootCone_of_genWeightSpace_ne_bot_of_isHighestWeightVector
      hv hl w (χ := (P).root i + w⁻¹ • lam) hn
    rw [smul_add, smul_inv_smul, show lam - (w • (P).root i + lam) = -(w • (P).root i) by abel] at hd
    have hu : w • (P).root i ∈ posRootCone P b := by
      rw [show w • (P).root i = _ from (RootPairing.Equiv.root_indexEquiv_eq_smul P i w.val).symm]
      exact root_mem_posRootCone_of_mem_posRoots P b (hp hi)
    have hz := eq_zero_of_add_eq_zero_of_mem_posRootCone P b hu hd (add_neg_cancel _)
    rw [show w • (P).root i = _ from (RootPairing.Equiv.root_indexEquiv_eq_smul P i w.val).symm] at hz
    exact (P).ne_zero _ hz
  rw [map_sub, _root_.SymmetricAlgebra.lift_translation,
    _root_.SymmetricAlgebra.lift_translation, Algebra.linearMap_self, LinearMap.id_comp,
    lift_add_weylVector_hcProjectionLinear, ← (mem_linearInvariants_iff.mp
      (hcProjectionLinear_mem_linearInvariants c z)) w⁻¹, smul_add, hr,
    lift_add_weylVector_hcProjectionLinear, sub_eq_zero]
  apply smul_left_injective K hx0
  dsimp only
  rw [← hv.representation_eq_vermaCentralCharacter_smul_of_lieSpan_eq_top
      (lieSpan_irreducibleQuotientGenerator_eq_top b lam) z x,
    ← hv'.representation_eq_vermaCentralCharacter_smul_of_lieSpan_eq_top
      (lieSpan_singleton_eq_top_of_ne_zero hx0) z x]
end HumphreysCh6
