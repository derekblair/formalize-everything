/-
Copyright (c) 2026 Formalize Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauCeti.Algebra.Lie.AdjointAction.InnerAutomorphismGroup

/-! # The automorphism and inner automorphism groups of §2.3 -/

namespace HumphreysCh1

variable {F : Type*} [Field F]

/-- §2.3 (p. 8): The automorphism group `Aut L` of a Lie algebra `L`, realized as the subgroup of
`GL(L)` consisting of invertible linear maps preserving the Lie bracket. -/
def autGroup (F L : Type*) [CommRing F] [LieRing L] [LieAlgebra F L] :
    Subgroup (LinearMap.GeneralLinearGroup F L) where
  carrier := {g | ∀ x y : L, g • ⁅x, y⁆ = ⁅g • x, g • y⁆}
  mul_mem' {g h} hg hh x y := by rw [mul_smul, mul_smul, mul_smul, hh, hg]
  one_mem' _ _ := rfl
  inv_mem' {g} hg x y := by
    rw [← smul_left_cancel_iff g, smul_inv_smul, hg, smul_inv_smul, smul_inv_smul]

/-- Convert a `LieEquiv` `L ≃ₗ⁅F⁆ L` to an element of `autGroup F L`. -/
def lieEquivToAutGroup {L : Type*} [LieRing L] [LieAlgebra F L] (φ : L ≃ₗ⁅F⁆ L) :
    autGroup F L :=
  ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv φ.toLinearEquiv, fun x y => by
    simpa using φ.map_lie x y⟩

/-- Convert an element of `autGroup F L` to a `LieEquiv` `L ≃ₗ⁅F⁆ L`. -/
def autGroupToLieEquiv {L : Type*} [LieRing L] [LieAlgebra F L] (g : autGroup F L) :
    L ≃ₗ⁅F⁆ L :=
  { (g : LinearMap.GeneralLinearGroup F L).toLinearEquiv with
    map_lie' := g.2 _ _ }

/-- §2.3 (p. 9, `char F = 0`): The group of inner automorphisms `Int L` (`TauCeti.intLieAlgebra`)
is contained in `Aut L` (`autGroup F L`). -/
theorem intLieAlgebra_le_autGroup [CharZero F] {L : Type*} [LieRing L] [LieAlgebra F L] :
    letI : LieAlgebra ℚ L := TauCeti.ratLieAlgebra F L
    TauCeti.intLieAlgebra F L ≤ autGroup F L := by
  let _ : LieAlgebra ℚ L := TauCeti.ratLieAlgebra F L
  intro g hg x y
  exact TauCeti.map_lie_of_mem_intLieAlgebra hg x y

/-- §2.3 (p. 9, `char F = 0`): `Int L` as a subgroup of `Aut L` (`autGroup F L`). -/
noncomputable def innerAutSubgroup (F L : Type*) [Field F] [CharZero F] [LieRing L] [LieAlgebra F L] :
    Subgroup (autGroup F L) :=
  letI : LieAlgebra ℚ L := TauCeti.ratLieAlgebra F L
  (TauCeti.intLieAlgebra F L).subgroupOf (autGroup F L)

/-- §2.3 (p. 9, `char F = 0`): `Int L` is a **normal subgroup** of `Aut L`. -/
theorem innerAutSubgroup_normal [CharZero F] (L : Type*) [LieRing L] [LieAlgebra F L] :
    (innerAutSubgroup F L).Normal := by
  let _ : LieAlgebra ℚ L := TauCeti.ratLieAlgebra F L
  refine ⟨fun g hg φ => ?_⟩
  change ((φ * g * φ⁻¹ : autGroup F L) : LinearMap.GeneralLinearGroup F L) ∈
    TauCeti.intLieAlgebra F L
  have hφ : (φ : LinearMap.GeneralLinearGroup F L) =
      LinearMap.GeneralLinearGroup.ofLinearEquiv (autGroupToLieEquiv φ).toLinearEquiv := by
    ext x; rfl
  simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
  rw [hφ]
  exact (LieEquiv.conj_mem_intLieAlgebra_iff (autGroupToLieEquiv φ)).mpr hg

end HumphreysCh1
