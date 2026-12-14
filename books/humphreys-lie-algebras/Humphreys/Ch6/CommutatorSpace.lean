import Humphreys.Ch6.LocallyFinite
import Humphreys.Ch5.Exercises17
import TauCeti.Algebra.Lie.UniversalEnveloping.Basic
import Mathlib.Tactic.NoncommRing

/-! # Exercise 23.7. The commutator space complements the center -/
namespace HumphreysCh6
open LieAlgebra LieModule
attribute [local instance 100] LieRing.ofAssociativeRing
variable (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ι₀" => UniversalEnvelopingAlgebra.ι K

theorem commutator_span :
    Submodule.span K {z : U | ∃ x y : U, ⁅x,y⁆ = z} =
    Submodule.span K {z : U | ∃ (x : L) (y : U), ⁅ι₀ x,y⁆ = z} := by
  let D := Submodule.span K {z : U | ∃ (x : L) (y : U), ⁅ι₀ x,y⁆ = z}
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,y,rfl⟩
    change ⁅x,y⁆ ∈ D
    induction x using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing y with
    | ι x => exact Submodule.subset_span ⟨x,y,rfl⟩
    | algebraMap a =>
      rw [Ring.lie_def, Algebra.commutes, sub_self]; exact D.zero_mem
    | add x z hx hz => rw [add_lie]; exact D.add_mem (hx y) (hz y)
    | mul x z hx hz =>
      have he : ⁅x*z,y⁆ = ⁅x,z*y⁆ + ⁅z,y*x⁆ := by
        simp only [Ring.lie_def]; noncomm_ring
      rw [he]; exact D.add_mem (hx _) (hz _)
  · apply Submodule.span_mono
    rintro _ ⟨x,y,rfl⟩
    exact ⟨ι₀ x,y,rfl⟩

theorem exercise_23_7 [CharZero K] [IsKilling K L] [FiniteDimensional K L] :
    IsCompl (Subalgebra.center K U).toSubmodule
      (Submodule.span K {z : U | ∃ x y : U, ⁅x,y⁆ = z}) := by
  letI : LieRingModule L U := LieRingModule.compLieHom U (UniversalEnvelopingAlgebra.ι K)
  letI : LieModule K L U := LieModule.compLieHom U (UniversalEnvelopingAlgebra.ι K)
  haveI : ComplementedLattice (LieSubmodule K L U) := by
    apply complemented_of_locally_finite
    intro z
    obtain ⟨W,hw,hf,hl⟩ := HumphreysCh5.exercise_17_3 K L z
    exact ⟨{ W with lie_mem := fun {x y} hy => hl x y hy },hw,hf⟩
  let T := maxTrivSubmodule K L U
  let D := ⁅(⊤ : LieIdeal K L), (⊤ : LieSubmodule K L U)⁆
  have ht : (Subalgebra.center K U).toSubmodule = T.toSubmodule := by
    ext z
    change z ∈ Subalgebra.center K U ↔ z ∈ maxTrivSubmodule K L U
    rw [TauCeti.UniversalEnvelopingAlgebra.mem_center_iff_forall_lie_ι, mem_maxTrivSubmodule]
    apply forall_congr'
    intro x
    change ⁅z,ι₀ x⁆ = 0 ↔ ⁅ι₀ x,z⁆ = 0
    rw [Ring.lie_def, Ring.lie_def, sub_eq_zero, sub_eq_zero, eq_comm]
  have hd : Submodule.span K {z : U | ∃ (x : L) (y : U), ⁅ι₀ x,y⁆ = z} = D.toSubmodule := by
    unfold D
    rw [LieSubmodule.lieIdeal_oper_eq_linear_span']
    simp only [LieSubmodule.mem_top, true_and]
    rfl
  rw [commutator_span, ht, hd]
  have h : IsCompl T D := isCompl_trivial_derived
  exact ⟨disjoint_iff.mpr (by rw [← LieSubmodule.inf_toSubmodule,h.inf_eq_bot]; rfl),
    codisjoint_iff.mpr (by rw [← LieSubmodule.sup_toSubmodule,h.sup_eq_top]; rfl)⟩
end HumphreysCh6
