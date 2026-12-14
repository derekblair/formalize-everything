import Humphreys.Ch6.Characters
import TauCeti.LinearAlgebra.SymmetricAlgebra.FiniteType
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Jacobson.Ring

/-! # Exercise 23.9. Every central character comes from a weight -/
namespace HumphreysCh6
open LieAlgebra Module

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- Extend a K-valued point along an integral inclusion of affine K-algebras.
Only the larger algebra needs to be of finite type in the proof. -/
theorem extend_character {A : Type*} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (B : Subalgebra K A) [Algebra.IsIntegral B A] (χ : B →ₐ[K] K) :
    ∃ φ : A →ₐ[K] K, ∀ b : B, φ b = χ b := by
  let I := RingHom.ker χ
  have hI : I.IsMaximal := RingHom.ker_isMaximal_of_surjective χ
    (fun k => ⟨algebraMap K B k, χ.commutes k⟩)
  obtain ⟨J, hJ, hJI⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := A) I
  let _ : Field (A ⧸ J) := Ideal.Quotient.field J
  have _ := finite_of_finite_type_of_isJacobsonRing K (A ⧸ J)
  let ψ : (A ⧸ J) →ₐ[K] K := IsAlgClosed.lift
  refine ⟨ψ.comp (Ideal.Quotient.mkₐ K J), fun b => ?_⟩
  have hmem : b - algebraMap K B (χ b) ∈ I := by
    rw [RingHom.mem_ker, map_sub, χ.commutes]
    exact sub_self _
  have hzero := Ideal.Quotient.eq_zero_iff_mem.mpr ((J.mem_of_liesOver I _).mp hmem)
  have he : (Ideal.Quotient.mkₐ K J) (b : A) = algebraMap K (A ⧸ J) (χ b) := by
    rw [← (Ideal.Quotient.mkₐ K J).commutes, ← sub_eq_zero, ← map_sub]
    exact hzero
  rw [AlgHom.comp_apply, he, ψ.commutes]
  rfl

open TauCeti

theorem exercise_23_9 {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {L : Type*} [LieRing L] [LieAlgebra K L]
    [IsKilling K L] [FiniteDimensional K L]
    {H : LieSubalgebra K L} [H.IsCartanSubalgebra] (b : (IsKilling.rootSystem H).Base)
    (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K) :
    ∃ μ : Dual K H, ∀ z, χ z = vermaCentralCharacter b μ z := by
  have _ := RootPairing.finite_weylGroup (IsKilling.rootSystem H)
  have _ : Finite (IsKilling.rootSystem H).weylGroup.op := Finite.of_equiv _ (Subgroup.equivOp _)
  have hi : Algebra.IsIntegral (linearInvariants H) (SymmetricAlgebra K H) := by
    rw [linearInvariants_eq_symmetricAlgebraInvariants]
    exact Representation.isIntegral_symmetricAlgebraInvariants (IsKilling.rootSystem H).weylGroupCorootRep
  let e := harishChandraLinearIso b
  obtain ⟨φ, he⟩ := extend_character (linearInvariants H) (χ.comp e.symm.toAlgHom)
  let lam := SymmetricAlgebra.lift.symm φ
  refine ⟨lam - weylVector (IsKilling.rootSystem H) b, fun z => ?_⟩
  rw [← lift_hcProjectionLinear, ← coe_harishChandraLinearIso_apply]
  have h := he (e z)
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] at h
  simpa only [lam, Equiv.apply_symm_apply] using h.symm

end HumphreysCh6
