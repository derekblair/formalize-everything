module

public import AtiyahMacdonald.Chapter02Exercises
public import AtiyahMacdonald.Chapter02Tor
public import AtiyahMacdonald.Chapter06Exercises
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Polynomial.Basic

public section

namespace AtiyahMacdonald.Chapter07

open Polynomial Chapter02.Exercises

variable (A M : Type*) [CommRing A] [AddCommGroup M] [Module A M]

/-- Exercise 10. The coefficient module is unchanged when the scalars
are reduced modulo its annihilator. -/
theorem exercise10 [IsNoetherian A M] : IsNoetherian A[X] (PolynomialModule A M) := by
  let I := Module.annihilator A M
  let B := A ⧸ I
  let _ : Module B M := Module.quotientAnnihilator (R := A) (M := M)
  have : IsNoetherianRing B := Chapter06.exercise04Noetherian A M
  have : IsNoetherian B M :=
    ((Module.isTorsionBySet_annihilator A M).semilinearMap.isNoetherian_iff_of_bijective
      Function.bijective_id).mp inferInstance
  let σ : A[X] →+* B[X] := Polynomial.mapRingHom (Ideal.Quotient.mk I)
  have : RingHomSurjective σ := ⟨Polynomial.map_surjective _ Ideal.Quotient.mk_surjective⟩
  let f : PolynomialModule A M →ₛₗ[σ] PolynomialModule B M :=
    { toFun := fun p ↦ PolynomialModule.ofCoeff B p.coeff
      map_add' := fun _ _ ↦ rfl
      map_smul' := by
        intro a p
        apply PolynomialModule.ext
        ext n
        simp only [PolynomialModule.smul_apply, σ,
          coe_mapRingHom, coeff_map]
        rfl }
  have hf : Function.Bijective f :=
    ((PolynomialModule.coeffEquiv A).trans (PolynomialModule.coeffEquiv B).symm).bijective
  rw [f.isNoetherian_iff_of_bijective hf, (exercise06 (A := B) (M := M)).isNoetherian_iff]
  infer_instance

open IsLocalRing FreeResolution in
/-- Exercise 15. Index zero in the positive Tor convention denotes Tor₁. -/
theorem exercise15 [IsNoetherianRing A] [IsLocalRing A] [Module.Finite A M] :
    List.TFAE [Module.Free A M, Module.Flat A M,
      Function.Injective ((maximalIdeal A).subtype.rTensor M),
      vanishes (R := A) M 0 ⟨ResidueField A⟩] := by
  have := Module.finitePresentation_of_finite A M
  tfae_have 1 → 2 := fun _ ↦ inferInstance
  tfae_have 2 → 4 := fun _ ↦
    (positiveTorZero_iff M _ _).mp (positiveTorZero_of_flat M _ _)
  tfae_have 4 → 3 := injective_of_tor_quotient_zero M (maximalIdeal A)
  tfae_have 3 → 1 := fun h ↦ Module.free_of_maximalIdeal_rTensor_injective h
  tfae_finish

end AtiyahMacdonald.Chapter07
