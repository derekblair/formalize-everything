import Marcus.Ch8.RelativeRay
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.HilbertTower
import TauCeti.NumberTheory.NumberField.Global.Ideles.IdealExtension
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport

/-!
# The principal ideal theorem

The transfer argument is adapted from TauCeti's current `ClassFields/PrincipalIdeal.lean`. Extended
idele classes of `K` lie in the trivial-modulus ray subgroup of `H(K)`, hence extension of ideals
is trivial on class groups. Evaluation at a nonzero ideal gives capitulation in `H(K)`.
-/

public noncomputable section

open IntermediateField IsDedekindDomain NumberField
open scoped nonZeroDivisors

namespace Marcus

namespace Aux.ch8_principal

open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields

variable {K : Type} [Field K] [NumberField K]

/-- Intermediate-field form of the idelic transfer theorem. -/
theorem ideleClassExtension_mem_range_ideleClassNormMap_of_isGalois_of_unramified
    (E : IntermediateField K (SeparableClosure K)) [NumberField E]
    [IsGalois K E] [Algebra (hilbertClassField K) E]
    [IsScalarTower (hilbertClassField K) E (SeparableClosure K)]
    (hur : ∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal)
    [IsUnramifiedAtInfinitePlaces K E]
    (c : IdeleClassGroup (𝓞 K) K) :
    ideleClassExtension K (hilbertClassField K) c ∈
      (ideleClassNormMap (hilbertClassField K) E :
        IdeleClassGroup (𝓞 E) E →*
          IdeleClassGroup (𝓞 (hilbertClassField K)) (hilbertClassField K)).range := by
  obtain ⟨V, rfl⟩ := (exists_classField_eq_iff E).2 ⟨inferInstance, inferInstance⟩
  exact ideleClassExtension_mem_range_ideleClassNormMap_of_unramified V hur c

section RelativeHilbert

variable (K) {L : Type} [Field L] [NumberField L] [Algebra K L]
  [Algebra L (SeparableClosure K)] [IsScalarTower K L (SeparableClosure K)]

variable (L) in
/-- The Hilbert class field of `L`, realized in the separable closure of the smaller base `K`. -/
abbrev hilbertClassFieldOver : IntermediateField K (SeparableClosure K) :=
  rayClassFieldOver K (Modulus.one L)

variable (L) in
/-- The relative Hilbert class field is unramified over the smaller base at every finite prime
lying below an unramified prime of the intermediate base. -/
theorem isUnramifiedAt_hilbertClassFieldOver_of_isUnramifiedAt
    [Algebra L (hilbertClassFieldOver K L)]
    [IsScalarTower L (hilbertClassFieldOver K L) (SeparableClosure K)]
    {w : HeightOneSpectrum (𝓞 (hilbertClassFieldOver K L))}
    (hL : Algebra.IsUnramifiedAt (𝓞 K) (w.under (𝓞 L)).asIdeal) :
    Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal :=
  isUnramifiedAt_rayClassFieldOver_of_notMem_support_of_isUnramifiedAt K (Modulus.one L)
    (by simp) hL

variable (L) in
/-- The relative Hilbert class field is unramified over its own base at every infinite place. -/
instance isUnramifiedAtInfinitePlaces_hilbertClassFieldOver_tower_top
    [Algebra L (hilbertClassFieldOver K L)]
    [IsScalarTower L (hilbertClassFieldOver K L) (SeparableClosure K)] :
    IsUnramifiedAtInfinitePlaces L (hilbertClassFieldOver K L) :=
  (isAdmissibleModulus_one_iff.1
    (isAdmissibleModulus_rayClassFieldOver K (Modulus.one L))).2

variable (L) in
/-- The relative Hilbert class field is unramified at the infinite places over the smaller base. -/
instance isUnramifiedAtInfinitePlaces_hilbertClassFieldOver [IsUnramifiedAtInfinitePlaces K L] :
    IsUnramifiedAtInfinitePlaces K (hilbertClassFieldOver K L) := by
  let _ := algebraRayClassFieldOver K (Modulus.one L)
  have := isScalarTower_left_rayClassFieldOver K (Modulus.one L)
  have := isScalarTower_right_rayClassFieldOver K (Modulus.one L)
  exact IsUnramifiedAtInfinitePlaces.trans K L (hilbertClassFieldOver K L)

variable (L) in
/-- The Hilbert class field of a Galois intermediate field is Galois over the smaller base. -/
instance isGalois_hilbertClassFieldOver [IsGalois K L] :
    IsGalois K (hilbertClassFieldOver K L) :=
  isGalois_rayClassFieldOver_of_forall_isAdmissibleModulus K (Modulus.one L)
    fun f g hcomp ↦ isAdmissibleModulus_one_iff.mpr
      ⟨(forall_heightOneSpectrum_ringOfIntegers_isUnramifiedAt_iff
          f.toRingEquiv g hcomp).mp (isUnramifiedAt_hilbertClassField L),
        isUnramifiedAtInfinitePlaces_of_equiv_equiv f.toRingEquiv g hcomp⟩

end RelativeHilbert

/-- Every idele class of `K`, extended to `H(K)`, lies in the trivial-modulus ray subgroup. -/
theorem ideleClassExtension_hilbertClassField_mem_raySubgroup (K : Type) [Field K]
    [NumberField K] (c : IdeleClassGroup (𝓞 K) K) :
    ideleClassExtension K (hilbertClassField K) c ∈
      raySubgroup (Modulus.one (hilbertClassField K)) := by
  let H := hilbertClassField K
  let H₂ := hilbertClassFieldOver K H
  let _ := algebraRayClassFieldOver K (Modulus.one H)
  have := isScalarTower_right_rayClassFieldOver K (Modulus.one H)
  rw [← range_ideleClassNormMap_rayClassFieldOver K (Modulus.one H)]
  exact ideleClassExtension_mem_range_ideleClassNormMap_of_isGalois_of_unramified H₂
    (fun w ↦ isUnramifiedAt_hilbertClassFieldOver_of_isUnramifiedAt K H
      (isUnramifiedAt_hilbertClassField K _)) c

/-- Extension of ideals induces the trivial homomorphism on class groups of `H(K)`. -/
theorem extendedHom_hilbertClassField_eq_one (K : Type) [Field K] [NumberField K] :
    ClassGroup.extendedHom (𝓞 K) (𝓞 (hilbertClassField K)) = 1 :=
  extendedHom_eq_one_iff_forall_ideleClassExtension_mem_raySubgroup.mpr
    (ideleClassExtension_hilbertClassField_mem_raySubgroup K)

end Aux.ch8_principal

open TauCeti.ClassFieldTheory
open Aux.ch8_principal

/-- **`C8.F1.capitulation`** — Marcus, Chapter 8, † Fact 1 (p. 165), principal ideal theorem.
Every ideal of the ring of integers of `K` becomes principal in the ring of integers of `H(K)`. -/
theorem C8.F1.capitulation (K : Type) [Field K] [NumberField K] (I : Ideal (𝓞 K)) :
    (I.map (algebraMap (𝓞 K) (𝓞 (hilbertClassField K)))).IsPrincipal := by
  rcases eq_or_ne I ⊥ with rfl | hI
  · rw [Ideal.map_bot]
    exact bot_isPrincipal
  have h := DFunLike.congr_fun (extendedHom_hilbertClassField_eq_one K)
    (ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩)
  rw [ClassGroup.extendedHom_mk0, MonoidHom.one_apply] at h
  exact (ClassGroup.mk0_eq_one_iff (ClassGroup.extendedIdeal (𝓞 K)
    (𝓞 (hilbertClassField K)) ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩).2).mp h

end Marcus
