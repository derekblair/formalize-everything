import TauCeti.Algebra.Lie.Reductive.Basic
import Mathlib.Algebra.Lie.Semisimple.Lemmas

/-! # Humphreys §19.1. Criteria for reductivity -/
namespace HumphreysCh5
open LieAlgebra LieModule Module
attribute [local instance 100] LieRing.ofAssociativeRing
variable (F L : Type*) [Field F] [LieRing L] [LieAlgebra F L]

theorem exercise_19_1 [HasTrivialRadical F (derivedSeries F L 1)] :
    HasCentralRadical F L :=
  TauCeti.hasCentralRadical_of_hasTrivialRadical_derivedSeries F L

variable [CharZero F] [FiniteDimensional F L]

theorem proposition_19_1a [HasCentralRadical F L] :
    IsCompl (center F L) (derivedSeries F L 1) ∧
      LieAlgebra.IsSemisimple F (derivedSeries F L 1) :=
  (TauCeti.hasCentralRadical_iff_isCompl_center_derivedSeries F L).mp inferInstance

theorem proposition_19_1b [IsAlgClosed F] (V : Type*) [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [LieRingModule L V] [LieModule F L V]
    [LieModule.IsIrreducible F L V] [LieModule.IsFaithful F L V] :
    HasCentralRadical F L ∧ finrank F (center F L) ≤ 1 ∧
      ((∀ x, LinearMap.trace F V (toEnd F L V x) = 0) → HasTrivialRadical F L) := by
  obtain ⟨hc,he⟩ := hasCentralRadical_and_of_isIrreducible_of_isFaithful F L V
  refine ⟨hc, ?_, hasTrivialRadical_of_isIrreducible_of_isFaithful F L V⟩
  let f : center F L →ₗ[F] (F ∙ (LinearMap.id : Module.End F V)) :=
    ((toEnd F L V).toLinearMap.comp (center F L).toSubmodule.subtype).codRestrict _
      (fun z => (he z).mp z.property)
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext ((show Function.Injective (toEnd F L V) from LieModule.IsFaithful.injective_toEnd) (congrArg Subtype.val h))
  refine (LinearMap.finrank_le_finrank_of_injective hf).trans ?_
  have : Nontrivial V := nontrivial_of_isIrreducible F L V
  exact (finrank_span_singleton (show (LinearMap.id : Module.End F V) ≠ 0 from
    (one_ne_zero : (1 : Module.End F V) ≠ 0))).le

end HumphreysCh5
