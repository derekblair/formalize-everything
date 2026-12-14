import TauCeti.Algebra.Lie.InvariantForm.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.Powers
import TauCeti.Algebra.Lie.HighestWeight.Freudenthal
import TauCeti.Algebra.Lie.HighestWeight.ChevalleyRestriction
import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.Isomorphism

/-! # Humphreys §§22–23. Multiplicities and central characters

TauCeti uses the symmetric algebra under Killing duality. Its dot invariants
are the ordinary invariants in coordinates translated by the Weyl vector.
The Verma central character also evaluates the center on any cyclic quotient. -/

namespace HumphreysCh6

/-- Apply to the adjoint module. Nonzero suffices for both forms. -/
theorem lemma_22_1 {K L M : Type*} [Field K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] [LieModule.IsIrreducible K L M]
    {f g : LinearMap.BilinForm K M} (hf : f.lieInvariant L) (hg : g.lieInvariant L)
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) : ∃ a : K, a ≠ 0 ∧ f = a • g := by
  obtain ⟨a, ha⟩ := TauCeti.LieModule.exists_eq_smul_of_lieInvariant hf hg hg0
  exact ⟨a, fun h => hf0 (by rw [ha, h, zero_smul]), ha⟩

alias theorem_22_3 := TauCeti.freudenthal_multiplicity_formula
alias theorem_22_3_weight_spaces := TauCeti.genWeightSpace_eq_weightSpace
alias proposition_22_5B := TauCeti.formalCharacter_tensor
alias exercise_22_2_center := TauCeti.casimirElement_mem_center
alias exercise_22_2_basis := TauCeti.casimirElement_eq_sum

alias theorem_23_1 := LieSubalgebra.map_lieInvariants_lieCartanRestriction
alias proposition_23_2 := TauCeti.isHighestWeightVector_pow_toEnd_vermaGenerator
alias corollary_23_2 := TauCeti.vermaCentralCharacter_dotAction
alias theorem_23_3 := TauCeti.vermaCentralCharacter_eq_iff
alias lemma_23_3 := TauCeti.exists_mem_dotInvariants_lift_eq_zero_one
alias lemma_23_3_translation := TauCeti.translation_neg_weylVector_mem_linearInvariants_iff
alias exercise_23_4 := TauCeti.casimir_smul_of_isHighestWeightVector_of_lieSpan_eq_top
alias exercise_23_4_scalar := TauCeti.casimirScalar_def
alias exercise_23_5 := TauCeti.SymmetricAlgebra.span_range_ι_pow_eq_top
alias exercise_23_8 := TauCeti.polynomial_eq_zero_of_dominantIntegral
alias exercise_23_8_extension := TauCeti.hcProjection_mem_dotInvariants

end HumphreysCh6
