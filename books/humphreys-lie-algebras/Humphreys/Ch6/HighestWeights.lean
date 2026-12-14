import TauCeti.Algebra.Lie.Weights.Eigenvector
import TauCeti.Algebra.Lie.HighestWeight.Dual
import TauCeti.Algebra.Lie.HighestWeight.Weight.Verma
import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.DotOrbit
import TauCeti.Algebra.Lie.HighestWeight.FiniteDimensional
import TauCeti.Algebra.Lie.Weights.WeylInvariance

/-! # Humphreys §§20–21. Highest weights
`VermaModule b lam` is Z(λ), and `irreducibleQuotient b lam` is V(λ).
The maximal vector predicate includes nonvanishing. -/

noncomputable section
namespace HumphreysCh6
open TauCeti LieAlgebra LieModule Module

variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

/-- Exercise 20.1. No dimension hypothesis on the representation. -/
theorem exercise_20_1 (H : LieSubalgebra K L) [LieRing.IsNilpotent H] :
    iSupIndep fun χ : H → K => weightSpace M χ :=
  (iSupIndep_genWeightSpace K H M).mono fun χ => weightSpace_le_genWeightSpace M χ

alias lemma_20_1c := TauCeti.iSup_weightSpace_eq_top

variable [CharZero K] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {b : (IsKilling.rootSystem H).Base} {lam mu : Dual K H} {v w : M}

theorem lemma_20_1a {α χ : H → K} {x : L} (hx : x ∈ rootSpace H α)
    (hv : v ∈ weightSpace M χ) : ⁅x, v⁆ ∈ weightSpace M (α + χ) :=
  lie_mem_weightSpace_of_mem_weightSpace (mem_genWeightSpace_iff_forall_lie_eq_smul.mp hx) hv

/-- The sum is stable even when it does not exhaust M. Decompose the acting
element in L first, then the vector in the sum. -/
theorem lemma_20_1b (x : L) (hv : v ∈ ⨆ χ : H → K, weightSpace M χ) :
    ⁅x, v⁆ ∈ ⨆ χ : H → K, weightSpace M χ := by
  have hx : x ∈ ⨆ α : Weight K H L, genWeightSpace L (α : H → K) := by
    rw [iSup_genWeightSpace_eq_top' K H L]
    trivial
  refine LieSubmodule.iSup_induction _ (motive := fun y =>
    ⁅y, v⁆ ∈ ⨆ χ : H → K, weightSpace M χ) hx ?_ (by simp) ?_
  · intro α y hy
    refine LieSubmodule.iSup_induction _ (motive := fun u =>
      ⁅y, u⁆ ∈ ⨆ χ : H → K, weightSpace M χ) hv ?_ (by simp) ?_
    · intro χ u hu
      exact (le_iSup (weightSpace M) ((α : H → K) + χ)) (lemma_20_1a hy hu)
    · intro u w hu hw
      rw [lie_add]
      exact add_mem hu hw
  · intro y z hy hz
    rw [add_lie]
    exact add_mem hy hz

alias theorem_20_2_negative_span := TauCeti.eq_top_of_isHighestWeightVector_of_lieSpan_eq_top
alias theorem_20_2b :=
  TauCeti.sub_mem_posRootCone_of_genWeightSpace_ne_bot_of_isHighestWeightVector_of_lieSpan_eq_top
alias theorem_20_2_top_line :=
  TauCeti.genWeightSpace_eq_span_singleton_of_isHighestWeightVector_of_lieSpan_eq_top
alias theorem_20_2_maximal :=
  TauCeti.isGreatest_maximalSubmodule_of_isHighestWeightVector_of_lieSpan_eq_top

/-- Two maximal vectors in a simple module generate the same highest line. -/
theorem corollary_20_2 [LieModule.IsIrreducible K L M]
    (hv : IsHighestWeightVector b lam v) (hw : IsHighestWeightVector b mu w) :
    lam = mu ∧ ∃ c : K, c ≠ 0 ∧ w = c • v := by
  obtain rfl := hv.unique_of_isIrreducible hw
  exact ⟨rfl, exists_eq_smul_of_isHighestWeightVector_of_lieSpan_eq_top hv
    (lieSpan_singleton_eq_top_of_ne_zero hv.ne_zero) hw⟩

alias theorem_20_3A := TauCeti.nonempty_lieModuleEquiv_of_isHighestWeightVector

/-- The canonical quotient supplies the witness even for nonintegral λ. -/
theorem theorem_20_3B (b : (IsKilling.rootSystem H).Base) (lam : Dual K H) :
    LieModule.IsIrreducible K L (irreducibleQuotient b lam) ∧
      ∃ v : irreducibleQuotient b lam, IsHighestWeightVector b lam v :=
  ⟨isIrreducible_irreducibleQuotient b lam, _, isHighestWeightVector_irreducibleQuotientGenerator b lam⟩

alias exercise_20_5_span := TauCeti.weightSpace_vermaModule_eq_span
alias exercise_20_5_basis := TauCeti.vermaBasis_mem_weightSpace
alias exercise_20_5 := TauCeti.finrank_weightSpace_vermaModule
/-- The PBW map from U(N⁻) to the quotient has zero kernel. -/
theorem exercise_20_7 (b : (IsKilling.rootSystem H).Base) (lam : Dual K H)
    (u : UniversalEnvelopingAlgebra K (negativeNilradical H b)) :
    TauCeti.UniversalEnvelopingAlgebra.map K (negativeNilradical H b).incl u ∈
      vermaIdeal b lam ↔ u = 0 := by
  rw [← vermaMk_eq_zero_iff, ← smul_vermaGenerator,
    ← universalEnvelopingEquivVermaModule_apply, map_eq_zero_iff _ (LinearEquiv.injective _)]

alias exercise_20_7_proper := TauCeti.vermaIdeal_ne_top

alias theorem_21_1 := TauCeti.IsHighestWeightVector.isDominantIntegral
alias theorem_21_2 := TauCeti.finiteDimensional_of_isHighestWeightVector_of_isDominantIntegral
alias theorem_21_2_weights := TauCeti.weightSpace_weylGroup_smul_eq_bot_iff
alias theorem_21_2_multiplicity := TauCeti.finrank_weightSpace_weylGroup_smul
alias corollary_21_2_surjective :=
  TauCeti.exists_isDominantIntegral_nonempty_lieModuleEquiv_irreducibleQuotient

theorem corollary_21_2_injective :
    Nonempty (irreducibleQuotient b lam ≃ₗ⁅K,L⁆ irreducibleQuotient b mu) ↔ lam = mu :=
  nonempty_lieModuleEquiv_iff_eq_of_isHighestWeightVector
    (isHighestWeightVector_irreducibleQuotientGenerator b lam)
    (isHighestWeightVector_irreducibleQuotientGenerator b mu)

alias exercise_21_4 := TauCeti.isHighestWeightVector_pow_toEnd_vermaGenerator

theorem exercise_21_6 [IsAlgClosed K] [FiniteDimensional K M] [LieModule.IsIrreducible K L M]
    (hv : IsHighestWeightVector b lam v) :
    Nonempty (Dual K M ≃ₗ⁅K,L⁆ irreducibleQuotient b
      (-(longestElement (IsKilling.rootSystem H) b • lam))) := by
  obtain ⟨f, hf⟩ := exists_isHighestWeightVector_dual hv
  let _ := TauCeti.LieModule.isIrreducible_dual (K := K) (L := L) (M := M)
  exact theorem_20_3A hf (isHighestWeightVector_irreducibleQuotientGenerator _ _)

end HumphreysCh6
