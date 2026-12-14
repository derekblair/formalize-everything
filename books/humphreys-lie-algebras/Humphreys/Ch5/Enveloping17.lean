import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Domain
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Embedding
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis
import Mathlib.Algebra.Lie.Free
import Mathlib.LinearAlgebra.TensorAlgebra.Basis

/-! # Humphreys §17. The symbol map and ordered monomials -/
noncomputable section
namespace HumphreysCh5
open TauCeti.UniversalEnvelopingAlgebra
variable (F L : Type*) [Field F] [LieRing L] [LieAlgebra F L]

/-- The map on homogeneous words before factoring through the symmetric algebra. -/
def tensorSymbol : TensorAlgebra F L →ₐ[F] PBWAssociatedGraded F L :=
  TensorAlgebra.lift F (pbwGradedGenerator F L)

theorem lemma_17_3 :
    tensorSymbol F L = (pbwAssociatedGradedMap F L).comp
      (TensorAlgebra.lift F (SymmetricAlgebra.ι F (M := L))) ∧
    Function.Surjective (pbwAssociatedGradedMap F L) := by
  constructor
  · ext x
    simp [tensorSymbol, pbwAssociatedGradedMap_ι]
  · exact (pbwAssociatedGradedMap_bijective F L).2

theorem theorem_17_3 : Function.Bijective (pbwAssociatedGradedMap F L) :=
  pbwAssociatedGradedMap_bijective F L

theorem corollary_17_3B :
    Function.Injective (UniversalEnvelopingAlgebra.ι F : L → UniversalEnvelopingAlgebra F L) :=
  ι_injective F L

variable {F L}

theorem corollary_17_3C {I : Type*} [LinearOrder I] (b : Module.Basis I F L) :
    ∃ B : Module.Basis (I →₀ ℕ) F (UniversalEnvelopingAlgebra F L),
      B 0 = 1 ∧ ∀ n, B n = pbwMonomial F L b (n.toMultiset.sort (· ≤ ·)) :=
  ⟨b.pbwBasis, b.pbwBasis_zero, b.pbwBasis_apply⟩

theorem exercise_17_1 (F L : Type*) [Field F] [LieRing L] [LieAlgebra F L] :
    NoZeroDivisors (UniversalEnvelopingAlgebra F L) := inferInstance

def freeTensorEquiv {X V : Type*} [AddCommGroup V] [Module F V] (b : Module.Basis X F V) :
    UniversalEnvelopingAlgebra F (FreeLieAlgebra F X) ≃ₐ[F] TensorAlgebra F V :=
  (FreeLieAlgebra.universalEnvelopingEquivFreeAlgebra F X).trans
    (TensorAlgebra.equivFreeAlgebra b).symm

theorem exercise_17_4 {X V : Type*} [AddCommGroup V] [Module F V] (b : Module.Basis X F V)
    (x : X) : freeTensorEquiv b (UniversalEnvelopingAlgebra.ι F (FreeLieAlgebra.of F x)) =
      TensorAlgebra.ι F (b x) := by
  simp [freeTensorEquiv, FreeLieAlgebra.universalEnvelopingEquivFreeAlgebra,
    TensorAlgebra.equivFreeAlgebra_symm_ι]

/-- PBW makes the canonical map into the tensor algebra faithful. -/
theorem exercise_17_6 {X V : Type*} [AddCommGroup V] [Module F V] (b : Module.Basis X F V) :
    Function.Injective (fun z : FreeLieAlgebra F X =>
      freeTensorEquiv b (UniversalEnvelopingAlgebra.ι F z)) :=
  (freeTensorEquiv b).injective.comp (corollary_17_3B F _)

open MvPolynomial
attribute [local instance 100] LieRing.ofAssociativeRing

theorem lemma_17_4B {I : Type*} [LinearOrder I] (b : Module.Basis I F L) :
    ∃ ρ : L →ₗ⁅F⁆ Module.End F (MvPolynomial I F),
      (∀ i (σ : I →₀ ℕ), (∀ j ∈ σ.support, i ≤ j) →
        ρ (b i) (monomial σ 1) = X i * monomial σ 1) ∧
      ∀ d (x : L) (p : MvPolynomial I F), p ∈ restrictTotalDegree I F d →
        ρ x p - b.constr F X x * p ∈ restrictTotalDegree I F d :=
  ⟨b.pbwPolynomialRep, fun _ _ h => b.pbwPolynomialRep_basis_monomial_of_le 1 h,
    fun _ x _ hp => b.pbwPolynomialRep_sub_mul_mem_restrictTotalDegree x hp⟩

end HumphreysCh5
