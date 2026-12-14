import Humphreys.Ch5.Classical19
import Humphreys.Ch5.ShortRoots19
import TauCeti.Algebra.Lie.UniversalEnveloping.Density
import TauCeti.Algebra.Lie.Weights.Central

/-! # §§19.2–3. Associative generation, the printed Cayley basis and type G₂ -/
noncomputable section
namespace HumphreysCh5
open TauCeti TauCeti.Octonion Matrix
variable (K : Type*) [Field K]

/-- Apply to each irreducible module of Exercise 19.2. Products of the given
operators, including the empty product, span the full endomorphism algebra. -/
theorem associative_generation [IsAlgClosed K] (L M : Type*) [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] (h : LieModule.IsIrreducible K L M) :
    Function.Surjective (TauCeti.UniversalEnvelopingAlgebra.representation K L M) := by
  apply TauCeti.UniversalEnvelopingAlgebra.representation_surjective_of_endomorphisms_eq_smul
  intro f
  obtain ⟨c,hc⟩ := exists_forall_apply_eq_smul K L M f
  exact ⟨c,LieModuleHom.ext hc⟩

/-- Coordinates with respect to c₁−c₂, c₃, …, c₈, before the change of basis
needed for the short-root matrices. -/
theorem printed_coordinates (x : Octonion K) :
    x ∈ commutators K ↔ ∃! w : K × (Fin 3 → K) × (Fin 3 → K),
      cayley w.1 (-w.1) w.2.1 w.2.2 = x := by
  rw [commutators_eq,mem_imaginary]
  obtain ⟨a,b,v,w⟩ := x
  constructor
  · intro h
    have hb : b = -a := (neg_eq_iff_add_eq_zero.mpr (show a+b=0 from h)).symm
    subst b
    refine ⟨(a,-v,w),by simp [cayley],?_⟩
    rintro ⟨z,p,q⟩ he
    have hz := congrArg Octonion.a he
    have hp := congrArg Octonion.v he
    have hq := congrArg Octonion.w he
    exact Prod.ext hz (Prod.ext (by simpa [cayley] using congrArg Neg.neg hp) hq)
  · rintro ⟨⟨z,p,q⟩,he,_⟩
    rw [← he]
    simp [cayley,Octonion.trace]

/-- The derivation algebra has the short simple root first. -/
theorem cayley_type [CharZero K] :
    ClassicalType K (derivationLieAlgebra K (Octonion K)) CartanMatrix.G₂ᵀ := by
  let := invertibleOfNonzero (two_ne_zero : (2 : K) ≠ 0)
  let := invertibleOfNonzero (three_ne_zero : (3 : K) ≠ 0)
  exact classical_of_basis K (Octonion.lieBasis (R := K)) isSimple_derivationLieAlgebra

end HumphreysCh5
