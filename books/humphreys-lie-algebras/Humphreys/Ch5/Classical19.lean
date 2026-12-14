import Humphreys.Ch5.Symplectic19
import Humphreys.Ch1.SolvableNilpotent3
import TauCeti.Algebra.Lie.Orthogonal.TypeB.Basis
import TauCeti.Algebra.Lie.Orthogonal.TypeD.Killing
import TauCeti.Algebra.Lie.Orthogonal.Killing
import TauCeti.Algebra.Lie.Symplectic.Killing

/-! # Exercise 19.2. The four classical families -/
noncomputable section
namespace HumphreysCh5
open LieAlgebra LieAlgebra.IsKilling LieSubalgebra TauCeti Matrix HumphreysCh1
open SpecialLinear Symplectic Orthogonal
attribute [local instance 100] LieRing.ofAssociativeRing
variable (K : Type*) [Field K] [CharZero K]

/-- The rank and type are witnessed by a Cartan subalgebra, paired root vectors
and the actual base of its root system. -/
def ClassicalType (L : Type*) [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  IsSimple K L ∧ ∃ _ : HasTrivialRadical K L, ∃ H : LieSubalgebra K L,
    ∃ b : LieAlgebra.Basis (Fin n) H,
    letI := b.isCartanSubalgebra
    letI := b.isTriangularizable
    Module.finrank K H = n ∧ IsLieAbelian H ∧ H.IsCartanSubalgebra ∧
      (∀ i, b.e i ∈ rootSpace H (⇑(b.baseSupp i)) ∧ b.f i ∈ rootSpace H (-⇑(b.baseSupp i))) ∧
      ∃ c : (rootSystem H).Base, ∃ e : Fin n ≃ c.support,
        ∀ i j, c.cartanMatrix (e i) (e j) = A i j

theorem classical_of_basis {L : Type*} [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    {n : ℕ} {H : LieSubalgebra K L} (b : LieAlgebra.Basis (Fin n) H)
    (hs : IsSimple K L) : ClassicalType K L b.A := by
  let := hasTrivialRadical_of_isSimple (F := K) (L := L)
  let := b.isCartanSubalgebra
  let := b.isTriangularizable
  refine ⟨hs,inferInstance,H,b,?_,b.isLieAbelian_cartan,inferInstance,
    fun i => ⟨lieBasis_e_mem_rootSpace b i,lieBasis_f_mem_rootSpace b i⟩,
    b.base,b.baseSupportEquiv,?_⟩
  · change Module.finrank K H.toSubmodule = n
    rw [b.coe_cartan_eq_span,finrank_span_eq_card b.linInd,Fintype.card_fin]
  · intro i j; simp [b.cartanMatrix_base_eq]

theorem exercise_19_2 (n : ℕ) :
    (0 < n → LieModule.IsIrreducible K (sl (Fin (n+1)) K) (Fin (n+1) → K) ∧
      ClassicalType K (sl (Fin (n+1)) K) (CartanMatrix.A n)) ∧
    (2 ≤ n+1 →
      LieModule.IsIrreducible K (humphreysTypeB (n+1) K) (Unit ⊕ Fin (n+1) ⊕ Fin (n+1) → K) ∧
      Nonempty (humphreysTypeB (n+1) K ≃ₗ⁅K⁆ typeB (Fin (n+1)) K) ∧
      ClassicalType K (typeB (Fin (n+1)) K) (CartanMatrix.B (n+1))) ∧
    (3 ≤ n+1 →
      LieModule.IsIrreducible K (sp (Fin (n+1)) K) (Fin (n+1) ⊕ Fin (n+1) → K) ∧
      ClassicalType K (sp (Fin (n+1)) K) (CartanMatrix.C (n+1))) ∧
    (4 ≤ n →
      LieModule.IsIrreducible K (typeD (Fin n) K) (Fin n ⊕ Fin n → K) ∧
      ClassicalType K (typeD (Fin n) K) (CartanMatrix.D n)) := by
  refine ⟨fun hn => ⟨naturalA K n,?_⟩,?_,?_,?_⟩
  · let b := Linear19.basisA K n
    have eq : b.A = CartanMatrix.A n := rfl
    rw [← eq]
    apply classical_of_basis K b
    apply chain_simple b (by omega) (by simp [eq,CartanMatrix.A])
    intro i j h; simp [eq,CartanMatrix.A]; grind
  · intro hn
    refine ⟨?_,⟨humphreysTypeBEquivMathlibTypeB _ K two_ne_zero⟩,?_⟩
    · apply isIrreducible_skewAdjointMatricesLieSubalgebra_standard (J := humphreysSB (n+1) K)
      · simp [IsSymm,humphreysSB,JD,fromBlocks_transpose]
      · have sq : humphreysSB (n+1) K * humphreysSB (n+1) K = 1 := by
          simp [humphreysSB,JD,fromBlocks_multiply]
        exact ⟨⟨_,_,sq,sq⟩,rfl⟩
      · simp; omega
    · let b := typeBLieBasis (K := K) n
      have eq : b.A = CartanMatrix.B (n+1) := rfl
      rw [← eq]
      apply classical_of_basis K b
      apply chain_simple b (by omega) (by simp [eq,CartanMatrix.B])
      intro i j h; simp [eq,CartanMatrix.B]; grind
  · intro hn
    refine ⟨inferInstance,?_⟩
    let b := Symplectic19.basisC K n
    have eq : b.A = CartanMatrix.C (n+1) := rfl
    rw [← eq]
    apply classical_of_basis K b
    apply chain_simple b (by omega) (by simp [eq,CartanMatrix.C])
    intro i j h; simp [eq,CartanMatrix.C]; grind
  · intro hn
    constructor
    · apply isIrreducible_skewAdjointMatricesLieSubalgebra_standard (J := JD (Fin n) K)
      · simp [IsSymm,JD,fromBlocks_transpose]
      · have sq : JD (Fin n) K * JD (Fin n) K = 1 := by simp [JD,fromBlocks_multiply]
        exact ⟨⟨_,_,sq,sq⟩,rfl⟩
      · simp; omega
    · rw [← TypeDStd.lieBasis_A_eq (K := K) n hn]
      exact classical_of_basis K _ (TypeDStd.isSimple_typeD n hn)
end HumphreysCh5
