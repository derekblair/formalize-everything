import Humphreys.Ch4.IsomorphismTheorem14

/-! # Humphreys §18.1 and §18.4(b). Standard generators and rigidity -/
noncomputable section
namespace HumphreysCh5
open LieAlgebra LieAlgebra.IsKilling LieModule LieSubalgebra HumphreysCh4

variable {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]
variable {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
variable [LieAlgebra.HasTrivialRadical F L]

/-- TauCeti indexes Cartan entries by the acting coroot first. -/
theorem proposition_18_1 (H : LieSubalgebra F L) [H.IsCartanSubalgebra]
    [LieModule.IsTriangularizable F H L] (b : (rootSystem H).Base) [DecidableEq b.support]
    (x y : b.support → L)
    (hx : ∀ i : b.support, x i ∈ rootSpace H (⇑((i : H.root) : Weight F H L)))
    (hy : ∀ i : b.support, y i ∈ rootSpace H (-⇑((i : H.root) : Weight F H L)))
    (hxy : ∀ i : b.support, ⁅x i,y i⁆ = (((rootSystem H).coroot i : H) : L)) :
    lieSpan F L (Set.range x ∪ Set.range y) = ⊤ ∧
    TauCeti.IsSerreSystem F b.cartanMatrix.transpose
      (fun i ↦ (((rootSystem H).coroot i : H) : L)) x y := by
  have ht := fun i : b.support =>
    isSl2Triple_of_rootVectors H i (hx i) (hy i) (hxy i)
  exact ⟨lieSpan_range_union_eq_top_of_mem_rootSpace b x y ht hx hy,
    TauCeti.isSerreSystem_coroot b ht hx hy⟩

/-- The prescribed-vector uniqueness assertion has precisely the form of §14.2. -/
theorem theorem_18_4b {L' : Type*} [LieRing L'] [LieAlgebra F L']
    [FiniteDimensional F L'] [LieAlgebra.HasTrivialRadical F L']
    (H : LieSubalgebra F L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L]
    (hH : HumphreysCh2.IsMaximalToral H)
    (H' : LieSubalgebra F L') [H'.IsCartanSubalgebra] [LieModule.IsTriangularizable F H' L']
    (hH' : HumphreysCh2.IsMaximalToral H')
    (ϕ : HumphreysCh3.RootSystemIso (lieRootSystem H hH) (lieRootSystem H' hH'))
    {Δ : Set (HumphreysCh2.rootRealSpace H)} (hΔ : (lieRootSystem H hH).IsBase Δ)
    (x : {α : H.root // HumphreysCh2.rootToReal H α ∈ Δ} → L)
    (x' : {α : H.root // HumphreysCh2.rootToReal H α ∈ Δ} → L')
    (hx : ∀ i, x i ∈ rootSpace H ((i.1 : Weight F H L) : H → F) ∧ x i ≠ 0)
    (hx' : ∀ i, x' i ∈ rootSpace H' ((inducedRootEquiv H hH H' hH' ϕ i.1 : Weight F H' L') : H' → F) ∧ x' i ≠ 0) :
    ∃! π : L ≃ₗ⁅F⁆ L',
      (∀ h : H, π (h : L) = (inducedCartanEquiv H hH H' hH' ϕ h : L')) ∧
      (∀ i, π (x i) = x' i) := by
  exact theorem_14_2_semisimple H hH H' hH' ϕ hΔ x x' hx hx'

end HumphreysCh5
