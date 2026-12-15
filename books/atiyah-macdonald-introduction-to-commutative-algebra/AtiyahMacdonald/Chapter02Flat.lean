module

public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-! # Chapter 2. Scalars and exactness -/

public section

open Function TensorProduct

namespace AtiyahMacdonald.Chapter02

universe u

variable {A : Type u} [CommRing A] {B : Type*} [CommRing B] [Algebra A B]
  {M : Type u} [AddCommGroup M] [Module A M]

/-- 2.16 -/
theorem finiteRestriction [Module B M] [IsScalarTower A B M]
    [Module.Finite A B] [Module.Finite B M] : Module.Finite A M :=
  Module.Finite.trans B M

/-- 2.17 -/
theorem finiteExtension [Module.Finite A M] : Module.Finite B (B ⊗[A] M) := inferInstance

/-- 2.18 -/
theorem rightExact {X Y Z : Type*} [AddCommGroup X] [Module A X] [AddCommGroup Y]
    [Module A Y] [AddCommGroup Z] [Module A Z] {f : X →ₗ[A] Y} {g : Y →ₗ[A] Z}
    (h : Exact f g) (s : Surjective g) :
    Exact (f.rTensor M) (g.rTensor M) ∧ Surjective (g.rTensor M) :=
  ⟨rTensor_exact M h s, LinearMap.rTensor_surjective M s⟩

/-- The book's definition of flatness, tested at each consecutive pair. -/
def PreservesExact (A M : Type u) [CommRing A] [AddCommGroup M] [Module A M] : Prop :=
  ∀ ⦃X Y Z : Type u⦄ [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module A X] [Module A Y] [Module A Z] ⦃f : X →ₗ[A] Y⦄ ⦃g : Y →ₗ[A] Z⦄,
    Exact f g → Exact (f.rTensor M) (g.rTensor M)

/-- 2.19. Include the identification of (i) with Mathlib's finite-submodule test. -/
theorem flatCriteria :
    (PreservesExact A M ↔ Module.Flat A M) ∧
    (PreservesExact A M ↔ ∀ {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y]
      [AddCommGroup Z] [Module A X] [Module A Y] [Module A Z]
      (f : X →ₗ[A] Y) (g : Y →ₗ[A] Z), Injective f → Exact f g → Surjective g →
        Injective (f.rTensor M) ∧ Exact (f.rTensor M) (g.rTensor M) ∧ Surjective (g.rTensor M)) ∧
    (PreservesExact A M ↔ ∀ ⦃X Y : Type u⦄ [AddCommGroup X] [AddCommGroup Y]
      [Module A X] [Module A Y] (f : X →ₗ[A] Y), Injective f → Injective (f.rTensor M)) ∧
    (PreservesExact A M ↔ ∀ {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
      [Module A X] [Module A Y] [Module.Finite A X] [Module.Finite A Y]
      (f : X →ₗ[A] Y), Injective f → Injective (f.rTensor M)) := by
  have e : PreservesExact A M ↔ Module.Flat A M := Module.Flat.iff_rTensor_exact.symm
  refine ⟨e, ?_, e.trans Module.Flat.iff_rTensor_preserves_injective_linearMap, ?_⟩
  · rw [e, Module.Flat.iff_rTensor_preserves_injective_linearMap]
    constructor
    · intro h X Y Z _ _ _ _ _ _ f g i ex s
      exact ⟨h f i, rightExact ex s⟩
    · intro h X Y _ _ _ _ f i
      exact (h f _ i f.exact_map_mkQ_range (LinearMap.range f).mkQ_surjective).1
  · rw [e]
    constructor
    · intro h X Y _ _ _ _ _ _ f i
      exact Module.Flat.rTensor_preserves_injective_linearMap f i
    · intro h
      constructor
      intro Y _ _ _ X hx
      let := Module.addCommMonoidToAddCommGroup A (M := Y)
      let : Module.Finite A X := Module.Finite.iff_fg.mpr hx
      exact h X.subtype Subtype.val_injective

/-- Inline exercise 2.20. -/
theorem flatExtension [Module.Flat A M] : Module.Flat B (B ⊗[A] M) := inferInstance

end AtiyahMacdonald.Chapter02
