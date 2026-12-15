module

public import AtiyahMacdonald.Chapter01Exercises
public import Mathlib.Algebra.Ring.BooleanRing

/-! # Boolean lattices and Stone representation (Exercises 24–25) -/

public section

namespace AtiyahMacdonald.Chapter01.Exercises

open PrimeSpectrum TopologicalSpace

universe u

/-- Both operations of the associated ring, the order and operations of the
associated lattice, and the two canonical round trips. -/
theorem exercise24 (L : Type*) [BooleanAlgebra L] (A : Type*) [BooleanRing A] :
    (∀ a b : L, toBoolRing a + toBoolRing b = toBoolRing ((a ⊓ bᶜ) ⊔ (aᶜ ⊓ b)) ∧
      toBoolRing a * toBoolRing b = toBoolRing (a ⊓ b)) ∧
    (∀ a b : A, (toBoolAlg a ≤ toBoolAlg b ↔ a = a * b) ∧
      toBoolAlg a ⊔ toBoolAlg b = toBoolAlg (a + b + a * b) ∧
      toBoolAlg a ⊓ toBoolAlg b = toBoolAlg (a * b) ∧
      (toBoolAlg a)ᶜ = toBoolAlg (1 - a)) ∧
    Nonempty (AsBoolAlg (AsBoolRing L) ≃o L) ∧
    Nonempty (AsBoolRing (AsBoolAlg A) ≃+* A) := by
  refine ⟨fun a b => ⟨?_, rfl⟩, fun a b => ⟨?_, rfl, rfl, ?_⟩,
    ⟨OrderIso.asBoolAlgAsBoolRing L⟩, ⟨RingEquiv.asBoolRingAsBoolAlg A⟩⟩
  · rw [← toBoolRing_symmDiff, symmDiff_def, sdiff_eq, sdiff_eq, inf_comm b]
  · rw [← ofBoolAlg_mul_ofBoolAlg_eq_left_iff, ofBoolAlg_toBoolAlg, ofBoolAlg_toBoolAlg, eq_comm]
  · rw [BooleanRing.sub_eq_add]
    rfl

/-- The representing map sends a lattice element to its principal open. -/
noncomputable def stoneIso (A : Type*) [BooleanRing A] :
    AsBoolAlg A ≃o Clopens (PrimeSpectrum A) := by
  obtain ⟨cl, _, allCl, _⟩ := exercise23 (BooleanRing.mul_self (α := A))
  let f : AsBoolAlg A → Clopens (PrimeSpectrum A) :=
    fun a => ⟨basicOpen (ofBoolAlg a), cl _⟩
  have inj : Function.Injective (basicOpen (R := A)) :=
    fun _ _ => basicOpen_injOn_isIdempotentElem (BooleanRing.mul_self _) (BooleanRing.mul_self _)
  have bij : Function.Bijective f := by
    constructor
    · intro a b h
      exact ofBoolAlg.injective (inj (SetLike.ext' (congrArg (fun U : Clopens (PrimeSpectrum A) => U.carrier) h)))
    · intro U
      obtain ⟨x, hx⟩ := (allCl _).mp U.2
      exact ⟨toBoolAlg x, Clopens.ext hx.symm⟩
  refine ⟨Equiv.ofBijective f bij, ?_⟩
  intro a b
  change basicOpen (ofBoolAlg a) ≤ basicOpen (ofBoolAlg b) ↔ a ≤ b
  rw [← inf_eq_left, ← basicOpen_mul, inj.eq_iff, ofBoolAlg_mul_ofBoolAlg_eq_left_iff]

theorem exercise25 (L : Type u) [BooleanAlgebra L] :
    ∃ (X : Type u) (_ : TopologicalSpace X), CompactSpace X ∧ T2Space X ∧
      Nonempty (L ≃o Clopens X) := by
  obtain ⟨_, _, _, hc, ht⟩ := exercise23 (BooleanRing.mul_self (α := AsBoolRing L))
  exact ⟨PrimeSpectrum (AsBoolRing L), inferInstance, hc, ht,
    ⟨(OrderIso.asBoolAlgAsBoolRing L).symm.trans (stoneIso _)⟩⟩

end AtiyahMacdonald.Chapter01.Exercises
