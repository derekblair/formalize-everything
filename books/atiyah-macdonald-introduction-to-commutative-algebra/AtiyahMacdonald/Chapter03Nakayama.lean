module

public import AtiyahMacdonald.Chapter03Ideals
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Localization.Finiteness

/-! # A determinant-free proof of 2.5 (Exercise 2) -/

public section

namespace AtiyahMacdonald.Chapter03

variable {A : Type*} [CommRing A] (I : Ideal A) (S : Submonoid A)

theorem exercise02Jacobson (hs : ∀ x : A, x ∈ S ↔ x - 1 ∈ I) :
    I.map (algebraMap A (Localization S)) ≤ Ring.jacobson (Localization S) := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  apply Ring.mem_jacobson_iff.mpr
  intro z
  obtain ⟨⟨x, s⟩, he⟩ := IsLocalization.surj S z
  have ht : a * x + s.val ∈ S := by
    rw [hs, add_sub_assoc]
    exact I.add_mem (I.mul_mem_right _ ha) ((hs _).mp s.property)
  apply isUnit_of_mul_isUnit_left (y := algebraMap A (Localization S) s.val)
  rw [add_mul, one_mul, mul_assoc, he, ← map_mul, ← map_add]
  exact IsLocalization.map_units _ (⟨_, ht⟩ : S)

theorem exercise02 (hs : ∀ x : A, x ∈ S ↔ x - 1 ∈ I)
    (M : Type*) [AddCommGroup M] [Module A M] [Module.Finite A M]
    (h : I • (⊤ : Submodule A M) = ⊤) :
    ∃ a : A, a - 1 ∈ I ∧ ∀ x : M, a • x = 0 := by
  have eq := congrArg (fun N : Submodule A M => N.localized S) h
  simp only [Submodule.localized, Submodule.localized'_smul, Ideal.localized'_eq_map,
    Submodule.localized'_top] at eq
  have sub : Subsingleton (LocalizedModule S M) := by
    by_contra! hn
    apply (Submodule.jacobson_smul_lt_top
      (⊤ : Submodule (Localization S) (LocalizedModule S M))).not_ge
    exact eq.ge.trans (Submodule.smul_le.mpr fun a ha x hx =>
      Submodule.smul_mem_smul ((exercise02Jacobson I S hs) ha) hx)
  obtain ⟨a, ha⟩ := (exercise01 S M).mp sub
  exact ⟨a, (hs _).mp a.property, ha⟩

end AtiyahMacdonald.Chapter03
