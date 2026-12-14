/-
Copyright (c) 2026 Formalize Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Lie.AdjointAction.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Strongly ad-nilpotent elements and epimorphisms

Humphreys §16.1 (p. 82) defines `N(L)` using actual nonzero eigenvalues.
If every adjoint map has only zero eigenvalues, even the zero vector is excluded. The image formula for
a surjection holds unconditionally after adjoining zero to both sets, and holds literally
when the codomain has an adjoint map with a nonzero eigenvalue.
-/

open LieAlgebra

namespace HumphreysCh4

variable {F : Type*} [Field F]

/-- Membership in a generalized eigenspace of nonzero weight. This includes zero even when
no adjoint map has a nonzero eigenvalue. See `stronglyAdNilpotentSet_eq_insert_zero`. -/
def IsStronglyAdNilpotent (F : Type*) [Field F] {L : Type*} [LieRing L] [LieAlgebra F L]
    (x : L) : Prop :=
  ∃ (y : L) (a : F), a ≠ 0 ∧ x ∈ (ad F _ y).maxGenEigenspace a

/-- The set `N(L) ∪ {0}` used for the generators of the elementary automorphism group. -/
def stronglyAdNilpotentSet (F L : Type*) [Field F] [LieRing L] [LieAlgebra F L] : Set L :=
  {x : L | IsStronglyAdNilpotent F x}

/-- Zero belongs to the zero-adjoined set since it lies in `L_1(ad 0)`. -/
lemma isStronglyAdNilpotent_zero {L : Type*} [LieRing L] [LieAlgebra F L] :
    IsStronglyAdNilpotent F (0 : L) :=
  ⟨0, 1, one_ne_zero, Submodule.zero_mem _⟩

/-- `N(L) ∪ {0}` is stable under scalar multiplication. -/
lemma isStronglyAdNilpotent_smul {L : Type*} [LieRing L] [LieAlgebra F L]
    {x : L} (c : F) (hx : IsStronglyAdNilpotent F x) :
    IsStronglyAdNilpotent F (c • x) := by
  rcases hx with ⟨y, a, ha, hxa⟩
  exact ⟨y, a, ha, Submodule.smul_mem _ c hxa⟩

/-- `N(L) ∪ {0}` is stable under negation. -/
lemma isStronglyAdNilpotent_neg {L : Type*} [LieRing L] [LieAlgebra F L]
    {x : L} (hx : IsStronglyAdNilpotent F x) :
    IsStronglyAdNilpotent F (-x) := by
  simpa using isStronglyAdNilpotent_smul (-1 : F) hx

/-- Any Lie algebra homomorphism maps `L_a(ad y)` into `L'_a(ad (φ y))`. -/
lemma map_adGenEigenspace_le {L L' : Type*} [LieRing L] [LieAlgebra F L]
    [LieRing L'] [LieAlgebra F L'] (φ : L →ₗ⁅F⁆ L') (y : L) (a : F) :
    ((ad F _ y).maxGenEigenspace a).map φ.toLinearMap ≤ (ad F _ (φ y)).maxGenEigenspace a := by
  rintro _ ⟨z, hz, rfl⟩
  rw [SetLike.mem_coe, Module.End.mem_maxGenEigenspace] at hz
  rw [Module.End.mem_maxGenEigenspace]
  rcases hz with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hpow : ∀ m (u : L),
      ((ad F L' (φ y) - a • (1 : Module.End F L')) ^ m) (φ u) =
        φ (((ad F L y - a • (1 : Module.End F L)) ^ m) u) := by
    intro m
    induction m with
    | zero => intro u; rfl
    | succ m ih =>
      intro u
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih u]
      simp [LieHom.map_lie]
  have hz' := hpow k z
  rw [hk, map_zero] at hz'
  exact hz'

/-- An automorphism preserves `N(L) ∪ {0}`. -/
lemma isStronglyAdNilpotent_map_equiv {L L' : Type*} [LieRing L] [LieAlgebra F L]
    [LieRing L'] [LieAlgebra F L'] (φ : L ≃ₗ⁅F⁆ L') {x : L}
    (hx : IsStronglyAdNilpotent F x) : IsStronglyAdNilpotent F (φ x) := by
  rcases hx with ⟨y, a, ha, hxa⟩
  exact ⟨φ y, a, ha, map_adGenEigenspace_le φ.toLieHom y a ⟨x, hxa, rfl⟩⟩

/-- For a surjective Lie homomorphism `φ : L → L'` between finite-dimensional Lie algebras over an
algebraically closed field, `φ(L_a(ad y)) = L'_a(ad (φ y))` (Humphreys §16.1, p. 82). -/
theorem map_adGenEigenspace_of_surjective [IsAlgClosed F]
    {L L' : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    [LieRing L'] [LieAlgebra F L'] [FiniteDimensional F L']
    {φ : L →ₗ⁅F⁆ L'} (hφ : Function.Surjective φ) (y : L) (a : F) :
    ((ad F _ y).maxGenEigenspace a).map φ.toLinearMap = (ad F _ (φ y)).maxGenEigenspace a := by
  classical
  refine le_antisymm (map_adGenEigenspace_le φ y a) fun z hz => ?_
  obtain ⟨u, rfl⟩ := hφ z
  have htop : (⨆ c : F, (ad F _ y).maxGenEigenspace c) = ⊤ :=
    Module.End.iSup_maxGenEigenspace_eq_top (ad F L y)
  have hu : u ∈ (ad F _ y).maxGenEigenspace a ⊔
      ⨆ c, ⨆ (_ : c ≠ a), (ad F _ y).maxGenEigenspace c := by
    rw [← iSup_split_single (fun c => (ad F _ y).maxGenEigenspace c) a, htop]
    exact Submodule.mem_top
  obtain ⟨u1, hu1, u2, hu2, rfl⟩ := Submodule.mem_sup.mp hu
  have h2' : φ u2 ∈ ⨆ c, ⨆ (_ : c ≠ a), (ad F _ (φ y)).maxGenEigenspace c := by
    have hle : (⨆ c, ⨆ (_ : c ≠ a), (ad F _ y).maxGenEigenspace c).map φ.toLinearMap ≤
        ⨆ c, ⨆ (_ : c ≠ a), (ad F _ (φ y)).maxGenEigenspace c := by
      simp only [Submodule.map_iSup]
      exact iSup_mono fun c => iSup_mono fun _ => map_adGenEigenspace_le φ y c
    exact hle ⟨u2, hu2, rfl⟩
  have h2a : φ u2 ∈ (ad F _ (φ y)).maxGenEigenspace a := by
    have h1 := map_adGenEigenspace_le φ y a ⟨u1, hu1, rfl⟩
    have h3 := sub_mem hz h1
    simpa only [map_add, LieHom.coe_toLinearMap, add_sub_cancel_left] using h3
  have hind := (ad F L' (φ y)).independent_maxGenEigenspace
  have h0 : φ u2 = 0 :=
    (Submodule.mem_bot F).mp ((hind a).le_bot (Submodule.mem_inf.mpr ⟨h2a, h2'⟩))
  exact ⟨u1, hu1, by simp [h0]⟩

/-- A surjective Lie homomorphism maps `N(L) ∪ {0}` onto `N(L') ∪ {0}`. -/
theorem map_stronglyAdNilpotentSet_of_surjective [IsAlgClosed F]
    {L L' : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    [LieRing L'] [LieAlgebra F L'] [FiniteDimensional F L']
    {φ : L →ₗ⁅F⁆ L'} (hφ : Function.Surjective φ) :
    φ '' stronglyAdNilpotentSet F L = stronglyAdNilpotentSet F L' := by
  ext x'
  constructor
  · rintro ⟨x, ⟨y, a, ha, hxa⟩, rfl⟩
    exact ⟨φ y, a, ha, map_adGenEigenspace_le φ y a ⟨x, hxa, rfl⟩⟩
  · rintro ⟨y', a, ha, hx'⟩
    obtain ⟨y, rfl⟩ := hφ y'
    rw [← map_adGenEigenspace_of_surjective hφ y a] at hx'
    rcases hx' with ⟨x, hxa, rfl⟩
    exact ⟨x, ⟨y, a, ha, hxa⟩, rfl⟩

/-- The set `N(L)` of §16.1, using the printed requirement that `a` be an eigenvalue of
`ad y`. This set can be empty (for example, when `L` is nilpotent). -/
def stronglyAdNilpotentEigenvalueSet (F L : Type*) [Field F] [LieRing L] [LieAlgebra F L] :
    Set L :=
  {x | ∃ (y : L) (a : F), a ≠ 0 ∧ (ad F L y).HasEigenvalue a ∧ x ∈ (ad F L y).maxGenEigenspace a}

private theorem hasEigenvalue_of_mem_adGenEigenspace {L : Type*} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] {y x : L} {a : F} (hx : x ∈ (ad F _ y).maxGenEigenspace a)
    (hne : x ≠ 0) : (ad F L y).HasEigenvalue a := by
  have h : (ad F L y).maxGenEigenspace a ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨x, hx, hne⟩
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank] at h
  exact Module.End.hasEigenvalue_of_hasGenEigenvalue h

theorem stronglyAdNilpotentSet_eq_insert_zero (L : Type*) [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] :
    stronglyAdNilpotentSet F L = insert 0 (stronglyAdNilpotentEigenvalueSet F L) := by
  ext x
  constructor
  · rintro ⟨y, a, ha, hx⟩
    by_cases h : x = 0
    · exact Or.inl h
    · exact Or.inr ⟨y, a, ha, hasEigenvalue_of_mem_adGenEigenspace hx h, hx⟩
  · rintro (rfl | ⟨y, a, ha, _, hx⟩)
    · exact isStronglyAdNilpotent_zero
    · exact ⟨y, a, ha, hx⟩

/-- The printed image formula of §16.1 holds if some adjoint map on the codomain has a
nonzero eigenvalue. In that case the printed sets on both sides already contain zero. -/
theorem map_stronglyAdNilpotentEigenvalueSet_of_surjective [IsAlgClosed F]
    {L L' : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    [LieRing L'] [LieAlgebra F L'] [FiniteDimensional F L']
    {φ : L →ₗ⁅F⁆ L'} (hφ : Function.Surjective φ)
    (h : ∃ (y : L') (a : F), a ≠ 0 ∧ (ad F L' y).HasEigenvalue a) :
    φ '' stronglyAdNilpotentEigenvalueSet F L = stronglyAdNilpotentEigenvalueSet F L' := by
  obtain ⟨y', a, ha, he⟩ := h
  obtain ⟨y, rfl⟩ := hφ y'
  have hzero' : (0 : L') ∈ stronglyAdNilpotentEigenvalueSet F L' :=
    ⟨φ y, a, ha, he, Submodule.zero_mem _⟩
  obtain ⟨v', hv', hv'0⟩ := he.exists_hasUnifEigenvector
  have hv'gen : v' ∈ (ad F _ (φ y)).maxGenEigenspace a := Module.End.eigenspace_le_maxGenEigenspace hv'
  rw [← map_adGenEigenspace_of_surjective hφ] at hv'gen
  obtain ⟨v, hv, rfl⟩ := hv'gen
  have hv0 : v ≠ 0 := fun e => hv'0 (e ▸ map_zero φ)
  have hzero : (0 : L) ∈ stronglyAdNilpotentEigenvalueSet F L :=
    ⟨y, a, ha, hasEigenvalue_of_mem_adGenEigenspace hv hv0, Submodule.zero_mem _⟩
  simpa only [stronglyAdNilpotentSet_eq_insert_zero, Set.insert_eq_of_mem hzero,
    Set.insert_eq_of_mem hzero'] using map_stronglyAdNilpotentSet_of_surjective hφ

section MatrixExample

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- The epimorphism from the matrix Lie algebra `gl₂(F)` to the zero Lie algebra
disproves the unguarded image formula on p. 82. -/
theorem stronglyAdNilpotentEigenvalueSet_image_counterexample (F : Type*) [Field F] :
    let L := Matrix (Fin 2) (Fin 2) F
    let K := (⊥ : LieSubalgebra F L)
    let φ : L →ₗ⁅F⁆ K := 0
    Function.Surjective φ ∧
      φ '' stronglyAdNilpotentEigenvalueSet F L ≠ stronglyAdNilpotentEigenvalueSet F K := by
  let L := Matrix (Fin 2) (Fin 2) F
  let K := (⊥ : LieSubalgebra F L)
  let φ : L →ₗ⁅F⁆ K := 0
  have hK (z : K) : z = 0 := Subtype.ext ((LieSubalgebra.mem_bot _).mp z.2)
  refine ⟨fun z => ⟨0, (hK z).symm⟩, ?_⟩
  let x : L := Matrix.single 0 1 1
  let y : L := Matrix.single 0 0 1
  have hx : x ≠ 0 := by
    intro h
    have hxy := congrArg (fun m : L => m 0 1) h
    simp [x, L] at hxy
  have he : (ad F L y).HasEigenvalue 1 :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr (by
      change y * x - x * y = (1 : F) • x
      dsimp [x, y, L]
      simp), hx⟩
  have hzero : (0 : L) ∈ stronglyAdNilpotentEigenvalueSet F L :=
    ⟨y, 1, one_ne_zero, he, Submodule.zero_mem _⟩
  intro eq
  have him : (0 : K) ∈ φ '' stronglyAdNilpotentEigenvalueSet F L := ⟨0, hzero, rfl⟩
  rw [eq] at him
  obtain ⟨w, a, _, ha, _⟩ := him
  obtain ⟨v, hv⟩ := ha.exists_hasUnifEigenvector
  exact hv.2 (hK v)

end MatrixExample

end HumphreysCh4
