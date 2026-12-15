module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.RingTheory.LocalRing.Module

/-! # Chapter 2. Quotients and finite generation -/

public section

open Submodule Polynomial IsLocalRing TensorProduct

namespace AtiyahMacdonald.Chapter02

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- 2.1(i) -/
noncomputable def successiveQuotient (N L : Submodule A M) (h : N ≤ L) :
    ((M ⧸ N) ⧸ L.map N.mkQ) ≃ₗ[A] M ⧸ L :=
  quotientQuotientEquivQuotient N L h

/-- 2.1(ii), writing the sum with the surviving summand first. -/
noncomputable def sumQuotient (L N : Submodule A M) :
    ((L ⊔ N : Submodule A M) ⧸ N.comap (L ⊔ N).subtype) ≃ₗ[A]
      L ⧸ (L.comap L.subtype ⊓ N.comap L.subtype) :=
  (LinearMap.quotientInfEquivSupQuotient L N).symm

/-- 2.3. Pad by a dummy generator to ensure positive rank even for zero. -/
theorem finiteIffQuotient :
    Module.Finite A M ↔ ∃ n : ℕ, 0 < n ∧ ∃ S : Submodule A (Fin n → A),
      Nonempty (((Fin n → A) ⧸ S) ≃ₗ[A] M) := by
  constructor
  · intro h
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' A M
    let p : (Fin (n+1) → A) →ₗ[A] (Fin n → A) :=
      { toFun := fun x i => x i.succ
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have hp : Function.Surjective p := fun x => ⟨Fin.cons 0 x, by ext; simp [p]⟩
    exact ⟨n+1, Nat.succ_pos _, _, ⟨(f.comp p).quotKerEquivOfSurjective (hf.comp hp)⟩⟩
  · rintro ⟨_, _, _, ⟨e⟩⟩
    exact Module.Finite.of_surjective e.toLinearMap e.surjective

variable [Module.Finite A M]

/-- 2.4. The determinant trick. -/
theorem determinantTrick (f : Module.End A M) (I : Ideal A)
    (h : LinearMap.range f ≤ I • (⊤ : Submodule A M)) :
    ∃ p : A[X], p.Monic ∧ (∀ k < p.natDegree, p.coeff k ∈ I) ∧ aeval f p = 0 := by
  obtain ⟨p, hp, _, hc, he⟩ :=
    LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero A f I h
  exact ⟨p, hp, fun k hk => Ideal.pow_le_self (Nat.sub_pos_of_lt hk).ne' (hc k), he⟩

/-- 2.5 -/
theorem annihilatorWitness (I : Ideal A) (h : I • (⊤ : Submodule A M) = ⊤) :
    ∃ x : A, x - 1 ∈ I ∧ ∀ m : M, x • m = 0 := by
  obtain ⟨x, hx, hz⟩ := exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I
    (⊤ : Submodule A M) Module.Finite.fg_top h.ge
  exact ⟨x, hx, fun m => hz m trivial⟩

/-- 2.6 -/
theorem nakayama (I : Ideal A) (hj : I ≤ Ring.jacobson A)
    (h : I • (⊤ : Submodule A M) = ⊤) : (⊤ : Submodule A M) = ⊥ :=
  eq_bot_of_le_smul_of_le_jacobson I _ Module.Finite.fg_top h.ge hj

/-- 2.7 -/
theorem nakayamaSup (I : Ideal A) (N : Submodule A M) (hj : I ≤ Ring.jacobson A)
    (h : I • (⊤ : Submodule A M) ⊔ N = ⊤) : N = ⊤ :=
  top_unique (le_of_le_smul_of_le_jacobson Module.Finite.fg_top hj
    (by rw [sup_comm, h]))

/-- 2.8. Lift a basis of the residue vector space. -/
theorem liftBasis [IsLocalRing A] {n : ℕ} (x : Fin n → M)
    (b : Module.Basis (Fin n) (A ⧸ maximalIdeal A)
      (M ⧸ (maximalIdeal A • (⊤ : Submodule A M))))
    (hx : ∀ i, (maximalIdeal A • (⊤ : Submodule A M)).mkQ (x i) = b i) :
    span A (Set.range x) = ⊤ := by
  rw [← IsLocalRing.map_mkQ_eq_top, Submodule.map_span,
    ← Submodule.restrictScalars_span A (A ⧸ maximalIdeal A) Ideal.Quotient.mk_surjective,
    Submodule.restrictScalars_eq_top_iff, ← Set.range_comp]
  simp only [Function.comp_def, hx, Module.Basis.span_eq]

end AtiyahMacdonald.Chapter02
