module

public import AtiyahMacdonald.Chapter02
public import AtiyahMacdonald.Chapter02Flat
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.Algebra.Polynomial.Module.TensorProduct
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Finiteness.Finsupp

/-! # Chapter 2. Exercises on modules -/

public section

open TensorProduct Polynomial LinearMap Function IsLocalRing

namespace AtiyahMacdonald.Chapter02.Exercises

variable {A B M N P : Type*} [CommRing A] [CommRing B] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]

/-- Inline 2.2. The image of L in M/N identifies with (N+L)/N. -/
theorem annihilators (N L : Submodule A M) :
    (N ⊔ L).annihilator = N.annihilator ⊓ L.annihilator ∧
    N.colon (L : Set M) = (L.map N.mkQ).annihilator :=
  ⟨Submodule.annihilator_sup N L, Submodule.annihilator_map_mkQ_eq_colon.symm⟩

theorem exercise01 {m n : ℕ} (h : m.Coprime n) :
    Subsingleton (ZMod m ⊗[ℤ] ZMod n) := by
  obtain ⟨a, b, e⟩ := h.isCoprime
  rw [subsingleton_iff_forall_eq 0]
  intro t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [hx, hy, add_zero]
  | tmul x y =>
    have hm : (m : ℤ) • (x ⊗ₜ[ℤ] y) = 0 := by
      rw [smul_tmul', zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, zero_tmul]
    have hn : (n : ℤ) • (x ⊗ₜ[ℤ] y) = 0 := by
      rw [← tmul_smul, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, tmul_zero]
    calc
      _ = (a * m + b * n) • (x ⊗ₜ[ℤ] y) := by rw [e, one_smul]
      _ = 0 := by rw [add_smul, mul_smul, mul_smul, hm, hn, smul_zero, smul_zero, add_zero]

noncomputable def exercise02 (I : Ideal A) :
    ((A ⧸ I) ⊗[A] M) ≃ₗ[A] M ⧸ (I • (⊤ : Submodule A M)) :=
  quotTensorEquivQuotSMul M I

theorem exercise03 [IsLocalRing A] [Module.Finite A M] [Module.Finite A N]
    (h : Subsingleton (M ⊗[A] N)) : Subsingleton M ∨ Subsingleton N := by
  rw [← IsLocalRing.subsingleton_tensorProduct (R := A) (M := M),
    ← IsLocalRing.subsingleton_tensorProduct (R := A) (M := N)]
  by_contra! hn
  obtain ⟨hM, hN⟩ := hn
  let K := ResidueField A
  obtain ⟨x, hx⟩ := exists_ne (0 : K ⊗[A] N)
  have := nontrivial_of_linearMap_injective_of_flat_left K (K ⊗[A] M) (K ⊗[A] N)
    (LinearMap.toSpanSingleton K _ x) (fun a b hab => smul_left_injective K hx hab)
  have nt := (AlgebraTensorModule.distribBaseChange A K M N).symm.injective.nontrivial
  apply not_nontrivial_iff_subsingleton.mpr _ nt
  rw [subsingleton_iff_forall_eq 0]
  intro t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [hx, hy, add_zero]
  | tmul x y => rw [h.elim y 0, tmul_zero]

theorem exercise04 {ι : Type*} (V : ι → Type*) [∀ i, AddCommGroup (V i)]
    [∀ i, Module A (V i)] :
    Module.Flat A (DirectSum ι V) ↔ ∀ i, Module.Flat A (V i) :=
  Module.Flat.directSum_iff

theorem exercise05 : Module.Flat A A[X] := inferInstance

noncomputable def exercise06 : PolynomialModule A M ≃ₗ[A[X]] A[X] ⊗[A] M :=
  (PolynomialModule.polynomialTensorProductLEquivPolynomialModule A M).symm

theorem exercise07 (I : Ideal A) :
    (I.IsPrime → (I.map C).IsPrime) ∧ (I.IsMaximal → ¬(I.map C).IsMaximal) := by
  refine ⟨(Ideal.isPrime_map_C_iff_isPrime I).mpr, fun hi hm => ?_⟩
  let J := I.comap (constantCoeff : A[X] →+* A)
  have hX : X ∈ J := by simp [J]
  have lt : I.map C < J := by
    refine lt_of_le_not_ge (fun f hf => ?_) (fun h => ?_)
    · exact (Ideal.mem_map_C_iff.mp hf) 0
    · exact hi.ne_top ((Ideal.eq_top_iff_one _).mpr (by
        simpa using (Ideal.mem_map_C_iff.mp (h hX)) 1))
  have eq := (Ideal.isMaximal_def.mp hm).2 J lt
  exact hi.ne_top ((Ideal.eq_top_iff_one _).mpr (by
    have one : (1 : A[X]) ∈ J := by rw [eq]; trivial
    simpa [J] using one))

theorem exercise08a [Module.Flat A M] [Module.Flat A N] : Module.Flat A (M ⊗[A] N) :=
  inferInstance

theorem exercise08b [Algebra A B] [Module B N] [IsScalarTower A B N]
    [Module.Flat A B] [Module.Flat B N] : Module.Flat A N := Module.Flat.trans A B N

theorem exercise09 [Module.Finite A M] [Module.Finite A P]
    (f : M →ₗ[A] N) (g : N →ₗ[A] P) (_ : Injective f) (h : Exact f g) (s : Surjective g) :
    Module.Finite A N := Module.Finite.of_exact h s

theorem exercise10 [Module.Finite A N] (I : Ideal A) (hi : I ≤ Ring.jacobson A)
    (u : M →ₗ[A] N)
    (h : Surjective ((I • (⊤ : Submodule A N)).mkQ.comp u)) : Surjective u :=
  u.surjective_of_surjective_comp_mkQ I hi h

theorem exercise11 [Nontrivial A] (m n : ℕ) :
    (∀ _ : (Fin m → A) ≃ₗ[A] (Fin n → A), m = n) ∧
    (∀ f : (Fin m → A) →ₗ[A] (Fin n → A), Surjective f → n ≤ m) ∧
    (∀ f : (Fin m → A) →ₗ[A] (Fin n → A), Injective f → m ≤ n) :=
  ⟨eq_of_fin_equiv A, le_of_fin_surjective A, le_of_fin_injective A⟩

theorem exercise12 [Module.Finite A M] {n : ℕ} (f : M →ₗ[A] (Fin n → A)) (s : Surjective f) :
    (ker f).FG := Module.FinitePresentation.fg_ker f s

theorem exercise13 [Algebra A B] [Module B N] [IsScalarTower A B N] :
    let g := TensorProduct.mk A B N 1
    Injective g ∧ ∃ L : Submodule A (B ⊗[A] N), IsCompl (range g) L := by
  let g := TensorProduct.mk A B N 1
  let p := (LinearMap.liftBaseChange B (LinearMap.id : N →ₗ[A] N)).restrictScalars A
  have e : LeftInverse p g := fun x => by simp [p, g]
  refine ⟨e.injective, _, LinearMap.isCompl_of_proj (f := g.rangeRestrict.comp p) ?_⟩
  rintro ⟨_, x, rfl⟩
  exact Subtype.ext (congrArg g (e x))

end AtiyahMacdonald.Chapter02.Exercises
