module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.Algebra.Colimit.TensorProduct

/-! # Chapter 2. Universal properties and tensor identities -/

public section

open TensorProduct

namespace AtiyahMacdonald.Chapter02

universe u

variable {A : Type u} [CommRing A]
  {M N P T U : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  [AddCommGroup P] [Module A P] [AddCommGroup T] [Module A T] [AddCommGroup U] [Module A U]

/-- The comparison maps between representing objects are inverse on generators. -/
theorem comparePairs {ι : Type*} (x : ι → T) (y : ι → U)
    (xy : ∃! f : T →ₗ[A] U, ∀ i, f (x i) = y i)
    (yx : ∃! f : U →ₗ[A] T, ∀ i, f (y i) = x i)
    (xx : ∃! f : T →ₗ[A] T, ∀ i, f (x i) = x i)
    (yy : ∃! f : U →ₗ[A] U, ∀ i, f (y i) = y i) :
    ∃! e : T ≃ₗ[A] U, ∀ i, e (x i) = y i := by
  obtain ⟨f, hf, uniq⟩ := xy
  obtain ⟨g, hg, _⟩ := yx
  have l := xx.unique (y₁ := g.comp f) (y₂ := LinearMap.id)
    (fun i => by rw [LinearMap.comp_apply, hf, hg]) (fun _ => rfl)
  have r := yy.unique (y₁ := f.comp g) (y₂ := LinearMap.id)
    (fun i => by rw [LinearMap.comp_apply, hg, hf]) (fun _ => rfl)
  exact ⟨LinearEquiv.ofLinearMap f g r l, hf,
    fun e he => LinearEquiv.toLinearMap_injective (uniq e.toLinearMap he)⟩

/-- 2.12. Factorization through the canonical bilinear map. -/
theorem tensorLift (f : M →ₗ[A] N →ₗ[A] P) :
    ∃! h : M ⊗[A] N →ₗ[A] P, ∀ x y, h (x ⊗ₜ[A] y) = f x y :=
  ⟨lift f, fun _ _ => rfl, fun _ e => TensorProduct.ext' e⟩

def RepresentsTwo (g : M →ₗ[A] N →ₗ[A] T) : Prop :=
  ∀ (X : Type u) [AddCommGroup X] [Module A X] (f : M →ₗ[A] N →ₗ[A] X),
    ∃! h : T →ₗ[A] X, ∀ p : M × N, h (g p.1 p.2) = f p.1 p.2

theorem tensorRepresents : RepresentsTwo (TensorProduct.mk A M N) := by
  intro X _ _ f
  obtain ⟨h, hh, hu⟩ := tensorLift f
  exact ⟨h, fun p => hh p.1 p.2, fun k e => hu k (fun x y => e (x,y))⟩

theorem tensorUnique (g : M →ₗ[A] N →ₗ[A] T) (k : M →ₗ[A] N →ₗ[A] U)
    (hg : RepresentsTwo g) (hk : RepresentsTwo k) :
    ∃! e : T ≃ₗ[A] U, ∀ p : M × N, e (g p.1 p.2) = k p.1 p.2 :=
  comparePairs (fun p : M × N => g p.1 p.2) (fun p => k p.1 p.2)
    (hg U k) (hk T g) (hg T g) (hk U k)

section Many

variable {ι : Type u} {V : ι → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)]

def RepresentsMany (g : MultilinearMap A V T) : Prop :=
  ∀ (X : Type u) [AddCommGroup X] [Module A X] (f : MultilinearMap A V X),
    ∃! h : T →ₗ[A] X, ∀ p, h (g p) = f p

/-- 2.12*. The codomain of f is the test module X. -/
theorem manyLift : RepresentsMany (PiTensorProduct.tprod A (s := V)) := by
  intro X _ _ f
  refine ⟨PiTensorProduct.lift f, PiTensorProduct.lift.tprod, fun k e =>
    PiTensorProduct.ext (MultilinearMap.ext fun p => ?_)⟩
  exact (e p).trans (PiTensorProduct.lift.tprod p).symm

theorem manyUnique (g : MultilinearMap A V T) (k : MultilinearMap A V U)
    (hg : RepresentsMany g) (hk : RepresentsMany k) :
    ∃! e : T ≃ₗ[A] U, ∀ p, e (g p) = k p :=
  comparePairs g k (hg U k) (hk T g) (hg T g) (hk U k)

end Many

/-- First localize a finite tensor relation to the left factor. -/
theorem finiteLeft {ι : Type*} [Fintype ι] (x : ι → M) (y : ι → N)
    (h : ∑ i, x i ⊗ₜ[A] y i = 0) :
    ∃ L : Submodule A M, L.FG ∧ ∃ hx : ∀ i, x i ∈ L,
      ∑ i, (⟨x i, hx i⟩ : L) ⊗ₜ[A] y i = 0 := by
  let S := Submodule.span A (Set.range x)
  have hs : S.FG := Submodule.fg_span (Set.finite_range x)
  let z : ι → S := fun i => ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩
  have e : S.subtype.rTensor N (∑ i, z i ⊗ₜ[A] y i) = S.subtype.rTensor N 0 := by
    simpa only [map_sum, LinearMap.rTensor_tmul, map_zero] using
      (show ∑ i, S.subtype (z i) ⊗ₜ[A] y i = 0 from h)
  obtain ⟨L, hl, le, eq⟩ := hs.exists_rTensor_fg_inclusion_eq e
  refine ⟨L, hl, fun i => le (z i).property, ?_⟩
  rw [map_sum, map_zero] at eq
  exact eq

theorem flipRelation {ι : Type*} [Fintype ι] (x : ι → M) (y : ι → N)
    (h : ∑ i, x i ⊗ₜ[A] y i = 0) : ∑ i, y i ⊗ₜ[A] x i = 0 := by
  simpa using congrArg (TensorProduct.comm A M N) h

/-- 2.13. Keep the original summands, including their membership proofs. -/
theorem finiteRelation {ι : Type*} [Fintype ι] (x : ι → M) (y : ι → N)
    (h : ∑ i, x i ⊗ₜ[A] y i = 0) :
    ∃ (L : Submodule A M) (K : Submodule A N), L.FG ∧ K.FG ∧
      ∃ (hx : ∀ i, x i ∈ L) (hy : ∀ i, y i ∈ K),
        ∑ i, (⟨x i, hx i⟩ : L) ⊗ₜ[A] (⟨y i, hy i⟩ : K) = 0 := by
  obtain ⟨L, hl, hx, e⟩ := finiteLeft x y h
  let z : ι → L := fun i => ⟨x i, hx i⟩
  obtain ⟨K, hk, hy, d⟩ := finiteLeft y z (flipRelation z y e)
  exact ⟨L, K, hl, hk, hx, hy, flipRelation (fun i => (⟨y i, hy i⟩ : K)) z d⟩

/-- 2.14(i) -/
theorem swapUnique : ∃! e : M ⊗[A] N ≃ₗ[A] N ⊗[A] M, ∀ x y, e (x ⊗ₜ y) = y ⊗ₜ x :=
  ⟨TensorProduct.comm A M N, fun _ _ => rfl,
    fun _ h => LinearEquiv.toLinearMap_injective (TensorProduct.ext' h)⟩

/-- 2.14(ii), first arrow. -/
theorem assocUnique : ∃! e : (M ⊗[A] N) ⊗[A] P ≃ₗ[A] M ⊗[A] (N ⊗[A] P),
    ∀ x y z, e ((x ⊗ₜ y) ⊗ₜ z) = x ⊗ₜ (y ⊗ₜ z) :=
  ⟨TensorProduct.assoc A M N P, fun _ _ _ => rfl,
    fun _ h => LinearEquiv.toLinearMap_injective (TensorProduct.ext_threefold h)⟩

/-- The three-variable universal property in curried notation. -/
def RepresentsThree (g : M →ₗ[A] N →ₗ[A] P →ₗ[A] T) : Prop :=
  ∀ (X : Type u) [AddCommGroup X] [Module A X] (f : M →ₗ[A] N →ₗ[A] P →ₗ[A] X),
    ∃! h : T →ₗ[A] X, ∀ p : M × N × P, h (g p.1 p.2.1 p.2.2) = f p.1 p.2.1 p.2.2

/-- 2.14(ii), second arrow to any ternary tensor product. -/
theorem tripleUnique (g : M →ₗ[A] N →ₗ[A] P →ₗ[A] T) (hg : RepresentsThree g) :
    ∃! e : M ⊗[A] (N ⊗[A] P) ≃ₗ[A] T, ∀ p : M × N × P,
      e (p.1 ⊗ₜ (p.2.1 ⊗ₜ p.2.2)) = g p.1 p.2.1 p.2.2 := by
  let k := TensorProduct.curry (TensorProduct.curry
    (TensorProduct.assoc A M N P).toLinearMap)
  have hk : RepresentsThree k := by
    intro X _ _ f
    refine ⟨(lift (lift f)).comp (TensorProduct.assoc A M N P).symm.toLinearMap,
      fun _ => rfl, fun h e => TensorProduct.ext_threefold' fun x y z => ?_⟩
    exact e (x,y,z)
  exact comparePairs (fun p : M × N × P => k p.1 p.2.1 p.2.2)
    (fun p => g p.1 p.2.1 p.2.2) (hk T g) (hg _ k) (hk _ k) (hg T g)

/-- 2.14(iii) -/
theorem distributeUnique : ∃! e : (M × N) ⊗[A] P ≃ₗ[A] (M ⊗[A] P) × (N ⊗[A] P),
    ∀ x y z, e ((x,y) ⊗ₜ z) = (x ⊗ₜ z, y ⊗ₜ z) :=
  ⟨prodLeft A A M N P, fun _ _ _ => rfl,
    fun _ h => LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun p => h p.1 p.2)⟩

/-- 2.14(iv) -/
theorem unitUnique : ∃! e : A ⊗[A] M ≃ₗ[A] M, ∀ a x, e (a ⊗ₜ x) = a • x :=
  ⟨TensorProduct.lid A M, fun _ _ => rfl,
    fun _ h => LinearEquiv.toLinearMap_injective (TensorProduct.ext' h)⟩

end AtiyahMacdonald.Chapter02
