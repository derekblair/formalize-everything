module

public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! # Chapter 2. Associativity for a bimodule over unrelated rings -/

@[expose] public section

open TensorProduct

namespace AtiyahMacdonald.Chapter02

variable {A B M N P : Type*} [CommRing A] [CommRing B]
  [AddCommGroup M] [Module A M] [AddCommGroup P] [Module B P]
  [AddCommGroup N] [Module A N] [Module B N] [SMulCommClass A B N] [SMulCommClass B A N]

/-- Hold the last argument fixed. Put the bimodule first so both actions
are supplied by the left-factor instances. -/
noncomputable def insertMiddle (p : P) :
    N ⊗[A] M →ₗ[A] (N ⊗[B] P) ⊗[A] M :=
  TensorProduct.lift ((TensorProduct.mk A (N ⊗[B] P) M).comp
    (show N →ₗ[A] N ⊗[B] P from
      { toFun := fun n => n ⊗ₜ[B] p
        map_add' := fun _ _ => add_tmul ..
        map_smul' := fun _ _ => rfl }))

/-- Exchange the two outside factors. -/
noncomputable def exchange :
    (N ⊗[A] M) ⊗[B] P →ₗ[B] (N ⊗[B] P) ⊗[A] M :=
  TensorProduct.lift
    { toFun := fun t =>
        { toFun := fun p => insertMiddle p t
          map_add' := by
            intro p q
            induction t using TensorProduct.inductionOn with
            | tmul n m =>
              change (n ⊗ₜ[B] (p + q)) ⊗ₜ[A] m = (n ⊗ₜ[B] p) ⊗ₜ[A] m + (n ⊗ₜ[B] q) ⊗ₜ[A] m
              rw [tmul_add, add_tmul]
            | add x y hx hy => rw [map_add, hx, hy, map_add, map_add, add_add_add_comm]
          map_smul' := by
            intro b p
            induction t using TensorProduct.inductionOn with
            | tmul n m =>
              change (n ⊗ₜ[B] (b • p)) ⊗ₜ[A] m = (b • (n ⊗ₜ[B] p)) ⊗ₜ[A] m
              rw [tmul_smul]
            | add x y hx hy => rw [map_add, hx, hy, map_add, smul_add] }
      map_add' := fun x y => LinearMap.ext fun p => map_add (insertMiddle p) x y
      map_smul' := by
        intro b t
        apply LinearMap.ext
        intro p
        change insertMiddle (B := B) p (b • t) = b • insertMiddle (B := B) p t
        induction t using TensorProduct.inductionOn with
        | tmul n m => rfl
        | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add] }

theorem exchangeTwice (t : (N ⊗[A] M) ⊗[B] P) :
    exchange (exchange t) = t := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul x p =>
    induction x using TensorProduct.inductionOn with
    | tmul n m => rfl
    | add x y hx hy => rw [add_tmul, map_add, map_add, hx, hy]

/-- 2.15. Commute M with N before forming the outer product, and commute
it back on the target. No algebra map between A and B is needed. -/
noncomputable def bimoduleAssoc :
    (N ⊗[A] M) ⊗[B] P ≃+ M ⊗[A] (N ⊗[B] P) :=
  (show (N ⊗[A] M) ⊗[B] P ≃+ (N ⊗[B] P) ⊗[A] M from
    { toFun := exchange
      invFun := exchange
      left_inv := exchangeTwice
      right_inv := exchangeTwice
      map_add' := map_add _ }).trans (TensorProduct.comm A _ _).toAddEquiv

theorem bimoduleAssoc_apply (m : M) (n : N) (p : P) :
    bimoduleAssoc ((n ⊗ₜ[A] m) ⊗ₜ[B] p) = m ⊗ₜ[A] (n ⊗ₜ[B] p) := rfl

end AtiyahMacdonald.Chapter02
