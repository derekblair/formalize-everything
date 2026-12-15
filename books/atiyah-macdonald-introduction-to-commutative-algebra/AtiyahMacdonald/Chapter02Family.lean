module

public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.Algebra.Colimit.DirectLimit

/-! # Tensor products of arbitrary families of algebras (Exercise 23) -/

public noncomputable section

namespace AtiyahMacdonald.Chapter02.Exercises.Family

open PiTensorProduct
open scoped Classical TensorProduct

variable {ι R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  {B : ι → Type*} [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]

def assemble [Fintype ι] (g : ∀ i, B i →ₐ[R] S) : (⨂[R] i, B i) →ₐ[R] S :=
  liftAlgHom ((MultilinearMap.mkPiAlgebra R ι S).compLinearMap fun i => (g i).toLinearMap)
    (by simp) (by intro x y; simp [Finset.prod_mul_distrib])

theorem assemble_single [Fintype ι] [DecidableEq ι] (g : ∀ i, B i →ₐ[R] S)
    (i : ι) (x : B i) : assemble g (singleAlgHom i x) = g i x := by
  change lift ((MultilinearMap.mkPiAlgebra R ι S).compLinearMap fun j => (g j).toLinearMap)
    (tprod R (Pi.mulSingle i x)) = _
  rw [lift.tprod]
  change (∏ j, g j (Pi.mulSingle i x j)) = _
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.mulSingle_eq_of_ne h]
  · simp

variable (R B)

abbrev Piece (s : Finset ι) := ⨂[R] i : s, B i

def transition (s t : Finset ι) (h : s ≤ t) : Piece R B s →ₐ[R] Piece R B t :=
  assemble (fun i : s => singleAlgHom (A := fun j : t => B j) ⟨i, h i.property⟩)

theorem transition_single {s t : Finset ι} (h : s ≤ t) (i : s) (x : B i) :
    transition R B s t h (singleAlgHom (A := fun j : s => B j) i x) =
      singleAlgHom (A := fun j : t => B j) ⟨i, h i.property⟩ x :=
  assemble_single _ _ _

instance : DirectedSystem (Piece R B) (fun i j h => transition R B i j h) where
  map_self s x := by
    have e : transition R B s s le_rfl = AlgHom.id _ _ := by
      apply PiTensorProduct.algHom_ext
      intro i
      apply AlgHom.ext
      intro a
      exact transition_single R B le_rfl i a
    exact DFunLike.congr_fun e x
  map_map u t s h k x := by
    have e : (transition R B t u k).comp (transition R B s t h) =
        transition R B s u (h.trans k) := by
      apply PiTensorProduct.algHom_ext
      intro i
      apply AlgHom.ext
      intro a
      simp only [AlgHom.comp_apply, transition_single]
    exact DFunLike.congr_fun e x

abbrev Product := DirectLimit (Piece R B) (transition R B)

def intoProduct (s : Finset ι) : Piece R B s →ₐ[R] Product R B :=
  DirectLimit.Algebra.of _ _ s

def factor (i : ι) : B i →ₐ[R] Product R B :=
  (intoProduct R B {i}).comp
    (singleAlgHom (A := fun j : (↑({i} : Finset ι) : Type _) => B j) ⟨i, by simp⟩)

theorem factor_eq (s : Finset ι) (i : s) (x : B i) :
    factor R B i x = intoProduct R B s (singleAlgHom (A := fun j : s => B j) i x) := by
  have h : ({i.val} : Finset ι) ≤ s := Finset.singleton_subset_iff.mpr i.property
  unfold factor intoProduct
  rw [AlgHom.comp_apply, ← DirectLimit.Algebra.of_f (f := transition R B) h, transition_single]

variable {R B}

theorem exercise23 (g : ∀ i, B i →ₐ[R] S) :
    ∃! φ : Product R B →ₐ[R] S, ∀ i, φ.comp (factor R B i) = g i := by
  let G : ∀ s, Piece R B s →ₐ[R] S := fun s => assemble fun i : s => g i
  have compat (s t : Finset ι) (h : s ≤ t) : (G t).comp (transition R B s t h) = G s := by
    apply PiTensorProduct.algHom_ext
    intro i
    apply AlgHom.ext
    intro x
    simp only [AlgHom.comp_apply, transition_single, G, assemble_single]
  let φ := DirectLimit.Algebra.lift (Piece R B) (transition R B) S G
    fun s t h x => DFunLike.congr_fun (compat s t h) x
  refine ⟨φ, fun i => ?_, fun ψ hψ => ?_⟩
  · apply AlgHom.ext
    intro x
    exact assemble_single (fun j : (↑({i} : Finset ι) : Type _) => g j) ⟨i, by simp⟩ x
  · apply DirectLimit.Algebra.hom_ext
    intro s
    apply PiTensorProduct.algHom_ext
    intro i
    apply AlgHom.ext
    intro x
    change ψ (intoProduct R B s (singleAlgHom _ _)) = G s (singleAlgHom _ _)
    unfold G
    rw [← factor_eq, assemble_single]
    exact DFunLike.congr_fun (hψ i) x

end AtiyahMacdonald.Chapter02.Exercises.Family
