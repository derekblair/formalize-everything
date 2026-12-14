import Humphreys.Ch6.Wedge
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-! # The alternating embedding into tensor powers (Exercise 21.11) -/
noncomputable section
namespace HumphreysCh6
open exteriorPower Module
open scoped TensorProduct
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {k : ℕ}
local notation "T" => ⨂[K] (_ : Fin k), V

def altEmbed : (⋀[K]^k V) →ₗ[K] T :=
  alternatingMapLinearEquiv (MultilinearMap.alternatization (PiTensorProduct.tprod K))

theorem exercise_21_11_expansion (v : Fin k → V) :
    altEmbed (ιMulti K k v) =
      ∑ σ : Equiv.Perm (Fin k), σ.sign • (PiTensorProduct.tprod K (v ∘ σ) : T) := by
  rw [altEmbed,alternatingMapLinearEquiv_apply_ιMulti,MultilinearMap.alternatization_apply]
  rfl

theorem exercise_21_11_embedding [CharZero K] :
    Function.Injective (altEmbed (K := K) (V := V) (k := k)) := by
  let p : T →ₗ[K] ⋀[K]^k V := PiTensorProduct.lift (ιMulti K k).toMultilinearMap
  have he : p.comp altEmbed = k.factorial • (LinearMap.id : End K (⋀[K]^k V)) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext; intro v
    have hh := LinearMap.compMultilinearMap_alternatization p
      (PiTensorProduct.tprod K : (Fin k → V) →ₘₗ[K] T)
    have hp : p.compMultilinearMap (PiTensorProduct.tprod K) =
        (ιMulti K k (M := V)).toMultilinearMap := by ext; simp [p]
    rw [hp, AlternatingMap.coe_alternatization,Fintype.card_fin] at hh
    simpa [altEmbed] using DFunLike.congr_fun hh.symm v
  intro a b h
  have h' : (p.comp altEmbed) a = (p.comp altEmbed) b := congrArg p h
  rw [he,LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.id_apply,LinearMap.id_apply,
    ← Nat.cast_smul_eq_nsmul K,← Nat.cast_smul_eq_nsmul K] at h'
  exact smul_right_injective _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) h'

def tensorDerivation (f : End K V) : End K T :=
  ∑ i : Fin k, PiTensorProduct.map (Function.update (fun _ : Fin k => LinearMap.id) i f)

theorem derive_pure (f : End K V) (v : Fin k → V) :
    tensorDerivation f (PiTensorProduct.tprod K v : T) =
    ∑ i, (PiTensorProduct.tprod K (Function.update v i (f (v i))) : T) := by
  rw [tensorDerivation,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [PiTensorProduct.map_tprod]
  congr 1
  funext j
  by_cases h : j = i
  · subst j; simp
  simp [h]

theorem exercise_21_11_stable (f : End K V) (u : ⋀[K]^k V) :
    tensorDerivation f (altEmbed u) = altEmbed (lieMap k f u) := by
  have hu : u ∈ Submodule.span K (Set.range (ιMulti K k (M := V))) := by
    rw [ιMulti_span]; trivial
  induction hu using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ ha hb => simp only [map_add,ha,hb]
  | smul _ _ _ ha => simp only [map_smul,ha]
  | mem x hx =>
    obtain ⟨v,rfl⟩ := hx
    rw [exercise_21_11_expansion,lieMap_apply_ιMulti,map_sum,map_sum]
    simp only [exercise_21_11_expansion]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i (σ : Equiv.Perm (Fin k)) => σ.sign •
        (PiTensorProduct.tprod K (Function.update v i (f (v i)) ∘ σ) : T))]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [Units.smul_def,map_smul,derive_pure,← Int.cast_smul_eq_zsmul K, Finset.smul_sum]
    apply Fintype.sum_equiv σ
    intro i
    rw [Function.update_comp_eq_of_injective v σ.injective]; rfl

end HumphreysCh6
