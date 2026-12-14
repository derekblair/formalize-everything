import Humphreys.Ch5.Enveloping17
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Symmetrization.Basic

/-! # Humphreys §§17.3–4. Homogeneous tensors and filtration complements -/
noncomputable section
namespace HumphreysCh5
open TauCeti.UniversalEnvelopingAlgebra TauCeti.SymmetricAlgebra
open TauCeti.Algebra.wordFiltration
attribute [local instance 100] LieRing.ofAssociativeRing
variable (F : Type) (L : Type*) [Field F] [LieRing L] [LieAlgebra F L]
local notation "U" => UniversalEnvelopingAlgebra F L
local notation "T" => TensorAlgebra F L
local notation "S" => SymmetricAlgebra F L

def words (n : ℕ) : Submodule F T :=
  Submodule.span F {t | ∃ l : List L, l.length = n ∧ t = (l.map (TensorAlgebra.ι F)).prod}

def toU : T →ₐ[F] U := TensorAlgebra.lift F (UniversalEnvelopingAlgebra.ι F).toLinearMap
def toS : T →ₐ[F] S := TensorAlgebra.lift F (SymmetricAlgebra.ι F L)

private theorem symbol_word (n : ℕ) (t : T) (ht : t ∈ words F L n) :
    ∃ p : homogeneousSubmodule F L n, ∃ u : pbwFiltration F L n,
      p.val = toS F L t ∧ u.val = toU F L t ∧
      pbwHomogeneousComponentMap F L n p = (Submodule.Quotient.mk u : PBWGradedPiece F L n) := by
  induction ht using Submodule.span_induction with
  | mem t h =>
    obtain ⟨l, rfl, rfl⟩ := h
    refine ⟨⟨_, prod_map_ι_mem_homogeneousSubmodule F L l⟩,
      ⟨_, prod_map_ι_mem_pbwFiltration F L (l := l) le_rfl⟩, ?_, ?_,
      pbwHomogeneousComponentMap_prod_map_ι_of_length_eq F L l rfl⟩ <;>
      simp [toS, toU, map_list_prod, List.map_map, Function.comp_def]
    rfl
  | zero => exact ⟨0, 0, (map_zero _).symm, (map_zero _).symm, by rw [map_zero]; rfl⟩
  | add a b _ _ ha hb =>
    obtain ⟨p,u,hp,hu,h⟩ := ha
    obtain ⟨q,v,hq,hv,k⟩ := hb
    exact ⟨p+q,u+v,by simp [hp,hq],by simp [hu,hv],by rw [map_add,h,k]; rfl⟩
  | smul c a _ ha =>
    obtain ⟨p,u,hp,hu,h⟩ := ha
    exact ⟨c • p,c • u,by simp [hp],by simp [hu],by rw [map_smul,h]; rfl⟩

/-- Write a filtered relation as its degree n part plus a lower-order remainder.
Only the image of the remainder needs to have lower order. -/
theorem lemma_17_4C (n : ℕ) (t : T) (ht : t ∈ words F L n)
    (h : toU F L t ∈ pbwFiltrationPrevious F L n) : toS F L t = 0 := by
  obtain ⟨p,u,hp,hu,e⟩ := symbol_word F L n t ht
  have hz : p = 0 := by
    apply pbwHomogeneousComponentMap_injective F L n
    rw [map_zero,e]
    exact (gradedPiece_mk_eq_zero_iff _ u).mpr (hu.symm ▸ h)
  rw [← hp,hz]; rfl

private theorem complement (n : ℕ) (W : Submodule F U)
    (inside : W ≤ pbwFiltration F L n)
    (onto : ∀ p : homogeneousSubmodule F L n, ∃ u : pbwFiltration F L n,
      u.val ∈ W ∧ pbwHomogeneousComponentMap F L n p =
        (Submodule.Quotient.mk u : PBWGradedPiece F L n)) :
    W ⊔ pbwFiltrationPrevious F L n = pbwFiltration F L n := by
  refine le_antisymm (sup_le inside (pbwFiltrationPrevious_le F L n)) ?_
  intro u hu
  let x : pbwFiltration F L n := ⟨u, hu⟩
  obtain ⟨p,hp⟩ := pbwHomogeneousComponentMap_surjective F L n
    (Submodule.Quotient.mk x : PBWGradedPiece F L n)
  obtain ⟨y,hy,he⟩ := onto p
  have h : (Submodule.Quotient.mk (x-y) : PBWGradedPiece F L n) = 0 := by
    exact sub_eq_zero.mpr (hp.symm.trans he)
  exact Submodule.mem_sup.mpr ⟨y.val,hy,u-y.val,
    (gradedPiece_mk_eq_zero_iff _ (x-y)).mp h, add_sub_cancel _ _⟩

theorem corollary_17_3A (n : ℕ) (W : Submodule F T) (hw : W ≤ words F L n)
    (hinj : Set.InjOn (toS F L) W)
    (hs : W.map (toS F L).toLinearMap = homogeneousSubmodule F L n) :
    Disjoint (W.map (toU F L).toLinearMap) (pbwFiltrationPrevious F L n) ∧
    W.map (toU F L).toLinearMap ⊔ pbwFiltrationPrevious F L n = pbwFiltration F L n := by
  constructor
  · apply Submodule.disjoint_def.mpr
    rintro _ ⟨t,ht,rfl⟩ h
    have hz := hinj ht W.zero_mem ((lemma_17_4C F L n t (hw ht) h).trans (map_zero _).symm)
    rw [hz,map_zero]
  · apply complement
    · rintro _ ⟨t,ht,rfl⟩
      obtain ⟨_,u,_,hu,_⟩ := symbol_word F L n t (hw ht)
      exact hu ▸ u.property
    · intro p
      have hp : p.val ∈ W.map (toS F L).toLinearMap := (congrArg (fun A : Submodule F S => p.val ∈ A) hs).mpr p.property
      obtain ⟨t,ht,he⟩ := hp
      obtain ⟨q,u,hq,hu,e⟩ := symbol_word F L n t (hw ht)
      have : q = p := Subtype.ext (hq.trans he)
      exact ⟨u,⟨t,ht,hu.symm⟩, this ▸ e⟩

theorem corollary_17_3E [CharZero F] (n : ℕ) :
    let h : IsUnit (n.factorial : F) := isUnit_iff_ne_zero.mpr (by exact_mod_cast n.factorial_ne_zero)
    let f := pbwHomogeneousSymmetrization F L n h
    Function.Injective f ∧ Disjoint f.range (pbwFiltrationPrevious F L n) ∧
      f.range ⊔ pbwFiltrationPrevious F L n = pbwFiltration F L n := by
  intro h f
  refine ⟨pbwHomogeneousSymmetrization_injective F L n h, Submodule.disjoint_def.mpr ?_,
    complement F L n _ ?_ ?_⟩
  · rintro _ ⟨p,rfl⟩ hp
    have hz : p = 0 := by
      apply pbwHomogeneousComponentMap_injective F L n
      rw [map_zero, ← mk_pbwHomogeneousSymmetrization F L n h]
      exact (gradedPiece_mk_eq_zero_iff _ _).mpr hp
    rw [hz,map_zero]
  · rintro _ ⟨p,rfl⟩
    exact pbwHomogeneousSymmetrization_mem_pbwFiltration F L n h p
  · intro p
    exact ⟨⟨f p,pbwHomogeneousSymmetrization_mem_pbwFiltration F L n h p⟩,
      ⟨p,rfl⟩,(mk_pbwHomogeneousSymmetrization F L n h p).symm⟩

end HumphreysCh5
