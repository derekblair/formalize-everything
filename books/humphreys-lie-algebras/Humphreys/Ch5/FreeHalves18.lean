import Humphreys.Ch5.Relations18
import Humphreys.Ch5.Enveloping17

/-! # Exercise 18.1. Faithfulness on each of the two free halves -/
noncomputable section
namespace HumphreysCh5
open LieSubalgebra CartanMatrix PreSerre Words
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K I L : Type*} [Field K] [DecidableEq I] [LieRing L] [LieAlgebra K L]
  {A : Matrix I I ℤ} {h e f : I → L}

def labels (h e f : I → L) : Generators I → L
  | .H i => h i
  | .E i => e i
  | .F i => f i

theorem Initial.lift (s : Initial A h e f) :
    ∃ π : PreSerre K A →ₗ⁅K⁆ L, ∀ g, π (gen K A g) = labels h e f g := by
  let p := FreeLieAlgebra.lift K (labels h e f)
  have hp : firstRelations K A ≤ p.ker := by
    apply LieSubmodule.lieSpan_le.mpr
    simp only [Set.union_subset_iff,Set.range_subset_iff,SetLike.mem_coe,LieHom.mem_ker,Prod.forall]
    and_intros
    · intro i j; simp [p,Relations.HH,labels,s.hh]
    · intro i j
      rcases eq_or_ne i j with rfl|hij
      · simp [p,Relations.EF,labels,s.ef]
      · simp [p,Relations.EF,labels,hij,s.off i j hij]
    · intro i j; simp [p,Relations.HE,labels,s.he]
    · intro i j
      simp only [p,Relations.HF,Function.uncurry,Function.comp_apply,map_add,map_zsmul,
        LieHom.map_lie,FreeLieAlgebra.lift_of_apply,labels,s.hf]
      exact neg_add_cancel (A i j • f j)
  refine ⟨(firstRelations K A).liftQ p hp, fun g => ?_⟩
  exact (DFunLike.congr_fun ((firstRelations K A).liftQ_mkQ p hp)
    (FreeLieAlgebra.of K g)).trans (FreeLieAlgebra.lift_of_apply _ _)

variable (K)
local notation "U" => UniversalEnvelopingAlgebra K (FreeLieAlgebra K I)
local notation "inc" => UniversalEnvelopingAlgebra.ι K (L := FreeLieAlgebra K I)

omit [DecidableEq I] in
private theorem lower_faithful :
    Function.Injective (FreeLieAlgebra.lift K (lower K (I := I))) := by
  let g := FreeLieAlgebra.lift K (lower K (I := I))
  let read : Words K I →ₗ[K] U := Finsupp.linearCombination K
    (fun w : List I => (w.map (fun i => inc (FreeLieAlgebra.of K i))).prod)
  have act (x : FreeLieAlgebra K I) : ∀ v, read (g x v) = inc x * read v := by
    have hx : x ∈ lieSpan K _ (Set.range (FreeLieAlgebra.of K)) := by
      rw [TauCeti.FreeLieAlgebra.lieSpan_range_of_eq_top]; trivial
    induction hx using lieSpan_induction with
    | mem _ hx =>
      obtain ⟨i,rfl⟩ := hx
      suffices read.comp (lower K i) =
          (LinearMap.mulLeft K (inc (FreeLieAlgebra.of K i))).comp read by
        intro v
        rw [show g (FreeLieAlgebra.of K i) = lower K i from FreeLieAlgebra.lift_of_apply _ _]
        exact DFunLike.congr_fun this v
      apply (Finsupp.basisSingleOne (R := K) (ι := List I)).ext
      intro w
      simp [read,lower,vector]
    | zero => simp
    | add x y _ _ ix iy => intro v; simp [ix,iy,add_mul]
    | smul a x _ ix => intro v; simp [ix]
    | lie x y _ _ ix iy =>
      intro v
      rw [g.map_lie,(inc).map_lie]
      change read (g x (g y v) - g y (g x v)) = (inc x * inc y - inc y * inc x) * read v
      rw [map_sub,ix,iy,iy,ix,sub_mul,mul_assoc,mul_assoc]
  have recover (x : FreeLieAlgebra K I) : read (g x (vector K [])) = inc x := by
    rw [act]; simp [read,vector]
  intro x y he
  apply corollary_17_3B K _
  rw [← recover x,← recover y]
  exact congrArg (fun z : Module.End K (Words K I) => read (z (vector K []))) he

/-- Injectivity on free generators' Lie words and identification of their image. -/
def FreeHalf (v : I → L) : Prop :=
  Function.Injective (FreeLieAlgebra.lift K v) ∧
    (FreeLieAlgebra.lift K v).range = lieSpan K L (Set.range v)

omit [DecidableEq I] in
private theorem freeHalf_of_action (v : I → L) (ρ : L →ₗ⁅K⁆ Module.End K (Words K I))
    (hρ : ∀ i, ρ (v i) = lower K i) : FreeHalf K v := by
  let p := FreeLieAlgebra.lift K v
  have he : ρ.comp p = FreeLieAlgebra.lift K (lower K (I := I)) := by
    apply FreeLieAlgebra.hom_ext
    intro i
    simp [p,hρ]
  constructor
  · intro x y h
    apply lower_faithful (I := I) K
    rw [← he]
    exact congrArg ρ h
  · rw [LieHom.range_eq_map,← TauCeti.FreeLieAlgebra.lieSpan_range_of_eq_top K I,
      map_lieSpan,← Set.range_comp,FreeLieAlgebra.of_comp_lift]

theorem exercise_18_1 (A : Matrix I I ℤ) :
    FreeHalf K (X K A) ∧ FreeHalf K (Y K A) := by
  have s : Initial A (diagonal K A) (raise K A) (lower K) :=
    ⟨hh K A,fun i => by simp [ef],fun i j h => by simp [ef,h],he K A,hf K A⟩
  obtain ⟨π,hπ⟩ := s.lift (K := K)
  obtain ⟨σ,hσ⟩ := s.flip.lift (K := K)
  exact ⟨freeHalf_of_action K _ σ (fun i => hσ (.E i)),
    freeHalf_of_action K _ π (fun i => hπ (.F i))⟩
end HumphreysCh5
