import Humphreys.Ch5.Enveloping17
import Humphreys.Ch1.Exercises1
import Mathlib.RingTheory.Finiteness.Subalgebra

/-! # Humphreys §17. Faithfulness, local finiteness and one generator -/
noncomputable section
namespace HumphreysCh5
open HumphreysCh1 TauCeti.UniversalEnvelopingAlgebra
variable (F : Type*) [Field F]

/-- Use the faithful two-by-two representation, independently of PBW. -/
theorem exercise_17_2 :
    Function.Injective (UniversalEnvelopingAlgebra.ι F :
      nonabelianDim2 F → UniversalEnvelopingAlgebra F (nonabelianDim2 F)) := by
  letI : LieRing (Matrix (Fin 2) (Fin 2) F) := LieRing.ofAssociativeRing
  let e := exercise_1_4_equiv (F := F)
  let f := (linearNonabelianDim2 F).incl.comp e.toLieHom
  intro x y h
  have h' := congrArg (UniversalEnvelopingAlgebra.lift F f) h
  rw [UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply] at h'
  exact e.injective (Subtype.ext h')

/-- The finite invariant space containing u is its word filtration stage. -/
theorem exercise_17_3 (L : Type*) [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    (u : UniversalEnvelopingAlgebra F L) :
    ∃ W : Submodule F (UniversalEnvelopingAlgebra F L), u ∈ W ∧ FiniteDimensional F W ∧
      ∀ x : L, ∀ v ∈ W, ⁅UniversalEnvelopingAlgebra.ι F x, v⁆ ∈ W := by
  obtain ⟨n, hn⟩ := exists_mem_pbwFiltration F L u
  refine ⟨pbwFiltration F L n, hn, ?_, ?_⟩
  · apply Module.Finite.iff_fg.mpr
    rw [pbwFiltration_eq_pow]
    apply Submodule.FG.pow
    apply Submodule.FG.sup
    · exact ⟨{1}, by simp [Submodule.one_eq_span]⟩
    · rw [← Module.Finite.iff_fg]
      infer_instance
  · intro x v hv
    rw [← pbwFiltrationPrevious_succ] at hv ⊢
    exact lie_ι_mem_pbwFiltrationPrevious F L x hv

attribute [local instance 100] LieRing.ofAssociativeRing
/-- The inverse sends a scalar to that multiple of the free generator. -/
def oneGenerator : F →ₗ⁅F⁆ FreeLieAlgebra F Unit where
  toFun a := a • FreeLieAlgebra.of F ()
  map_add' a b := add_smul a b _
  map_smul' a b := mul_smul a b _
  map_lie' {a b} := by
    simp [LieRing.of_associative_ring_bracket, mul_comm, smul_lie, lie_smul]

theorem exercise_17_5 :
    Function.Bijective (oneGenerator F) := by
  let p := FreeLieAlgebra.lift F (fun _ : Unit => (1 : F))
  have h : (oneGenerator F).comp p = LieHom.id := by
    apply FreeLieAlgebra.hom_ext
    rintro ⟨⟩
    simp [p, oneGenerator]
  have hp : Function.LeftInverse p (oneGenerator F) := by
    intro a
    change p (a • FreeLieAlgebra.of F ()) = a
    simp [p]
  exact ⟨hp.injective, fun z => ⟨p z, DFunLike.congr_fun h z⟩⟩

end HumphreysCh5
