import TauCeti.Algebra.Lie.HighestWeight.CompleteReducibility
import Mathlib.Algebra.Lie.IdealOperations
import Mathlib.Algebra.Lie.Abelian

/-! # Complete reducibility of a union of finite-dimensional modules -/
namespace HumphreysCh6
open LieAlgebra LieModule LieSubmodule IsCompactlyGenerated
variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

omit [LieAlgebra K L] [LieModule K L M] in
private theorem atom_incl (N : LieSubmodule K L M) {A : LieSubmodule K L N}
    (ha : IsAtom A) : IsAtom (A.map N.incl) := by
  have hi : Function.Injective N.incl := Subtype.val_injective
  refine ⟨fun h => ha.1 (map_injective_of_injective hi (h.trans LieSubmodule.map_bot.symm)), ?_⟩
  intro B hb
  have h : B.comap N.incl < A := by
    refine lt_of_le_not_ge ?_ (fun h => hb.not_ge (map_le_iff_le_comap.mpr h))
    intro x hx
    obtain ⟨y,hy,he⟩ := (mem_map _).mp (hb.le (mem_comap.mp hx))
    exact hi he ▸ hy
  apply bot_unique
  intro x hx
  obtain ⟨y,hy,rfl⟩ := (mem_map _).mp (hb.le hx)
  have hy' : y ∈ B.comap N.incl := mem_comap.mpr hx
  rw [ha.2 _ h] at hy'
  rw [show y = 0 from hy', map_zero]
  exact zero_mem _

theorem complemented_of_locally_finite [CharZero K] [IsKilling K L] [FiniteDimensional K L]
    (hf : ∀ m : M, ∃ N : LieSubmodule K L M, m ∈ N ∧ FiniteDimensional K N) :
    ComplementedLattice (LieSubmodule K L M) := by
  apply complementedLattice_of_sSup_atoms_eq_top
  let T := sSup {A : LieSubmodule K L M | IsAtom A}
  apply top_unique
  intro m _
  obtain ⟨N,hm,hN⟩ := hf m
  let _ := TauCeti.complementedLattice_lieSubmodule_of_isKilling K L N
  have ht : ⊤ ≤ T.comap N.incl := by
    rw [← sSup_atoms_eq_top]
    exact sSup_le fun A ha => map_le_iff_le_comap.mp (le_sSup (atom_incl N ha))
  exact ht (show (⟨m,hm⟩ : N) ∈ (⊤ : LieSubmodule K L N) by trivial)

theorem isCompl_trivial_derived [ComplementedLattice (LieSubmodule K L M)] :
    IsCompl (maxTrivSubmodule K L M) ⁅(⊤ : LieIdeal K L), (⊤ : LieSubmodule K L M)⁆ := by
  let T := maxTrivSubmodule K L M
  let D := ⁅(⊤ : LieIdeal K L), (⊤ : LieSubmodule K L M)⁆
  obtain ⟨N,hN⟩ := exists_isCompl T
  obtain ⟨Q,hQ⟩ := exists_isCompl D
  constructor
  · apply hN.disjoint.mono_right
    rw [lie_le_iff]
    intro x _ m hm
    rw [← hN.sup_eq_top] at hm
    obtain ⟨a,ha,b,hb,rfl⟩ := (mem_sup _ _ _).mp hm
    rw [lie_add, (mem_maxTrivSubmodule K L M a).mp ha x, zero_add]
    exact N.lie_mem hb
  · have hqt : Q ≤ T := by
      intro m hm
      refine (mem_maxTrivSubmodule K L M m).mpr fun x => ?_
      have hd : ⁅x,m⁆ ∈ D := lie_mem_lie (by trivial) (by trivial)
      have hz : ⁅x,m⁆ ∈ D ⊓ Q := ⟨hd, Q.lie_mem hm⟩
      rw [hQ.inf_eq_bot] at hz
      exact hz
    exact hQ.codisjoint.symm.mono_left hqt
end HumphreysCh6
