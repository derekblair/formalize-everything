/-
Copyright (c) 2026 Formalize Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Humphreys.Ch4.ElementaryAutomorphisms16
import Mathlib.Algebra.Lie.Killing

/-! # Elementary and inner automorphisms of semisimple Lie algebras (§16.5)

The Killing form identifies the range of `ad x` with the orthogonal
complement of its kernel. An ad-nilpotent element belongs to this range,
so it is an eigenvector of another adjoint map with eigenvalue −1.
-/

open LieAlgebra LieModule HumphreysCh1

noncomputable section
namespace HumphreysCh4

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]

/-- The generators defining the elementary and inner groups agree when the
Killing form is nondegenerate. -/
theorem isStronglyAdNilpotent_of_isNilpotent_ad [IsKilling F L] {x : L}
    (hx : IsNilpotent (ad F L x)) : IsStronglyAdNilpotent F x := by
  let κ := killingForm F L
  have nd := IsKilling.killingForm_nondegenerate F L
  have orth : κ.orthogonal (LinearMap.range (ad F L x)) = LinearMap.ker (ad F L x) := by
    ext y
    constructor
    · intro hy
      apply nd.1
      intro z
      have h := hy (⁅x,z⁆) ⟨z,rfl⟩
      change killingForm F L ⁅x,z⁆ y = 0 at h
      rw [traceForm_apply_lie_apply', neg_eq_zero, traceForm_comm] at h
      exact h
    · intro hy z hz
      obtain ⟨w,rfl⟩ := hz
      change κ ⁅x,w⁆ y = 0
      change ⁅x,y⁆ = 0 at hy
      simp only [κ, killingForm, traceForm_apply_lie_apply', hy, map_zero, neg_zero]
  have mem : x ∈ LinearMap.range (ad F L x) := by
    rw [← LinearMap.BilinForm.orthogonal_orthogonal nd (traceForm_isSymm F L L).isRefl
      (LinearMap.range (ad F L x)), show (killingForm F L).orthogonal _ = _ from orth]
    intro y hy
    have comm : Commute (ad F L y) (ad F L x) := by
      change ⁅x,y⁆ = 0 at hy
      rw [commute_iff_lie_eq, ← LieHom.map_lie, ← lie_skew y x, hy, neg_zero, map_zero]
    exact (LinearMap.isNilpotent_trace_of_isNilpotent (comm.isNilpotent_mul_left hx)).eq_zero
  obtain ⟨t,ht⟩ := mem
  refine ⟨t, -1, neg_ne_zero.mpr one_ne_zero, Module.End.eigenspace_le_maxGenEigenspace
    (Module.End.mem_eigenspace_iff.mpr ?_)⟩
  change ⁅t,x⁆ = (-1 : F) • x
  rw [← lie_skew, show ⁅x,t⁆ = x from ht, neg_one_smul]

/-- **Humphreys §16.5 (p. 87).** In a semisimple Lie algebra over an
algebraically closed field of characteristic zero, `E(L) = Int(L)`. -/
theorem elementaryAutGroup_eq_innerAutSubgroup [CharZero F] [IsAlgClosed F] [IsKilling F L] :
    elementaryAutGroup F L = innerAutSubgroup F L := by
  let := TauCeti.ratLieAlgebra F L
  apply le_antisymm (elementaryAutGroup_le_innerAutSubgroup L)
  have h : TauCeti.intLieAlgebra F L ≤ (elementaryAutGroup F L).map (autGroup F L).subtype := by
    rw [TauCeti.intLieAlgebra, Subgroup.closure_le]
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_, expAd_mem_elementaryAutGroup x (isStronglyAdNilpotent_of_isNilpotent_ad hx), rfl⟩
  intro g hg
  obtain ⟨g',hg',eq⟩ := h hg
  exact (Subtype.ext eq : g' = g) ▸ hg'

end HumphreysCh4
