/-
Copyright (c) 2026 Formalize Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Lie.LieTheorem
import Mathlib.Algebra.Lie.Normalizer

/-! # Commutators in solvable subalgebras (Humphreys §16.4)

A commutator acts by zero on any common weight space. Lie's theorem and
induction on the quotient show that it acts nilpotently on the whole module.
-/

open LieAlgebra LieModule

namespace HumphreysCh4

variable {F L : Type*} [Field F] [CharZero F] [IsAlgClosed F] [LieRing L] [LieAlgebra F L]

theorem isNilpotent_toEnd_bracket_of_solvable [IsSolvable L] (x y : L)
    (M : Type*) [AddCommGroup M] [Module F M] [LieRingModule L M] [LieModule F L M]
    [FiniteDimensional F M] : IsNilpotent (toEnd F L M ⁅x,y⁆) := by
  classical
  obtain h | h := subsingleton_or_nontrivial M
  · exact ⟨1, Subsingleton.elim _ _⟩
  obtain ⟨χ, hχ⟩ := exists_nontrivial_weightSpace_of_isSolvable F L M
  let N := weightSpace M χ
  obtain ⟨k,hk⟩ := isNilpotent_toEnd_bracket_of_solvable x y (M ⧸ N)
  let f := toEnd F L M ⁅x,y⁆
  let q := LieSubmodule.Quotient.mk' N
  have comm (j : ℕ) (m : M) : q ((f^j) m) = (toEnd F L (M ⧸ N) ⁅x,y⁆ ^ j) (q m) := by
    induction j with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ',pow_succ', mul_apply_eq_comp,mul_apply_eq_comp]
      exact congrArg (toEnd F L (M ⧸ N) ⁅x,y⁆) ih
  refine ⟨k+1,LinearMap.ext fun m => ?_⟩
  have mem : (f^k) m ∈ N := by
    have eq := comm k m
    rw [hk, LinearMap.zero_apply] at eq
    exact (Submodule.Quotient.mk_eq_zero N.toSubmodule).mp eq
  have hw := (LieModule.mem_weightSpace (χ : L → F) _).mp mem
  change (f^(k+1)) m = 0
  rw [pow_succ', mul_apply_eq_comp]
  change ⁅⁅x,y⁆, (f^k) m⁆ = 0
  rw [lie_lie, hw y, hw x, lie_smul, lie_smul, hw x, hw y, smul_comm, sub_self]
termination_by Module.finrank F M
decreasing_by
  have pos : 0 < Module.finrank F N := Module.finrank_pos
  have dim := Submodule.finrank_quotient_add_finrank N.toSubmodule
  change Module.finrank F (M ⧸ N) + Module.finrank F N = Module.finrank F M at dim
  change Module.finrank F (M ⧸ N) < Module.finrank F M
  omega

/-- Every bracket in a solvable subalgebra is ad-nilpotent in the ambient
Lie algebra. -/
theorem solvable_ad_bracket_nilpotent [FiniteDimensional F L] (B : LieSubalgebra F L)
    (hb : IsSolvable B) (x y : B) : IsNilpotent (ad F L ⁅x.1,y.1⁆) := by
  have := hb
  exact isNilpotent_toEnd_bracket_of_solvable (F := F) x y L

end HumphreysCh4
