import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Humphreys.Ch5.Cayley19
import TauCeti.Algebra.Octonion.Fundamental
import TauCeti.Algebra.Octonion.Simple
import Mathlib.Tactic.LinearCombination

/-! # Exercise 19.6. The short-root matrices require a basis change -/
noncomputable section
namespace HumphreysCh5
open TauCeti TauCeti.Octonion Matrix
variable {F : Type*} [Field F] [CharZero F]
local notation "C" => Octonion F
local notation "V" => Fin 3 → F

/-- Two entries of the printed g₁ are already incompatible. On c₃ the
diagonal coefficient is r, while on c₁−c₂ the c₆ coefficient is −r. -/
theorem exercise_19_6_counterexample (r : F) (hr : r^2 = 2) :
    ¬ ∃ D : derivationLieAlgebra F C,
      (D.val (cayley 0 0 (Pi.single 0 1) 0)).a = r ∧
      (D.val (cayley 1 (-1) 0 0)).w 0 = -r := by
  rintro ⟨D,ha,hw⟩
  obtain ⟨⟨M,u,t⟩,rfl⟩ := derivationOfTriple_surjective D
  simp [derivationOfTriple_apply,cayley] at ha hw
  have hz : r = 0 := by rw [ha] at hw; linear_combination hw / 3
  rw [hz] at hr
  norm_num at hr

/-- The new first basis vector is −r/2 times the old one. The next three
vectors change sign. The last three are unchanged. -/
def frame (r z : F) (p q : V) : C := cayley (-r/2*z) (r/2*z) (-p) q

theorem frame_bijective (r : F) (hr : r^2 = 2) :
    ∀ x : C, x ∈ imaginary F ↔ ∃! w : F × V × V, frame r w.1 w.2.1 w.2.2 = x := by
  have hn : r ≠ 0 := by intro e; rw [e] at hr; norm_num at hr
  rintro ⟨a,b,v,w⟩
  constructor
  · intro h
    have hb : -a = b := neg_eq_iff_add_eq_zero.mpr (mem_imaginary.mp h)
    refine ⟨(-2*a/r,v,w),?_,?_⟩
    · apply Octonion.ext <;> simp [frame,cayley,← hb] <;> field_simp
    · rintro ⟨z,p,q⟩ he
      have hz := congrArg Octonion.a he
      have hp := congrArg Octonion.v he
      have hq := congrArg Octonion.w he
      simp [frame,cayley] at hz hp hq
      refine Prod.ext ?_ (Prod.ext hp hq)
      change z = -2*a/r
      apply (eq_div_iff hn).mpr
      rw [← hz]; ring
  · rintro ⟨⟨z,p,q⟩,he,_⟩
    rw [← he,mem_imaginary]
    simp [frame,cayley,Octonion.trace]; ring

/-- Block form of pp. 103–104. M is the long-root sl₃ block. The parameters
t and u give respectively the gᵢ and −gᵢᵀ coefficients in that order. -/
theorem exercise_19_6_repaired (r : F) (hr : r^2 = 2)
    (M : LieAlgebra.SpecialLinear.sl (Fin 3) F) (u t : V) (z : F) (p q : V) :
    (tripleEquivDerivationLieAlgebra (M,u,t)).val (frame r z p q) =
      frame r (r * (u ⬝ᵥ q + t ⬝ᵥ p))
        (M.val *ᵥ p - (r*z) • u + t ⨯₃ q)
        (-(M.valᵀ *ᵥ q) + u ⨯₃ p - (r*z) • t) := by
  have h' : -r/2*z - r/2*z = -(r*z) := by ring
  apply Octonion.ext <;> simp [derivationOfTriple_apply,frame,cayley,h',sub_eq_add_neg]
  all_goals first | linear_combination (-(u ⬝ᵥ q + t ⬝ᵥ p) / 2) * hr
                  | linear_combination ((u ⬝ᵥ q + t ⬝ᵥ p) / 2) * hr
                  | module

theorem cayley_structure (F : Type*) [Field F] [CharZero F] :
    LieAlgebra.IsSimple F (derivationLieAlgebra F (Octonion F)) ∧
    Module.finrank F (derivationLieAlgebra F (Octonion F)) = 14 ∧
    LieModule.IsIrreducible F (derivationLieAlgebra F (Octonion F)) (imaginaryLieSubmodule F) :=
  ⟨isSimple_derivationLieAlgebra,finrank_derivationLieAlgebra F,inferInstance⟩
end HumphreysCh5
