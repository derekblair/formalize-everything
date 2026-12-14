import Humphreys.Ch5.Cayley19
import Mathlib.Tactic.Abel

/-! # Exercise 19.5. Inner derivations in an alternative algebra -/
namespace HumphreysCh5
open TauCeti
variable {A : Type*} [NonUnitalNonAssocRing A]

private def assocDefect (x y z : A) := x * y * z - x * (y * z)
private def swapL (x y z : A) := assocDefect x y z + assocDefect y x z
private def swapR (x y z : A) := assocDefect x y z + assocDefect x z y

/-- The sum [Lₐ,Lᵦ] + [Lₐ,Rᵦ] + [Rₐ,Rᵦ], evaluated at x. -/
def innerAction (a b x : A) :=
  (a * (b * x) - b * (a * x)) + (a * (x * b) - (a * x) * b) +
    ((x * b) * a - (x * a) * b)

set_option maxHeartbeats 1200000 in
theorem exercise_19_5 (F : Type*) [Field F] :
    (∀ x y : Octonion F, x*x*y = x*(x*y) ∧ y*(x*x) = y*x*x) ∧
    ((∀ x y : A, x*x*y = x*(x*y)) → (∀ x y : A, y*(x*x) = y*x*x) →
      ∀ a b x y : A, innerAction a b (x*y) = innerAction a b x * y + x * innerAction a b y) := by
  refine ⟨fun x y => ⟨Octonion.left_alternative x y,(Octonion.right_alternative y x).symm⟩, ?_⟩
  intro hl hr a b x y
  have l (u v w : A) : swapL u v w = 0 := by
    have h := hl (u+v) w
    simp only [add_mul,mul_add,hl] at h
    unfold swapL assocDefect
    have aux := sub_eq_zero.mpr h
    revert aux
    abel_nf
    exact id
  have r (u v w : A) : swapR u v w = 0 := by
    have h := hr (v+w) u
    simp only [add_mul,mul_add,hr] at h
    unfold swapR assocDefect
    have aux := sub_eq_zero.mpr h.symm
    revert aux
    abel_nf
    exact id
  -- Express the Leibniz defect as a sum of polarized alternative laws.
  apply sub_eq_zero.mp
  calc
    _ = (0 : A)
         - swapR (x*b) y a
         - swapR (a*x) y b
         - swapL x a (y*b)
         - (swapR x b a) * y
         - swapL x b (a*y)
         + (swapR x y b) * a
         - swapR x b (y*a)
         + swapR x a (y*b)
         + (swapL x a y) * b
         + (swapL x b a) * y
         - (swapR x a y) * b
         + swapL (a*x) b y
         + a * (swapR x b y)
         + x * (swapR b a y)
         - x * (swapL b a y)
         - a * (swapL x b y)
         + (swapL x a b) * y
         - swapL a (b*x) y
         + swapL b (x*a) y
         + swapR x (b*y) a
         + b * (swapL a x y)
         + x * (swapR a y b)
        := by
          simp only [innerAction,swapL,swapR,assocDefect,sub_mul,mul_sub,add_mul,mul_add]
          abel
    _ = 0 := by simp [l,r]

end HumphreysCh5
