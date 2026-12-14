module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Exercise 23.1. The normalized trace in the defining representation -/
public section
namespace HumphreysCh6
variable {K : Type*} [Field K] [CharZero K]

/-- In coordinates x*, y*, h* on the standard basis, the two diagonal
entries of the square coincide. The factor one half makes restriction to
the Cartan equal to the square of the fundamental weight. -/
theorem exercise_23_1 (a b c : K) :
    Matrix.trace (!![c, a; b, -c] ^ 2) / 2 = c^2 + a*b := by
  simp [Matrix.trace, Matrix.diag, sq, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
  ring
end HumphreysCh6
