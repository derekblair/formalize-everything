import Humphreys.Ch1.IdealsAndHomomorphisms2

/-! Exercise 25.6. Use B₂ = C₂ with the positive long simple root 2ε₂ and
short simple root ε₁ − ε₂. Negative root vectors are transposes. All identities
are over ℤ, before extension of scalars. -/
namespace HumphreysCh7.BTwo
open Matrix
private abbrev E (i j : Fin 4) := single i j (1 : ℤ)
private abbrev a := E 1 3
private abbrev b := E 0 1 - E 3 2
private abbrev c := E 0 3 + E 1 2
private abbrev d := E 0 2
private abbrev h := E 1 1 - E 3 3
private abbrev k := E 0 0 - E 1 1 - E 2 2 + E 3 3

set_option maxHeartbeats 1800000 in
theorem signs :
    ⁅a, aᵀ⁆ = h ∧ ⁅b, bᵀ⁆ = k ∧ ⁅c, cᵀ⁆ = k + 2 • h ∧ ⁅d, dᵀ⁆ = k + h ∧
    ⁅k, b⁆ = 2 • b ∧ ⁅k, a⁆ = -(2 • a) ∧ ⁅k, c⁆ = 0 ∧ ⁅k, d⁆ = 2 • d ∧
    ⁅h, b⁆ = -b ∧ ⁅h, a⁆ = 2 • a ∧ ⁅h, c⁆ = c ∧
    ⁅b, a⁆ = c ∧ ⁅b, c⁆ = 2 • d ∧ ⁅b, cᵀ⁆ = -(2 • aᵀ) ∧
    ⁅b, dᵀ⁆ = -cᵀ ∧ ⁅a, cᵀ⁆ = bᵀ ∧ ⁅c, dᵀ⁆ = bᵀ ∧ ⁅h, d⁆ = 0 := by
  simp [LieRing.of_associative_ring_bracket, a, b, c, d, h, k, E, transpose_sub,
    transpose_add, transpose_single, add_mul, sub_mul, mul_add, mul_sub,
    single_mul_single_of_ne, single_mul_single_same, two_smul]
  repeat' first | constructor | abel

end HumphreysCh7.BTwo
