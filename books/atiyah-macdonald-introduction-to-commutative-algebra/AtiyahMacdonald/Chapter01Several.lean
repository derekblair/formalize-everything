module

public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder

/-! # Several indeterminates (Exercise 3) -/

public section

namespace AtiyahMacdonald.Chapter01.Exercises

open MvPolynomial MonomialOrder

variable {R σ : Type*} [CommRing R]

/-- Minimal support forces every coefficient of an annihilated polynomial
to annihilate the same witness. We only need its leading coefficient. -/
theorem leadingAnnihilator (m : MonomialOrder σ) (g : MvPolynomial σ R)
    (hg : g ≠ 0) (minimal : ∀ a : R, a • g ≠ 0 → g.support.card ≤ (a • g).support.card)
    (p : MvPolynomial σ R) (h : p * g = 0) : m.leadingCoeff g • p = 0 := by
  classical
  by_cases hp : p = 0
  · simp [hp]
  have hl : m.leadingCoeff p * m.leadingCoeff g = 0 := by
    rw [← coeff_mul_of_degree_add, h]; simp
  have kill : m.leadingCoeff p • g = 0 := by
    by_contra hn
    apply (not_lt.mpr (minimal _ hn))
    apply Finset.card_lt_card
    refine ⟨support_smul, fun hle => ?_⟩
    have hh := mem_support_iff.mp (hle (mem_support_iff.mpr
      (show g.coeff (m.degree g) ≠ 0 from leadingCoeff_ne_zero_iff.mpr hg)))
    rw [coeff_smul, smul_eq_mul] at hh
    exact hh hl
  have ht : m.leadingTerm p * g = 0 := by
    rw [leadingTerm, monomial_eq, mul_right_comm, C_mul', kill, zero_mul]
  have lt : (p - m.leadingTerm p).support.card < p.support.card := by
    apply Finset.card_lt_card
    simp only [leadingTerm, leadingCoeff, Finset.ssubset_def, Finset.subset_iff,
      mem_support_iff, coeff_sub, coeff_monomial]
    constructor
    · intro i
      split <;> simp_all
    · intro he
      exact he (x := m.degree p) (coeff_degree_eq_zero_iff.not.mpr hp) (by simp)
  have ih := leadingAnnihilator m g hg minimal (p - m.leadingTerm p) (by rw [sub_mul, ht, h, sub_zero])
  rw [smul_sub, sub_eq_zero] at ih
  rw [ih, leadingTerm, monomial_eq, ← C_mul', ← mul_assoc, ← map_mul, mul_comm (m.leadingCoeff g), hl,
    map_zero, zero_mul]
termination_by p.support.card

theorem scalarAnnihilator (m : MonomialOrder σ) (p : MvPolynomial σ R) :
    p ∉ nonZeroDivisors _ ↔ ∃ a : R, a ≠ 0 ∧ a • p = 0 := by
  classical
  rw [mem_nonZeroDivisors_iff_left]
  constructor
  · intro h
    push Not at h
    have ex : ∃ n, ∃ g, p * g = 0 ∧ g ≠ 0 ∧ g.support.card = n := by
      obtain ⟨g, he, hg⟩ := h
      exact ⟨_, g, he, hg, rfl⟩
    obtain ⟨g, he, hg, hn⟩ := Nat.find_spec ex
    refine ⟨_, leadingCoeff_ne_zero_iff.mpr hg, leadingAnnihilator m g hg ?_ p he⟩
    intro a ha
    rw [hn]
    exact Nat.find_min' ex ⟨a • g, by rw [mul_smul_comm, he, smul_zero], ha, rfl⟩
  · rintro ⟨a, ha, h⟩ hn
    exact ha (C_injective σ R (by rw [map_zero]; exact hn (C a) (by rw [mul_comm, C_mul', h])))

def mvContent (p : MvPolynomial σ R) := Ideal.span (Set.range fun i => p.coeff i)

theorem mvPrimitive (p : MvPolynomial σ R) :
    mvContent p = ⊤ ↔ ∀ M : Ideal R, M.IsMaximal → MvPolynomial.map (Ideal.Quotient.mk M) p ≠ 0 := by
  have test (M : Ideal R) : mvContent p ≤ M ↔ MvPolynomial.map (Ideal.Quotient.mk M) p = 0 := by
    simp [mvContent, Ideal.span_le, Set.range_subset_iff, MvPolynomial.ext_iff,
      coeff_map, Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro h M hm he
    exact hm.ne_top (top_unique (h ▸ (test M).mpr he))
  · intro h
    by_contra hn
    obtain ⟨M, hm, hl⟩ := Ideal.exists_le_maximal _ hn
    exact h M hm ((test M).mp hl)

theorem exercise03 {n : ℕ} (p q : MvPolynomial (Fin n) R) :
    (IsUnit p ↔ IsUnit (p.coeff 0) ∧ ∀ i ≠ 0, IsNilpotent (p.coeff i)) ∧
    (IsNilpotent p ↔ ∀ i, IsNilpotent (p.coeff i)) ∧
    (p ∉ nonZeroDivisors _ ↔ ∃ a : R, a ≠ 0 ∧ a • p = 0) ∧
    (mvContent (p * q) = ⊤ ↔ mvContent p = ⊤ ∧ mvContent q = ⊤) := by
  refine ⟨MvPolynomial.isUnit_iff, MvPolynomial.isNilpotent_iff, scalarAnnihilator lex p, ?_⟩
  simp only [mvPrimitive, map_mul]
  constructor
  · intro h
    exact ⟨fun M hm => left_ne_zero_of_mul (h M hm), fun M hm => right_ne_zero_of_mul (h M hm)⟩
  · rintro ⟨hp, hq⟩ M hm
    exact mul_ne_zero (hp M hm) (hq M hm)

end AtiyahMacdonald.Chapter01.Exercises
