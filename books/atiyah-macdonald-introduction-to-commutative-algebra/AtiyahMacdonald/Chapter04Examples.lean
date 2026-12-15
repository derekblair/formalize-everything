module

public import AtiyahMacdonald.Chapter04
public import Mathlib.RingTheory.Polynomial.Ideal
public import Mathlib.RingTheory.Ideal.Int

public section

namespace AtiyahMacdonald.Chapter04.Exercises

open Polynomial Ideal

private theorem atZero (n : ℕ) :
    comap (evalRingHom (0 : ℤ)) (span {(n : ℤ)}) = span {(n : ℤ[X]), X} := by
  have surj : Function.Surjective (evalRingHom (0 : ℤ)) := fun a ↦ ⟨C a, eval_C⟩
  have h := comap_map_of_surjective _ surj (span {(n : ℤ[X])})
  rw [show comap (evalRingHom (0 : ℤ)) ⊥ = _ from ker_evalRingHom (0 : ℤ)] at h
  simpa [map_span, span_insert] using h

/-- 4. Evaluation at zero distinguishes q from m, while evaluation at two
distinguishes q from every power of exponent at least two. -/
theorem exercise04 :
    let m := span {(2 : ℤ[X]), X}
    let q := span {(4 : ℤ[X]), X}
    m.IsMaximal ∧ q.IsPrimary ∧ q.radical = m ∧ ∀ n : ℕ, q ≠ m ^ n := by
  intro m q
  have e2 : comap (evalRingHom (0 : ℤ)) (span {(2 : ℤ)}) = m := by
    simpa [m] using atZero 2
  have e4 : comap (evalRingHom (0 : ℤ)) (span {(4 : ℤ)}) = q := by
    simpa [q] using atZero 4
  have hm' : (span {(2 : ℤ)}).IsMaximal := by
    simpa using Int.ideal_span_isMaximal_of_prime 2
  have hm : m.IsMaximal := by
    rw [← e2]
    exact comap_isMaximal_of_surjective _ (fun a ↦ ⟨C a, eval_C⟩)
  have er : q.radical = m := by
    have h := (maximalPower hm' (show 2 ≠ (0 : ℕ) by decide)).2
    rw [span_singleton_pow, show (2 : ℤ)^2 = 4 by decide] at h
    rw [← e4, ← e2, ← comap_radical, h]
  refine ⟨hm, maximalRadical (er.symm ▸ hm), er, ?_⟩
  intro n hn
  have bad : (2 : ℤ) ∉ span {(4 : ℤ)} := by rw [mem_span_singleton]; decide
  by_cases small : n ≤ 1
  · have h : (2 : ℤ[X]) ∈ q := by
      rw [hn]
      exact pow_le_pow_right small (by rw [pow_one]; exact subset_span (by simp))
    rw [← e4, mem_comap, map_ofNat] at h
    exact bad h
  · have h : (X : ℤ[X]) ∈ m ^ 2 :=
      pow_le_pow_right (Nat.lt_of_not_ge small) (hn ▸ (show X ∈ q from subset_span (by simp)))
    have hx := mem_map_of_mem (evalRingHom (2 : ℤ)) h
    rw [Ideal.map_pow] at hx
    simp [m, map_span, span_singleton_pow] at hx
    exact bad hx

end AtiyahMacdonald.Chapter04.Exercises
