module

public import AtiyahMacdonald.Chapter07Fields
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Basic

public section

namespace AtiyahMacdonald.Chapter07.FunctionRings

open Polynomial
noncomputable section

def gap (k : ℕ) : Subalgebra ℂ ℂ[X] where
  carrier := {p | ∀ i, 0 < i → i ≤ k → p.coeff i = 0}
  algebraMap_mem' a i hi _ := by simp [algebraMap_eq, coeff_C, hi.ne']
  add_mem' := fun hp hq i hi hk ↦ by rw [coeff_add, hp i hi hk, hq i hi hk, add_zero]
  mul_mem' := by
    intro p q hp hq i hi hk
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨a,b⟩ hab
    have he : a + b = i := Finset.mem_antidiagonal.mp hab
    change p.coeff a * q.coeff b = 0
    by_cases ha : a = 0
    · rw [hq b (by omega) (by omega), mul_zero]
    · rw [hp a (by omega) (by omega), zero_mul]

theorem mem_gap (k : ℕ) (p : ℂ[X]) : p ∈ gap k ↔
    ∀ i, 0 < i → i ≤ k → ((derivative^[i]) p).eval 0 = 0 := by
  change (∀ i, 0 < i → i ≤ k → p.coeff i = 0) ↔ _
  simp [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, Nat.descFactorial_self,
    nsmul_eq_mul, Nat.factorial_ne_zero]

theorem gap_noetherian (k : ℕ) : IsNoetherianRing (gap k) := by
  have integ {p : ℂ[X]} (hp : p ∈ gap k) : IsIntegral (gap k) p :=
    isIntegral_algebraMap (x := (⟨p,hp⟩ : gap k))
  have hx : IsIntegral (gap k) (X : ℂ[X]) := by
    apply IsIntegral.of_pow (Nat.succ_pos k)
    apply integ
    intro i _ hi
    rw [coeff_X_pow, ite_eq_right (by omega)]
  have hi : Algebra.IsIntegral (gap k) ℂ[X] := by
    constructor
    intro p
    induction p using Polynomial.induction_on' with
    | add _ _ h g => exact h.add g
    | monomial i a =>
      rw [← C_mul_X_pow_eq_monomial]
      exact (integ ((gap k).algebraMap_mem a)).mul (hx.pow i)
  have := artinTate ℂ (gap k) ℂ[X] (algebraMap ℂ (gap k)).injective
    Subtype.val_injective (.inr hi)
  exact Algebra.FiniteType.isNoetherianRing ℂ _

/-- The inner variable is w and the outer variable is z. -/
def alongAxis : Subring (Polynomial ℂ[X]) where
  carrier := {p | derivative (p.eval 0) = 0}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := fun h ↦ by simp only [Set.mem_ofPred_eq] at *; rw [eval_neg, map_neg, h, neg_zero]
  add_mem' := fun h k ↦ by simp only [Set.mem_ofPred_eq] at *; rw [eval_add, map_add, h, k, add_zero]
  mul_mem' := fun h k ↦ by simp only [Set.mem_ofPred_eq] at *; rw [eval_mul, derivative_mul, h, k]; simp

theorem mem_alongAxis (p : Polynomial ℂ[X]) : p ∈ alongAxis ↔
    ∀ n : ℕ, 0 < n → (derivative^[n]) (p.eval 0) = 0 := by
  constructor
  · intro h n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Function.iterate_succ_apply, show derivative (p.eval 0) = 0 from h]
    exact Function.iterate_fixed (map_zero derivative) m
  · exact fun h ↦ h 1 (by decide)

private def jetIdeal (n : ℕ) : Ideal alongAxis where
  carrier := {p | p.val.eval 0 = 0 ∧ ∀ i, n ≤ i → ((derivative p.val).eval 0).coeff i = 0}
  zero_mem' := by change eval _ (0 : Polynomial ℂ[X]) = _ ∧ _; simp
  add_mem' := by
    rintro p q ⟨hp,dp⟩ ⟨hq,dq⟩
    change (p.val + q.val).eval 0 = 0 ∧ ∀ i, n ≤ i →
      ((derivative (p.val + q.val)).eval 0).coeff i = 0
    simp [hp,hq]
    intro i hi
    simp [dp i hi,dq i hi]
  smul_mem' := by
    rintro p q ⟨hq,dq⟩
    change (p.val * q.val).eval 0 = 0 ∧ ∀ i, n ≤ i →
      ((derivative (p.val * q.val)).eval 0).coeff i = 0
    have hc := eq_C_of_derivative_eq_zero (show derivative (p.val.eval 0) = 0 from p.property)
    constructor
    · rw [eval_mul,hq,mul_zero]
    intro i hi
    rw [derivative_mul, eval_add, eval_mul, eval_mul, hq, mul_zero, zero_add, hc, coeff_C_mul, dq i hi, mul_zero]

theorem axis_not_noetherian : ¬ IsNoetherianRing alongAxis := by
  intro h
  have hm : Monotone jetIdeal := fun _ _ hab _ hp ↦
    ⟨hp.1,fun i hi ↦ hp.2 i (hab.trans hi)⟩
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr h ⟨jetIdeal,hm⟩
  let p : alongAxis := ⟨C (X ^ n) * X, show derivative (eval 0 (C (X ^ n) * X)) = 0 by simp⟩
  have hp : (derivative p.val).eval 0 = X ^ n := by simp [p,derivative_mul]
  have hmem : p ∈ jetIdeal (n+1) :=
    ⟨by simp [p], fun i hi ↦ by rw [hp, coeff_X_pow, ite_eq_right (by omega)]⟩
  have he : jetIdeal n = jetIdeal (n+1) := hn _ (by omega)
  rw [← he] at hmem
  have bad := hmem.2 n le_rfl
  simp [hp] at bad

end
end AtiyahMacdonald.Chapter07.FunctionRings
