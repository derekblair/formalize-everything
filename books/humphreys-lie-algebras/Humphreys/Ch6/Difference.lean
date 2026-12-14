import Humphreys.Ch6.LocalWeights
import Humphreys.Ch6.RankOneVerma
/-! # Exercise 20.2(c). The finite difference calculation -/
namespace HumphreysCh6
open Module LieModule HumphreysCh1 HumphreysCh2 TauCeti
variable {K M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  (D A : End K M) (comm : ∀ v, D (A v) = A (D v) - (2 : K) • (D v + v))
omit [CharZero K] in
include comm in
private theorem commute_power (v : M) (n : ℕ) :
    (D^(n+1)) (A v) = A ((D^(n+1)) v) -
      (2 * ((n+1 : ℕ) : K)) • ((D^(n+1)) v + (D^n) v) := by
  induction n with
  | zero => simpa using comm v
  | succ n ih =>
    rw [pow_succ' D (n+1), mul_apply_eq_comp, ih, map_sub, map_smul, map_add, comm]
    simp only [mul_apply_eq_comp, show D ((D^n) v) = (D^(n+1)) v by
      rw [pow_succ',mul_apply_eq_comp], Nat.cast_add, Nat.cast_one]
    module

omit [CharZero K] in
include comm in
theorem difference_powers {v : M} (h : D v = 0) (s : ℕ) :
    (D^s) ((A^s) v) = ((-2 : K)^s * s.factorial) • v ∧
    ∀ r : ℕ, s < r → (D^r) ((A^s) v) = 0 := by
  have step (r : ℕ) (u : M) (he : (D^r) u = 0) (k : ℕ) (hk : r ≤ k) : (D^k) u = 0 := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm,pow_add,mul_apply_eq_comp,he,map_zero]
  induction s with
  | zero => exact ⟨by simp,fun r hr => step 1 _ (by simpa using h) r hr⟩
  | succ n ih =>
    rw [pow_succ' A, mul_apply_eq_comp, commute_power D A comm, ih.2 _ (Nat.lt_succ_self _),
      ih.1,map_zero,zero_add,zero_sub,smul_smul,← neg_smul,Nat.factorial_succ,
      Nat.cast_mul,pow_succ]
    constructor
    · congr 1
      ring
    intro r hr
    apply step (n+2) _ _ r hr
    rw [commute_power D A comm,ih.2 _ (by omega), ih.2 _ (by omega)]
    simp

include comm in
theorem difference_independent {v : M} (hv : v ≠ 0) (h : D v = 0) :
    LinearIndependent K (fun n : ℕ => (A^n) v) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hn
  let t := s.filter fun j => g j ≠ 0
  have ht : t.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,hn⟩⟩
  let n := t.max' ht
  obtain ⟨hs,hne⟩ := Finset.mem_filter.mp (t.max'_mem ht)
  have he := congrArg (D^n) hg
  rw [map_zero,map_sum,Finset.sum_eq_single_of_mem n hs] at he
  · rw [map_smul,(difference_powers D A comm h n).1] at he
    exact (smul_ne_zero (show g n ≠ 0 from hne) (smul_ne_zero
      (mul_ne_zero (pow_ne_zero n (by norm_num : (-2 : K) ≠ 0))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))) hv)) he
  · intro j hj hjn
    by_cases hz : g j = 0
    · simp [hz]
    have hj' : j < n := lt_of_le_of_ne (Finset.le_max' t j
      (Finset.mem_filter.mpr ⟨hj,hz⟩)) hjn
    rw [map_smul,(difference_powers D A comm h j).2 n hj', smul_zero]

end HumphreysCh6
