import Humphreys.Ch7.RankOneLattices
import Mathlib.Algebra.Group.ForwardDiff

namespace HumphreysCh7.RankOne
open Finset

variable {n : ℕ} {a : Fin (n+1) → ℕ}

/-- The i-th difference of the i-th binomial polynomial is one.
Each term comes from raising k times and lowering to the reflected weight. -/
private theorem reflected_dvd (h : Conditions a) (i : Fin (n+1)) : a i.rev ∣ a i := by
  have e := fwdDiff_iter_eq_sum_shift 1 (fun x : ℕ => (x.choose i.val : ℤ)) i.val (n-i.val)
  have t := fwdDiff_iter_choose (R := ℤ) 0 i.val
  simp only [Nat.add_zero] at t
  rw [t] at e
  simp only [Nat.choose_zero_right, Nat.cast_one, smul_eq_mul, mul_one] at e
  rw [← Int.natCast_dvd_natCast, ← one_mul (a i : ℤ), e, sum_mul]
  apply Finset.dvd_sum
  intro k hk
  have hk' := mem_range.mp hk
  let j : Fin (n+1) := ⟨i.val-k, by omega⟩
  have hj : j.val = i.val-k := rfl
  have hr : i.rev.val = n-i.val := by simp [Fin.rev]
  by_cases hle : j ≤ i.rev
  · have hu := (h j i (by omega)).1
    have hd := (h j i.rev hle).2
    rw [show i.val-j.val = k by omega] at hu
    rw [Nat.choose_symm_of_eq_add (b := i.val) (by omega),
      show n-j.val = n-i.val+k by omega] at hd
    have dd : a i.rev ∣ (n-i.val+k).choose i.val * (i.val.choose k * a i) :=
      hd.trans (mul_dvd_mul_left _ hu)
    have dc := Int.natCast_dvd_natCast.mpr dd
    push_cast at dc
    convert dvd_mul_of_dvd_right dc ((-1 : ℤ) ^ (i.val - k)) using 1
    ring
  · rw [Nat.choose_eq_zero_of_lt (show n-i.val+k < i.val by omega)]
    simp

/-- No choice of signs is necessary if the diagonal generators are positive. -/
theorem reflection (h : Conditions a) (i : Fin (n+1)) : a i.rev = a i :=
  Nat.dvd_antisymm (reflected_dvd h i) (by simpa using reflected_dvd h i.rev)

/-- Exercise 27.9. The coefficient equations are written without division.
The index i runs over the edges i → i+1, so b i is the printed b_(i+1). -/
theorem intermediate (h : Conditions a) (h0 : a 0 = 1) (b c : Fin n → ℕ)
    (hb : ∀ i, b i * a i.castSucc = (i.val+1) * a i.succ)
    (hc : ∀ i, c i * a i.succ = (n-i.val) * a i.castSucc) :
    a (Fin.last n) = 1 ∧ (∀ i, c i = b i.rev) ∧ ∏ i, b i = n.factorial := by
  have pos (i : Fin (n+1)) : 0 < a i :=
    Nat.pos_of_dvd_of_pos (bounds h h0 i) (Nat.choose_pos (by omega))
  have last : a (Fin.last n) = 1 := by simpa [h0] using reflection h 0
  refine ⟨last, ?_, ?_⟩
  · intro i
    apply Nat.eq_of_mul_eq_mul_right (pos i.succ)
    have hr := hb i.rev
    rw [show i.rev.castSucc = i.succ.rev by ext; simp [Fin.rev],
      show i.rev.succ = i.castSucc.rev by ext; simp [Fin.rev]; omega,
      reflection h, reflection h, show i.rev.val + 1 = n-i.val by simp [Fin.rev]; omega] at hr
    exact (hc i).trans hr.symm
  · have prod := prod_congr (s₁ := univ) rfl (fun i _ => hb i)
    rw [prod_mul_distrib, prod_mul_distrib] at prod
    have cancel : ∏ i : Fin n, a i.castSucc = ∏ i : Fin n, a i.succ := by
      have e := (Fin.prod_univ_castSucc a).symm.trans (Fin.prod_univ_succ a)
      simpa [h0, last] using e
    rw [cancel, ← Finset.prod_range (fun i => i+1), Finset.prod_range_add_one_eq_factorial] at prod
    exact Nat.eq_of_mul_eq_mul_right (Finset.prod_pos fun i _ => pos i.succ) prod


/-- The adjacent coefficients exist since the two divisibility tests
include edges of length one. -/
theorem edge_coefficients (h : Conditions a) :
    ∃ b c : Fin n → ℕ, (∀ i, b i * a i.castSucc = (i.val+1) * a i.succ) ∧
      ∀ i, c i * a i.succ = (n-i.val) * a i.castSucc := by
  have e (i : Fin n) := h i.castSucc i.succ (show i.val ≤ i.val+1 by omega)
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.add_sub_cancel_left, Nat.choose_one_right] at e
  choose b hb using fun i => (e i).1
  choose c hc using fun i => (e i).2
  exact ⟨b,c,fun i => (mul_comm _ _).trans (hb i).symm,
    fun i => (mul_comm _ _).trans (hc i).symm⟩

open TauCeti TauCeti.Sl2Std LieAlgebra

/-- Exercise 27.7 in the monomial realization. The extreme lattices
have the same reduction below the characteristic since every binomial
coefficient is a unit there. -/
theorem irreducible_below (K : Type*) [Field K] (hn : n < ringChar K) :
    LieModule.IsIrreducible K (SpecialLinear.sl (Fin 2) K) (Sl2Std K n) := by
  have nz (m : ℕ) (hm : 0 < m) (hle : m ≤ n) : (m : K) ≠ 0 :=
    fun h => (Nat.not_dvd_of_pos_of_lt hm (hle.trans_lt hn)) ((ringChar.spec K m).mp h)
  refine LieModule.IsIrreducible.mk fun N hN => ?_
  let U := N.toSubmodule
  have er : ∀ w ∈ U, raise K n w ∈ U := by
    intro w hw
    rw [← lie_slFinTwoBasis_zero]
    exact N.lie_mem hw
  have ef : ∀ w ∈ U, lower K n w ∈ U := by
    intro w hw
    rw [← lie_slFinTwoBasis_one]
    exact N.lie_mem hw
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show U ≠ ⊥ from fun h => hN ((LieSubmodule.toSubmodule_eq_bot N).mp h))
  obtain ⟨k,hk,he⟩ := exists_pow_smul_ne_zero_and_smul_eq_zero (x := raise K n) hne
    ⟨n+1, by rw [raise_pow_eq_zero, zero_smul]⟩
  simp only [Module.End.smul_def] at hk he
  let w := ((raise K n)^k) v
  have top : w = w 0 • basis K n 0 := by
    funext i
    rw [Sl2Std.smul_apply, basis_apply]
    by_cases hi : i = 0
    · simp [hi]
    rw [ite_eq_right hi, mul_zero]
    have hp : 0 < i.val := Fin.pos_of_ne_zero hi
    have h : raise K n w ⟨i.val-1, by omega⟩ = 0 := by rw [show raise K n w = 0 from he]; rfl
    rw [raise_apply, dite_eq_left (by change i.val-1 < n; omega),
      show (⟨i.val-1+1, by omega⟩ : Fin (n+1)) = i by ext; simp; omega,
      ← Nat.cast_succ] at h
    change ((i.val-1+1 : ℕ) : K) * w i = 0 at h
    rw [Nat.sub_add_cancel hp] at h
    exact (mul_eq_zero.mp h).resolve_left (nz i.val hp (by omega))
  have h0 : w 0 ≠ 0 := fun e => hk (by rw [show ((raise K n)^k) v = _ from top, e, zero_smul])
  have hw : w ∈ U := Module.End.pow_apply_mem_of_forall_mem _ er v hv
  rw [top] at hw
  have b0 := U.smul_mem (w 0)⁻¹ hw
  rw [smul_smul, inv_mul_cancel₀ h0, one_smul] at b0
  apply (LieSubmodule.toSubmodule_eq_top N).mp
  apply eq_top_iff.mpr
  rw [← (basis K n).span_eq, Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  induction i using Fin.induction with
  | zero => exact b0
  | succ i ih =>
    have e := ef _ ih
    rw [lower_basis _ (by simp), ← Nat.cast_sub (by simp)] at e
    have t := U.smul_mem ((↑(n-i.val) : K)⁻¹) e
    change ((↑(n-i.val) : K)⁻¹) • (↑(n-i.val) : K) • basis K n i.succ ∈ U at t
    rw [smul_smul, inv_mul_cancel₀ (nz _ (by omega) (by omega)), one_smul] at t
    exact t

end HumphreysCh7.RankOne
