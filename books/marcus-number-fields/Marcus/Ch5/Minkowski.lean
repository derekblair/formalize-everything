import Mathlib
import Marcus.Ch5.Defs
import Marcus.Ch5.ClassGroup

/-!
# Marcus, Chapter 5 — Minkowski's theorem and its consequences

* `T36`: Minkowski's convex body theorem for an `n`-dimensional lattice in `ℝⁿ`;
* `T36.C1`, `T36.C2`: the bound `(4/π)^s ‖I‖ √|d|` and the corresponding ideal in every class;
* `T37`, `T37.C1`: the sharper bound `(n!/nⁿ) (4/π)^s ‖I‖ √|d|`;
* `T37.C2`: the lower bound for `|d|`, `|d| > 1` for `K ≠ ℚ`, and a ramified prime.
-/

open NumberField NumberField.InfinitePlace Module MeasureTheory
open scoped nonZeroDivisors Real

namespace Marcus

/-- **`T36`** — Marcus, Theorem 36 (Minkowski), p. 95.
Let `L ⊆ ℝⁿ` be an `n`-dimensional lattice with covolume `V` and `X ⊆ ℝⁿ` centrally symmetric and
convex. If `vol(X) > 2ⁿ V` then `X` contains a nonzero point of `L`; if `X` is compact (and
`n ≥ 1`), `vol(X) ≥ 2ⁿ V` suffices. Boundedness of `X` is not needed. -/
theorem T36 {n : ℕ} (L : Submodule ℤ (Fin n → ℝ)) (hL : C5.D3.IsLattice L n)
    (X : Set (Fin n → ℝ)) (hsymm : C5.D4.CentrallySymmetric X) (hconv : Convex ℝ X) :
    (2 ^ n * ENNReal.ofReal (ZLattice.covolume L) < volume X → ∃ x ∈ L, x ≠ 0 ∧ x ∈ X) ∧
    (0 < n → IsCompact X → 2 ^ n * ENNReal.ofReal (ZLattice.covolume L) ≤ volume X →
      ∃ x ∈ L, x ≠ 0 ∧ x ∈ X) := by
  classical
  obtain ⟨v, hv, rfl⟩ := hL
  let b : Basis (Fin n) ℝ (Fin n → ℝ) :=
    Basis.mk hv (by rw [hv.span_eq_top_of_card_eq_finrank' (by simp)])
  have hb : (b : Fin n → (Fin n → ℝ)) = v := Basis.coe_mk hv _
  rw [← hb]
  have fund := ZSpan.isAddFundamentalDomain' b (volume : Measure (Fin n → ℝ))
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range b)); infer_instance
  have hF : volume (ZSpan.fundamentalDomain b) =
      ENNReal.ofReal (ZLattice.covolume (Submodule.span ℤ (Set.range b))) := by
    rw [ZSpan.volume_fundamentalDomain, C5.D3.covolume]
  have hfin : finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
  constructor
  · intro h
    obtain ⟨⟨x, hx⟩, hx0, hxX⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      fund hsymm hconv (by rwa [hF, hfin, mul_comm])
    exact ⟨x, hx, fun h0 => hx0 (Subtype.ext h0), hxX⟩
  · intro hn hcpt h
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨⟨x, hx⟩, hx0, hxX⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
      fund hsymm hconv hcpt (by rwa [hF, hfin, mul_comm])
    exact ⟨x, hx, fun h0 => hx0 (Subtype.ext h0), hxX⟩

variable (K : Type*) [Field K] [NumberField K]

/-- **`T37`** — Marcus, Theorem 37 (p. 97).
Every nonzero ideal `I` of `𝓞 K` contains `α ≠ 0` with
`|N(α)| ≤ (n!/nⁿ) (4/π)^s ‖I‖ √|d_K|`. -/
theorem T37 (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ∃ α ∈ I, α ≠ 0 ∧ |(Algebra.norm ℤ α : ℝ)| ≤
      (finrank ℚ K).factorial / (finrank ℚ K : ℝ) ^ (finrank ℚ K) *
        (4 / π) ^ nrComplexPlaces K * Ideal.absNorm I * √|(discr K : ℝ)| :=
  Aux.ch5.exists_ne_zero_mem_ideal_norm_le K I hI

/-- **`T36.C1`** — Marcus, Theorem 36, Corollary 1 (p. 96).
Every nonzero ideal `I` of `𝓞 K` contains `α ≠ 0` with `|N(α)| ≤ (4/π)^s ‖I‖ √|d_K|`. -/
theorem T36.C1 (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ∃ α ∈ I, α ≠ 0 ∧ |(Algebra.norm ℤ α : ℝ)| ≤
      (4 / π) ^ nrComplexPlaces K * Ideal.absNorm I * √|(discr K : ℝ)| := by
  obtain ⟨α, hα, h0, hle⟩ := T37 K I hI
  refine ⟨α, hα, h0, hle.trans ?_⟩
  have hpos : (0 : ℝ) < (finrank ℚ K : ℝ) ^ (finrank ℚ K) :=
    pow_pos (Nat.cast_pos.mpr Module.finrank_pos) _
  have h1 : ((finrank ℚ K).factorial : ℝ) / (finrank ℚ K : ℝ) ^ (finrank ℚ K) ≤ 1 := by
    rw [div_le_one hpos]
    exact_mod_cast Nat.factorial_le_pow _
  have h2 : 0 ≤ (4 / π) ^ nrComplexPlaces K * (Ideal.absNorm I : ℝ) * √|(discr K : ℝ)| := by
    positivity
  calc _ = ((finrank ℚ K).factorial : ℝ) / (finrank ℚ K : ℝ) ^ (finrank ℚ K) *
        ((4 / π) ^ nrComplexPlaces K * Ideal.absNorm I * √|(discr K : ℝ)|) := by ring
    _ ≤ 1 * ((4 / π) ^ nrComplexPlaces K * Ideal.absNorm I * √|(discr K : ℝ)|) :=
        mul_le_mul_of_nonneg_right h1 h2
    _ = _ := one_mul _

/-- **`T36.C2`** — Marcus, Theorem 36, Corollary 2 (p. 96).
Every ideal class of `𝓞 K` contains a nonzero integral ideal `J` with `‖J‖ ≤ (4/π)^s √|d_K|`. -/
theorem T36.C2 (C : ClassGroup (𝓞 K)) :
    ∃ J : (Ideal (𝓞 K))⁰, ClassGroup.mk0 J = C ∧
      (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) ≤ (4 / π) ^ nrComplexPlaces K * √|(discr K : ℝ)| :=
  (T35.C1 K _ fun I hI => by
    obtain ⟨α, hα, h0, hle⟩ := T36.C1 K I hI
    exact ⟨α, hα, h0, hle.trans_eq (by ring)⟩).1 C

/-- **`T37.C1`** — Marcus, Theorem 37, Corollary 1 (p. 98).
Every ideal class of `𝓞 K` contains a nonzero integral ideal `J` with
`‖J‖ ≤ (n!/nⁿ) (4/π)^s √|d_K|`. -/
theorem T37.C1 (C : ClassGroup (𝓞 K)) :
    ∃ J : (Ideal (𝓞 K))⁰, ClassGroup.mk0 J = C ∧
      (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) ≤
        (finrank ℚ K).factorial / (finrank ℚ K : ℝ) ^ (finrank ℚ K) *
          (4 / π) ^ nrComplexPlaces K * √|(discr K : ℝ)| :=
  (T35.C1 K _ fun I hI => by
    obtain ⟨α, hα, h0, hle⟩ := T37 K I hI
    exact ⟨α, hα, h0, hle.trans_eq (by ring)⟩).1 C

namespace Aux.ch5

/-- The lower bound `(4/9) (3π/4)^n ≤ n^{2n} / ((4/π)^n (n!)²)` for `n ≥ 2` (the sequence used by
Mathlib for `NumberField.abs_discr_ge`). -/
theorem seq_ge : ∀ n : ℕ, 2 ≤ n →
    (4 / 9 : ℝ) * (3 * π / 4) ^ n ≤
      (n : ℝ) ^ (n * 2) / ((4 / π) ^ n * (n.factorial : ℝ) ^ 2) := by
  let a : ℕ → ℝ := fun n => (n : ℝ) ^ (n * 2) / ((4 / π) ^ n * (n.factorial : ℝ) ^ 2)
  show ∀ n, 2 ≤ n → (4 / 9 : ℝ) * (3 * π / 4) ^ n ≤ a n
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact le_of_eq <| by simp [a, Nat.factorial_two]; field
  | succ m _ h_m =>
      suffices (3 : ℝ) ≤ (1 + 1 / m : ℝ) ^ (2 * m) by
        convert_to _ ≤ (a m) * (1 + 1 / m : ℝ) ^ (2 * m) / (4 / π)
        · simp_rw [a, add_mul, one_mul, pow_succ, Nat.factorial_succ]
          field_simp
          simp [field, div_pow]
          ring
        · rw [_root_.le_div_iff₀ (by positivity), pow_succ]
          convert (mul_le_mul h_m this (by positivity) (by positivity)) using 1
          field
      refine le_trans (le_of_eq (by simp [field]; norm_num)) (one_add_mul_le_pow ?_ (2 * m))
      exact le_trans (by simp : (-2 : ℝ) ≤ 0) (by positivity)

end Aux.ch5

/-- **`T37.C2`** — Marcus, Theorem 37, Corollary 2 (p. 98).
If `[K : ℚ] = n > 1` then `|d_K| ≥ (π/4)^{2s} (nⁿ/n!)²`, this bound exceeds `1`, and some rational
prime `p` ramifies in `𝓞 K` (a prime `Q` of `𝓞 K` over `p` has `e(Q|p) > 1`). -/
theorem T37.C2 (hK : 1 < finrank ℚ K) :
    (π / 4) ^ (2 * nrComplexPlaces K) *
        ((finrank ℚ K : ℝ) ^ finrank ℚ K / (finrank ℚ K).factorial) ^ 2 ≤ |(discr K : ℝ)| ∧
    1 < (π / 4) ^ (2 * nrComplexPlaces K) *
        ((finrank ℚ K : ℝ) ^ finrank ℚ K / (finrank ℚ K).factorial) ^ 2 ∧
    ∃ p : ℕ, p.Prime ∧ ∃ Q : Ideal (𝓞 K), Q.IsPrime ∧ Q.LiesOver (Ideal.span {(p : ℤ)}) ∧
      1 < Q.ramificationIdx ℤ := by
  have hid : (π / 4) ^ (2 * nrComplexPlaces K) *
        ((finrank ℚ K : ℝ) ^ finrank ℚ K / (finrank ℚ K).factorial) ^ 2 =
      (finrank ℚ K : ℝ) ^ (2 * finrank ℚ K) / ((4 / π) ^ (2 * nrComplexPlaces K) *
        ((finrank ℚ K).factorial : ℝ) ^ 2) := by
    have hf : ((finrank ℚ K).factorial : ℝ) ≠ 0 := by positivity
    rw [div_pow ((finrank ℚ K : ℝ) ^ finrank ℚ K) _ 2, ← pow_mul, mul_comm (finrank ℚ K) 2,
      div_pow (4 : ℝ) π, div_pow π 4]
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hid]
    exact_mod_cast abs_discr_ge' K
  · rw [hid]
    have h2s : 2 * nrComplexPlaces K ≤ finrank ℚ K := by
      rw [← card_add_two_mul_card_eq_rank]
      exact Nat.le_add_left _ _
    have hseq := Aux.ch5.seq_ge (finrank ℚ K) hK
    have hmono : (finrank ℚ K : ℝ) ^ (finrank ℚ K * 2) /
        ((4 / π) ^ finrank ℚ K * ((finrank ℚ K).factorial : ℝ) ^ 2) ≤
        (finrank ℚ K : ℝ) ^ (2 * finrank ℚ K) / ((4 / π) ^ (2 * nrComplexPlaces K) *
          ((finrank ℚ K).factorial : ℝ) ^ 2) := by
      rw [mul_comm (finrank ℚ K) 2]
      gcongr
      exact (one_le_div Real.pi_pos).2 Real.pi_le_four
    have hbase : (1 : ℝ) < (4 / 9 : ℝ) * (3 * π / 4) ^ finrank ℚ K := by
      calc (1 : ℝ) < (4 / 9) * (3 * π / 4) ^ 2 := by nlinarith [Real.pi_gt_three]
        _ ≤ (4 / 9 : ℝ) * (3 * π / 4) ^ finrank ℚ K := by
          gcongr
          · linarith [Real.pi_gt_three]
          · exact hK
    linarith
  · obtain ⟨p, hp, hnot⟩ :=
      NumberField.exists_not_isUnramifiedIn (K := K) (𝒪 := 𝓞 K) (by omega)
    refine ⟨p, hp, ?_⟩
    by_contra hcon
    push Not at hcon
    apply hnot
    rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
    intro Q _ hQp
    have h1 := hcon Q inferInstance hQp
    have h0 : 0 < Q.ramificationIdx ℤ := Ideal.ramificationIdx_pos (q := Q) (R := ℤ)
    omega

end Marcus
