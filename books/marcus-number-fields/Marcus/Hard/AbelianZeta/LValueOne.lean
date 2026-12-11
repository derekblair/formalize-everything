import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import TauCeti.NumberTheory.LSeries.BoundaryConvergence.DirichletEulerProduct
import TauCeti.NumberTheory.DirichletCharacter.GaussSum
import TauCeti.Data.ZMod.Count

/-!
# Marcus, Chapter 7: the value `L(1, χ)` of a primitive character (Theorems 45 and 46)

For a primitive Dirichlet character `χ` of conductor `f > 1`, with `ω = e^{2πi/f}` and the Gauss
sum `τ(χ) = ∑_{k=1}^{f} χ(k) ω^k`:

* `Marcus.T45.a`: `L(1, χ) = -(τ(χ)/f) ∑_{x=1}^{f-1} χ̄(x) log (1 - ω^{-x})` (principal log);
* `Marcus.T45.b`: the same value is the sum of the ordered series `∑ χ(n)/n`;
* `Marcus.T45.c`: `log (1 - e^{∓iθ}) = log (2 sin (θ/2)) ± i (π - θ)/2` for `0 < θ < 2π`;
* `Marcus.T46.a`, `Marcus.T46.b`: the even and odd finite formulas.

The proof is Abel summation: for `0 < r < 1` the finite Fourier expansion of `χ` turns
`∑ χ(n) rⁿ/n` into a finite combination of `-log (1 - r ω^a)`; letting `r → 1⁻`, Abel's limit
theorem (Mathlib) and the ordered convergence of `∑ χ(n)/n` to `L(1, χ)` (TauCeti) identify the
left side, and continuity of the principal logarithm off the negative real axis the right side.
-/

open Complex Filter Finset
open scoped Real Topology ComplexConjugate

namespace Marcus

namespace Aux.hard_zeta

variable {N : ℕ} [NeZero N]

/-- The standard additive character of `ZMod N` at a natural number `x` is `exp (2πi/N) ^ x`. -/
theorem stdAddChar_natCast (x : ℕ) :
    ZMod.stdAddChar (x : ZMod N) = cexp (2 * π * I / N) ^ x := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast, ← Complex.exp_nat_mul]
  congr 1
  ring

theorem norm_stdAddChar (a : ZMod N) : ‖ZMod.stdAddChar a‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

/-- A complex number of norm one other than `1` has real part `< 1`. -/
theorem re_lt_one_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) (h1 : w ≠ 1) : w.re < 1 := by
  by_contra h
  push Not at h
  have hsq : w.re * w.re + w.im * w.im = 1 := by
    have := Complex.sq_norm w
    rw [hw, Complex.normSq_apply] at this
    linarith
  have hre : w.re = 1 := by nlinarith [sq_nonneg w.im]
  have him : w.im = 0 := by
    have : w.im * w.im = 0 := by rw [hre] at hsq; linarith
    exact mul_self_eq_zero.mp this
  exact h1 (Complex.ext (by simpa using hre) (by simpa using him))

/-- `1 - ω` lies in the slit plane when `ω` has norm one and `ω ≠ 1`. -/
theorem one_sub_mem_slitPlane {w : ℂ} (hw : ‖w‖ = 1) (h1 : w ≠ 1) : 1 - w ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  left
  simp only [sub_re, one_re]
  linarith [re_lt_one_of_norm_eq_one hw h1]

/-- A primitive character of level `N > 1` is not the trivial character. -/
theorem ne_one_of_isPrimitive {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (hN : 1 < N) :
    χ ≠ 1 := by
  rintro rfl
  rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hχ
  omega

/-- **Finite Fourier expansion of a primitive character.**
`χ(n) τ(χ⁻¹) = ∑_a χ⁻¹(a) e(a)ⁿ`. -/
theorem mul_gaussSum_inv_eq_sum {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (n : ℕ) :
    χ n * gaussSum χ⁻¹ ZMod.stdAddChar =
      ∑ a : ZMod N, χ⁻¹ a * ZMod.stdAddChar a ^ n := by
  have h := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ.inv (n : ZMod N)
  rw [inv_inv] at h
  rw [← h, gaussSum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [AddChar.mulShift_apply, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]

/-- The ordered partial sums `∑_{i < n} χ(i)/i` converge to `L(1, χ)` for `χ ≠ 1`. -/
theorem tendsto_range_sum_div {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    Tendsto (fun n ↦ ∑ i ∈ range n, χ i / (i : ℂ)) atTop (𝓝 (χ.LFunction 1)) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  refine (χ.tendsto_sum_Icc_div_LFunction_one hχ).congr fun K ↦ ?_
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, div_zero, add_zero]
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr (by simp) fun i _ ↦ ?_
  rw [add_comm 1 i]

/-- For `‖z‖ < 1`, `τ(χ⁻¹) ∑ χ(n) zⁿ/n = ∑_a χ⁻¹(a) (-log (1 - e(a) z))`. -/
theorem hasSum_gaussSum_mul {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {z : ℂ}
    (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ gaussSum χ⁻¹ ZMod.stdAddChar * (χ n / n * z ^ n))
      (∑ a : ZMod N, χ⁻¹ a * -log (1 - ZMod.stdAddChar a * z)) := by
  have h (a : ZMod N) : HasSum (fun n : ℕ ↦ χ⁻¹ a * ((ZMod.stdAddChar a * z) ^ n / n))
      (χ⁻¹ a * -log (1 - ZMod.stdAddChar a * z)) := by
    refine (hasSum_taylorSeries_neg_log ?_).mul_left _
    rwa [norm_mul, norm_stdAddChar, one_mul]
  convert hasSum_sum (s := Finset.univ) fun a _ ↦ h a using 1
  funext n
  have hterm (a : ZMod N) : χ⁻¹ a * ((ZMod.stdAddChar a * z) ^ n / n) =
      χ⁻¹ a * ZMod.stdAddChar a ^ n * (z ^ n / n) := by
    rw [mul_pow]; ring
  simp_rw [hterm]
  rw [← Finset.sum_mul, ← mul_gaussSum_inv_eq_sum hχ n]
  ring

/-- **Core identity.** For primitive `χ` of level `N > 1`,
`τ(χ⁻¹) L(1, χ) = ∑_a χ⁻¹(a) (-log (1 - e(a)))`. -/
theorem gaussSum_inv_mul_LFunction_one {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hN : 1 < N) :
    gaussSum χ⁻¹ ZMod.stdAddChar * χ.LFunction 1 =
      ∑ a : ZMod N, χ⁻¹ a * -log (1 - ZMod.stdAddChar a) := by
  have hχ1 := ne_one_of_isPrimitive hχ hN
  have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr (by omega)
  set F : Filter ℂ := (𝓝[<] (1 : ℝ)).map ofReal with hF
  have hA := (Complex.tendsto_tsum_powerSeries_nhdsWithin_lt (tendsto_range_sum_div hχ1)).const_mul
    (gaussSum χ⁻¹ ZMod.stdAddChar)
  -- On the filter, the power series is the finite logarithmic combination.
  have heq : ∀ᶠ z in F, gaussSum χ⁻¹ ZMod.stdAddChar * ∑' n : ℕ, χ n / n * z ^ n =
      ∑ a : ZMod N, χ⁻¹ a * -log (1 - ZMod.stdAddChar a * z) := by
    rw [hF, Filter.eventually_map]
    filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with x hx
    have hz : ‖(x : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨hx.1, hx.2⟩
    rw [← tsum_mul_left]
    exact (hasSum_gaussSum_mul hχ hz).tsum_eq
  -- The finite combination is continuous at `1`, term by term.
  have hF1 : F ≤ 𝓝 1 := by
    rw [hF]
    calc (𝓝[<] (1 : ℝ)).map ofReal ≤ (𝓝 (1 : ℝ)).map ofReal :=
          Filter.map_mono nhdsWithin_le_nhds
      _ ≤ 𝓝 ((1 : ℝ) : ℂ) := Complex.continuous_ofReal.continuousAt
      _ = 𝓝 1 := by rw [Complex.ofReal_one]
  have hB : Tendsto (fun z ↦ ∑ a : ZMod N, χ⁻¹ a * -log (1 - ZMod.stdAddChar a * z)) F
      (𝓝 (∑ a : ZMod N, χ⁻¹ a * -log (1 - ZMod.stdAddChar a))) := by
    refine tendsto_finsetSum _ fun a _ ↦ ?_
    by_cases ha : χ⁻¹ a = 0
    · simp only [ha, zero_mul]
      exact tendsto_const_nhds
    · have ha0 : a ≠ 0 := by
        rintro rfl
        exact ha (MulChar.map_zero _)
      have hne : ZMod.stdAddChar a ≠ 1 := by
        intro h
        apply ha0
        apply ZMod.injective_stdAddChar
        rw [h, AddChar.map_zero_eq_one]
      have hslit := one_sub_mem_slitPlane (norm_stdAddChar a) hne
      have hc : ContinuousAt (fun z : ℂ ↦ χ⁻¹ a * -log (1 - ZMod.stdAddChar a * z)) 1 := by
        refine continuousAt_const.mul (ContinuousAt.neg (ContinuousAt.clog ?_ ?_))
        · fun_prop
        · simpa using hslit
      have := hc.tendsto.mono_left hF1
      simpa using this
  have : F.NeBot := by rw [hF]; infer_instance
  exact tendsto_nhds_unique (hA.congr' heq) hB

/-- A sum over `ZMod N` of a function vanishing at `0` is the sum over `1 ≤ x ≤ N - 1`. -/
theorem sum_zmod_eq_sum_Icc {M : Type*} [AddCommMonoid M] (g : ZMod N → M) (hg : g 0 = 0) :
    ∑ a : ZMod N, g a = ∑ x ∈ Icc 1 (N - 1), g x := by
  have h1 : ∑ a : ZMod N, g a = ∑ x ∈ range N, g x := by
    rw [← ZMod.sum_val_eq_sum_range (fun x : ℕ ↦ g x)]
    simp only [ZMod.natCast_zmod_val]
  rw [h1]
  symm
  apply Finset.sum_subset
  · intro x hx
    simp only [Finset.mem_Icc] at hx
    simp only [Finset.mem_range]
    have := NeZero.pos N
    omega
  · intro x hx hx'
    simp only [Finset.mem_range] at hx
    simp only [Finset.mem_Icc, not_and_or, not_le] at hx'
    have : x = 0 := by omega
    subst this
    simpa using hg

/-- Marcus's Gauss sum `τ(χ) = ∑_{k=1}^{N} χ(k) ω^k` is Mathlib's `gaussSum χ ZMod.stdAddChar`. -/
theorem gaussSum_eq_sum_Icc (χ : DirichletCharacter ℂ N) (hN : 1 < N) :
    gaussSum χ ZMod.stdAddChar = ∑ k ∈ Icc 1 N, χ k * cexp (2 * π * I / N) ^ k := by
  have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr (by omega)
  rw [gaussSum, sum_zmod_eq_sum_Icc _ (by rw [MulChar.map_zero, zero_mul])]
  have hN' : Icc 1 N = insert N (Icc 1 (N - 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hN', Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  simp only [ZMod.natCast_self, MulChar.map_zero, zero_mul, zero_add, stdAddChar_natCast]

/-- The core identity in the normalization `L(1, χ) = -(τ(χ)/N) ∑_a χ⁻¹(a) log (1 - e(a)⁻¹)`. -/
theorem LFunction_one_eq_neg_div_mul_sum {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hN : 1 < N) :
    χ.LFunction 1 = -(gaussSum χ ZMod.stdAddChar / N) *
      ∑ a : ZMod N, χ⁻¹ a * log (1 - (ZMod.stdAddChar a)⁻¹) := by
  have hcore := gaussSum_inv_mul_LFunction_one hχ hN
  have hprod := DirichletCharacter.gaussSum_mul_gaussSum_inv_eq_neg_one_mul_card_of_isPrimitive hχ
    (ZMod.isPrimitive_stdAddChar N)
  rw [ZMod.card] at hprod
  have hsq : χ (-1) * χ (-1) = 1 := by rw [← map_mul, neg_one_mul, neg_neg, map_one]
  have hinv : (χ (-1))⁻¹ = χ (-1) := inv_eq_of_mul_eq_one_right hsq
  have hc : χ (-1) ≠ 0 := left_ne_zero_of_mul_eq_one hsq
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  -- reindex by `a ↦ -a`
  have hre : ∑ a : ZMod N, χ⁻¹ a * -log (1 - ZMod.stdAddChar a) =
      -(χ (-1) * ∑ a : ZMod N, χ⁻¹ a * log (1 - (ZMod.stdAddChar a)⁻¹)) := by
    rw [← Equiv.sum_comp (Equiv.neg (ZMod N)), Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Equiv.neg_apply, AddChar.map_neg_eq_inv]
    have : χ⁻¹ (-a) = χ (-1) * χ⁻¹ a := by
      rw [neg_eq_neg_one_mul, map_mul, MulChar.inv_apply_eq_inv' χ (-1), hinv]
    rw [this]
    ring
  set S := ∑ a : ZMod N, χ⁻¹ a * log (1 - (ZMod.stdAddChar a)⁻¹)
  have h2 : χ (-1) * N * χ.LFunction 1 = -(gaussSum χ ZMod.stdAddChar * χ (-1) * S) := by
    rw [← hprod]
    calc gaussSum χ ZMod.stdAddChar * gaussSum χ⁻¹ ZMod.stdAddChar * χ.LFunction 1
        = gaussSum χ ZMod.stdAddChar * (gaussSum χ⁻¹ ZMod.stdAddChar * χ.LFunction 1) := by ring
      _ = _ := by rw [hcore, hre]; ring
  apply mul_left_cancel₀ (mul_ne_zero hc hN0)
  rw [h2]
  field_simp

end Aux.hard_zeta

open Aux.hard_zeta in
/-- **`T45`** — Marcus, Theorem 45 (p. 142).
Main formula: for a primitive Dirichlet character `χ` of conductor `f > 1`, with `ω = e^{2πi/f}` and
`τ(χ) = ∑_{k=1}^{f} χ(k) ω^k`: `L(1, χ) = -(τ(χ)/f) ∑_{x=1}^{f-1} χ̄(x) log (1 - ω^{-x})`,
`log` the principal branch. -/
theorem T45.a {f : ℕ} [NeZero f] (hf : 1 < f) (χ : DirichletCharacter ℂ f) (hχ : χ.IsPrimitive) :
    χ.LFunction 1 =
      -((∑ k ∈ Icc 1 f, χ k * cexp (2 * π * I / f) ^ k) / f) *
        ∑ x ∈ Icc 1 (f - 1), conj (χ x) * log (1 - cexp (2 * π * I / f) ^ (-(x : ℤ))) := by
  have : Nontrivial (ZMod f) := ZMod.nontrivial_iff.mpr (by omega)
  rw [← gaussSum_eq_sum_Icc χ hf, LFunction_one_eq_neg_div_mul_sum hχ hf,
    sum_zmod_eq_sum_Icc _ (by rw [MulChar.map_zero, zero_mul])]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [stdAddChar_natCast, starRingEnd_apply, MulChar.star_apply', zpow_neg, zpow_natCast]

open Aux.hard_zeta in
/-- **`T45`** — Marcus, Theorem 45 (p. 142).
Series form: the ordered partial sums `∑_{n=1}^{K} χ(n)/n` of Marcus's series for `L(1, χ)`
converge to
`-(τ(χ)/f) ∑_{x=1}^{f-1} χ̄(x) log (1 - ω^{-x})`. -/
theorem T45.b {f : ℕ} [NeZero f] (hf : 1 < f) (χ : DirichletCharacter ℂ f) (hχ : χ.IsPrimitive) :
    Tendsto (fun K : ℕ ↦ ∑ n ∈ Icc 1 K, χ n / (n : ℂ)) atTop
      (𝓝 (-((∑ k ∈ Icc 1 f, χ k * cexp (2 * π * I / f) ^ k) / f) *
        ∑ x ∈ Icc 1 (f - 1), conj (χ x) * log (1 - cexp (2 * π * I / f) ^ (-(x : ℤ))))) := by
  rw [← T45.a hf χ hχ]
  exact χ.tendsto_sum_Icc_div_LFunction_one (ne_one_of_isPrimitive hχ hf)

namespace Aux.hard_zeta

/-- `log (1 - e^{∓iθ}) = log (2 sin (θ/2)) ± i(π - θ)/2` for `0 < θ < 2π`; `σ = ±1` is the sign of
the exponent's conjugation. -/
theorem log_one_sub_exp_aux {θ : ℝ} (h0 : 0 < θ) (h2 : θ < 2 * π) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    log (1 - cexp (-((σ * θ : ℝ) * I))) =
      (Real.log (2 * Real.sin (θ / 2)) : ℂ) + ((σ * ((π - θ) / 2) : ℝ) : ℂ) * I := by
  have hs : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hexp : 1 - cexp (-((σ * θ : ℝ) * I)) =
      cexp ((Real.log (2 * Real.sin (θ / 2)) : ℂ) + ((σ * ((π - θ) / 2) : ℝ) : ℂ) * I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by positivity),
      show -((σ * θ : ℝ) * I) = ((-(σ * θ) : ℝ) : ℂ) * I by push_cast; ring]
    obtain ⟨t, rfl⟩ : ∃ t, θ = 2 * t := ⟨θ / 2, by ring⟩
    have ht : 2 * t / 2 = t := by ring
    have hφ : σ * ((π - 2 * t) / 2) = σ * (π / 2 - t) := by ring
    rw [ht, hφ]
    apply Complex.ext
    · simp only [sub_re, one_re, Complex.exp_ofReal_mul_I_re, Complex.re_ofReal_mul]
      rcases hσ with rfl | rfl
      · simp only [one_mul, Real.cos_neg, Real.cos_pi_div_two_sub, Real.cos_two_mul,
          Real.cos_sq']
        ring
      · simp only [neg_mul, one_mul, neg_neg, Real.cos_neg, Real.cos_pi_div_two_sub,
          Real.cos_two_mul, Real.cos_sq']
        ring
    · simp only [sub_im, one_im, Complex.exp_ofReal_mul_I_im, Complex.im_ofReal_mul]
      rcases hσ with rfl | rfl
      · simp only [one_mul, Real.sin_neg, Real.sin_pi_div_two_sub, Real.sin_two_mul]
        ring
      · simp only [neg_mul, one_mul, neg_neg, Real.sin_neg, Real.sin_pi_div_two_sub,
          Real.sin_two_mul]
        ring
  rw [hexp, Complex.log_exp]
  · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, zero_add]
    rcases hσ with rfl | rfl <;> nlinarith [Real.pi_pos]
  · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, zero_add]
    rcases hσ with rfl | rfl <;> nlinarith [Real.pi_pos]

/-- For `1 ≤ x ≤ f - 1`, `log (1 - ω^{-x}) = log (2 sin (πx/f)) + i (π/2 - πx/f)`. -/
theorem log_one_sub_omega_zpow {f x : ℕ} (hx1 : 1 ≤ x) (hxf : x < f) :
    log (1 - cexp (2 * π * I / f) ^ (-(x : ℤ))) =
      (Real.log (2 * Real.sin (π * x / f)) : ℂ) + ((π / 2 - π * x / f : ℝ) : ℂ) * I := by
  have hf : (0 : ℝ) < f := by exact_mod_cast (show 0 < f by omega)
  have hθ0 : 0 < 2 * π * x / f := by
    have : (0 : ℝ) < x := by exact_mod_cast hx1
    positivity
  have hθ2 : 2 * π * x / f < 2 * π := by
    rw [div_lt_iff₀ hf]
    have : (x : ℝ) < f := by exact_mod_cast hxf
    nlinarith [Real.pi_pos]
  have h := log_one_sub_exp_aux hθ0 hθ2 1 (Or.inl rfl)
  have e1 : 2 * π * (x : ℝ) / f / 2 = π * x / f := by ring
  have e2 : (1 : ℝ) * ((π - 2 * π * x / f) / 2) = π / 2 - π * x / f := by ring
  rw [e1, e2] at h
  have hz : cexp (2 * π * I / f) ^ (-(x : ℤ)) = cexp (-(((1 : ℝ) * (2 * π * x / f) : ℝ) * I)) := by
    rw [← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  rw [hz, h]

/-- Reflection `x ↦ f - x` on `{1, …, f - 1}`. -/
theorem sum_Icc_reflect {M : Type*} [AddCommMonoid M] (f : ℕ) (g : ℕ → M) :
    ∑ x ∈ Icc 1 (f - 1), g x = ∑ x ∈ Icc 1 (f - 1), g (f - x) := by
  refine Finset.sum_nbij' (fun x ↦ f - x) (fun x ↦ f - x) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_Icc] at hx ⊢
    omega
  · intro x hx
    simp only [Finset.mem_Icc] at hx ⊢
    omega
  · intro x hx
    simp only [Finset.mem_Icc] at hx
    omega
  · intro x hx
    simp only [Finset.mem_Icc] at hx
    omega
  · intro x hx
    simp only [Finset.mem_Icc] at hx
    congr 1
    omega

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- `χ̄(f - x) = χ(-1) χ̄(x)` for `x ≤ f`. -/
theorem conj_apply_sub {χ : DirichletCharacter ℂ N} {x : ℕ} (hx : x ≤ N) :
    conj (χ ((N - x : ℕ) : ZMod N)) = conj (χ (-1)) * conj (χ x) := by
  rw [Nat.cast_sub hx, ZMod.natCast_self, zero_sub, neg_eq_neg_one_mul, map_mul, map_mul]

/-- `∑_{x=1}^{N-1} χ̄(x) = 0` for `χ ≠ 1`. -/
theorem sum_Icc_conj_eq_zero {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    ∑ x ∈ Icc 1 (N - 1), conj (χ x) = 0 := by
  have hN : 1 < N := by
    by_contra h
    exact hχ (χ.level_one' (by have := NeZero.pos N; omega))
  have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr (by omega)
  have h := MulChar.sum_eq_zero_of_ne_one (inv_ne_one.mpr hχ)
  rw [sum_zmod_eq_sum_Icc _ (MulChar.map_zero _)] at h
  rw [← h]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [starRingEnd_apply, MulChar.star_apply']

end Aux.hard_zeta

/-- **`T45`** — Marcus, Theorem 45 (p. 142).
Logarithm identity: for `0 < θ < 2π`, `log (1 - e^{-iθ}) = log (2 sin (θ/2)) + i(π - θ)/2` and
`log (1 - e^{iθ}) = log (2 sin (θ/2)) - i(π - θ)/2` (principal branch). -/
theorem T45.c {θ : ℝ} (h0 : 0 < θ) (h2 : θ < 2 * π) :
    log (1 - cexp (-(θ * I))) = (Real.log (2 * Real.sin (θ / 2)) : ℂ) + ((π - θ) / 2 : ℝ) * I ∧
    log (1 - cexp (θ * I)) = (Real.log (2 * Real.sin (θ / 2)) : ℂ) - ((π - θ) / 2 : ℝ) * I := by
  constructor
  · have h := Aux.hard_zeta.log_one_sub_exp_aux h0 h2 1 (Or.inl rfl)
    simpa using h
  · have h := Aux.hard_zeta.log_one_sub_exp_aux h0 h2 (-1) (Or.inr rfl)
    simp only [neg_mul, one_mul, ofReal_neg, neg_neg] at h
    rw [h]
    ring

open Aux.hard_zeta in
/-- **`T46`** — Marcus, Theorem 46 (p. 144).
Even case: for a primitive even character `χ` of conductor `f > 1`,
`L(1, χ) = -(τ(χ)/f) ∑_{x=1}^{f-1} χ̄(x) log |1 - ω^{-x}|`
`= -(τ(χ)/f) ∑ χ̄(x) log (2 sin (πx/f))`. -/
theorem T46.a {f : ℕ} [NeZero f] (hf : 1 < f) (χ : DirichletCharacter ℂ f) (hχ : χ.IsPrimitive)
    (heven : χ.Even) :
    χ.LFunction 1 = -((∑ k ∈ Icc 1 f, χ k * cexp (2 * π * I / f) ^ k) / f) *
        ∑ x ∈ Icc 1 (f - 1), conj (χ x) *
          (Real.log ‖1 - cexp (2 * π * I / f) ^ (-(x : ℤ))‖ : ℂ) ∧
    χ.LFunction 1 = -((∑ k ∈ Icc 1 f, χ k * cexp (2 * π * I / f) ^ k) / f) *
        ∑ x ∈ Icc 1 (f - 1), conj (χ x) * (Real.log (2 * Real.sin (π * x / f)) : ℂ) := by
  -- the logarithms, split into real and imaginary parts
  have hlog (x : ℕ) (hx : x ∈ Icc 1 (f - 1)) := by
    rw [Finset.mem_Icc] at hx
    exact log_one_sub_omega_zpow (f := f) (x := x) hx.1 (by omega)
  have hnorm (x : ℕ) (hx : x ∈ Icc 1 (f - 1)) :
      Real.log ‖1 - cexp (2 * π * I / f) ^ (-(x : ℤ))‖ = Real.log (2 * Real.sin (π * x / f)) := by
    rw [← Complex.log_re, hlog x hx]
    simp
  -- the imaginary parts cancel for an even character
  have hB : ∑ x ∈ Icc 1 (f - 1), conj (χ x) * (((π / 2 - π * x / f : ℝ) : ℂ) * I) = 0 := by
    have hr := sum_Icc_reflect f fun x ↦ conj (χ x) * (((π / 2 - π * x / f : ℝ) : ℂ) * I)
    have hneg : ∑ x ∈ Icc 1 (f - 1), conj (χ ((f - x : ℕ) : ZMod f)) *
        (((π / 2 - π * (f - x : ℕ) / f : ℝ) : ℂ) * I) =
        -∑ x ∈ Icc 1 (f - 1), conj (χ x) * (((π / 2 - π * x / f : ℝ) : ℂ) * I) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_Icc] at hx
      have hf0 : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne f)
      rw [conj_apply_sub (by omega), heven, map_one, one_mul, Nat.cast_sub (by omega : x ≤ f)]
      push_cast
      field_simp
      ring
    rw [hneg] at hr
    linear_combination hr / 2
  have hmain := T45.a hf χ hχ
  have hsplit : ∑ x ∈ Icc 1 (f - 1), conj (χ x) * log (1 - cexp (2 * π * I / f) ^ (-(x : ℤ))) =
      ∑ x ∈ Icc 1 (f - 1), conj (χ x) * (Real.log (2 * Real.sin (π * x / f)) : ℂ) := by
    have : ∑ x ∈ Icc 1 (f - 1), conj (χ x) * log (1 - cexp (2 * π * I / f) ^ (-(x : ℤ))) =
        ∑ x ∈ Icc 1 (f - 1), conj (χ x) * (Real.log (2 * Real.sin (π * x / f)) : ℂ) +
        ∑ x ∈ Icc 1 (f - 1), conj (χ x) * (((π / 2 - π * x / f : ℝ) : ℂ) * I) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [hlog x hx]
      ring
    rw [this, hB, add_zero]
  constructor
  · rw [hmain, hsplit]
    congr 1
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [hnorm x hx]
  · rw [hmain, hsplit]

open Aux.hard_zeta in
/-- **`T46`** — Marcus, Theorem 46 (p. 144).
Odd case: for a primitive odd character `χ` of conductor `f > 1`,
`L(1, χ) = (πi τ(χ)/f²) ∑_{x=1}^{f-1} χ̄(x) x`. -/
theorem T46.b {f : ℕ} [NeZero f] (hf : 1 < f) (χ : DirichletCharacter ℂ f) (hχ : χ.IsPrimitive)
    (hodd : χ.Odd) :
    χ.LFunction 1 = π * I * (∑ k ∈ Icc 1 f, χ k * cexp (2 * π * I / f) ^ k) / (f : ℂ) ^ 2 *
        ∑ x ∈ Icc 1 (f - 1), conj (χ x) * x := by
  have hlog (x : ℕ) (hx : x ∈ Icc 1 (f - 1)) := by
    rw [Finset.mem_Icc] at hx
    exact log_one_sub_omega_zpow (f := f) (x := x) hx.1 (by omega)
  -- the real parts cancel for an odd character
  have hA : ∑ x ∈ Icc 1 (f - 1), conj (χ x) * (Real.log (2 * Real.sin (π * x / f)) : ℂ) = 0 := by
    have hr := sum_Icc_reflect f fun x ↦ conj (χ x) * (Real.log (2 * Real.sin (π * x / f)) : ℂ)
    have hneg : ∑ x ∈ Icc 1 (f - 1), conj (χ ((f - x : ℕ) : ZMod f)) *
        (Real.log (2 * Real.sin (π * (f - x : ℕ) / f)) : ℂ) =
        -∑ x ∈ Icc 1 (f - 1), conj (χ x) * (Real.log (2 * Real.sin (π * x / f)) : ℂ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_Icc] at hx
      have hf0 : (f : ℝ) ≠ 0 := by positivity
      have hsin : Real.sin (π * (f - x : ℕ) / f) = Real.sin (π * x / f) := by
        rw [Nat.cast_sub (by omega : x ≤ f), show π * ((f : ℝ) - x) / f = π - π * x / f by
          field_simp, Real.sin_pi_sub]
      rw [conj_apply_sub (by omega), hodd, hsin, map_neg, map_one]
      ring
    rw [hneg] at hr
    linear_combination hr / 2
  have hS := sum_Icc_conj_eq_zero (ne_one_of_isPrimitive hχ hf)
  have hmain := T45.a hf χ hχ
  have hsplit : ∑ x ∈ Icc 1 (f - 1), conj (χ x) * log (1 - cexp (2 * π * I / f) ^ (-(x : ℤ))) =
      -(π * I / f) * ∑ x ∈ Icc 1 (f - 1), conj (χ x) * x := by
    have : ∑ x ∈ Icc 1 (f - 1), conj (χ x) * log (1 - cexp (2 * π * I / f) ^ (-(x : ℤ))) =
        ∑ x ∈ Icc 1 (f - 1), conj (χ x) * (Real.log (2 * Real.sin (π * x / f)) : ℂ) +
        (π / 2 * I) * ∑ x ∈ Icc 1 (f - 1), conj (χ x) +
        -(π * I / f) * ∑ x ∈ Icc 1 (f - 1), conj (χ x) * x := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [hlog x hx]
      push_cast
      ring
    rw [this, hA, hS]
    ring
  rw [hmain, hsplit]
  have hf0 : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne f)
  field_simp

end Marcus
