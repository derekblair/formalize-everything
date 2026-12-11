import Marcus.Hard.AbelianZeta.Quadratic
import Marcus.Hard.AbelianZeta.GaussSign

/-!
# Marcus, Theorem 47: class number formulas for quadratic fields

Gauss's sign `τ(χ_K) = √d_K` (`Marcus.Aux.hard_gauss.gaussSum_fundamentalDiscriminantChar`) turns
Theorem 46 into the explicit class number formulas of Theorem 47:

* imaginary quadratic `K`: `h = -(w / 2f) ∑_{x=1}^{f-1} χ_K(x) x` (`Marcus.T47.b`);
* real quadratic `K` with fundamental unit `u > 1`: `reg(K) = log u` and
  `u^{2h} = ∏_{x=1}^{f-1} (sin(πx/f))^{-χ_K(x)} = ∏_{x=1}^{f-1} (1 - ω^x)^{-χ_K(x)}`, `ω = e^{2πi/f}`
  (`Marcus.T47.c`).
-/

open Finset Module NumberField NumberField.InfinitePlace NumberField.Units
open TauCeti.Multiquadratic TauCeti.NumberField
open Complex
open scoped Real ComplexConjugate

namespace Marcus

namespace Aux.hard_zeta_cnf

variable {K : Type*} [Field K] [NumberField K]

theorem nrRealPlaces_eq_two [IsTotallyReal K] (hK : finrank ℚ K = 2) : nrRealPlaces K = 2 := by
  have h := card_add_two_mul_card_eq_rank K
  rw [(nrComplexPlaces_eq_zero_iff (K := K)).2 inferInstance] at h
  omega

theorem rank_eq_one [IsTotallyReal K] (hK : finrank ℚ K = 2) : rank K = 1 := by
  have h := card_eq_nrRealPlaces_add_nrComplexPlaces (K := K)
  rw [(nrComplexPlaces_eq_zero_iff (K := K)).2 inferInstance, nrRealPlaces_eq_two hK] at h
  rw [rank, h]

/-- In a real quadratic field, the regulator is `log u` for a fundamental unit `u > 1`. -/
theorem regulator_eq_log [IsTotallyReal K] (hK : finrank ℚ K = 2) (ε : (𝓞 K)ˣ)
    (hε : Subgroup.closure {ε} ⊔ torsion K = ⊤) (σ : K →+* ℝ) (hσ : 1 < σ ε) :
    regulator K = Real.log (σ ε) := by
  set w := InfinitePlace.mk (Complex.ofRealHom.comp σ)
  have h := TauCeti.NumberField.Units.mult_abs_log_eq_index_mul_regulator (rank_eq_one hK) ε w
  rw [hε, Subgroup.index_top, Nat.cast_one, one_mul, IsTotallyReal.mult_eq, Nat.cast_one,
    one_mul] at h
  rw [← h, InfinitePlace.apply]
  simp only [RingHom.coe_comp, Function.comp_apply, Complex.ofRealHom_eq_coe, Complex.norm_real,
    Real.norm_eq_abs]
  rw [abs_of_pos (by linarith : (0 : ℝ) < σ ε), abs_of_pos (Real.log_pos hσ)]

theorem sin_pos_of_mem_Icc {f x : ℕ} (hx : x ∈ Icc 1 (f - 1)) : 0 < Real.sin (π * x / f) := by
  rw [Finset.mem_Icc] at hx
  have hf : (0 : ℝ) < f := by exact_mod_cast (show 0 < f by omega)
  have hxf : (x : ℝ) < f := by exact_mod_cast (show x < f by omega)
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx.1
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · rw [div_lt_iff₀ hf]; nlinarith [Real.pi_pos]

/-- The analytic class number formula for a real quadratic field, after Gauss's sign:
`2 h reg(K) = -∑_{x=1}^{f-1} χ(x) log sin(πx/f)`. -/
theorem two_mul_classNumber_mul_regulator [IsTotallyReal K] (hK : finrank ℚ K = 2) :
    2 * classNumber K * regulator K = -∑ x ∈ Icc 1 ((discr K).natAbs - 1),
      (fundamentalDiscriminantChar (discr K) (isFundamentalDiscr_discr hK) x : ℝ) *
        Real.log (Real.sin (π * x / (discr K).natAbs)) := by
  set χZ := fundamentalDiscriminantChar (discr K) (isFundamentalDiscr_discr hK)
  set χ : DirichletCharacter ℂ (discr K).natAbs := χZ.ringHomComp (Int.castRingHom ℂ) with hχdef
  have hprim : χ.IsPrimitive := (T44.d K hK).1
  have hc : nrComplexPlaces K = 0 := (nrComplexPlaces_eq_zero_iff (K := K)).2 inferInstance
  have hdpos : 0 < discr K := by
    have hs := sign_discr (K := K)
    rw [hc, pow_zero] at hs
    exact Int.sign_eq_one_iff_pos.mp hs
  have heven : χ.Even := by
    change χ (-1) = 1
    rw [hχdef, MulChar.ringHomComp_apply]
    simp only [χZ, fundamentalDiscriminantChar, TauCeti.kroneckerChar_neg_one,
      Int.sign_eq_one_of_pos hdpos, eq_intCast, Int.cast_one]
  have hf : 1 < (discr K).natAbs := by
    have h2 := abs_discr_gt_two (K := K) (by omega)
    have : (2 : ℤ) < (discr K).natAbs := by rw [Int.natCast_natAbs]; exact h2
    omega
  have hL := (T46.a hf χ hprim heven).2
  have hτ : ∑ k ∈ Icc 1 (discr K).natAbs, χ k * cexp (2 * π * I / (discr K).natAbs) ^ k = √((discr K).natAbs : ℝ) := by
    rw [← Aux.hard_zeta.gaussSum_eq_sum_Icc χ hf]
    have := Aux.hard_gauss.gaussSum_fundamentalDiscriminantChar (discr K)
      (isFundamentalDiscr_discr hK)
    rw [ite_eq_left hdpos] at this
    exact this
  have hconj : ∀ x : ℕ, conj (χ x) = ((χZ x : ℤ) : ℂ) := by
    intro x
    rw [hχdef, MulChar.ringHomComp_apply, eq_intCast, map_intCast]
  have hsum0 : ∑ x ∈ Icc 1 ((discr K).natAbs - 1), (χZ x : ℝ) = 0 := by
    have h0 := Aux.hard_zeta.sum_Icc_conj_eq_zero (Aux.hard_zeta.ne_one_of_isPrimitive hprim hf)
    simp only [hconj] at h0
    exact_mod_cast h0
  have hlog : ∑ x ∈ Icc 1 ((discr K).natAbs - 1), (χZ x : ℝ) * Real.log (2 * Real.sin (π * x / (discr K).natAbs)) =
      ∑ x ∈ Icc 1 ((discr K).natAbs - 1), (χZ x : ℝ) * Real.log (Real.sin (π * x / (discr K).natAbs)) := by
    have : ∀ x ∈ Icc 1 ((discr K).natAbs - 1), (χZ x : ℝ) * Real.log (2 * Real.sin (π * x / (discr K).natAbs)) =
        Real.log 2 * (χZ x : ℝ) + (χZ x : ℝ) * Real.log (Real.sin (π * x / (discr K).natAbs)) := by
      intro x hx
      rw [Real.log_mul two_ne_zero (sin_pos_of_mem_Icc hx).ne']
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, hsum0, mul_zero,
      zero_add]
  have hC2 := T44.C2.b K hK
  rw [hL, hτ, nrRealPlaces_eq_two hK, hc,
    TauCeti.NumberField.Units.torsionOrder_eq_two_of_isReal
      (IsTotallyReal.isReal (Classical.arbitrary (InfinitePlace K)))] at hC2
  have hS : ∑ x ∈ Icc 1 ((discr K).natAbs - 1), conj (χ x) * (Real.log (2 * Real.sin (π * x / (discr K).natAbs)) : ℂ) =
      ((∑ x ∈ Icc 1 ((discr K).natAbs - 1), (χZ x : ℝ) * Real.log (2 * Real.sin (π * x / (discr K).natAbs)) : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hconj]
  rw [hS, hlog] at hC2
  have habs : |(discr K : ℝ)| = (discr K).natAbs := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [habs] at hC2
  have hfpos : (0 : ℝ) < (discr K).natAbs := by exact_mod_cast (show 0 < (discr K).natAbs by omega)
  have hsq : √((discr K).natAbs : ℝ) * √((discr K).natAbs : ℝ) = (discr K).natAbs := Real.mul_self_sqrt hfpos.le
  have hs0 : √((discr K).natAbs : ℝ) ≠ 0 := (Real.sqrt_pos.2 hfpos).ne'
  have hreal := congrArg Complex.re hC2
  simp only [ofReal_re] at hreal
  rw [show (-((√((discr K).natAbs : ℝ) : ℂ) / ((discr K).natAbs : ℂ)) *
      ((∑ x ∈ Icc 1 ((discr K).natAbs - 1), (χZ x : ℝ) * Real.log (Real.sin (π * x / (discr K).natAbs)) : ℝ) : ℂ)) =
      ((-(√((discr K).natAbs : ℝ) / (discr K).natAbs) * ∑ x ∈ Icc 1 ((discr K).natAbs - 1), (χZ x : ℝ) * Real.log (Real.sin (π * x / (discr K).natAbs)) : ℝ)
        : ℂ) by push_cast; ring, ofReal_re] at hreal
  field_simp at hreal
  rw [Real.sq_sqrt hfpos.le] at hreal
  set T := ∑ x ∈ Icc 1 ((discr K).natAbs - 1), (χZ x : ℝ) * Real.log (Real.sin (π * x / (discr K).natAbs))
  have h2 : (2 * classNumber K * regulator K + T) * (2 * (discr K).natAbs) = 0 := by linear_combination hreal
  rcases mul_eq_zero.1 h2 with h | h
  · linarith
  · linarith

theorem prod_zpow_eq_zpow_sum {G₀ : Type*} [CommGroupWithZero G₀] {a : G₀} (ha : a ≠ 0)
    (s : Finset ℕ) (g : ℕ → ℤ) : ∏ x ∈ s, a ^ g x = a ^ ∑ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert y s hy ih => rw [Finset.prod_insert hy, Finset.sum_insert hy, ih, zpow_add₀ ha]

/-- `1 - ω^x = 2 sin(πx/f) e^{i(πx/f - π/2)}` for `ω = e^{2πi/f}`. -/
theorem one_sub_omega_pow (f x : ℕ) :
    1 - cexp (2 * π * I / f) ^ x =
      ((2 * Real.sin (π * x / f) : ℝ) : ℂ) * cexp (((π * x / f - π / 2 : ℝ) : ℂ) * I) := by
  set θ : ℂ := ((π * x / f : ℝ) : ℂ)
  have hω : cexp (2 * π * I / f) ^ x = cexp (θ * I) * cexp (θ * I) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    simp only [θ]
    push_cast
    ring
  have hsin : ((Real.sin (π * x / f) : ℝ) : ℂ) = Complex.sin θ := by simp [θ]
  have hphase : cexp (((π * x / f - π / 2 : ℝ) : ℂ) * I) = cexp (θ * I) * (-I) := by
    have harg : (((π * x / f - π / 2 : ℝ) : ℂ) * I) = θ * I + -(π / 2 * I) := by
      simp only [θ]; push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_neg, exp_pi_div_two_mul_I, inv_I]
  have hinv : cexp (-(θ * I)) * cexp (θ * I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [hω, ofReal_mul, hsin, hphase, Complex.sin, show -θ * I = -(θ * I) by ring]
  push_cast
  linear_combination (-(1 : ℂ)) * hinv + (cexp (-(θ * I)) - cexp (θ * I)) * cexp (θ * I) * I_sq

/-- For an even primitive quadratic character, `∑_{x=1}^{f-1} χ(x) x = 0`. -/
theorem sum_mul_self_eq_zero {f : ℕ} (χ : DirichletCharacter ℤ f) (heven : χ (-1) = 1)
    (hsum : ∑ x ∈ Icc 1 (f - 1), χ x = 0) :
    ∑ x ∈ Icc 1 (f - 1), χ x * (x : ℤ) = 0 := by
  have hrefl := Aux.hard_zeta.sum_Icc_reflect f (fun x ↦ χ x * (x : ℤ))
  have h : ∀ x ∈ Icc 1 (f - 1), χ ((f - x : ℕ) : ZMod f) * ((f - x : ℕ) : ℤ) =
      (f : ℤ) * χ x - χ x * x := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub,
      neg_eq_neg_one_mul, map_mul, heven, one_mul]
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_zero,
    zero_sub] at hrefl
  linarith

end Aux.hard_zeta_cnf

/-- **`T47`** — Marcus, Theorem 47 (p. 147), imaginary quadratic case.
For an imaginary quadratic field `K` with `f = |d_K|` and `w = #(𝓞 K)ˣ` roots of unity,
`h = -(w / 2f) ∑_{x=1}^{f-1} χ_K(x) x`. -/
theorem T47.b (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K]
    (hK : finrank ℚ K = 2) :
    (classNumber K : ℝ) = -(Nat.card (𝓞 K)ˣ / (2 * (discr K).natAbs)) *
      ((∑ x ∈ Icc 1 ((discr K).natAbs - 1),
        fundamentalDiscriminantChar (discr K) (isFundamentalDiscr_discr hK) x * x : ℤ) : ℝ) := by
  set χZ := fundamentalDiscriminantChar (discr K) (isFundamentalDiscr_discr hK)
  set χ : DirichletCharacter ℂ (discr K).natAbs := χZ.ringHomComp (Int.castRingHom ℂ) with hχdef
  have hf : 1 < (discr K).natAbs := by
    have h2 := abs_discr_gt_two (K := K) (by omega)
    have : (2 : ℤ) < (discr K).natAbs := by rw [Int.natCast_natAbs]; exact h2
    omega
  have hprim : χ.IsPrimitive := (T44.d K hK).1
  have hdneg : discr K < 0 := by
    have hs := sign_discr (K := K)
    have hc : nrComplexPlaces K = 1 := by
      have := IsTotallyComplex.finrank (K := K)
      omega
    rw [hc, pow_one] at hs
    exact Int.sign_eq_neg_one_iff_neg.mp hs
  have hodd : χ.Odd := by
    change χ (-1) = -1
    rw [hχdef, MulChar.ringHomComp_apply]
    simp only [χZ, fundamentalDiscriminantChar, TauCeti.kroneckerChar_neg_one,
      Int.sign_eq_neg_one_of_neg hdneg, eq_intCast, Int.cast_neg, Int.cast_one]
  have hL := T46.b hf χ hprim hodd
  have hτ : ∑ k ∈ Icc 1 (discr K).natAbs, χ k * cexp (2 * π * I / (discr K).natAbs) ^ k =
      I * √((discr K).natAbs : ℝ) := by
    rw [← Aux.hard_zeta.gaussSum_eq_sum_Icc χ hf]
    have := Aux.hard_gauss.gaussSum_fundamentalDiscriminantChar (discr K)
      (isFundamentalDiscr_discr hK)
    rw [ite_eq_right hdneg.not_gt] at this
    exact this
  have hconj : ∀ x : ℕ, conj (χ x) = ((χZ x : ℤ) : ℂ) := by
    intro x
    rw [hχdef, MulChar.ringHomComp_apply, eq_intCast, map_intCast]
  have hS : ∑ x ∈ Icc 1 ((discr K).natAbs - 1), conj (χ x) * (x : ℂ) =
      (((∑ x ∈ Icc 1 ((discr K).natAbs - 1), χZ x * x : ℤ) : ℝ) : ℂ) := by
    push_cast
    exact sum_congr rfl fun x _ ↦ by rw [hconj]
  have hclass := classNumber_eq_card_units_mul_LFunction_one (K := K) hK
  rw [hL, hS, hτ] at hclass
  have hfpos : (0 : ℝ) < (discr K).natAbs := by exact_mod_cast (by omega : 0 < (discr K).natAbs)
  have habs : |(discr K : ℝ)| = (discr K).natAbs := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [habs] at hclass
  have hsq : ((√((discr K).natAbs : ℝ) : ℝ) : ℂ) ^ 2 = (discr K).natAbs := by
    rw [← ofReal_pow, Real.sq_sqrt hfpos.le, ofReal_natCast]
  apply Complex.ofReal_injective
  rw [ofReal_natCast, hclass]
  have hf0 : ((discr K).natAbs : ℂ) ≠ 0 := by exact_mod_cast hfpos.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hII : (π : ℂ) * I * (I * √((discr K).natAbs : ℝ)) = -(π * √((discr K).natAbs : ℝ)) := by
    linear_combination (π * (√((discr K).natAbs : ℝ) : ℂ)) * I_sq
  rw [hII]
  push_cast
  field_simp
  rw [hsq]

open Aux.hard_zeta_cnf in
/-- **`T47`** — Marcus, Theorem 47 (p. 147), real quadratic case.
For a real quadratic field `K` with `f = |d_K|`, `ω = e^{2πi/f}` and a fundamental unit `u > 1`
(a unit `ε` generating `(𝓞 K)ˣ` modulo torsion, `u = σ(ε)` under a real embedding `σ`):
`reg(K) = log u` and `u^{2h} = ∏_{x=1}^{f-1} (sin(πx/f))^{-χ(x)} = ∏_{x=1}^{f-1} (1 - ω^x)^{-χ(x)}`. -/
theorem T47.c (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] (hK : finrank ℚ K = 2)
    (ε : (𝓞 K)ˣ) (hε : Subgroup.closure {ε} ⊔ torsion K = ⊤) (σ : K →+* ℝ) (hσ : 1 < σ ε) :
    regulator K = Real.log (σ ε) ∧
    σ ε ^ (2 * classNumber K) = ∏ x ∈ Icc 1 ((discr K).natAbs - 1),
      Real.sin (π * x / (discr K).natAbs) ^
        (-fundamentalDiscriminantChar (discr K) (isFundamentalDiscr_discr hK) x) ∧
    (σ ε : ℂ) ^ (2 * classNumber K) = ∏ x ∈ Icc 1 ((discr K).natAbs - 1),
      (1 - cexp (2 * π * I / (discr K).natAbs) ^ x) ^
        (-fundamentalDiscriminantChar (discr K) (isFundamentalDiscr_discr hK) x) := by
  have hid := two_mul_classNumber_mul_regulator hK
  have hc : nrComplexPlaces K = 0 := (nrComplexPlaces_eq_zero_iff (K := K)).2 inferInstance
  have hdpos : 0 < discr K := by
    have hs := sign_discr (K := K)
    rw [hc, pow_zero] at hs
    exact Int.sign_eq_one_iff_pos.mp hs
  have hevenZ : fundamentalDiscriminantChar (discr K) (isFundamentalDiscr_discr hK) (-1) = 1 := by
    rw [TauCeti.Multiquadratic.fundamentalDiscriminantChar_neg_one, Int.sign_eq_one_of_pos hdpos]
  set χZ := fundamentalDiscriminantChar (discr K) (isFundamentalDiscr_discr hK)
  set χ : DirichletCharacter ℂ (discr K).natAbs := χZ.ringHomComp (Int.castRingHom ℂ) with hχdef
  have hprim : χ.IsPrimitive := (T44.d K hK).1
  have hf : 1 < (discr K).natAbs := by
    have h2 := abs_discr_gt_two (K := K) (by omega)
    have : (2 : ℤ) < (discr K).natAbs := by rw [Int.natCast_natAbs]; exact h2
    omega
  have hconj : ∀ x : ℕ, conj (χ x) = ((χZ x : ℤ) : ℂ) := by
    intro x
    rw [hχdef, MulChar.ringHomComp_apply, eq_intCast, map_intCast]
  have hsumZ : ∑ x ∈ Icc 1 ((discr K).natAbs - 1), χZ x = 0 := by
    have h0 := Aux.hard_zeta.sum_Icc_conj_eq_zero (Aux.hard_zeta.ne_one_of_isPrimitive hprim hf)
    simp only [hconj] at h0
    exact_mod_cast h0
  have hsumxZ := sum_mul_self_eq_zero χZ hevenZ hsumZ
  have hreg := regulator_eq_log hK ε hε σ hσ
  have hpos : 0 < σ ε := by linarith
  -- the real product
  have hreal : σ ε ^ (2 * classNumber K) = ∏ x ∈ Icc 1 ((discr K).natAbs - 1),
      Real.sin (π * x / (discr K).natAbs) ^ (-χZ x) := by
    rw [hreg] at hid
    rw [← Real.exp_log hpos, ← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat, hid,
      ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos (sin_pos_of_mem_Icc hx)]
    push_cast
    ring_nf
  refine ⟨hreg, hreal, ?_⟩
  -- the complex product
  have hprod : ∏ x ∈ Icc 1 ((discr K).natAbs - 1),
      (1 - cexp (2 * π * I / (discr K).natAbs) ^ x) ^ (-χZ x) =
      (∏ x ∈ Icc 1 ((discr K).natAbs - 1), ((2 : ℂ) ^ (-χZ x) *
        ((Real.sin (π * x / (discr K).natAbs) : ℝ) : ℂ) ^ (-χZ x))) *
        ∏ x ∈ Icc 1 ((discr K).natAbs - 1),
          cexp ((-χZ x : ℤ) * (((π * x / (discr K).natAbs - π / 2 : ℝ) : ℂ) * I)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [one_sub_omega_pow, mul_zpow, Complex.exp_int_mul, ofReal_mul, mul_zpow]
    push_cast
    ring
  have hphase : ∏ x ∈ Icc 1 ((discr K).natAbs - 1),
      cexp ((-χZ x : ℤ) * (((π * x / (discr K).natAbs - π / 2 : ℝ) : ℂ) * I)) = 1 := by
    rw [← Complex.exp_sum]
    have hsC : ∑ x ∈ Icc 1 ((discr K).natAbs - 1), (χZ x : ℂ) = 0 := by exact_mod_cast hsumZ
    have hsxC : ∑ x ∈ Icc 1 ((discr K).natAbs - 1), (χZ x : ℂ) * x = 0 := by
      exact_mod_cast hsumxZ
    have : ∑ x ∈ Icc 1 ((discr K).natAbs - 1),
        (-χZ x : ℤ) * (((π * x / (discr K).natAbs - π / 2 : ℝ) : ℂ) * I) =
        -(π / (discr K).natAbs * I) * ∑ x ∈ Icc 1 ((discr K).natAbs - 1), (χZ x : ℂ) * x +
          π / 2 * I * ∑ x ∈ Icc 1 ((discr K).natAbs - 1), (χZ x : ℂ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      push_cast
      ring
    rw [this, hsC, hsxC]
    simp
  rw [hprod, hphase, mul_one, Finset.prod_mul_distrib,
    prod_zpow_eq_zpow_sum two_ne_zero, Finset.sum_neg_distrib, hsumZ, neg_zero, zpow_zero, one_mul,
    ← ofReal_pow, hreal, ofReal_prod]
  push_cast
  rfl

end Marcus
