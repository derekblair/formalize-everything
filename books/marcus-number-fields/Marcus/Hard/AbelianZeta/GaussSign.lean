import Mathlib
import TauCeti.NumberTheory.ModularForms.JacobiTheta.GaussSum
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Character
import TauCeti.Data.ZMod.Count

/-!
# Gauss's sign of the quadratic Gauss sum of a fundamental discriminant

For a fundamental discriminant `D` with `f = |D|`, the Gauss sum of the Kronecker character
`χ_D = (D / ·)` is `τ(χ_D) = ∑_{k=1}^{f} χ_D(k) e^{2πik/f} = √D`, that is `√f` for `D > 0` and
`i √f` for `D < 0` (`Marcus.Aux.hard_gauss.gaussSum_fundamentalDiscriminantChar`).

The proof reduces to Gauss's evaluation of `∑_{r<N} e^{2πir²/N}` (TauCeti's
`sum_range_cexp_two_pi_I_sq_div`):

* the Chinese remainder theorem, as the bijection `(a, b) ↦ a n + b m` from
  `ℤ/m × ℤ/n` to `ℤ/mn`, factors both the quadratic exponential sum and the Jacobi Gauss sum
  over coprime moduli;
* for an odd prime `p`, `#{r : r² = x} = 1 + (x/p)` identifies the two sums;
* hence `∑_x J(x | N) e^{2πix/N} = ∑_r e^{2πir²/N}` for every odd squarefree `N`, which is the
  case `D ≡ 1 (mod 4)` because `χ_D = J(· | |D|)` there;
* for even `D = Q D'` with `Q ∈ {-4, 8, -8}` and `D'` odd, the Gauss sum factors once more and
  the three Gauss sums of conductor `4` and `8` are computed by hand.
-/

open Complex Finset
open TauCeti TauCeti.Multiquadratic Int
open scoped Real

namespace Marcus

namespace Aux.hard_gauss

/-! ### The Chinese remainder parametrization -/

section CRT

variable {m n : ℕ}

/-- The parametrization `(a, b) ↦ a n + b m` of `ℤ/mn` by `ℤ/m × ℤ/n`. -/
def crt (m n : ℕ) (a : ZMod m) (b : ZMod n) : ZMod (m * n) :=
  (((a.val * n + b.val * m : ℕ) : ℤ) : ZMod (m * n))

theorem crt_injective [NeZero m] [NeZero n] (h : m.Coprime n) :
    Function.Injective fun ab : ZMod m × ZMod n ↦ crt m n ab.1 ab.2 := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ hab
  simp only [crt] at hab
  have hm : (m : ℤ) ∣ ((a.val * n + b.val * m : ℕ) : ℤ) - ((a'.val * n + b'.val * m : ℕ) : ℤ) := by
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hab.symm
    exact (Int.natCast_dvd_natCast.2 (dvd_mul_right m n)).trans (by exact_mod_cast this)
  have hn : (n : ℤ) ∣ ((a.val * n + b.val * m : ℕ) : ℤ) - ((a'.val * n + b'.val * m : ℕ) : ℤ) := by
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hab.symm
    exact (Int.natCast_dvd_natCast.2 (dvd_mul_left n m)).trans (by exact_mod_cast this)
  push_cast at hm hn
  have ha : (m : ℤ) ∣ ((a.val : ℤ) - a'.val) * n := by
    have : ((a.val : ℤ) - a'.val) * n =
        ((a.val : ℤ) * n + b.val * m - (a'.val * n + b'.val * m)) - (b.val - b'.val) * m := by ring
    rw [this]; exact dvd_sub hm (dvd_mul_left _ _)
  have hb : (n : ℤ) ∣ ((b.val : ℤ) - b'.val) * m := by
    have : ((b.val : ℤ) - b'.val) * m =
        ((a.val : ℤ) * n + b.val * m - (a'.val * n + b'.val * m)) - (a.val - a'.val) * n := by ring
    rw [this]; exact dvd_sub hn (dvd_mul_left _ _)
  have ha' := (Int.isCoprime_iff_gcd_eq_one.2 (by exact_mod_cast h)).dvd_of_dvd_mul_right ha
  have hb' := (Int.isCoprime_iff_gcd_eq_one.2
    (by exact_mod_cast h.symm)).dvd_of_dvd_mul_right hb
  have e1 : (((a.val : ℤ)) : ZMod m) = ((a'.val : ℤ) : ZMod m) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (by rw [← neg_sub]; exact (dvd_neg).2 ha')
  have e2 : (((b.val : ℤ)) : ZMod n) = ((b'.val : ℤ) : ZMod n) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (by rw [← neg_sub]; exact (dvd_neg).2 hb')
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at e1 e2
  rw [e1, e2]

theorem crt_bijective [NeZero m] [NeZero n] (h : m.Coprime n) :
    Function.Bijective fun ab : ZMod m × ZMod n ↦ crt m n ab.1 ab.2 := by
  have : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨crt_injective h, by simp [ZMod.card]⟩

/-- Sums over `ℤ/mn` as double sums over `ℤ/m × ℤ/n`. -/
theorem sum_crt [NeZero m] [NeZero n] (h : m.Coprime n) {M : Type*} [AddCommMonoid M]
    (F : ZMod (m * n) → M) : ∑ y, F y = ∑ a : ZMod m, ∑ b : ZMod n, F (crt m n a b) := by
  have : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  rw [← Fintype.sum_prod_type', Function.Bijective.sum_comp (crt_bijective h) F]

theorem psi_intCast {N : ℕ} [NeZero N] (k : ℤ) :
    ZMod.stdAddChar (k : ZMod N) = cexp (2 * π * I * k / N) :=
  ZMod.stdAddChar_coe k

theorem zmod_eq_intCast_val {N : ℕ} [NeZero N] (a : ZMod N) : a = ((a.val : ℤ) : ZMod N) := by
  simp

/-- The additive character on the parametrization. -/
theorem psi_crt [NeZero m] [NeZero n] (c : ℤ) (a : ZMod m) (b : ZMod n) :
    haveI : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
    ZMod.stdAddChar ((c : ZMod (m * n)) * crt m n a b) =
      ZMod.stdAddChar ((c : ZMod m) * a) * ZMod.stdAddChar ((c : ZMod n) * b) := by
  have : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  rw [crt, ← Int.cast_mul, psi_intCast]
  conv_rhs => rw [zmod_eq_intCast_val a, zmod_eq_intCast_val b, ← Int.cast_mul, ← Int.cast_mul,
    psi_intCast, psi_intCast, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp

/-- The additive character at a square on the parametrization: the cross term `2abmn` drops. -/
theorem psi_crt_sq [NeZero m] [NeZero n] (c : ℤ) (a : ZMod m) (b : ZMod n) :
    haveI : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
    ZMod.stdAddChar ((c : ZMod (m * n)) * crt m n a b ^ 2) =
      ZMod.stdAddChar (((c * n : ℤ) : ZMod m) * a ^ 2) *
        ZMod.stdAddChar (((c * m : ℤ) : ZMod n) * b ^ 2) := by
  have : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  rw [crt, ← Int.cast_pow, ← Int.cast_mul, psi_intCast]
  conv_rhs => rw [zmod_eq_intCast_val a, zmod_eq_intCast_val b, ← Int.cast_pow, ← Int.cast_mul,
    ← Int.cast_pow, ← Int.cast_mul, psi_intCast, psi_intCast, ← Complex.exp_add]
  have key : 2 * π * I * ((c * ((a.val * n + b.val * m : ℕ) : ℤ) ^ 2 : ℤ) : ℂ) / ((m * n : ℕ) : ℂ) =
      (2 * π * I * ((c * n * (a.val : ℤ) ^ 2 : ℤ) : ℂ) / m +
        2 * π * I * ((c * m * (b.val : ℤ) ^ 2 : ℤ) : ℂ) / n) +
      ((2 * c * a.val * b.val : ℤ) : ℂ) * (2 * π * I) := by
    push_cast
    field_simp
    ring
  rw [key, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end CRT

/-! ### Jacobi Gauss sums and quadratic exponential sums -/

section Jacobi

/-- The Jacobi symbol `J(x | N)` as a function on `ℤ/N`, with complex values. -/
noncomputable def jac (N : ℕ) (x : ZMod N) : ℂ := (jacobiSym (x.val : ℤ) N : ℂ)

/-- The Jacobi Gauss sum `∑_x J(x | N) e^{2πicx/N}`. -/
noncomputable def G (N : ℕ) [NeZero N] (c : ℤ) : ℂ :=
  ∑ x : ZMod N, jac N x * ZMod.stdAddChar ((c : ZMod N) * x)

/-- The quadratic exponential sum `∑_r e^{2πicr²/N}`. -/
noncomputable def S (N : ℕ) [NeZero N] (c : ℤ) : ℂ :=
  ∑ r : ZMod N, ZMod.stdAddChar ((c : ZMod N) * r ^ 2)

variable {N : ℕ} [NeZero N]

theorem jac_intCast (a : ℤ) : jac N (a : ZMod N) = (jacobiSym a N : ℂ) := by
  rw [jac, ZMod.val_intCast, ← jacobiSym.mod_left]

theorem jac_mul (x y : ZMod N) : jac N (x * y) = jac N x * jac N y := by
  conv_lhs => rw [zmod_eq_intCast_val x, zmod_eq_intCast_val y, ← Int.cast_mul, jac_intCast]
  rw [jac, jac, jacobiSym.mul_left, Int.cast_mul]

omit [NeZero N] in
theorem jacobiSym_sq_one_complex {d : ℤ} (hd : d.gcd N = 1) :
    (jacobiSym d N : ℂ) * (jacobiSym d N : ℂ) = 1 := by
  rw [← Int.cast_mul, ← sq, jacobiSym.sq_one hd, Int.cast_one]

/-- Twisting a Jacobi Gauss sum by a unit `d` multiplies it by `J(d | N)`. -/
theorem G_mul (c : ℤ) {d : ℤ} (hd : d.gcd N = 1) :
    G N (c * d) = (jacobiSym d N : ℂ) * G N c := by
  have hu : IsUnit (d : ZMod N) := (ZMod.isUnit_intCast_iff_isCoprime d N).2
    (Int.isCoprime_iff_gcd_eq_one.2 (by rw [Int.gcd_comm]; exact_mod_cast hd))
  have hb : Function.Bijective fun x : ZMod N ↦ (d : ZMod N) * x :=
    ⟨fun x y h ↦ hu.mul_left_cancel h, fun y ↦ ⟨hu.unit⁻¹ * y, by
      show (d : ZMod N) * (_ * y) = y
      rw [← mul_assoc]; nth_rewrite 1 [← hu.unit_spec]; rw [Units.mul_inv, one_mul]⟩⟩
  conv_rhs => rw [G, ← Function.Bijective.sum_comp hb]
  rw [G, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [jac_mul, jac_intCast, Int.cast_mul]
  simp only [mul_assoc]
  linear_combination (-(jac N x * ZMod.stdAddChar ((c : ZMod N) * ((d : ZMod N) * x)))) *
    jacobiSym_sq_one_complex hd

/-- Chinese remainder theorem for quadratic exponential sums. -/
theorem S_crt {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) (c : ℤ) :
    haveI : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
    S (m * n) c = S m (c * n) * S n (c * m) := by
  rw [S, sum_crt h, S, S, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  exact psi_crt_sq c a b

/-- Chinese remainder theorem for Jacobi Gauss sums. -/
theorem G_crt {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) (c : ℤ) :
    haveI : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
    G (m * n) c = (jacobiSym n m : ℂ) * (jacobiSym m n : ℂ) * (G m c * G n c) := by
  rw [G, sum_crt h, G, G, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [psi_crt c a b, crt, jac_intCast, jacobiSym.mul_right]
  have h1 : jacobiSym ((a.val * n + b.val * m : ℕ) : ℤ) m = jacobiSym a.val m * jacobiSym n m := by
    rw [← jacobiSym.mul_left]
    exact jacobiSym.mod_left' (by push_cast; simp)
  have h2 : jacobiSym ((a.val * n + b.val * m : ℕ) : ℤ) n = jacobiSym b.val n * jacobiSym m n := by
    rw [← jacobiSym.mul_left]
    exact jacobiSym.mod_left' (by push_cast; simp)
  rw [h1, h2, jac, jac]
  push_cast
  ring

/-- For an odd prime `p`, the number of square roots of `x` is `1 + (x / p)`, which identifies
the quadratic exponential sum with the Jacobi (= Legendre) Gauss sum. -/
theorem S_prime {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {c : ℤ} (hc : c.gcd p = 1) :
    S p c = G p c := by
  have hc0 : (c : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have : p ∣ c.gcd p := Int.dvd_gcd h0 dvd_rfl
    rw [hc] at this
    exact hp.out.one_lt.ne' (Nat.dvd_one.1 this)
  have hsum : ∑ x : ZMod p, ZMod.stdAddChar ((c : ZMod p) * x) = 0 := by
    have := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p hc0)
    simpa only [AddChar.mulShift_apply] using this
  have hfib : S p c = ∑ x : ZMod p,
      ((Finset.univ.filter fun r : ZMod p ↦ r ^ 2 = x).card : ℂ) *
        ZMod.stdAddChar ((c : ZMod p) * x) := by
    rw [S, ← Finset.sum_fiberwise Finset.univ (fun r : ZMod p ↦ r ^ 2)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.1 hr).2]
  have hcard (x : ZMod p) : ((Finset.univ.filter fun r : ZMod p ↦ r ^ 2 = x).card : ℂ) =
      jac p x + 1 := by
    have := legendreSym.card_sqrts p hp2 (x.val : ℤ)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, Set.toFinset_ofPred] at this
    rw [jac, ← jacobiSym.legendreSym.to_jacobiSym]
    exact_mod_cast congrArg (fun z : ℤ ↦ (z : ℂ)) this
  rw [hfib, G]
  simp_rw [hcard, add_mul, one_mul, Finset.sum_add_distrib, hsum, add_zero]

theorem gcd_mul_eq_one {a b n : ℤ} (ha : a.gcd n = 1) (hb : b.gcd n = 1) : (a * b).gcd n = 1 :=
  Int.isCoprime_iff_gcd_eq_one.1
    ((Int.isCoprime_iff_gcd_eq_one.2 ha).mul_left (Int.isCoprime_iff_gcd_eq_one.2 hb))

/-- For odd squarefree `N` and `c` prime to `N`, the quadratic exponential sum equals the
Jacobi Gauss sum. -/
theorem S_eq_G (N : ℕ) (hodd : Odd N) (hsq : Squarefree N) (c : ℤ) (hc : c.gcd N = 1) :
    haveI : NeZero N := ⟨hodd.pos.ne'⟩
    S N c = G N c := by
  induction N using Nat.strong_induction_on generalizing c with
  | _ N ih =>
  have : NeZero N := ⟨hodd.pos.ne'⟩
  rcases eq_or_ne N 1 with rfl | hN1
  · rw [S, G]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    obtain rfl : r = 0 := Subsingleton.elim _ _
    simp [jac]
  obtain ⟨p, hp, M, rfl⟩ : ∃ p, p.Prime ∧ ∃ M, N = p * M :=
    ⟨N.minFac, Nat.minFac_prime hN1, Nat.minFac_dvd N⟩
  have : Fact p.Prime := ⟨hp⟩
  have hcop : p.Coprime M := Nat.coprime_of_squarefree_mul hsq
  have hM0 : M ≠ 0 := by rintro rfl; simp at hodd
  have : NeZero M := ⟨hM0⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpodd : Odd p := (Nat.odd_mul.1 hodd).1
  have hModd : Odd M := (Nat.odd_mul.1 hodd).2
  have hp2 : p ≠ 2 := by rintro h; rw [h] at hpodd; exact (Nat.not_even_iff_odd.2 hpodd) even_two
  have hMlt : M < p * M := lt_mul_left (Nat.pos_of_ne_zero hM0) hp.one_lt
  have hcp : c.gcd p = 1 := Nat.Coprime.coprime_dvd_right (dvd_mul_right p M) hc
  have hcM : c.gcd M = 1 := Nat.Coprime.coprime_dvd_right (dvd_mul_left M p) hc
  have hMp : (M : ℤ).gcd p = 1 := by rw [Int.gcd_natCast_natCast]; exact hcop.symm
  have hpM : (p : ℤ).gcd M = 1 := by rw [Int.gcd_natCast_natCast]; exact hcop
  rw [S_crt hcop, G_crt hcop,
    S_prime hp2 (gcd_mul_eq_one hcp hMp),
    ih M hMlt hModd (hsq.squarefree_of_dvd (dvd_mul_left M p)) _ (gcd_mul_eq_one hcM hpM),
    G_mul c hMp, G_mul c hpM]
  ring

/-- The quadratic exponential sum at `c = 1` in the form of TauCeti's evaluation. -/
theorem S_one_eq_sum_range (N : ℕ) [NeZero N] :
    S N 1 = ∑ r ∈ Finset.range N, cexp (2 * π * I * r ^ 2 / N) := by
  rw [S, ← ZMod.sum_val_eq_sum_range (fun r : ℕ ↦ cexp (2 * π * I * r ^ 2 / N))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  conv_lhs => rw [zmod_eq_intCast_val r, Int.cast_one, one_mul, ← Int.cast_pow, psi_intCast]
  push_cast
  rfl

theorem neg_I_pow_four : (-I) ^ 4 = 1 := by
  rw [show (-I) ^ 4 = (I ^ 2) ^ 2 by ring, I_sq]; norm_num

/-- **Gauss's sign** for the Jacobi Gauss sum of an odd squarefree modulus `N`: it is `√N` for
`N ≡ 1 (mod 4)` and `i √N` for `N ≡ 3 (mod 4)`. -/
theorem G_one (N : ℕ) (hodd : Odd N) (hsq : Squarefree N) :
    haveI : NeZero N := ⟨hodd.pos.ne'⟩
    G N 1 = if N % 4 = 1 then (√(N : ℝ) : ℂ) else I * √(N : ℝ) := by
  have : NeZero N := ⟨hodd.pos.ne'⟩
  rw [← S_eq_G N hodd hsq 1 (by simp), S_one_eq_sum_range, sum_range_cexp_two_pi_I_sq_div]
  have h2 := Nat.odd_iff.1 hodd
  split_ifs with h
  · have hpow : (-I) ^ N = -I := by
      rw [show N = 4 * (N / 4) + 1 by omega, pow_add, pow_mul, neg_I_pow_four, one_pow, one_mul,
        pow_one]
    rw [hpow]
    linear_combination (-(√(N : ℝ) : ℂ) / 2) * I_sq
  · have hpow : (-I) ^ N = I := by
      rw [show N = 4 * (N / 4) + 3 by omega, pow_add, pow_mul, neg_I_pow_four, one_pow, one_mul]
      linear_combination (-I) * I_sq
    rw [hpow]
    linear_combination ((√(N : ℝ) : ℂ) / 2) * I_sq

end Jacobi

/-! ### The Kronecker character as a function on `ℤ/|D|` -/

section Kronecker

theorem kron_val {D : ℤ} {N : ℕ} [NeZero N] (hN : D.natAbs = N)
    (hD : D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]) (k : ℤ) :
    kroneckerSym D ((k : ZMod N).val : ℤ) = kroneckerSym D k := by
  subst hN
  refine kroneckerSym_mod_right' hD ?_
  rw [ZMod.val_intCast, Int.natCast_natAbs, Int.emod_abs, Int.emod_emod]

/-- The Gauss sum of `χ_D`, as a sum over `ℤ/|D|` of the Kronecker symbol. -/
theorem gaussSum_eq_sum_kron (D : ℤ) (hD : IsFundamentalDiscr D) :
    haveI := hD.neZero_natAbs
    gaussSum ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ))
        ZMod.stdAddChar =
      ∑ y : ZMod D.natAbs, (kroneckerSym D (y.val : ℤ) : ℂ) * ZMod.stdAddChar y := by
  have := hD.neZero_natAbs
  rw [gaussSum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  conv_lhs => rw [zmod_eq_intCast_val y]
  rw [MulChar.ringHomComp_apply, fundamentalDiscriminantChar_intCast, eq_intCast,
    zmod_eq_intCast_val y]
  simp

/-- The Gauss sum of `Q D'` with `Q ≡ 0 (mod 4)` and `D' ≡ 1 (mod 4)` of coprime absolute values
`q`, `n`: the Chinese remainder theorem splits off the Gauss sum `∑_{a mod q} (Q / a) ζ_q^a` of the
`2`-part. -/
theorem sum_kron_mul {Q D' : ℤ} {q n N : ℕ} [NeZero q] [NeZero n] [NeZero N] (hq : Q.natAbs = q)
    (hn : D'.natAbs = n) (hN : N = q * n) (hQ : Q % 4 = 0) (hD' : D' % 4 = 1)
    (hcop : q.Coprime n) :
    ∑ y : ZMod N, (kroneckerSym (Q * D') (y.val : ℤ) : ℂ) * ZMod.stdAddChar y =
      (kroneckerSym Q n : ℂ) * (jacobiSym q n : ℂ) *
        ((∑ a : ZMod q, (kroneckerSym Q (a.val : ℤ) : ℂ) * ZMod.stdAddChar a) * G n 1) := by
  subst hN
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hq; exact NeZero.ne q hq.symm
  have hD'0 : D' ≠ 0 := by rintro rfl; simp at hD'
  have hQ4 : Q ≡ 0 [ZMOD 4] ∨ Q ≡ 1 [ZMOD 4] := .inl hQ
  have hD'4 : D' ≡ 1 [ZMOD 4] := hD'
  have hQD4 : Q * D' ≡ 0 [ZMOD 4] ∨ Q * D' ≡ 1 [ZMOD 4] :=
    .inl (show Q * D' % 4 = 0 % 4 by rw [Int.mul_emod, hQ]; simp)
  have hQn1 : Q ≠ -1 := by rintro rfl; simp at hQ
  have hQdvd : Q ∣ (q : ℤ) := hq ▸ Int.dvd_natAbs.2 dvd_rfl
  rw [sum_crt hcop, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [G, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hpsi := psi_crt (m := q) (n := n) 1 a b
  simp only [Int.cast_one, one_mul] at hpsi
  rw [hpsi, crt, kron_val (by rw [Int.natAbs_mul, hq, hn]) hQD4,
    kroneckerSym_mul_left hQ0 hD'0]
  have h1 : kroneckerSym Q ((a.val * n + b.val * q : ℕ) : ℤ) =
      kroneckerSym Q a.val * kroneckerSym Q n := by
    rw [← kroneckerSym_mul_right_of_ne_neg_one hQn1]
    refine kroneckerSym_mod_right' hQ4 ?_
    obtain ⟨t, ht⟩ := hQdvd
    push_cast
    rw [ht, show (a.val : ℤ) * n + b.val * (Q * t) = a.val * n + Q * (b.val * t) by ring,
      Int.add_mul_emod_self_left]
  have h2 : kroneckerSym D' ((a.val * n + b.val * q : ℕ) : ℤ) =
      jacobiSym b.val n * jacobiSym q n := by
    rw [kroneckerSym_eq_jacobiSym_natAbs hD'4, hn, ← jacobiSym.mul_left]
    exact jacobiSym.mod_left' (by push_cast; simp)
  rw [h1, h2, jac, Int.cast_one, one_mul]
  push_cast
  ring

end Kronecker

/-! ### The Gauss sums of conductor `4` and `8` -/

section TwoPart

theorem sum_zmod_eq_sum_range_pow (Q : ℤ) (q : ℕ) [NeZero q] :
    ∑ a : ZMod q, (kroneckerSym Q (a.val : ℤ) : ℂ) * ZMod.stdAddChar a =
      ∑ k ∈ Finset.range q, (kroneckerSym Q k : ℂ) * cexp (2 * π * I / q) ^ k := by
  rw [← ZMod.sum_val_eq_sum_range (fun k : ℕ ↦ (kroneckerSym Q k : ℂ) * cexp (2 * π * I / q) ^ k)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, ← Complex.exp_nat_mul]
  congr 1
  ring

theorem kron_zero (Q : ℤ) (hQ : Q ≠ 1 ∧ Q ≠ -1) : kroneckerSym Q ((0 : ℕ) : ℤ) = 0 := by
  simp [hQ.1, hQ.2]

theorem kron_odd (Q : ℤ) (k : ℕ) (hk : Odd k) : kroneckerSym Q (k : ℤ) = jacobiSym Q k :=
  kroneckerSym_eq_jacobiSym Q hk

theorem kron_even (Q : ℤ) (k : ℕ) (h : Q.gcd k ≠ 1) : kroneckerSym Q (k : ℤ) = 0 :=
  kroneckerSym_eq_zero_iff.2 h

theorem two_part_neg_four :
    ∑ a : ZMod 4, (kroneckerSym (-4) (a.val : ℤ) : ℂ) * ZMod.stdAddChar a = I * √((4 : ℕ) : ℝ) := by
  have hζ : cexp (2 * π * I / (4 : ℕ)) = I := by
    rw [show 2 * π * I / ((4 : ℕ) : ℂ) = π / 2 * I by push_cast; ring]
    exact exp_pi_div_two_mul_I
  rw [sum_zmod_eq_sum_range_pow, hζ]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [kron_zero _ (by norm_num), kron_odd _ 1 (by decide), kron_even _ 2 (by norm_num),
    kron_odd _ 3 (by decide)]
  have h4 : √((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4]
  norm_num
  ring

theorem zeta_eight : cexp (2 * π * I / (8 : ℕ)) = (√2 : ℝ) / 2 * (1 + I) := by
  rw [show 2 * π * I / ((8 : ℕ) : ℂ) = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
    ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  ring

theorem zeta_eight_sq : cexp (2 * π * I / (8 : ℕ)) ^ 2 = I := by
  rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (2 * π * I / ((8 : ℕ) : ℂ)) = π / 2 * I by
    push_cast; ring]
  exact exp_pi_div_two_mul_I

theorem sqrt_eight : (√(8 : ℝ) : ℂ) = 2 * (√2 : ℝ) := by
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]
  push_cast
  ring

theorem two_part_eight :
    ∑ a : ZMod 8, (kroneckerSym 8 (a.val : ℤ) : ℂ) * ZMod.stdAddChar a = √((8 : ℕ) : ℝ) := by
  rw [sum_zmod_eq_sum_range_pow]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [kron_zero _ (by norm_num), kron_odd _ 1 (by decide), kron_even _ 2 (by norm_num),
    kron_odd _ 3 (by decide), kron_even _ 4 (by norm_num), kron_odd _ 5 (by decide),
    kron_even _ 6 (by norm_num), kron_odd _ 7 (by decide)]
  norm_num
  rw [show cexp (2 * π * I / 8) ^ 3 = cexp (2 * π * I / (8 : ℕ)) * cexp (2 * π * I / (8 : ℕ)) ^ 2
      by norm_num; ring,
    show cexp (2 * π * I / 8) ^ 5 = cexp (2 * π * I / (8 : ℕ)) * (cexp (2 * π * I / (8 : ℕ)) ^ 2) ^ 2
      by norm_num; ring,
    show cexp (2 * π * I / 8) ^ 7 = cexp (2 * π * I / (8 : ℕ)) * (cexp (2 * π * I / (8 : ℕ)) ^ 2) ^ 3
      by norm_num; ring,
    show cexp (2 * π * I / 8) = cexp (2 * π * I / (8 : ℕ)) by norm_num,
    zeta_eight_sq, zeta_eight, sqrt_eight]
  linear_combination ((√2 : ℝ) / 2 * (I ^ 2 - 3) : ℂ) * I_sq

theorem two_part_neg_eight :
    ∑ a : ZMod 8, (kroneckerSym (-8) (a.val : ℤ) : ℂ) * ZMod.stdAddChar a =
      I * √((8 : ℕ) : ℝ) := by
  rw [sum_zmod_eq_sum_range_pow]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [kron_zero _ (by norm_num), kron_odd _ 1 (by decide), kron_even _ 2 (by norm_num),
    kron_odd _ 3 (by decide), kron_even _ 4 (by norm_num), kron_odd _ 5 (by decide),
    kron_even _ 6 (by norm_num), kron_odd _ 7 (by decide)]
  norm_num
  rw [show cexp (2 * π * I / 8) ^ 3 = cexp (2 * π * I / (8 : ℕ)) * cexp (2 * π * I / (8 : ℕ)) ^ 2
      by norm_num; ring,
    show cexp (2 * π * I / 8) ^ 5 = cexp (2 * π * I / (8 : ℕ)) * (cexp (2 * π * I / (8 : ℕ)) ^ 2) ^ 2
      by norm_num; ring,
    show cexp (2 * π * I / 8) ^ 7 = cexp (2 * π * I / (8 : ℕ)) * (cexp (2 * π * I / (8 : ℕ)) ^ 2) ^ 3
      by norm_num; ring,
    show cexp (2 * π * I / 8) = cexp (2 * π * I / (8 : ℕ)) by norm_num,
    zeta_eight_sq, zeta_eight, sqrt_eight]
  linear_combination (-((√2 : ℝ) : ℂ) / 2 * (I ^ 2 + 2 * I - 1)) * I_sq

end TwoPart

/-! ### Gauss's sign for every fundamental discriminant -/

section Sign

/-- `(Q / n) J(|Q| | n)` is `1` for `Q > 0` and `χ₄(n)` for `Q < 0`. -/
theorem kron_mul_jac {Q : ℤ} {q n : ℕ} (hq : Q.natAbs = q) (hnodd : Odd n) (hcop : q.Coprime n)
    (hQ0 : Q ≠ 0) :
    (kroneckerSym Q n : ℂ) * (jacobiSym q n : ℂ) =
      if 0 < Q then 1 else if n % 4 = 1 then 1 else -1 := by
  have hg : (q : ℤ).gcd n = 1 := by rw [Int.gcd_natCast_natCast]; exact hcop
  rw [kron_odd Q n hnodd]
  rcases lt_or_gt_of_ne hQ0 with hneg | hpos
  · have hQq : Q = -1 * q := by rw [← hq]; omega
    rw [ite_eq_right (by omega), hQq, jacobiSym.mul_left, Int.cast_mul, mul_assoc,
      jacobiSym_sq_one_complex hg, mul_one, jacobiSym.at_neg_one hnodd, ZMod.χ₄_nat_eq_if_mod_four,
      ite_eq_right (by have := Nat.odd_iff.1 hnodd; omega)]
    split_ifs <;> simp
  · have hQq : Q = q := by rw [← hq]; omega
    rw [ite_eq_left hpos, hQq, jacobiSym_sq_one_complex hg]

/-- Gauss's sign in the even case `D = Q D'`, given the value of the `2`-part. -/
theorem sum_kron_even {D Q D' : ℤ} {q n : ℕ} [NeZero q] [NeZero D.natAbs] (hDQ : D = Q * D')
    (hq : Q.natAbs = q) (hn : D'.natAbs = n) (hQ : Q % 4 = 0) (hD' : D' % 4 = 1)
    (hcop : q.Coprime n) (hsq : Squarefree n)
    (hT : ∑ a : ZMod q, (kroneckerSym Q (a.val : ℤ) : ℂ) * ZMod.stdAddChar a =
      (if 0 < Q then 1 else I) * √(q : ℝ)) :
    ∑ y : ZMod D.natAbs, (kroneckerSym D (y.val : ℤ) : ℂ) * ZMod.stdAddChar y =
      if 0 < D then (√(D.natAbs : ℝ) : ℂ) else I * √(D.natAbs : ℝ) := by
  have hN : D.natAbs = q * n := by rw [hDQ, Int.natAbs_mul, hq, hn]
  have hnodd : Odd n := by rw [← hn]; exact Int.natAbs_odd.2 (Int.odd_iff.2 (by omega))
  have : NeZero n := ⟨hnodd.pos.ne'⟩
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hq; exact NeZero.ne q hq.symm
  have hn4 : n % 4 = 1 ↔ 0 < D' := by
    rcases le_or_gt 0 D' with h | h
    · have : (n : ℤ) = D' := by rw [← hn]; exact Int.natAbs_of_nonneg h
      omega
    · have : (n : ℤ) = -D' := by rw [← hn]; exact Int.ofNat_natAbs_of_nonpos h.le
      omega
  subst hDQ
  rw [sum_kron_mul hq hn hN hQ hD' hcop, kron_mul_jac hq hnodd hcop hQ0, hT, G_one n hnodd hsq,
    hN, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), ofReal_mul]
  rcases lt_or_gt_of_ne hQ0 with hQn | hQp <;> by_cases h4 : n % 4 = 1
  · have : ¬ 0 < Q * D' := by nlinarith [hn4.1 h4]
    rw [ite_eq_right (by omega), ite_eq_left h4, ite_eq_left h4, ite_eq_right (by omega), ite_eq_right this]
    ring
  · have : 0 < Q * D' := by
      have : D' < 0 := by
        rcases lt_trichotomy D' 0 with h' | h' | h'
        · exact h'
        · subst h'; simp at hD'
        · exact absurd (hn4.2 h') h4
      nlinarith
    rw [ite_eq_right (by omega), ite_eq_right h4, ite_eq_right h4, ite_eq_right (by omega), ite_eq_left this]
    linear_combination (-(√(q : ℝ) : ℂ) * √(n : ℝ)) * I_sq
  · have : 0 < Q * D' := mul_pos hQp (hn4.1 h4)
    rw [ite_eq_left hQp, ite_eq_left h4, ite_eq_left hQp, ite_eq_left this]
    ring
  · have : ¬ 0 < Q * D' := by
      have : D' < 0 := by
        rcases lt_trichotomy D' 0 with h' | h' | h'
        · exact h'
        · subst h'; simp at hD'
        · exact absurd (hn4.2 h') h4
      nlinarith
    rw [ite_eq_left hQp, ite_eq_right h4, ite_eq_left hQp, ite_eq_right this]
    ring

/-- **Gauss's sign** (Marcus, Chapter 7, the input to Theorem 47): for every fundamental
discriminant `D`, the Gauss sum of `χ_D = (D / ·)` with respect to `e^{2πi/|D|}` is `√D`, that is
`√|D|` for `D > 0` and `i √|D|` for `D < 0`. -/
theorem gaussSum_fundamentalDiscriminantChar (D : ℤ) (hD : IsFundamentalDiscr D) :
    haveI := hD.neZero_natAbs
    gaussSum ((fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom ℂ))
        ZMod.stdAddChar =
      if 0 < D then (√(D.natAbs : ℝ) : ℂ) else I * √(D.natAbs : ℝ) := by
  have := hD.neZero_natAbs
  rw [gaussSum_eq_sum_kron]
  rcases isFundamentalDiscr_iff_squarefree.1 hD with ⟨h1, hsq⟩ | ⟨h0, hsq, hm⟩
  · -- `D ≡ 1 (mod 4)`: `χ_D = J(· | |D|)`.
    have hodd : Odd D.natAbs := Int.natAbs_odd.2 (Int.odd_iff.2 (by omega))
    have hD4 : D ≡ 1 [ZMOD 4] := h1
    have hG : ∑ y : ZMod D.natAbs, (kroneckerSym D (y.val : ℤ) : ℂ) * ZMod.stdAddChar y =
        G D.natAbs 1 := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [kroneckerSym_eq_jacobiSym_natAbs hD4, jac, Int.cast_one, one_mul]
    rw [hG, G_one _ hodd (Int.squarefree_natAbs.2 hsq)]
    by_cases hpos : 0 < D
    · have : D.natAbs % 4 = 1 := by omega
      rw [ite_eq_left this, ite_eq_left hpos]
    · have : ¬ D.natAbs % 4 = 1 := by omega
      rw [ite_eq_right this, ite_eq_right hpos]
  · -- `D = 4m`, `m ≡ 2, 3 (mod 4)`.
    set m := D / 4 with hmdef
    have hDm : D = 4 * m := by omega
    rcases hm with hm2 | hm3
    · -- `m = 2m'` with `m'` odd: `D = 8m'` or `D = (-8)(-m')`.
      set m' := m / 2 with hm'def
      have hmm' : m = 2 * m' := by omega
      have hsq' : Squarefree m' := hsq.squarefree_of_dvd ⟨2, by rw [hmm']; ring⟩
      have hodd' : Odd m'.natAbs := Int.natAbs_odd.2 (Int.odd_iff.2 (by omega))
      have hcop : (8 : ℕ).Coprime m'.natAbs := by
        simpa using (Nat.coprime_two_left.2 hodd').pow_left 3
      rcases (by omega : m' % 4 = 1 ∨ m' % 4 = 3) with h1 | h3
      · exact sum_kron_even (Q := 8) (D' := m') (q := 8) (by omega) rfl rfl (by norm_num) h1
          hcop (Int.squarefree_natAbs.2 hsq') (by rw [two_part_eight]; norm_num)
      · exact sum_kron_even (Q := -8) (D' := -m') (q := 8) (by omega) rfl (Int.natAbs_neg m')
          (by norm_num) (by omega) hcop (Int.squarefree_natAbs.2 hsq')
          (by rw [two_part_neg_eight]; norm_num)
    · -- `D = (-4)(-m)`.
      have hodd : Odd m.natAbs := Int.natAbs_odd.2 (Int.odd_iff.2 (by omega))
      have hcop : (4 : ℕ).Coprime m.natAbs := by
        simpa using (Nat.coprime_two_left.2 hodd).pow_left 2
      exact sum_kron_even (Q := -4) (D' := -m) (q := 4) (by omega) rfl (Int.natAbs_neg m)
        (by norm_num) (by omega) hcop (Int.squarefree_natAbs.2 hsq)
        (by rw [two_part_neg_four]; norm_num)

end Sign

end Aux.hard_gauss

end Marcus
