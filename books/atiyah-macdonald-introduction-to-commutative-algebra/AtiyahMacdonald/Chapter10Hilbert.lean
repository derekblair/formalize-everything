module

public import Mathlib.RingTheory.Polynomial.HilbertPoly
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section

namespace AtiyahMacdonald.Chapter10

open PowerSeries

/-! ### Coefficient sequences in an abelian group

A series in `G⟦t⟧` is represented by its coefficient sequence. Integral
polynomials act through the shift, which is multiplication by `t`. This is the
`ℤ[t]`-module structure of `G⟦t⟧`, and for `G = ℤ` it is multiplication of
power series (`mk_convolve`). -/

section Convolution

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

variable (G) in
/-- Multiplication by `t` on coefficient sequences. -/
def shift : Module.End ℤ (ℕ → G) where
  toFun a n := if n = 0 then 0 else a (n - 1)
  map_add' a b := by funext n; by_cases h : n = 0 <;> simp [h]
  map_smul' c a := by funext n; by_cases h : n = 0 <;> simp [h]

/-- The product `p(t) · a(t)` of an integral polynomial and a series with
coefficients in `G`. -/
noncomputable def convolve (p : Polynomial ℤ) (a : ℕ → G) : ℕ → G :=
  Polynomial.aeval (shift G) p a

theorem convolve_one (a : ℕ → G) : convolve 1 a = a := by simp [convolve]

theorem convolve_mul (p q : Polynomial ℤ) (a : ℕ → G) :
    convolve (p * q) a = convolve p (convolve q a) := by
  simp [convolve, mul_apply_eq_comp]

theorem convolve_comm (p q : Polynomial ℤ) (a : ℕ → G) :
    convolve p (convolve q a) = convolve q (convolve p a) := by
  rw [← convolve_mul, mul_comm, convolve_mul]

theorem convolve_sub (p q : Polynomial ℤ) (a : ℕ → G) :
    convolve (p - q) a = convolve p a - convolve q a := by
  simp [convolve]

theorem convolve_sub_right (p : Polynomial ℤ) (a b : ℕ → G) :
    convolve p (a - b) = convolve p a - convolve p b :=
  map_sub _ a b

private theorem shift_pow (k : ℕ) (a : ℕ → G) (n : ℕ) :
    (shift G ^ k) a n = if k ≤ n then a (n - k) else 0 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change (if n = 0 then 0 else (shift G ^ k) a (n - 1)) = _
    by_cases h : n = 0
    · simp [h]
    · rw [ite_eq_right h, ih]
      by_cases hk : k + 1 ≤ n
      · rw [ite_eq_left (by omega), ite_eq_left hk, Nat.sub_sub, Nat.add_comm 1 k]
      · rw [ite_eq_right (by omega), ite_eq_right hk]

theorem convolve_X_pow (k : ℕ) (a : ℕ → G) (n : ℕ) :
    convolve (Polynomial.X ^ k) a n = if k ≤ n then a (n - k) else 0 := by
  simp [convolve, shift_pow]

/-- The coefficients of `p(t) · a(t)`. -/
theorem convolve_apply (p : Polynomial ℤ) (a : ℕ → G) (n : ℕ) :
    convolve p a n = ∑ x ∈ Finset.antidiagonal n, p.coeff x.1 • a x.2 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [convolve, map_add, LinearMap.add_apply, Pi.add_apply] at hp hq ⊢
    simp [hp, hq, add_smul, Finset.sum_add_distrib]
  | monomial k c =>
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [convolve, Polynomial.aeval_monomial, mul_apply_eq_comp,
      Module.algebraMap_end_apply, Pi.smul_apply, shift_pow, Polynomial.coeff_monomial,
      ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_range]
    by_cases hk : k ≤ n
    · rw [ite_eq_left hk, ite_eq_left (by omega)]
    · rw [ite_eq_right hk, ite_eq_right (by omega), smul_zero]

/-- A homomorphism of coefficient groups commutes with the polynomial action. -/
theorem convolve_map (φ : G →+ H) (p : Polynomial ℤ) (a : ℕ → G) (n : ℕ) :
    φ (convolve p a n) = convolve p (fun m => φ (a m)) n := by
  simp [convolve_apply, map_sum, map_zsmul]

/-- For integral coefficients the action is multiplication of power series. -/
theorem mk_convolve (p : Polynomial ℤ) (a : ℕ → ℤ) :
    PowerSeries.mk (convolve p a) = (p : PowerSeries ℤ) * PowerSeries.mk a := by
  ext n
  simp [convolve_apply, coeff_mul]

/-- A product whose coefficients vanish in large degrees is a polynomial. -/
theorem exists_polynomial {p : Polynomial ℤ} {a : ℕ → ℤ} {N : ℕ}
    (h : ∀ n ≥ N, convolve p a n = 0) : ∃ q : Polynomial ℤ, PowerSeries.mk a * p = q := by
  refine ⟨trunc N (PowerSeries.mk a * p), ?_⟩
  ext n
  rw [Polynomial.coeff_coe, coeff_trunc]
  split
  · rfl
  · next hn => rw [mul_comm, ← mk_convolve, coeff_mk, h n (by omega)]

theorem coe_denominator {ι : Type*} (s : Finset ι) (k : ι → ℕ) :
    ((∏ i ∈ s, (1 - Polynomial.X ^ k i) : Polynomial ℤ) : PowerSeries ℤ) =
      ∏ i ∈ s, (1 - X ^ k i) := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  simp

end Convolution

variable {R M ι G : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup G]

/-- Homogeneous components in an ambient module over the degree-zero ring.
The operators are multiplication by a homogeneous algebra generating family. -/
structure GradedData (R M ι : Type*) [CommRing R] [AddCommGroup M] [Module R M] where
  part : ℕ → Submodule R M
  finite : ∀ n, (part n).FG
  wt : ι → ℕ
  pos : ∀ i, 0 < wt i
  op : ι → M →ₗ[R] M
  comm : ∀ i j x, op i (op j x) = op j (op i x)
  action : ∀ i n, (part n).map (op i) ≤ part (n + wt i)

/-- Additivity on finite modules in subquotient form, with values in an
abelian group `G`. The map U → (V + fU)/V has kernel U ∩ f⁻¹V. -/
structure AdditiveWeight (R M G : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup G] where
  val : Submodule R M → G
  zero : val ⊥ = 0
  exact : ∀ (f : M →ₗ[R] M) (U V : Submodule R M), U.FG → V.FG →
    val U - val (U ⊓ V.comap f) = val (V ⊔ U.map f) - val V

namespace GradedData

variable (D : GradedData R M ι) (w : Submodule R M → G)

def Stable (P : ℕ → Submodule R M) : Prop :=
  P ≤ D.part ∧ ∀ i n, (P n).map (D.op i) ≤ P (n + D.wt i)

/-- ACC restricted to graded submodules. -/
def GradedACC : Prop :=
  ∀ C : ℕ → ℕ → Submodule R M, Monotone C → (∀ j, D.Stable (C j)) →
    ∃ b, ∀ j ≥ b, C j = C b

/-- Coefficients of the series of the subquotient family `P/Q`. -/
def values (P Q : ℕ → Submodule R M) : ℕ → G := fun n => w (P n) - w (Q n)

/-- The series of `P/Q` for an integral weight. -/
noncomputable def series (w : Submodule R M → ℤ) (P Q : ℕ → Submodule R M) : PowerSeries ℤ :=
  PowerSeries.mk fun n => w (P n) - w (Q n)

private theorem bounded {P Q : ℕ → Submodule R M} (acc : D.GradedACC)
    (hp : D.Stable P) (hq : D.Stable Q) (le : Q ≤ P)
    (kill : ∀ i n, (P n).map (D.op i) ≤ Q (n + D.wt i)) :
    ∃ N, ∀ n ≥ N, values w P Q n = 0 := by
  let C := fun b n : ℕ => if n < b then P n else Q n
  have mono : Monotone C := by
    intro a b hab n
    unfold C
    split_ifs <;> first | exact le n | exact le_rfl | omega
  have stable : ∀ b, D.Stable (C b) := by
    intro b
    constructor
    · exact (show C b ≤ P from fun n => by unfold C; split; exact le_rfl; exact le n).trans hp.1
    · intro i n
      unfold C
      split_ifs <;> first | exact hp.2 i n | exact kill i n | exact hq.2 i n | omega
  obtain ⟨b, hb⟩ := acc C mono stable
  refine ⟨b, fun n hn => ?_⟩
  have eq := congrFun (hb (n + 1) (by omega)) n
  simp [C, show ¬ n < b by omega] at eq
  simp [values, eq]

private def image (i : ι) (P : ℕ → Submodule R M) (n : ℕ) : Submodule R M :=
  if D.wt i ≤ n then (P (n - D.wt i)).map (D.op i) else ⊥

private theorem image_stable {P : ℕ → Submodule R M} (hp : D.Stable P) (i : ι) :
    D.image i P ≤ P ∧ D.Stable (D.image i P) := by
  have le : D.image i P ≤ P := by
    intro n
    unfold image
    split
    · next h => simpa [Nat.sub_add_cancel h] using hp.2 i (n - D.wt i)
    · exact bot_le
  refine ⟨le, le.trans hp.1, ?_⟩
  intro j n
  unfold image
  by_cases h : D.wt i ≤ n
  · rw [ite_eq_left h, ite_eq_left (by omega), show n + D.wt j - D.wt i = n - D.wt i + D.wt j by omega]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨D.op j x, hp.2 j _ ⟨x, hx, rfl⟩, D.comm i j x⟩
  · simp [h]

private def kernel (i : ι) (P Q : ℕ → Submodule R M) (n : ℕ) : Submodule R M :=
  P n ⊓ (Q (n + D.wt i)).comap (D.op i)

private theorem kernel_stable {P Q : ℕ → Submodule R M} (hp : D.Stable P)
    (hq : D.Stable Q) (le : Q ≤ P) (i : ι) :
    Q ≤ D.kernel i P Q ∧ D.Stable (D.kernel i P Q) := by
  refine ⟨fun n => le_inf (le n) (Submodule.map_le_iff_le_comap.mp (hq.2 i n)),
    fun n => inf_le_left.trans (hp.1 n), ?_⟩
  intro j n
  rintro _ ⟨x, ⟨hx, hy⟩, rfl⟩
  refine ⟨hp.2 j n ⟨x, hx, rfl⟩, ?_⟩
  change D.op i (D.op j x) ∈ Q (n + D.wt j + D.wt i)
  rw [D.comm, add_right_comm]
  exact hq.2 j _ ⟨_, hy, rfl⟩

/-- Conditions on a subquotient of the graded family. Only weights inside
the interval between B and the ambient family are needed. -/
structure IntervalLaw (B : ℕ → Submodule R M) : Prop where
  base : ∀ P Q, D.Stable P → D.Stable Q → Q ≤ P → B ≤ Q →
    (∀ i n, (P n).map (D.op i) ≤ Q (n + D.wt i)) →
    ∃ N, ∀ n ≥ N, values w P Q n = 0
  step : ∀ P Q, D.Stable P → D.Stable Q → Q ≤ P → B ≤ Q →
    ∀ i n, w (P n) - w (P n ⊓ (Q (n + D.wt i)).comap (D.op i)) =
      w (Q (n + D.wt i) ⊔ (P n).map (D.op i)) - w (Q (n + D.wt i))

variable {B : ℕ → Submodule R M}

private theorem recurrence (law : D.IntervalLaw w B) {P Q : ℕ → Submodule R M} (hp : D.Stable P)
    (hq : D.Stable Q) (le : Q ≤ P) (bl : B ≤ Q) (i : ι) :
    convolve (1 - Polynomial.X ^ D.wt i) (values w P Q) =
      values w P (Q ⊔ D.image i P) -
        convolve (Polynomial.X ^ D.wt i) (values w (D.kernel i P Q) Q) := by
  funext n
  rw [convolve_sub, convolve_one, Pi.sub_apply, Pi.sub_apply, convolve_X_pow, convolve_X_pow]
  simp only [values, Pi.sup_apply, image]
  split
  · next h =>
    have eq := law.step P Q hp hq le bl i (n - D.wt i)
    unfold kernel
    rw [Nat.sub_add_cancel h] at eq ⊢
    have h0 := sub_eq_zero.mpr eq
    rw [← sub_eq_zero, ← neg_eq_zero, ← h0]
    abel
  · simp

/-- The series of `P/Q` times the factors `1 - t^{kᵢ}` of the generators that
act nontrivially has only finitely many nonzero coefficients. -/
theorem rational (law : D.IntervalLaw w B) (s : Finset ι)
    {P Q : ℕ → Submodule R M} (hp : D.Stable P) (hq : D.Stable Q) (le : Q ≤ P) (bl : B ≤ Q)
    (kill : ∀ i ∉ s, ∀ n, (P n).map (D.op i) ≤ Q (n + D.wt i)) :
    ∃ N, ∀ n ≥ N, convolve (∏ i ∈ s, (1 - Polynomial.X ^ D.wt i)) (values w P Q) n = 0 := by
  classical
  induction s using Finset.induction_on generalizing P Q with
  | empty =>
    simpa [convolve_one] using law.base P Q hp hq le bl (fun i => kill i (by simp))
  | @insert i s hi ih =>
    obtain ⟨kl, hk⟩ := D.kernel_stable hp hq le i
    obtain ⟨il, him⟩ := D.image_stable hp i
    have hl : D.Stable (Q ⊔ D.image i P) := by
      refine ⟨sup_le hq.1 him.1, fun j n => ?_⟩
      rw [Pi.sup_apply, Pi.sup_apply, Submodule.map_sup]
      exact sup_le_sup (hq.2 j n) (him.2 j n)
    obtain ⟨N, hN⟩ := ih hp hl (sup_le le il) (bl.trans le_sup_left) (by
      intro j hj n
      by_cases h : j = i
      · subst j
        apply le_sup_of_le_right
        simp [image]
      · exact le_sup_of_le_left (kill j (by simp [h, hj]) n))
    obtain ⟨K, hK⟩ := ih hk hq kl bl (by
      intro j hj n
      by_cases h : j = i
      · subst j
        exact Submodule.map_le_iff_le_comap.mpr inf_le_right
      · exact (Submodule.map_mono inf_le_left).trans (kill j (by simp [h, hj]) n))
    refine ⟨max N (K + D.wt i), fun n hn => ?_⟩
    rw [Finset.prod_insert hi, mul_comm, convolve_mul, recurrence D w law hp hq le bl,
      convolve_sub_right, convolve_comm _ (Polynomial.X ^ D.wt i), Pi.sub_apply, convolve_X_pow,
      hN n (by omega), ite_eq_left (by omega), hK _ (by omega), sub_zero]

/-- The integral form of `rational`: a polynomial times the series. -/
theorem rationalSeries {w : Submodule R M → ℤ} (law : D.IntervalLaw w B) (s : Finset ι)
    {P Q : ℕ → Submodule R M} (hp : D.Stable P) (hq : D.Stable Q) (le : Q ≤ P) (bl : B ≤ Q)
    (kill : ∀ i ∉ s, ∀ n, (P n).map (D.op i) ≤ Q (n + D.wt i)) :
    ∃ p : Polynomial ℤ, series w P Q * ∏ i ∈ s, (1 - X ^ D.wt i) = p := by
  obtain ⟨N, hN⟩ := D.rational w law s hp hq le bl kill
  rw [show series w P Q = PowerSeries.mk (values w P Q) from rfl, ← coe_denominator]
  exact exists_polynomial hN

/-- 11.1 for an additive function with values in any abelian group `G`. The
product of `∏ (1 - t^{kᵢ})` and `∑ λ(Mₙ) tⁿ` in `G⟦t⟧` has only finitely many
nonzero coefficients, so it lies in `G[t]`. -/
theorem hilbertSerreGroup [IsNoetherianRing R] (w : AdditiveWeight R M G) [Fintype ι]
    (acc : D.GradedACC) :
    ∃ N, ∀ n ≥ N,
      convolve (∏ i, (1 - Polynomial.X ^ D.wt i)) (fun n => w.val (D.part n)) n = 0 := by
  have bot : D.Stable ⊥ := ⟨bot_le, by simp⟩
  have law : D.IntervalLaw w.val ⊥ := by
    refine ⟨fun P Q hp hq le _ => D.bounded w.val acc hp hq le, ?_⟩
    intro P Q hp hq _ _ i n
    have fg (k : ℕ) : IsNoetherian R (D.part k) := isNoetherian_of_fg_of_noetherian _ (D.finite k)
    have := fg n
    have := fg (n + D.wt i)
    exact w.exact _ _ _ (.of_le_of_isNoetherian (hp.1 _)) (.of_le_of_isNoetherian (hq.1 _))
  have e : values w.val D.part ⊥ = fun n => w.val (D.part n) := by
    funext n
    simp [values, w.zero]
  simpa [e] using D.rational w.val law Finset.univ
    (P := D.part) ⟨le_rfl, D.action⟩ bot bot_le bot_le (by simp)

/-- 11.1. Hilbert–Serre, with the equality cleared in the integral power series ring. -/
theorem hilbertSerre [IsNoetherianRing R] (w : AdditiveWeight R M ℤ) [Fintype ι]
    (acc : D.GradedACC) :
    ∃ p : Polynomial ℤ, (PowerSeries.mk fun n => w.val (D.part n)) *
      ∏ i, (1 - X ^ D.wt i) = p := by
  obtain ⟨N, hN⟩ := D.hilbertSerreGroup w acc
  rw [← coe_denominator]
  exact exists_polynomial hN

end GradedData

/-- Order of the pole of p/(1-t)^s. A polynomial, including zero, has no pole. -/
noncomputable def pole (p : Polynomial ℚ) (s : ℕ) : ℕ :=
  if p = 0 then 0 else s - p.rootMultiplicity 1

/-- Degree plus one, implementing the source's degree −1 for the zero polynomial. -/
noncomputable def degreeSucc (p : Polynomial ℚ) : ℕ :=
  if p = 0 then 0 else p.natDegree + 1

theorem coefficientPolynomial (F : PowerSeries ℚ) (p : Polynomial ℚ) (s : ℕ)
    (h : F * (1 - X : PowerSeries ℚ) ^ s = p) :
    (∀ n > p.natDegree, coeff n F = (p.hilbertPoly s).eval (n : ℚ)) ∧
    degreeSucc (p.hilbertPoly s) = pole p s := by
  have e : (p : PowerSeries ℚ) * (invOneSubPow ℚ s).val = F := by
    rw [← h, ← invOneSubPow_inv_eq_one_sub_pow, mul_assoc, Units.inv_val, mul_one]
  have he : ∀ n > p.natDegree, coeff n F = (p.hilbertPoly s).eval (n : ℚ) := by
    intro n hn
    rw [← e]
    exact Polynomial.coeff_mul_invOneSubPow_eq_hilbertPoly_eval s hn
  refine ⟨he, ?_⟩
  unfold degreeSucc pole
  by_cases hp : p = 0
  · simp [hp, Polynomial.hilbertPoly_zero_left]
  rw [ite_eq_right hp]
  by_cases hz : p.hilbertPoly s = 0
  · rw [ite_eq_left hz]
    let q := trunc (p.natDegree + 1) F
    have eq : (q : PowerSeries ℚ) = F := by
      ext n
      rw [Polynomial.coeff_coe, coeff_trunc]
      split
      · rfl
      · rw [he n (by omega), hz, Polynomial.eval_zero]
    have ep : p = q * (1 - Polynomial.X) ^ s := by
      apply Polynomial.coe_injective ℚ
      simpa [eq] using h.symm
    symm
    apply Nat.sub_eq_zero_of_le
    rw [Polynomial.le_rootMultiplicity_iff hp, ep, Polynomial.C_1]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (by
      exact ⟨-1, by ring⟩) s) _
  · rw [ite_eq_right hz, Polynomial.natDegree_hilbertPoly_of_ne_zero hz]
    have := lt_of_not_ge (mt Polynomial.hilbertPoly_eq_zero_of_le_rootMultiplicity_one hz)
    omega

/-- 11.2. The numerator is retained to specify the pole order after cancellation. -/
theorem GradedData.hilbertFunction [IsNoetherianRing R] [Fintype ι] (D : GradedData R M ι)
    (w : AdditiveWeight R M ℤ) (acc : D.GradedACC) (std : ∀ i, D.wt i = 1) :
    ∃ p g : Polynomial ℚ,
      (PowerSeries.mk fun n => (w.val (D.part n) : ℚ)) * (1 - X : PowerSeries ℚ) ^ Fintype.card ι = p ∧
      (∀ n > p.natDegree, (w.val (D.part n) : ℚ) = g.eval (n : ℚ)) ∧
      degreeSucc g = pole p (Fintype.card ι) := by
  obtain ⟨q, hq⟩ := D.hilbertSerre w acc
  simp only [std, pow_one, Finset.prod_const, Finset.card_univ] at hq
  let p := q.map (Int.castRingHom ℚ)
  let F := PowerSeries.mk fun n => (w.val (D.part n) : ℚ)
  have hF : F = PowerSeries.map (Int.castRingHom ℚ)
      (PowerSeries.mk fun n => w.val (D.part n)) := by ext; simp [F]
  have h : F * (1 - X : PowerSeries ℚ) ^ Fintype.card ι = p := by
    rw [hF]
    simpa [p] using congrArg (PowerSeries.map (Int.castRingHom ℚ)) hq
  obtain ⟨e, d⟩ := coefficientPolynomial F p _ h
  exact ⟨p, p.hilbertPoly _, h, fun n hn => by simpa [F] using e n hn, d⟩

end AtiyahMacdonald.Chapter10
