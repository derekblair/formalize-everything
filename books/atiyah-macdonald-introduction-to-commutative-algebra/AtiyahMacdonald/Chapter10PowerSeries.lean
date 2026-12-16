module

public import AtiyahMacdonald.Chapter10Parameters
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.MvPowerSeries.Equiv

/-!
# Exercise 11.2: a complete local ring over a power series ring in parameters

Take the setting of (11.21) and assume that `A` is complete. So `A` is a Noetherian local ring of
dimension `d`, a field `k ⊆ A` maps isomorphically onto `A/𝔪`, and `x₁, …, x_d` is a system of
parameters. Substituting `xᵢ` for `tᵢ` gives a homomorphism `k[[t₁, …, t_d]] → A`. It is
injective, and `A` is a finitely generated module over `k[[t₁, …, t_d]]`.

The substitution sends a series to the `𝔪`-adic limit of its truncations. Krull's intersection
theorem shows that the value differs from the truncation below degree `n` by an element of
`(x)ⁿ`. Suppose a nonzero series lies in the kernel, with lowest homogeneous part of degree `s`.
Then this part takes a value in `(x)ˢ⁺¹`, so by (11.20) its coefficients lie in `𝔪`. They come
from `k`, so they vanish, a contradiction.

For finiteness, monomials in generators of `𝔪` span `A` over `k` modulo a power of `𝔪` that
lies in `(x)`. The hint is (10.24), and we carry out its successive approximation directly. An
element of `A` is approximated by a combination of these monomials, one degree at a time. The
coefficients are polynomials in `t`, and step `n` changes them by forms of degree `n`. In the
limit they become power series.
-/

@[expose] public section

noncomputable section

namespace AtiyahMacdonald.Chapter10

open IsLocalRing MvPolynomial

variable {A : Type*} [CommRing A]

section Approximation

variable {k : Type*} [CommRing k] [Algebra k A]

/-- Substituting `g` into a polynomial in the `n`-th power of the ideal of the variables gives
an element of `(g)ⁿ`. -/
theorem aeval_mem_pow {r : ℕ} (g : Fin r → A) {n : ℕ} {p : MvPolynomial (Fin r) k}
    (hp : p ∈ idealOfVars (Fin r) k ^ n) : aeval g p ∈ Ideal.span (Set.range g) ^ n := by
  have e : (idealOfVars (Fin r) k ^ n).map (aeval g) = Ideal.span (Set.range g) ^ n := by
    rw [Ideal.map_pow, idealOfVars, Ideal.map_span, ← Set.range_comp]
    simp only [Function.comp_def, aeval_X]
  exact e ▸ Ideal.mem_map_of_mem _ hp

variable {r : ℕ} (g : Fin r → A) {ι : Type*} [Fintype ι] (e : ι → A)
  (hspan : ∀ a : A, ∃ c : ι → k, a - ∑ i, algebraMap k A (c i) * e i ∈ Ideal.span (Set.range g))

/-- The elements that agree modulo `Iⁿ⁺¹` with a combination of `e` whose coefficients are
forms of degree `n` in `g`, where `I = (g)` and `e` spans `A` over `k` modulo `I`. -/
def gradedApprox (n : ℕ) : Ideal A where
  carrier := {b | ∃ Q : ι → MvPolynomial (Fin r) k, (∀ i, (Q i).IsHomogeneous n) ∧
    b - ∑ i, aeval g (Q i) * e i ∈ Ideal.span (Set.range g) ^ (n + 1)}
  add_mem' := by
    rintro a b ⟨P, hP, ha⟩ ⟨Q, hQ, hb⟩
    refine ⟨P + Q, fun i => (hP i).add (hQ i), ?_⟩
    convert add_mem ha hb using 1
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    ring
  zero_mem' := ⟨0, fun _ => isHomogeneous_zero _ _ _, by simp⟩
  smul_mem' := by
    rintro a b ⟨Q, hQ, hb⟩
    choose c hc using fun i => hspan (a * e i)
    refine ⟨fun l => ∑ i, C (c i l) * Q i, fun l => IsHomogeneous.sum _ _ _ fun i _ => by
      simpa using (isHomogeneous_C _ (c i l)).mul (hQ i), ?_⟩
    have h1 : ∑ l, aeval g (∑ i, C (c i l) * Q i) * e l =
        ∑ i, aeval g (Q i) * ∑ l, algebraMap k A (c i l) * e l := by
      simp only [map_sum, map_mul, aeval_C, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
    have h2 : a * ∑ i, aeval g (Q i) * e i = ∑ i, aeval g (Q i) * (a * e i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h3 : a • b - ∑ i, aeval g (Q i) * ∑ l, algebraMap k A (c i l) * e l =
        a * (b - ∑ i, aeval g (Q i) * e i) +
          ∑ i, aeval g (Q i) * (a * e i - ∑ l, algebraMap k A (c i l) * e l) := by
      rw [mul_sub, h2, smul_eq_mul]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [h1, h3]
    refine add_mem (Ideal.mul_mem_left _ _ hb) (Ideal.sum_mem _ fun i _ => ?_)
    rw [pow_succ]
    exact Ideal.mul_mem_mul (aeval_mem_pow g ((mem_pow_idealOfVars_iff' _ _).mpr
      fun β hβ => (hQ i).coeff_eq_zero hβ.ne)) (hc i)

theorem mem_gradedApprox {n : ℕ} {b : A} : b ∈ gradedApprox g e hspan n ↔
    ∃ Q : ι → MvPolynomial (Fin r) k, (∀ i, (Q i).IsHomogeneous n) ∧
      b - ∑ i, aeval g (Q i) * e i ∈ Ideal.span (Set.range g) ^ (n + 1) :=
  Iff.rfl

/-- Every element of `Iⁿ` is approximated modulo `Iⁿ⁺¹` by degree-`n` forms in `g`. -/
theorem pow_le_gradedApprox (n : ℕ) :
    Ideal.span (Set.range g) ^ n ≤ gradedApprox g e hspan n := by
  induction n with
  | zero =>
    intro b _
    obtain ⟨c, hc⟩ := hspan b
    exact ⟨fun i => C (c i), fun i => isHomogeneous_C _ _, by simpa [aeval_C] using hc⟩
  | succ n ih =>
    rw [pow_succ, Ideal.mul_le]
    intro b hb y hy
    obtain ⟨Q, hQ, hbQ⟩ := ih hb
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      refine (mem_gradedApprox g e hspan).mpr ⟨fun i => X j * Q i, fun i => by
        simpa [add_comm] using (isHomogeneous_X k j).mul (hQ i), ?_⟩
      have : b * g j - ∑ i, aeval g (X j * Q i) * e i =
          g j * (b - ∑ i, aeval g (Q i) * e i) := by
        simp only [map_mul, aeval_X, mul_sub, Finset.mul_sum]
        rw [mul_comm]
        exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
      rw [this, pow_succ' _ (n + 1)]
      exact Ideal.mul_mem_mul (Ideal.subset_span ⟨j, rfl⟩) hbQ
    | zero => simp
    | add y z _ _ hy hz => simpa [mul_add] using add_mem hy hz
    | smul a y _ hy => simpa [mul_left_comm] using (gradedApprox g e hspan (n + 1)).smul_mem a hy

include hspan in
/-- Successive approximation: the `n`-th coefficient polynomials approximate `a` modulo `Iⁿ`,
and step `n` changes them only in degree `n`. -/
theorem exists_approxSeq (a : A) : ∃ P : ℕ → ι → MvPolynomial (Fin r) k,
    (∀ n, a - ∑ i, aeval g (P n i) * e i ∈ Ideal.span (Set.range g) ^ n) ∧
    (∀ n i, (P (n + 1) i - P n i).IsHomogeneous n) ∧ ∀ i, P 0 i = 0 := by
  have step (n : ℕ) (b : A) : ∃ Q : ι → MvPolynomial (Fin r) k, (∀ i, (Q i).IsHomogeneous n) ∧
      (b ∈ Ideal.span (Set.range g) ^ n →
        b - ∑ i, aeval g (Q i) * e i ∈ Ideal.span (Set.range g) ^ (n + 1)) := by
    by_cases hb : b ∈ Ideal.span (Set.range g) ^ n
    · obtain ⟨Q, hQ, h⟩ := pow_le_gradedApprox g e hspan n hb
      exact ⟨Q, hQ, fun _ => h⟩
    · exact ⟨0, fun _ => isHomogeneous_zero _ _ _, fun h => absurd h hb⟩
  choose Q hQ hQb using step
  let P : ℕ → ι → MvPolynomial (Fin r) k := fun n =>
    Nat.rec (motive := fun _ => ι → MvPolynomial (Fin r) k) 0
      (fun n Pn => Pn + Q n (a - ∑ i, aeval g (Pn i) * e i)) n
  have hP (n : ℕ) : P (n + 1) = P n + Q n (a - ∑ i, aeval g (P n i) * e i) := rfl
  refine ⟨P, fun n => ?_, fun n i => ?_, fun i => rfl⟩
  · induction n with
    | zero => simp
    | succ n ih =>
      convert hQb n _ ih using 1
      simp only [hP, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      ring
  · simpa [hP] using hQ n _ i

omit [Algebra k A] in
/-- A sequence that starts at zero and changes only in degree `n` at step `n` has no terms of
degree `≥ n` at step `n`. -/
theorem coeff_eq_zero_of_le {P : ℕ → MvPolynomial (Fin r) k} (h0 : P 0 = 0)
    (hstep : ∀ n, (P (n + 1) - P n).IsHomogeneous n) {n : ℕ} {β : Fin r →₀ ℕ}
    (h : n ≤ β.degree) : (P n).coeff β = 0 := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have := (hstep n).coeff_eq_zero (d := β) (by omega)
    rwa [coeff_sub, ih (by omega), sub_zero] at this

omit [Algebra k A] in
/-- Such a sequence stabilizes in degree `m` from step `m + 1` on. -/
theorem coeff_stable {P : ℕ → MvPolynomial (Fin r) k}
    (hstep : ∀ n, (P (n + 1) - P n).IsHomogeneous n) {β : Fin r →₀ ℕ} {n : ℕ}
    (h : β.degree < n) : (P n).coeff β = (P (β.degree + 1)).coeff β := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge β.degree n with h' | h'
    · have := (hstep n).coeff_eq_zero (d := β) (by omega)
      rw [coeff_sub, sub_eq_zero] at this
      rw [this, ih h']
    · obtain rfl : n = β.degree := by omega
      rfl

end Approximation

section Substitution

variable [IsLocalRing A]

/-- Krull's intersection theorem: every ideal of a Noetherian local ring is `𝔪`-adically
closed. -/
theorem mem_of_forall_mem_sup_pow [IsNoetherianRing A] {I : Ideal A} {a : A}
    (h : ∀ N, a ∈ I ⊔ maximalIdeal A ^ N) : a ∈ I := by
  by_cases hI : I = ⊤
  · rw [hI]
    exact Submodule.mem_top
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have : IsLocalRing (A ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk I) := .of_surjective _ Ideal.Quotient.mk_surjective
  have hle : (maximalIdeal A).map (Ideal.Quotient.mk I) ≤ maximalIdeal (A ⧸ I) :=
    Ideal.map_le_iff_le_comap.mpr fun b hb => map_nonunit _ b hb
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_bot,
    ← Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal (A ⧸ I)).ne_top]
  refine Ideal.mem_iInf.mpr fun N => ?_
  obtain ⟨i, hi, b, hb, rfl⟩ := Submodule.mem_sup.mp (h N)
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hi, zero_add]
  have hb' := Ideal.mem_map_of_mem (Ideal.Quotient.mk I) hb
  rw [Ideal.map_pow] at hb'
  exact Ideal.pow_right_mono hle N hb'

variable (k : Type*) [Field k] [Algebra k A] {d : ℕ} (x : Fin d → A)
  (hx : Ideal.span (Set.range x) ≤ maximalIdeal A)

/-- Truncate below total degree `n`, substitute `x` and reduce modulo `𝔪ⁿ`. -/
def evalTrunc (n : ℕ) : MvPowerSeries (Fin d) k →+* A ⧸ maximalIdeal A ^ n :=
  (Ideal.quotientMap (maximalIdeal A ^ n) (aeval x : MvPolynomial (Fin d) k →ₐ[k] A).toRingHom
      fun _ hp => Ideal.pow_right_mono hx n (aeval_mem_pow x hp)).comp
    (MvPowerSeries.truncTotalAlgHom (Fin d) k n).toRingHom

theorem evalTrunc_apply (n : ℕ) (F : MvPowerSeries (Fin d) k) :
    evalTrunc k x hx n F = Ideal.Quotient.mk _ (aeval x (MvPowerSeries.truncTotal n F)) :=
  rfl

theorem evalTrunc_compat {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (maximalIdeal A) hle).comp (evalTrunc k x hx n) =
      evalTrunc k x hx m := by
  ext F
  rw [RingHom.comp_apply, evalTrunc_apply, evalTrunc_apply, Ideal.Quotient.factorPow,
    Ideal.Quotient.factor_mk, Ideal.Quotient.eq, ← map_sub]
  exact Ideal.pow_right_mono hx m (aeval_mem_pow x
    (MvPowerSeries.truncTotal_sub_truncTotal_mem_pow_idealOfVars hle le_rfl F))

variable [IsAdicComplete (maximalIdeal A) A]

omit [IsLocalRing A] in
/-- A complete ring is its own completion. -/
theorem algebraMap_completion_bijective (I : Ideal A) [IsAdicComplete I A] :
    Function.Bijective (algebraMap A (AdicCompletion I A)) :=
  AdicCompletion.of_bijective (I := I) (M := A)

/-- The substitution `tᵢ ↦ xᵢ`: the `𝔪`-adic limit of the truncations with `x` substituted. -/
def substitute : MvPowerSeries (Fin d) k →+* A :=
  (RingEquiv.ofBijective _ (algebraMap_completion_bijective (maximalIdeal A))).symm.toRingHom.comp
    (AdicCompletion.liftRingHom (maximalIdeal A) (evalTrunc k x hx) (evalTrunc_compat k x hx))

/-- The value of a series differs from that of its truncation below degree `n` by an element
of `𝔪ⁿ`. -/
theorem substitute_sub_mem (F : MvPowerSeries (Fin d) k) (n : ℕ) :
    substitute k x hx F - aeval x (MvPowerSeries.truncTotal n F) ∈ maximalIdeal A ^ n := by
  rw [← Ideal.Quotient.eq, ← evalTrunc_apply k x hx, ← AdicCompletion.evalₐ_liftRingHom
    (maximalIdeal A) (evalTrunc k x hx) (evalTrunc_compat k x hx) n F]
  have : AdicCompletion.liftRingHom (maximalIdeal A) (evalTrunc k x hx)
      (evalTrunc_compat k x hx) F =
      AdicCompletion.of (maximalIdeal A) A (substitute k x hx F) := by
    exact ((RingEquiv.ofBijective _
      (algebraMap_completion_bijective (maximalIdeal A))).apply_symm_apply _).symm
  rw [this, AdicCompletion.evalₐ_of]

variable [IsNoetherianRing A]

/-- Krull's intersection theorem improves `𝔪ⁿ` to `(x)ⁿ`. -/
theorem substitute_sub_mem_span (F : MvPowerSeries (Fin d) k) (n : ℕ) :
    substitute k x hx F - aeval x (MvPowerSeries.truncTotal n F) ∈
      Ideal.span (Set.range x) ^ n := by
  refine mem_of_forall_mem_sup_pow fun N => ?_
  have h1 := substitute_sub_mem k x hx F (max n N)
  have h2 := aeval_mem_pow x (MvPowerSeries.truncTotal_sub_truncTotal_mem_pow_idealOfVars
    (le_max_left n N) le_rfl F)
  rw [map_sub] at h2
  have e : substitute k x hx F - aeval x (MvPowerSeries.truncTotal n F) =
      (aeval x (MvPowerSeries.truncTotal (max n N) F) - aeval x (MvPowerSeries.truncTotal n F)) +
        (substitute k x hx F - aeval x (MvPowerSeries.truncTotal (max n N) F)) := by ring
  rw [e]
  exact Submodule.add_mem_sup h2 (Ideal.pow_le_pow_right (le_max_right n N) h1)

/-- On polynomials the substitution is evaluation at `x`. -/
theorem substitute_coe (p : MvPolynomial (Fin d) k) : substitute k x hx p = aeval x p := by
  rw [← sub_eq_zero, ← Ideal.mem_bot]
  refine mem_of_forall_mem_sup_pow fun N => Submodule.mem_sup_right ?_
  have h1 := substitute_sub_mem k x hx (p : MvPowerSeries (Fin d) k) N
  have h2 := Ideal.pow_right_mono hx N (aeval_mem_pow x
    ((mem_pow_idealOfVars_iff' N (MvPowerSeries.truncTotal N (p : MvPowerSeries (Fin d) k) - p)).mpr
      fun β hβ => by rw [coeff_sub, MvPowerSeries.coeff_truncTotal _ hβ, coeff_coe, sub_self]))
  rw [map_sub] at h2
  simpa using add_mem h1 h2

/-- The substitution as a homomorphism of `k`-algebras. -/
def substituteₐ : MvPowerSeries (Fin d) k →ₐ[k] A :=
  { substitute k x hx with
    commutes' := fun c => by
      change substitute k x hx (algebraMap k _ c) = _
      rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply, ← coe_C,
        substitute_coe, aeval_C] }

theorem substitute_injective (hd : ringKrullDim A = d)
    (hr : (Ideal.span (Set.range x)).radical = maximalIdeal A) :
    Function.Injective (substitute k x hx) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro F hF
  by_contra hne
  have ex : ∃ s, ∃ β : Fin d →₀ ℕ, β.degree = s ∧ MvPowerSeries.coeff β F ≠ 0 := by
    obtain ⟨β, hβ⟩ : ∃ β, MvPowerSeries.coeff β F ≠ 0 := by
      by_contra! h
      exact hne (MvPowerSeries.ext fun β => by simpa using h β)
    exact ⟨_, β, rfl, hβ⟩
  obtain ⟨β₀, hβ₀, hne₀⟩ := Nat.find_spec ex
  have hmin (β : Fin d →₀ ℕ) (hβ : β.degree < Nat.find ex) : MvPowerSeries.coeff β F = 0 := by
    by_contra h
    exact Nat.find_min ex hβ ⟨β, rfl, h⟩
  set s := Nat.find ex
  set P := MvPowerSeries.truncTotal (s + 1) F
  have hP : P.IsHomogeneous s := by
    intro β hβ
    have h1 : β.degree < s + 1 := by
      by_contra h
      exact hβ (MvPowerSeries.coeff_truncTotal_eq_zero _ (not_lt.mp h))
    rw [MvPowerSeries.coeff_truncTotal _ h1] at hβ
    have h2 : s ≤ β.degree := by
      by_contra h
      exact hβ (hmin β (not_le.mp h))
    have : Finsupp.weight 1 β = β.degree := by
      rw [Finsupp.degree_eq_weight_one]
      rfl
    omega
  have he : eval x (P.map (algebraMap k A)) ∈ Ideal.span (Set.range x) ^ (s + 1) := by
    have := substitute_sub_mem_span k x hx F (s + 1)
    rw [hF, zero_sub, neg_mem_iff] at this
    simpa [eval_map, aeval_def] using this
  have := parameterCoefficients x hd hr (hP.map (algebraMap k A)) he β₀
  rw [coeff_map, MvPowerSeries.coeff_truncTotal _ (by omega)] at this
  exact (mem_maximalIdeal _).mp this ((isUnit_iff_ne_zero.mpr hne₀).map (algebraMap k A))

theorem substitute_finite (hk : Function.Surjective ((residue A).comp (algebraMap k A)))
    (hr : (Ideal.span (Set.range x)).radical = maximalIdeal A) :
    (substitute k x hx).Finite := by
  classical
  obtain ⟨r, g, hg⟩ : ∃ r, ∃ g : Fin r → A, Ideal.span (Set.range g) = maximalIdeal A :=
    Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian _)
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hr.ge (IsNoetherian.noetherian _)
  have hspan₁ (a : A) : ∃ c : Unit → k,
      a - ∑ i, algebraMap k A (c i) * (fun _ => (1 : A)) i ∈ Ideal.span (Set.range g) := by
    obtain ⟨c, hc⟩ := hk (residue A a)
    refine ⟨fun _ => c, ?_⟩
    rw [hg, ← residue_eq_zero_iff]
    simpa [sub_eq_zero] using hc.symm
  let e : (Fin r → Fin N) → A := fun f => ∏ j, g j ^ (f j : ℕ)
  have hspan (a : A) : ∃ c : (Fin r → Fin N) → k,
      a - ∑ f, algebraMap k A (c f) * e f ∈ Ideal.span (Set.range x) := by
    obtain ⟨P, hP, hstep, hP0⟩ := exists_approxSeq g (fun _ : Unit => (1 : A)) hspan₁ a
    have hmem : aeval g (P N ()) ∈ Submodule.span k (Set.range e) := by
      rw [(P N ()).as_sum, map_sum]
      refine Submodule.sum_mem _ fun β hβ => ?_
      have hlt : β.degree < N := by
        by_contra h
        exact (mem_support_iff.mp hβ) (coeff_eq_zero_of_le (P := fun n => P n ())
          (hP0 ()) (fun n => hstep n ()) (not_lt.mp h))
      rw [aeval_monomial, ← Algebra.smul_def]
      refine Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨fun j => ⟨β j, (Finsupp.le_degree j β).trans_lt hlt⟩, ?_⟩)
      simp [e, Finsupp.prod_fintype]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hmem
    refine ⟨c, ?_⟩
    have h1 := hP N
    simp only [Finset.univ_unique, Finset.sum_singleton, mul_one, hg] at h1
    have : ∑ f, algebraMap k A (c f) * e f = aeval g (P N ()) := by
      rw [← hc]
      simp [Algebra.smul_def]
    rw [this]
    exact hN h1
  have key (a : A) : ∃ F : (Fin r → Fin N) → MvPowerSeries (Fin d) k,
      a = ∑ f, substitute k x hx (F f) * e f := by
    obtain ⟨P, hP, hstep, -⟩ := exists_approxSeq x e hspan a
    let F : (Fin r → Fin N) → MvPowerSeries (Fin d) k := fun f β =>
      (P (β.degree + 1) f).coeff β
    refine ⟨F, ?_⟩
    rw [← sub_eq_zero, ← Ideal.mem_bot]
    refine mem_of_forall_mem_sup_pow fun M => Submodule.mem_sup_right
      (Ideal.pow_right_mono hx M ?_)
    have h2 (f : Fin r → Fin N) :
        substitute k x hx (F f) - aeval x (P M f) ∈ Ideal.span (Set.range x) ^ M := by
      have h3 := aeval_mem_pow x ((mem_pow_idealOfVars_iff' M
        (MvPowerSeries.truncTotal M (F f) - P M f)).mpr fun β hβ => by
          rw [coeff_sub, MvPowerSeries.coeff_truncTotal _ hβ, sub_eq_zero]
          exact (coeff_stable (P := fun n => P n f) (fun n => hstep n f) hβ).symm)
      rw [map_sub] at h3
      simpa using add_mem (substitute_sub_mem_span k x hx (F f) M) h3
    have e' : a - ∑ f, substitute k x hx (F f) * e f = (a - ∑ f, aeval x (P M f) * e f) -
        ∑ f, (substitute k x hx (F f) - aeval x (P M f)) * e f := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [e']
    exact sub_mem (hP M) (Ideal.sum_mem _ fun f _ => Ideal.mul_mem_right _ _ (h2 f))
  let := (substitute k x hx).toAlgebra
  refine ⟨⟨Finset.univ.image e, eq_top_iff.mpr fun a _ => ?_⟩⟩
  obtain ⟨F, hF⟩ := key a
  rw [hF]
  refine Submodule.sum_mem _ fun f _ => ?_
  rw [show substitute k x hx (F f) * e f = F f • e f from (Algebra.smul_def _ _).symm]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

end Substitution

/-- Exercise 11.2. Let `A` be a complete Noetherian local ring of dimension `d`, `k ⊆ A` a field
mapping isomorphically onto `A/𝔪`, and `x₁, …, x_d` a system of parameters. The homomorphism
`k[[t₁, …, t_d]] → A` with `tᵢ ↦ xᵢ` is injective, and it makes `A` a finitely generated
module. The second clause identifies it as the substitution: the value of a series is the
`𝔪`-adic limit of the values of its truncations. -/
theorem parameterSeries [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A]
    (k : Type*) [Field k] [Algebra k A]
    (hk : Function.Bijective ((residue A).comp (algebraMap k A)))
    {d : ℕ} (x : Fin d → A) (hd : ringKrullDim A = d)
    (hr : (Ideal.span (Set.range x)).radical = maximalIdeal A) :
    ∃ φ : MvPowerSeries (Fin d) k →ₐ[k] A, (∀ i, φ (MvPowerSeries.X i) = x i) ∧
      (∀ F n, φ F - aeval x (MvPowerSeries.truncTotal n F) ∈ maximalIdeal A ^ n) ∧
      Function.Injective φ ∧ φ.Finite := by
  have hx : Ideal.span (Set.range x) ≤ maximalIdeal A := hr ▸ Ideal.le_radical
  refine ⟨substituteₐ k x hx, fun i => ?_, substitute_sub_mem k x hx,
    substitute_injective k x hx hd hr, substitute_finite k x hx hk.2 hr⟩
  change substitute k x hx (MvPowerSeries.X i) = x i
  rw [← coe_X, substitute_coe, aeval_X]

end AtiyahMacdonald.Chapter10
