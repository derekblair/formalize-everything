module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Hensel's lemma

Exercises 10.9 and 10.10, for a local ring `A` that is complete for its maximal ideal `𝔪`.

`exists_isRoot_sub_mem` is Newton's method in an `I`-adically complete ring. Its proof is the
argument of Mathlib's `IsAdicComplete.henselianRing`, which assumes that the polynomial is monic
but never uses it. Exercise 10.10(iii) needs the method for polynomials that are not monic in `y`.

For 10.9 the factors are corrected one power of `𝔪` at a time, as in the book's hint. Each
correction has coefficients in `𝔪ᵏ` and degree below that of its factor. So the factors stay monic
and their coefficients converge, by `exists_limit`.
-/

@[expose] public section

noncomputable section

namespace AtiyahMacdonald.Completions.Hensel

open Polynomial IsLocalRing
open scoped Ring

section Newton

variable {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R]

/-- Newton's method: in an `I`-adically complete ring, a root modulo `I` at which the derivative
is a unit modulo `I` lifts to a root. The polynomial need not be monic. -/
theorem exists_isRoot_sub_mem (f : R[X]) (a₀ : R) (h₁ : f.eval a₀ ∈ I)
    (h₂ : IsUnit (Ideal.Quotient.mk I (f.derivative.eval a₀))) :
    ∃ a : R, f.IsRoot a ∧ a - a₀ ∈ I := by
  classical
  let f' := derivative f
  let c : ℕ → R := fun n => Nat.recOn n a₀ fun _ b => b - f.eval b * (f'.eval b)⁻¹ʳ
  have hc : ∀ n, c (n + 1) = c n - f.eval (c n) * (f'.eval (c n))⁻¹ʳ := by
    intro n
    simp only [c]
  have hc_mod : ∀ n, c n ≡ a₀ [SMOD I] := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => ?_
    rw [hc, sub_eq_add_neg, ← add_zero a₀]
    refine ih.add ?_
    rw [SModEq.zero, Ideal.neg_mem_iff]
    refine I.mul_mem_right _ ?_
    rw [← SModEq.zero] at h₁ ⊢
    exact (ih.eval f).trans h₁
  have hf'c : ∀ n, IsUnit (f'.eval (c n)) := by
    intro n
    have := isLocalHom_of_le_jacobson (IsAdicComplete.le_jacobson I)
    apply IsUnit.of_map (Ideal.Quotient.mk I)
    convert h₂ using 1
    exact SModEq.def.mp ((hc_mod n).eval _)
  have hfcI : ∀ n, f.eval (c n) ∈ I ^ (n + 1) := by
    intro n
    induction n with
    | zero => simpa only [Nat.rec_zero, zero_add, pow_one] using! h₁
    | succ n ih => ?_
    rw [← taylor_eval_sub (c n), hc, sub_eq_add_neg, sub_eq_add_neg,
      add_neg_cancel_comm]
    rw [eval_eq_sum, sum_over_range' _ _ _ (lt_add_of_pos_right _ zero_lt_two), ←
      Finset.sum_range_add_sum_Ico _ (Nat.le_add_left _ _)]
    swap
    · intro i
      rw [zero_mul]
    refine Ideal.add_mem _ ?_ ?_
    · rw [← one_add_one_eq_two, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
        taylor_coeff_zero, taylor_coeff_one, pow_zero, pow_one, mul_one, mul_neg,
        mul_left_comm, Ring.mul_inverse_cancel _ (hf'c n), mul_one, add_neg_cancel]
      exact Ideal.zero_mem _
    · refine Submodule.sum_mem _ ?_
      simp only [Finset.mem_Ico]
      rintro i ⟨h2i, _⟩
      have aux : n + 2 ≤ i * (n + 1) := by trans 2 * (n + 1) <;> nlinarith only [h2i]
      refine Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right aux ?_)
      rw [pow_mul']
      exact Ideal.pow_mem_pow ((Ideal.neg_mem_iff _).2 <| Ideal.mul_mem_right _ _ ih) _
  have aux : ∀ m n, m ≤ n → c m ≡ c n [SMOD (I ^ m • ⊤ : Ideal R)] := by
    intro m n hmn
    rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn
    induction k with
    | zero => rw [add_zero]
    | succ k ih => ?_
    rw [← add_assoc, hc, ← add_zero (c m), sub_eq_add_neg]
    refine ih.add ?_
    symm
    rw [SModEq.zero, Ideal.neg_mem_iff]
    refine Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right ?_ (hfcI _))
    rw [add_assoc]
    exact le_self_add
  obtain ⟨a, ha⟩ := IsPrecomplete.prec' c (aux _ _)
  refine ⟨a, ?_, ?_⟩
  · show f.IsRoot a
    suffices ∀ n, f.eval a ≡ 0 [SMOD (I ^ n • ⊤ : Ideal R)] by exact IsHausdorff.haus' _ this
    intro n
    specialize ha n
    rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one] at ha ⊢
    refine (ha.symm.eval f).trans ?_
    rw [SModEq.zero]
    exact Ideal.pow_le_pow_right le_self_add (hfcI _)
  · show a - a₀ ∈ I
    specialize ha (0 + 1)
    rw [hc, pow_one, ← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one, sub_eq_add_neg] at ha
    rw [← SModEq.sub_mem, ← add_zero a₀]
    refine ha.symm.trans (SModEq.rfl.add ?_)
    rw [SModEq.zero, Ideal.neg_mem_iff]
    exact Ideal.mul_mem_right _ _ h₁

end Newton

section Combination

variable {K : Type*} [Field K]

/-- For coprime `ḡ`, `h̄` with `ḡ` monic, every `q` of degree `< deg ḡ + deg h̄` is
`ā ḡ + b̄ h̄` with `deg ā < deg h̄` and `deg b̄ < deg ḡ`. -/
theorem exists_combination {g h : K[X]} (hg : g.Monic) (hgh : IsCoprime g h)
    {q : K[X]} (hq : q.degree < (g.natDegree + h.natDegree : ℕ)) :
    ∃ a b : K[X], a.degree < h.natDegree ∧ b.degree < g.natDegree ∧ q = a * g + b * h := by
  obtain ⟨σ, τ, e⟩ := hgh
  have hdiv := modByMonic_add_div (q * τ) g
  set b := (q * τ) %ₘ g
  set a := q * σ + (q * τ) /ₘ g * h
  have hb : b.degree < g.natDegree := by
    rw [← degree_eq_natDegree hg.ne_zero]
    exact degree_modByMonic_lt _ hg
  have hsum : q = a * g + b * h := by linear_combination (-q) * e - h * hdiv
  refine ⟨a, b, ?_, hb, hsum⟩
  rcases eq_or_ne a 0 with ha | ha
  · rw [ha, degree_zero]
    exact WithBot.bot_lt_coe _
  have hbh : (b * h).degree < (g.natDegree + h.natDegree : ℕ) := by
    rcases eq_or_ne b 0 with hb0 | hb0
    · rw [hb0, zero_mul, degree_zero]
      exact WithBot.bot_lt_coe _
    have h1 := (natDegree_lt_iff_degree_lt hb0).mpr hb
    have h2 := natDegree_mul_le (p := b) (q := h)
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (show (b * h).natDegree <
      g.natDegree + h.natDegree by omega))
  have hag : (a * g).natDegree < g.natDegree + h.natDegree := by
    rw [natDegree_lt_iff_degree_lt (hg.mul_left_ne_zero ha), show a * g = q - b * h by
      rw [hsum]; ring]
    exact (degree_sub_le _ _).trans_lt (max_lt hq hbh)
  rw [natDegree_mul' (by rw [hg.leadingCoeff, mul_one]; exact leadingCoeff_ne_zero.mpr ha)] at hag
  exact (natDegree_lt_iff_degree_lt ha).mp (by omega)

end Combination

section Factor

variable {A : Type*} [CommRing A] [IsLocalRing A]

theorem sub_mem_of_map_eq {p q : A[X]} (h : p.map (residue A) = q.map (residue A)) :
    p - q ∈ (maximalIdeal A).map C := by
  rw [← ker_residue, ← ker_mapRingHom, RingHom.mem_ker, map_sub, coe_mapRingHom, h, sub_self]

theorem map_eq_zero_of_mem {p : A[X]} (h : p ∈ (maximalIdeal A).map C) :
    p.map (residue A) = 0 := by
  rwa [← ker_residue, ← ker_mapRingHom, RingHom.mem_ker, coe_mapRingHom] at h

omit [IsLocalRing A] in
theorem eq_sum_of_degree_lt {p : A[X]} {n : ℕ} (h : p.degree < n) :
    p = ∑ j ∈ Finset.range n, C (p.coeff j) * X ^ j := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  conv_lhs => rw [as_sum_range' p n ((natDegree_lt_iff_degree_lt hp).mpr h)]
  simp only [C_mul_X_pow_eq_monomial]

/-- A lift `(a, b)` of a combination `Xʲ = ā ḡ + b̄ h̄`, with `deg a < deg h̄` and
`deg b < deg ḡ`. -/
theorem exists_lift_combination {g₀ h₀ : (ResidueField A)[X]} (hg₀ : g₀.Monic)
    (hcop : IsCoprime g₀ h₀) {j : ℕ} (hj : j < g₀.natDegree + h₀.natDegree) :
    ∃ a b : A[X], a ∈ degreeLT A h₀.natDegree ∧ b ∈ degreeLT A g₀.natDegree ∧
      (X ^ j : A[X]).map (residue A) = a.map (residue A) * g₀ + b.map (residue A) * h₀ := by
  obtain ⟨a', b', ha', hb', e⟩ := exists_combination hg₀ hcop (q := X ^ j)
    (by rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr hj)
  obtain ⟨a, rfl, hadeg⟩ := exists_degree_eq_of_mem_lifts
    (mem_lifts_of_surjective (residue_surjective (R := A)) a')
  obtain ⟨b, rfl, hbdeg⟩ := exists_degree_eq_of_mem_lifts
    (mem_lifts_of_surjective (residue_surjective (R := A)) b')
  refine ⟨a, b, mem_degreeLT.mpr (hadeg ▸ ha'), mem_degreeLT.mpr (hbdeg ▸ hb'), ?_⟩
  rw [Polynomial.map_pow, map_X, e]

/-- `(g, h)` lifts `(ḡ, h̄)` to monic polynomials whose product is `f` modulo `𝔪ᵏ`. -/
structure Approx (f : A[X]) (g₀ h₀ : (ResidueField A)[X]) (k : ℕ) (g h : A[X]) : Prop where
  monic_left : g.Monic
  monic_right : h.Monic
  map_left : g.map (residue A) = g₀
  map_right : h.map (residue A) = h₀
  sub_mem : f - g * h ∈ (maximalIdeal A ^ k).map C

theorem Approx.natDegree_left {f : A[X]} {g₀ h₀ : (ResidueField A)[X]} {k : ℕ} {g h : A[X]}
    (H : Approx f g₀ h₀ k g h) : g.natDegree = g₀.natDegree := by
  rw [← H.map_left, H.monic_left.natDegree_map]

theorem Approx.natDegree_right {f : A[X]} {g₀ h₀ : (ResidueField A)[X]} {k : ℕ} {g h : A[X]}
    (H : Approx f g₀ h₀ k g h) : h.natDegree = h₀.natDegree := by
  rw [← H.map_right, H.monic_right.natDegree_map]

/-- One correction step: from a factorization modulo `𝔪ᵏ`, `k ≥ 1`, to one modulo `𝔪ᵏ⁺¹`, changing
the factors by polynomials with coefficients in `𝔪ᵏ`. -/
theorem Approx.step {f : A[X]} (hf : f.Monic) {g₀ h₀ : (ResidueField A)[X]} (hg₀ : g₀.Monic)
    (hh₀ : h₀.Monic) (hcop : IsCoprime g₀ h₀) {k : ℕ} (hk : 1 ≤ k) {g h : A[X]}
    (H : Approx f g₀ h₀ k g h) :
    ∃ u v : A[X], u ∈ (maximalIdeal A ^ k).map C ∧ v ∈ (maximalIdeal A ^ k).map C ∧
      Approx f g₀ h₀ (k + 1) (g + u) (h + v) := by
  set n := g₀.natDegree + h₀.natDegree
  choose! a b ha hb hab using fun j (hj : j < n) ↦ exists_lift_combination hg₀ hcop hj
  have hmk : (maximalIdeal A ^ k).map C ≤ (maximalIdeal A).map C :=
    Ideal.map_mono (Ideal.pow_le_self (by omega))
  have hfmap : f.map (residue A) = g₀ * h₀ := by
    have := map_eq_zero_of_mem (hmk H.sub_mem)
    rwa [Polynomial.map_sub, Polynomial.map_mul, H.map_left, H.map_right, sub_eq_zero] at this
  have hgh := H.monic_left.mul H.monic_right
  have hfn : f.natDegree = n := by
    rw [← hf.natDegree_map (residue A), hfmap, hg₀.natDegree_mul hh₀]
  have hghn : (g * h).natDegree = n := by
    rw [H.monic_left.natDegree_mul H.monic_right, H.natDegree_left, H.natDegree_right]
  obtain ⟨e, he⟩ : ∃ e, f - g * h = e := ⟨_, rfl⟩
  have he_deg : e.degree < n := by
    have hd : f.degree = (g * h).degree := by
      rw [degree_eq_natDegree hf.ne_zero, degree_eq_natDegree hgh.ne_zero, hfn, hghn]
    have := degree_sub_lt_left hd hf.ne_zero (by rw [hf.leadingCoeff, hgh.leadingCoeff])
    rwa [he, degree_eq_natDegree hf.ne_zero, hfn] at this
  have he_coeff (j : ℕ) : C (e.coeff j) ∈ (maximalIdeal A ^ k).map C :=
    Ideal.mem_map_of_mem C (Ideal.mem_map_C_iff.mp (he ▸ H.sub_mem) j)
  obtain ⟨u, hu⟩ : ∃ u, ∑ j ∈ Finset.range n, C (e.coeff j) * b j = u := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, ∑ j ∈ Finset.range n, C (e.coeff j) * a j = v := ⟨_, rfl⟩
  have hu_mem : u ∈ (maximalIdeal A ^ k).map C :=
    hu ▸ Submodule.sum_mem _ fun j _ ↦ Ideal.mul_mem_right _ _ (he_coeff j)
  have hv_mem : v ∈ (maximalIdeal A ^ k).map C :=
    hv ▸ Submodule.sum_mem _ fun j _ ↦ Ideal.mul_mem_right _ _ (he_coeff j)
  have hu_deg : u.degree < g.degree := by
    rw [degree_eq_natDegree H.monic_left.ne_zero, H.natDegree_left, ← mem_degreeLT, ← hu]
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (hb j (Finset.mem_range.mp hj))
  have hv_deg : v.degree < h.degree := by
    rw [degree_eq_natDegree H.monic_right.ne_zero, H.natDegree_right, ← mem_degreeLT, ← hv]
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (ha j (Finset.mem_range.mp hj))
  refine ⟨u, v, hu_mem, hv_mem, H.monic_left.add_of_left hu_deg,
    H.monic_right.add_of_left hv_deg, ?_, ?_, ?_⟩
  · rw [Polynomial.map_add, H.map_left, map_eq_zero_of_mem (hmk hu_mem), add_zero]
  · rw [Polynomial.map_add, H.map_right, map_eq_zero_of_mem (hmk hv_mem), add_zero]
  have key : f - (g + u) * (h + v) =
      (∑ j ∈ Finset.range n, C (e.coeff j) * (X ^ j - (a j * g + b j * h))) - u * v := by
    have h1 : g * v + u * h = ∑ j ∈ Finset.range n, C (e.coeff j) * (a j * g + b j * h) := by
      rw [← hu, ← hv, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : f - g * h = ∑ j ∈ Finset.range n, C (e.coeff j) * X ^ j :=
      he.trans (eq_sum_of_degree_lt he_deg)
    rw [show f - (g + u) * (h + v) = (f - g * h) - (g * v + u * h) - u * v by ring, h1, h2,
      ← Finset.sum_sub_distrib]
    simp only [mul_sub]
  rw [key]
  refine _root_.sub_mem (Submodule.sum_mem _ fun j hj ↦ ?_) ?_
  · rw [pow_succ, Ideal.map_mul]
    refine Ideal.mul_mem_mul (he_coeff j) (sub_mem_of_map_eq ?_)
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, H.map_left, H.map_right]
    exact hab j (Finset.mem_range.mp hj)
  · refine Ideal.map_mono (Ideal.pow_le_pow_right (show k + 1 ≤ k + k by omega)) ?_
    rw [pow_add, Ideal.map_mul]
    exact Ideal.mul_mem_mul hu_mem hv_mem

variable [IsAdicComplete (maximalIdeal A) A]

theorem eq_zero_of_forall_mem_pow {x : A} (h : ∀ k, x ∈ maximalIdeal A ^ k) : x = 0 := by
  refine IsHausdorff.haus' (I := maximalIdeal A) _ fun k ↦ ?_
  rw [SModEq.zero, ← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one]
  exact h k

theorem eq_zero_of_forall_mem {p : A[X]} (h : ∀ k, p ∈ (maximalIdeal A ^ k).map C) : p = 0 :=
  ext fun i ↦ eq_zero_of_forall_mem_pow fun k ↦ Ideal.mem_map_C_iff.mp (h k) i

/-- Polynomials of bounded degree whose successive differences have coefficients in `𝔪ᵏ` converge
coefficientwise. -/
theorem exists_limit (p : ℕ → A[X]) (d : ℕ) (hd : ∀ k, p k ∈ degreeLT A d)
    (hp : ∀ k, p (k + 1) - p k ∈ (maximalIdeal A ^ k).map C) :
    ∃ q ∈ degreeLT A d, ∀ k, q - p k ∈ (maximalIdeal A ^ k).map C := by
  have cauchy (i : ℕ) {m n : ℕ} (hmn : m ≤ n) : (p m).coeff i ≡ (p n).coeff i
      [SMOD (maximalIdeal A ^ m • ⊤ : Submodule A A)] := by
    refine (AdicCompletion.isAdicCauchy_iff (maximalIdeal A) A (fun k ↦ (p k).coeff i)).mpr
      (fun k ↦ ?_) hmn
    rw [SModEq.sub_mem, ← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one, ← neg_sub, ← coeff_sub]
    exact neg_mem (Ideal.mem_map_C_iff.mp (hp k) i)
  choose c hc using fun i ↦ IsPrecomplete.prec' (I := maximalIdeal A) _ (fun hmn ↦ cauchy i hmn)
  refine ⟨∑ i ∈ Finset.range d, C (c i) * X ^ i, ?_, fun k ↦ Ideal.mem_map_C_iff.mpr fun i ↦ ?_⟩
  · exact Submodule.sum_mem _ fun i hi ↦ mem_degreeLT.mpr ((degree_C_mul_X_pow_le i (c i)).trans_lt
      (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi)))
  rw [coeff_sub, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hi
  · have := SModEq.sub_mem.mp (hc i k)
    rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one] at this
    rw [← neg_sub]
    exact neg_mem this
  · rw [coeff_eq_zero_of_degree_lt ((mem_degreeLT.mp (hd k)).trans_le
      (WithBot.coe_le_coe.mpr (not_lt.mp hi))), sub_zero]
    exact zero_mem _

/-- **Exercise 10.9** (Hensel's lemma). Over an `𝔪`-adically complete local ring, a factorization
of the reduction of a monic `f` into coprime monic factors lifts to a factorization of `f` into
monic factors. -/
theorem exercise10_9 {f : A[X]} (hf : f.Monic) {g₀ h₀ : (ResidueField A)[X]} (hg₀ : g₀.Monic)
    (hh₀ : h₀.Monic) (hcop : IsCoprime g₀ h₀) (hfgh : f.map (residue A) = g₀ * h₀) :
    ∃ g h : A[X], g.Monic ∧ h.Monic ∧ g.map (residue A) = g₀ ∧ h.map (residue A) = h₀ ∧
      f = g * h := by
  obtain ⟨g₁, hg₁map, -, hg₁⟩ := lifts_and_natDegree_eq_and_monic
    (mem_lifts_of_surjective (residue_surjective (R := A)) g₀) hg₀
  obtain ⟨h₁, hh₁map, -, hh₁⟩ := lifts_and_natDegree_eq_and_monic
    (mem_lifts_of_surjective (residue_surjective (R := A)) h₀) hh₀
  have H₁ : Approx f g₀ h₀ (0 + 1) g₁ h₁ := ⟨hg₁, hh₁, hg₁map, hh₁map, by
    rw [zero_add, pow_one]
    exact sub_mem_of_map_eq (by rw [Polynomial.map_mul, hg₁map, hh₁map, hfgh])⟩
  let S (k : ℕ) := {gh : A[X] × A[X] // Approx f g₀ h₀ (k + 1) gh.1 gh.2}
  have step (k : ℕ) (x : S k) : ∃ y : S (k + 1),
      y.1.1 - x.1.1 ∈ (maximalIdeal A ^ (k + 1)).map C ∧
        y.1.2 - x.1.2 ∈ (maximalIdeal A ^ (k + 1)).map C := by
    obtain ⟨u, v, hu, hv, H⟩ := x.2.step hf hg₀ hh₀ hcop (by omega)
    exact ⟨⟨(x.1.1 + u, x.1.2 + v), H⟩, by simpa using hu, by simpa using hv⟩
  let seq (k : ℕ) : S k := Nat.rec ⟨(g₁, h₁), H₁⟩ (fun k x ↦ (step k x).choose) k
  have hseq (k : ℕ) : seq (k + 1) = (step k (seq k)).choose := rfl
  have hle (k : ℕ) : (maximalIdeal A ^ (k + 1)).map C ≤ (maximalIdeal A ^ k).map C :=
    Ideal.map_mono (Ideal.pow_le_pow_right k.le_succ)
  have hdeg_left (k : ℕ) : (seq k).1.1 ∈ degreeLT A (g₀.natDegree + 1) := by
    rw [mem_degreeLT, degree_eq_natDegree (seq k).2.monic_left.ne_zero,
      (seq k).2.natDegree_left]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)
  have hdeg_right (k : ℕ) : (seq k).1.2 ∈ degreeLT A (h₀.natDegree + 1) := by
    rw [mem_degreeLT, degree_eq_natDegree (seq k).2.monic_right.ne_zero,
      (seq k).2.natDegree_right]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)
  obtain ⟨g, hgdeg, hg⟩ := exists_limit (fun k ↦ (seq k).1.1) _ hdeg_left fun k ↦
    hle k (hseq k ▸ (step k (seq k)).choose_spec.1)
  obtain ⟨h, hhdeg, hh⟩ := exists_limit (fun k ↦ (seq k).1.2) _ hdeg_right fun k ↦
    hle k (hseq k ▸ (step k (seq k)).choose_spec.2)
  -- A limit of monic lifts of degree `r` is a monic lift of degree `r`.
  have limit_monic (q : A[X]) (r : ℕ) (hq : q ∈ degreeLT A (r + 1)) (p : ℕ → A[X])
      (hp : ∀ k, (p k).Monic ∧ (p k).natDegree = r)
      (hqp : ∀ k, q - p k ∈ (maximalIdeal A ^ k).map C) : q.Monic := by
    refine monic_of_degree_le r (Order.le_of_lt_succ (mem_degreeLT.mp hq)) ?_
    have : q.coeff r - 1 = 0 := eq_zero_of_forall_mem_pow fun k ↦ by
      rw [← (hp k).1.coeff_natDegree, (hp k).2, ← coeff_sub]
      exact Ideal.mem_map_C_iff.mp (hqp k) r
    rwa [sub_eq_zero] at this
  have hgm : g.Monic := limit_monic g _ hgdeg _
    (fun k ↦ ⟨(seq k).2.monic_left, (seq k).2.natDegree_left⟩) hg
  have hhm : h.Monic := limit_monic h _ hhdeg _
    (fun k ↦ ⟨(seq k).2.monic_right, (seq k).2.natDegree_right⟩) hh
  refine ⟨g, h, hgm, hhm, ?_, ?_, ?_⟩
  · have := map_eq_zero_of_mem (by simpa using hg 1)
    rwa [Polynomial.map_sub, (seq 1).2.map_left, sub_eq_zero] at this
  · have := map_eq_zero_of_mem (by simpa using hh 1)
    rwa [Polynomial.map_sub, (seq 1).2.map_right, sub_eq_zero] at this
  · refine sub_eq_zero.mp (eq_zero_of_forall_mem fun k ↦ ?_)
    have e : f - g * h = (f - (seq k).1.1 * (seq k).1.2) - (seq k).1.1 * (h - (seq k).1.2) -
        (g - (seq k).1.1) * h := by ring
    rw [e]
    exact sub_mem (sub_mem (hle k (seq k).2.sub_mem) (Ideal.mul_mem_left _ _ (hh k)))
      (Ideal.mul_mem_right _ _ (hg k))

/-- A simple root in the sense of root multiplicity: a root of `p` at which `p'` does not vanish. -/
theorem isRoot_and_not_isRoot_derivative {R : Type*} [CommRing R] {p : R[X]} {t : R}
    (h : p.rootMultiplicity t = 1) : p ≠ 0 ∧ p.IsRoot t ∧ ¬ (derivative p).IsRoot t := by
  have hp : p ≠ 0 := by
    rintro rfl
    rw [rootMultiplicity_zero] at h
    exact zero_ne_one h
  refine ⟨hp, (rootMultiplicity_pos hp).mp (by omega), fun hd ↦ ?_⟩
  have := (one_lt_rootMultiplicity_iff_isRoot hp).mpr ⟨(rootMultiplicity_pos hp).mp (by omega), hd⟩
  omega

/-- **Exercise 10.10(i).** A simple root of `f̄` lifts to a simple root of `f`. The root is simple
both as a root of multiplicity one and in Mathlib's sense that `f'(a)` is a unit. The monic
hypothesis carried over from Exercise 10.9 is not needed. -/
theorem exercise10_10_i (f : A[X]) (α : ResidueField A)
    (hα : (f.map (residue A)).rootMultiplicity α = 1) :
    ∃ a : A, f.rootMultiplicity a = 1 ∧ IsUnit (f.derivative.eval a) ∧ residue A a = α := by
  obtain ⟨hf0, hroot, hder⟩ := isRoot_and_not_isRoot_derivative hα
  obtain ⟨a₀, rfl⟩ := residue_surjective α
  have hres (b : A) (hb : residue A b = residue A a₀) :
      residue A (f.derivative.eval b) ≠ 0 := by
    rwa [← eval₂_at_apply, ← eval_map, ← derivative_map, hb]
  obtain ⟨a, ha, hsub⟩ := exists_isRoot_sub_mem (maximalIdeal A) f a₀
    (by rwa [← residue_eq_zero_iff, ← eval₂_at_apply, ← eval_map])
    ((isUnit_iff_ne_zero (a := residue A _)).mpr (hres a₀ rfl))
  have haa : residue A a = residue A a₀ := by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact hsub
  have hunit := (residue_ne_zero_iff_isUnit _).mp (hres a haa)
  refine ⟨a, ?_, hunit, haa⟩
  have hf : f ≠ 0 := fun h ↦ hf0 (by rw [h, Polynomial.map_zero])
  have h1 := (rootMultiplicity_pos hf).mpr ha
  have h2 : ¬ 1 < f.rootMultiplicity a := fun h ↦
    hunit.ne_zero ((one_lt_rootMultiplicity_iff_isRoot hf).mp h).2
  omega

end Factor

/-- `7` is prime, so `ℤ_[7]` is defined. -/
theorem fact_prime_seven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

attribute [local instance] fact_prime_seven

/-- **Exercise 10.10(ii).** `2` is a square in the `7`-adic integers. -/
theorem exercise10_10_ii : IsSquare (2 : ℤ_[7]) := by
  have h7 : (7 : ℤ_[7]) ∈ maximalIdeal ℤ_[7] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.subset_span (by norm_num)
  have h₁ : (X ^ 2 - C 2 : ℤ_[7][X]).eval 3 ∈ maximalIdeal ℤ_[7] := by
    norm_num [h7]
  have h₂ : IsUnit (Ideal.Quotient.mk (maximalIdeal ℤ_[7])
      ((derivative (X ^ 2 - C 2 : ℤ_[7][X])).eval 3)) := by
    have : Ideal.Quotient.mk (maximalIdeal ℤ_[7]) ((derivative (X ^ 2 - C 2)).eval 3) = -1 := by
      rw [← map_one (Ideal.Quotient.mk _), ← map_neg, Ideal.Quotient.eq]
      convert h7 using 1
      norm_num
    rw [this]
    exact isUnit_one.neg
  obtain ⟨a, ha, -⟩ := exists_isRoot_sub_mem (maximalIdeal ℤ_[7]) _ 3 h₁ h₂
  refine ⟨a, ?_⟩
  have : a ^ 2 - 2 = 0 := by simpa using ha
  linear_combination -this

open Polynomial.Bivariate in
/-- **Exercise 10.10(iii).** If `y = a₀` is a simple root of `f(0, y)`, the curve `f = 0` has a
formal branch `y(x) = a₀ + a₁ x + ⋯` through `(0, a₀)`. A polynomial in `x` and `y` is an element
of `k[X][Y]`, with `x` the inner variable. -/
theorem exercise10_10_iii {k : Type*} [Field k] (f : k[X][Y]) (a₀ : k)
    (h : (f.map (evalRingHom 0)).rootMultiplicity a₀ = 1) :
    ∃ y : PowerSeries k, PowerSeries.constantCoeff y = a₀ ∧
      (f.map (coeToPowerSeries.ringHom : k[X] →+* PowerSeries k)).eval y = 0 := by
  obtain ⟨-, hroot, hder⟩ := isRoot_and_not_isRoot_derivative h
  set ψ : k[X] →+* PowerSeries k := coeToPowerSeries.ringHom
  have hψ : PowerSeries.constantCoeff.comp ψ = evalRingHom 0 := by
    ext p
    · simp [ψ]
    · simp [ψ, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hcc (g : k[X][Y]) (y : PowerSeries k) : PowerSeries.constantCoeff ((g.map ψ).eval y) =
      (g.map (evalRingHom 0)).eval (PowerSeries.constantCoeff y) := by
    rw [eval_map, hom_eval₂, hψ, ← eval_map]
  have h₁ : (f.map ψ).eval (PowerSeries.C a₀) ∈ Ideal.span {PowerSeries.X} := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, hcc, PowerSeries.constantCoeff_C]
    exact hroot
  have h₂ : IsUnit (Ideal.Quotient.mk (Ideal.span {PowerSeries.X})
      ((f.map ψ).derivative.eval (PowerSeries.C a₀))) := by
    refine IsUnit.map _ (PowerSeries.isUnit_iff_constantCoeff.mpr ?_)
    rw [derivative_map, hcc, PowerSeries.constantCoeff_C, ← derivative_map]
    exact isUnit_iff_ne_zero.mpr hder
  obtain ⟨y, hy, hsub⟩ := exists_isRoot_sub_mem _ _ _ h₁ h₂
  refine ⟨y, ?_, hy⟩
  have := PowerSeries.X_dvd_iff.mp (Ideal.mem_span_singleton.mp hsub)
  rwa [map_sub, PowerSeries.constantCoeff_C, sub_eq_zero] at this

end AtiyahMacdonald.Completions.Hensel

end
