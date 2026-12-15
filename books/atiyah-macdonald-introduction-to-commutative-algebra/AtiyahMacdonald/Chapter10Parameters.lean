module
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import AtiyahMacdonald.Chapter10Affine
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public section

namespace AtiyahMacdonald.Chapter10
open MvPolynomial IsLocalRing
variable {A : Type*} [CommRing A] {ι : Type*}

private theorem scaleEval {B : Type*} [CommRing B] (g : A →+* B) (t : ι → B)
    (a : B) {f : MvPolynomial ι A} {s : ℕ} (hf : f.IsHomogeneous s) :
    eval₂ g (fun i => a * t i) f = a ^ s * eval₂ g t f := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e : ∑ i ∈ d.support, d i = s := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hf (mem_support_iff.mp hd)
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

private theorem genericRelation {B : Type*} [CommRing B] [IsDomain B] (g : A →+* B)
    (x : ι → A) (t : ι → B) (a z : B) (ha : a ≠ 0) (rel : ∀ i, z * g (x i) = a * t i)
    {f : MvPolynomial ι A} {s : ℕ} (hf : f.IsHomogeneous s)
    (he : eval x f ∈ Ideal.span (Set.range x) ^ (s+1)) :
    a ∣ z * eval₂ g t f := by
  have incl : Ideal.span {z} * (Ideal.span (Set.range x)).map g ≤ Ideal.span {a} := by
    rw [Ideal.map_span, ← Set.range_comp, Ideal.span_singleton_mul_le_iff]
    intro b hb
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [Function.comp_apply, rel]
      exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    | zero => simp
    | add _ _ _ _ h k => rw [mul_add]; exact Ideal.add_mem _ h k
    | smul r _ _ h => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ h
  have pow := Ideal.pow_right_mono incl (s+1)
  rw [mul_pow, Ideal.span_singleton_pow, Ideal.span_singleton_pow, ← Ideal.map_pow] at pow
  have dv := Ideal.mem_span_singleton.mp
    (Ideal.span_singleton_mul_le_iff.mp pow _ (Ideal.mem_map_of_mem g he))
  have eq : z ^ s * g (eval x f) = a ^ s * eval₂ g t f := by
    rw [eval₂_comp, ← scaleEval _ _ _ hf, ← scaleEval g t _ hf]
    simp_rw [Function.comp_apply, rel]
  rw [pow_succ z, mul_comm (z ^ s), mul_assoc, eq, mul_left_comm, pow_succ] at dv
  exact (mul_dvd_mul_iff_left (pow_ne_zero s ha)).mp dv

variable [IsLocalRing A] [IsNoetherianRing A] {d : ℕ}

omit [IsNoetherianRing A] in
private theorem genericMinimal (x : Fin d → A) (i : Fin d)
    (hr : (Ideal.span (Set.range x)).radical = maximalIdeal A)
    {f : MvPolynomial (Fin d) A} {s : ℕ} (hf : f.IsHomogeneous s)
    (he : eval x f ∈ Ideal.span (Set.range x) ^ (s+1))
    (hn : f ∉ (maximalIdeal A).map C) :
    (maximalIdeal A).map C ∈ (Ideal.span (Set.range fun j : Fin d =>
      X i * C (x j) - C (x i) * X j)).minimalPrimes := by
  let B := MvPolynomial (Fin d) A
  let P : Ideal B := (maximalIdeal A).map C
  have prime : P.IsPrime := by
    unfold P
    rw [← ker_residue, ← MvPolynomial.ker_map]
    exact RingHom.ker_isPrime _
  have mem (j : Fin d) : (C (x j) : B) ∈ P :=
    Ideal.mem_map_of_mem C (hr.le (Ideal.le_radical (Ideal.subset_span (Set.mem_range_self j))))
  refine ⟨⟨prime, Ideal.span_le.mpr ?_⟩, ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact P.sub_mem (P.mul_mem_left _ (mem j)) (P.mul_mem_right _ (mem i))
  intro Q hQ le
  have := hQ.1
  let π := Ideal.Quotient.mk Q
  let g := π.comp (C : A →+* B)
  have rel (j : Fin d) : π (X i) * g (x j) = g (x i) * π (X j) := by
    have e : π (X i * C (x j) - C (x i) * X j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hQ.2 (Ideal.subset_span (Set.mem_range_self j)))
    rwa [map_sub, map_mul, map_mul, sub_eq_zero] at e
  have xi : (X i : B) ∉ P := by
    intro h
    have h1 := MvPolynomial.mem_map_C_iff.mp h (Finsupp.single i 1)
    rw [coeff_X_same] at h1
    exact (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  have zero : g (x i) = 0 := by
    by_contra h
    obtain ⟨b, hb⟩ := genericRelation g x (fun j => π (X j)) _ _ h rel hf he
    have eq : eval₂Hom g (fun j => π (X j)) = π := by
      ext <;> simp [g]
    change π (X i) * eval₂Hom g (fun j => π (X j)) f = _ at hb
    rw [eq] at hb
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hm : X i * f - C (x i) * b ∈ Q := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, map_mul, map_mul, sub_eq_zero]
      exact hb
    exact hn ((prime.mem_or_mem ((P.sub_mem_iff_left (P.mul_mem_right b (mem i))).mp
      (le hm))).resolve_left xi)
  apply Ideal.map_le_iff_le_comap.mpr
  rw [← hr]
  apply le_trans (Ideal.radical_mono (J := Q.comap C) ?_) (Ideal.IsPrime.radical inferInstance).le
  apply Ideal.span_le.mpr
  rintro _ ⟨j, rfl⟩
  change C (x j) ∈ Q
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact (mul_eq_zero.mp ((rel j).trans (by rw [zero, zero_mul]))).resolve_left
    (fun h => xi (le (Ideal.Quotient.eq_zero_iff_mem.mp h)))

/-- 11.20. Work at the generic point of the closed fibre. If one coefficient
survived, d−1 proportionality equations would cut out a prime of height ≥ d. -/
theorem parameterCoefficients (x : Fin d → A) (hd : ringKrullDim A = d)
    (hr : (Ideal.span (Set.range x)).radical = maximalIdeal A)
    {f : MvPolynomial (Fin d) A} {s : ℕ} (hf : f.IsHomogeneous s)
    (he : eval x f ∈ Ideal.span (Set.range x) ^ (s+1)) :
    ∀ m, f.coeff m ∈ maximalIdeal A := by
  classical
  apply MvPolynomial.mem_map_C_iff.mp
  by_contra hn
  cases isEmpty_or_nonempty (Fin d) with
  | inl h =>
    have eq : C (eval x f) = f := by
      clear hn hf he
      induction f using MvPolynomial.induction_on with
      | C a => simp
      | add a b ha hb => simp [ha, hb]
      | mul_X a i _ => exact isEmptyElim i
    exact hn (eq ▸ Ideal.mem_map_of_mem C (hr.le (Ideal.le_radical
      (Ideal.pow_le_self (Nat.succ_ne_zero _) he))))
  | inr h =>
    obtain ⟨i⟩ := h
    let P : Ideal (MvPolynomial (Fin d) A) := (maximalIdeal A).map C
    let y := fun j : Fin d => (X i * C (x j) - C (x i) * X j : MvPolynomial (Fin d) A)
    have hP : P ∈ (Ideal.span (Set.range y)).minimalPrimes := genericMinimal x i hr hf he hn
    have := hP.isPrime
    have hu : P.under A = maximalIdeal A :=
      ((maximalIdeal.isMaximal A).eq_of_le (this.comap (algebraMap A _)).ne_top Ideal.le_comap_map).symm
    have lo := underHeight A P
    rw [hu] at lo
    have md : (maximalIdeal A).height = d := by
      exact WithBot.coe_eq_coe.mp (maximalIdeal_height_eq_ringKrullDim.trans hd)
    rw [md] at lo
    let t := (Finset.univ.erase i).image y
    have e : Ideal.span (Set.range y) = Ideal.span (t : Set _) := by
      apply le_antisymm
      · apply Ideal.span_le.mpr
        rintro _ ⟨j, rfl⟩
        by_cases h : j = i
        · simp [h, y, mul_comm]
        exact Ideal.subset_span (Finset.mem_image.mpr ⟨j, by simp [h], rfl⟩)
      · exact Ideal.span_mono (by simp [t])
    rw [e] at hP
    have u : d ≤ t.card := by exact_mod_cast lo.trans (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hP)
    have v : t.card < d := Finset.card_image_le.trans_lt (by
      simpa using Finset.card_erase_lt_of_mem (Finset.mem_univ i))
    exact (not_lt_of_ge u) v

omit [IsLocalRing A] [IsNoetherianRing A] in
theorem evalOrder (x : ι → A) (f : MvPolynomial ι A) (n : ℕ)
    (h : ∀ m : ι →₀ ℕ, m.degree < n → f.coeff m = 0) :
    eval x f ∈ Ideal.span (Set.range x) ^ n := by
  let q := Ideal.span (Set.range x)
  rw [as_sum f, map_sum]
  apply Ideal.sum_mem
  intro m hm
  have le : n ≤ m.degree := le_of_not_gt (fun lt => mem_support_iff.mp hm (h m lt))
  apply Ideal.pow_le_pow_right le
  rw [eval_monomial]
  apply Ideal.mul_mem_left
  have e : q ^ m.degree = ∏ i ∈ m.support, q ^ m i := by
    rw [Finset.prod_pow_eq_pow_sum]
    rfl
  change _ ∈ q ^ m.degree
  rw [e]
  exact Ideal.prod_mem_prod (fun i _ => Ideal.pow_mem_pow
    (Ideal.subset_span (Set.mem_range_self i)) _)

/-- 11.21. The residue field map need not be onto. -/
theorem parameterIndependence (k : Type*) [Field k] [Algebra k A]
    (x : Fin d → A) (hd : ringKrullDim A = d)
    (hr : (Ideal.span (Set.range x)).radical = maximalIdeal A) :
    AlgebraicIndependent k x := by
  apply algebraicIndependent_iff.mpr
  intro p hp
  let f := MvPolynomial.map (algebraMap k A) p
  have e : eval x f = 0 := by simpa [f, eval_map, aeval_def] using hp
  have van (n : ℕ) : ∀ m : Fin d →₀ ℕ, m.degree < n → p.coeff m = 0 := by
    induction n with
    | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
    | succ n ih =>
      intro m hm
      by_cases lt : m.degree < n
      · exact ih m lt
      have eq : m.degree = n := by omega
      let g := homogeneousComponent n f
      have h := evalOrder x (f - g) (n+1) (by
        intro b hb
        rw [coeff_sub, show g = homogeneousComponent n f from rfl, coeff_homogeneousComponent]
        split
        · simp
        · simp [f, coeff_map, ih b (by omega)])
      rw [map_sub, e, zero_sub, neg_mem_iff] at h
      have hmem := parameterCoefficients x hd hr (homogeneousComponent_mem n f) h m
      rw [coeff_homogeneousComponent, ite_eq_left eq, show f = _ from rfl, coeff_map] at hmem
      apply (show Function.Injective ((residue A).comp (algebraMap k A)) from RingHom.injective _)
      rw [map_zero]
      exact (residue_eq_zero_iff _).mpr hmem
  ext m
  simpa using van (m.degree + 1) m (Nat.lt_succ_self _)

end AtiyahMacdonald.Chapter10
