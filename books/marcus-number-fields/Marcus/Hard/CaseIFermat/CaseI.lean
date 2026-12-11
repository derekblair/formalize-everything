import Mathlib.NumberTheory.FLT.Three
import Marcus.Hard.CaseIFermat.Regular
import Marcus.Hard.CaseIFermat.KummerLemma

/-!
# Case I of Fermat's Last Theorem for regular primes (Marcus, Exercises 1.16–1.28)

Kummer's theorem, Case I: if `p ≥ 5` is a regular prime and `x, y, z` are integers with
`p ∤ xyz`, then `x ^ p + y ^ p ≠ z ^ p`. Marcus guides the reader through the argument in
Exercises 1.16–1.28; the steps are stated here as separate parts of node `X5`, with `ℤ[ω]`
represented by `𝓞 (CyclotomicField p ℚ)` and `ω` by a primitive `p`-th root of unity `ζ` of it.

## Main results

* `Marcus.X5.coprime`: for coprime `x, y` with `p ∤ x + y`, the ideals `(x + ζ ^ i y)`,
  `0 ≤ i < p`, are pairwise relatively prime;
* `Marcus.X5.not_dvd_add`: if `x ^ p + y ^ p = z ^ p` and `p ∤ xyz`, then `p ∤ x + y`;
* `Marcus.X5.ideal_pow`: if `x ^ p + y ^ p = z ^ p`, `x, y` are coprime and `p ∤ xyz`, then
  `(x + ζ y) = I ^ p` for an ideal `I`;
* `Marcus.X5.unit_mul_pow`: if moreover `p` is regular, `x + ζ y = u α ^ p` for a unit `u`;
* `Marcus.X5.pow_modEq`: every `α ∈ ℤ[ζ]` has `α ^ p ≡ m (mod p)` for some `m ∈ ℤ`;
* `Marcus.X5.dvd_coeff`: if an integer `m` divides `∑_{j < p} a_j ζ ^ j` (`a_j ∈ ℤ`) and some
  `a_j = 0`, then `m` divides every `a_j`;
* `Marcus.X5.modEq`: for `p ≥ 5` regular, coprime `x, y`, `x ^ p + y ^ p = z ^ p` and `p ∤ xyz`
  force `x ≡ y (mod p)`;
* `Marcus.X5`: Case I of Fermat's Last Theorem for regular primes `p ≥ 5`;
  `Marcus.X5.of_isRegularPrime` adds `p = 3` (Mathlib's `fermatLastTheoremThree`);
* `Marcus.C1.L1.caseI`: the same consequence, recorded with Kummer's lemma (Marcus Lemma [1.L1]).

## Source and licence

The auxiliary declarations in `Marcus.CaseIFermat` below are ported, with adaptations to this
project's Mathlib pin and to Marcus's regular-prime predicate `Marcus.C1.D2.IsRegularPrime`, from the
`leanprover-community/flt-regular` project (<https://github.com/leanprover-community/flt-regular>,
commit `e66a0cf8a2a9712c414788a98d1020fd8fa52d32`), files
`FltRegular/NumberTheory/Cyclotomic/Rat.lean`, `FltRegular/NumberTheory/Cyclotomic/MoreLemmas.lean`
(`exists_dvd_pow_sub_Int_pow`), `FltRegular/NumberTheory/Cyclotomic/CaseI.lean`,
`FltRegular/NumberTheory/Cyclotomic/CyclRat.lean`, `FltRegular/MayAssume/Lemmas.lean` and
`FltRegular/CaseI/Statement.lean`. flt-regular is distributed under the Apache License 2.0; the
ported code remains the work of the flt-regular contributors.
-/

open NumberField IsCMField Polynomial Finset
open scoped ComplexConjugate

namespace Marcus.CaseIFermat

/-- Instance search finds the algebra `ℚ → CyclotomicField n ℚ` through
`DivisionRing.toRatAlgebra`, for which Mathlib's cyclotomic-extension instance is not found
reducibly; this restates it (flt-regular, `FltRegular/NumberTheory/Cyclotomic/Rat.lean`). -/
local instance instIsCyclotomicExtensionCyclotomicFieldRat (n : ℕ) :
    IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  CyclotomicField.instIsCyclotomicExtensionSingletonNatSetOfCharZero n ℚ

/-! ### `α ^ p` is congruent to a rational integer modulo `p` -/

section PowModP

variable {K : Type*} {p : ℕ} [hpri : Fact p.Prime] [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K]

/-- Every `a ∈ 𝓞 K` has `a ^ p ≡ b ^ p (mod p)` for some `b ∈ ℤ` (flt-regular,
`exists_dvd_pow_sub_Int_pow`). -/
theorem exists_dvd_pow_sub_Int_pow (hp : p ≠ 2) (a : 𝓞 K) :
    ∃ b : ℤ, (p : 𝓞 K) ∣ a ^ p - (b : 𝓞 K) ^ p := by
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ K (Set.mem_singleton p)
    hpri.out.ne_zero
  obtain ⟨b, hb⟩ := hζ.subOneIntegralPowerBasis.exists_gen_dvd_sub a
  obtain ⟨k, e⟩ : (hζ.toInteger - 1 : 𝓞 K) ∣ a - b := by
    rwa [hζ.subOneIntegralPowerBasis_gen] at hb
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hpri.out a (-b)
  obtain ⟨u, hu⟩ := (IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime _ hζ).symm
  rw [(hpri.out.odd_of_ne_two hp).neg_pow, ← sub_eq_add_neg, e, mul_pow, ← sub_eq_add_neg] at hr
  use b, ↑u * ((hζ.toInteger - 1 : 𝓞 K) * k ^ p) - r * a * (-b)
  rw [← sub_eq_iff_eq_add.mpr hr, mul_sub, ← mul_assoc, ← mul_assoc, hu, ← pow_succ,
    Nat.sub_add_cancel hpri.out.one_lt.le]
  ring

end PowModP

/-! ### The complex-conjugation congruence (flt-regular, `Cyclotomic/CaseI.lean`) -/

section Conj

variable {p : ℕ} [hpri : Fact p.Prime] {K : Type*} [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p)

local notation3 "zetaUnit" => (hζ.toInteger_isPrimitiveRoot.isUnit (NeZero.ne p)).unit

/-- A `p`-th power and its complex conjugate are congruent modulo `p`. -/
theorem pow_sub_complexConj_mem [IsCMField K] (α : 𝓞 K) (hp : p ≠ 2) :
    (α ^ p - ringOfIntegersComplexConj K (α ^ p)) ∈
      Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K)) := by
  obtain ⟨a, γ, hγ⟩ := exists_dvd_pow_sub_Int_pow hp α
  rw [Ideal.mem_span_singleton, sub_eq_iff_eq_add.mp hγ, _root_.map_add, _root_.map_mul,
    map_natCast, map_pow, map_intCast, add_sub_add_right_eq_sub, ← mul_sub]
  exact dvd_mul_right _ _

omit [IsCyclotomicExtension {p} ℚ K] in
/-- Complex conjugation negates the exponent of `ζ` in `x + y ζ ^ i`. -/
theorem complexConj_add_mul_zpow [IsCMField K] (x y i : ℤ) :
    ringOfIntegersComplexConj K (x + y * ↑(zetaUnit ^ i) : 𝓞 K) =
      x + y * (zetaUnit ^ (-i) : (𝓞 K)ˣ) := by
  ext
  simp [NumberField.Units.coe_zpow, coe_ringOfIntegersComplexConj,
    show (algebraMap (𝓞 K) K) hζ.toInteger = ζ from rfl, complexConj_zeta hζ]

/-- If `x + y ζ ^ i = u α ^ p`, then `x + y ζ ^ i ≡ ζ ^ (2k) (x + y ζ ^ (-i)) (mod p)` for some
natural `k`. This is where Kummer's lemma is used. -/
theorem exists_int_sum_eq_zero' (hp : p ≠ 2) (x y i : ℤ) {u : (𝓞 K)ˣ} {α : 𝓞 K}
    (h : (x : 𝓞 K) + y * (zetaUnit ^ i : (𝓞 K)ˣ) = u * α ^ p) :
    ∃ k : ℕ, (x : 𝓞 K) + y * (zetaUnit ^ i : (𝓞 K)ˣ) -
      ((zetaUnit ^ k) ^ 2 : (𝓞 K)ˣ) *
        (x + y * (zetaUnit ^ (-i) : (𝓞 K)ˣ)) ∈
      Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K)) := by
  have := IsCyclotomicExtension.Rat.isCMField K (S := {p})
    ⟨p, rfl, lt_of_le_of_ne hpri.out.two_le (Ne.symm hp)⟩
  obtain ⟨k, hroot⟩ := unitsMulComplexConjInv_eq_pow hζ hp u
  refine ⟨k, ?_⟩
  rw [← complexConj_add_mul_zpow hζ, h, ← hroot, Units.val_mul, mul_assoc, ← mul_sub]
  convert Ideal.mul_mem_left _ ↑u (pow_sub_complexConj_mem α hp) using 3
  ext
  simp [coe_ringOfIntegersComplexConj]

/-- Integer-exponent form of `exists_int_sum_eq_zero'`. -/
theorem exists_int_sum_eq_zero (hp : p ≠ 2) (x y i : ℤ) {u : (𝓞 K)ˣ} {α : 𝓞 K}
    (h : (x : 𝓞 K) + y * (zetaUnit ^ i : (𝓞 K)ˣ) = u * α ^ p) :
    ∃ k : ℤ, (x : 𝓞 K) + y * (zetaUnit ^ i : (𝓞 K)ˣ) -
      (zetaUnit ^ (2 * k) : (𝓞 K)ˣ) *
        (x + y * (zetaUnit ^ (-i) : (𝓞 K)ˣ)) ∈
      Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K)) := by
  obtain ⟨k, hk⟩ := exists_int_sum_eq_zero' hζ hp x y i h
  exact ⟨k, by rwa [zpow_mul', zpow_natCast, zpow_ofNat]⟩

end Conj

/-! ### Coprimality of the ideals `(x + η y)` and coefficients (flt-regular, `CyclRat.lean`) -/

section IntFacts

open Ideal IsPrimitiveRoot

variable {p : ℕ}

local notation "R" => 𝓞 (CyclotomicField p ℚ)

/-- In Case I, `p ∤ x + y`. -/
theorem aux_lem_flt [Fact p.Prime] {x y z : ℤ} (H : x ^ p + y ^ p = z ^ p)
    (caseI : ¬↑p ∣ x * y * z) : ¬(p : ℤ) ∣ (x + y : ℤ) := fun habs ↦ by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add] at habs
  replace H := congr_arg (· : ℤ → ZMod p) H.symm
  simp only [Int.cast_add, Int.cast_pow, ZMod.pow_card, habs,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at H
  exact caseI (H.mul_left _)

/-- For coprime `x, y` with `p ∤ x + y` and distinct `p`-th roots of unity `η₁ ≠ 1`, `η₂`, the
ideals `(x + η₁ y)` and `(x + η₂ y)` are coprime (flt-regular, `fltIdeals_coprime2`). -/
theorem fltIdeals_coprime2 [Fact p.Prime] {x y : ℤ} {η₁ η₂ : R}
    (hη₁ : η₁ ∈ nthRootsFinset p (1 : R)) (hη₂ : η₂ ∈ nthRootsFinset p (1 : R))
    (hdiff : η₁ ≠ η₂) (hp : IsCoprime x y)
    (hp2 : ¬(p : ℤ) ∣ (x + y : ℤ)) (hwlog : η₁ ≠ 1) :
    IsCoprime (Ideal.span ({x + η₁ * y} : Set R)) (Ideal.span ({x + η₂ * y} : Set R)) := by
  rw [Ideal.isCoprime_span_singleton_iff]
  have hdvd : (η₁ - 1 : R) ∣ p :=
    sub_one_dvd_natCast_of_pow_eq_one ((mem_nthRootsFinset (NeZero.pos p) 1).mp hη₁) hwlog
  have hcop : IsCoprime (η₁ - 1 : R) (x + y : R) := by
    simpa only [map_add, eq_intCast] using
      (((Nat.prime_iff_prime_int.mp Fact.out).coprime_iff_not_dvd.mpr hp2).map
        (algebraMap ℤ R)).of_isCoprime_of_dvd_left hdvd
  have hroot : IsCoprime (x + η₁ * y : R) (η₁ - 1) := by
    convert hcop.symm.add_mul_left_left y using 1
    ring
  obtain ⟨u, hu⟩ :=
    (isPrimitiveRoot_of_mem_nthRootsFinset Fact.out hη₁
      hwlog).nthRootsFinset_pairwise_associated_sub_one_sub_of_prime Fact.out hη₁ hη₂ hdiff
  have hdiff' : IsCoprime (x + η₁ * y : R) ((η₁ - η₂) * y) := by
    rw [← hu, mul_right_comm, isCoprime_mul_unit_right_right u.isUnit]
    exact hroot.mul_right (hp.intCast.add_mul_right_left η₁)
  convert hdiff'.neg_right.add_mul_right_right 1 using 1
  ring

/-- The ideals `(x + η₁ y)` and `(x + η₂ y)` for distinct `p`-th roots of unity are coprime in
Case I (flt-regular, `fltIdeals_coprime`). -/
theorem fltIdeals_coprime (hpri : p.Prime) {x y z : ℤ}
    (H : x ^ p + y ^ p = z ^ p) {η₁ η₂ : R} (hxy : IsCoprime x y)
    (hη₁ : η₁ ∈ nthRootsFinset p (1 : R)) (hη₂ : η₂ ∈ nthRootsFinset p (1 : R))
    (hdiff : η₁ ≠ η₂) (caseI : ¬↑p ∣ x * y * z) :
    IsCoprime (Ideal.span ({x + η₁ * y} : Set R)) (Ideal.span ({x + η₂ * y} : Set R)) := by
  have : Fact p.Prime := ⟨hpri⟩
  by_cases h : η₁ = 1
  · exact (fltIdeals_coprime2 hη₂ hη₁ hdiff.symm hxy (aux_lem_flt H caseI)
      fun h2 ↦ hdiff (h.trans h2.symm)).symm
  · exact fltIdeals_coprime2 hη₁ hη₂ hdiff hxy (aux_lem_flt H caseI) h

/-- If an integer `m` divides `∑_{j < p} f j • ζ ^ j` and some `f j` vanishes, then `m` divides
every `f j` (flt-regular, `dvd_coeff_cycl_integer`). -/
theorem dvd_coeff_cycl_integer {L : Type*} [Field L] [CharZero L]
    [IsCyclotomicExtension {p} ℚ L] (hp : p.Prime) {ζ : 𝓞 L} (hζ : IsPrimitiveRoot ζ p)
    {f : Fin p → ℤ} (hf : ∃ i, f i = 0) {m : ℤ}
    (hdiv : ↑m ∣ ∑ j, f j • ζ ^ (j : ℕ)) : ∀ j, m ∣ f j := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p.pred, (Nat.succ_pred_prime hp).symm⟩
  have hζ' : IsPrimitiveRoot (ζ : L) (n + 1) := IsPrimitiveRoot.coe_submonoidClass_iff.2 hζ
  set b := hζ'.integralPowerBasis with hb
  have hdim : b.dim = n := by rw [hb, hζ'.integralPowerBasis_dim, Nat.totient_prime hp,
    Nat.add_sub_cancel]
  have hbasis (i : Fin b.dim) : b.basis i = ζ ^ (i : ℕ) := by
    rw [PowerBasis.basis_eq_pow, show b.gen = hζ'.toInteger from hζ'.integralPowerBasis_gen]
    rfl
  have hgeom : ∑ i : Fin n, ζ ^ (i : ℕ) = -ζ ^ n := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ ζ ^ i) n]
    exact eq_neg_of_add_eq_zero_left
      (by simpa [sum_range_succ] using hζ.geom_sum_eq_zero hp.one_lt)
  have hsum : (∑ j, f j • ζ ^ (j : ℕ)) = b.basis.equivFun.symm
      fun i ↦ f ⟨i, (i.isLt.trans_le hdim.le).trans n.lt_succ_self⟩ - f (Fin.last n) := by
    rw [Module.Basis.equivFun_symm_apply, Fintype.sum_equiv (finCongr hdim) _
      (fun i : Fin n ↦ (f ⟨i, i.isLt.trans n.lt_succ_self⟩ - f (Fin.last n)) •
        ζ ^ (i : ℕ))
      fun i ↦ by rw [hbasis]; rfl]
    simp only [sub_smul, sum_sub_distrib, ← Finset.smul_sum, hgeom, smul_neg, sub_neg_eq_add]
    exact Fin.sum_univ_castSucc fun j : Fin (n + 1) ↦ f j • ζ ^ (j : ℕ)
  obtain ⟨y, hy⟩ := hdiv
  rw [hsum, ← zsmul_eq_mul] at hy
  have key (i : Fin b.dim) :
      m ∣ f ⟨i, (i.isLt.trans_le hdim.le).trans n.lt_succ_self⟩ - f (Fin.last n) := by
    convert b.basis.dvd_coord_smul i y m
    rw [← hy, b.basis.coord_equivFun_symm]
  have hlast : m ∣ f (Fin.last n) := by
    obtain ⟨i, hi⟩ := hf
    rcases (Nat.lt_succ_iff.mp i.isLt).eq_or_lt with h | h
    · simp [← show i = Fin.last n from Fin.ext h, hi]
    · simpa [hi] using key ⟨i, hdim.symm ▸ h⟩
  intro j
  rcases (Nat.lt_succ_iff.mp j.isLt).eq_or_lt with h | h
  · exact (show j = Fin.last n from Fin.ext h) ▸ hlast
  · simpa using (key ⟨j, hdim.symm ▸ h⟩).add hlast

end IntFacts

/-! ### Reductions (flt-regular, `MayAssume/Lemmas.lean`) -/

section MayAssume

/-- Dividing a solution by the gcd of `{a, b, c}`. -/
theorem mayAssume_coprime {a b c : ℤ} {n : ℕ} (H : a ^ n + b ^ n = c ^ n)
    (hprod : a * b * c ≠ 0) :
    letI d := ({a, b, c} : Finset ℤ).gcd id
    (a / d) ^ n + (b / d) ^ n = (c / d) ^ n ∧
      ({a / d, b / d, c / d} : Finset ℤ).gcd id = 1 ∧ a / d * (b / d) * (c / d) ≠ 0 := by
  have ha : a ≠ 0 := by grind
  set d : ℤ := ({a, b, c} : Finset ℤ).gcd id
  have hadiv : d ∣ a := gcd_dvd (by simp)
  have hbdiv : d ∣ b := gcd_dvd (by simp)
  have hcdiv : d ∣ c := gcd_dvd (by simp)
  have hdzero : d ≠ 0 := fun hd ↦ ha (Finset.gcd_eq_zero_iff.1 hd a (by simp))
  refine ⟨?_, ?_, by grind [Int.ediv_mul_cancel hadiv, Int.ediv_mul_cancel hbdiv,
    Int.ediv_mul_cancel hcdiv]⟩
  · rwa [← mul_left_inj' (pow_ne_zero n hdzero), add_mul, ← mul_pow, ← mul_pow, ← mul_pow,
      Int.ediv_mul_cancel hadiv, Int.ediv_mul_cancel hbdiv, Int.ediv_mul_cancel hcdiv]
  · simpa [gcd_eq_gcd_image, d] using
      Finset.gcd_div_id_eq_one (show a ∈ ({a, b, c} : Finset ℤ) by simp) ha

theorem p_dvd_c_of_ab_of_anegc {p : ℕ} {a b c : ℤ} (hpri : p.Prime)
    (hp : p ≠ 3) (h : a ^ p + b ^ p = c ^ p) (hab : a ≡ b [ZMOD p])
    (hbc : b ≡ -c [ZMOD p]) : ↑p ∣ c := by
  have : Fact p.Prime := ⟨hpri⟩
  replace h := congr_arg (Int.cast (R := ZMod p)) h
  simp only [← ZMod.intCast_eq_intCast_iff, Int.cast_add, Int.cast_pow, ZMod.pow_card,
    Int.cast_neg] at h hab hbc
  have h3c : (3 : ℕ) * (c : ZMod p) = 0 := by grind
  rcases mul_eq_zero.mp h3c with h3 | hc
  · exact absurd ((Nat.dvd_prime Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 p).mp h3))
      (by grind [hpri.ne_one])
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd c p).mp hc

theorem a_not_cong_b {p : ℕ} {a b c : ℤ} (hpri : p.Prime) (hp5 : 5 ≤ p)
    (hprod : a * b * c ≠ 0)
    (h : a ^ p + b ^ p = c ^ p) (hgcd : ({a, b, c} : Finset ℤ).gcd id = 1)
    (caseI : ¬↑p ∣ a * b * c) :
    ∃ x y z : ℤ, x ^ p + y ^ p = z ^ p ∧
      ({x, y, z} : Finset ℤ).gcd id = 1 ∧ ¬x ≡ y [ZMOD p] ∧ x * y * z ≠ 0 ∧
        ¬↑p ∣ x * y * z := by
  if hab : a ≡ b [ZMOD p] then
    refine ⟨a, -c, -b, ?_, ?_, fun habs ↦ caseI
      ((p_dvd_c_of_ab_of_anegc hpri (by lia) h hab (hab.symm.trans habs)).mul_left _),
      by grind, by grind⟩
    · have hodd : Odd p := hpri.odd_of_ne_two (by lia)
      rw [hodd.neg_pow, hodd.neg_pow]
      lia
    · simp only [← hgcd, Finset.gcd_insert, id_eq, ← Int.coe_gcd, Int.neg_gcd,
        ← LawfulSingleton.insert_empty_eq, Finset.gcd_empty, Int.gcd_left_comm]
  else
    exact ⟨a, b, c, h, hgcd, hab, hprod, caseI⟩

end MayAssume

/-! ### The main argument (flt-regular, `CaseI/Statement.lean`) -/

section Statement

variable {p : ℕ}

/-- In a solution with `gcd {a, b, c} = 1`, `a` and `b` are coprime. -/
theorem ab_coprime {a b c : ℤ} (H : a ^ p + b ^ p = c ^ p) (hpzero : p ≠ 0)
    (hgcd : ({a, b, c} : Finset ℤ).gcd id = 1) : IsCoprime a b := by
  refine isCoprime_of_prime_dvd ?_ fun q hq haq hbq ↦ hq.not_dvd_one ?_
  · rintro ⟨rfl, rfl⟩
    simp_all [zero_pow hpzero, eq_comm (a := (0 : ℤ))]
  · rw [← hgcd, Finset.dvd_gcd_iff]
    simp [haq, hbq, hq.dvd_of_dvd_pow (H ▸ dvd_add (dvd_pow haq hpzero) (dvd_pow hbq hpzero))]

private def caseICoeff (a b : ℤ) (k₁ k₂ : ℕ) : ℕ → ℤ := fun j ↦
  (if j = 0 then a else 0) + (if j = 1 then b else 0) -
    (if j = k₁ then a else 0) - (if j = k₂ then b else 0)

private theorem sum_caseICoeff {S : Type*} [Ring S] (hp : 1 < p) (a b : ℤ)
    (k₁ k₂ : Fin p) (ζ : S) :
    ∑ j : Fin p, caseICoeff a b k₁ k₂ j • ζ ^ (j : ℕ) =
      ↑a + ↑b * ζ - ↑a * ζ ^ (k₁ : ℕ) - ↑b * ζ ^ (k₂ : ℕ) := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ caseICoeff a b k₁ k₂ j • ζ ^ j) p]
  simp only [caseICoeff, add_smul, sub_smul, ite_smul, sum_add_distrib,
    sum_sub_distrib, sum_ite, Finset.range_filter_eq]
  simp [Nat.zero_lt_of_lt hp, hp, Fin.is_lt]

private theorem exists_caseICoeff_eq_zero (hp5 : 5 ≤ p) (a b : ℤ)
    (k₁ k₂ : Fin p) : ∃ j : Fin p, caseICoeff a b k₁ k₂ j = 0 := by
  let s : Finset (Fin p) := {⟨0, by lia⟩, ⟨1, by lia⟩, k₁, k₂}
  have hslt : s.card < Fintype.card (Fin p) := by simpa using lt_of_le_of_lt card_le_four hp5
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hslt
  simp only [s, mem_insert, mem_singleton] at hj
  exact ⟨j, by grind [caseICoeff, Fin.ext_iff]⟩

local notation "K" => CyclotomicField p ℚ

local notation "R" => 𝓞 K

/-- A `p`-th-power principal ideal has a generator that is a unit times a `p`-th power, when `p`
is prime to the class number. -/
theorem is_principal_aux {K' : Type*} [Field K'] [NumberField K']
    {a b : ℤ} {ζ : 𝓞 K'} (hreg : p.Coprime <| Fintype.card <| ClassGroup (𝓞 K'))
    {I : Ideal (𝓞 K')} (hI : Ideal.span ({↑a + ζ * ↑b} : Set (𝓞 K')) = I ^ p) :
    ∃ (u : (𝓞 K')ˣ) (α : 𝓞 K'), ↑u * α ^ p = ↑a + ζ * ↑b := by
  obtain ⟨α, hα⟩ : I.IsPrincipal :=
    Ideal.IsPrincipal.of_isPrincipal_pow_of_coprime hreg
      ⟨⟨_, by rw [Ideal.submodule_span_eq, hI]⟩⟩
  rw [Ideal.submodule_span_eq] at hα
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.1 <|
    hI.trans ((congr_arg (· ^ p) hα).trans (Ideal.span_singleton_pow α p))
  exact ⟨u⁻¹, α, by rw [← hu, mul_comm (_ + _), Units.inv_mul_cancel_left]⟩

variable [hpri : Fact p.Prime]

omit hpri in
/-- Marcus's regularity gives the coprimality with the class number used above. -/
theorem coprime_card_of_isRegularPrime (hreg : C1.D2.IsRegularPrime p) :
    p.Coprime (Fintype.card (ClassGroup R)) := by
  obtain ⟨hp, -, hndvd⟩ := (C1.D2.isRegularPrime_iff p).1 hreg
  exact (Nat.Prime.coprime_iff_not_dvd hp).2 hndvd

/-- The cyclotomic ideal generated by `a + ζ b` is a `p`-th power. -/
theorem exists_ideal {a b c : ℤ} (hp2 : p ≠ 2) (H : a ^ p + b ^ p = c ^ p)
    (hab : IsCoprime a b) (caseI : ¬↑p ∣ a * b * c) {ζ : R}
    (hζ : ζ ∈ nthRootsFinset p (1 : R)) :
    ∃ I, Ideal.span ({a + ζ * b} : Set R) = I ^ p := by
  classical
  have H₁ := congr_arg (@Int.cast R _) H
  simp only [Int.cast_add, Int.cast_pow] at H₁
  have hζ' := (IsCyclotomicExtension.zeta_spec p ℚ K).toInteger_isPrimitiveRoot
  rw [hζ'.pow_add_pow_eq_prod_add_mul _ _ (hpri.out.odd_of_ne_two hp2)] at H₁
  replace H₁ := congr_arg (fun x ↦ Ideal.span ({x} : Set R)) H₁
  simp only [← Ideal.prod_span_singleton, ← Ideal.span_singleton_pow] at H₁
  exact Finset.exists_eq_pow_of_mul_eq_pow_of_coprime (fun η₁ hη₁ η₂ hη₂ hη ↦
    fltIdeals_coprime hpri.out H hab hη₁ hη₂ hη caseI) H₁ ζ hζ

/-- The cyclotomic factor `a + ζ b` is a unit times a `p`-th power, for regular `p`. -/
theorem is_principal {a b c : ℤ} {ζ : R} (hreg : C1.D2.IsRegularPrime p)
    (hab : IsCoprime a b) (caseI : ¬↑p ∣ a * b * c)
    (H : a ^ p + b ^ p = c ^ p) (hζ : IsPrimitiveRoot ζ p) :
    ∃ (u : Rˣ) (α : R), ↑u * α ^ p = ↑a + ζ * ↑b := by
  obtain ⟨I, hI⟩ := exists_ideal hreg.2.1 H hab caseI (hζ.mem_nthRootsFinset hpri.out.pos)
  exact is_principal_aux (coprime_card_of_isRegularPrime hreg) hI

/-- Two exponents whose associated cyclotomic linear combination is divisible by `p`. -/
theorem ex_fin_div {a b c : ℤ} {ζ : R} (hreg : C1.D2.IsRegularPrime p)
    (hζ : IsPrimitiveRoot ζ p) (hab : IsCoprime a b)
    (caseI : ¬↑p ∣ a * b * c) (H : a ^ p + b ^ p = c ^ p) :
    ∃ k₁ k₂ : Fin p,
      k₂ ≡ k₁ - 1 [ZMOD p] ∧
        ↑p ∣ ↑a + ↑b * ζ - ↑a * ζ ^ (k₁ : ℕ) - ↑b * ζ ^ (k₂ : ℕ) := by
  have hζ' : IsPrimitiveRoot (ζ : K) p := IsPrimitiveRoot.coe_submonoidClass_iff.2 hζ
  let uζ := (hζ'.toInteger_isPrimitiveRoot.isUnit (NeZero.ne p)).unit
  have hu1 : uζ ^ p = 1 := (hζ.isUnit_unit hpri.out.ne_zero).pow_eq_one
  obtain ⟨u, α, hu⟩ := is_principal hreg hab caseI H hζ
  rw [show ζ = (uζ : R) from rfl, mul_comm _ (↑b : R), ← pow_one uζ] at hu
  obtain ⟨k, hk⟩ := exists_int_sum_eq_zero hζ' hreg.2.1 a b 1 hu.symm
  simp only [zpow_one, zpow_neg, Ideal.mem_span_singleton] at hk
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hpri.out.ne_zero
  have hlt (m : ℤ) : (m % p).toNat < p :=
    (Int.toNat_lt (Int.emod_nonneg m hp0)).mpr
      (Int.emod_lt_of_pos m (by exact_mod_cast hpri.out.pos))
  refine ⟨⟨(2 * k % p).toNat, hlt _⟩, ⟨((2 * k - 1) % p).toNat, hlt _⟩, ?_, ?_⟩
  · simp [Int.toNat_of_nonneg (Int.emod_nonneg _ hp0), ← ZMod.intCast_eq_intCast_iff]
  · have hpow (m : ℤ) : ζ ^ (m % p).toNat = (uζ ^ m : Rˣ) := by
      rw [zpow_eq_zpow_emod' m hu1, ← Int.toNat_of_nonneg (Int.emod_nonneg m hp0), zpow_natCast]
      rfl
    convert hk using 1
    rw [hpow, hpow, sub_eq_add_neg (2 * k) 1, zpow_add, zpow_neg, zpow_one]
    push_cast
    dsimp only [uζ]
    change _ = _ + ↑b * ζ - _
    ring

/-- Case I under the additional hypotheses `a, b` coprime and `a ≢ b (mod p)`. -/
theorem caseI_easier {a b c : ℤ} (hreg : C1.D2.IsRegularPrime p) (hp5 : 5 ≤ p)
    (hab' : IsCoprime a b) (hab : ¬a ≡ b [ZMOD p])
    (caseI : ¬↑p ∣ a * b * c) :
    a ^ p + b ^ p ≠ c ^ p := by
  set ζ := IsCyclotomicExtension.zeta p ℤ R
  have hζ := IsCyclotomicExtension.zeta_spec p ℤ R
  intro H
  obtain ⟨k₁, k₂, hcong, hdiv⟩ := ex_fin_div hreg hζ hab' caseI H
  have key : ↑(p : ℤ) ∣ ∑ j : Fin p, caseICoeff a b k₁ k₂ j • ζ ^ (j : ℕ) :=
    (sum_caseICoeff hpri.out.one_lt a b k₁ k₂ ζ).symm ▸ hdiv
  have hall := dvd_coeff_cycl_integer hpri.out hζ (exists_caseICoeff_eq_zero hp5 a b k₁ k₂) key
  by_cases hk₁ : (k₁ : ℕ) = 0
  · have hk₂ : (k₂ : ℕ) ≠ 1 := fun hk₂ ↦ by
      have hp2z : (p : ℤ) ∣ 2 := Int.dvd_neg.mp (by simpa [hk₁, hk₂] using hcong.dvd)
      lia [Nat.le_of_dvd two_pos (by exact_mod_cast hp2z : p ∣ 2)]
    have hb : (p : ℤ) ∣ b := by simpa [caseICoeff, hk₁, hk₂, Ne.symm hk₂] using hall ⟨1, by lia⟩
    exact caseI ((hb.mul_left a).mul_right c)
  · by_cases hk₂ : (k₂ : ℕ) = 0
    · have habdvd : (p : ℤ) ∣ a - b := by
        simpa [caseICoeff, hk₁, Ne.symm hk₁, hk₂] using hall ⟨0, by lia⟩
      exact hab (Int.modEq_iff_dvd.mpr (by simpa only [neg_sub] using habdvd.neg_right))
    · have ha : (p : ℤ) ∣ a := by
        simpa [caseICoeff, hk₁, hk₂, Ne.symm hk₁, Ne.symm hk₂] using hall ⟨0, by lia⟩
      exact caseI ((ha.mul_right b).mul_right c)

/-- Case I for regular primes `p ≥ 5`, by reduction to `caseI_easier`. -/
theorem caseI {a b c : ℤ} (hreg : C1.D2.IsRegularPrime p) (hp5 : 5 ≤ p)
    (hI : ¬↑p ∣ a * b * c) : a ^ p + b ^ p ≠ c ^ p := by
  intro H
  have hprod : a * b * c ≠ 0 := fun h ↦ hI (by simp [h])
  let d := ({a, b, c} : Finset ℤ).gcd id
  have hdiv : ¬↑p ∣ a / d * (b / d) * (c / d) := by
    contrapose hI with hdiv
    have hadiv : d ∣ a := gcd_dvd (by simp)
    have hbdiv : d ∣ b := gcd_dvd (by simp)
    have hcdiv : d ∣ c := gcd_dvd (by simp)
    rw [← Int.ediv_mul_cancel hadiv, ← Int.ediv_mul_cancel hbdiv, ← Int.ediv_mul_cancel hcdiv]
    convert hdiv.mul_right (d * d * d) using 1
    ring
  rcases mayAssume_coprime H hprod with ⟨Hxyz, hunit, hprodxyx⟩
  obtain ⟨x, y, z, H1, H2, H3, _, H5⟩ :=
    a_not_cong_b hpri.out hp5 hprodxyx Hxyz hunit hdiv
  exact caseI_easier hreg hp5 (ab_coprime H1 hpri.out.ne_zero H2) H3 H5 H1

end Statement

end Marcus.CaseIFermat

namespace Marcus

open Marcus.CaseIFermat

attribute [local instance] Marcus.CaseIFermat.instIsCyclotomicExtensionCyclotomicFieldRat

/-- **`X5`** — Marcus, Exercises 1.16–1.28 (pp. 7–8).
Pairwise coprimality: if `x, y` are coprime integers and `p ∤ x + y` (which holds in Case I, see
`X5.not_dvd_add`), the ideals `(x + ζ ^ i y)`, `0 ≤ i < p`, are pairwise relatively prime. -/
theorem X5.coprime {p : ℕ} [Fact p.Prime] {x y : ℤ} (hxy : IsCoprime x y)
    (hadd : ¬ (p : ℤ) ∣ x + y) {ζ : 𝓞 (CyclotomicField p ℚ)} (hζ : IsPrimitiveRoot ζ p)
    {i j : ℕ} (hi : i < p) (hj : j < p) (hij : i ≠ j) :
    Ideal.span {(x : 𝓞 (CyclotomicField p ℚ)) + ζ ^ i * y} ⊔
      Ideal.span {(x : 𝓞 (CyclotomicField p ℚ)) + ζ ^ j * y} = ⊤ := by
  have hmem (k : ℕ) : ζ ^ k ∈ nthRootsFinset p (1 : 𝓞 (CyclotomicField p ℚ)) := by
    rw [mem_nthRootsFinset (Fact.out : p.Prime).pos, ← pow_mul, mul_comm, pow_mul,
      hζ.pow_eq_one, one_pow]
  have hne : ζ ^ i ≠ ζ ^ j := fun h ↦ hij (hζ.pow_inj hi hj h)
  rw [← Ideal.isCoprime_iff_sup_eq]
  by_cases h1 : ζ ^ i = 1
  · exact (fltIdeals_coprime2 (hmem j) (hmem i) hne.symm hxy hadd
      fun h2 ↦ hne (h1.trans h2.symm)).symm
  · exact fltIdeals_coprime2 (hmem i) (hmem j) hne hxy hadd h1

/-- **`X5`** — Marcus, Exercises 1.16–1.28 (pp. 7–8).
In Case I (`x ^ p + y ^ p = z ^ p` with `p ∤ xyz`), `p` does not divide `x + y`. -/
theorem X5.not_dvd_add {p : ℕ} [Fact p.Prime] {x y z : ℤ} (H : x ^ p + y ^ p = z ^ p)
    (hxyz : ¬ (p : ℤ) ∣ x * y * z) : ¬ (p : ℤ) ∣ x + y :=
  aux_lem_flt H hxyz

/-- **`X5`** — Marcus, Exercises 1.16–1.28 (pp. 7–8).
If `x ^ p + y ^ p = z ^ p` with `x, y` coprime and `p ∤ xyz` (`p` an odd prime), the ideal
`(x + ζ y)` of `ℤ[ζ]` is the `p`-th power of an ideal. -/
theorem X5.ideal_pow {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {x y z : ℤ}
    (H : x ^ p + y ^ p = z ^ p) (hxy : IsCoprime x y) (hxyz : ¬ (p : ℤ) ∣ x * y * z)
    {ζ : 𝓞 (CyclotomicField p ℚ)} (hζ : IsPrimitiveRoot ζ p) :
    ∃ I : Ideal (𝓞 (CyclotomicField p ℚ)),
      Ideal.span {(x : 𝓞 (CyclotomicField p ℚ)) + ζ * y} = I ^ p :=
  exists_ideal hp H hxy hxyz (hζ.mem_nthRootsFinset (Fact.out : p.Prime).pos)

/-- **`X5`** — Marcus, Exercises 1.16–1.28 (pp. 7–8).
If moreover `p` is regular, `x + ζ y = u α ^ p` for a unit `u` and some `α ∈ ℤ[ζ]`. -/
theorem X5.unit_mul_pow {p : ℕ} (hreg : C1.D2.IsRegularPrime p) {x y z : ℤ}
    (H : x ^ p + y ^ p = z ^ p) (hxy : IsCoprime x y) (hxyz : ¬ (p : ℤ) ∣ x * y * z)
    {ζ : 𝓞 (CyclotomicField p ℚ)} (hζ : IsPrimitiveRoot ζ p) :
    ∃ (u : (𝓞 (CyclotomicField p ℚ))ˣ) (α : 𝓞 (CyclotomicField p ℚ)),
      (x : 𝓞 (CyclotomicField p ℚ)) + ζ * y = u * α ^ p := by
  have : Fact p.Prime := ⟨hreg.1⟩
  obtain ⟨u, α, h⟩ := is_principal hreg hxy hxyz H hζ
  exact ⟨u, α, h.symm⟩

/-- **`X5`** — Marcus, Exercises 1.16–1.28 (pp. 7–8).
For an odd prime `p`, every `α ∈ ℤ[ζ]` satisfies `α ^ p ≡ m (mod p)` for some `m ∈ ℤ`. -/
theorem X5.pow_modEq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (α : 𝓞 (CyclotomicField p ℚ)) :
    ∃ m : ℤ, (p : 𝓞 (CyclotomicField p ℚ)) ∣ α ^ p - m := by
  obtain ⟨b, hb⟩ := exists_dvd_pow_sub_Int_pow hp α
  exact ⟨b ^ p, by push_cast; exact hb⟩

/-- **`X5`** — Marcus, Exercises 1.16–1.28 (pp. 7–8).
Coefficients: if an integer `m` divides `∑_{j < p} a_j ζ ^ j` in `ℤ[ζ]`, with `a_j ∈ ℤ` and some
`a_j = 0`, then `m` divides every `a_j` (Marcus uses `m = p`). -/
theorem X5.dvd_coeff {p : ℕ} [Fact p.Prime] {ζ : 𝓞 (CyclotomicField p ℚ)}
    (hζ : IsPrimitiveRoot ζ p) {a : Fin p → ℤ} (h0 : ∃ i, a i = 0) {m : ℤ}
    (hdvd : (m : 𝓞 (CyclotomicField p ℚ)) ∣ ∑ j : Fin p, (a j : 𝓞 (CyclotomicField p ℚ)) *
      ζ ^ (j : ℕ)) :
    ∀ j, m ∣ a j :=
  dvd_coeff_cycl_integer (Fact.out : p.Prime) hζ h0 (by simpa only [zsmul_eq_mul] using hdvd)

/-- **`X5`** — Marcus, Exercises 1.16–1.28 (pp. 7–8).
For a regular prime `p ≥ 5`, coprime `x, y` with `x ^ p + y ^ p = z ^ p` and `p ∤ xyz` must
satisfy `x ≡ y (mod p)`. -/
theorem X5.modEq {p : ℕ} (hreg : C1.D2.IsRegularPrime p) (hp5 : 5 ≤ p) {x y z : ℤ}
    (H : x ^ p + y ^ p = z ^ p) (hxy : IsCoprime x y) (hxyz : ¬ (p : ℤ) ∣ x * y * z) :
    x ≡ y [ZMOD p] := by
  have : Fact p.Prime := ⟨hreg.1⟩
  by_contra hne
  exact caseI_easier hreg hp5 hxy hne hxyz H

/-- **`X5`** — Marcus, Exercises 1.16–1.28 (pp. 7–8).
Kummer's theorem, Case I: if `p ≥ 5` is a regular prime and `x, y, z` are integers with
`p ∤ xyz`, then `x ^ p + y ^ p ≠ z ^ p`. -/
theorem X5 {p : ℕ} (hreg : C1.D2.IsRegularPrime p) (hp5 : 5 ≤ p) {x y z : ℤ}
    (hxyz : ¬ (p : ℤ) ∣ x * y * z) : x ^ p + y ^ p ≠ z ^ p := by
  have : Fact p.Prime := ⟨hreg.1⟩
  exact caseI hreg hp5 hxyz

/-- **`X5`** — Marcus, Exercises 1.16–1.28 (pp. 7–8).
Case I for every regular prime, including `p = 3` (from Mathlib's `fermatLastTheoremThree`):
if `p` is regular and `p ∤ xyz`, then `x ^ p + y ^ p ≠ z ^ p`. -/
theorem X5.of_isRegularPrime {p : ℕ} (hreg : C1.D2.IsRegularPrime p) {x y z : ℤ}
    (hxyz : ¬ (p : ℤ) ∣ x * y * z) : x ^ p + y ^ p ≠ z ^ p := by
  have hp := hreg.1
  have hp2 := hreg.2.1
  rcases Nat.lt_or_ge p 5 with h5 | h5
  · have h3 : p = 3 := by
      have := hp.two_le
      interval_cases p
      · exact absurd rfl hp2
      · rfl
      · exact absurd hp (by decide)
    subst h3
    have hprod : x * y * z ≠ 0 := fun h ↦ hxyz (by simp [h])
    exact fermatLastTheoremFor_iff_int.1 fermatLastTheoremThree x y z
      (by grind) (by grind) (by grind)
  · exact X5 hreg h5 hxyz

/-- **`C1.L1`** — Marcus, Lemma [1.L1] (pp. 6–8).
The consequence Marcus draws with Kummer's lemma: Case I of Fermat's Last Theorem for a regular
prime `p ≥ 5` (`x ^ p + y ^ p ≠ z ^ p` when `p ∤ xyz`). -/
theorem C1.L1.caseI {p : ℕ} (hreg : C1.D2.IsRegularPrime p) (hp5 : 5 ≤ p) {x y z : ℤ}
    (hxyz : ¬ (p : ℤ) ∣ x * y * z) : x ^ p + y ^ p ≠ z ^ p :=
  X5 hreg hp5 hxyz

end Marcus
