import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits

/-!
# Kummer's lemma on the units of `ℤ[ω_p]` (Marcus, Lemma [1.L1] and Exercise 2.12)

For an odd prime `p` and `ω` a primitive `p`-th root of unity, every unit `u` of `ℤ[ω]` satisfies
`u / ū = ω ^ k` for some `k`, where the bar is complex conjugation.

Following the global conventions, `ℤ[ω]` is the ring of integers `𝓞 K` of a field `K` with
`IsCyclotomicExtension {p} ℚ K`, `ω` is a primitive `p`-th root of unity `ζ : K`, and `K` is
placed inside `ℂ` by an arbitrary embedding `φ : K →+* ℂ`, so that `ū` is
`conj (φ u)`. The exponent `k` produced below does not depend on `φ`. The same statement is also
given intrinsically, with complex conjugation the automorphism `NumberField.IsCMField.complexConj`
of the CM field `K`.

## Main results

* `Marcus.X8.pm`: `u / ū = ± ω ^ k` (the quotient is a root of unity of `K`);
* `Marcus.X8.not_dvd_two`: `1 - ω` does not divide `2` in `ℤ[ω]`;
* `Marcus.X8.ne_neg`: the minus sign is impossible;
* `Marcus.X8`, `Marcus.C1.L1`: `u / ū = ω ^ k`; `Marcus.C1.L1.complexConj` is the intrinsic form.

## Source and licence

The auxiliary lemmas `quotient_comp_eq`, `complexConj_zeta`, `unitsMulComplexConjInv_mod`,
`unitsMulComplexConjInv_ne_neg` and `unitsMulComplexConjInv_eq_pow` in `Marcus.CaseIFermat` are
ported, with adaptations to this project's Mathlib pin, from the `leanprover-community/flt-regular`
project (<https://github.com/leanprover-community/flt-regular>, commit
`e66a0cf8a2a9712c414788a98d1020fd8fa52d32`, files
`FltRegular/NumberTheory/Cyclotomic/MoreLemmas.lean` (`quotient_zero_sub_one_comp_aut`) and
`FltRegular/NumberTheory/Cyclotomic/UnitLemmas.lean` (`complexConj_zeta`,
`unit_inv_conj_not_neg_zeta_runity_aux`, `unit_inv_conj_not_neg_zeta_runity`,
`unit_inv_conj_is_root_of_unity`)). flt-regular is distributed under the Apache License 2.0;
the ported code remains the work of the flt-regular contributors.
-/

open NumberField IsCMField
open scoped ComplexConjugate

namespace Marcus.CaseIFermat

variable {p : ℕ} [hpri : Fact p.Prime] {K : Type*} [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p)

local notation3 "η" => (hζ.toInteger_isPrimitiveRoot.isUnit (NeZero.ne p)).unit

/-- Every ring endomorphism of `𝓞 K` induces the identity modulo `ζ - 1` (flt-regular,
`quotient_zero_sub_one_comp_aut`). -/
theorem quotient_comp_eq (σ : 𝓞 K →+* 𝓞 K) :
    (Ideal.Quotient.mk (Ideal.span {(hζ.toInteger : 𝓞 K) - 1})).comp σ =
      Ideal.Quotient.mk _ := by
  apply RingHom.toIntAlgHom_injective
  apply hζ.integralPowerBasis.algHom_ext
  rw [hζ.integralPowerBasis_gen]
  simp only [RingHom.toIntAlgHom, AlgHom.coe_mk, RingHom.coe_comp, Function.comp_apply,
    Ideal.Quotient.eq, Ideal.mem_span_singleton]
  exact hζ.toInteger_isPrimitiveRoot.sub_one_dvd_sub hpri.out
    ((Polynomial.mem_nthRootsFinset (NeZero.pos p) 1).mpr
      (by rw [← map_pow, hζ.toInteger_isPrimitiveRoot.pow_eq_one, map_one]))
    (hζ.toInteger_isPrimitiveRoot.mem_nthRootsFinset (NeZero.pos p))

omit [IsCyclotomicExtension {p} ℚ K] in
include hζ in
/-- Complex conjugation sends `ζ` to `ζ⁻¹` (flt-regular, `complexConj_zeta`). -/
theorem complexConj_zeta [IsCMField K] : complexConj K ζ = ζ⁻¹ :=
  complexConj_torsion (K := K) ⟨η, (CommGroup.mem_torsion _).2 <|
    isOfFinOrder_iff_pow_eq_one.2 ⟨p, NeZero.pos p, Units.ext (Subtype.ext hζ.pow_eq_one)⟩⟩

/-- `u / ū ≡ 1` modulo `ζ - 1` (flt-regular, `unit_inv_conj_not_neg_zeta_runity_aux`). -/
theorem unitsMulComplexConjInv_mod [IsCMField K] (u : (𝓞 K)ˣ) :
    algebraMap (𝓞 K) (𝓞 K ⧸ Ideal.span {(hζ.toInteger : 𝓞 K) - 1})
      (unitsMulComplexConjInv K u).val = 1 := by
  have hmap := Units.coe_map_inv (N := 𝓞 K ⧸ Ideal.span {(hζ.toInteger : 𝓞 K) - 1})
    (algebraMap (𝓞 K) (𝓞 K ⧸ Ideal.span {(hζ.toInteger : 𝓞 K) - 1})) (unitsComplexConj K u)
  rw [unitsMulComplexConjInv_apply, Units.val_mul, map_mul, ← MonoidHom.coe_ofClass, ← hmap,
    Units.mul_inv_eq_one, Units.coe_map, MonoidHom.coe_ofClass]
  exact (RingHom.congr_fun (quotient_comp_eq hζ
    (ringOfIntegersComplexConj K).toRingEquiv.toRingHom) (u : 𝓞 K)).symm

/-- `u / ū` is never `-ζ ^ n` (flt-regular, `unit_inv_conj_not_neg_zeta_runity`). -/
theorem unitsMulComplexConjInv_ne_neg [IsCMField K] (hp : p ≠ 2) (u : (𝓞 K)ˣ) (n : ℕ) :
    u * (unitsComplexConj K u)⁻¹ ≠ -η ^ n := fun H ↦ by
  have hμ : algebraMap (𝓞 K) (𝓞 K ⧸ Ideal.span {(hζ.toInteger : 𝓞 K) - 1})
      ((η : 𝓞 K) ^ n) = 1 := by
    rw [map_pow, Ideal.Quotient.algebraMap_eq, IsUnit.unit_spec,
      (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mpr (Ideal.mem_span_singleton_self _), one_pow]
  have hμ' : algebraMap (𝓞 K) (𝓞 K ⧸ Ideal.span {(hζ.toInteger : 𝓞 K) - 1})
      ((η : 𝓞 K) ^ n) = -1 := by
    rw [← neg_eq_iff_eq_neg, ← map_neg, ← Units.val_pow_eq_pow_val, ← Units.val_neg, ← H]
    exact unitsMulComplexConjInv_mod hζ u
  apply (IsCyclotomicExtension.Rat.two_notMem_span_zeta_sub_one' _ hζ
    (lt_of_le_of_ne hpri.out.two_le (Ne.symm hp)))
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_ofNat, ← one_add_one_eq_two,
    ← neg_eq_iff_add_eq_zero]
  exact hμ'.symm.trans hμ

/-- `u / ū` is the square of a power of `ζ` (flt-regular, `unit_inv_conj_is_root_of_unity`). -/
theorem unitsMulComplexConjInv_eq_pow [IsCMField K] (hp : p ≠ 2) (u : (𝓞 K)ˣ) :
    ∃ m : ℕ, u * (unitsComplexConj K u)⁻¹ = (η ^ m) ^ 2 := by
  have hpo : Odd p := hpri.out.odd_of_ne_two hp
  have hroot : IsOfFinOrder (u * (unitsComplexConj K u)⁻¹ : K) :=
    ((algebraMap (𝓞 K) K).toMonoidHom.comp (Units.coeHom (𝓞 K))).isOfFinOrder
      ((CommGroup.mem_torsion _).mp (unitsMulComplexConjInv K u).property)
  have hη : (η : K) = ζ := by rw [IsUnit.unit_spec]; rfl
  obtain ⟨n, -, hz | hz⟩ := hζ.exists_pow_or_neg_mul_pow_of_isOfFinOrder hpo hroot
  · rw [show u * (unitsComplexConj K u)⁻¹ = η ^ n from NumberField.Units.coe_injective K
      (by simpa only [NumberField.Units.coe_mul, NumberField.Units.coe_pow, hη] using hz)]
    simpa only [pow_mul, mul_comm] using
      (hζ.toInteger_isPrimitiveRoot.isUnit_unit (NeZero.ne p)).exists_pow_eq_pow_two_mul hpo n
  · exact (unitsMulComplexConjInv_ne_neg hζ hp u n <| NumberField.Units.coe_injective K
      (by simpa only [NumberField.Units.coe_mul, NumberField.Units.coe_pow,
        Units.val_neg, map_neg, hη] using hz)).elim

/-! ### Translation to quotients in `K` and in `ℂ` -/

omit [IsCyclotomicExtension {p} ℚ K] in
/-- The unit `u * (ū)⁻¹`, read in `K`, is `u / ū`. -/
theorem coe_mul_unitsComplexConj_inv [IsCMField K] (u : (𝓞 K)ˣ) :
    ((u * (unitsComplexConj K u)⁻¹ : (𝓞 K)ˣ) : K) = (u : K) / complexConj K (u : K) := by
  rw [div_eq_mul_inv]
  simp

omit [NumberField K] [IsCyclotomicExtension {p} ℚ K] in
include hζ in
/-- The unit `η` of `𝓞 K` attached to `ζ`, read in `K`, is `ζ`. -/
theorem coe_eta : ((η : (𝓞 K)ˣ) : K) = ζ := by
  rw [← NumberField.Units.coe_coe, IsUnit.unit_spec]; rfl

omit [IsCyclotomicExtension {p} ℚ K] in
/-- Under any complex embedding `φ`, the complex conjugate of `φ x` is `φ` of the CM complex
conjugate of `x`, hence `φ x / conj (φ x) = φ (x / complexConj K x)`. -/
theorem map_div_complexConj [IsCMField K] (φ : K →+* ℂ) (x : K) :
    φ x / conj (φ x) = φ (x / complexConj K x) := by
  rw [map_div₀, complexEmbedding_complexConj]

include hζ in
/-- Intrinsic Kummer lemma: `u / ū = ζ ^ k` in `K`. -/
theorem div_complexConj_eq_pow [IsCMField K] (hp : p ≠ 2) (u : (𝓞 K)ˣ) :
    ∃ k : ℕ, (u : K) / complexConj K (u : K) = ζ ^ k := by
  obtain ⟨m, hm⟩ := unitsMulComplexConjInv_eq_pow hζ hp u
  refine ⟨m * 2, ?_⟩
  rw [← coe_mul_unitsComplexConj_inv, hm, ← pow_mul, NumberField.Units.coe_pow, coe_eta hζ]

include hζ in
/-- Intrinsic first step: `u / ū = ± ζ ^ k` in `K`, because `u / ū` is a root of unity. -/
theorem div_complexConj_eq_pm_pow [IsCMField K] (hp : p ≠ 2) (u : (𝓞 K)ˣ) :
    ∃ k : ℕ, (u : K) / complexConj K (u : K) = ζ ^ k ∨
      (u : K) / complexConj K (u : K) = -ζ ^ k := by
  have hpo : Odd p := hpri.out.odd_of_ne_two hp
  have hroot : IsOfFinOrder ((u : K) / complexConj K (u : K)) := by
    rw [← coe_mul_unitsComplexConj_inv]
    exact ((algebraMap (𝓞 K) K).toMonoidHom.comp (Units.coeHom (𝓞 K))).isOfFinOrder
      ((CommGroup.mem_torsion _).mp (unitsMulComplexConjInv K u).property)
  obtain ⟨k, -, hk⟩ := hζ.exists_pow_or_neg_mul_pow_of_isOfFinOrder hpo hroot
  exact ⟨k, hk⟩

include hζ in
/-- Intrinsic sign statement: `u / ū ≠ -ζ ^ k` in `K`. -/
theorem div_complexConj_ne_neg_pow [IsCMField K] (hp : p ≠ 2) (u : (𝓞 K)ˣ) (k : ℕ) :
    (u : K) / complexConj K (u : K) ≠ -ζ ^ k := by
  intro h
  have hz : ((u * (unitsComplexConj K u)⁻¹ : (𝓞 K)ˣ) : K) = -ζ ^ k :=
    (coe_mul_unitsComplexConj_inv u).trans h
  have hη : ((η : (𝓞 K)ˣ) : K) = ζ := coe_eta hζ
  exact unitsMulComplexConjInv_ne_neg hζ hp u k (NumberField.Units.coe_injective K
    (by simpa only [NumberField.Units.coe_mul, NumberField.Units.coe_pow, Units.val_neg,
      map_neg, hη] using hz))

end Marcus.CaseIFermat

namespace Marcus

open Marcus.CaseIFermat

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] {ζ : K}

/-- **`X8`** — Marcus, Exercise 2.12 (p. 29).
First claim: for an odd prime `p`, `ζ` a primitive `p`-th root of unity of a `p`-th cyclotomic
field `K` and `u` a unit of `𝓞 K = ℤ[ζ]`, there is `k` with `u / ū = ζ ^ k` under every complex
embedding of `K`, or `u / ū = -ζ ^ k` under every complex embedding. -/
theorem X8.pm (hp : p ≠ 2) (hζ : IsPrimitiveRoot ζ p) (u : (𝓞 K)ˣ) :
    ∃ k : ℕ, (∀ φ : K →+* ℂ, φ (u : K) / conj (φ (u : K)) = φ ζ ^ k) ∨
      (∀ φ : K →+* ℂ, φ (u : K) / conj (φ (u : K)) = -(φ ζ ^ k)) := by
  have := IsCyclotomicExtension.Rat.isCMField K (S := {p})
    ⟨p, rfl, lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm hp)⟩
  obtain ⟨k, hk | hk⟩ := div_complexConj_eq_pm_pow hζ hp u
  · exact ⟨k, Or.inl fun φ ↦ by rw [map_div_complexConj, hk, map_pow]⟩
  · exact ⟨k, Or.inr fun φ ↦ by rw [map_div_complexConj, hk, map_neg, map_pow]⟩

/-- **`X8`** — Marcus, Exercise 2.12 (p. 29).
The fact used for the sign: for an odd prime `p` and a primitive `p`-th root of unity `ζ`,
`1 - ζ` does not divide `2` in `𝓞 K = ℤ[ζ]`. -/
theorem X8.not_dvd_two (hp : p ≠ 2) (hζ : IsPrimitiveRoot ζ p) :
    ¬ ((1 : 𝓞 K) - hζ.toInteger ∣ 2) := by
  intro h
  apply IsCyclotomicExtension.Rat.two_notMem_span_zeta_sub_one' p hζ
    (lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm hp))
  rw [Ideal.mem_span_singleton, ← neg_dvd, neg_sub]
  exact h

/-- **`X8`** — Marcus, Exercise 2.12 (p. 29).
The sign: for an odd prime `p`, `ζ` a primitive `p`-th root of unity of `K` and `u` a unit of
`𝓞 K`, `u / ū` is never `-ζ ^ k`, under any complex embedding of `K` and for any `k`. -/
theorem X8.ne_neg (hp : p ≠ 2) (hζ : IsPrimitiveRoot ζ p) (u : (𝓞 K)ˣ) (φ : K →+* ℂ) (k : ℕ) :
    φ (u : K) / conj (φ (u : K)) ≠ -(φ ζ ^ k) := by
  have := IsCyclotomicExtension.Rat.isCMField K (S := {p})
    ⟨p, rfl, lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm hp)⟩
  rw [map_div_complexConj, ← map_pow, ← map_neg]
  exact fun h ↦ div_complexConj_ne_neg_pow hζ hp u k (φ.injective h)

/-- **`X8`** — Marcus, Exercise 2.12 (p. 29).
Conclusion (Kummer's lemma): for an odd prime `p`, `ζ` a primitive `p`-th root of unity of a
`p`-th cyclotomic field `K` and `u` a unit of `𝓞 K = ℤ[ζ]`, there is `k` with
`φ(u) / conj(φ(u)) = φ(ζ) ^ k` for every embedding `φ : K →+* ℂ`. -/
theorem X8 (hp : p ≠ 2) (hζ : IsPrimitiveRoot ζ p) (u : (𝓞 K)ˣ) :
    ∃ k : ℕ, ∀ φ : K →+* ℂ, φ (u : K) / conj (φ (u : K)) = φ ζ ^ k := by
  obtain ⟨k, hk | hk⟩ := X8.pm hp hζ u
  · exact ⟨k, hk⟩
  · obtain ⟨φ⟩ := (inferInstance : Nonempty (K →+* ℂ))
    exact absurd (hk φ) (X8.ne_neg hp hζ u φ k)

/-- **`C1.L1`** — Marcus, Lemma [1.L1] (pp. 6–8).
Kummer's lemma: for an odd prime `p`, `ζ` a primitive `p`-th root of unity of a `p`-th cyclotomic
field `K` and `u` a unit of `𝓞 K = ℤ[ζ]`, there is `k` with `φ(u) / conj(φ(u)) = φ(ζ) ^ k` for
every embedding `φ : K →+* ℂ`. The Case I consequence is `Marcus.C1.L1.caseI`. -/
theorem C1.L1 (hp : p ≠ 2) (hζ : IsPrimitiveRoot ζ p) (u : (𝓞 K)ˣ) :
    ∃ k : ℕ, ∀ φ : K →+* ℂ, φ (u : K) / conj (φ (u : K)) = φ ζ ^ k :=
  X8 hp hζ u

/-- **`C1.L1`** — Marcus, Lemma [1.L1] (pp. 6–8).
Intrinsic form: with complex conjugation the automorphism `NumberField.IsCMField.complexConj K`
of the CM field `K`, `u / ū = ζ ^ k` in `K`. -/
theorem C1.L1.complexConj [IsCMField K] (hp : p ≠ 2) (hζ : IsPrimitiveRoot ζ p)
    (u : (𝓞 K)ˣ) : ∃ k : ℕ, (u : K) / IsCMField.complexConj K (u : K) = ζ ^ k :=
  div_complexConj_eq_pow hζ hp u

end Marcus
