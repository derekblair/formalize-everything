import Mathlib
import TauCeti.NumberTheory.DirichletCharacter.GaussSum
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds
import TauCeti.NumberTheory.DirichletCharacter.PartialSum
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.CyclotomicLevel
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.ConductorDiscriminant
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import Marcus.Ch7.DedekindZeta
import Marcus.Ch7.Defs

/-!
# Marcus, Chapter 7: exercises and the conductor–discriminant formula

* `Marcus.X45.a`, `Marcus.X45.b` (Exercises 7.3–7.5): `ζ_K(s) - hκ/(s-1)` is holomorphic on
  `Re s > 1 - 1/n`; for `χ ≠ 1` the Dirichlet series of `χ` converges on `Re s > 0` to the entire
  function `L(s, χ)`.
* `Marcus.X48` (Exercises 7.17–7.24): `τ(χ) τ(χ̄) = χ(-1) f` and `|τ(χ)| = √f` for primitive `χ`.
* `Marcus.T44.C3`, `Marcus.X49` (Corollary 3 to Theorem 44; Exercises 7.26–7.29): the
  conductor–discriminant formula `|disc K| = ∏_{χ ∈ X_K} f_χ` for every subfield `K` of
  `ℚ(ζ_m)`. It is deduced from TauCeti's class-field-theoretic formula
  `relDiscr_eq_finprod_finitePart_abelianConductor`: the conductor of the subfield cut out by a
  Galois character is identified with the Dirichlet conductor `f_χ` through the cyclotomic
  subfields `ℚ(ζ_d) ⊆ ℚ(ζ_m)`, and the absolute norm of the relative discriminant of `𝓞 K` over
  `𝓞 ℚ` is `|disc K|`.
-/

open Filter Finset Complex MeasureTheory Asymptotics NumberField
open scoped Topology Real ComplexConjugate

namespace Marcus

open Aux.ch7

/-- **`X45`** (part a) — Marcus, Exercises 7.3–7.5 (pp. 150–151).
`ζ_K(s) - hκ/(s-1)` extends to a function holomorphic on `Re s > 1 - 1/n`, `n = [K : ℚ]`
(`κ` written out as in `Marcus.T42.b`). -/
theorem X45.a (K : Type*) [Field K] [NumberField K] (r t : ℕ)
    (hr : Nat.card {φ : K →+* ℂ // ComplexEmbedding.IsReal φ} = r)
    (ht : Nat.card {φ : K →+* ℂ // ¬ ComplexEmbedding.IsReal φ} = 2 * t) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re} ∧
      ∀ s : ℂ, 1 < s.re → G s = dedekindZeta K s -
        ((classNumber K : ℝ) * (2 ^ r * (2 * π) ^ t * Units.regulator K /
          ((Units.torsionOrder K : ℝ) * Real.sqrt |(discr K : ℝ)|)) : ℝ) / (s - 1) :=
  T42.b K r t hr ht

/-- **`X45`** (part b) — Marcus, Exercises 7.3–7.5 (pp. 150–151).
For a nontrivial Dirichlet character `χ`, `L(s, χ)` is entire, and for `Re s > 0` the partial
sums `∑_{n ≤ N} χ(n) n^{-s}` of its Dirichlet series converge to `L(s, χ)`. -/
theorem X45.b {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    Differentiable ℂ (DirichletCharacter.LFunction χ) ∧
      ∀ s : ℂ, 0 < s.re → Tendsto (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, χ k * (k : ℂ) ^ (-s)) atTop
        (𝓝 (DirichletCharacter.LFunction χ s)) := by
  refine ⟨DirichletCharacter.differentiable_LFunction hχ, fun s hs ↦ ?_⟩
  set c : ℕ → ℂ := fun k ↦ if k = 0 then 0 else χ k with hcdef
  have hc0 : c 0 = 0 := by simp [hcdef]
  have hck : ∀ k : ℕ, k ≠ 0 → c k = χ k := fun k hk0 ↦ by simp [hcdef, hk0]
  have h₄ : ∀ n, ∑ k ∈ Icc 0 n, c k = ∑ k ∈ Icc 1 n, χ k := fun n ↦ by
    rw [← insert_Icc_add_one_left_eq_Icc n.zero_le, sum_insert (by simp), hc0, zero_add,
      zero_add]
    exact sum_congr rfl fun k hk ↦ hck k (by simp at hk; omega)
  have hO : (fun n ↦ ∑ k ∈ Icc 0 n, c k) =O[atTop] fun n ↦ (n : ℝ) ^ (0 : ℝ) := by
    refine isBigO_iff.mpr ⟨N, Eventually.of_forall fun n ↦ ?_⟩
    rw [h₄]
    simpa using χ.norm_sum_Icc_le_level hχ n
  have h₁ : (-s - 1).re + 0 < -1 := by
    simp only [sub_re, neg_re, one_re, add_zero]
    linarith
  have h₂ : s ≠ 0 := ne_zero_of_re_pos hs
  have h₃ (t : ℝ) (ht : t ∈ Set.Ici 1) : DifferentiableAt ℝ (fun x : ℝ ↦ (x : ℂ) ^ (-s)) t :=
    differentiableAt_id.ofReal_cpow_const (zero_lt_one.trans_le ht).ne' (neg_ne_zero.mpr h₂)
  have hmain := tendsto_sum_mul_atTop_nhds_one_sub_integral₀ (f := fun x ↦ (x : ℂ) ^ (-s))
    (l := 0) c hc0 h₃ ?_ ?_ ?_ (integrableAtFilter_rpow_atTop_iff.mpr h₁)
  · rw [DirichletCharacter.LFunction_eq_mul_integral χ hχ hs]
    have hlim : (0 : ℂ) - ∫ t in Set.Ioi (1 : ℝ),
        deriv (fun x : ℝ ↦ (x : ℂ) ^ (-s)) t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k =
        s * ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(s + 1)) := by
      rw [zero_sub, ← integral_neg, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [deriv_ofReal_cpow_const (zero_lt_one.trans ht).ne' (neg_ne_zero.mpr h₂), h₄]
      ring_nf
    rw [← hlim]
    refine hmain.congr fun n ↦ ?_
    rw [← insert_Icc_add_one_left_eq_Icc n.zero_le, sum_insert (by simp), hc0, mul_zero,
      zero_add, zero_add]
    exact sum_congr rfl fun k hk ↦ by
      rw [hck k (by simp at hk; omega), mul_comm, Complex.ofReal_natCast]
  · exact (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi <|
      integrableOn_Ioi_deriv_ofReal_cpow zero_lt_one (by simpa using hs)).locallyIntegrableOn
  · have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(s.re - 0))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by rwa [sub_zero])).comp tendsto_natCast_atTop_atTop
    refine (IsBigO.mul_atTop_rpow_natCast_of_isBigO_rpow (-s.re) _ _ ?_ hO ?_).trans_tendsto hlim
    · exact isBigO_norm_left.mp (norm_ofReal_cpow_eventually_eq_atTop _).isBigO.natCast_atTop
    · linarith
  · refine .mul_atTop_rpow_of_isBigO_rpow (-(s + 1).re) 0 _ ?_ ?_ (by rw [← neg_re, neg_add'])
    · simpa [-neg_add_rev, neg_add'] using! isBigO_deriv_ofReal_cpow_const_atTop (-s)
    · exact (hO.comp_tendsto tendsto_nat_floor_atTop).trans <|
        isEquivalent_nat_floor.isBigO.rpow le_rfl (eventually_ge_atTop 0)

/-- **`X48`** — Marcus, Exercises 7.17–7.24 (pp. 152–153).
For a primitive Dirichlet character `χ` of conductor `f`, with `τ(χ)` the Gauss sum of
`Marcus.C7.D6` and `χ̄ = χ⁻¹` the conjugate character: `τ(χ) τ(χ̄) = χ(-1) f` and
`|τ(χ)| = √f`. -/
theorem X48 {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f) (hχ : χ.IsPrimitive) :
    (∀ a : ZMod f, χ⁻¹ a = conj (χ a)) ∧
      gaussSum χ ZMod.stdAddChar * gaussSum χ⁻¹ ZMod.stdAddChar = χ (-1) * f ∧
      ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt f := by
  refine ⟨fun a ↦ (MulChar.star_apply' χ a).symm, ?_,
    hχ.norm_gaussSum (ZMod.isPrimitive_stdAddChar f)⟩
  rw [DirichletCharacter.gaussSum_mul_gaussSum_inv_eq_neg_one_mul_card_of_isPrimitive hχ
    (ZMod.isPrimitive_stdAddChar f), ZMod.card]

/-! ### The conductor–discriminant formula -/

namespace Aux.ch7

attribute [local instance] isCyclotomicExtension_rat

variable {m : ℕ} [NeZero m]

/-- For `d ∣ m`, the automorphism `σ_a` of `ℚ(ζ_m)` fixes `ζ^(m/d)` iff `a ≡ 1 mod d`. -/
theorem galEquivUnits_fix_pow_iff {d : ℕ} (hd : d ∣ m)
    (σ : CyclotomicField m ℚ ≃ₐ[ℚ] CyclotomicField m ℚ) :
    σ (IsCyclotomicExtension.zeta m ℚ (CyclotomicField m ℚ) ^ (m / d)) =
        IsCyclotomicExtension.zeta m ℚ (CyclotomicField m ℚ) ^ (m / d) ↔
      ZMod.unitsMap hd (galEquivUnits m σ) = 1 := by
  set ζ := IsCyclotomicExtension.zeta m ℚ (CyclotomicField m ℚ)
  have hζ : IsPrimitiveRoot ζ m := IsCyclotomicExtension.zeta_spec m ℚ _
  have hσζ : σ ζ = ζ ^ (galEquivUnits m σ : ZMod m).val :=
    galEquivUnits_apply_of_pow_eq_one m σ hζ.pow_eq_one
  have hm0 : m ≠ 0 := NeZero.ne m
  have hd0 : d ≠ 0 := fun h ↦ hm0 (Nat.eq_zero_of_zero_dvd (h ▸ hd))
  have hq0 : m / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd)
    (Nat.pos_of_ne_zero hd0)).ne'
  have hmq : d * (m / d) = m := Nat.mul_div_cancel' hd
  have hfin : IsOfFinOrder ζ :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨m, Nat.pos_of_ne_zero hm0, hζ.pow_eq_one⟩
  rw [map_pow, hσζ, ← pow_mul, hfin.pow_eq_pow_iff_modEq, ← hζ.eq_orderOf]
  set a := (galEquivUnits m σ : ZMod m).val
  set q := m / d
  have key : a * q ≡ q [MOD m] ↔ a ≡ 1 [MOD d] := by
    rw [← hmq]
    constructor
    · intro h
      exact Nat.ModEq.mul_right_cancel' hq0 (by simpa using h)
    · intro h
      simpa using h.mul_right' q
  rw [key, Units.ext_iff, ZMod.unitsMap_val, Units.val_one, ZMod.cast_eq_val,
    ← Nat.cast_one (R := ZMod d), ZMod.natCast_eq_natCast_iff]

/-- The subfield of `ℚ(ζ_m)` cut out by a Dirichlet character `χ` mod `m`: the fixed field of the
kernel of `σ ↦ χ(a_σ)`. -/
noncomputable def charField (χ : DirichletCharacter ℂ m) :
    IntermediateField ℚ (CyclotomicField m ℚ) :=
  IntermediateField.fixedField (χ.toUnitHom.comp (galEquivUnits m).toMonoidHom).ker

/-- The subfield `ℚ(ζ_m^{m/d})` of `ℚ(ζ_m)`; for `d ∣ m` it is a `d`-th cyclotomic field. -/
noncomputable def cycSubfield (m d : ℕ) [NeZero m] : IntermediateField ℚ (CyclotomicField m ℚ) :=
  IntermediateField.adjoin ℚ {IsCyclotomicExtension.zeta m ℚ (CyclotomicField m ℚ) ^ (m / d)}

/-- For `d ∣ m`, the field of `χ` lies in `ℚ(ζ_d)` iff `χ` factors through `(ℤ/d)ˣ`. -/
theorem charField_le_iff {d : ℕ} (hd : d ∣ m) (χ : DirichletCharacter ℂ m) :
    charField χ ≤ cycSubfield m d ↔ χ.FactorsThrough d := by
  have : NeZero d := ⟨fun h ↦ NeZero.ne m (Nat.eq_zero_of_zero_dvd (h ▸ hd))⟩
  have : IsGalois ℚ (CyclotomicField m ℚ) := IsCyclotomicExtension.isGalois {m} ℚ _
  rw [charField, cycSubfield, IsGalois.fixedField_le_iff_fixingSubgroup_le,
    IntermediateField.fixingSubgroup_adjoin_simple,
    DirichletCharacter.factorsThrough_iff_ker_unitsMap hd]
  constructor
  · intro h u hu
    obtain ⟨σ, rfl⟩ := (galEquivUnits m).surjective u
    have := h (MulAction.mem_stabilizer_iff.mpr ((galEquivUnits_fix_pow_iff hd σ).mpr hu))
    rw [MonoidHom.mem_ker] at this ⊢
    simpa using this
  · intro h σ hσ
    have := h ((galEquivUnits_fix_pow_iff hd σ).mp (MulAction.mem_stabilizer_iff.mp hσ))
    rw [MonoidHom.mem_ker] at this ⊢
    simpa using this

theorem isCyclotomicExtension_cycSubfield {d : ℕ} [NeZero d] (hd : d ∣ m) :
    IsCyclotomicExtension {d} ℚ (cycSubfield m d) := by
  have hζ := IsCyclotomicExtension.zeta_spec m ℚ (CyclotomicField m ℚ)
  have hq0 : m / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne m)) hd)
    (Nat.pos_of_ne_zero (NeZero.ne d))).ne'
  have h := hζ.pow_of_dvd hq0 (Nat.div_dvd_of_dvd hd)
  rw [Nat.div_div_self hd (NeZero.ne m)] at h
  exact h.intermediateField_adjoin_isCyclotomicExtension ℚ

/-- A subfield `F` of `ℚ(ζ_m)` embeds in `ℚ(ζ_d)` (`d ∣ m`) iff `F ⊆ ℚ(ζ_m^{m/d})`. -/
theorem nonempty_algHom_iff_le_cycSubfield {d : ℕ} [NeZero d] (hd : d ∣ m)
    (F : IntermediateField ℚ (CyclotomicField m ℚ)) :
    Nonempty (↥F →ₐ[ℚ] CyclotomicField d ℚ) ↔ F ≤ cycSubfield m d := by
  have : IsAbelianGalois ℚ (CyclotomicField m ℚ) := IsCyclotomicExtension.isAbelianGalois {m} ℚ _
  have := isCyclotomicExtension_cycSubfield hd
  let φ : ↥(cycSubfield m d) ≃ₐ[ℚ] CyclotomicField d ℚ :=
    IsCyclotomicExtension.algEquiv {d} ℚ _ _
  constructor
  · rintro ⟨f⟩
    let g : ↥F →ₐ[ℚ] CyclotomicField m ℚ := (cycSubfield m d).val.comp (φ.symm.toAlgHom.comp f)
    rw [← AlgHom.fieldRange_of_normal g]
    rintro _ ⟨x, rfl⟩
    exact (φ.symm (f x)).2
  · intro h
    exact ⟨φ.toAlgHom.comp (IntermediateField.inclusion h)⟩

/-- If `ψ` is the character of `Gal(K/ℚ)` matching `χ` (`ψ(σ|_K) = χ(a_σ)`), the fixed field of
`ker ψ`, viewed in `ℚ(ζ_m)`, is the field of `χ`. -/
theorem lift_fixedField_ker_eq_charField (K : IntermediateField ℚ (CyclotomicField m ℚ))
    (χ : DirichletCharacter ℂ m) (ψ : (K ≃ₐ[ℚ] K) →* ℂˣ)
    (hψ : ∀ (σ : CyclotomicField m ℚ ≃ₐ[ℚ] CyclotomicField m ℚ) (τ : K ≃ₐ[ℚ] K),
      (∀ x : K, ((τ x : K) : CyclotomicField m ℚ) = σ x) →
        ((ψ τ : ℂˣ) : ℂ) = χ (galEquivUnits m σ : ZMod m)) :
    IntermediateField.lift (IntermediateField.fixedField ψ.ker) = charField χ := by
  have : IsAbelianGalois ℚ (CyclotomicField m ℚ) := IsCyclotomicExtension.isAbelianGalois {m} ℚ _
  rw [charField, eq_comm, IsGalois.fixedField_eq_iff_fixingSubgroup_eq]
  ext σ
  rw [IntermediateField.mem_fixingSubgroup_iff, MonoidHom.mem_ker, MonoidHom.comp_apply,
    Units.ext_iff, MulEquiv.coe_toMonoidHom, MulChar.coe_toUnitHom, Units.val_one]
  let τ : K ≃ₐ[ℚ] K := AlgEquiv.restrictNormal σ K
  have hτ : ∀ x : K, ((τ x : K) : CyclotomicField m ℚ) = σ x :=
    fun x ↦ AlgEquiv.restrictNormal_commutes σ K x
  have hk : τ ∈ ψ.ker ↔ τ ∈ (IntermediateField.fixedField ψ.ker).fixingSubgroup := by
    rw [IntermediateField.fixingSubgroup_fixedField]
  rw [← hψ σ τ hτ, ← Units.val_one, ← Units.ext_iff, ← MonoidHom.mem_ker, hk,
    IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h y hy
    apply Subtype.ext
    rw [hτ]
    exact h _ ⟨y, hy, rfl⟩
  · rintro h _ ⟨y, hy, rfl⟩
    have := congrArg Subtype.val (h y hy)
    rw [hτ] at this
    exact this

open TauCeti.ClassFieldTheory in
/-- The norm of the finite part of the (class field theory) conductor of the field cut out by
the Galois character `ψ` matching `χ` is the Dirichlet conductor `f_χ`. -/
theorem absNorm_abelianConductor_eq_conductor (K : IntermediateField ℚ (CyclotomicField m ℚ))
    (χ : DirichletCharacter ℂ m) (ψ : (K ≃ₐ[ℚ] K) →* ℂˣ)
    (hψ : ∀ (σ : CyclotomicField m ℚ ≃ₐ[ℚ] CyclotomicField m ℚ) (τ : K ≃ₐ[ℚ] K),
      (∀ x : K, ((τ x : K) : CyclotomicField m ℚ) = σ x) →
        ((ψ τ : ℂˣ) : ℂ) = χ (galEquivUnits m σ : ZMod m)) :
    Ideal.absNorm (abelianConductor ℚ ↥(IntermediateField.fixedField ψ.ker)).finitePart =
      χ.conductor := by
  have : IsAbelianGalois ℚ (CyclotomicField m ℚ) := IsCyclotomicExtension.isAbelianGalois {m} ℚ _
  set E := IntermediateField.fixedField ψ.ker
  have hlift := lift_fixedField_ker_eq_charField K χ ψ hψ
  have key : ∀ (d : ℕ) [NeZero d], d ∣ m →
      (Nonempty (↥E →ₐ[ℚ] CyclotomicField d ℚ) ↔ χ.FactorsThrough d) := by
    intro d _ hd
    rw [← charField_le_iff hd, ← hlift, ← nonempty_algHom_iff_le_cycSubfield hd]
    let ι := IntermediateField.liftAlgEquiv E
    exact ⟨fun ⟨f⟩ ↦ ⟨f.comp ι.symm.toAlgHom⟩, fun ⟨f⟩ ↦ ⟨f.comp ι.toAlgHom⟩⟩
  set c := Ideal.absNorm (abelianConductor ℚ ↥E).finitePart
  have hcm : c ∣ m :=
    (nonempty_algHom_cyclotomicField_iff ↥E m).mp ⟨K.val.comp E.val⟩
  have : NeZero c := ⟨fun h ↦ NeZero.ne m (Nat.eq_zero_of_zero_dvd (h ▸ hcm))⟩
  have h1 : χ.conductor ∣ c :=
    (DirichletCharacter.mem_conductorSet_iff_conductor_dvd χ hcm).mp
      ((key c hcm).mp ((nonempty_algHom_cyclotomicField_iff ↥E c).mpr dvd_rfl))
  have : NeZero χ.conductor := ⟨fun h ↦ NeZero.ne m
    (Nat.eq_zero_of_zero_dvd (h ▸ χ.conductor_dvd_level))⟩
  have h2 : c ∣ χ.conductor :=
    (nonempty_algHom_cyclotomicField_iff ↥E χ.conductor).mp
      ((key _ χ.conductor_dvd_level).mpr χ.factorsThrough_conductor)
  exact Nat.dvd_antisymm h2 h1

/-- The absolute norm of the relative discriminant of `𝓞 K` over `𝓞 ℚ` is `|disc K|`. -/
theorem absNorm_relDiscr_rat (K : Type) [Field K] [NumberField K] :
    Ideal.absNorm (TauCeti.relDiscr (𝓞 ℚ) (𝓞 K)) = (NumberField.discr K).natAbs := by
  rw [TauCeti.relDiscr_def, Ideal.absNorm_relNorm, TauCeti.differentIdeal_ringOfIntegers_rat_eq_int,
    NumberField.absNorm_differentIdeal K (𝓞 K)]

end Aux.ch7

/-- **`T44.C3`** — Marcus, Corollary 3 to Theorem 44 (p. 149).
Conductor–discriminant formula: for every subfield `K` of `ℚ(ζ_m)`, `|disc K|` is the product of
the conductors `f_χ` over the characters `χ ∈ X_K`. -/
theorem T44.C3 (m : ℕ) [NeZero m] (K : IntermediateField ℚ (CyclotomicField m ℚ)) :
    ∏ᶠ χ : charGroupX m K, (χ : DirichletCharacter ℂ m).conductor =
      (NumberField.discr K).natAbs := by
  have : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  have : IsAbelianGalois ℚ (CyclotomicField m ℚ) := IsCyclotomicExtension.isAbelianGalois {m} ℚ _
  obtain ⟨⟨e, he⟩, -⟩ := charGroupX_equiv m K
  have : NeZero (Monoid.exponent (K ≃ₐ[ℚ] K)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : Finite ((K ≃ₐ[ℚ] K) →* ℂˣ) := Finite.of_equiv _ e
  rw [← absNorm_relDiscr_rat,
    TauCeti.ClassFieldTheory.relDiscr_eq_finprod_finitePart_abelianConductor ℂ,
    map_finprod _ (Set.toFinite _), ← finprod_comp_equiv e]
  exact finprod_congr fun χ ↦
    (absNorm_abelianConductor_eq_conductor K χ (e χ) (fun σ τ hτ ↦ he χ σ τ hτ)).symm

/-- **`X49`** — Marcus, Exercises 7.26–7.29 (pp. 153–154).
The conductor–discriminant formula `|disc K| = ∏_{χ ∈ X_K} f_χ` for every subfield `K` of
`ℚ(ζ_m)` (the same statement as `Marcus.T44.C3`). -/
theorem X49 (m : ℕ) [NeZero m] (K : IntermediateField ℚ (CyclotomicField m ℚ)) :
    ∏ᶠ χ : charGroupX m K, (χ : DirichletCharacter ℂ m).conductor =
      (NumberField.discr K).natAbs :=
  T44.C3 m K

end Marcus
