import Mathlib
import TauCeti.GroupTheory.FiniteAbelian.Duality
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.ConductorDiscriminant
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Reciprocity
import TauCeti.NumberTheory.NumberField.Global.RayClass.ClassNumber
import TauCeti.NumberTheory.NumberField.Quadratic.ClassNumber
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.NumberTheory.NumberField.Quadratic.Splitting
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.RingTheory.DedekindDomain.Different.Derivative
import TauCeti.RingTheory.DedekindDomain.Discriminant.Basic

/-!
# Marcus, Chapter 8, Exercises 8.22–8.26: Euler's cubic criterion for `p = x² + 27 y²`

For a prime `p ≠ 2, 3`:
`(∃ x y : ℤ, (p : ℤ) = x ^ 2 + 27 * y ^ 2) ↔ p % 3 = 1 ∧ ∃ a : ZMod p, a ^ 3 = 2`.

The proof works over `K₃ = ℚ(√-3)` (`QuadraticAlgebra ℚ (-3) 0`), whose ring of integers is
`ℤ[(1 + √-3)/2]` (`h = 1`, `w = 6`), with modulus `𝔪₆ = (6)`:
* The ray class group `Cl_{𝔪₆}(K₃)` has order `1 · 18 / 6 = 3`.
* The cubic Kummer extension `L₂₇ = AdjoinRoot (X³ - 2 : K₃[X])` is abelian of degree `3` over
  `K₃`. Both `α = ∛2` (annihilated by `X³ - 2`, norm of derivative `108`) and
  `θ₂ = (α + 1)² / √-3` (annihilated by `X³ + √-3 X² + 3 X - √-3`, norm of derivative `-144`) lie
  in `𝓞 L₂₇`, putting `144 - 108 = 36 = 6²` into `relDiscr (𝓞 K₃) (𝓞 L₂₇) = 𝔣(L₂₇/K₃)²`. Thus
  `𝔣(L₂₇/K₃) ∣ (6)`, so `L₂₇ ≃ₐ[K₃] rayClassField 𝔪₆`.
* A prime `p ≠ 2, 3` is `x² + 27 y²` iff `p` splits in `K₃` into primes lying in `P_{𝔪₆}`, iff
  `p` splits in `K₃` and those primes split completely in `L₂₇`, iff `p ≡ 1 (mod 3)` and `2` is
  a cube mod `p`.
-/

open Ideal NumberField Polynomial TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField Classical

namespace Marcus

namespace Aux.ch8_x59_27

attribute [local instance] Ideal.Quotient.field

/-! ### Helper: abelian conductor is invariant under `K`-algebra isomorphism -/

theorem abelianConductor_eq_of_algEquiv {K L₁ L₂ : Type} [Field K] [NumberField K]
    [Field L₁] [NumberField L₁] [Algebra K L₁] [IsAbelianGalois K L₁]
    [Field L₂] [NumberField L₂] [Algebra K L₂] [IsAbelianGalois K L₂] (e : L₁ ≃ₐ[K] L₂) :
    abelianConductor K L₁ = abelianConductor K L₂ := by
  have hnorm : (ideleClassNormMap K L₁ : IdeleClassGroup (𝓞 L₁) L₁ →* IdeleClassGroup (𝓞 K) K).range =
      (ideleClassNormMap K L₂ : IdeleClassGroup (𝓞 L₂) L₂ →* IdeleClassGroup (𝓞 K) K).range :=
    range_ideleClassNormMap_eq_of_algEquiv e
  have hadm : ∀ 𝔪 : Modulus K, IsAdmissibleModulus K L₁ 𝔪 ↔ IsAdmissibleModulus K L₂ 𝔪 := fun 𝔪 ↦ by
    rw [isAdmissibleModulus_iff, isAdmissibleModulus_iff, hnorm]
  exact Modulus.dvd_antisymm
    ((isAdmissibleModulus_iff_abelianConductor_dvd _).mp
      ((hadm _).mpr (isAdmissibleModulus_abelianConductor K L₂)))
    ((isAdmissibleModulus_iff_abelianConductor_dvd _).mp
      ((hadm _).mp (isAdmissibleModulus_abelianConductor K L₁)))

/-! ### The base field `K₃ = ℚ(√-3)` and the ray class group modulo `(6)` -/

/-- The model `ℚ(√-3)`. -/
abbrev K3 : Type := QuadraticAlgebra ℚ ((-3 : ℤ) : ℚ) 0

local instance fact_not_isSquare_neg_three : Fact (¬ IsSquare (-3 : ℤ)) :=
  ⟨fun ⟨r, hr⟩ ↦ by nlinarith [mul_self_nonneg r]⟩

local instance fact_not_isSquare_neg_three_rat : Fact (¬ IsSquare (((-3 : ℤ) : ℚ))) :=
  ⟨fun ⟨r, hr⟩ ↦ by
    have hq : (((-3 : ℤ) : ℚ)) = -3 := by norm_num
    rw [hq] at hr
    nlinarith [mul_self_nonneg r]⟩

theorem hsf3 : Squarefree (-3 : ℤ) := by
  rw [← Int.squarefree_natAbs]
  exact (by norm_num : Nat.Prime 3).squarefree

theorem hd4_3 : (-3 : ℤ) % 4 = 1 := by decide

theorem finrank_K3 : Module.finrank ℚ K3 = 2 :=
  QuadraticAlgebra.finrank_eq_two _ _

theorem isTotallyComplex_K3 : IsTotallyComplex K3 :=
  QuadraticAlgebra.isTotallyComplex_iff.mpr (by norm_num)

local instance : IsTotallyComplex K3 := isTotallyComplex_K3

theorem discr_K3 : NumberField.discr K3 = -3 :=
  QuadraticAlgebra.discr_eq_of_mod_four_eq_one hsf3 hd4_3

theorem classNumber_K3 : NumberField.classNumber K3 = 1 :=
  QuadraticAlgebra.classNumber_eq_one_of_mod_four_eq_one_of_natAbs_le_nine hsf3 hd4_3 (by norm_num)

theorem card_units_K3 : Nat.card (𝓞 K3)ˣ = 6 := by
  rw [TauCeti.NumberField.Units.card_units_of_isTotallyComplex_of_discr finrank_K3, discr_K3]
  norm_num

/-- `𝓞 K₃ ≃ₐ[ℤ] ℤ[(1 + √-3)/2]`. -/
noncomputable abbrev eO3 : 𝓞 K3 ≃ₐ[ℤ] QuadraticAlgebra ℤ (-1) 1 :=
  QuadraticAlgebra.ringOfIntegersEquivHalf hsf3 hd4_3

theorem norm_eO3_symm (z : QuadraticAlgebra ℤ (-1) 1) :
    Algebra.norm ℤ (eO3.symm z) = z.re ^ 2 + z.re * z.im + z.im ^ 2 := by
  rw [QuadraticAlgebra.norm_ringOfIntegersEquivHalf_symm]
  ring

theorem norm_eO3_apply (x : 𝓞 K3) :
    Algebra.norm ℤ x = (eO3 x).re ^ 2 + (eO3 x).re * (eO3 x).im + (eO3 x).im ^ 2 := by
  have hx := norm_eO3_symm (eO3 x)
  rwa [AlgEquiv.symm_apply_apply] at hx

/-- The modulus `𝔪₆ = (6)` of `K₃`. -/
noncomputable def modSix : Modulus K3 where
  finitePart := Ideal.span {(6 : 𝓞 K3)}
  finitePart_ne_bot := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    norm_num
  infinitePart := ∅

/-- Reduction `𝓞 K₃ → QuadraticAlgebra (ZMod 6) (-1) 1`. -/
noncomputable def redSix : 𝓞 K3 →+* QuadraticAlgebra (ZMod 6) (-1) 1 where
  toFun x := ⟨((eO3 x).re : ZMod 6), ((eO3 x).im : ZMod 6)⟩
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' x y := by
    ext <;> simp [map_mul, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp [map_add]

theorem redSix_surjective : Function.Surjective redSix := by
  rintro ⟨a, b⟩
  refine ⟨eO3.symm ⟨a.val, b.val⟩, ?_⟩
  ext <;> simp [redSix]

theorem eO3_six : eO3 (6 : 𝓞 K3) = ⟨6, 0⟩ := by
  rw [show (6 : 𝓞 K3) = algebraMap ℤ (𝓞 K3) 6 from rfl, AlgEquiv.commutes]
  rfl

theorem ker_redSix : RingHom.ker redSix = Ideal.span {(6 : 𝓞 K3)} := by
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro h
    have hre : ((eO3 x).re : ZMod 6) = 0 := congrArg QuadraticAlgebra.re h
    have him : ((eO3 x).im : ZMod 6) = 0 := congrArg QuadraticAlgebra.im h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hre him
    obtain ⟨u, hu⟩ := hre
    obtain ⟨v, hv⟩ := him
    refine ⟨eO3.symm ⟨u, v⟩, ?_⟩
    apply eO3.injective
    rw [map_mul, eO3_six, AlgEquiv.apply_symm_apply]
    ext
    · simp only [QuadraticAlgebra.re_mul, hu]; ring
    · simp only [QuadraticAlgebra.im_mul, hv]; ring
  · rintro ⟨y, rfl⟩
    ext
    · change ((eO3 (6 * y)).re : ZMod 6) = 0
      rw [map_mul, eO3_six, QuadraticAlgebra.re_mul]
      simp only [neg_mul, one_mul, zero_mul, neg_zero, add_zero, Int.cast_mul, Int.cast_ofNat]
      rw [show (6 : ZMod 6) = 0 by decide, zero_mul]
    · change ((eO3 (6 * y)).im : ZMod 6) = 0
      rw [map_mul, eO3_six, QuadraticAlgebra.im_mul]
      simp only [one_mul, zero_mul, add_zero, Int.cast_mul, Int.cast_ofNat]
      rw [show (6 : ZMod 6) = 0 by decide, zero_mul]

/-- `𝓞 K₃ ⧸ (6) ≃+* QuadraticAlgebra (ZMod 6) (-1) 1`. -/
noncomputable def quotSixEquiv :
    (𝓞 K3 ⧸ Ideal.span {(6 : 𝓞 K3)}) ≃+* QuadraticAlgebra (ZMod 6) (-1) 1 :=
  (Ideal.quotEquivOfEq ker_redSix.symm).trans
    (RingHom.quotientKerEquivOfSurjective redSix_surjective)

/-- An element of `QuadraticAlgebra (ZMod 6) (-1) 1` is a unit iff its norm `a² + ab + b²` is a
unit in `ZMod 6`. -/
theorem isUnit_quadModSix_iff (z : QuadraticAlgebra (ZMod 6) (-1) 1) :
    IsUnit z ↔ IsUnit (z.re ^ 2 + z.re * z.im + z.im ^ 2) := by
  constructor
  · rintro ⟨u, hu⟩
    have h1 : ((u⁻¹ : (QuadraticAlgebra (ZMod 6) (-1) 1)ˣ) : QuadraticAlgebra (ZMod 6) (-1) 1) * z = 1 := by
      rw [← hu, Units.inv_mul]
    set w : QuadraticAlgebra (ZMod 6) (-1) 1 :=
      ((u⁻¹ : (QuadraticAlgebra (ZMod 6) (-1) 1)ˣ) : QuadraticAlgebra (ZMod 6) (-1) 1)
    have hre : w.re * z.re - w.im * z.im = 1 := by
      have := congrArg QuadraticAlgebra.re h1
      simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one] at this
      linear_combination this
    have him : w.re * z.im + w.im * z.re + w.im * z.im = 0 := by
      have := congrArg QuadraticAlgebra.im h1
      simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one] at this
      linear_combination this
    refine isUnit_iff_exists_inv.mpr ⟨w.re ^ 2 + w.re * w.im + w.im ^ 2, ?_⟩
    calc (z.re ^ 2 + z.re * z.im + z.im ^ 2) * (w.re ^ 2 + w.re * w.im + w.im ^ 2)
        = (w.re * z.re - w.im * z.im) ^ 2 +
            (w.re * z.re - w.im * z.im) * (w.re * z.im + w.im * z.re + w.im * z.im) +
            (w.re * z.im + w.im * z.re + w.im * z.im) ^ 2 := by ring
      _ = 1 ^ 2 + 1 * 0 + 0 ^ 2 := by rw [hre, him]
      _ = 1 := by norm_num
  · rintro ⟨u, hu⟩
    refine isUnit_iff_exists_inv.mpr ⟨⟨u⁻¹.val * (z.re + z.im), u⁻¹.val * (-z.im)⟩, ?_⟩
    ext
    · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]
      have h2 : (z.re ^ 2 + z.re * z.im + z.im ^ 2) * (u⁻¹ : (ZMod 6)ˣ).val = 1 := by
        rw [← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      linear_combination h2
    · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]
      ring

/-- `|(𝓞 K₃ ⧸ (6))ˣ| = 18`. -/
theorem card_units_quotSix : Nat.card (𝓞 K3 ⧸ Ideal.span {(6 : 𝓞 K3)})ˣ = 18 := by
  have he : Nat.card (𝓞 K3 ⧸ Ideal.span {(6 : 𝓞 K3)})ˣ =
      Nat.card (QuadraticAlgebra (ZMod 6) (-1) 1)ˣ :=
    Nat.card_congr (Units.mapEquiv quotSixEquiv.toMulEquiv).toEquiv
  rw [he]
  let ePair : QuadraticAlgebra (ZMod 6) (-1) 1 ≃ ZMod 6 × ZMod 6 :=
    { toFun := fun z ↦ (z.re, z.im)
      invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have he2 : Nat.card (QuadraticAlgebra (ZMod 6) (-1) 1)ˣ =
      Nat.card {p : ZMod 6 × ZMod 6 // IsUnit (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2)} := by
    refine Nat.card_congr
      { toFun := fun u ↦ ⟨ePair u.1, (isUnit_quadModSix_iff u.1).mp u.isUnit⟩
        invFun := fun p ↦ ((isUnit_quadModSix_iff (ePair.symm p.1)).mpr p.2).unit
        left_inv := fun u ↦ Units.ext rfl
        right_inv := fun p ↦ Subtype.ext rfl }
  rw [he2, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

/-- The only unit of `𝓞 K₃` congruent to `1 (mod 6)` is `1`. -/
theorem unitsCongruenceSubgroup_modSix_eq_bot : unitsCongruenceSubgroup modSix = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  rw [Subgroup.mem_bot]
  have hsub : (u : 𝓞 K3) - 1 ∈ Ideal.span {(6 : 𝓞 K3)} := by
    have h1 := (mem_unitsCongruenceSubgroup (𝔪 := modSix)).mp hu
    exact (Ideal.mem_congruenceSubgroup_iff_sub_one_mem rfl).mp
      (isCongrOne_iff_mem_congruenceSubgroup_and_pos.mp h1).1
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hsub
  have hy' := congrArg eO3 hy
  rw [map_sub, map_one, map_mul, eO3_six] at hy'
  have hre : 6 ∣ (eO3 (u : 𝓞 K3)).re - 1 := ⟨(eO3 y).re, by
    have := congrArg QuadraticAlgebra.re hy'
    simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_one, QuadraticAlgebra.re_mul] at this
    linarith⟩
  have him : 6 ∣ (eO3 (u : 𝓞 K3)).im := ⟨(eO3 y).im, by
    have := congrArg QuadraticAlgebra.im hy'
    simp only [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_one, QuadraticAlgebra.im_mul] at this
    linarith⟩
  have hnorm : (eO3 (u : 𝓞 K3)).re ^ 2 + (eO3 (u : 𝓞 K3)).re * (eO3 (u : 𝓞 K3)).im +
      (eO3 (u : 𝓞 K3)).im ^ 2 = 1 := by
    have hnu := norm_eO3_apply (u : 𝓞 K3)
    have hunit : IsUnit (Algebra.norm ℤ (u : 𝓞 K3)) :=
      isUnit_iff_exists_inv.mpr ⟨Algebra.norm ℤ ((u⁻¹ : (𝓞 K3)ˣ) : 𝓞 K3), by
        rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]⟩
    rcases Int.isUnit_iff.mp hunit with h1 | hm1
    · linarith
    · nlinarith [sq_nonneg (2 * (eO3 (u : 𝓞 K3)).re + (eO3 (u : 𝓞 K3)).im),
        sq_nonneg (eO3 (u : 𝓞 K3)).im]
  obtain ⟨k, hk⟩ := hre
  obtain ⟨m, hm⟩ := him
  have hm0 : m = 0 := by nlinarith [sq_nonneg (2 * (eO3 (u : 𝓞 K3)).re + (eO3 (u : 𝓞 K3)).im)]
  have hb0 : (eO3 (u : 𝓞 K3)).im = 0 := by rw [hm, hm0, mul_zero]
  have ha1 : (eO3 (u : 𝓞 K3)).re = 1 := by
    rw [hb0] at hnorm
    have hsq : (eO3 (u : 𝓞 K3)).re ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp hsq with h | h
    · exact h
    · omega
  apply Units.ext
  apply eO3.injective
  ext
  · rw [Units.val_one, map_one, QuadraticAlgebra.re_one]; exact ha1
  · rw [Units.val_one, map_one, QuadraticAlgebra.im_one]; exact hb0

/-- **`|Cl_{(6)}(ℚ(√-3))| = 3`**. -/
theorem card_rayClassGroup_modSix : Nat.card (RayClassGroup modSix) = 3 := by
  have hmul := card_rayClassGroup_mul_index modSix
  have hcl : Nat.card (ClassGroup (𝓞 K3)) = 1 := by
    rw [Nat.card_eq_fintype_card]; exact classNumber_K3
  have hidx : (unitsCongruenceSubgroup modSix).index = 6 := by
    rw [unitsCongruenceSubgroup_modSix_eq_bot, Subgroup.index_bot, card_units_K3]
  have hres : Nat.card (𝓞 K3 ⧸ modSix.finitePart)ˣ = 18 := card_units_quotSix
  rw [hidx, hcl, hres, show modSix.infinitePart.card = 0 from rfl] at hmul
  omega

theorem finrank_rayClassField_modSix :
    Module.finrank K3 (rayClassField modSix) = 3 := by
  rw [finrank_rayClassField, card_rayClassGroup_modSix]

/-! ### The cubic Kummer extension `L₂₇ = AdjoinRoot (X³ - 2 : K₃[X])` -/

/-- `X³ - 2` has no root in `K₃ = ℚ(√-3)`. -/
theorem no_cbrt_two_in_K3 : ∀ r : K3, r ^ 3 ≠ 2 := by
  intro r hr
  have hq : (r.re ^ 2 + 3 * r.im ^ 2) ^ 3 = (4 : ℚ) := by
    have hre := congrArg QuadraticAlgebra.re hr
    have him := congrArg QuadraticAlgebra.im hr
    simp only [pow_succ, pow_zero, one_mul, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat, Int.cast_neg, Int.cast_ofNat] at hre him
    have h1 : r.re * (r.re ^ 2 - 9 * r.im ^ 2) = 2 := by linear_combination hre
    have h2 : r.im * (3 * r.re ^ 2 - 3 * r.im ^ 2) = 0 := by linear_combination him
    linear_combination (r.re * (r.re ^ 2 - 9 * r.im ^ 2) + 2) * h1 +
      (3 * r.im * (3 * r.re ^ 2 - 3 * r.im ^ 2)) * h2
  set q : ℚ := r.re ^ 2 + 3 * r.im ^ 2
  have ha : (q.num : ℤ) ^ 3 = 4 * (q.den : ℤ) ^ 3 := by
    have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hq' : ((q.num : ℚ) / (q.den : ℚ)) ^ 3 = 4 := by rwa [Rat.num_div_den]
    rw [div_pow, div_eq_iff (pow_ne_zero 3 hden)] at hq'
    exact_mod_cast hq'
  have h2a : (2 : ℤ) ∣ q.num :=
    Int.prime_two.dvd_of_dvd_pow (n := 3) ⟨2 * (q.den : ℤ) ^ 3, by linarith⟩
  have h2n : 2 ∣ q.num.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr h2a; simpa using this
  obtain ⟨c, hc⟩ := h2a
  have h2b : (2 : ℤ) ∣ (q.den : ℤ) :=
    Int.prime_two.dvd_of_dvd_pow (n := 3) ⟨c ^ 3, by rw [hc] at ha; linarith⟩
  have h2d : 2 ∣ q.den := Int.natCast_dvd_natCast.mp h2b
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have := Nat.dvd_gcd h2n h2d
  rw [hcop] at this
  omega

/-- The defining cubic polynomial `f₂₇ = X³ - 2 ∈ K₃[X]`. -/
noncomputable abbrev f27 : K3[X] := X ^ 3 - C (2 : K3)

theorem f27_monic : f27.Monic := by monicity!

theorem f27_natDegree : f27.natDegree = 3 := by compute_degree!

/-- `X³ - 2` is irreducible over `K₃`. -/
theorem f27_irreducible : Irreducible f27 := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by
    rw [f27_natDegree]; decide) fun r hr ↦ ?_
  simp only [f27, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hr
  exact no_cbrt_two_in_K3 r hr

local instance : Fact (Irreducible f27) := ⟨f27_irreducible⟩

/-- The cubic Kummer extension `L₂₇ = K₃[X] / (X³ - 2)` as an `AdjoinRoot` field. -/
abbrev L27 : Type := AdjoinRoot f27

/-- The chosen cube root `α = AdjoinRoot.root f₂₇ ∈ L₂₇`. -/
noncomputable abbrev alphaL : L27 := AdjoinRoot.root f27

theorem alphaL_cube : alphaL ^ 3 = 2 := by
  have h0 : aeval alphaL f27 = 0 := by
    rw [aeval_def]; exact AdjoinRoot.eval₂_root f27
  simp only [f27, map_sub, map_pow, aeval_X, map_ofNat, sub_eq_zero] at h0
  exact h0

/-- The power basis `1, α, α²` of `L₂₇ / K₃`. -/
noncomputable def pbL27 : PowerBasis K3 L27 := AdjoinRoot.powerBasis f27_monic.ne_zero

theorem pbL27_gen : pbL27.gen = alphaL := AdjoinRoot.powerBasis_gen f27_monic.ne_zero

theorem pbL27_dim : pbL27.dim = 3 := by
  rw [pbL27, AdjoinRoot.powerBasis_dim, f27_natDegree]

theorem finrank_L27 : Module.finrank K3 L27 = 3 := by
  rw [pbL27.finrank, pbL27_dim]

local instance : FiniteDimensional K3 L27 := pbL27.finite

local instance : NumberField L27 := NumberField.of_module_finite K3 L27

theorem adjoin_alphaL : Algebra.adjoin K3 {alphaL} = ⊤ := by
  rw [← pbL27_gen]
  exact pbL27.adjoin_gen_eq_top

/-- The primitive cube root of unity `ζ₃ = (-1 + √-3)/2 ∈ K₃`. -/
def zeta3 : K3 := ⟨-1 / 2, 1 / 2⟩

theorem zeta3_sq_add_add_one : zeta3 ^ 2 + zeta3 + 1 = 0 := by
  ext
  · simp only [zeta3, sq, QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.re_one, QuadraticAlgebra.re_zero]
    norm_num
  · simp only [zeta3, sq, QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.im_one, QuadraticAlgebra.im_zero]
    norm_num

theorem zeta3_cube : zeta3 ^ 3 = 1 := by
  have h := zeta3_sq_add_add_one
  linear_combination (zeta3 - 1) * h

/-- `L₂₇ / K₃` is a splitting field of `X³ - 2`, hence Galois and abelian of degree `3`. -/
theorem normal_L27 : Normal K3 L27 := by
  have hsplit : f27.map (algebraMap K3 L27) =
      (X - C alphaL) * (X - C (algebraMap K3 L27 zeta3 * alphaL)) *
        (X - C (algebraMap K3 L27 (zeta3 ^ 2) * alphaL)) := by
    have hz : algebraMap K3 L27 zeta3 ^ 2 + algebraMap K3 L27 zeta3 + 1 = 0 := by
      have := congrArg (algebraMap K3 L27) zeta3_sq_add_add_one
      simpa using this
    have hz3 : algebraMap K3 L27 zeta3 ^ 3 = 1 := by
      have := congrArg (algebraMap K3 L27) zeta3_cube
      simpa using this
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_ofNat]
    have h2 : (C (2 : L27)) = C (alphaL ^ 3) := by rw [alphaL_cube]
    rw [h2, map_pow (algebraMap K3 L27) zeta3 2]
    set z := algebraMap K3 L27 zeta3
    have hC1 : C (z * alphaL) = C z * C alphaL := map_mul C z alphaL
    have hC2 : C (z ^ 2 * alphaL) = C z ^ 2 * C alphaL := by rw [map_mul, map_pow]
    have hCz : C z ^ 2 + C z + 1 = 0 := by
      rw [← map_pow, ← map_add, ← map_one C, ← map_add, hz, map_zero]
    have hCz3 : C z ^ 3 = 1 := by rw [← map_pow, hz3, map_one]
    rw [hC1, hC2, map_pow C alphaL 3]
    linear_combination C alphaL ^ 3 * hCz3 +
      (X ^ 2 * C alphaL - X * C alphaL ^ 2 * C z) * hCz
  have hsf : Polynomial.IsSplittingField K3 L27 f27 := by
    refine ⟨?_, ?_⟩
    · rw [hsplit]
      exact ((Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)).mul
        (Polynomial.Splits.X_sub_C _)
    · rw [eq_top_iff, ← adjoin_alphaL, Algebra.adjoin_le_iff]
      rintro _ rfl
      refine Algebra.subset_adjoin ?_
      rw [Polynomial.mem_rootSet_of_ne f27_monic.ne_zero]
      simp [f27]
  exact Normal.of_isSplittingField f27

local instance : Normal K3 L27 := normal_L27

local instance : IsGalois K3 L27 :=
  { to_isSeparable := inferInstance
    to_normal := normal_L27 }

local instance : IsAbelianGalois K3 L27 := by
  have hcard : Nat.card Gal(L27/K3) = 3 := by
    rw [IsGalois.card_aut_eq_finrank, finrank_L27]
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hcyc : IsCyclic Gal(L27/K3) := isCyclic_of_prime_card hcard
  have : IsMulCommutative Gal(L27/K3) :=
    ⟨⟨fun a b ↦ by
      obtain ⟨g, hg⟩ := hcyc.exists_generator
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg a)
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg b)
      rw [← zpow_add, add_comm, zpow_add]⟩⟩
  exact {}

/-! ### Explicit norm and trace on `L₂₇ = K₃(∛2)` via `pbL27` -/

/-- Basis `![1, α, α²]` of `L₂₇ / K₃`. -/
noncomputable def basisL27 : Module.Basis (Fin 3) K3 L27 :=
  pbL27.basis.reindex (finCongr pbL27_dim)

theorem basisL27_apply (i : Fin 3) : basisL27 i = alphaL ^ (i : ℕ) := by
  simp only [basisL27, Module.Basis.reindex_apply, PowerBasis.coe_basis, pbL27_gen]
  rfl

theorem basisL27_0 : basisL27 0 = 1 := by rw [basisL27_apply]; simp
theorem basisL27_1 : basisL27 1 = alphaL := by rw [basisL27_apply]; simp
theorem basisL27_2 : basisL27 2 = alphaL ^ 2 := by rw [basisL27_apply]; rfl

theorem basisL27_repr_apply (a₀ a₁ a₂ : K3) (i : Fin 3) :
    basisL27.repr (algebraMap K3 L27 a₀ + algebraMap K3 L27 a₁ * alphaL +
        algebraMap K3 L27 a₂ * alphaL ^ 2) i = ![a₀, a₁, a₂] i := by
  have hsum : algebraMap K3 L27 a₀ + algebraMap K3 L27 a₁ * alphaL +
      algebraMap K3 L27 a₂ * alphaL ^ 2 =
      a₀ • basisL27 0 + a₁ • basisL27 1 + a₂ • basisL27 2 := by
    rw [basisL27_0, basisL27_1, basisL27_2, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
      mul_one]
  rw [hsum, map_add, map_add, map_smul, map_smul, map_smul, basisL27.repr_self, basisL27.repr_self,
    basisL27.repr_self]
  fin_cases i <;> simp

/-- `Algebra.norm K₃ (c₀ + c₁ α + c₂ α²) = c₀³ + 2 c₁³ + 4 c₂³ - 6 c₀ c₁ c₂`. -/
theorem norm_L27_linear (c₀ c₁ c₂ : K3) :
    Algebra.norm K3 (algebraMap K3 L27 c₀ + algebraMap K3 L27 c₁ * alphaL +
        algebraMap K3 L27 c₂ * alphaL ^ 2) =
      c₀ ^ 3 + 2 * c₁ ^ 3 + 4 * c₂ ^ 3 - 6 * c₀ * c₁ * c₂ := by
  set z : L27 := algebraMap K3 L27 c₀ + algebraMap K3 L27 c₁ * alphaL +
    algebraMap K3 L27 c₂ * alphaL ^ 2
  have hc0 : z * basisL27 0 =
      algebraMap K3 L27 c₀ + algebraMap K3 L27 c₁ * alphaL + algebraMap K3 L27 c₂ * alphaL ^ 2 := by
    rw [basisL27_0, mul_one]
  have hc1 : z * basisL27 1 =
      algebraMap K3 L27 (2 * c₂) + algebraMap K3 L27 c₀ * alphaL +
        algebraMap K3 L27 c₁ * alphaL ^ 2 := by
    rw [basisL27_1, map_mul, map_ofNat]
    linear_combination algebraMap K3 L27 c₂ * alphaL_cube
  have hc2 : z * basisL27 2 =
      algebraMap K3 L27 (2 * c₁) + algebraMap K3 L27 (2 * c₂) * alphaL +
        algebraMap K3 L27 c₀ * alphaL ^ 2 := by
    rw [basisL27_2, map_mul, map_mul, map_ofNat]
    linear_combination (algebraMap K3 L27 c₁ + algebraMap K3 L27 c₂ * alphaL) * alphaL_cube
  rw [Algebra.norm_eq_matrix_det basisL27, Matrix.det_fin_three]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, hc0, hc1, hc2, basisL27_repr_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- `Algebra.trace K₃ (c₀ + c₁ α + c₂ α²) = 3 c₀`. -/
theorem trace_L27_linear (c₀ c₁ c₂ : K3) :
    Algebra.trace K3 L27 (algebraMap K3 L27 c₀ + algebraMap K3 L27 c₁ * alphaL +
        algebraMap K3 L27 c₂ * alphaL ^ 2) = 3 * c₀ := by
  set z : L27 := algebraMap K3 L27 c₀ + algebraMap K3 L27 c₁ * alphaL +
    algebraMap K3 L27 c₂ * alphaL ^ 2
  have hc0 : z * basisL27 0 =
      algebraMap K3 L27 c₀ + algebraMap K3 L27 c₁ * alphaL + algebraMap K3 L27 c₂ * alphaL ^ 2 := by
    rw [basisL27_0, mul_one]
  have hc1 : z * basisL27 1 =
      algebraMap K3 L27 (2 * c₂) + algebraMap K3 L27 c₀ * alphaL +
        algebraMap K3 L27 c₁ * alphaL ^ 2 := by
    rw [basisL27_1, map_mul, map_ofNat]
    linear_combination algebraMap K3 L27 c₂ * alphaL_cube
  have hc2 : z * basisL27 2 =
      algebraMap K3 L27 (2 * c₁) + algebraMap K3 L27 (2 * c₂) * alphaL +
        algebraMap K3 L27 c₀ * alphaL ^ 2 := by
    rw [basisL27_2, map_mul, map_mul, map_ofNat]
    linear_combination (algebraMap K3 L27 c₁ + algebraMap K3 L27 c₂ * alphaL) * alphaL_cube
  rw [Algebra.trace_eq_matrix_trace basisL27, Matrix.trace_fin_three]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, hc0, hc1, hc2, basisL27_repr_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-! ### Discriminant bound `36 ∈ relDiscr (𝓞 K₃) (𝓞 L₂₇)` and `L₂₇ ≃ₐ[K₃] rayClassField 𝔪₆` -/

/-- `√-3` as an element of `𝓞 K₃`. -/
noncomputable def sqrtNeg3O : 𝓞 K3 := eO3.symm ⟨-1, 2⟩

theorem sqrtNeg3O_coe : (sqrtNeg3O : K3) = ⟨0, 1⟩ := by
  rw [sqrtNeg3O, QuadraticAlgebra.ringOfIntegersEquivHalf_symm_apply_coe]
  ext <;> norm_num

theorem sqrtNeg3O_sq : sqrtNeg3O ^ 2 = -3 := by
  apply RingOfIntegers.ext
  change (sqrtNeg3O : K3) ^ 2 = -3
  rw [sqrtNeg3O_coe]
  ext
  · simp only [sq, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_neg, QuadraticAlgebra.re_ofNat]
    norm_num
  · simp only [sq, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_neg, QuadraticAlgebra.im_ofNat]
    norm_num

/-- `α` as an element of `𝓞 L₂₇`. -/
noncomputable def alphaO : 𝓞 L27 :=
  ⟨alphaL, ⟨X ^ 3 - C 2, by monicity!, by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, alphaL_cube, map_ofNat, sub_self]⟩⟩

theorem alphaO_cube : alphaO ^ 3 = 2 := by
  apply RingOfIntegers.ext
  change alphaL ^ 3 = 2
  exact alphaL_cube

/-- `θ₂ = (α + 1)² / √-3 ∈ L₂₇`, annihilated by `X³ + √-3 X² + 3 X - √-3`, hence integral. -/
noncomputable def theta2L : L27 :=
  (alphaL + 1) ^ 2 / algebraMap K3 L27 (sqrtNeg3O : K3)

theorem s_sq : (algebraMap K3 L27 (sqrtNeg3O : K3)) ^ 2 = -3 := by
  have h1 : (sqrtNeg3O : K3) ^ 2 = -3 := by
    have h := congrArg (algebraMap (𝓞 K3) K3) sqrtNeg3O_sq
    rw [map_pow, map_neg, map_ofNat] at h
    exact h
  rw [← map_pow, h1, map_neg, map_ofNat]

theorem s_ne_zero : algebraMap K3 L27 (sqrtNeg3O : K3) ≠ 0 := by
  intro h; have := s_sq; rw [h] at this; norm_num at this

theorem theta2L_poly :
    theta2L ^ 3 + algebraMap K3 L27 (sqrtNeg3O : K3) * theta2L ^ 2 + 3 * theta2L -
      algebraMap K3 L27 (sqrtNeg3O : K3) = 0 := by
  set s : L27 := algebraMap K3 L27 (sqrtNeg3O : K3)
  have hs2 : s ^ 2 = -3 := s_sq
  have hs0 : s ≠ 0 := s_ne_zero
  have ha3 : alphaL ^ 3 = 2 := alphaL_cube
  have hs4 : s ^ 4 = 9 := by linear_combination (s ^ 2 - 3) * hs2
  have hnum : ((alphaL + 1) ^ 2) ^ 3 + s ^ 2 * ((alphaL + 1) ^ 2) ^ 2 +
      3 * s ^ 2 * (alphaL + 1) ^ 2 - s ^ 4 = 0 := by
    rw [hs2, hs4]
    linear_combination (alphaL ^ 3 + 6 * alphaL ^ 2 + 12 * alphaL + 10) * ha3
  have h1 : theta2L ^ 3 + s * theta2L ^ 2 + 3 * theta2L - s =
      (((alphaL + 1) ^ 2) ^ 3 + s ^ 2 * ((alphaL + 1) ^ 2) ^ 2 +
        3 * s ^ 2 * (alphaL + 1) ^ 2 - s ^ 4) / s ^ 3 := by
    change ((alphaL + 1) ^ 2 / s) ^ 3 + s * ((alphaL + 1) ^ 2 / s) ^ 2 +
      3 * ((alphaL + 1) ^ 2 / s) - s = _
    field_simp
  rw [h1, hnum, zero_div]

theorem theta2L_isIntegral : IsIntegral ℤ theta2L := by
  have hK : IsIntegral (𝓞 K3) theta2L := by
    refine ⟨X ^ 3 + C sqrtNeg3O * X ^ 2 + C 3 * X - C sqrtNeg3O, by monicity!, ?_⟩
    simp [IsScalarTower.algebraMap_apply (𝓞 K3) K3 L27]
    exact theta2L_poly
  exact isIntegral_trans (R := ℤ) (A := 𝓞 K3) theta2L hK

/-- `θ₂` as an element of `𝓞 L₂₇`. -/
noncomputable def theta2O : 𝓞 L27 := ⟨theta2L, theta2L_isIntegral⟩

/-- `θ₂` generates `L₂₇` over `K₃` (since `θ₂ ∉ K₃` and `[L₂₇ : K₃] = 3` is prime). -/
theorem adjoin_theta2L : Algebra.adjoin K3 {theta2L} = ⊤ := by
  have hnot : ∀ c : K3, theta2L ≠ algebraMap K3 L27 c := by
    intro c hc
    have hmul : (alphaL + 1) ^ 2 = algebraMap K3 L27 (c * (sqrtNeg3O : K3)) := by
      rw [map_mul, ← hc, theta2L, div_mul_cancel₀ _ s_ne_zero]
    have hcoeff := congrArg (fun x ↦ basisL27.repr x 2) hmul
    have hlhs : (alphaL + 1) ^ 2 = algebraMap K3 L27 1 + algebraMap K3 L27 2 * alphaL +
        algebraMap K3 L27 1 * alphaL ^ 2 := by
      simp only [map_one, map_ofNat, one_mul]; ring
    have hrhs : algebraMap K3 L27 (c * (sqrtNeg3O : K3)) =
        algebraMap K3 L27 (c * (sqrtNeg3O : K3)) + algebraMap K3 L27 0 * alphaL +
          algebraMap K3 L27 0 * alphaL ^ 2 := by simp
    rw [hlhs, hrhs, basisL27_repr_apply, basisL27_repr_apply] at hcoeff
    norm_num at hcoeff
  have hint : IsIntegral K3 theta2L := IsIntegral.tower_top theta2L_isIntegral
  have hdeg_dvd : (minpoly K3 theta2L).natDegree ∣ 3 := by
    rw [← finrank_L27, ← IntermediateField.adjoin.finrank hint]
    have hfin_top : Module.finrank K3 (⊤ : IntermediateField K3 L27) = Module.finrank K3 L27 :=
      IntermediateField.topEquiv.toLinearEquiv.finrank_eq
    rw [← hfin_top]
    exact IntermediateField.finrank_dvd_of_le_right le_top
  have hdeg3 : (minpoly K3 theta2L).natDegree = 3 := by
    rcases (by decide : Nat.Prime 3).eq_one_or_self_of_dvd _ hdeg_dvd with h1 | h3
    · exfalso
      have hfin1 : Module.finrank K3 ↥(IntermediateField.adjoin K3 {theta2L}) = 1 := by
        rw [IntermediateField.adjoin.finrank hint, h1]
      have hbot := IntermediateField.finrank_eq_one_iff.mp hfin1
      have hmem : theta2L ∈ (⊥ : IntermediateField K3 L27) :=
        hbot ▸ IntermediateField.mem_adjoin_simple_self K3 theta2L
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem
      exact hnot c hc.symm
    · exact h3
  have hfin_sub : Module.finrank K3 (Algebra.adjoin K3 {theta2L}) = Module.finrank K3 L27 := by
    rw [(Algebra.adjoin.powerBasis hint).finrank, Algebra.adjoin.powerBasis_dim, hdeg3, finrank_L27]
  exact Subalgebra.toSubmodule_injective (Submodule.eq_top_of_finrank_eq hfin_sub)

/-- `36 ∈ relDiscr (𝓞 K₃) (𝓞 L₂₇)`, hence `relDiscr (𝓞 K₃) (𝓞 L₂₇) ∣ (6)²`. -/
theorem span_six_sq_le_relDiscr :
    Ideal.span {(6 : 𝓞 K3)} ^ 2 ≤ relDiscr (𝓞 K3) (𝓞 L27) := by
  have : Module.Finite (𝓞 K3) (𝓞 L27) := Module.Finite.of_restrictScalars_finite ℤ _ _
  -- 1. `3 α² ∈ differentIdeal` gives `108 ∈ relDiscr`.
  let d1 : 𝓞 L27 := (3 : 𝓞 L27) * alphaO ^ 2
  have h1_mem : d1 ∈ differentIdeal (𝓞 K3) (𝓞 L27) := by
    have h := TauCeti.aeval_derivative_mem_differentIdeal_of_aeval_eq_zero (A := 𝓞 K3) (K := K3)
      (L := L27) (B := 𝓞 L27) (x := alphaO) adjoin_alphaL (p := X ^ 3 - C 2) (by
        simp [alphaO_cube, map_ofNat])
    simpa [d1, Polynomial.derivative_X_pow, map_ofNat, show (2 : 𝓞 L27) + 1 = 3 by norm_num] using h
  have h108 : (108 : 𝓞 K3) ∈ relDiscr (𝓞 K3) (𝓞 L27) := by
    have hdvd : Ideal.relNorm (𝓞 K3) (Ideal.span {d1}) ≤ relDiscr (𝓞 K3) (𝓞 L27) := by
      rw [relDiscr_def, ← Ideal.dvd_iff_le]
      exact map_dvd (Ideal.relNorm (𝓞 K3))
        (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h1_mem))
    have hnorm : Algebra.intNorm (𝓞 K3) (𝓞 L27) d1 = 108 := by
      apply FaithfulSMul.algebraMap_injective (𝓞 K3) K3
      rw [Algebra.algebraMap_intNorm (L := L27), map_ofNat]
      have hval : (algebraMap (𝓞 L27) L27 d1) =
          algebraMap K3 L27 0 + algebraMap K3 L27 0 * alphaL + algebraMap K3 L27 3 * alphaL ^ 2 := by
        change (3 : L27) * alphaL ^ 2 = _
        simp [map_ofNat]
      rw [hval, norm_L27_linear]
      norm_num
    rw [Ideal.relNorm_singleton, hnorm] at hdvd
    exact hdvd (Ideal.mem_span_singleton_self _)
  -- 2. `p₂'(θ₂) = -2(2 + α + 2α²) ∈ differentIdeal` gives `-144 ∈ relDiscr`.
  let d2 : 𝓞 L27 := (3 : 𝓞 L27) * theta2O ^ 2 +
      algebraMap (𝓞 K3) (𝓞 L27) (2 * sqrtNeg3O) * theta2O + 3
  have h2_mem : d2 ∈ differentIdeal (𝓞 K3) (𝓞 L27) := by
    have h := TauCeti.aeval_derivative_mem_differentIdeal_of_aeval_eq_zero (A := 𝓞 K3) (K := K3)
      (L := L27) (B := 𝓞 L27) (x := theta2O) adjoin_theta2L
      (p := X ^ 3 + C sqrtNeg3O * X ^ 2 + C 3 * X - C sqrtNeg3O) (by
        apply RingOfIntegers.ext
        simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C,
          ← IsScalarTower.algebraMap_apply (𝓞 K3) (𝓞 L27) L27,
          IsScalarTower.algebraMap_apply (𝓞 K3) K3 L27, map_ofNat]
        exact theta2L_poly)
    have hder : aeval theta2O (derivative (X ^ 3 + C sqrtNeg3O * X ^ 2 + C 3 * X - C sqrtNeg3O)) = d2 := by
      have hp : derivative (X ^ 3 + C sqrtNeg3O * X ^ 2 + C (3 : 𝓞 K3) * X - C sqrtNeg3O) =
          C (3 : 𝓞 K3) * X ^ 2 + C (2 * sqrtNeg3O) * X + C (3 : 𝓞 K3) := by
        simp [map_mul, map_ofNat]
        ring
      rw [hp]
      simp only [d2, map_add, map_mul, map_pow, aeval_X, aeval_C, map_ofNat]
    rwa [hder] at h
  have h144 : (-144 : 𝓞 K3) ∈ relDiscr (𝓞 K3) (𝓞 L27) := by
    have hdvd : Ideal.relNorm (𝓞 K3) (Ideal.span {d2}) ≤ relDiscr (𝓞 K3) (𝓞 L27) := by
      rw [relDiscr_def, ← Ideal.dvd_iff_le]
      exact map_dvd (Ideal.relNorm (𝓞 K3))
        (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h2_mem))
    have hnorm : Algebra.intNorm (𝓞 K3) (𝓞 L27) d2 = -144 := by
      apply FaithfulSMul.algebraMap_injective (𝓞 K3) K3
      rw [Algebra.algebraMap_intNorm (L := L27), map_neg, map_ofNat]
      set s : L27 := algebraMap K3 L27 (sqrtNeg3O : K3)
      have hs2 : s ^ 2 = -3 := s_sq
      have hs0 : s ≠ 0 := s_ne_zero
      have hval : algebraMap (𝓞 L27) L27 d2 =
          algebraMap K3 L27 (-4) + algebraMap K3 L27 (-2) * alphaL +
            algebraMap K3 L27 (-4) * alphaL ^ 2 := by
        have hcoe : algebraMap (𝓞 L27) L27 d2 = 3 * theta2L ^ 2 + 2 * s * theta2L + 3 := by
          simp only [d2, map_add, map_mul, map_pow, map_ofNat,
            ← IsScalarTower.algebraMap_apply (𝓞 K3) (𝓞 L27) L27,
            IsScalarTower.algebraMap_apply (𝓞 K3) K3 L27]
          rfl
        rw [hcoe, map_neg, map_neg, map_ofNat, map_ofNat]
        change 3 * ((alphaL + 1) ^ 2 / s) ^ 2 + 2 * s * ((alphaL + 1) ^ 2 / s) + 3 =
          -4 + -2 * alphaL + -4 * alphaL ^ 2
        field_simp
        linear_combination (3 * alphaL + 12) * alphaL_cube +
          (6 * alphaL ^ 2 + 6 * alphaL + 9) * hs2
      rw [hval, norm_L27_linear]
      norm_num
    rw [Ideal.relNorm_singleton, hnorm] at hdvd
    exact hdvd (Ideal.mem_span_singleton_self _)
  -- 3. `36 = -(-144) - 108 ∈ relDiscr`.
  have h36 : (36 : 𝓞 K3) ∈ relDiscr (𝓞 K3) (𝓞 L27) := by
    have h := Ideal.sub_mem _ ((relDiscr (𝓞 K3) (𝓞 L27)).neg_mem h144) h108
    convert h using 1
    norm_num
  rw [Ideal.span_singleton_pow, show (6 : 𝓞 K3) ^ 2 = 36 by norm_num]
  exact (Ideal.span_singleton_le_iff_mem _).mpr h36

/-- For the prime-degree `3` extension `L₂₇ / K₃`, `relDiscr = (abelianConductor) ^ 2`. -/
theorem relDiscr_eq_abelianConductor_sq :
    relDiscr (𝓞 K3) (𝓞 L27) = (abelianConductor K3 L27).finitePart ^ 2 := by
  have : Module.Finite (𝓞 K3) (𝓞 L27) := Module.Finite.of_restrictScalars_finite ℤ _ _
  have hcd := relDiscr_eq_finprod_finitePart_abelianConductor (K := K3) (L := L27) ℂ
  rw [hcd]
  have hcardG : Fintype.card Gal(L27/K3) = 3 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, finrank_L27]
  let _ : CommGroup Gal(L27/K3) := ⟨fun x y ↦ IsMulCommutative.is_comm.comm x y⟩
  have hfin_char : Finite (Gal(L27/K3) →* ℂˣ) :=
    Finite.of_injective (fun χ : Gal(L27/K3) →* ℂˣ ↦ (fun g ↦ (⟨χ g, by
      rw [mem_rootsOfUnity, ← map_pow, pow_card_eq_one, map_one]⟩ :
        rootsOfUnity (Fintype.card Gal(L27/K3)) ℂ))) (fun χ₁ χ₂ h ↦ by
        ext g; exact congrArg Units.val (congrArg Subtype.val (congrFun h g)))
  let _ : Fintype (Gal(L27/K3) →* ℂˣ) := Fintype.ofFinite _
  have hcard_char : Fintype.card (Gal(L27/K3) →* ℂˣ) = 3 := by
    rw [← Nat.card_eq_fintype_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Gal(L27/K3) ℂ,
      Nat.card_eq_fintype_card, hcardG]
  rw [finprod_eq_prod_of_fintype,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : Gal(L27/K3) →* ℂˣ))]
  have htriv : (abelianConductor K3 ↥(IntermediateField.fixedField
      (1 : Gal(L27/K3) →* ℂˣ).ker)).finitePart = 1 := by
    have hbot : IntermediateField.fixedField (1 : Gal(L27/K3) →* ℂˣ).ker = ⊥ := by
      rw [MonoidHom.ker_one, IsGalois.fixedField_top]
    let e : ↥(IntermediateField.fixedField (1 : Gal(L27/K3) →* ℂˣ).ker) ≃ₐ[K3] K3 :=
      (IntermediateField.equivOfEq hbot).trans (IntermediateField.botEquiv K3 L27)
    rw [abelianConductor_eq_of_algEquiv e, abelianConductor_self]
    exact Ideal.one_eq_top.symm
  have hnontriv : ∀ χ ∈ Finset.univ.erase (1 : Gal(L27/K3) →* ℂˣ),
      (abelianConductor K3 ↥(IntermediateField.fixedField χ.ker)).finitePart =
        (abelianConductor K3 L27).finitePart := by
    intro χ hχ
    have hne : χ ≠ 1 := Finset.ne_of_mem_erase hχ
    have hker_ne_top : χ.ker ≠ ⊤ := fun htop ↦ hne (MonoidHom.ker_eq_top_iff.mp htop)
    have hker_dvd : Nat.card χ.ker ∣ 3 := by
      rw [← hcardG, ← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card _
    have hker_bot : χ.ker = ⊥ := by
      rcases (by decide : Nat.Prime 3).eq_one_or_self_of_dvd _ hker_dvd with h1 | h3
      · exact Subgroup.eq_bot_of_card_eq _ h1
      · exfalso
        exact hker_ne_top (Subgroup.eq_top_of_card_eq _ (by rw [h3, Nat.card_eq_fintype_card, hcardG]))
    have htop : IntermediateField.fixedField χ.ker = ⊤ := by
      rw [hker_bot, IntermediateField.fixedField_bot]
    let e : ↥(IntermediateField.fixedField χ.ker) ≃ₐ[K3] L27 :=
      (IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv
    rw [abelianConductor_eq_of_algEquiv e]
  rw [htriv, one_mul, Finset.prod_congr rfl hnontriv, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard_char]

/-- **`L₂₇ ≃ₐ[K₃] rayClassField 𝔪₆`**: `ℚ(√-3, ∛2)` is isomorphic over `K₃` to the ray class
field of `ℚ(√-3)` of modulus `(6)`. -/
theorem nonempty_algEquiv_L27_rayClassField :
    Nonempty (L27 ≃ₐ[K3] rayClassField modSix) := by
  have hdvd_sq : (abelianConductor K3 L27).finitePart ^ 2 ∣ Ideal.span {(6 : 𝓞 K3)} ^ 2 := by
    rw [← relDiscr_eq_abelianConductor_sq, Ideal.dvd_iff_le]
    exact span_six_sq_le_relDiscr
  have hdvd_fin : (abelianConductor K3 L27).finitePart ∣ Ideal.span {(6 : 𝓞 K3)} :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp hdvd_sq
  have hinf : (abelianConductor K3 L27).infinitePart ⊆ modSix.infinitePart := by
    intro w _
    exact (InfinitePlace.not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w.1) w.2).elim
  have hadm : IsAdmissibleModulus K3 L27 modSix :=
    (isAdmissibleModulus_iff_abelianConductor_dvd modSix).mpr ⟨hdvd_fin, hinf⟩
  let ι : L27 →ₐ[K3] SeparableClosure K3 := IsSepClosed.lift
  have hle : ι.fieldRange ≤ rayClassField modSix :=
    (isAdmissibleModulus_iff_le_rayClassField modSix ι).mp hadm
  have hfin_range : Module.finrank K3 ι.fieldRange = 3 := by
    rw [← ι.equivFieldRange.toLinearEquiv.finrank_eq, finrank_L27]
  have heq : ι.fieldRange = rayClassField modSix :=
    IntermediateField.eq_of_le_of_finrank_eq hle (hfin_range.trans finrank_rayClassField_modSix.symm)
  exact ⟨ι.equivFieldRange.trans (IntermediateField.equivOfEq heq)⟩

/-! ### Trace criterion `6 * x ∈ 𝓞 K₃[α]` and splitting equivalence -/

/-- For every `x ∈ 𝓞 L₂₇`, `6 * x ∈ 𝓞 K₃[α]`. -/
theorem six_mul_mem_adjoin_alphaO (x : 𝓞 L27) :
    ∃ b₀ b₁ b₂ : 𝓞 K3,
      (6 : 𝓞 L27) * x = algebraMap (𝓞 K3) (𝓞 L27) b₀ +
        algebraMap (𝓞 K3) (𝓞 L27) b₁ * alphaO +
        algebraMap (𝓞 K3) (𝓞 L27) b₂ * alphaO ^ 2 := by
  set c₀ : K3 := basisL27.repr (x : L27) 0
  set c₁ : K3 := basisL27.repr (x : L27) 1
  set c₂ : K3 := basisL27.repr (x : L27) 2
  have hx_eq : (x : L27) = algebraMap K3 L27 c₀ + algebraMap K3 L27 c₁ * alphaL +
      algebraMap K3 L27 c₂ * alphaL ^ 2 := by
    have hsum := (basisL27.sum_repr (x : L27)).symm
    rw [Fin.sum_univ_three, basisL27_0, basisL27_1, basisL27_2, Algebra.smul_def, Algebra.smul_def,
      Algebra.smul_def, mul_one] at hsum
    exact hsum
  have htr0 : Algebra.trace K3 L27 (x : L27) = 3 * c₀ := by rw [hx_eq, trace_L27_linear]
  have htr1 : Algebra.trace K3 L27 ((x * alphaO : 𝓞 L27) : L27) = 6 * c₂ := by
    have hmul : ((x * alphaO : 𝓞 L27) : L27) =
        algebraMap K3 L27 (2 * c₂) + algebraMap K3 L27 c₀ * alphaL +
          algebraMap K3 L27 c₁ * alphaL ^ 2 := by
      change (x : L27) * alphaL = _
      rw [hx_eq, map_mul, map_ofNat]
      linear_combination algebraMap K3 L27 c₂ * alphaL_cube
    rw [hmul, trace_L27_linear]; ring
  have htr2 : Algebra.trace K3 L27 ((x * alphaO ^ 2 : 𝓞 L27) : L27) = 6 * c₁ := by
    have hmul : ((x * alphaO ^ 2 : 𝓞 L27) : L27) =
        algebraMap K3 L27 (2 * c₁) + algebraMap K3 L27 (2 * c₂) * alphaL +
          algebraMap K3 L27 c₀ * alphaL ^ 2 := by
      change (x : L27) * alphaL ^ 2 = _
      rw [hx_eq, map_mul, map_mul, map_ofNat]
      linear_combination (algebraMap K3 L27 c₁ + algebraMap K3 L27 c₂ * alphaL) * alphaL_cube
    rw [hmul, trace_L27_linear]; ring
  have hint_tr : ∀ y : 𝓞 L27, IsIntegral ℤ (Algebra.trace K3 L27 (y : L27)) := fun y ↦
    Algebra.isIntegral_trace (IsIntegral.tower_top (R := ℤ) y.2)
  refine ⟨⟨6 * c₀, by
      change IsIntegral ℤ (6 * c₀)
      have h3 := hint_tr x
      rw [htr0] at h3
      have h2 : IsIntegral ℤ ((2 : ℤ) : K3) := isIntegral_algebraMap
      simpa [show (6 : K3) * c₀ = ((2 : ℤ) : K3) * (3 * c₀) by push_cast; ring] using h2.mul h3⟩,
    ⟨6 * c₁, htr2 ▸ hint_tr (x * alphaO ^ 2)⟩,
    ⟨6 * c₂, htr1 ▸ hint_tr (x * alphaO)⟩, ?_⟩
  apply RingOfIntegers.ext
  change (6 : L27) * (x : L27) =
    algebraMap K3 L27 (6 * c₀) + algebraMap K3 L27 (6 * c₁) * alphaL +
      algebraMap K3 L27 (6 * c₂) * alphaL ^ 2
  rw [hx_eq, map_mul, map_mul, map_mul, map_ofNat]
  ring

/-- For a prime `p ≠ 2, 3`, `p` splits in `K₃ = ℚ(√-3)` iff `p % 3 = 1`. -/
theorem ncard_primesOver_K3_iff (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K3)).ncard = 2 ↔ p % 3 = 1 := by
  have hcop : ¬ (p : ℤ) ∣ (-3 : ℤ) := by
    intro h
    have h' : p ∣ 3 := by simpa using Int.natAbs_dvd_natAbs.mpr h
    exact hp3 (((by decide : Nat.Prime 3).eq_one_or_self_of_dvd p h').resolve_left hp.out.ne_one)
  have hq := NumberField.ncard_primesOver_quadratic_iff (K := K3)
    QuadraticAlgebra.minpoly_integralSqrt_omega QuadraticAlgebra.adjoin_integralSqrt_omega
    hp2 hcop
  rw [finrank_K3] at hq
  rw [hq]
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hqr := legendreSym.quadratic_reciprocity hp2 (by decide : (3 : ℕ) ≠ 2) hp3
  have hneg : legendreSym p (-3) = legendreSym 3 p := by
    have hmul : legendreSym p (-3) = legendreSym p (-1) * legendreSym p 3 := by
      rw [← legendreSym.mul]; ring_nf
    have h3 : legendreSym 3 p * legendreSym 3 p = 1 := by
      have hp3_ne : ((p : ℤ) : ZMod 3) ≠ 0 := by
        intro h0
        rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff] at h0
        exact hp3 ((hp.out.eq_one_or_self_of_dvd 3 h0).resolve_left (by decide)).symm
      rcases legendreSym.eq_one_or_neg_one 3 hp3_ne with h1 | hm1
      · rw [h1]; norm_num
      · rw [hm1]; norm_num
    have hneg1 : legendreSym p (-1) = (-1 : ℤ) ^ (p / 2) := by
      rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_eq_if_mod_four]
      have hodd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left hp2
      have hne0 : p % 2 ≠ 0 := by omega
      rw [ite_eq_right hne0]
      rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h4 | h4
      · rw [ite_eq_left h4, show p / 2 = 2 * (p / 4) by omega, pow_mul]; norm_num
      · rw [ite_eq_right (by omega), show p / 2 = 2 * (p / 4) + 1 by omega, pow_add, pow_mul]
        norm_num
    have hpow2 : (-1 : ℤ) ^ (p / 2) * (-1 : ℤ) ^ (p / 2) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hqr' : legendreSym p 3 = (-1 : ℤ) ^ (p / 2) * legendreSym 3 p := by
      simp only [show (3 : ℕ) / 2 = 1 by decide, mul_one, Nat.cast_ofNat] at hqr
      calc legendreSym p 3 = legendreSym p 3 * (legendreSym 3 p * legendreSym 3 p) := by rw [h3, mul_one]
        _ = legendreSym 3 p * (legendreSym 3 p * legendreSym p 3) := by ring
        _ = (-1 : ℤ) ^ (p / 2) * legendreSym 3 p := by rw [hqr]; ring
    rw [hmul, hneg1, hqr', ← mul_assoc, hpow2, one_mul]
  rw [hneg]
  have hp3_ne : p % 3 ≠ 0 := fun h0 ↦ hp3 ((hp.out.eq_one_or_self_of_dvd 3
    (Nat.dvd_of_mod_eq_zero h0)).resolve_left (by decide)).symm
  have hmod : legendreSym 3 (p : ℤ) = legendreSym 3 ((p % 3 : ℕ) : ℤ) := by
    rw [legendreSym.mod 3 (p : ℤ), legendreSym.mod 3 ((p % 3 : ℕ) : ℤ)]
    congr 1
    rw [Int.natCast_emod, Int.emod_emod]
  rw [hmod]
  rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with h1 | h2
  · rw [h1]; norm_num
  · rw [h2]
    have hne : legendreSym 3 2 ≠ 1 := by
      have h20 : ((2 : ℤ) : ZMod 3) ≠ 0 := by
        intro h; have := congrArg ZMod.val h; norm_num at this
      rw [ne_eq, legendreSym.eq_one_iff 3 h20]
      rintro ⟨r, hr⟩
      have hv := congrArg ZMod.val hr
      have hlt : r.val < 3 := ZMod.val_lt r
      rw [Int.cast_ofNat, ZMod.val_mul] at hv
      have h2v : (2 : ZMod 3).val = 2 := by rfl
      rw [h2v] at hv
      interval_cases r.val <;> omega
    simp [hne]

/-- If `P` is a prime of `𝓞 K₃` of absolute norm `p` (`p ≠ 2, 3`), then `P` splits completely in
`L₂₇ = K₃(∛2)` iff `2` is a cube in `ZMod p`. -/
theorem primesOver_L27_iff_exists_cube (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (P : Ideal (𝓞 K3)) [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})] (hNP : Ideal.absNorm P = p) :
    (P.primesOver (𝓞 L27)).ncard = 3 ↔ ∃ a : ZMod p, a ^ 3 = 2 := by
  have hpZ0 : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hpZ0 P
  have : P.IsMaximal := ‹P.IsPrime›.isMaximal hP0
  have : Finite (𝓞 K3 ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hP0
  let _ : Fintype (𝓞 K3 ⧸ P) := Fintype.ofFinite _
  have hcardP : Fintype.card (𝓞 K3 ⧸ P) = p := by
    rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hNP]
  have hpP : (p : 𝓞 K3) ∈ P := by
    have hm : (p : ℤ) ∈ P.under ℤ :=
      (Ideal.LiesOver.over (P := P) (p := Ideal.span {(p : ℤ)})).symm ▸
        Ideal.mem_span_singleton_self _
    have := Ideal.mem_comap.mp hm
    rwa [eq_intCast, Int.cast_natCast] at this
  have hcharP : CharP (𝓞 K3 ⧸ P) p := by
    refine (CharP.charP_iff_prime_eq_zero hp.out).mpr ?_
    rw [show (p : 𝓞 K3 ⧸ P) = Ideal.Quotient.mk P (p : 𝓞 K3) from rfl,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hpP
  let eP : ZMod p ≃+* (𝓞 K3 ⧸ P) :=
    RingEquiv.ofBijective (ZMod.castHom (dvd_refl p) (𝓞 K3 ⧸ P))
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨RingHom.injective _, by rw [ZMod.card, hcardP]⟩)
  have hP_cop6 : P ∈ integralIdealsPrimeTo modSix := by
    rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff]
    refine ⟨hP0, fun v hv hdvd ↦ ?_⟩
    have hvP : v.asIdeal = P :=
      ‹P.IsMaximal›.eq_of_le v.isPrime.ne_top (Ideal.le_of_dvd hdvd) |>.symm
    have h6P : (6 : 𝓞 K3) ∈ P := by
      have hv6 : v.asIdeal ∣ Ideal.span {(6 : 𝓞 K3)} := (Modulus.mem_support_iff modSix v).mp hv
      rw [← hvP]; exact (Ideal.dvd_iff_le.mp hv6) (Ideal.mem_span_singleton_self _)
    have h60 : (Ideal.Quotient.mk P) (6 : 𝓞 K3) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h6P
    have h6z : ((6 : ℕ) : ZMod p) = 0 := eP.injective (by simpa [map_ofNat] using h60)
    have h6_dvd : p ∣ 6 := (ZMod.natCast_eq_zero_iff 6 p).mp h6z
    rcases hp.out.dvd_mul.mp (show p ∣ 2 * 3 from h6_dvd) with h2 | h3
    · exact hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p h2).resolve_left hp.out.ne_one)
    · exact hp3 (((by decide : Nat.Prime 3).eq_one_or_self_of_dvd p h3).resolve_left hp.out.ne_one)
  have hP_unram : ∀ (Q : Ideal (𝓞 L27)) [Q.IsPrime] [Q.LiesOver P],
      Algebra.IsUnramifiedAt (𝓞 K3) Q := by
    intro Q _ _
    obtain ⟨eR⟩ := nonempty_algEquiv_L27_rayClassField
    have hadm : IsAdmissibleModulus K3 L27 modSix :=
      (isAdmissibleModulus_iff_le_rayClassField modSix
        ((rayClassField modSix).val.comp eR.toAlgHom)).mpr (by
          rintro _ ⟨x, rfl⟩; exact (eR x).2)
    exact hadm.isUnramifiedAt_of_integralIdealsPrimeTo ⟨P, hP_cop6⟩ Q
  constructor
  · intro h3
    obtain ⟨Q, hQp, hQl⟩ := P.nonempty_primesOver (S := 𝓞 L27)
    have hQ0 : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hP0 Q
    have : Q.IsMaximal := hQp.isMaximal hQ0
    have : Finite (𝓞 L27 ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hQ0
    let _ : Fintype (𝓞 L27 ⧸ Q) := Fintype.ofFinite _
    have : Algebra.IsUnramifiedAt (𝓞 K3) Q := hP_unram Q
    have hf1 : Q.inertiaDeg (𝓞 K3) = 1 := by
      have hmul := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn P (𝓞 L27) Gal(L27/K3)
      rw [h3, IsGaloisGroup.card_eq_finrank Gal(L27/K3) K3 L27, finrank_L27,
        Ideal.ramificationIdxIn_eq_ramificationIdx P Q Gal(L27/K3),
        Ideal.inertiaDegIn_eq_inertiaDeg P Q Gal(L27/K3),
        Ideal.ramificationIdx_eq_one_of_isUnramifiedAt, one_mul] at hmul
      omega
    have hcardQ : Fintype.card (𝓞 L27 ⧸ Q) = p := by
      have h1 : Module.finrank (𝓞 K3 ⧸ P) (𝓞 L27 ⧸ Q) = 1 := by
        rw [← Ideal.inertiaDeg_eq_of_isMaximal (p := P) (q := Q), hf1]
      have h2 := Module.card_eq_pow_finrank (K := 𝓞 K3 ⧸ P) (V := 𝓞 L27 ⧸ Q)
      rw [hcardP, h1, pow_one] at h2
      exact h2
    let ι : (𝓞 K3 ⧸ P) →+* (𝓞 L27 ⧸ Q) := algebraMap (𝓞 K3 ⧸ P) (𝓞 L27 ⧸ Q)
    have hbij : Function.Bijective ι :=
      (Fintype.bijective_iff_injective_and_card ι).mpr ⟨RingHom.injective ι, by rw [hcardP, hcardQ]⟩
    let ePQ : (𝓞 K3 ⧸ P) ≃+* (𝓞 L27 ⧸ Q) := RingEquiv.ofBijective ι hbij
    let a : ZMod p := eP.symm (ePQ.symm (Ideal.Quotient.mk Q alphaO))
    refine ⟨a, ?_⟩
    apply (eP.trans ePQ).injective
    rw [map_pow, map_ofNat]
    have ha : (eP.trans ePQ) a = Ideal.Quotient.mk Q alphaO := by simp [a]
    rw [ha, ← map_pow, alphaO_cube, map_ofNat]
  · rintro ⟨a, ha⟩
    obtain ⟨Q, hQp, hQl⟩ := P.nonempty_primesOver (S := 𝓞 L27)
    have hQ0 : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hP0 Q
    have : Q.IsMaximal := hQp.isMaximal hQ0
    have : Finite (𝓞 L27 ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hQ0
    let _ : Fintype (𝓞 L27 ⧸ Q) := Fintype.ofFinite _
    have : Algebra.IsUnramifiedAt (𝓞 K3) Q := hP_unram Q
    let ι : (𝓞 K3 ⧸ P) →+* (𝓞 L27 ⧸ Q) := algebraMap (𝓞 K3 ⧸ P) (𝓞 L27 ⧸ Q)
    let z3O : 𝓞 K3 := eO3.symm ⟨-1, 1⟩
    have hz3_poly : z3O ^ 2 + z3O + 1 = 0 := by
      apply eO3.injective
      rw [map_add, map_add, map_pow, map_one, map_zero, AlgEquiv.apply_symm_apply]
      ext
      · simp only [sq, QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
          QuadraticAlgebra.re_one, QuadraticAlgebra.re_zero]; norm_num
      · simp only [sq, QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul,
          QuadraticAlgebra.im_one, QuadraticAlgebra.im_zero]; norm_num
    let aP : 𝓞 K3 ⧸ P := eP a
    let zP : 𝓞 K3 ⧸ P := Ideal.Quotient.mk P z3O
    have haP3 : aP ^ 3 = 2 := by rw [← map_pow, ha, map_ofNat]
    have hzP : zP ^ 2 + zP + 1 = 0 := by
      have := congrArg (Ideal.Quotient.mk P) hz3_poly
      simpa [zP] using this
    have hα_prod : (Ideal.Quotient.mk Q alphaO - ι aP) *
        (Ideal.Quotient.mk Q alphaO - ι (zP * aP)) *
        (Ideal.Quotient.mk Q alphaO - ι (zP ^ 2 * aP)) = 0 := by
      have hα3 : (Ideal.Quotient.mk Q alphaO) ^ 3 = 2 := by
        rw [← map_pow, alphaO_cube, map_ofNat]
      have hιa3 : (ι aP) ^ 3 = 2 := by rw [← map_pow, haP3, map_ofNat]
      have hιz : (ι zP) ^ 2 + ι zP + 1 = 0 := by
        have := congrArg ι hzP; simpa using this
      have hιz3 : (ι zP) ^ 3 = 1 := by linear_combination (ι zP - 1) * hιz
      rw [map_mul, map_mul, map_pow]
      linear_combination hα3 - hιa3 - (ι aP) ^ 3 * hιz3 -
        ((Ideal.Quotient.mk Q alphaO) ^ 2 * ι aP -
          Ideal.Quotient.mk Q alphaO * (ι aP) ^ 2 * ι zP) * hιz
    have hα_mem : ∃ c : 𝓞 K3 ⧸ P, Ideal.Quotient.mk Q alphaO = ι c := by
      rcases mul_eq_zero.mp hα_prod with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact ⟨aP, sub_eq_zero.mp h1⟩
        · exact ⟨zP * aP, sub_eq_zero.mp h2⟩
      · exact ⟨zP ^ 2 * aP, sub_eq_zero.mp h3⟩
    obtain ⟨cα, hcα⟩ := hα_mem
    have h6ne : (6 : 𝓞 K3 ⧸ P) ≠ 0 := by
      intro h0
      have h6z : ((6 : ℕ) : ZMod p) = 0 := eP.injective (by simpa [map_ofNat] using h0)
      have h6_dvd : p ∣ 6 := (ZMod.natCast_eq_zero_iff 6 p).mp h6z
      rcases hp.out.dvd_mul.mp (show p ∣ 2 * 3 from h6_dvd) with h2 | h3
      · exact hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p h2).resolve_left hp.out.ne_one)
      · exact hp3 (((by decide : Nat.Prime 3).eq_one_or_self_of_dvd p h3).resolve_left hp.out.ne_one)
    have h6Qne : (6 : 𝓞 L27 ⧸ Q) ≠ 0 := fun h ↦
      h6ne (RingHom.injective ι (by rw [map_ofNat, map_zero]; exact h))
    have hι_surj : Function.Surjective ι := by
      intro y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨b₀, b₁, b₂, hb⟩ := six_mul_mem_adjoin_alphaO x
      have h6x := congrArg (Ideal.Quotient.mk Q) hb
      simp only [map_add, map_mul, map_pow, map_ofNat] at h6x
      have halg : ∀ b : 𝓞 K3, Ideal.Quotient.mk Q (algebraMap (𝓞 K3) (𝓞 L27) b) =
          ι (Ideal.Quotient.mk P b) := fun _ ↦ rfl
      rw [halg, halg, halg, hcα] at h6x
      refine ⟨(6 : 𝓞 K3 ⧸ P)⁻¹ * (Ideal.Quotient.mk P b₀ +
          Ideal.Quotient.mk P b₁ * cα + Ideal.Quotient.mk P b₂ * cα ^ 2), ?_⟩
      apply mul_left_cancel₀ h6Qne
      rw [h6x, map_mul, map_inv₀, map_ofNat, ← mul_assoc, mul_inv_cancel₀ h6Qne, one_mul]
      simp [map_add, map_mul, map_pow]
    have hf1 : Q.inertiaDeg (𝓞 K3) = 1 := by
      rw [Ideal.inertiaDeg_eq_of_isMaximal (p := P) (q := Q)]
      have hcard_eq : Fintype.card (𝓞 L27 ⧸ Q) = Fintype.card (𝓞 K3 ⧸ P) :=
        (Fintype.card_congr (Equiv.ofBijective ι ⟨RingHom.injective ι, hι_surj⟩)).symm
      have h2 := Module.card_eq_pow_finrank (K := 𝓞 K3 ⧸ P) (V := 𝓞 L27 ⧸ Q)
      rw [hcard_eq, hcardP] at h2
      have h1 : p ^ 1 = p ^ Module.finrank (𝓞 K3 ⧸ P) (𝓞 L27 ⧸ Q) := by simpa using h2
      exact (Nat.pow_right_injective hp.out.one_lt h1).symm
    have hmul := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn P (𝓞 L27) Gal(L27/K3)
    rw [IsGaloisGroup.card_eq_finrank Gal(L27/K3) K3 L27, finrank_L27,
      Ideal.ramificationIdxIn_eq_ramificationIdx P Q Gal(L27/K3),
      Ideal.inertiaDegIn_eq_inertiaDeg P Q Gal(L27/K3),
      Ideal.ramificationIdx_eq_one_of_isUnramifiedAt, hf1, mul_one, mul_one] at hmul
    exact hmul

/-- A prime `p ≠ 2, 3` is of the form `x² + 27 y²` iff `p` splits in `K₃` and has a prime `P`
above it splitting completely in `L₂₇ ≃ rayClassField modSix`. -/
theorem rep_27_iff_split_and_ray (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    (∃ x y : ℤ, (p : ℤ) = x ^ 2 + 27 * y ^ 2) ↔
      ∃ P : Ideal (𝓞 K3), P.IsPrime ∧ P.LiesOver (Ideal.span {(p : ℤ)}) ∧
        Ideal.absNorm P = p ∧ (P.primesOver (𝓞 L27)).ncard = 3 := by
  have hpZ0 : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hsplit_iff_congr : ∀ (P : Ideal (𝓞 K3)) [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})],
      Ideal.absNorm P = p →
      ((P.primesOver (𝓞 L27)).ncard = 3 ↔
        ∃ π : 𝓞 K3, P = Ideal.span {π} ∧ π - 1 ∈ Ideal.span {(6 : 𝓞 K3)}) := by
    intro P _ _ hNP
    have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hpZ0 P
    have : P.IsMaximal := ‹P.IsPrime›.isMaximal hP0
    have hP_cop6 : P ∈ integralIdealsPrimeTo modSix := by
      rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff]
      refine ⟨hP0, fun v hv hdvd ↦ ?_⟩
      have hvP : v.asIdeal = P :=
        ‹P.IsMaximal›.eq_of_le v.isPrime.ne_top (Ideal.le_of_dvd hdvd) |>.symm
      have h6P : (6 : 𝓞 K3) ∈ P := by
        have hv6 : v.asIdeal ∣ Ideal.span {(6 : 𝓞 K3)} := (Modulus.mem_support_iff modSix v).mp hv
        rw [← hvP]; exact (Ideal.dvd_iff_le.mp hv6) (Ideal.mem_span_singleton_self _)
      have h6n : Ideal.absNorm P ∣ Ideal.absNorm (Ideal.span {(6 : 𝓞 K3)}) :=
        map_dvd Ideal.absNorm (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h6P))
      have hN6 : Ideal.absNorm (Ideal.span {(6 : 𝓞 K3)}) = 36 := by
        rw [Ideal.absNorm_span_singleton, show (6 : 𝓞 K3) = eO3.symm ⟨6, 0⟩ from
          eO3.injective (by rw [eO3_six, AlgEquiv.apply_symm_apply]), norm_eO3_symm]
        norm_num
      rw [hNP, hN6] at h6n
      rcases hp.out.dvd_mul.mp (show p ∣ 6 * 6 from h6n) with h6 | h6 <;>
        rcases hp.out.dvd_mul.mp (show p ∣ 2 * 3 from h6) with h2 | h3
      · exact hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p h2).resolve_left hp.out.ne_one)
      · exact hp3 (((by decide : Nat.Prime 3).eq_one_or_self_of_dvd p h3).resolve_left hp.out.ne_one)
      · exact hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p h2).resolve_left hp.out.ne_one)
      · exact hp3 (((by decide : Nat.Prime 3).eq_one_or_self_of_dvd p h3).resolve_left hp.out.ne_one)
    let I : integralIdealsPrimeTo modSix := ⟨P, hP_cop6⟩
    obtain ⟨eR⟩ := nonempty_algEquiv_L27_rayClassField
    let eRO : 𝓞 L27 ≃ₐ[𝓞 K3] 𝓞 (rayClassField modSix) := RingOfIntegers.mapAlgEquiv eR
    have hcard_eq : (P.primesOver (𝓞 L27)).ncard =
        (P.primesOver (𝓞 (rayClassField modSix))).ncard := by
      have hid1 : (eRO.symm : 𝓞 (rayClassField modSix) →+* 𝓞 L27).comp
          (eRO : 𝓞 L27 →+* 𝓞 (rayClassField modSix)) = RingHom.id _ :=
        RingHom.ext fun x ↦ eRO.symm_apply_apply x
      have hid2 : (eRO : 𝓞 L27 →+* 𝓞 (rayClassField modSix)).comp
          (eRO.symm : 𝓞 (rayClassField modSix) →+* 𝓞 L27) = RingHom.id _ :=
        RingHom.ext fun x ↦ eRO.apply_symm_apply x
      have hbij : Set.BijOn (fun Q : Ideal (𝓞 L27) ↦ Q.map (eRO : 𝓞 L27 →+* 𝓞 (rayClassField modSix)))
          (P.primesOver (𝓞 L27)) (P.primesOver (𝓞 (rayClassField modSix))) := by
        refine ⟨?_, ?_, ?_⟩
        · rintro Q ⟨hQp, hQl⟩
          refine ⟨Ideal.map_isPrime_of_equiv eRO.toRingEquiv, ⟨?_⟩⟩
          rw [hQl.over]
          ext x
          simp only [Ideal.mem_comap]
          rw [show algebraMap (𝓞 K3) (𝓞 (rayClassField modSix)) x =
              eRO (algebraMap (𝓞 K3) (𝓞 L27) x) from (eRO.commutes x).symm,
            Ideal.mem_map_iff_of_surjective (eRO : 𝓞 L27 →+* 𝓞 (rayClassField modSix)) eRO.surjective]
          exact ⟨fun hx ↦ ⟨_, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ (eRO.injective hyx) ▸ hy⟩
        · intro Q₁ _ Q₂ _ hmap
          have h1 := congrArg (Ideal.map (eRO.symm : 𝓞 (rayClassField modSix) →+* 𝓞 L27)) hmap
          simpa [Ideal.map_map, hid1] using h1
        · rintro Q' ⟨hQp', hQl'⟩
          refine ⟨Q'.map (eRO.symm : 𝓞 (rayClassField modSix) →+* 𝓞 L27), ⟨?_, ?_⟩, ?_⟩
          · exact Ideal.map_isPrime_of_equiv eRO.symm.toRingEquiv
          · constructor
            rw [hQl'.over]
            ext x
            simp only [Ideal.mem_comap]
            rw [show algebraMap (𝓞 K3) (𝓞 L27) x =
                eRO.symm (algebraMap (𝓞 K3) (𝓞 (rayClassField modSix)) x) from
                  (eRO.symm.commutes x).symm,
              Ideal.mem_map_iff_of_surjective (eRO.symm : 𝓞 (rayClassField modSix) →+* 𝓞 L27)
                eRO.symm.surjective]
            exact ⟨fun hx ↦ ⟨_, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ (eRO.symm.injective hyx) ▸ hy⟩
          · change (Q'.map (eRO.symm : 𝓞 (rayClassField modSix) →+* 𝓞 L27)).map
              (eRO : 𝓞 L27 →+* 𝓞 (rayClassField modSix)) = Q'
            rw [Ideal.map_map, hid2, Ideal.map_id]
      exact Set.ncard_congr (fun Q _ ↦ Q.map (eRO : 𝓞 L27 →+* 𝓞 (rayClassField modSix)))
        (fun Q hQ ↦ hbij.mapsTo hQ) (fun Q₁ Q₂ h₁ h₂ h ↦ hbij.injOn h₁ h₂ h)
        (fun Q' hQ' ↦ by obtain ⟨Q, hQ, rfl⟩ := hbij.surjOn hQ'; exact ⟨Q, hQ, rfl⟩)
    rw [hcard_eq, ← finrank_rayClassField_modSix,
      ncard_primesOver_eq_finrank_iff_rayClassArtinMap_idealClass_eq_one
        (isAdmissibleModulus_rayClassField modSix) I]
    have hray_iff : rayClassArtinMap modSix (isAdmissibleModulus_rayClassField modSix)
        (idealClass modSix I) = 1 ↔
        TauCeti.NumberFieldArithmetic.integralIdealsAwayHom K3 modSix.support I ∈ ray modSix := by
      rw [← rayClassArtinEquiv_apply, MulEquiv.map_eq_one_iff, idealClass_apply, rayClassMk_eq_one_iff]
    rw [hray_iff, mem_ray_iff]
    constructor
    · rintro ⟨x, hx, hxI⟩
      obtain ⟨α, β, hα, hβ, -, -, hxαβ⟩ :=
        hx.exists_sub_one_mem_and_ne_zero_and_isTotallyPositive_and_algebraMap_eq_mul
      have hPID : IsPrincipalIdealRing (𝓞 K3) := classNumber_eq_one_iff.mp classNumber_K3
      obtain ⟨π₀, hπ₀⟩ := IsPrincipalIdealRing.principal P
      change P = Ideal.span {π₀} at hπ₀
      have hIeq : (P : FractionalIdeal (𝓞 K3)⁰ K3) =
          FractionalIdeal.spanSingleton (𝓞 K3)⁰ (x : K3) := by
        have h1 := congrArg Units.val hxI
        rw [coe_toPrincipalIdeal] at h1
        have h2 := TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom (K := K3) modSix.support I
        exact h2.symm.trans h1.symm
      have hspan_eq : Ideal.span {π₀ * β} = Ideal.span {α} := by
        have hfrac : ((Ideal.span {π₀ * β} : Ideal (𝓞 K3)) : FractionalIdeal (𝓞 K3)⁰ K3) =
            ((Ideal.span {α} : Ideal (𝓞 K3)) : FractionalIdeal (𝓞 K3)⁰ K3) := by
          rw [← Ideal.span_singleton_mul_span_singleton,
            FractionalIdeal.coeIdeal_mul (P := K3), ← hπ₀, hIeq,
            FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_span_singleton,
            ← map_mul (FractionalIdeal.spanSingleton (𝓞 K3)⁰), mul_comm (x : K3), ← hxαβ]
        exact FractionalIdeal.coeIdeal_injective (K := K3) hfrac
      obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan_eq
      refine ⟨(u : 𝓞 K3) * π₀, ?_, ?_⟩
      · rw [hπ₀, mul_comm, Ideal.span_singleton_mul_right_unit u.isUnit]
      · have hmul : ((u : 𝓞 K3) * π₀) * β = α := by
          calc ((u : 𝓞 K3) * π₀) * β = (π₀ * β) * (u : 𝓞 K3) := by ring
            _ = α := hu
        have hdiff : ((u : 𝓞 K3) * π₀ - 1) = (α - 1) - ((u : 𝓞 K3) * π₀) * (β - 1) := by
          linear_combination hmul
        rw [hdiff]
        exact Ideal.sub_mem _ hα (Ideal.mul_mem_left _ _ hβ)
    · rintro ⟨π, hPπ, hπ1⟩
      have hπ0 : π ≠ 0 := by rintro rfl; exact hP0 (by simpa using hPπ)
      have hπK : algebraMap (𝓞 K3) K3 π ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K3) K3)).mpr hπ0
      refine ⟨Units.mk0 _ hπK, ?_, ?_⟩
      · refine isCongrOne_iff_mem_congruenceSubgroup_and_pos.mpr
          ⟨(Ideal.mem_congruenceSubgroup_iff_sub_one_mem rfl).mpr hπ1, fun w hw ↦
            (Finset.notMem_empty w hw).elim⟩
      · apply Units.ext
        rw [coe_toPrincipalIdeal, Units.val_mk0,
          TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom modSix.support I,
          show (I : Ideal (𝓞 K3)) = Ideal.span {π} from hPπ,
          FractionalIdeal.coeIdeal_span_singleton]
  constructor
  · rintro ⟨x, y, hxy⟩
    let γ : 𝓞 K3 := eO3.symm ⟨x - 3 * y, 6 * y⟩
    have hNγ : Algebra.norm ℤ γ = (p : ℤ) := by
      rw [norm_eO3_symm, hxy]; ring
    have habsγ : Ideal.absNorm (Ideal.span {γ}) = p := by
      rw [Ideal.absNorm_span_singleton, hNγ, Int.natAbs_natCast]
    have hPprime : (Ideal.span {γ}).IsPrime :=
      Ideal.isPrime_of_irreducible_absNorm (habsγ ▸ hp.out.prime.irreducible)
    have hPlies : (Ideal.span {γ}).LiesOver (Ideal.span {(p : ℤ)}) := by
      constructor
      have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp.out).irreducible
      refine hmax.eq_of_le (Ideal.IsPrime.under ℤ (Ideal.span {γ})).ne_top ?_
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, eq_intCast, Int.cast_natCast]
      let γbar : 𝓞 K3 := eO3.symm ⟨x + 3 * y, -6 * y⟩
      have hmul : γ * γbar = (p : 𝓞 K3) := by
        apply eO3.injective
        rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, map_natCast]
        ext
        · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_natCast]
          linear_combination -hxy
        · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_natCast]; ring
      rw [← hmul]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    have hx3y_odd : ¬ (2 : ℤ) ∣ (x - 3 * y) := by
      intro ⟨k, hk⟩
      have h2p : (2 : ℤ) ∣ (p : ℤ) := by
        refine ⟨2 * k ^ 2 + 6 * k * y + 18 * y ^ 2, ?_⟩
        rw [hxy]; linear_combination (x + 3 * y + 2 * k) * hk
      have h2pN : 2 ∣ p := Int.natCast_dvd_natCast.mp h2p
      exact hp2 ((hp.out.eq_one_or_self_of_dvd 2 h2pN).resolve_left (by decide)).symm
    have hx3y_not3 : ¬ (3 : ℤ) ∣ (x - 3 * y) := by
      intro ⟨k, hk⟩
      have h3p : (3 : ℤ) ∣ (p : ℤ) := by
        refine ⟨3 * (k + y) ^ 2 + 9 * y ^ 2, ?_⟩
        rw [hxy]; linear_combination (x + 3 * k + 3 * y) * hk
      have h3pN : 3 ∣ p := Int.natCast_dvd_natCast.mp h3p
      exact hp3 ((hp.out.eq_one_or_self_of_dvd 3 h3pN).resolve_left (by decide)).symm
    have hmod6 : (6 : ℤ) ∣ (x - 3 * y - 1) ∨ (6 : ℤ) ∣ (-(x - 3 * y) - 1) := by
      have h2 : (x - 3 * y) % 2 = 1 := by
        rcases Int.emod_two_eq_zero_or_one (x - 3 * y) with h | h
        · exfalso; exact hx3y_odd (Int.dvd_of_emod_eq_zero h)
        · exact h
      have h3 : (x - 3 * y) % 3 = 1 ∨ (x - 3 * y) % 3 = 2 := by
        have hne : (x - 3 * y) % 3 ≠ 0 := fun h ↦ hx3y_not3 (Int.dvd_of_emod_eq_zero h)
        omega
      rcases h3 with h3 | h3
      · left; exact Int.dvd_of_emod_eq_zero (by omega)
      · right; exact Int.dvd_of_emod_eq_zero (by omega)
    refine ⟨Ideal.span {γ}, hPprime, hPlies, habsγ, (hsplit_iff_congr (Ideal.span {γ}) habsγ).mpr ?_⟩
    rcases hmod6 with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨γ, rfl, Ideal.mem_span_singleton.mpr ⟨eO3.symm ⟨k, y⟩, ?_⟩⟩
      apply eO3.injective
      rw [map_sub, map_one, map_mul, eO3_six, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
      ext
      · simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_one, QuadraticAlgebra.re_mul]; linarith
      · simp only [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_one, QuadraticAlgebra.im_mul]; ring
    · refine ⟨-γ, by rw [Ideal.span_singleton_neg], Ideal.mem_span_singleton.mpr ⟨eO3.symm ⟨k, -y⟩, ?_⟩⟩
      apply eO3.injective
      rw [map_sub, map_neg, map_one, map_mul, eO3_six, AlgEquiv.apply_symm_apply,
        AlgEquiv.apply_symm_apply]
      ext
      · simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_neg, QuadraticAlgebra.re_one,
          QuadraticAlgebra.re_mul]; linarith
      · simp only [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_neg, QuadraticAlgebra.im_one,
          QuadraticAlgebra.im_mul]; ring
  · rintro ⟨P, hPp, hPl, hNP, hsplit⟩
    obtain ⟨π, hPπ, hπ1⟩ := (hsplit_iff_congr P hNP).mp hsplit
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hπ1
    have hq' := congrArg eO3 hq
    rw [map_sub, map_one, map_mul, eO3_six] at hq'
    set a := (eO3 π).re
    set b := (eO3 π).im
    have hb : b = 6 * (eO3 q).im := by
      have := congrArg QuadraticAlgebra.im hq'
      simp only [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_one, QuadraticAlgebra.im_mul] at this
      linarith
    set y : ℤ := (eO3 q).im
    set x : ℤ := a + 3 * y
    refine ⟨x, y, ?_⟩
    have hNπ : Algebra.norm ℤ π = x ^ 2 + 27 * y ^ 2 := by
      rw [norm_eO3_apply]
      change a ^ 2 + a * b + b ^ 2 = x ^ 2 + 27 * y ^ 2
      rw [hb]
      simp only [x]
      ring
    have habs : (Algebra.norm ℤ π).natAbs = p := by
      rw [← Ideal.absNorm_span_singleton, ← hPπ, hNP]
    have hnn : 0 ≤ x ^ 2 + 27 * y ^ 2 := by positivity
    rw [← habs, hNπ, Int.natCast_natAbs, abs_of_nonneg hnn]

theorem twentySeven_aux (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    (∃ x y : ℤ, (p : ℤ) = x ^ 2 + 27 * y ^ 2) ↔
      p % 3 = 1 ∧ ∃ a : ZMod p, a ^ 3 = 2 := by
  rw [rep_27_iff_split_and_ray p hp2 hp3]
  constructor
  · rintro ⟨P, hPp, hPl, hNP, hsplit⟩
    have h2 : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K3)).ncard = 2 := by
      have hne1 : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K3)).ncard ≠ 1 := by
        intro h1
        have hsum := Ideal.sum_ramification_inertia_eq_finrank (R := ℤ) (S := 𝓞 K3) (Ideal.span {(p : ℤ)})
        have hPmem : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K3) := ⟨hPp, hPl⟩
        have hcard : Fintype.card ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K3)) = 1 := by
          rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        have : Subsingleton ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K3)) :=
          Fintype.card_le_one_iff_subsingleton.mp hcard.le
        rw [Fintype.sum_subsingleton _ ⟨P, hPmem⟩, RingOfIntegers.rank, finrank_K3] at hsum
        have hpZ0 : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
          rw [ne_eq, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hp.out.ne_zero
        have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hpZ0 P
        have : P.IsMaximal := hPp.isMaximal hP0
        have : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal :=
          PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp.out).irreducible
        have hf1 : P.inertiaDeg ℤ = 1 := by
          have : Finite (𝓞 K3 ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hP0
          have : Finite (ℤ ⧸ Ideal.span {(p : ℤ)}) := Ring.HasFiniteQuotients.finiteQuotient hpZ0
          let _ : Fintype (𝓞 K3 ⧸ P) := Fintype.ofFinite _
          let _ : Fintype (ℤ ⧸ Ideal.span {(p : ℤ)}) := Fintype.ofFinite _
          have hZ : Fintype.card (ℤ ⧸ Ideal.span {(p : ℤ)}) = p := by
            rw [← Nat.card_eq_fintype_card, Int.card_ideal_quot]
          have hPcard : Fintype.card (𝓞 K3 ⧸ P) = p := by
            rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hNP]
          have hpow := Module.card_eq_pow_finrank (K := ℤ ⧸ Ideal.span {(p : ℤ)}) (V := 𝓞 K3 ⧸ P)
          rw [hPcard, hZ, ← Ideal.inertiaDeg_eq_of_isMaximal (p := Ideal.span {(p : ℤ)}) (q := P)]
            at hpow
          exact (Nat.pow_right_injective hp.out.one_lt (by simpa using hpow)).symm
        have he1 : P.ramificationIdx ℤ = 1 := by
          have hnot_ram : p ∉ ramifiedPrimes K3 := by
            rw [mem_ramifiedPrimes_iff_dvd_discr hp.out, discr_K3]
            intro h
            have h' : p ∣ 3 := by simpa using Int.natAbs_dvd_natAbs.mpr h
            exact hp3 (((by decide : Nat.Prime 3).eq_one_or_self_of_dvd p h').resolve_left hp.out.ne_one)
          have hurIn : Algebra.IsUnramifiedIn (𝓞 K3) (Ideal.span {(p : ℤ)}) := by
            by_contra h
            exact hnot_ram (mem_ramifiedPrimes_iff.mpr ⟨hp.out, h⟩)
          have : Algebra.IsUnramifiedAt ℤ P := hurIn P hPp hPl
          exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
        rw [he1, hf1] at hsum
        omega
      rcases NumberField.ncard_primesOver_eq_one_or_eq_two finrank_K3 p with h1 | h2
      · exact absurd h1 hne1
      · exact h2
    exact ⟨(ncard_primesOver_K3_iff p hp2 hp3).mp h2,
      (primesOver_L27_iff_exists_cube p hp2 hp3 P hNP).mp hsplit⟩
  · rintro ⟨hp1, ha⟩
    have hleg : legendreSym p (-3) = 1 := by
      have h2 := (ncard_primesOver_K3_iff p hp2 hp3).mpr hp1
      have hcop : ¬ (p : ℤ) ∣ (-3 : ℤ) := by
        intro h
        have h' : p ∣ 3 := by simpa using Int.natAbs_dvd_natAbs.mpr h
        exact hp3 (((by decide : Nat.Prime 3).eq_one_or_self_of_dvd p h').resolve_left hp.out.ne_one)
      have hq := NumberField.ncard_primesOver_quadratic_iff (K := K3)
        QuadraticAlgebra.minpoly_integralSqrt_omega QuadraticAlgebra.adjoin_integralSqrt_omega
        hp2 hcop
      rw [finrank_K3] at hq
      exact hq.mp h2
    obtain ⟨P, hPp, hPl, hNP⟩ := NumberField.exists_isPrime_and_absNorm_eq_of_legendreSym_eq_one
      QuadraticAlgebra.minpoly_integralSqrt_omega QuadraticAlgebra.adjoin_integralSqrt_omega
      hp2 hleg
    exact ⟨P, hPp, hPl, hNP, (primesOver_L27_iff_exists_cube p hp2 hp3 P hNP).mpr ha⟩

end Aux.ch8_x59_27

/-- **`X59`** (cubic criterion for `p = x² + 27 y²`) — Marcus, Exercises 8.22–8.23 (p. 174).
For every prime `p ≠ 2, 3`, `p = x² + 27 y²` for some integers `x, y` if and only if
`p ≡ 1 (mod 3)` and `2` is a cube modulo `p`. -/
theorem X59.twentySeven (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    (∃ x y : ℤ, (p : ℤ) = x ^ 2 + 27 * y ^ 2) ↔
      p % 3 = 1 ∧ ∃ a : ZMod p, a ^ 3 = 2 :=
  Aux.ch8_x59_27.twentySeven_aux p hp2 hp3

end Marcus
