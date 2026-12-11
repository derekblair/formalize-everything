import Mathlib
import TauCeti.NumberTheory.Multiquadratic.Cyclotomic.QuadraticCharacter
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.OfSquarefree

/-!
# Marcus, Chapter 7: characters, Dirichlet characters and their invariants

Correspondence theorems for the definitions of Chapter 7 that concern characters:

* `Marcus.C7.D2`: characters of a finite abelian group and the dual group `Ĝ = G →* ℂˣ`;
* `Marcus.C7.D3`: Dirichlet characters mod `m` (characters of `(ℤ/m)ˣ` extended by zero) and
  the conductor `f_χ`;
* `Marcus.C7.D4`: the character group `X_K` of a subfield `K` of `ℚ(ζ_m)`;
* `Marcus.C7.D5`: the Dirichlet `L`-series and its Euler product;
* `Marcus.C7.D6`: the Gauss sum `τ(χ) = ∑_{x=1}^{f} χ(x) ω^x`;
* `Marcus.C7.D7`: even and odd characters;
* `Marcus.C7.D8`: the quadratic character `χ_d` of `ℚ(√m)`;
* `Marcus.C7.D9`: cyclotomic units of `ℚ(ζ_n)` (definition only).

The group `X_K` is defined here as `Marcus.Aux.ch7.charGroupX`, for later use in the unit.
-/

open Complex
open scoped Real ComplexConjugate

namespace Marcus

/-- **`C7.D2`** — Marcus, Chapter 7, characters of a finite abelian group (p. 134).
A character of `G` is a homomorphism `G →* ℂˣ`; the characters form the group `Ĝ` under pointwise
multiplication with the trivial character as identity. Character values have absolute value
`1`, and the inverse character is the complex conjugate. -/
theorem C7.D2 {G : Type*} [CommGroup G] [Finite G] (χ ψ : G →* ℂˣ) (g : G) :
    (((χ * ψ) g : ℂˣ) : ℂ) = χ g * ψ g ∧ (((1 : G →* ℂˣ) g : ℂˣ) : ℂ) = 1 ∧
      ‖(χ g : ℂ)‖ = 1 ∧ ((χ⁻¹ g : ℂˣ) : ℂ) = conj (χ g : ℂ) := by
  have hpow : (χ g : ℂ) ^ Nat.card G = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
  have hnorm : ‖(χ g : ℂ)‖ = 1 := norm_eq_one_of_pow_eq_one hpow Nat.card_pos.ne'
  refine ⟨rfl, rfl, hnorm, ?_⟩
  rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, Complex.inv_def,
    Complex.normSq_eq_norm_sq, hnorm]
  simp

/-- **`C7.D3`** — Marcus, Chapter 7, Dirichlet characters mod `m` and the conductor (p. 135).
A Dirichlet character mod `m` (Mathlib: `DirichletCharacter ℂ m`) vanishes at integers not prime
to `m` and on integers prime to `m` is a character of `(ℤ/m)ˣ`; this correspondence with the
characters of `(ℤ/m)ˣ` is bijective. For `d ∣ m`, `χ` is defined mod `d` (Mathlib:
`FactorsThrough`) iff `χ a = χ b` whenever `a ≡ b mod d` with `a, b` prime to `m`; the conductor
`f_χ` is the least such `d`, and it divides `m`. -/
theorem C7.D3 {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) :
    (∀ k : ℤ, ¬ IsCoprime k m → χ k = 0) ∧
    (∀ (k : ℤ) (hk : IsCoprime k m), χ k = (χ.toUnitHom (ZMod.unitOfIsCoprime k hk) : ℂ)) ∧
    Function.Bijective (fun ψ : DirichletCharacter ℂ m ↦ ψ.toUnitHom) ∧
    (∀ d : ℕ, d ∣ m → (χ.FactorsThrough d ↔
      ∀ a b : ℤ, IsCoprime a m → IsCoprime b m → a ≡ b [ZMOD d] → χ a = χ b)) ∧
    IsLeast {d : ℕ | χ.FactorsThrough d} χ.conductor ∧ χ.conductor ∣ m := by
  refine ⟨fun k hk ↦ MulChar.map_nonunit χ
      ((ZMod.isUnit_intCast_iff_isCoprime k m).not.mpr fun h ↦ hk h.symm),
    fun k hk ↦ by rw [MulChar.coe_toUnitHom, ZMod.coe_unitOfIsCoprime],
    MulChar.equivToUnitHom.bijective, fun d hd ↦ ?_,
    ⟨χ.factorsThrough_conductor, fun d hd ↦ Nat.sInf_le hd⟩, χ.conductor_dvd_level⟩
  constructor
  · rintro ⟨hd', χ₀, hχ₀⟩ a b ha hb hab
    rw [hχ₀, DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₀ hd' ha,
      DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₀ hd' hb,
      (ZMod.intCast_eq_intCast_iff a b d).mpr hab]
  · intro h
    have : NeZero d := ⟨fun h0 ↦ NeZero.ne m (Nat.eq_zero_of_zero_dvd (h0 ▸ hd))⟩
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap (χ := χ) hd]
    intro u hu
    rw [MonoidHom.mem_ker] at hu ⊢
    have hcop : IsCoprime (((u : ZMod m).val : ℕ) : ℤ) (m : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (ZMod.val_coe_unit_coprime u)
    have hcong : (((u : ZMod m).val : ℕ) : ℤ) ≡ 1 [ZMOD d] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      have h1 := congrArg (fun v : (ZMod d)ˣ ↦ (v : ZMod d)) hu
      simp only [ZMod.unitsMap_val, Units.val_one, ZMod.cast_eq_val] at h1
      push_cast
      exact h1
    have h2 := h _ 1 hcop isCoprime_one_left hcong
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_one, map_one] at h2
    ext
    rw [MulChar.coe_toUnitHom, h2, Units.val_one]

namespace Aux.ch7

/-- `CyclotomicField m ℚ` is an `m`-th cyclotomic extension of `ℚ` (local instance). -/
local instance isCyclotomicExtension_rat (m : ℕ) [NeZero m] :
    IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
  CyclotomicField.isCyclotomicExtension m ℚ

variable (m : ℕ) [NeZero m]

/-- Marcus's identification `Gal(ℚ(ζ_m)/ℚ) ≃ (ℤ/m)ˣ`, `σ_a ↦ a` where `σ_a ζ = ζ^a`. -/
noncomputable def galEquivUnits : (CyclotomicField m ℚ ≃ₐ[ℚ] CyclotomicField m ℚ) ≃* (ZMod m)ˣ :=
  IsCyclotomicExtension.autEquivPow (CyclotomicField m ℚ)
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m))

/-- The subgroup `H ≤ (ℤ/m)ˣ` corresponding to `Gal(ℚ(ζ_m)/K)`. -/
noncomputable def unitsSubgroup (K : IntermediateField ℚ (CyclotomicField m ℚ)) :
    Subgroup (ZMod m)ˣ :=
  K.fixingSubgroup.map (galEquivUnits m).toMonoidHom

/-- Marcus's character group `X_K`: the Dirichlet characters mod `m` that are trivial on `H`. -/
def charGroupX (K : IntermediateField ℚ (CyclotomicField m ℚ)) :
    Set (DirichletCharacter ℂ m) :=
  {χ | ∀ u ∈ unitsSubgroup m K, χ u = 1}

theorem galEquivUnits_apply_of_pow_eq_one (σ : CyclotomicField m ℚ ≃ₐ[ℚ] CyclotomicField m ℚ)
    {x : CyclotomicField m ℚ} (hx : x ^ m = 1) :
    σ x = x ^ (galEquivUnits m σ : ZMod m).val :=
  IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one _ _ σ hx

theorem mem_charGroupX_iff (K : IntermediateField ℚ (CyclotomicField m ℚ))
    (χ : DirichletCharacter ℂ m) :
    χ ∈ charGroupX m K ↔ ∀ σ ∈ K.fixingSubgroup, χ (galEquivUnits m σ : ZMod m) = 1 := by
  simp only [charGroupX, unitsSubgroup, Set.mem_ofPred_eq, Subgroup.mem_map,
    MulEquiv.coe_toMonoidHom, forall_exists_index, and_imp]
  exact ⟨fun h σ hσ ↦ h _ σ hσ rfl, fun h u σ hσ hu ↦ hu ▸ h σ hσ⟩

open scoped IsMulCommutative in
/-- The bijection between `X_K` and the characters of `Gal(K/ℚ)`, compatible with restriction, and
the count `|X_K| = [K : ℚ]`. -/
theorem charGroupX_equiv (K : IntermediateField ℚ (CyclotomicField m ℚ)) :
    (∃ e : charGroupX m K ≃ ((K ≃ₐ[ℚ] K) →* ℂˣ),
      ∀ (χ : charGroupX m K) (σ : CyclotomicField m ℚ ≃ₐ[ℚ] CyclotomicField m ℚ)
        (τ : K ≃ₐ[ℚ] K), (∀ x : K, ((τ x : K) : CyclotomicField m ℚ) = σ x) →
        ((e χ τ : ℂˣ) : ℂ) = (χ : DirichletCharacter ℂ m) (galEquivUnits m σ : ZMod m)) ∧
    Nat.card (charGroupX m K) = Module.finrank ℚ K := by
  classical
  have : IsAbelianGalois ℚ (CyclotomicField m ℚ) :=
    IsCyclotomicExtension.isAbelianGalois {m} ℚ _
  set L := CyclotomicField m ℚ
  set E := galEquivUnits m
  let res : (L ≃ₐ[ℚ] L) →* (K ≃ₐ[ℚ] K) := AlgEquiv.restrictNormalHom K
  have hres : Function.Surjective res := AlgEquiv.restrictNormalHom_surjective L
  have hker : res.ker = K.fixingSubgroup := IntermediateField.restrictNormalHom_ker K
  let f : charGroupX m K ≃ {g : (L ≃ₐ[ℚ] L) →* ℂˣ // res.ker ≤ g.ker} :=
    { toFun := fun χ ↦ ⟨χ.1.toUnitHom.comp E.toMonoidHom, fun σ hσ ↦ by
        rw [hker] at hσ
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
        ext
        rw [MulChar.coe_toUnitHom, Units.val_one]
        exact (mem_charGroupX_iff m K χ.1).mp χ.2 σ hσ⟩
      invFun := fun g ↦ ⟨MulChar.ofUnitHom (g.1.comp E.symm.toMonoidHom), by
        rw [mem_charGroupX_iff]
        intro σ hσ
        rw [MulChar.ofUnitHom_coe, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
          MulEquiv.symm_apply_apply]
        have : σ ∈ g.1.ker := g.2 (hker ▸ hσ)
        rw [MonoidHom.mem_ker] at this
        rw [this, Units.val_one]⟩
      left_inv := fun χ ↦ by
        ext u
        simp
      right_inv := fun g ↦ by
        ext σ
        simp }
  let e := f.trans (res.liftOfSurjective hres)
  have hcard : Nat.card (charGroupX m K) = Module.finrank ℚ K := by
    have : NeZero (Monoid.exponent (K ≃ₐ[ℚ] K)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
    rw [Nat.card_congr e, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity,
      IsGalois.card_aut_eq_finrank]
  refine ⟨⟨e, fun χ σ τ hτ ↦ ?_⟩, hcard⟩
  have hτσ : τ = res σ := by
    ext x
    rw [hτ x]
    exact (AlgEquiv.restrictNormal_commutes σ K x).symm
  rw [hτσ]
  change ((res.liftOfSurjective hres (f χ) (res σ) : ℂˣ) : ℂ) = _
  rw [MonoidHom.liftOfRightInverse_comp_apply]
  simp [f]

end Aux.ch7

open Aux.ch7

/-- **`C7.D4`** — Marcus, Chapter 7, the character group `X_K` (p. 136).
For `K ⊆ ℚ(ζ_m)`: `Gal(ℚ(ζ_m)/ℚ) ≃ (ℤ/m)ˣ` via `σ_a(x) = x^a` on `m`-th roots of unity; with `H`
the image of `Gal(ℚ(ζ_m)/K)`, `X_K` is the set of Dirichlet characters mod `m` trivial on `H`.
It corresponds bijectively to the characters of `Gal(K/ℚ)` (`ψ(σ|_K) = χ(a_σ)`), and
`|X_K| = [K : ℚ]`. -/
theorem C7.D4 (m : ℕ) [NeZero m] (K : IntermediateField ℚ (CyclotomicField m ℚ)) :
    (∀ (σ : CyclotomicField m ℚ ≃ₐ[ℚ] CyclotomicField m ℚ) (x : CyclotomicField m ℚ),
      x ^ m = 1 → σ x = x ^ (galEquivUnits m σ : ZMod m).val) ∧
    (∀ χ : DirichletCharacter ℂ m,
      χ ∈ charGroupX m K ↔ ∀ u ∈ unitsSubgroup m K, χ (u : ZMod m) = 1) ∧
    (∀ u : (ZMod m)ˣ, u ∈ unitsSubgroup m K ↔
      ∃ σ : CyclotomicField m ℚ ≃ₐ[ℚ] CyclotomicField m ℚ,
        (∀ x ∈ K, σ x = x) ∧ galEquivUnits m σ = u) ∧
    (∃ e : charGroupX m K ≃ ((K ≃ₐ[ℚ] K) →* ℂˣ),
      ∀ (χ : charGroupX m K) (σ : CyclotomicField m ℚ ≃ₐ[ℚ] CyclotomicField m ℚ)
        (τ : K ≃ₐ[ℚ] K), (∀ x : K, ((τ x : K) : CyclotomicField m ℚ) = σ x) →
        ((e χ τ : ℂˣ) : ℂ) = (χ : DirichletCharacter ℂ m) (galEquivUnits m σ : ZMod m)) ∧
    Nat.card (charGroupX m K) = Module.finrank ℚ K := by
  refine ⟨fun σ x hx ↦ galEquivUnits_apply_of_pow_eq_one m σ hx, fun χ ↦ Iff.rfl,
    fun u ↦ ?_, (charGroupX_equiv m K).1, (charGroupX_equiv m K).2⟩
  simp only [unitsSubgroup, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
    IntermediateField.mem_fixingSubgroup_iff]

/-- **`C7.D5`** — Marcus, Chapter 7, the Dirichlet `L`-series (p. 136).
For `Re s > 1`, Mathlib's `L`-function of a Dirichlet character `χ` mod `N` is the sum
`∑_{n ≥ 1} χ(n) n^{-s}` and the Euler product `∏_{p ∤ N} (1 - χ(p) p^{-s})⁻¹` (for primitive `χ`,
`N` is the conductor `f`). -/
theorem C7.D5 {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ χ ((n + 1 : ℕ) : ZMod N) * ((n + 1 : ℕ) : ℂ) ^ (-s))
        (DirichletCharacter.LFunction χ s) ∧
      HasProd (fun p : {p : Nat.Primes // ¬ (p : ℕ) ∣ N} ↦
        (1 - χ ((p : ℕ) : ZMod N) * ((p : ℕ) : ℂ) ^ (-s))⁻¹)
        (DirichletCharacter.LFunction χ s) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  constructor
  · have hL := (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs).LSeriesHasSum
    have h2 := (hasSum_nat_add_iff' 1).mpr hL
    simp only [Finset.range_one, Finset.sum_singleton, LSeries.term_zero, sub_zero] at h2
    convert h2 using 1
    funext n
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), Complex.cpow_neg, div_eq_mul_inv]
  · have hprod := DirichletCharacter.LSeries_eulerProduct_hasProd χ hs
    have hsupp : Function.mulSupport (fun p : Nat.Primes ↦
        (1 - χ ((p : ℕ) : ZMod N) * ((p : ℕ) : ℂ) ^ (-s))⁻¹) ⊆
        {p : Nat.Primes | ¬ (p : ℕ) ∣ N} := by
      intro p hp
      simp only [Function.mem_mulSupport] at hp
      simp only [Set.mem_ofPred_eq]
      intro hdvd
      apply hp
      have hnu : ¬ IsUnit ((p : ℕ) : ZMod N) := by
        rw [ZMod.isUnit_iff_coprime]
        exact fun hcop ↦ p.2.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcop hdvd)
      rw [MulChar.map_nonunit χ hnu, zero_mul, sub_zero, inv_one]
    exact (hasProd_subtype_iff_of_mulSupport_subset hsupp).mpr hprod

namespace Aux.ch7

theorem stdAddChar_natCast {f : ℕ} [NeZero f] (x : ℕ) :
    (ZMod.stdAddChar (x : ZMod f) : ℂ) = Complex.exp (2 * π * I / f) ^ x := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast, ← Complex.exp_nat_mul]
  congr 1
  ring

end Aux.ch7

/-- **`C7.D6`** — Marcus, Chapter 7, the Gauss sum (p. 142).
For a Dirichlet character `χ` mod `f`, Mathlib's `gaussSum χ ZMod.stdAddChar` equals
`∑_{x=1}^{f} χ(x) ω^x` with `ω = e^{2πi/f}`. -/
theorem C7.D6 {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f) :
    gaussSum χ ZMod.stdAddChar =
      ∑ x ∈ Finset.Icc 1 f, χ (x : ZMod f) * Complex.exp (2 * π * I / f) ^ x := by
  classical
  have hf : 0 < f := NeZero.pos f
  rw [gaussSum]
  symm
  refine Finset.sum_bij' (fun x _ ↦ (x : ZMod f))
    (fun a _ ↦ if a = 0 then f else a.val) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_ ?_
  · intro a _
    rw [Finset.mem_Icc]
    split_ifs with ha
    · exact ⟨hf, le_rfl⟩
    · exact ⟨Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero a).mpr ha), (ZMod.val_lt a).le⟩
  · intro x hx
    rw [Finset.mem_Icc] at hx
    split_ifs with h0
    · rw [ZMod.natCast_eq_zero_iff] at h0
      exact le_antisymm (Nat.le_of_dvd (by omega) h0) hx.2
    · have hlt : x < f := lt_of_le_of_ne hx.2 fun h ↦ h0 (by rw [h, ZMod.natCast_self])
      exact ZMod.val_cast_of_lt hlt
  · intro a _
    split_ifs with ha
    · rw [ha, ZMod.natCast_self]
    · exact ZMod.natCast_zmod_val a
  · intro x _
    rw [Aux.ch7.stdAddChar_natCast]

/-- **`C7.D7`** — Marcus, Chapter 7, even and odd characters (p. 144).
Mathlib's `Even`/`Odd` for a Dirichlet character mean `χ(-1) = 1`/`χ(-1) = -1`, and every
complex Dirichlet character is one of the two. -/
theorem C7.D7 {m : ℕ} (χ : DirichletCharacter ℂ m) :
    (χ.Even ↔ χ (-1) = 1) ∧ (χ.Odd ↔ χ (-1) = -1) ∧ (χ (-1) = 1 ∨ χ (-1) = -1) :=
  ⟨Iff.rfl, Iff.rfl, χ.even_or_odd⟩

open TauCeti.Multiquadratic in
/-- **`C7.D8`** (the field) — Marcus, Chapter 7, the quadratic character (p. 148).
For squarefree `m`, a square root of `m` lies in `ℚ(ζ_N)`, where `N = |d|` and
`d = fundamentalDiscriminant m` (`m` or `4m`), so `K = ℚ(√m) ⊆ ℚ(ζ_N)`. -/
theorem C7.D8.a {m : ℤ} (hm : Squarefree m) :
    ∃ y : CyclotomicField (fundamentalDiscriminant m).natAbs ℚ, y ^ 2 = m := by
  have hD := isFundamentalDiscr_fundamentalDiscriminant hm
  obtain ⟨c, hc, hcd⟩ := exists_sq_mul_eq_fundamentalDiscriminant m
  have hc0 : (c : CyclotomicField (fundamentalDiscriminant m).natAbs ℚ) ≠ 0 := by
    rcases hc with rfl | rfl <;> norm_num
  refine ⟨fundamentalDiscriminantGaussSum _ hD / c, ?_⟩
  have h2 : ((fundamentalDiscriminant m : ℤ) : CyclotomicField (fundamentalDiscriminant m).natAbs ℚ) =
      (c : CyclotomicField (fundamentalDiscriminant m).natAbs ℚ) ^ 2 * m := by
    exact_mod_cast hcd.symm
  rw [div_pow, fundamentalDiscriminantGaussSum_sq, h2]
  exact mul_div_cancel_left₀ _ (pow_ne_zero 2 hc0)

open TauCeti.Multiquadratic IntermediateField in
/-- **`C7.D8`** — Marcus, Chapter 7, the quadratic character `χ_d` (p. 148).
Let `m ≠ 1` be squarefree, `d = fundamentalDiscriminant m`, and `K = ℚ(√m) ⊆ ℚ(ζ_{|d|})`. Then
`X_K = {1, χ_d}` where `χ_d` is TauCeti's character of `d`; it is nontrivial and primitive, and
its conductor is `|disc K|`. -/
theorem C7.D8.b {m : ℤ} (hm : Squarefree m) (hm1 : m ≠ 1)
    [NeZero (fundamentalDiscriminant m).natAbs]
    {y : CyclotomicField (fundamentalDiscriminant m).natAbs ℚ} (hy : y ^ 2 = m) :
    charGroupX _ ℚ⟮y⟯ =
        {1, fundamentalDiscriminantCharCast ℂ _ (isFundamentalDiscr_fundamentalDiscriminant hm)} ∧
      fundamentalDiscriminantCharCast ℂ _ (isFundamentalDiscr_fundamentalDiscriminant hm) ≠ 1 ∧
      (fundamentalDiscriminantCharCast ℂ _
        (isFundamentalDiscr_fundamentalDiscriminant hm)).IsPrimitive ∧
      (fundamentalDiscriminantCharCast ℂ _
        (isFundamentalDiscr_fundamentalDiscriminant hm)).conductor =
        (NumberField.discr ℚ⟮y⟯).natAbs := by
  have hD : (fundamentalDiscriminant m).IsFundamentalDiscr :=
    isFundamentalDiscr_fundamentalDiscriminant hm
  have : IsCyclotomicExtension {(fundamentalDiscriminant m).natAbs} ℚ
      (CyclotomicField (fundamentalDiscriminant m).natAbs ℚ) :=
    CyclotomicField.isCyclotomicExtension _ ℚ
  have : IsGalois ℚ (CyclotomicField (fundamentalDiscriminant m).natAbs ℚ) :=
    IsCyclotomicExtension.isGalois {(fundamentalDiscriminant m).natAbs} ℚ _
  obtain ⟨c, hc, hcd⟩ := exists_sq_mul_eq_fundamentalDiscriminant m
  have hD1 : fundamentalDiscriminant m ≠ 1 := by
    intro h
    rw [h] at hcd
    rcases hc with rfl | rfl
    · exact hm1 (by linarith)
    · omega
  have hχ1 : fundamentalDiscriminantCharCast ℂ _ hD ≠ 1 :=
    (fundamentalDiscriminantCharCast_eq_one_iff hD).not.mpr hD1
  have hnsq : ¬ IsSquare ((m : ℤ) : ℚ) := not_isSquare_intCast_of_squarefree_of_ne_one hm hm1
  have hy' : y ^ 2 = algebraMap ℤ (CyclotomicField (fundamentalDiscriminant m).natAbs ℚ) m := by
    rw [hy, eq_intCast]
  have hdisc := discr_adjoin_singleton_eq_fundamentalDiscriminant hm hy' hnsq
  refine ⟨?_, hχ1, isPrimitive_fundamentalDiscriminantCharCast hD, ?_⟩
  swap
  · rw [conductor_fundamentalDiscriminantCharCast]
    exact (congrArg Int.natAbs hdisc).symm
  have hc0 : (c : CyclotomicField (fundamentalDiscriminant m).natAbs ℚ) ≠ 0 := by
    rcases hc with rfl | rfl <;> norm_num
  have hx : ((c : CyclotomicField (fundamentalDiscriminant m).natAbs ℚ) * y) ^ 2 =
      ((fundamentalDiscriminant m : ℤ) : CyclotomicField (fundamentalDiscriminant m).natAbs ℚ) := by
    have h2 : ((fundamentalDiscriminant m : ℤ) :
        CyclotomicField (fundamentalDiscriminant m).natAbs ℚ) =
        (c : CyclotomicField (fundamentalDiscriminant m).natAbs ℚ) ^ 2 * m := by
      exact_mod_cast hcd.symm
    rw [mul_pow, hy, h2]
  have hadj : ℚ⟮(c : CyclotomicField (fundamentalDiscriminant m).natAbs ℚ) * y⟯ = ℚ⟮y⟯ := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_simple_le_iff]
      exact mul_mem (IntermediateField.intCast_mem _ c) (IntermediateField.mem_adjoin_simple_self ℚ y)
    · rw [IntermediateField.adjoin_simple_le_iff]
      have h1 := div_mem (IntermediateField.mem_adjoin_simple_self ℚ
        ((c : CyclotomicField (fundamentalDiscriminant m).natAbs ℚ) * y))
        (IntermediateField.intCast_mem _ c)
      rwa [mul_div_cancel_left₀ _ hc0] at h1
  have hfs : ℚ⟮y⟯.fixingSubgroup = fundamentalDiscriminantCharacterSubgroup _ hD := by
    rw [← hadj, ← fixedField_fundamentalDiscriminantCharacterSubgroup_eq_adjoin_of_sq_eq _ hD hx,
      IntermediateField.fixingSubgroup_fixedField]
  have hmem : fundamentalDiscriminantCharCast ℂ _ hD ∈ charGroupX _ ℚ⟮y⟯ := by
    rw [mem_charGroupX_iff]
    intro σ hσ
    rw [hfs] at hσ
    have h1 := (mem_fundamentalDiscriminantCharacterSubgroup_iff _ hD σ).mp hσ
    rw [fundamentalDiscriminantCharCast_apply]
    exact (congrArg (Int.cast : ℤ → ℂ) h1).trans Int.cast_one
  have hone : (1 : DirichletCharacter ℂ (fundamentalDiscriminant m).natAbs) ∈
      charGroupX _ ℚ⟮y⟯ :=
    fun u _ ↦ MulChar.one_apply_coe u
  have hint : IsIntegral ℚ y := Algebra.IsIntegral.isIntegral y
  have hdeg : Module.finrank ℚ ℚ⟮y⟯ ≤ 2 := by
    rw [IntermediateField.adjoin.finrank hint]
    have hp : (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)) ≠ 0 := Polynomial.X_pow_sub_C_ne_zero two_pos _
    refine (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ y ?_) hp).trans
      (Polynomial.natDegree_X_pow_sub_C (m : ℚ)).le
    simp [hy]
  have hcard : Nat.card (charGroupX _ ℚ⟮y⟯) ≤ 2 := by
    rw [(charGroupX_equiv _ _).2]
    convert hdeg using 2
  symm
  apply Set.eq_of_subset_of_ncard_le
  · exact Set.insert_subset hone (Set.singleton_subset_iff.mpr hmem)
  · rw [Set.ncard_pair hχ1.symm, ← Nat.card_coe_set_eq]
    exact hcard
  · exact Set.toFinite _

namespace Aux.ch7

attribute [local instance] isCyclotomicExtension_rat

/-- The primitive `n`-th root of unity `ζ_n`, as an element of the ring of integers. -/
noncomputable def zetaInt (n : ℕ) [NeZero n] : NumberField.RingOfIntegers (CyclotomicField n ℚ) :=
  (IsCyclotomicExtension.zeta_spec n ℚ (CyclotomicField n ℚ)).toInteger

theorem zetaInt_isPrimitiveRoot (n : ℕ) [NeZero n] : IsPrimitiveRoot (zetaInt n) n :=
  (IsCyclotomicExtension.zeta_spec n ℚ (CyclotomicField n ℚ)).toInteger_isPrimitiveRoot

/-- The cyclotomic units of `ℚ(ζ_n)`: the subgroup of `(𝓞 ℚ(ζ_n))ˣ` generated by `-1`, `ζ_n` and
the quotients `(ζ_n^a - 1)/(ζ_n - 1) = 1 + ζ_n + ⋯ + ζ_n^{a-1}` for `a` prime to `n`. -/
noncomputable def cyclotomicUnits (n : ℕ) [NeZero n] :
    Subgroup (NumberField.RingOfIntegers (CyclotomicField n ℚ))ˣ :=
  Subgroup.closure {u | (u : NumberField.RingOfIntegers (CyclotomicField n ℚ)) = -1 ∨
    (u : NumberField.RingOfIntegers (CyclotomicField n ℚ)) = zetaInt n ∨
    ∃ a : ℕ, a.Coprime n ∧
      (u : NumberField.RingOfIntegers (CyclotomicField n ℚ)) =
        ∑ i ∈ Finset.range a, zetaInt n ^ i}

end Aux.ch7

/-- **`C7.D9`** — Marcus, Chapter 7, cyclotomic units (Exercises 7.36–7.49, pp. 155–158).
For `n ≥ 2`, the group `Marcus.Aux.ch7.cyclotomicUnits n` contains `-1`, `ζ_n`, and for each `a`
prime to `n` a unit `u` with `u (ζ_n - 1) = ζ_n^a - 1`, i.e. `(ζ_n^a - 1)/(ζ_n - 1)`. -/
theorem C7.D9 (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    (∃ u ∈ cyclotomicUnits n, (u : NumberField.RingOfIntegers (CyclotomicField n ℚ)) = -1) ∧
    (∃ u ∈ cyclotomicUnits n,
      (u : NumberField.RingOfIntegers (CyclotomicField n ℚ)) = zetaInt n) ∧
    ∀ a : ℕ, a.Coprime n → ∃ u ∈ cyclotomicUnits n,
      (u : NumberField.RingOfIntegers (CyclotomicField n ℚ)) * (zetaInt n - 1) =
        zetaInt n ^ a - 1 := by
  have hζ := zetaInt_isPrimitiveRoot n
  refine ⟨⟨-1, Subgroup.subset_closure (Or.inl rfl), rfl⟩,
    ⟨hζ.isUnit (NeZero.ne n) |>.unit, Subgroup.subset_closure (Or.inr (Or.inl rfl)), rfl⟩,
    fun a ha ↦ ?_⟩
  have hu := hζ.geom_sum_isUnit hn ha
  refine ⟨hu.unit, Subgroup.subset_closure (Or.inr (Or.inr ⟨a, ha, rfl⟩)), ?_⟩
  rw [IsUnit.unit_spec, geom_sum_mul]

end Marcus
