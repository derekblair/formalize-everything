import Mathlib
import Marcus.Ch8.ClassFields
import Marcus.Ch8.Conductors
import Marcus.Ch8.DihedralCubic23
import TauCeti.FieldTheory.GaloisGroups.Quartic.Examples
import TauCeti.GroupTheory.Perm.TransitiveGroupLabel.Dihedral
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
import TauCeti.NumberTheory.NumberField.Global.RayClass.ClassNumber
import TauCeti.NumberTheory.NumberField.Global.RayClass.Exact
import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral
import TauCeti.NumberTheory.NumberField.Index.DedekindCriterion
import TauCeti.NumberTheory.NumberField.Index.Discriminant
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.NumberTheory.NumberField.WorkedExamples.GaussianRationals.Invariants
import TauCeti.RingTheory.DedekindDomain.Different.Derivative
import TauCeti.RingTheory.DedekindDomain.Totient

/-!
# Dihedral `D₈` extension `ℚ(∜2, i)` and conductor / ray class field hierarchy over `ℚ(i)` (Marcus, Ex. 8.28–8.31)

This file formalizes the dihedral `D₈` extension `L = ℚ(∜2, i)`, the splitting field of
`X⁴ - 2` over `ℚ`, together with its non-Galois quartic subfield `E = ℚ(∜2)`, its maximal
abelian subfield `M = ℚ(ζ₈)`, and the Gaussian base `K = ℚ(i)`:

* `E = ℚ(∜2)` is a non-Galois quartic field of discriminant `−2048` (verified via Dedekind's
  criterion at `2`).
* `L` has dihedral Galois group `Gal(L/ℚ) ≃* D₈` (`DihedralGroup 4`) with `|Gal(L/ℚ)^ab| = 4`,
  so by norm limitation over `ℚ`, `N_{L/ℚ}(C_L) = N_{ℚ(ζ₈)/ℚ}(C_{ℚ(ζ₈)}) = raySubgroup ((8)·∞)`
  and `abelianConductor ℚ L = (8)·∞`.
* Over `K = ℚ(i)` (`discr K = -4`, `h_K = 1`, prime `π = 1 + i` with `(2) = (π)²`):
  - `M = ℚ(ζ₈)` is quadratic over `K` with **exact conductor `(4) = π⁴`**, `|RayClassGroup (4)| = 2`,
    and `M = rayClassField (4)`.
  - `L = ℚ(∜2, i)` is **cyclic of degree `4`** over `K`, and its **exact conductor is `(8) = π⁶`**:
    * Lower bound `k ≥ 6`: every element of `RayClassGroup (π⁵)` has square `1` (checked directly
      on odd elements of `ℤ[i] / (4 + 4i)` modulo `μ₄ = {±1, ±i}`), whereas `Gal(L/K) ≃ C₄` has
      exponent `4`.
    * Upper bound `k ≤ 6`: the integral generator `γ = (ζ₈ - 1) / ∜2 ∈ 𝓞 L` over `E` satisfies
      `γ² + (θ³ - θ) γ + (θ² - 1) = 0`, whose derivative squares to `-θ²` of norm `4 = 2²`, giving
      `absNorm 𝔇_{L/E} ∣ 2²`, hence `|discr L| ∣ 2²⁴`. Comparing with the `C₄` conductor–discriminant
      formula `relDiscr (𝓞 K) (𝓞 L) = 𝔣(M/K) · 𝔣(L/K)² = π^(4 + 2k)` forces `12 + 2k ≤ 24`, so
      `k ≤ 6`.
  - Finally, `|RayClassGroup (8)| = 32 / 4 = 8`, so `L` sits as a **strict index-2 subfield** of
    `rayClassField (8)` (`ι.fieldRange < rayClassField (8)`).
-/

open IsDedekindDomain NumberField Polynomial TauCeti TauCeti.ClassFieldTheory
  TauCeti.GlobalNumberFields
open scoped NumberField nonZeroDivisors

namespace Marcus

namespace Aux.ch8_x61_fourthrt2

/-! ### Group-theory and conductor–discriminant helpers for `D₈` and `C₄` -/

/-- Any separable irreducible quartic with Galois label `4T3` has Galois group isomorphic to
`DihedralGroup 4`. -/
private theorem nonempty_gal_mulEquiv_dihedralGroup4 {F : Type*} [Field F] {f : F[X]}
    (h : TauCeti.HasGaloisLabel f (⟨2, by simp⟩ : TauCeti.TransitiveGroupIndex 4)) :
    Nonempty (f.Gal ≃* DihedralGroup 4) := by
  let _ : Fact ((f.map (algebraMap F f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  obtain ⟨-, -, e, he⟩ := h
  obtain ⟨eRef⟩ := he.nonempty_mulEquiv_referenceSubgroup
  let φ : f.Gal →* Equiv.Perm (Fin 4) :=
    e.permCongrHom.toMonoidHom.comp (Gal.galActionHom f f.SplittingField)
  have hinj : Function.Injective φ :=
    e.permCongrHom.injective.comp (Gal.galActionHom_injective f f.SplittingField)
  have hrange : φ.range = (Gal.galActionHom f f.SplittingField).range.map e.permCongrHom.toMonoidHom := by
    rw [MonoidHom.range_comp]
  let e1 : f.Gal ≃* (Gal.galActionHom f f.SplittingField).range.map e.permCongrHom.toMonoidHom :=
    (MulEquiv.ofBijective φ.rangeRestrict
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩).trans
      (MulEquiv.subgroupCongr hrange)
  exact ⟨(e1.trans eRef).trans TauCeti.referenceSubgroupFourTwoMulEquivDihedralGroup⟩

open scoped IsMulCommutative in
/-- **Conductor–discriminant formula for a cyclic quartic extension**: if `L/K` is cyclic of
degree `4` and `M` is its unique intermediate quadratic field (`K ⊆ M ⊆ L`, `[M : K] = 2`), then
`relDiscr (𝓞 K) (𝓞 L) = (abelianConductor K M).finitePart * (abelianConductor K L).finitePart ^ 2`. -/
private theorem relDiscr_eq_abelianConductor_mul_sq_of_cyclic_four
    {K M L : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Field L] [NumberField L] [Algebra K M] [Algebra M L] [Algebra K L]
    [IsScalarTower K M L] [IsAbelianGalois K L] [IsCyclic Gal(L/K)]
    (hM : Module.finrank K M = 2) (hL : Module.finrank K L = 4) :
    TauCeti.relDiscr (𝓞 K) (𝓞 L) =
      (abelianConductor K M).finitePart * (abelianConductor K L).finitePart ^ 2 := by
  classical
  have hcardG : Nat.card Gal(L/K) = 4 := (IsGalois.card_aut_eq_finrank K L).trans hL
  obtain ⟨σ, hσ_gen⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  have hσ_ord : orderOf σ = 4 := by
    have htop : Subgroup.zpowers σ = ⊤ := eq_top_iff.mpr fun x _ ↦ hσ_gen x
    rw [← hcardG, ← Nat.card_zpowers, htop, Subgroup.card_top]
  have hσ4 : σ ^ 4 = 1 := by rw [← hσ_ord, pow_orderOf_eq_one]
  -- Every element of `Gal(L/K)` is `σ ^ k` for `k ∈ {0, 1, 2, 3}`.
  have hmem_powers : ∀ g : Gal(L/K), g = 1 ∨ g = σ ∨ g = σ ^ 2 ∨ g = σ ^ 3 := by
    intro g
    have hg : g ∈ Subgroup.zpowers σ := hσ_gen g
    obtain ⟨k, rfl⟩ := hg
    have hk : σ ^ k = σ ^ (k % 4).toNat := by
      have hdiv : 4 * (k / 4) + k % 4 = k := by omega
      have hnonneg : 0 ≤ k % 4 := Int.emod_nonneg k (by decide)
      conv_lhs =>
        rw [← hdiv, zpow_add, zpow_mul, zpow_ofNat, hσ4, one_zpow, one_mul,
          ← Int.toNat_of_nonneg hnonneg, zpow_natCast]
    dsimp only
    rw [hk]
    have hlt : (k % 4).toNat < 4 := by
      have := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 4)
      omega
    interval_cases (k % 4).toNat
    · left; simp
    · right; left; simp
    · right; right; left; rfl
    · right; right; right; rfl
  -- Identify the unique subgroup `H = {1, σ²}` of order `2` with `M'.fixingSubgroup`.
  let H : Subgroup Gal(L/K) := Subgroup.zpowers (σ ^ 2)
  have hH_mem : ∀ g : Gal(L/K), g ∈ H ↔ g = 1 ∨ g = σ ^ 2 := by
    intro g
    constructor
    · intro hg
      obtain ⟨k, rfl⟩ := hg
      have hσ2_sq : (σ ^ 2) ^ 2 = 1 := by rw [← pow_mul]; exact hσ4
      have hk : (σ ^ 2) ^ k = (σ ^ 2) ^ (k % 2).toNat := by
        have hdiv : 2 * (k / 2) + k % 2 = k := by omega
        have hnonneg : 0 ≤ k % 2 := Int.emod_nonneg k (by decide)
        conv_lhs =>
          rw [← hdiv, zpow_add, zpow_mul, zpow_ofNat, hσ2_sq, one_zpow, one_mul,
            ← Int.toNat_of_nonneg hnonneg, zpow_natCast]
      dsimp only
      rw [hk]
      have hlt : (k % 2).toNat < 2 := by
        have := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 2)
        omega
      interval_cases (k % 2).toNat
      · left; simp
      · right; simp
    · rintro (rfl | rfl)
      · exact Subgroup.one_mem _
      · exact Subgroup.mem_zpowers _
  have hσ2_ne1 : σ ^ 2 ≠ 1 := by
    intro h
    have hle := orderOf_le_of_pow_eq_one (by decide : 0 < 2) h
    omega
  have hσ_ne1 : σ ≠ 1 := fun h ↦ hσ2_ne1 (by simp [h])
  have hσ3_ne1 : σ ^ 3 ≠ 1 := by
    intro h
    have hle := orderOf_le_of_pow_eq_one (by decide : 0 < 3) h
    omega
  have hσ_ne_σ2 : σ ≠ σ ^ 2 := fun h ↦ hσ_ne1 (by
    have h1 : σ * 1 = σ * σ := by simpa [sq] using h
    exact (mul_left_cancel h1).symm)
  -- `M' := (IsScalarTower.toAlgHom K M L).fieldRange` has `M'.fixingSubgroup = H`.
  let fM : M →ₐ[K] L := IsScalarTower.toAlgHom K M L
  let M' : IntermediateField K L := fM.fieldRange
  have hM'_eq_fixedH : M' = IntermediateField.fixedField H := by
    have hM'deg : Module.finrank K M' = 2 := by
      rw [← fM.equivFieldRange.toLinearEquiv.finrank_eq, hM]
    have hLM'deg : Module.finrank M' L = 2 := by
      have ht := Module.finrank_mul_finrank K M' L
      rw [hM'deg, hL] at ht
      omega
    have : IsGalois M' L := IsGalois.tower_top_of_isGalois K M' L
    have hcard_fix : Nat.card M'.fixingSubgroup = 2 := by
      rw [Nat.card_congr (IntermediateField.fixingSubgroupEquiv M').toEquiv,
        IsGalois.card_aut_eq_finrank M' L, hLM'deg]
    have hle : M'.fixingSubgroup ≤ H := by
      intro g hg
      have hg2 : g ^ 2 = 1 := by
        have hord : orderOf (⟨g, hg⟩ : M'.fixingSubgroup) ∣ Nat.card M'.fixingSubgroup :=
          orderOf_dvd_natCard _
        rw [Subgroup.orderOf_mk, hcard_fix] at hord
        exact orderOf_dvd_iff_pow_eq_one.mp hord
      rw [hH_mem]
      rcases hmem_powers g with rfl | rfl | rfl | rfl
      · left; rfl
      · exact (hσ2_ne1 hg2).elim
      · right; rfl
      · exfalso
        have h6 : σ ^ 2 = 1 := by
          calc σ ^ 2 = σ ^ 2 * (σ ^ 4) := by rw [hσ4, mul_one]
            _ = (σ ^ 3) ^ 2 := by rw [← pow_add, ← pow_mul]
            _ = 1 := hg2
        exact hσ2_ne1 h6
    have hcardH : Nat.card H = 2 := by
      have hH_eq : (H : Set Gal(L/K)) = {1, σ ^ 2} := by ext x; simpa using hH_mem x
      rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, hH_eq, Set.ncard_pair hσ2_ne1.symm]
    have hfix_eq : M'.fixingSubgroup = H := by
      have hnc1 : (M'.fixingSubgroup : Set Gal(L/K)).ncard = 2 := by
        rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe, hcard_fix]
      have hnc2 : (H : Set Gal(L/K)).ncard = 2 := by
        rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe, hcardH]
      exact SetLike.coe_injective (Set.eq_of_subset_of_ncard_le hle (by omega) (Set.toFinite _))
    rw [← IsGalois.fixedField_fixingSubgroup M', hfix_eq]
  -- Evaluate the conductor–discriminant product over all 4 characters of `Gal(L/K)`.
  let _ : Fintype (Gal(L/K) →* ℂˣ) := Fintype.ofFinite _
  have : NeZero (Monoid.exponent Gal(L/K)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have hcard_chars : Fintype.card (Gal(L/K) →* ℂˣ) = 4 := by
    rw [← Nat.card_eq_fintype_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Gal(L/K) ℂ,
      hcardG]
  -- `ev : (Gal(L/K) →* ℂˣ) → ℂ` maps `Finset.univ` injectively into `{1, -1, I, -I}`.
  let ev : (Gal(L/K) →* ℂˣ) → ℂ := fun χ ↦ (χ σ : ℂ)
  have hev_inj : Function.Injective ev := by
    intro χ₁ χ₂ h
    ext g
    have hσeq : χ₁ σ = χ₂ σ := Units.ext h
    rcases hmem_powers g with rfl | rfl | rfl | rfl
    · simp
    · exact congrArg Units.val hσeq
    · simp [map_pow, hσeq]
    · simp [map_pow, hσeq]
  let S4 : Finset ℂ := {1, -1, Complex.I, -Complex.I}
  have hS4_card : S4.card = 4 := by
    have h1 : (1 : ℂ) ≠ -1 := by norm_num
    have h2 : (1 : ℂ) ≠ Complex.I := by intro h; simpa using congrArg Complex.re h
    have h3 : (1 : ℂ) ≠ -Complex.I := by intro h; simpa using congrArg Complex.re h
    have h4 : (-1 : ℂ) ≠ Complex.I := by intro h; simpa using congrArg Complex.re h
    have h5 : (-1 : ℂ) ≠ -Complex.I := by intro h; simpa using congrArg Complex.re h
    have h6 : Complex.I ≠ -Complex.I := by
      intro h
      have h' := congrArg Complex.im h
      simp at h'
      norm_num at h'
    simp [S4, h1, h2, h3, h4, h5, h6]
  have hev_mem : ∀ χ : Gal(L/K) →* ℂˣ, ev χ ∈ S4 := by
    intro χ
    have hpow : (ev χ) ^ 4 = 1 := by
      dsimp [ev]
      rw [← Units.val_pow_eq_pow_val, ← map_pow, hσ4, map_one, Units.val_one]
    have hfac : (ev χ - 1) * (ev χ + 1) * (ev χ - Complex.I) * (ev χ + Complex.I) = 0 := by
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination hpow - (ev χ ^ 2 - 1) * hI2
    simp only [S4, Finset.mem_insert, Finset.mem_singleton]
    rcases mul_eq_zero.mp hfac with h123 | h4
    · rcases mul_eq_zero.mp h123 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · left; exact sub_eq_zero.mp h1
        · right; left; exact eq_neg_of_add_eq_zero_left h2
      · right; right; left; exact sub_eq_zero.mp h3
    · right; right; right; exact eq_neg_of_add_eq_zero_left h4
  have himg : Finset.univ.image ev = S4 := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨χ, -, rfl⟩ := Finset.mem_image.mp hz
      exact hev_mem χ
    · rw [Finset.card_image_of_injective _ hev_inj, Finset.card_univ, hcard_chars, hS4_card]
  have hget : ∀ z ∈ S4, ∃ χ : Gal(L/K) →* ℂˣ, ev χ = z := by
    intro z hz
    rw [← himg] at hz
    obtain ⟨χ, -, hχ⟩ := Finset.mem_image.mp hz
    exact ⟨χ, hχ⟩
  obtain ⟨χ₁, hχ₁⟩ := hget 1 (by simp [S4])
  obtain ⟨χ₂, hχ₂⟩ := hget (-1) (by simp [S4])
  obtain ⟨χ₃, hχ₃⟩ := hget Complex.I (by simp [S4])
  obtain ⟨χ₄, hχ₄⟩ := hget (-Complex.I) (by simp [S4])
  -- Compute the conductor finite parts of `χ₁, χ₂, χ₃, χ₄`.
  have hcond_χ₁ : (abelianConductor K (IntermediateField.fixedField χ₁.ker)).finitePart = ⊤ := by
    have hker : χ₁.ker = ⊤ := by
      rw [eq_top_iff]
      intro g _
      rw [MonoidHom.mem_ker]
      have hσ1 : χ₁ σ = 1 := Units.ext hχ₁
      rcases hmem_powers g with rfl | rfl | rfl | rfl <;> simp [map_pow, hσ1]
    have hbot : IntermediateField.fixedField χ₁.ker = ⊥ := by
      rw [hker, ← IntermediateField.fixingSubgroup_bot (F := K) (E := L),
        IsGalois.fixedField_fixingSubgroup]
    have heq := Marcus.Aux.ch8_x61_cond.abelianConductor_eq_of_algEquiv
      ((IntermediateField.equivOfEq hbot).trans (IntermediateField.botEquiv K L))
    rw [heq, abelianConductor_self, Modulus.one_finitePart]
  have hcond_χ₂ : (abelianConductor K (IntermediateField.fixedField χ₂.ker)).finitePart =
      (abelianConductor K M).finitePart := by
    have hker : χ₂.ker = H := by
      ext g
      rw [MonoidHom.mem_ker, hH_mem]
      have hσ2 : (χ₂ σ : ℂ) = -1 := hχ₂
      rcases hmem_powers g with rfl | rfl | rfl | rfl
      · simp
      · constructor
        · intro h; exfalso
          have := congrArg Units.val h
          rw [Units.val_one, hσ2] at this
          norm_num at this
        · rintro (h | h)
          · exact (hσ_ne1 h).elim
          · exact (hσ_ne_σ2 h).elim
      · constructor
        · intro _; right; rfl
        · intro _
          apply Units.ext
          rw [map_pow, Units.val_pow_eq_pow_val, hσ2, Units.val_one]
          norm_num
      · constructor
        · intro h; exfalso
          have := congrArg Units.val h
          rw [map_pow, Units.val_pow_eq_pow_val, hσ2, Units.val_one] at this
          norm_num at this
        · rintro (h | h)
          · exact (hσ3_ne1 h).elim
          · exfalso
            have h1 : σ ^ 2 * σ = σ ^ 2 * 1 := by simpa [pow_succ] using h
            exact hσ_ne1 (mul_left_cancel h1)
    have hM'_eq : IntermediateField.fixedField χ₂.ker = M' := by rw [hker, ← hM'_eq_fixedH]
    have heq := Marcus.Aux.ch8_x61_cond.abelianConductor_eq_of_algEquiv
      ((IntermediateField.equivOfEq hM'_eq).trans fM.equivFieldRange.symm)
    rw [heq]
  have hcond_faithful : ∀ χ : Gal(L/K) →* ℂˣ, (ev χ = Complex.I ∨ ev χ = -Complex.I) →
      (abelianConductor K (IntermediateField.fixedField χ.ker)).finitePart =
        (abelianConductor K L).finitePart := by
    intro χ hI
    have hker : χ.ker = ⊥ := by
      rw [Subgroup.eq_bot_iff_forall]
      intro g hg
      rw [MonoidHom.mem_ker] at hg
      have hval : (χ g : ℂ) = 1 := by rw [hg, Units.val_one]
      rcases hmem_powers g with rfl | rfl | rfl | rfl
      · rfl
      · exfalso
        rcases hI with h | h
        · dsimp only [ev] at h
          rw [h] at hval
          simpa using congrArg Complex.re hval
        · dsimp only [ev] at h
          rw [h] at hval
          simpa using congrArg Complex.re hval
      · exfalso
        rw [map_pow, Units.val_pow_eq_pow_val] at hval
        rcases hI with h | h
        · change (ev χ) ^ 2 = 1 at hval; rw [h, Complex.I_sq] at hval; norm_num at hval
        · change (ev χ) ^ 2 = 1 at hval; rw [h, neg_sq, Complex.I_sq] at hval; norm_num at hval
      · exfalso
        rw [map_pow, Units.val_pow_eq_pow_val] at hval
        rcases hI with h | h
        · change (ev χ) ^ 3 = 1 at hval
          have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
          rw [h, h3] at hval
          simpa using congrArg Complex.re hval
        · change (ev χ) ^ 3 = 1 at hval
          have h3 : (-Complex.I) ^ 3 = Complex.I := by
            rw [show (-Complex.I) ^ 3 = -(Complex.I ^ 2) * Complex.I by ring, Complex.I_sq]; ring
          rw [h, h3] at hval
          simpa using congrArg Complex.re hval
    have htop : IntermediateField.fixedField χ.ker = ⊤ := by
      rw [hker]; exact IntermediateField.fixedField_bot
    have heq := Marcus.Aux.ch8_x61_cond.abelianConductor_eq_of_algEquiv
      ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv)
    rw [heq]
  have hcond_χ₃ := hcond_faithful χ₃ (Or.inl hχ₃)
  have hcond_χ₄ := hcond_faithful χ₄ (Or.inr hχ₄)
  -- Show `Finset.univ = {χ₁, χ₂, χ₃, χ₄}` and compute the product.
  have hne12 : χ₁ ≠ χ₂ := fun h ↦ by have := congrArg ev h; rw [hχ₁, hχ₂] at this; norm_num at this
  have hne13 : χ₁ ≠ χ₃ := fun h ↦ by
    have := congrArg (fun x ↦ (ev x).re) h; rw [hχ₁, hχ₃] at this; norm_num at this
  have hne14 : χ₁ ≠ χ₄ := fun h ↦ by
    have := congrArg (fun x ↦ (ev x).re) h; rw [hχ₁, hχ₄] at this; norm_num at this
  have hne23 : χ₂ ≠ χ₃ := fun h ↦ by
    have := congrArg (fun x ↦ (ev x).re) h; rw [hχ₂, hχ₃] at this; norm_num at this
  have hne24 : χ₂ ≠ χ₄ := fun h ↦ by
    have := congrArg (fun x ↦ (ev x).re) h; rw [hχ₂, hχ₄] at this; norm_num at this
  have hne34 : χ₃ ≠ χ₄ := fun h ↦ by
    have := congrArg (fun x ↦ (ev x).im) h; rw [hχ₃, hχ₄] at this; norm_num at this
  have huniv : (Finset.univ : Finset (Gal(L/K) →* ℂˣ)) = {χ₁, χ₂, χ₃, χ₄} := by
    apply Finset.eq_of_subset_of_card_le
    · intro χ _
      have hmem := hev_mem χ
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hmem with h | h | h | h
      · left; exact hev_inj (h.trans hχ₁.symm)
      · right; left; exact hev_inj (h.trans hχ₂.symm)
      · right; right; left; exact hev_inj (h.trans hχ₃.symm)
      · right; right; right; exact hev_inj (h.trans hχ₄.symm)
    · rw [Finset.card_univ, hcard_chars]
      simp [hne12, hne13, hne14, hne23, hne24, hne34]
  rw [relDiscr_eq_finprod_finitePart_abelianConductor ℂ, finprod_eq_prod_of_fintype, huniv]
  rw [Finset.prod_insert (by simp [hne12, hne13, hne14]),
    Finset.prod_insert (by simp [hne23, hne24]),
    Finset.prod_pair hne34,
    hcond_χ₁, hcond_χ₂, hcond_χ₃, hcond_χ₄, Ideal.top_mul, sq]

/-! ### The polynomial `X⁴ - 2` and invariants of `ℚ(∜2)` -/

/-- The defining quartic polynomial `X⁴ - 2` over `ℚ`. -/
noncomputable abbrev f4 : ℚ[X] := X ^ 4 - 2

/-- The integral defining polynomial `X⁴ - 2` over `ℤ`. -/
noncomputable abbrev f4Int : ℤ[X] := X ^ 4 - 2

private theorem f4_natDegree : f4.natDegree = 4 := by
  change (X ^ 4 - 2 : ℚ[X]).natDegree = 4
  compute_degree; norm_num

private theorem f4Int_natDegree : f4Int.natDegree = 4 := by
  change (X ^ 4 - 2 : ℤ[X]).natDegree = 4
  compute_degree; norm_num

private theorem f4_separable : f4.Separable :=
  TauCeti.irreducible_X_pow_four_sub_two.separable

/-- Any field `E` generated by an integral root `θ` of `X⁴ - 2` has degree `4`. -/
private theorem finrank_fourthrt2 {E : Type*} [Field E] [NumberField E] {θ : 𝓞 E}
    (hmin : minpoly ℤ θ = X ^ 4 - 2) (hgen : Algebra.adjoin ℚ {(θ : E)} = ⊤) :
    Module.finrank ℚ E = 4 := by
  let t : TauCeti.NumberField.IntegralPrimitiveElement E := ⟨θ, hgen⟩
  rw [← NumberField.RingOfIntegers.rank E, ← t.finrank_adjoin,
    TauCeti.NumberField.IntegralPrimitiveElement.adjoin_def,
    (Algebra.adjoin.powerBasis' θ.isIntegral).finrank, Algebra.adjoin.powerBasis'_dim, hmin]
  exact f4Int_natDegree

/-- Dedekind's criterion at `2` shows `[𝓞 E : ℤ[∜2]] = 1`, hence `discr E = -2048`. -/
private theorem discr_fourthrt2 {E : Type*} [Field E] [NumberField E] {θ : 𝓞 E}
    (hmin : minpoly ℤ θ = X ^ 4 - 2) (hgen : Algebra.adjoin ℚ {(θ : E)} = ⊤) :
    NumberField.discr E = -2048 := by
  let t : TauCeti.NumberField.IntegralPrimitiveElement E := ⟨θ, hgen⟩
  have hd := t.discr_minpoly_eq_index_sq_mul_discr
  simp only [t] at hd
  rw [hmin, TauCeti.discr_X_pow_four_sub_two_int] at hd
  have hnot2 : ¬ 2 ∣ t.index := by
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine t.not_dvd_index_of_forall_eq_one_or_not_dvd_map (ι := Unit)
      (φ := fun _ ↦ (X : (ZMod 2)[X])) (e := fun _ ↦ 4) (Φ := fun _ ↦ (X : ℤ[X])) (H := -1)
      (fun _ ↦ Polynomial.irreducible_X) (fun _ ↦ Polynomial.monic_X)
      (fun _ _ _ ↦ rfl) (fun _ ↦ by decide)
      (fun _ ↦ by simp)
      (by
        simp only [t, hmin, Finset.univ_unique, Finset.prod_singleton]
        ext n
        simp)
      (fun _ ↦ Or.inr fun hdvd ↦ by
        have h0 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd
          (Polynomial.eval_X (x := (0 : ZMod 2)))
        simp at h0)
  have hidx1 : t.index = 1 := by
    have hdvd : t.index ^ 2 ∣ 2048 := by
      have habs : (2048 : ℕ) = t.index ^ 2 * (NumberField.discr E).natAbs := by
        have h := congrArg Int.natAbs hd
        simpa [Int.natAbs_mul, Int.natAbs_pow] using h
      exact ⟨(NumberField.discr E).natAbs, habs⟩
    by_contra hne1
    obtain ⟨p, hp, hpt⟩ := Nat.exists_prime_and_dvd hne1
    have hp2048 : p ∣ 2 ^ 11 := by
      have h := dvd_trans (dvd_pow hpt two_ne_zero) hdvd
      simpa using h
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp2048)
    exact hnot2 (hp2 ▸ hpt)
  rw [hidx1] at hd
  simpa using hd.symm

/-! ### Arithmetic of `ℚ(i)`: prime `π = 1 + i`, unit congruence, and exponent `2` of `RayClassGroup (π⁵)` -/

/-- In `ℚ(i)`, every nontrivial unit `u ≠ 1` satisfies `|N(u - 1)| ∈ {2, 4}`. -/
private theorem natAbs_norm_unit_sub_one_of_discr_neg_four {K : Type*} [Field K] [NumberField K]
    [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2) (hD : NumberField.discr K = -4)
    (u : (𝓞 K)ˣ) (hu : u ≠ 1) :
    (Algebra.norm ℤ ((u : 𝓞 K) - 1)).natAbs = 2 ∨
    (Algebra.norm ℤ ((u : 𝓞 K) - 1)).natAbs = 4 := by
  have hcard : Nat.card (𝓞 K)ˣ = 4 := by
    rw [NumberField.Units.card_units_of_isTotallyComplex_of_discr hK, hD]
    norm_num
  have hu4 : u ^ 4 = 1 := by
    have : Finite (𝓞 K)ˣ := Nat.finite_of_card_ne_zero (by omega)
    let _ : Fintype (𝓞 K)ˣ := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card] at hcard
    rw [← hcard]
    exact pow_card_eq_one
  set a : 𝓞 K := (u : 𝓞 K)
  have ha4 : a ^ 4 - 1 = 0 := by
    have h := congrArg (fun x : (𝓞 K)ˣ ↦ (x : 𝓞 K)) hu4
    simpa [a] using sub_eq_zero.mpr h
  have hfac : (a - 1) * (a + 1) * (a ^ 2 + 1) = 0 := by linear_combination ha4
  have ha1 : a - 1 ≠ 0 := fun h ↦ hu (Units.ext (sub_eq_zero.mp h))
  have hnorm_unit : (Algebra.norm ℤ a).natAbs = 1 := by
    have hu_norm : IsUnit (Algebra.norm ℤ a) := (Units.map (Algebra.norm ℤ) u).isUnit
    exact Int.isUnit_iff_natAbs_eq.mp hu_norm
  rcases mul_eq_zero.mp hfac with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact (ha1 h1).elim
    · -- `a = -1`, so `a - 1 = -2` has norm `4`.
      right
      have ha_eq : a - 1 = algebraMap ℤ (𝓞 K) (-2) := by
        have : a = -1 := eq_neg_of_add_eq_zero_left h2
        rw [this]; simp; ring
      rw [ha_eq, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank K, hK]
      norm_num
  · -- `a² + 1 = 0`, so `(a - 1)² = -2a`, hence `|N(a - 1)|² = 4`.
    left
    have hsq : (a - 1) ^ 2 = algebraMap ℤ (𝓞 K) (-2) * a := by
      have : algebraMap ℤ (𝓞 K) (-2) = -2 := by simp
      rw [this]
      linear_combination h3
    have hnorm_sq : (Algebra.norm ℤ (a - 1)).natAbs ^ 2 = 2 ^ 2 := by
      have hn := congrArg (fun x ↦ (Algebra.norm ℤ x).natAbs) hsq
      rw [map_pow, map_mul, Int.natAbs_pow, Int.natAbs_mul, hnorm_unit, mul_one,
        Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank K, hK] at hn
      simpa using hn
    exact Nat.pow_left_injective two_ne_zero hnorm_sq

/-- For any modulus `𝔪` of `K ≃ ℚ(i)` with `absNorm 𝔪.finitePart > 4`,
`unitsCongruenceSubgroup 𝔪 = ⊥`, so its index in `(𝓞 K)ˣ` is `4`. -/
private theorem index_unitsCongruenceSubgroup_eq_four {K : Type*} [Field K] [NumberField K]
    [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2) (hD : NumberField.discr K = -4)
    (𝔪 : Modulus K) (hN : 4 < 𝔪.finitePart.absNorm) :
    (unitsCongruenceSubgroup 𝔪).index = 4 := by
  have hbot : unitsCongruenceSubgroup 𝔪 = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro u hu
    by_contra hne
    have hmem : (u : 𝓞 K) - 1 ∈ 𝔪.finitePart :=
      sub_one_mem_of_isCongrOne (a := (u : 𝓞 K)) rfl (mem_unitsCongruenceSubgroup.mp hu)
    have hdvd : 𝔪.finitePart.absNorm ∣ (Algebra.norm ℤ ((u : 𝓞 K) - 1)).natAbs :=
      Int.natCast_dvd.mp (Ideal.absNorm_dvd_norm_of_mem hmem)
    rcases natAbs_norm_unit_sub_one_of_discr_neg_four hK hD u hne with h2 | h4
    · rw [h2] at hdvd; exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)
    · rw [h4] at hdvd; exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)
  rw [hbot, Subgroup.index_bot, NumberField.Units.card_units_of_isTotallyComplex_of_discr hK, hD]
  norm_num

/-- In `ℚ(i)`, for `v` the prime `(1 + i)` of norm `2` and any `k ≥ 1`,
`#(𝓞 K ⧸ v^k)ˣ = 2 ^ (k - 1)`. -/
private theorem card_units_quotient_pow_pi {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (hv : v.asIdeal.absNorm = 2) {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (𝓞 K ⧸ v.asIdeal ^ k)ˣ = 2 ^ (k - 1) := by
  classical
  have hne : v.asIdeal ^ k ≠ ⊥ := pow_ne_zero k v.ne_bot
  have _ : Finite (𝓞 K ⧸ v.asIdeal ^ k) := Ideal.finiteQuotientOfFreeOfNeBot _ hne
  have hS : ∀ u : HeightOneSpectrum (𝓞 K), u ∈ ({v} : Finset _) ↔ u.asIdeal ∣ v.asIdeal ^ k := by
    intro u
    rw [Finset.mem_singleton]
    constructor
    · rintro rfl; exact dvd_pow_self _ (by omega)
    · intro h
      have hdv : u.asIdeal ∣ v.asIdeal := u.prime.dvd_of_dvd_pow h
      exact HeightOneSpectrum.ext (v.isMaximal.eq_of_le u.isPrime.ne_top (Ideal.le_of_dvd hdv)).symm
  have hnorm : (v.asIdeal ^ k).absNorm = 2 ^ k := by rw [map_pow, hv]
  have htot := Ideal.card_units_quotient_mul_prod_absNorm (v.asIdeal ^ k) hS
  rw [Finset.prod_singleton, Finset.prod_singleton, hnorm, hv] at htot
  have hpow : 2 ^ k = 2 ^ (k - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  rw [hpow, show 2 - 1 = 1 by rfl, mul_one] at htot
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) htot

private def unitReZ : Fin 4 → ℤ | 0 => 1 | 1 => -1 | 2 => 0 | 3 => 0
private def unitImZ : Fin 4 → ℤ | 0 => 0 | 1 => 0 | 2 => 1 | 3 => -1
private def unitReMod8 : Fin 4 → ZMod 8 | 0 => 1 | 1 => 7 | 2 => 0 | 3 => 0
private def unitImMod8 : Fin 4 → ZMod 8 | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 7

private theorem unitReZ_cast_mod8 (j : Fin 4) : (unitReZ j : ZMod 8) = unitReMod8 j := by
  fin_cases j <;> decide

private theorem unitImZ_cast_mod8 (j : Fin 4) : (unitImZ j : ZMod 8) = unitImMod8 j := by
  fin_cases j <;> decide

/-- Finite check over `ZMod 8 × ZMod 8`: every odd Gaussian integer `a + b i` squares to one of
`{1, -1, i, -i}` modulo `4 + 4i` (tested via divisibility of `(c + d)` and `(d - c)` by `8`). -/
private theorem zmod8_odd_sq_congr_unit (a b : ZMod 8) (hodd : (a.val + b.val) % 2 = 1) :
    ∃ u : Fin 4,
      (a * a - b * b - unitReMod8 u) + (2 * a * b - unitImMod8 u) = 0 ∧
      (2 * a * b - unitImMod8 u) - (a * a - b * b - unitReMod8 u) = 0 := by
  revert a b hodd
  decide

/-- Every element of `RayClassGroup (π⁵)` in `K = ℚ(i)` has square `1`. -/
private theorem sq_eq_one_rayClassGroup_pi_pow_five {K : Type*} [Field K] [NumberField K]
    (iK : 𝓞 K) (hminK : minpoly ℤ iK = X ^ 2 + 1) (hgenK : Algebra.adjoin ℚ {(iK : K)} = ⊤)
    (v : HeightOneSpectrum (𝓞 K)) (hv : v.asIdeal = Ideal.span {1 + iK}) :
    let 𝔪₅ : Modulus K :=
      { finitePart := v.asIdeal ^ 5
        finitePart_ne_bot := pow_ne_zero 5 v.ne_bot
        infinitePart := ∅ }
    ∀ c : RayClassGroup 𝔪₅, c ^ 2 = 1 := by
  intro 𝔪₅ c
  have hi2 : iK ^ 2 = -1 := TauCeti.NumberField.GaussianRationals.sq_eq_neg_one hminK
  have hKpir : IsPrincipalIdealRing (𝓞 K) :=
    TauCeti.NumberField.GaussianRationals.isPrincipalIdealRing hminK hgenK
  have hKh1 : NumberField.classNumber K = 1 :=
    TauCeti.NumberField.GaussianRationals.classNumber_eq_one hminK hgenK
  have hsub : Subsingleton (ClassGroup (𝓞 K)) := by
    rw [← Fintype.card_le_one_iff_subsingleton]
    exact le_of_eq hKh1
  -- Since `h_K = 1`, `residueSignRayClass 𝔪₅` is surjective.
  have hsurj : Function.Surjective (residueSignRayClass 𝔪₅) := by
    rw [← MonoidHom.range_eq_top, range_residueSignRayClass, eq_top_iff]
    intro x _
    rw [MonoidHom.mem_ker]
    exact Subsingleton.elim _ _
  obtain ⟨⟨y, s⟩, rfl⟩ := hsurj c
  -- Lift `y : (𝓞 K ⧸ v^5)ˣ` to an element `x ∈ 𝓞 K`, write `x = a + b * iK`.
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (I := 𝔪₅.finitePart) (y : 𝓞 K ⧸ 𝔪₅.finitePart)
  have htop_adjoin : Algebra.adjoin ℤ {iK} = (⊤ : Subalgebra ℤ (𝓞 K)) :=
    TauCeti.NumberField.GaussianRationals.adjoin_eq_top hminK hgenK
  have hcoords : ∃ a b : ℤ, x = algebraMap ℤ (𝓞 K) a + algebraMap ℤ (𝓞 K) b * iK := by
    have hxmem : x ∈ Algebra.adjoin ℤ {iK} := by rw [htop_adjoin]; trivial
    refine Algebra.adjoin_induction
      (p := fun z _ ↦ ∃ a b : ℤ, z = algebraMap ℤ (𝓞 K) a + algebraMap ℤ (𝓞 K) b * iK)
      (fun z hz ↦ ?_) (fun a ↦ ⟨a, 0, by simp⟩) (fun z w _ _ hz hw ↦ ?_)
      (fun z w _ _ hz hw ↦ ?_) hxmem
    · rw [Set.mem_singleton_iff.mp hz]; exact ⟨0, 1, by simp⟩
    · obtain ⟨a, b, rfl⟩ := hz; obtain ⟨a', b', rfl⟩ := hw
      exact ⟨a + a', b + b', by simp only [map_add]; ring⟩
    · obtain ⟨a, b, rfl⟩ := hz; obtain ⟨a', b', rfl⟩ := hw
      refine ⟨a * a' - b * b', a * b' + b * a', ?_⟩
      simp only [map_sub, map_add, map_mul]
      linear_combination b * b' * hi2
  obtain ⟨a, b, hx_eq⟩ := hcoords
  -- Since `y` is a unit modulo `v^5`, `x ∉ v`, so `a + b` is odd.
  have hx_not_v : x ∉ v.asIdeal := by
    intro hxv
    have hv_le : 𝔪₅.finitePart ≤ v.asIdeal := by
      change v.asIdeal ^ 5 ≤ v.asIdeal
      exact Ideal.pow_le_self (by decide)
    have hunit : IsUnit (Ideal.Quotient.mk v.asIdeal x) := by
      let φ : 𝓞 K ⧸ 𝔪₅.finitePart →+* 𝓞 K ⧸ v.asIdeal := Ideal.Quotient.factor hv_le
      have hφ : φ (y : 𝓞 K ⧸ 𝔪₅.finitePart) = Ideal.Quotient.mk v.asIdeal x := by
        rw [← hx]; rfl
      rw [← hφ]
      exact y.isUnit.map φ
    rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hxv] at hunit
    have : v.asIdeal.IsPrime := v.isPrime
    exact not_isUnit_zero hunit
  have hodd : ((a : ZMod 8).val + (b : ZMod 8).val) % 2 = 1 := by
    by_contra heven
    have hmod2 : ((a : ZMod 8).val + (b : ZMod 8).val) % 2 = 0 := by omega
    have h2dvd : (2 : ℤ) ∣ a + b := by
      have hcast : (((a + b : ℤ) : ZMod 8).val) % 2 = 0 := by
        rw [Int.cast_add, ZMod.val_add]
        omega
      have hval : ((((a + b : ℤ) : ZMod 8).val : ℤ)) = (a + b) % 8 := ZMod.val_intCast _
      omega
    obtain ⟨k, hk⟩ := h2dvd
    have hx_mem_v : x ∈ v.asIdeal := by
      rw [hv, Ideal.mem_span_singleton]
      refine ⟨algebraMap ℤ (𝓞 K) k * (1 - iK) + algebraMap ℤ (𝓞 K) b * iK, ?_⟩
      rw [hx_eq]
      have hab : a = 2 * k - b := by omega
      rw [hab]
      simp only [map_sub, map_mul, map_ofNat]
      linear_combination (algebraMap ℤ (𝓞 K) k - algebraMap ℤ (𝓞 K) b) * hi2
    exact hx_not_v hx_mem_v
  -- Apply the finite `ZMod 8` check to find a unit `U ∈ {1, -1, iK, -iK}` with `x² ≡ U (mod v⁵)`.
  obtain ⟨u, hsum8, hdiff8⟩ := zmod8_odd_sq_congr_unit (a : ZMod 8) (b : ZMod 8) hodd
  have hiK_unit : IsUnit iK := TauCeti.NumberField.GaussianRationals.isUnit hminK
  let uI : (𝓞 K)ˣ := hiK_unit.unit
  let UFn : Fin 4 → (𝓞 K)ˣ := fun j ↦ match j with | 0 => 1 | 1 => -1 | 2 => uI | 3 => -uI
  let U : (𝓞 K)ˣ := UFn u
  let ur : ℤ := unitReZ u
  let ui : ℤ := unitImZ u
  have hU_val : (U : 𝓞 K) = algebraMap ℤ (𝓞 K) ur + algebraMap ℤ (𝓞 K) ui * iK := by
    change (UFn u : 𝓞 K) = algebraMap ℤ (𝓞 K) (unitReZ u) + algebraMap ℤ (𝓞 K) (unitImZ u) * iK
    fin_cases u <;> simp [UFn, unitReZ, unitImZ, uI]
  set c_re : ℤ := a * a - b * b - ur
  set c_im : ℤ := 2 * a * b - ui
  have h8sum : (8 : ℤ) ∣ c_re + c_im := by
    change ((8 : ℕ) : ℤ) ∣ c_re + c_im
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [c_re, c_im, ur, ui]
    rw [unitReZ_cast_mod8, unitImZ_cast_mod8]
    exact hsum8
  have h8diff : (8 : ℤ) ∣ c_im - c_re := by
    change ((8 : ℕ) : ℤ) ∣ c_im - c_re
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [c_re, c_im, ur, ui]
    rw [unitReZ_cast_mod8, unitImZ_cast_mod8]
    exact hdiff8
  obtain ⟨p, hp⟩ := h8sum
  obtain ⟨q, hq⟩ := h8diff
  have hpi5 : (1 + iK) ^ 5 = -(4 + 4 * iK) := by
    calc (1 + iK) ^ 5 = ((1 + iK) ^ 2) ^ 2 * (1 + iK) := by ring
      _ = (2 * iK) ^ 2 * (1 + iK) := by
        rw [show (1 + iK) ^ 2 = 2 * iK by linear_combination hi2]
      _ = 4 * iK ^ 2 * (1 + iK) := by ring
      _ = -(4 + 4 * iK) := by rw [hi2]; ring
  have hx2_sub_U : x ^ 2 - (U : 𝓞 K) ∈ 𝔪₅.finitePart := by
    change x ^ 2 - (U : 𝓞 K) ∈ v.asIdeal ^ 5
    rw [hv, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    refine ⟨-(algebraMap ℤ (𝓞 K) p + algebraMap ℤ (𝓞 K) q * iK), ?_⟩
    rw [hpi5, hx_eq, hU_val]
    have hre : 4 * (p - q) = c_re := by omega
    have him : 4 * (p + q) = c_im := by omega
    have hre' : algebraMap ℤ (𝓞 K) (4 * (p - q)) = algebraMap ℤ (𝓞 K) c_re := congrArg _ hre
    have him' : algebraMap ℤ (𝓞 K) (4 * (p + q)) = algebraMap ℤ (𝓞 K) c_im := congrArg _ him
    simp only [c_re, c_im, map_sub, map_add, map_mul, map_ofNat] at hre' him'
    linear_combination (algebraMap ℤ (𝓞 K) b ^ 2 - 4 * algebraMap ℤ (𝓞 K) q) * hi2
      - hre' - him' * iK
  -- Therefore `(y ^ 2, s ^ 2) = unitsResidueSignHom 𝔪₅ U ∈ (residueSignRayClass 𝔪₅).ker`.
  rw [← map_pow]
  have hmem_ker : (y, s) ^ 2 ∈ (residueSignRayClass 𝔪₅).ker := by
    rw [ker_residueSignRayClass]
    refine ⟨U, ?_⟩
    apply Prod.ext
    · -- Finite component: `mk(U) = y ^ 2`.
      rw [unitsResidueSignHom_apply, residueSignHom_fst]
      apply Units.ext
      rw [coe_residueHom, residue_eq _ (a := (U : 𝓞 K)) (b := 1) (by simp)
        (by simp [coe_unitsToPrimeToSubgroup])]
      change Ideal.Quotient.mk 𝔪₅.finitePart (U : 𝓞 K) = ((y : 𝓞 K ⧸ 𝔪₅.finitePart) ^ 2)
      rw [← hx, ← map_pow, eq_comm, Ideal.Quotient.eq]
      exact hx2_sub_U
    · -- Infinite component: `𝔪₅.infinitePart = ∅`.
      funext w
      exact (Finset.notMem_empty w.1 w.2).elim
  exact MonoidHom.mem_ker.mp hmem_ker

/-- Over `K = ℚ(i)`, any root `αL` of `X⁴ - 2` generates the splitting field `L`, and
`Gal(L/K)` is cyclic of order `4` (generated by `αL ↦ iK · αL`). -/
private theorem isCyclic_fourthrt2_over_gaussian
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsScalarTower ℚ K L] [Polynomial.IsSplittingField ℚ L f4]
    {iK : 𝓞 K} (hiK2 : iK ^ 2 = -1) {αL : L} (hαL4 : αL ^ 4 = 2)
    (hKdeg : Module.finrank ℚ K = 2) (hLdeg : Module.finrank ℚ L = 8)
    (hKLdeg : Module.finrank K L = 4) [IsGalois K L] :
    IntermediateField.adjoin K {αL} = ⊤ ∧ IsCyclic Gal(L/K) := by
  have hαL_ne0 : αL ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by decide)] at hαL4; norm_num at hαL4
  let iL : L := algebraMap K L (iK : K)
  have hiL2 : iL ^ 2 = -1 := by
    have h := congrArg (algebraMap (𝓞 K) K) hiK2
    have h' := congrArg (algebraMap K L) h
    simpa [iL] using h'
  have hαL_gen_K : IntermediateField.adjoin K {αL} = ⊤ := by
    let F : IntermediateField K L := IntermediateField.adjoin K {αL}
    have hαF : αL ∈ F := IntermediateField.mem_adjoin_simple_self K αL
    have hiF : iL ∈ F := IntermediateField.algebraMap_mem F (iK : K)
    have hfac : f4.map (algebraMap ℚ F) =
        (X - C ⟨αL, hαF⟩) * (X - C (-⟨αL, hαF⟩)) *
          (X - C (⟨iL, hiF⟩ * ⟨αL, hαF⟩)) * (X - C (-(⟨iL, hiF⟩ * ⟨αL, hαF⟩))) := by
      apply Polynomial.map_injective (algebraMap F L) (algebraMap F L).injective
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℚ F L]
      simp only [f4, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, Polynomial.map_ofNat]
      change X ^ 4 - 2 =
        (X - C αL) * (X - C (-αL)) * (X - C (iL * αL)) * (X - C (-(iL * αL)))
      have hC_hi : C (iL ^ 2) = C (-1 : L) := congrArg C hiL2
      have hC_α : C (αL ^ 4) = C (2 : L) := congrArg C hαL4
      simp only [map_pow, map_neg, map_one, map_ofNat] at hC_hi hC_α
      simp only [map_neg, map_mul]
      linear_combination (X ^ 2 * C αL ^ 2) * hC_hi - C αL ^ 4 * hC_hi + hC_α
    have hsplitsF : (f4.map (algebraMap ℚ F)).Splits := by
      rw [hfac]
      exact (((Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)).mul
        (Polynomial.Splits.X_sub_C _)).mul (Polynomial.Splits.X_sub_C _)
    let gLF : L →ₐ[ℚ] F := Polynomial.IsSplittingField.lift L f4 hsplitsF
    have hle : Module.finrank ℚ L ≤ Module.finrank ℚ F :=
      LinearMap.finrank_le_finrank_of_injective (f := gLF.toLinearMap) gLF.injective
    have hKF : Module.finrank K F = 4 := by
      have ht := Module.finrank_mul_finrank ℚ K F
      have hle2 : Module.finrank K F ≤ Module.finrank K L := Submodule.finrank_le F.toSubmodule
      rw [hKdeg] at ht
      rw [hLdeg] at hle
      omega
    exact IntermediateField.eq_of_le_of_finrank_eq le_top
      (hKF.trans (by rw [IntermediateField.finrank_top', hKLdeg]))
  have hminK_αL : minpoly K αL = X ^ 4 - 2 := by
    have hdeg_min : (minpoly K αL).natDegree = 4 := by
      rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral αL), hαL_gen_K,
        IntermediateField.finrank_top', hKLdeg]
    have hdvd : minpoly K αL ∣ (X ^ 4 - 2 : K[X]) := by
      refine minpoly.dvd K αL ?_
      simp [hαL4, map_ofNat]
    have hmonic : (X ^ 4 - 2 : K[X]).Monic := by monicity!
    have hdeg4 : (X ^ 4 - 2 : K[X]).natDegree = 4 := by compute_degree; norm_num
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic (Algebra.IsIntegral.isIntegral αL)) hmonic hdvd (by omega)).symm
  have hKLcyc : IsCyclic Gal(L/K) := by
    let pbK : PowerBasis K L := PowerBasis.ofAdjoinEqTop' (Algebra.IsIntegral.isIntegral αL) (by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic _)]
      exact congrArg IntermediateField.toSubalgebra hαL_gen_K)
    have hpbK_gen : pbK.gen = αL := PowerBasis.ofAdjoinEqTop'_gen _ _
    have hiα_root : aeval (iL * αL) (minpoly K pbK.gen) = 0 := by
      rw [hpbK_gen, hminK_αL]
      simp only [map_sub, map_pow, aeval_X, map_ofNat]
      linear_combination (iL ^ 2 * αL ^ 4 - αL ^ 4) * hiL2 + hαL4
    let σHom : L →ₐ[K] L := pbK.lift (iL * αL) hiα_root
    let σ : Gal(L/K) := AlgEquiv.ofBijective σHom ⟨σHom.injective,
      LinearMap.surjective_of_injective (f := σHom.toLinearMap) σHom.injective⟩
    have hσα : σ αL = iL * αL := by
      change σHom αL = iL * αL
      conv_lhs => rw [← hpbK_gen]
      exact pbK.lift_gen (iL * αL) hiα_root
    have hσ2α : (σ ^ 2) αL = -αL := by
      rw [sq, AlgEquiv.mul_apply, hσα, map_mul, show σ iL = iL from σ.commutes (iK : K),
        hσα, ← mul_assoc, ← sq, hiL2, neg_one_mul]
    have hσ2_ne1 : σ ^ 2 ≠ 1 := by
      intro h
      have h1 : (σ ^ 2) αL = αL := by rw [h]; rfl
      rw [hσ2α] at h1
      have h2 : (2 : L) * αL = 0 := by linear_combination -h1
      rcases mul_eq_zero.mp h2 with h20 | hα0
      · norm_num at h20
      · exact hαL_ne0 hα0
    have hcardG : Nat.card Gal(L/K) = 4 := (IsGalois.card_aut_eq_finrank K L).trans hKLdeg
    have hord_dvd : orderOf σ ∣ 4 := hcardG ▸ orderOf_dvd_natCard σ
    have hord_pos : 0 < orderOf σ := orderOf_pos σ
    have hord4 : orderOf σ = 4 := by
      have hle4 : orderOf σ ≤ 4 := Nat.le_of_dvd (by decide) hord_dvd
      interval_cases h : orderOf σ
      · exact (hσ2_ne1 (by
          have h1 : σ = 1 := orderOf_eq_one_iff.mp h
          simp [h1])).elim
      · exact (hσ2_ne1 (by rw [← h]; exact pow_orderOf_eq_one σ)).elim
      · omega
      · rfl
    exact isCyclic_of_orderOf_eq_card σ (hord4.trans hcardG.symm)
  exact ⟨hαL_gen_K, hKLcyc⟩

/-- Over `K = ℚ(i)`, the 8th cyclotomic field `M = ℚ(ζ₈)` has exact conductor `(4) = v⁴`. -/
private theorem conductor_cyclotomic8_over_gaussian
    {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsScalarTower ℚ K M] [IsCyclotomicExtension {8} ℚ M]
    [IsAbelianGalois K M] [IsUnramifiedAtInfinitePlaces K M]
    {iK : 𝓞 K} (hiK2 : iK ^ 2 = -1)
    (v : HeightOneSpectrum (𝓞 K)) (h4_eq_v4 : Ideal.span {((4 : ℕ) : 𝓞 K)} = v.asIdeal ^ 4)
    (hKdeg : Module.finrank ℚ K = 2) (hMdeg : Module.finrank ℚ M = 4)
    (hKMdeg : Module.finrank K M = 2)
    (hray3 : Nat.card (RayClassGroup (⟨v.asIdeal ^ 3, pow_ne_zero 3 v.ne_bot, ∅⟩ : Modulus K)) = 1)
    (hpow_of_dvd_vpow : ∀ {I : Ideal (𝓞 K)} {n : ℕ}, I ∣ v.asIdeal ^ n → ∃ m ≤ n, I = v.asIdeal ^ m) :
    abelianConductor K M =
      { finitePart := Ideal.span {((4 : ℕ) : 𝓞 K)}
        finitePart_ne_bot := by simp
        infinitePart := ∅ } := by
  let ζ₈ : M := IsCyclotomicExtension.zeta 8 ℚ M
  have hζ₈ : IsPrimitiveRoot ζ₈ 8 := IsCyclotomicExtension.zeta_spec 8 ℚ M
  have hζ₈_4 : ζ₈ ^ 4 = -1 := by
    have h8 : (ζ₈ ^ 4) ^ 2 = 1 := by rw [← pow_mul]; exact hζ₈.pow_eq_one
    have hne : ζ₈ ^ 4 ≠ 1 := fun h ↦ by
      have hdvd := hζ₈.dvd_of_pow_eq_one 4 h
      norm_num at hdvd
    have hfac : (ζ₈ ^ 4 - 1) * (ζ₈ ^ 4 + 1) = 0 := by linear_combination h8
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne))
  have hζ₈_sq_cases : ζ₈ ^ 2 = algebraMap K M (iK : K) ∨ ζ₈ ^ 2 = algebraMap K M (-(iK : K)) := by
    have hiM : (algebraMap K M (iK : K)) ^ 2 = -1 := by
      have h := congrArg (algebraMap (𝓞 K) K) hiK2
      have h' := congrArg (algebraMap K M) h
      simpa using h'
    have hfac : (ζ₈ ^ 2 - algebraMap K M (iK : K)) * (ζ₈ ^ 2 + algebraMap K M (iK : K)) = 0 := by
      linear_combination hζ₈_4 - hiM
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; exact sub_eq_zero.mp h1
    · right; rw [map_neg]; exact eq_neg_of_add_eq_zero_left h2
  have hζ₈_notMem_K : ζ₈ ∉ Set.range (algebraMap K M) := by
    rintro ⟨x, hx⟩
    have hle : Module.finrank ℚ M ≤ Module.finrank ℚ K := by
      have hM_eq : IntermediateField.adjoin ℚ {ζ₈} = ⊤ :=
        IntermediateField.adjoin_eq_top_of_algebra _ _
          (IsCyclotomicExtension.adjoin_primitive_root_eq_top (n := 8) hζ₈)
      have hsub : (⊤ : IntermediateField ℚ M) ≤ (IsScalarTower.toAlgHom ℚ K M).fieldRange := by
        rw [← hM_eq, IntermediateField.adjoin_simple_le_iff]
        exact ⟨x, hx⟩
      have heq := top_unique hsub
      rw [← IntermediateField.finrank_top', ← heq,
        ← (IsScalarTower.toAlgHom ℚ K M).equivFieldRange.toLinearEquiv.finrank_eq]
    omega
  have hζ₈_gen : Algebra.adjoin K {algebraMap (𝓞 M) M (hζ₈.toInteger)} = ⊤ := by
    have hI : IntermediateField.adjoin K {ζ₈} = ⊤ := by
      have := IntermediateField.isSimpleOrder_of_finrank_prime K M
        (show Nat.Prime (Module.finrank K M) by rw [hKMdeg]; exact Nat.prime_two)
      rcases eq_bot_or_eq_top (IntermediateField.adjoin K {ζ₈}) with hbot | htop
      · exfalso
        have hmem : ζ₈ ∈ (⊥ : IntermediateField K M) := by
          rw [← hbot]; exact IntermediateField.mem_adjoin_simple_self K ζ₈
        obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp hmem
        exact hζ₈_notMem_K ⟨x, hx⟩
      · exact htop
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic _)]
    exact congrArg IntermediateField.toSubalgebra hI
  have h2_diff_KM : ((2 : ℕ) : 𝓞 M) ∈ differentIdeal (𝓞 K) (𝓞 M) := by
    rcases hζ₈_sq_cases with hpos | hneg
    · have hsq : hζ₈.toInteger ^ 2 = algebraMap (𝓞 K) (𝓞 M) iK := by
        apply RingOfIntegers.coe_injective
        rw [map_pow]
        change ζ₈ ^ 2 = algebraMap (𝓞 M) M (algebraMap (𝓞 K) (𝓞 M) iK)
        rw [← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 M) M,
          IsScalarTower.algebraMap_apply (𝓞 K) K M]
        exact hpos
      have hmem := TauCeti.natCast_mul_mem_differentIdeal_of_pow_eq (K := K) (L := M)
        hζ₈_gen hsq
      have hmul := Ideal.mul_mem_right (algebraMap (𝓞 K) (𝓞 M) (-iK)) _ hmem
      have hcalc : ((2 : ℕ) : 𝓞 M) * algebraMap (𝓞 K) (𝓞 M) iK * algebraMap (𝓞 K) (𝓞 M) (-iK) =
          ((2 : ℕ) : 𝓞 M) := by
        rw [mul_assoc, ← map_mul, show iK * (-iK) = 1 by linear_combination -hiK2, map_one,
          mul_one]
      rwa [hcalc] at hmul
    · have hsq : hζ₈.toInteger ^ 2 = algebraMap (𝓞 K) (𝓞 M) (-iK) := by
        apply RingOfIntegers.coe_injective
        rw [map_pow]
        change ζ₈ ^ 2 = algebraMap (𝓞 M) M (algebraMap (𝓞 K) (𝓞 M) (-iK))
        rw [← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 M) M,
          IsScalarTower.algebraMap_apply (𝓞 K) K M, map_neg]
        exact hneg
      have hmem := TauCeti.natCast_mul_mem_differentIdeal_of_pow_eq (K := K) (L := M)
        hζ₈_gen hsq
      have hmul := Ideal.mul_mem_right (algebraMap (𝓞 K) (𝓞 M) iK) _ hmem
      have hcalc : ((2 : ℕ) : 𝓞 M) * algebraMap (𝓞 K) (𝓞 M) (-iK) * algebraMap (𝓞 K) (𝓞 M) iK =
          ((2 : ℕ) : 𝓞 M) := by
        rw [mul_assoc, ← map_mul, show (-iK) * iK = 1 by linear_combination -hiK2, map_one,
          mul_one]
      rwa [hcalc] at hmul
  have hrel_KM : TauCeti.relDiscr (𝓞 K) (𝓞 M) = (abelianConductor K M).finitePart := by
    have h := X61.prime_degree_conductor (K := K) (L := M) Nat.prime_two hKMdeg
    simpa using h
  have hdvd_v4 : (abelianConductor K M).finitePart ∣ v.asIdeal ^ 4 := by
    rw [← hrel_KM, TauCeti.relDiscr_def, ← h4_eq_v4]
    have hle_diff : Ideal.span {((2 : ℕ) : 𝓞 M)} ≤ differentIdeal (𝓞 K) (𝓞 M) :=
      (Ideal.span_singleton_le_iff_mem _).mpr h2_diff_KM
    have hdiff_dvd : differentIdeal (𝓞 K) (𝓞 M) ∣
        (Ideal.span {((2 : ℕ) : 𝓞 K)}).map (algebraMap (𝓞 K) (𝓞 M)) := by
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
      exact Ideal.dvd_iff_le.mpr hle_diff
    have hnorm_dvd := map_dvd (Ideal.relNorm (𝓞 K)) hdiff_dvd
    have hrel_map : Ideal.relNorm (𝓞 K) ((Ideal.span {((2 : ℕ) : 𝓞 K)}).map
        (algebraMap (𝓞 K) (𝓞 M))) = Ideal.span {((4 : ℕ) : 𝓞 K)} := by
      rw [Ideal.relNorm_algebraMap (𝓞 M), ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 M) M, hKMdeg,
        Ideal.span_singleton_pow]
      norm_num
    rwa [hrel_map] at hnorm_dvd
  obtain ⟨m, hm4, hm_eq⟩ := hpow_of_dvd_vpow hdvd_v4
  have hinfKM : (abelianConductor K M).infinitePart = ∅ :=
    Marcus.Aux.ch8_x61_cond.abelianConductor_infinitePart_eq_empty_of_isUnramifiedAtInfinitePlaces
  have hm_eq4 : m = 4 := by
    by_contra hne4
    have hm3 : m ≤ 3 := by omega
    let 𝔪₃ : Modulus K := ⟨v.asIdeal ^ 3, pow_ne_zero 3 v.ne_bot, ∅⟩
    have hadm : IsAdmissibleModulus K M 𝔪₃ := by
      rw [isAdmissibleModulus_iff_abelianConductor_dvd, Modulus.dvd_iff, hm_eq, hinfKM]
      exact ⟨pow_dvd_pow v.asIdeal hm3, Finset.empty_subset _⟩
    have hle := Nat.card_le_card_of_surjective _ (rayClassArtinMap_surjective hadm)
    rw [IsGalois.card_aut_eq_finrank K M, hKMdeg, hray3] at hle
    norm_num at hle
  exact Modulus.ext (by rw [hm_eq, hm_eq4, ← h4_eq_v4]) hinfKM

/-- Using the integral element `γ = ((1 + i) / θ² - 1) / θ ∈ 𝓞 L` over `E = ℚ(θ)` with minimal
polynomial `X² + (θ³ - θ)X + (θ² - 1)` of discriminant `-θ²`, we have
`absNorm (differentIdeal (𝓞 E) (𝓞 L)) ∣ 4`. -/
private theorem absNorm_differentIdeal_fourthrt2_dvd_four
    {K E L : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Field L] [NumberField L]
    [Algebra K L] [Algebra E L] [IsScalarTower ℚ K L] [IsScalarTower ℚ E L]
    [Polynomial.IsSplittingField ℚ L f4]
    {iK : 𝓞 K} (hiK2 : iK ^ 2 = -1) {θ : 𝓞 E} (hminE : minpoly ℤ θ = X ^ 4 - 2)
    (hEdeg : Module.finrank ℚ E = 4) (hLdeg : Module.finrank ℚ L = 8)
    (hLEdeg : Module.finrank E L = 2) :
    (differentIdeal (𝓞 E) (𝓞 L)).absNorm ∣ 4 := by
  have hθ4 : θ ^ 4 = 2 := by
    have h0 := minpoly.aeval ℤ θ
    rw [hminE] at h0
    have h0' : θ ^ 4 - 2 = 0 := by simpa only [map_sub, map_pow, aeval_X, map_ofNat] using h0
    exact sub_eq_zero.mp h0'
  let θL : 𝓞 L := algebraMap (𝓞 E) (𝓞 L) θ
  have hθL4 : θL ^ 4 = 2 := by
    have h := congrArg (algebraMap (𝓞 E) (𝓞 L)) hθ4
    simpa only [map_pow, map_ofNat] using h
  have hθL4_coe : (θL : L) ^ 4 = 2 := by
    have h := congrArg (algebraMap (𝓞 L) L) hθL4
    simpa only [map_pow, map_ofNat, RingOfIntegers.coe_eq_algebraMap] using h
  have hθL_ne0 : (θL : L) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by decide)] at hθL4_coe; norm_num at hθL4_coe
  let iL : L := algebraMap K L (iK : K)
  have hiL2 : iL ^ 2 = -1 := by
    have h := congrArg (algebraMap (𝓞 K) K) hiK2
    have h' := congrArg (algebraMap K L) h
    simpa [iL] using h'
  have hiL_notMem_E : iL ∉ Set.range (algebraMap E L) := by
    rintro ⟨x, hx⟩
    have hx2 : x ^ 2 = -1 := by
      apply (algebraMap E L).injective
      rw [map_pow, hx, hiL2, map_neg, map_one]
    have hθE4 : (θ : E) ^ 4 = 2 := by
      have h := congrArg (algebraMap (𝓞 E) E) hθ4
      simpa only [map_pow, map_ofNat, RingOfIntegers.coe_eq_algebraMap] using h
    have hfacE : f4.map (algebraMap ℚ E) =
        (X - C (θ : E)) * (X - C (-(θ : E))) *
          (X - C (x * (θ : E))) * (X - C (-(x * (θ : E)))) := by
      simp only [f4, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_ofNat]
      have hCx : C (x ^ 2) = C (-1 : E) := congrArg C hx2
      have hCθ : C ((θ : E) ^ 4) = C (2 : E) := congrArg C hθE4
      simp only [map_pow, map_neg, map_one, map_ofNat] at hCx hCθ
      simp only [map_neg, map_mul]
      linear_combination (X ^ 2 * C (θ : E) ^ 2) * hCx - C (θ : E) ^ 4 * hCx + hCθ
    have hsplitsE : (f4.map (algebraMap ℚ E)).Splits := by
      rw [hfacE]
      exact (((Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)).mul
        (Polynomial.Splits.X_sub_C _)).mul (Polynomial.Splits.X_sub_C _)
    let gLE : L →ₐ[ℚ] E := Polynomial.IsSplittingField.lift L f4 hsplitsE
    have hle := LinearMap.finrank_le_finrank_of_injective (f := gLE.toLinearMap) gLE.injective
    omega
  let ζ : L := (1 + iL) / (θL : L) ^ 2
  have hζ_eq : ζ ^ 2 - (θL : L) ^ 2 * ζ + 1 = 0 := by
    dsimp [ζ]
    field_simp [hθL_ne0]
    linear_combination hiL2 - iL * hθL4_coe
  let γ_val : L := (ζ - 1) / (θL : L)
  have hγ_eq : γ_val ^ 2 + ((θL : L) ^ 3 - (θL : L)) * γ_val + ((θL : L) ^ 2 - 1) = 0 := by
    have hmul : (θL : L) ^ 2 * (γ_val ^ 2 + ((θL : L) ^ 3 - (θL : L)) * γ_val +
        ((θL : L) ^ 2 - 1)) = 0 := by
      have hζ_sub : (θL : L) * γ_val + 1 = ζ := by
        dsimp [γ_val]
        rw [mul_div_cancel₀ _ hθL_ne0, sub_add_cancel]
      have h := hζ_eq
      rw [← hζ_sub] at h
      clear_value γ_val
      linear_combination h + ((θL : L) * γ_val + 1) * hθL4_coe
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hθL_ne0)
  let bE : 𝓞 E := θ ^ 3 - θ
  let cE : 𝓞 E := θ ^ 2 - 1
  let gPoly : (𝓞 E)[X] := X ^ 2 + C bE * X + C cE
  let γ : 𝓞 L := ⟨γ_val, by
    have hint : IsIntegral (𝓞 E) γ_val := by
      refine ⟨gPoly, ?_, ?_⟩
      · dsimp [gPoly]
        have h1 : (X ^ 2 + C bE * X : (𝓞 E)[X]).Monic :=
          (monic_X_pow 2).add_of_left (by
            calc (C bE * X).degree ≤ (C bE).degree + X.degree := degree_mul_le _ _
              _ ≤ 0 + 1 := add_le_add degree_C_le (by rw [degree_X])
              _ < (X ^ 2 : (𝓞 E)[X]).degree := by rw [degree_X_pow]; norm_num)
        exact h1.add_of_left (by
          calc (C cE).degree ≤ 0 := degree_C_le
            _ < (X ^ 2 + C bE * X : (𝓞 E)[X]).degree := by
              rw [degree_add_eq_left_of_degree_lt]
              · rw [degree_X_pow]; norm_num
              · calc (C bE * X).degree ≤ (C bE).degree + X.degree := degree_mul_le _ _
                  _ ≤ 0 + 1 := add_le_add degree_C_le (by rw [degree_X])
                  _ < (X ^ 2 : (𝓞 E)[X]).degree := by rw [degree_X_pow]; norm_num)
      · simp only [gPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
          Polynomial.eval₂_X, Polynomial.eval₂_C]
        have hbL : algebraMap (𝓞 E) L bE = (θL : L) ^ 3 - (θL : L) := by
          rw [IsScalarTower.algebraMap_apply (𝓞 E) (𝓞 L) L]; simp [bE, θL]
        have hcL : algebraMap (𝓞 E) L cE = (θL : L) ^ 2 - 1 := by
          rw [IsScalarTower.algebraMap_apply (𝓞 E) (𝓞 L) L]; simp [cE, θL]
        rw [hbL, hcL]
        exact hγ_eq
    exact isIntegral_trans (R := ℤ) (A := 𝓞 E) γ_val hint⟩
  have hγ_notMem_E : (γ : L) ∉ Set.range (algebraMap E L) := by
    rintro ⟨x, hx⟩
    refine hiL_notMem_E ⟨(θ : E) ^ 2 * ((θ : E) * x + 1) - 1, ?_⟩
    rw [map_sub, map_mul, map_add, map_mul, map_pow, map_one, hx]
    have hθmap : algebraMap E L (θ : E) = (θL : L) := rfl
    rw [hθmap]
    change (θL : L) ^ 2 * ((θL : L) * ((ζ - 1) / (θL : L)) + 1) - 1 = iL
    rw [mul_div_cancel₀ _ hθL_ne0, sub_add_cancel]
    dsimp [ζ]
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hθL_ne0), add_sub_cancel_left]
  have hγ_gen_E : Algebra.adjoin E {algebraMap (𝓞 L) L γ} = ⊤ := by
    have hI : IntermediateField.adjoin E {(γ : L)} = ⊤ := by
      have := IntermediateField.isSimpleOrder_of_finrank_prime E L
        (show Nat.Prime (Module.finrank E L) by rw [hLEdeg]; exact Nat.prime_two)
      rcases eq_bot_or_eq_top (IntermediateField.adjoin E {(γ : L)}) with hbot | htop
      · exfalso
        have hmem : (γ : L) ∈ (⊥ : IntermediateField E L) := by
          rw [← hbot]; exact IntermediateField.mem_adjoin_simple_self E (γ : L)
        obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp hmem
        exact hγ_notMem_E ⟨x, hx⟩
      · exact htop
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic _)]
    exact congrArg IntermediateField.toSubalgebra hI
  have hγ_root_int : γ ^ 2 + (θL ^ 3 - θL) * γ + (θL ^ 2 - 1) = 0 := by
    apply RingOfIntegers.coe_injective
    simp only [map_add, map_mul, map_sub, map_pow, map_one, map_zero]
    exact hγ_eq
  have hderiv_mem : 2 * γ + (θL ^ 3 - θL) ∈ differentIdeal (𝓞 E) (𝓞 L) := by
    have hp0 : aeval γ gPoly = 0 := by
      simp only [gPoly, map_add, map_mul, map_pow, aeval_X, aeval_C, bE, cE, map_sub, map_one]
      exact hγ_root_int
    have hderiv := TauCeti.aeval_derivative_mem_differentIdeal_of_aeval_eq_zero
      (K := E) (L := L) hγ_gen_E hp0
    have hd : derivative gPoly = 2 * X + C bE := by
      dsimp only [gPoly]
      rw [derivative_add, derivative_add, derivative_X_pow, derivative_C_mul_X, derivative_C,
        add_zero]
      simp [map_ofNat]
    have hval : aeval γ (derivative gPoly) = 2 * γ + (θL ^ 3 - θL) := by
      rw [hd]
      simp only [map_add, map_mul, map_ofNat, aeval_X, aeval_C, bE, map_sub, map_pow]
      rfl
    rwa [hval] at hderiv
  have hderiv_sq : (2 * γ + (θL ^ 3 - θL)) ^ 2 = algebraMap (𝓞 E) (𝓞 L) (-(θ ^ 2)) := by
    rw [map_neg, map_pow]
    change (2 * γ + (θL ^ 3 - θL)) ^ 2 = -(θL ^ 2)
    linear_combination 4 * hγ_root_int + (θL ^ 2 - 2) * hθL4
  have hnorm_θ : (Algebra.norm ℤ θ).natAbs = 2 := by
    have hn := congrArg (fun x ↦ (Algebra.norm ℤ x).natAbs) hθ4
    rw [map_pow, Int.natAbs_pow,
      show (2 : 𝓞 E) = algebraMap ℤ (𝓞 E) 2 by simp,
      Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank E, hEdeg] at hn
    exact Nat.pow_left_injective (by decide : 4 ≠ 0) (by simpa using hn)
  have hnorm_E : (Algebra.norm ℤ (-(θ ^ 2))).natAbs = 4 := by
    rw [show -(θ ^ 2) = algebraMap ℤ (𝓞 E) (-1) * θ ^ 2 by simp,
      map_mul, map_pow, Int.natAbs_mul, Int.natAbs_pow, Algebra.norm_algebraMap,
      NumberField.RingOfIntegers.rank E, hEdeg, hnorm_θ]
    norm_num
  have hnorm_deriv : (Algebra.norm ℤ (2 * γ + (θL ^ 3 - θL))).natAbs = 4 := by
    have hnorm_lift : Algebra.norm ℤ (algebraMap (𝓞 E) (𝓞 L) (-(θ ^ 2))) =
        (Algebra.norm ℤ (-(θ ^ 2))) ^ 2 := by
      have hq : ((Algebra.norm ℤ (algebraMap (𝓞 E) (𝓞 L) (-(θ ^ 2))) : ℤ) : ℚ) =
          (((Algebra.norm ℤ (-(θ ^ 2))) ^ 2 : ℤ) : ℚ) := by
        rw [Int.cast_pow, Algebra.coe_norm_int, Algebra.coe_norm_int]
        change Algebra.norm ℚ (algebraMap (𝓞 L) L (algebraMap (𝓞 E) (𝓞 L) (-(θ ^ 2)))) =
          Algebra.norm ℚ (algebraMap (𝓞 E) E (-(θ ^ 2))) ^ 2
        rw [← IsScalarTower.algebraMap_apply (𝓞 E) (𝓞 L) L,
          IsScalarTower.algebraMap_apply (𝓞 E) E L,
          ← Algebra.norm_norm (R := ℚ) (S := E) (A := L),
          Algebra.norm_algebraMap, hLEdeg, map_pow]
      exact Int.cast_injective hq
    have hn := congrArg (fun x ↦ (Algebra.norm ℤ x).natAbs) hderiv_sq
    rw [map_pow, Int.natAbs_pow, hnorm_lift, Int.natAbs_pow, hnorm_E] at hn
    exact Nat.pow_left_injective two_ne_zero hn
  have h := Int.natCast_dvd.mp (Ideal.absNorm_dvd_norm_of_mem hderiv_mem)
  rwa [hnorm_deriv] at h

end Aux.ch8_x61_fourthrt2

/-! ### Main theorem for `X⁴ - 2` -/

open Aux.ch8_x61_cond Aux.ch8_x61_dihedral Aux.ch8_x61_fourthrt2

/-- **`X61`** (dihedral `D₈` extension `ℚ(∜2, i)`, norm limitation over `ℚ`, and ray class field
conductor hierarchy over `ℚ(i)`) — Marcus, Exercises 8.28–8.31 (pp. 175–176).

Let `K = ℚ(i)`, `M = ℚ(ζ₈)`, `E = ℚ(∜2)`, and `L` be a splitting field of `X⁴ - 2` over `ℚ`
with tower `ℚ ⊆ K ⊆ M ⊆ L`. Then:
1. `E/ℚ` is non-Galois of discriminant `−2048`.
2. `L/ℚ` has dihedral Galois group `Gal(L/ℚ) ≃* D₈` (`DihedralGroup 4`), idele-class norm group
   `raySubgroup ((8)·∞)`, and conductor `(8)·∞` over `ℚ`.
3. Over `K = ℚ(i)` (`discr K = -4`, `h_K = 1`):
   - `M = ℚ(ζ₈)` is quadratic over `K` with exact conductor `(4)`, `|RayClassGroup (4)| = 2`,
     and `M = rayClassField (4)`.
   - `L = ℚ(∜2, i)` is cyclic of degree `4` over `K` with exact conductor `(8)`,
     `|RayClassGroup (8)| = 8`, and sits strictly inside `rayClassField (8)` of index `2`. -/
theorem X61.dihedral_fourthrt2
    (K M E L : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Field E] [NumberField E] [Field L] [NumberField L]
    [Algebra K M] [Algebra M L] [Algebra K L]
    [IsScalarTower ℚ K M] [IsScalarTower ℚ M L] [IsScalarTower ℚ K L] [IsScalarTower K M L]
    [IsCyclotomicExtension {8} ℚ M]
    [Polynomial.IsSplittingField ℚ L (X ^ 4 - 2 : ℚ[X])]
    (iK : 𝓞 K) (hminK : minpoly ℤ iK = X ^ 2 + 1) (hgenK : Algebra.adjoin ℚ {(iK : K)} = ⊤)
    (θ : 𝓞 E) (hminE : minpoly ℤ θ = X ^ 4 - 2) (hgenE : Algebra.adjoin ℚ {(θ : E)} = ⊤) :
    let 𝔪₄ : Modulus K :=
      { finitePart := Ideal.span {((4 : ℕ) : 𝓞 K)}
        finitePart_ne_bot := by simp
        infinitePart := ∅ }
    let 𝔪₈ : Modulus K :=
      { finitePart := Ideal.span {((8 : ℕ) : 𝓞 K)}
        finitePart_ne_bot := by simp
        infinitePart := ∅ }
    ¬ IsGalois ℚ E ∧
    NumberField.discr E = -2048 ∧
    Nonempty (Gal(L/ℚ) ≃* DihedralGroup 4) ∧
    (ideleClassNormMap ℚ L :
      IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 ℚ) ℚ).range =
      raySubgroup (ratModulus 8 (by norm_num)) ∧
    abelianConductor ℚ L = ratModulus 8 (by norm_num) ∧
    NumberField.discr K = -4 ∧
    NumberField.classNumber K = 1 ∧
    Module.finrank K M = 2 ∧
    IsAbelianGalois K M ∧
    abelianConductor K M = 𝔪₄ ∧
    Nat.card (RayClassGroup 𝔪₄) = 2 ∧
    (∀ (ι : M →ₐ[K] SeparableClosure K), ι.fieldRange = rayClassField 𝔪₄) ∧
    Module.finrank K L = 4 ∧
    IsAbelianGalois K L ∧
    IsCyclic Gal(L/K) ∧
    abelianConductor K L = 𝔪₈ ∧
    Nat.card (RayClassGroup 𝔪₈) = 8 ∧
    ∀ (ι : L →ₐ[K] SeparableClosure K),
      ι.fieldRange < rayClassField 𝔪₈ ∧
      Module.finrank K (rayClassField 𝔪₈) = 2 * Module.finrank K ι.fieldRange := by
  classical
  intro 𝔪₄ 𝔪₈
  -- Basic invariants of `K = ℚ(i)`, `M = ℚ(ζ₈)`, `E = ℚ(∜2)`, and `L`.
  have hKdeg : Module.finrank ℚ K = 2 :=
    TauCeti.NumberField.GaussianRationals.finrank_eq_two hminK hgenK
  have hKdiscr : NumberField.discr K = -4 :=
    TauCeti.NumberField.GaussianRationals.discr_eq_neg_four hminK hgenK
  have hKh1 : NumberField.classNumber K = 1 :=
    TauCeti.NumberField.GaussianRationals.classNumber_eq_one hminK hgenK
  have : IsTotallyComplex K :=
    TauCeti.NumberField.GaussianRationals.isTotallyComplex hminK
  have hiK2 : iK ^ 2 = -1 := TauCeti.NumberField.GaussianRationals.sq_eq_neg_one hminK
  have hMdeg : Module.finrank ℚ M = 4 := by
    rw [IsCyclotomicExtension.finrank (n := 8) M (Polynomial.cyclotomic.irreducible_rat (by norm_num))]
    decide
  have : IsAbelianGalois ℚ M := IsCyclotomicExtension.isAbelianGalois {8} ℚ M
  have hEdeg : Module.finrank ℚ E = 4 := finrank_fourthrt2 hminE hgenE
  have hEdiscr : NumberField.discr E = -2048 := discr_fourthrt2 hminE hgenE
  -- Galois group `Gal(L/ℚ) ≃* DihedralGroup 4`, `[L : ℚ] = 8`, `|Abelianization| = 4`.
  let eSplit : L ≃ₐ[ℚ] f4.SplittingField := Polynomial.IsSplittingField.algEquiv L f4
  have : IsGalois ℚ L := IsGalois.of_separable_splitting_field (p := f4) f4_separable
  obtain ⟨eGalS⟩ := nonempty_gal_mulEquiv_dihedralGroup4 TauCeti.hasGaloisLabel_X_pow_four_sub_two
  let eGal : Gal(L/ℚ) ≃* DihedralGroup 4 := (galEquivOfAlgEquiv eSplit).trans eGalS
  have hLdeg : Module.finrank ℚ L = 8 := by
    rw [← IsGalois.card_aut_eq_finrank ℚ L, Nat.card_congr eGal.toEquiv,
      Nat.card_eq_fintype_card, DihedralGroup.card]
  have hcardAb : Nat.card (Abelianization Gal(L/ℚ)) = 4 := by
    rw [natCard_abelianization_of_mulEquiv eGal, natCard_abelianization_dihedralGroup4]
  -- `E/ℚ` is not Galois: otherwise `f4` would split in `E`, forcing `8 ≤ 4`.
  have hminE_Q : minpoly ℚ (θ : E) = f4 := by
    have h1 := minpoly.isIntegrallyClosed_eq_field_fractions (R := ℤ) ℚ E θ.isIntegral
    rw [hminE] at h1
    simpa [f4] using h1
  have hEnotGal : ¬ IsGalois ℚ E := by
    intro hGalE
    have hsplitsE : (f4.map (algebraMap ℚ E)).Splits := by
      rw [← hminE_Q]
      exact hGalE.to_normal.splits (θ : E)
    let gLE : L →ₐ[ℚ] E := Polynomial.IsSplittingField.lift L f4 hsplitsE
    have hle : Module.finrank ℚ L ≤ Module.finrank ℚ E :=
      LinearMap.finrank_le_finrank_of_injective (f := gLE.toLinearMap) gLE.injective
    omega
  -- Norm limitation over `ℚ`: `N_{L/ℚ}(C_L) = N_{M/ℚ}(C_M) = raySubgroup ((8)·∞)` and `𝔣(L/ℚ) = (8)·∞`.
  let fM_Q : M →ₐ[ℚ] L := IsScalarTower.toAlgHom ℚ M L
  have hnorm_lim := range_ideleClassNormMap_eq_of_card_abelianization fM_Q
    (by rw [hcardAb, hMdeg])
  have hMnorm : (ideleClassNormMap ℚ M :
      IdeleClassGroup (𝓞 M) M →* IdeleClassGroup (𝓞 ℚ) ℚ).range =
      raySubgroup (ratModulus 8 (by norm_num)) :=
    range_ideleClassNormMap_eq_raySubgroup_ratModulus 8 M
  have hLnorm : (ideleClassNormMap ℚ L :
      IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 ℚ) ℚ).range =
      raySubgroup (ratModulus 8 (by norm_num)) := hnorm_lim.1.trans hMnorm
  have hLcond : abelianConductor ℚ L = ratModulus 8 (by norm_num) :=
    hnorm_lim.2.trans (abelianConductor_cyclotomic_eq_ratModulus 8 M (by decide) (by decide))
  -- Degrees and Galois structures over `K`.
  have hKMdeg : Module.finrank K M = 2 := by
    have ht := Module.finrank_mul_finrank ℚ K M
    rw [hKdeg, hMdeg] at ht
    omega
  have : Algebra.IsQuadraticExtension K M := ⟨hKMdeg⟩
  have : IsGalois K M := Algebra.IsQuadraticExtension.isGalois K M
  have hKMcyc : IsCyclic Gal(M/K) := isCyclic_of_prime_card (p := 2) (hp := ⟨Nat.prime_two⟩)
    ((IsGalois.card_aut_eq_finrank K M).trans hKMdeg)
  have : IsAbelianGalois K M := ⟨⟩
  have hKLdeg : Module.finrank K L = 4 := by
    have ht := Module.finrank_mul_finrank ℚ K L
    rw [hKdeg, hLdeg] at ht
    omega
  have : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  have : IsUnramifiedAtInfinitePlaces K M := NumberField.IsTotallyComplex.isUnramifiedAtInfinitePlaces
  have : IsUnramifiedAtInfinitePlaces K L := NumberField.IsTotallyComplex.isUnramifiedAtInfinitePlaces
  -- Embed `E →ₐ[ℚ] L` and prove `K(αL) = L` and `IsCyclic Gal(L/K)`.
  have hsplitsL : (f4.map (algebraMap ℚ L)).Splits := Polynomial.IsSplittingField.splits L f4
  obtain ⟨αL, hαL⟩ := Polynomial.Splits.exists_eval_eq_zero hsplitsL (by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap ℚ L).injective]
    have hdeg := f4_natDegree
    rw [Polynomial.degree_eq_natDegree (by rintro h; simp [h] at hdeg), hdeg]
    decide)
  have hαL_aeval : aeval αL f4 = 0 := by simpa [aeval_def, Polynomial.eval_map] using hαL
  let pbE : PowerBasis ℚ E := PowerBasis.ofAdjoinEqTop' θ.isIntegral_coe.tower_top hgenE
  have hpbE_gen : pbE.gen = (θ : E) :=
    PowerBasis.ofAdjoinEqTop'_gen θ.isIntegral_coe.tower_top hgenE
  let fE : E →ₐ[ℚ] L := pbE.lift αL (by rw [hpbE_gen, hminE_Q]; exact hαL_aeval)
  let _ : Algebra E L := fE.toAlgebra
  have : IsScalarTower ℚ E L := IsScalarTower.of_algebraMap_eq fun q ↦ (fE.commutes q).symm
  have hLEdeg : Module.finrank E L = 2 := by
    have ht := Module.finrank_mul_finrank ℚ E L
    rw [hEdeg, hLdeg] at ht
    omega
  have hαL4 : αL ^ 4 = 2 := by
    have h : αL ^ 4 - 2 = 0 := by simpa [f4, map_ofNat] using hαL_aeval
    exact sub_eq_zero.mp h
  obtain ⟨hαL_gen_K, hKLcyc⟩ :=
    isCyclic_fourthrt2_over_gaussian hiK2 hαL4 hKdeg hLdeg hKLdeg
  have : IsAbelianGalois K L := ⟨⟩
  -- Prime `v = (1 + iK)` of `𝓞 K`: `absNorm v = 2`, `(2) = v²`, `(4) = v⁴`, `(8) = v⁶`.
  have hpi_sq : (1 + iK) ^ 2 = 2 * iK := by linear_combination hiK2
  have hiK_unit : IsUnit iK := TauCeti.NumberField.GaussianRationals.isUnit hminK
  have h2_eq_pi2 : Ideal.span {((2 : ℕ) : 𝓞 K)} = Ideal.span {1 + iK} ^ 2 := by
    rw [Ideal.span_singleton_pow, hpi_sq]
    apply Ideal.span_singleton_eq_span_singleton.mpr
    exact ⟨hiK_unit.unit, by simp⟩
  have hpi_norm : (Ideal.span {1 + iK}).absNorm = 2 := by
    have h2n : (Ideal.span {((2 : ℕ) : 𝓞 K)}).absNorm = 4 := by
      rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank K, hKdeg]; norm_num
    rw [h2_eq_pi2, map_pow] at h2n
    exact Nat.pow_left_injective two_ne_zero (h2n.trans (by norm_num : 4 = 2 ^ 2))
  have hpi_prime : (Ideal.span {1 + iK}).IsPrime :=
    Ideal.isPrime_of_irreducible_absNorm (hpi_norm ▸ Nat.prime_iff.mp Nat.prime_two |>.irreducible)
  have hpi_ne_bot : Ideal.span {1 + iK} ≠ ⊥ := fun h ↦ by
    have := congrArg Ideal.absNorm h
    rw [hpi_norm, Ideal.absNorm_bot] at this
    omega
  let v : HeightOneSpectrum (𝓞 K) := ⟨Ideal.span {1 + iK}, hpi_prime, hpi_ne_bot⟩
  have h4_eq_v4 : Ideal.span {((4 : ℕ) : 𝓞 K)} = v.asIdeal ^ 4 := by
    have h : Ideal.span {((4 : ℕ) : 𝓞 K)} = Ideal.span {((2 : ℕ) : 𝓞 K)} ^ 2 := by
      rw [Ideal.span_singleton_pow]; norm_num
    rw [h, h2_eq_pi2, ← pow_mul]
  have h8_eq_v6 : Ideal.span {((8 : ℕ) : 𝓞 K)} = v.asIdeal ^ 6 := by
    have h : Ideal.span {((8 : ℕ) : 𝓞 K)} = Ideal.span {((2 : ℕ) : 𝓞 K)} ^ 3 := by
      rw [Ideal.span_singleton_pow]; norm_num
    rw [h, h2_eq_pi2, ← pow_mul]
  -- Compute ray class group orders for `v^k` (`k ≥ 3`).
  have hclK : Nat.card (ClassGroup (𝓞 K)) = 1 := by
    rw [Nat.card_eq_fintype_card]; exact hKh1
  have hray_vpow : ∀ k : ℕ, 3 ≤ k →
      Nat.card (RayClassGroup (⟨v.asIdeal ^ k, pow_ne_zero k v.ne_bot, ∅⟩ : Modulus K)) =
        2 ^ (k - 3) := by
    intro k hk
    let 𝔪k : Modulus K := ⟨v.asIdeal ^ k, pow_ne_zero k v.ne_bot, ∅⟩
    have hf := card_rayClassGroup_mul_index 𝔪k
    have hNk : 4 < 𝔪k.finitePart.absNorm := by
      change 4 < (v.asIdeal ^ k).absNorm
      rw [map_pow, hpi_norm]
      have h8 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      omega
    have hind : (unitsCongruenceSubgroup 𝔪k).index = 4 :=
      index_unitsCongruenceSubgroup_eq_four hKdeg hKdiscr 𝔪k hNk
    have hU : Nat.card (𝓞 K ⧸ 𝔪k.finitePart)ˣ = 2 ^ (k - 1) :=
      card_units_quotient_pow_pi v hpi_norm (by omega)
    rw [hind, hclK, hU, show 𝔪k.infinitePart = ∅ from rfl] at hf
    simp only [Finset.card_empty, pow_zero, mul_one, one_mul] at hf
    have hpow : 2 ^ (k - 1) = 2 ^ (k - 3) * 4 := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add, show k - 3 + 2 = k - 1 by omega]
    rw [hpow] at hf
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 4) hf
  have hcard_𝔪₄ : Nat.card (RayClassGroup 𝔪₄) = 2 := by
    have hmod_eq : 𝔪₄ = ⟨v.asIdeal ^ 4, pow_ne_zero 4 v.ne_bot, ∅⟩ := Modulus.ext h4_eq_v4 rfl
    rw [hmod_eq]
    simpa using hray_vpow 4 (by decide)
  have hcard_𝔪₈ : Nat.card (RayClassGroup 𝔪₈) = 8 := by
    have hmod_eq : 𝔪₈ = ⟨v.asIdeal ^ 6, pow_ne_zero 6 v.ne_bot, ∅⟩ := Modulus.ext h8_eq_v6 rfl
    rw [hmod_eq]
    simpa using hray_vpow 6 (by decide)
  have hpow_of_dvd_vpow : ∀ {I : Ideal (𝓞 K)} {n : ℕ}, I ∣ v.asIdeal ^ n →
      ∃ m ≤ n, I = v.asIdeal ^ m := by
    intro I n hdvd
    have hI0 : I ≠ ⊥ := fun h ↦ pow_ne_zero n v.ne_bot (by
      rw [h] at hdvd; exact zero_dvd_iff.mp hdvd)
    let e : HeightOneSpectrum (𝓞 K) → ℕ :=
      fun u ↦ (Associates.mk u.asIdeal).count (Associates.mk I).factors
    have honly : ∀ u : HeightOneSpectrum (𝓞 K), u.asIdeal ∣ I → u = v := by
      intro u hu
      have hdv : u.asIdeal ∣ v.asIdeal := u.prime.dvd_of_dvd_pow (dvd_trans hu hdvd)
      exact HeightOneSpectrum.ext (v.isMaximal.eq_of_le u.isPrime.ne_top (Ideal.le_of_dvd hdv)).symm
    have hsupp : Function.mulSupport (fun u : HeightOneSpectrum (𝓞 K) ↦ u.asIdeal ^ e u) ⊆
        ({v} : Finset (HeightOneSpectrum (𝓞 K))) := by
      intro u hu
      simp only [Function.mem_mulSupport, Finset.mem_coe, Finset.mem_singleton] at hu ⊢
      have hene : e u ≠ 0 := fun h ↦ hu (by simp [h])
      exact honly u ((Associates.count_ne_zero_iff_dvd hI0 u.irreducible).mp hene)
    have hIeq : I = v.asIdeal ^ e v := by
      have hfin := Ideal.finprod_heightOneSpectrum_factorization hI0
      rw [← hfin]
      change ∏ᶠ u : HeightOneSpectrum (𝓞 K), u.asIdeal ^ e u = v.asIdeal ^ e v
      rw [finprod_eq_finsetProd_of_mulSupport_subset _ hsupp, Finset.prod_singleton]
    have hle : e v ≤ n := by
      have hnorm := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
      rw [hIeq, map_pow, map_pow, hpi_norm] at hnorm
      exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hnorm
    exact ⟨e v, hle, hIeq⟩
  -- Step 1: `abelianConductor K M = 𝔪₄` and `M = rayClassField 𝔪₄`.
  have hcondKM : abelianConductor K M = 𝔪₄ :=
    conductor_cyclotomic8_over_gaussian hiK2 v h4_eq_v4 hKdeg hMdeg hKMdeg
      (by simpa using hray_vpow 3 (by decide)) hpow_of_dvd_vpow
  have hM_eq_ray4 : ∀ (ι : M →ₐ[K] SeparableClosure K), ι.fieldRange = rayClassField 𝔪₄ := by
    intro ι
    have hle : ι.fieldRange ≤ rayClassField 𝔪₄ := by
      rw [← isAdmissibleModulus_iff_le_rayClassField 𝔪₄ ι,
        isAdmissibleModulus_iff_abelianConductor_dvd, hcondKM]
    have hdeg_eq : Module.finrank K ι.fieldRange = Module.finrank K (rayClassField 𝔪₄) := by
      rw [← ι.equivFieldRange.toLinearEquiv.finrank_eq, hKMdeg, finrank_rayClassField, hcard_𝔪₄]
    exact IntermediateField.eq_of_le_of_finrank_eq hle hdeg_eq
  -- Step 2: `abelianConductor K L = 𝔪₈` via `6 ≤ k` (exponent of `RayClassGroup (v^5)`)
  -- and `k ≤ 6` (from `absNorm (differentIdeal (𝓞 E) (𝓞 L)) ∣ 4`).
  have hcondKL : abelianConductor K L = 𝔪₈ := by
    let αL_int : 𝓞 L := ⟨αL, ⟨f4Int, by change (X ^ 4 - 2 : ℤ[X]).Monic; monicity!,
      by simpa [f4, f4Int, aeval_def] using hαL_aeval⟩⟩
    have hαL_gen_sub : Algebra.adjoin K {algebraMap (𝓞 L) L αL_int} = ⊤ := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic _)]
      exact congrArg IntermediateField.toSubalgebra hαL_gen_K
    have h8_diff_KL : ((8 : ℕ) : 𝓞 L) ∈ differentIdeal (𝓞 K) (𝓞 L) := by
      have hpow : αL_int ^ 4 = algebraMap (𝓞 K) (𝓞 L) 2 := by
        apply RingOfIntegers.coe_injective
        simp only [map_ofNat, αL_int]
        exact hαL4
      have hmem := TauCeti.natCast_mul_mem_differentIdeal_of_pow_eq (K := K) (L := L)
        hαL_gen_sub hpow
      have h8eq : ((4 : ℕ) : 𝓞 L) * algebraMap (𝓞 K) (𝓞 L) 2 = ((8 : ℕ) : 𝓞 L) := by
        rw [map_ofNat, Nat.cast_ofNat]; norm_num
      rwa [h8eq] at hmem
    have hrel_KL_eq := relDiscr_eq_abelianConductor_mul_sq_of_cyclic_four
      (K := K) (M := M) (L := L) hKMdeg hKLdeg
    have hdvd_rel : (abelianConductor K L).finitePart ∣ TauCeti.relDiscr (𝓞 K) (𝓞 L) := by
      rw [hrel_KL_eq]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ two_ne_zero) _
    have hrel_dvd_v24 : TauCeti.relDiscr (𝓞 K) (𝓞 L) ∣ v.asIdeal ^ 24 := by
      rw [TauCeti.relDiscr_def]
      have hdiff_dvd : differentIdeal (𝓞 K) (𝓞 L) ∣
          (Ideal.span {((8 : ℕ) : 𝓞 K)}).map (algebraMap (𝓞 K) (𝓞 L)) := by
        rw [Ideal.map_span, Set.image_singleton, map_natCast]
        exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h8_diff_KL)
      have hnorm_dvd := map_dvd (Ideal.relNorm (𝓞 K)) hdiff_dvd
      have hrel_map : Ideal.relNorm (𝓞 K) ((Ideal.span {((8 : ℕ) : 𝓞 K)}).map
          (algebraMap (𝓞 K) (𝓞 L))) = v.asIdeal ^ 24 := by
        rw [Ideal.relNorm_algebraMap (𝓞 L), ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L, hKLdeg,
          h8_eq_v6, ← pow_mul]
      rwa [hrel_map] at hnorm_dvd
    obtain ⟨k, -, hk_eq⟩ := hpow_of_dvd_vpow (dvd_trans hdvd_rel hrel_dvd_v24)
    have hinfKL : (abelianConductor K L).infinitePart = ∅ :=
      abelianConductor_infinitePart_eq_empty_of_isUnramifiedAtInfinitePlaces
    have h6_le_k : 6 ≤ k := by
      by_contra hlt6
      have hk5 : k ≤ 5 := by omega
      let 𝔪₅ : Modulus K := ⟨v.asIdeal ^ 5, pow_ne_zero 5 v.ne_bot, ∅⟩
      have hadm : IsAdmissibleModulus K L 𝔪₅ := by
        rw [isAdmissibleModulus_iff_abelianConductor_dvd, Modulus.dvd_iff, hk_eq, hinfKL]
        exact ⟨pow_dvd_pow v.asIdeal hk5, Finset.empty_subset _⟩
      have hsq1 : ∀ g : Gal(L/K), g ^ 2 = 1 := by
        intro g
        obtain ⟨c, rfl⟩ := rayClassArtinMap_surjective hadm g
        rw [← map_pow, sq_eq_one_rayClassGroup_pi_pow_five iK hminK hgenK v rfl c, map_one]
      obtain ⟨σ, hσ_gen⟩ := IsCyclic.exists_generator (α := Gal(L/K))
      have hcardG : Nat.card Gal(L/K) = 4 := (IsGalois.card_aut_eq_finrank K L).trans hKLdeg
      have hord4 : orderOf σ = 4 := by
        have htop : Subgroup.zpowers σ = ⊤ := eq_top_iff.mpr fun x _ ↦ hσ_gen x
        rw [← hcardG, ← Nat.card_zpowers, htop, Subgroup.card_top]
      have hle2 := orderOf_le_of_pow_eq_one (by decide : 0 < 2) (hsq1 σ)
      omega
    have hk_le_6 : k ≤ 6 := by
      have hdiff_EL_dvd4 : (differentIdeal (𝓞 E) (𝓞 L)).absNorm ∣ 4 :=
        absNorm_differentIdeal_fourthrt2_dvd_four hiK2 hminE hEdeg hLdeg hLEdeg
      have htowerE := NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
        E (𝓞 E) L (𝓞 L)
      rw [hEdiscr, hLEdeg] at htowerE
      have htowerK := NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
        K (𝓞 K) L (𝓞 L)
      rw [hKdiscr, hKLdeg] at htowerK
      have hdiff_K : (differentIdeal (𝓞 K) (𝓞 L)).absNorm = 2 ^ (4 + 2 * k) := by
        rw [← Ideal.absNorm_relNorm (𝓞 K), ← TauCeti.relDiscr_def, hrel_KL_eq, hcondKM,
          show 𝔪₄.finitePart = v.asIdeal ^ 4 from h4_eq_v4, hk_eq, map_mul, map_pow, map_pow,
          map_pow, hpi_norm, ← pow_mul, ← pow_add, mul_comm k 2]
      rw [hdiff_K] at htowerK
      have hdvd24 : 2 ^ (12 + 2 * k) ∣ 2 ^ 24 := by
        have h1 : (NumberField.discr L).natAbs ∣ 2 ^ 24 := by
          rw [htowerE]
          have h22 : ((-2048 : ℤ).natAbs ^ 2 : ℕ) = 2 ^ 22 := by norm_num
          rw [h22, show (2 ^ 24 : ℕ) = 4 * 2 ^ 22 by norm_num]
          exact mul_dvd_mul_right hdiff_EL_dvd4 _
        rw [htowerK] at h1
        have h8 : ((-4 : ℤ).natAbs ^ 4 : ℕ) = 2 ^ 8 := by norm_num
        rw [h8, ← pow_add, show 4 + 2 * k + 8 = 12 + 2 * k by omega] at h1
        exact h1
      have hle24 : 12 + 2 * k ≤ 24 :=
        (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd24
      omega
    have hk6 : k = 6 := by omega
    exact Modulus.ext (by rw [hk_eq, hk6, ← h8_eq_v6]) hinfKL
  refine ⟨hEnotGal, hEdiscr, ⟨eGal⟩, hLnorm, hLcond, hKdiscr, hKh1, hKMdeg, inferInstance,
    hcondKM, hcard_𝔪₄, hM_eq_ray4, hKLdeg, inferInstance, hKLcyc, hcondKL, hcard_𝔪₈, fun ι ↦ ?_⟩
  have hle : ι.fieldRange ≤ rayClassField 𝔪₈ := by
    rw [← isAdmissibleModulus_iff_le_rayClassField 𝔪₈ ι,
      isAdmissibleModulus_iff_abelianConductor_dvd, hcondKL]
  have hdeg_eq : Module.finrank K (rayClassField 𝔪₈) = 2 * Module.finrank K ι.fieldRange := by
    rw [← ι.equivFieldRange.toLinearEquiv.finrank_eq, hKLdeg, finrank_rayClassField, hcard_𝔪₈]
  have hlt : ι.fieldRange < rayClassField 𝔪₈ := by
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    rw [heq] at hdeg_eq
    have hpos : 0 < Module.finrank K (rayClassField 𝔪₈) := Module.finrank_pos
    omega
  exact ⟨hlt, hdeg_eq⟩

end Marcus
