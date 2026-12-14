/-
Copyright (c) 2026 Formalize Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Humphreys.Ch1.AutomorphismGroups2
import Humphreys.Ch4.AdjointEigenspaces15
import Humphreys.Ch4.StrongAdNilpotence16

/-! # Elementary automorphisms and their lifting along epimorphisms (Humphreys §16.1) -/

open LieAlgebra LieSubalgebra LieModule Module Submodule

noncomputable section

namespace HumphreysCh4

/-! ## §16.1 The group `E(L)` (p. 82) -/

section Sec16_1

variable {F : Type*} [Field F]

/-! ### Convenience lemmas for `HumphreysCh1.autGroup` -/

section AutGroupHelpers

variable {L : Type*} [LieRing L] [LieAlgebra F L]

@[simp]
lemma autGroupToLieEquiv_one :
    HumphreysCh1.autGroupToLieEquiv (1 : HumphreysCh1.autGroup F L) = LieEquiv.refl :=
  LieEquiv.ext fun _ => rfl

@[simp]
lemma autGroupToLieEquiv_mul_apply (g h : HumphreysCh1.autGroup F L) (x : L) :
    HumphreysCh1.autGroupToLieEquiv (g * h) x =
      HumphreysCh1.autGroupToLieEquiv g (HumphreysCh1.autGroupToLieEquiv h x) := by
  change ((g * h : HumphreysCh1.autGroup F L) : LinearMap.GeneralLinearGroup F L) • x = _
  rw [Subgroup.coe_mul, mul_smul]
  rfl

@[simp]
lemma autGroupToLieEquiv_inv (g : HumphreysCh1.autGroup F L) :
    HumphreysCh1.autGroupToLieEquiv g⁻¹ = (HumphreysCh1.autGroupToLieEquiv g).symm :=
  LieEquiv.ext fun _ => rfl

@[simp]
lemma autGroupToLieEquiv_lieEquivToAutGroup (φ : L ≃ₗ⁅F⁆ L) :
    HumphreysCh1.autGroupToLieEquiv (HumphreysCh1.lieEquivToAutGroup φ) = φ :=
  LieEquiv.ext fun _ => rfl

@[simp]
lemma lieEquivToAutGroup_autGroupToLieEquiv (g : HumphreysCh1.autGroup F L) :
    HumphreysCh1.lieEquivToAutGroup (HumphreysCh1.autGroupToLieEquiv g) = g := by
  apply Subtype.ext; apply Units.ext; apply LinearMap.ext; intro x; rfl

lemma lieEquivToAutGroup_trans (φ ψ : L ≃ₗ⁅F⁆ L) :
    HumphreysCh1.lieEquivToAutGroup (φ.trans ψ) =
      HumphreysCh1.lieEquivToAutGroup ψ * HumphreysCh1.lieEquivToAutGroup φ := by
  apply Subtype.ext; apply Units.ext; apply LinearMap.ext; intro x; rfl

lemma lieEquivToAutGroup_symm (φ : L ≃ₗ⁅F⁆ L) :
    HumphreysCh1.lieEquivToAutGroup φ.symm = (HumphreysCh1.lieEquivToAutGroup φ)⁻¹ := by
  apply Subtype.ext; apply Units.ext; apply LinearMap.ext; intro x; rfl

lemma map_autGroup_one (K : LieSubalgebra F L) :
    K.map (HumphreysCh1.autGroupToLieEquiv (1 : HumphreysCh1.autGroup F L)).toLieHom = K := by
  ext x; simp [LieSubalgebra.mem_map]

lemma map_autGroup_mul (K : LieSubalgebra F L) (g h : HumphreysCh1.autGroup F L) :
    K.map (HumphreysCh1.autGroupToLieEquiv (g * h)).toLieHom =
      (K.map (HumphreysCh1.autGroupToLieEquiv h).toLieHom).map
        (HumphreysCh1.autGroupToLieEquiv g).toLieHom := by
  ext x
  simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom, autGroupToLieEquiv_mul_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩

lemma map_autGroup_inv_eq_iff (K K' : LieSubalgebra F L) (g : HumphreysCh1.autGroup F L) :
    K.map (HumphreysCh1.autGroupToLieEquiv g⁻¹).toLieHom = K' ↔
      K = K'.map (HumphreysCh1.autGroupToLieEquiv g).toLieHom := by
  constructor
  · rintro rfl
    rw [← map_autGroup_mul, mul_inv_cancel, map_autGroup_one]
  · rintro rfl
    rw [← map_autGroup_mul, inv_mul_cancel, map_autGroup_one]

lemma finrank_map_autGroup (K : LieSubalgebra F L) (g : HumphreysCh1.autGroup F L) :
    Module.finrank F (K.map (HumphreysCh1.autGroupToLieEquiv g).toLieHom) = Module.finrank F K := by
  let e : K ≃ₗ[F] K.map (HumphreysCh1.autGroupToLieEquiv g).toLieHom :=
    { toFun := fun x => ⟨HumphreysCh1.autGroupToLieEquiv g x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨(HumphreysCh1.autGroupToLieEquiv g).symm y.1, by
        rcases y.2 with ⟨x, hx, hxy⟩
        rw [← hxy]; simpa using hx⟩
      left_inv := fun x => Subtype.ext ((HumphreysCh1.autGroupToLieEquiv g).symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext ((HumphreysCh1.autGroupToLieEquiv g).apply_symm_apply y.1)
      map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul _ c x.1) }
  exact e.finrank_eq.symm

lemma map_autGroup_inf (K₁ K₂ : LieSubalgebra F L) (g : HumphreysCh1.autGroup F L) :
    (K₁ ⊓ K₂).map (HumphreysCh1.autGroupToLieEquiv g).toLieHom =
      K₁.map (HumphreysCh1.autGroupToLieEquiv g).toLieHom ⊓
      K₂.map (HumphreysCh1.autGroupToLieEquiv g).toLieHom := by
  ext x
  simp only [LieSubalgebra.mem_map, LieSubalgebra.mem_inf, LieEquiv.coe_toLieHom]
  constructor
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨y, h1, rfl⟩, ⟨y, h2, rfl⟩⟩
  · rintro ⟨⟨y₁, hy₁, h1⟩, ⟨y₂, hy₂, h2⟩⟩
    have hy : y₁ = y₂ := (HumphreysCh1.autGroupToLieEquiv g).injective (h1.trans h2.symm)
    exact ⟨y₁, ⟨hy₁, hy ▸ hy₂⟩, h1⟩

end AutGroupHelpers

/-! ### Strongly ad-nilpotent elements and `E(L)` -/

/-- Every strongly ad-nilpotent element of a finite-dimensional Lie algebra over an algebraically
closed field of characteristic `0` is `ad`-nilpotent (Humphreys §15.1 & §16.1, p. 82). -/
theorem isNilpotent_ad_of_isStronglyAdNilpotent [CharZero F] [IsAlgClosed F]
    {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    {x : L} (hx : IsStronglyAdNilpotent F x) : IsNilpotent (ad F L x) := by
  rcases hx with ⟨y, a, ha, hxa⟩
  exact (lemma_15_1 (F := F) y).2.2.2 inferInstance a ha x hxa

/-- **The elementary automorphism group `E(L)`** (Humphreys §16.1, p. 82): the subgroup of
`Aut L` (and of `Int L`) generated by `exp (ad x)` for all `x ∈ N(L)`. -/
def elementaryAutGroup (F L : Type*) [Field F] [CharZero F] [IsAlgClosed F]
    [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] :
    Subgroup (HumphreysCh1.autGroup F L) :=
  letI : LieAlgebra ℚ L := TauCeti.ratLieAlgebra F L
  Subgroup.closure {g | ∃ (x : L) (hx : IsStronglyAdNilpotent F x),
    HumphreysCh1.lieEquivToAutGroup
      (TauCeti.expAd x (isNilpotent_ad_of_isStronglyAdNilpotent hx).exists_pow_apply_eq_zero) = g}

/-- Each generator `exp(ad x)` (`x ∈ N(L)`) belongs to `E(L)`. -/
theorem expAd_mem_elementaryAutGroup [CharZero F] [IsAlgClosed F]
    {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    (x : L) (hx : IsStronglyAdNilpotent F x) :
    letI : LieAlgebra ℚ L := TauCeti.ratLieAlgebra F L
    HumphreysCh1.lieEquivToAutGroup
      (TauCeti.expAd x (isNilpotent_ad_of_isStronglyAdNilpotent hx).exists_pow_apply_eq_zero) ∈
      elementaryAutGroup F L :=
  Subgroup.subset_closure ⟨x, hx, rfl⟩

/-- `E(L) ≤ Int L` (Humphreys §16.1, p. 82). -/
theorem elementaryAutGroup_le_innerAutSubgroup [CharZero F] [IsAlgClosed F]
    (L : Type*) [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] :
    elementaryAutGroup F L ≤ HumphreysCh1.innerAutSubgroup F L := by
  letI : LieAlgebra ℚ L := TauCeti.ratLieAlgebra F L
  rw [elementaryAutGroup, Subgroup.closure_le]
  rintro g ⟨x, hx, rfl⟩
  exact TauCeti.ofLinearEquiv_expAd_mem_intLieAlgebra x
    (isNilpotent_ad_of_isStronglyAdNilpotent hx)

/-- **`E(L)` is a normal subgroup of `Aut L`** (Humphreys §16.1, p. 82). -/
theorem elementaryAutGroup_normal [CharZero F] [IsAlgClosed F]
    (L : Type*) [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] :
    (elementaryAutGroup F L).Normal := by
  letI : LieAlgebra ℚ L := TauCeti.ratLieAlgebra F L
  refine ⟨fun g hg φ => ?_⟩
  have hconj : ∀ h ∈ elementaryAutGroup F L, φ * h * φ⁻¹ ∈ elementaryAutGroup F L := by
    intro h hh
    induction hh using Subgroup.closure_induction with
    | mem u hu =>
      rcases hu with ⟨x, hx, rfl⟩
      have hφx : IsStronglyAdNilpotent F (HumphreysCh1.autGroupToLieEquiv φ x) :=
        isStronglyAdNilpotent_map_equiv (HumphreysCh1.autGroupToLieEquiv φ) hx
      have heq : φ * HumphreysCh1.lieEquivToAutGroup
            (TauCeti.expAd x (isNilpotent_ad_of_isStronglyAdNilpotent hx).exists_pow_apply_eq_zero) *
            φ⁻¹ =
          HumphreysCh1.lieEquivToAutGroup
            (TauCeti.expAd (HumphreysCh1.autGroupToLieEquiv φ x)
              (isNilpotent_ad_of_isStronglyAdNilpotent hφx).exists_pow_apply_eq_zero) := by
        apply Subtype.ext; apply Units.ext; apply LinearMap.ext; intro z
        have hn := (isNilpotent_ad_of_isStronglyAdNilpotent hx).exists_pow_apply_eq_zero
        have hn' := (isNilpotent_ad_of_isStronglyAdNilpotent hφx).exists_pow_apply_eq_zero
        change HumphreysCh1.autGroupToLieEquiv φ
            (TauCeti.expAd x hn ((HumphreysCh1.autGroupToLieEquiv φ).symm z)) =
          TauCeti.expAd (HumphreysCh1.autGroupToLieEquiv φ x) hn' z
        have hm := (HumphreysCh1.autGroupToLieEquiv φ).toLieHom.map_expAd hn hn'
          ((HumphreysCh1.autGroupToLieEquiv φ).symm z)
        simpa using hm
      rw [heq]
      exact expAd_mem_elementaryAutGroup _ hφx
    | one => simp
    | mul a b _ _ ha hb =>
      have : φ * (a * b) * φ⁻¹ = (φ * a * φ⁻¹) * (φ * b * φ⁻¹) := by group
      rw [this]; exact mul_mem ha hb
    | inv a _ ha =>
      have : φ * a⁻¹ * φ⁻¹ = (φ * a * φ⁻¹)⁻¹ := by group
      rw [this]; exact inv_mem ha
  exact hconj g hg

/-- If `K ≤ L` is a subalgebra, then `N(K) ⊆ N(L)` (Humphreys §16.1, p. 82). -/
theorem isStronglyAdNilpotent_coe_of_subalgebra {L : Type*} [LieRing L] [LieAlgebra F L]
    (K : LieSubalgebra F L) {x : K} (hx : IsStronglyAdNilpotent F x) :
    IsStronglyAdNilpotent F (x : L) := by
  rcases hx with ⟨y, a, ha, hxa⟩
  exact ⟨y.1, a, ha, map_adGenEigenspace_le K.incl y a ⟨x, hxa, rfl⟩⟩

/-- **The subgroup `E(L; K) ≤ E(L)`** (Humphreys §16.1, p. 82): generated by `exp(ad_L x)` for
all `x ∈ N(K)`. -/
def elementaryAutSubgroup (F L : Type*) [Field F] [CharZero F] [IsAlgClosed F]
    [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] (K : LieSubalgebra F L) :
    Subgroup (HumphreysCh1.autGroup F L) :=
  letI : LieAlgebra ℚ L := TauCeti.ratLieAlgebra F L
  Subgroup.closure {g | ∃ (x : K) (hx : IsStronglyAdNilpotent F x),
    HumphreysCh1.lieEquivToAutGroup
      (TauCeti.expAd (x : L)
        (isNilpotent_ad_of_isStronglyAdNilpotent
          (isStronglyAdNilpotent_coe_of_subalgebra K hx)).exists_pow_apply_eq_zero) = g}

/-- `E(L; K) ≤ E(L)`. -/
theorem elementaryAutSubgroup_le [CharZero F] [IsAlgClosed F]
    {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] (K : LieSubalgebra F L) :
    elementaryAutSubgroup F L K ≤ elementaryAutGroup F L := by
  letI : LieAlgebra ℚ L := TauCeti.ratLieAlgebra F L
  rw [elementaryAutSubgroup, Subgroup.closure_le]
  rintro g ⟨x, hx, rfl⟩
  exact expAd_mem_elementaryAutGroup (x : L) (isStronglyAdNilpotent_coe_of_subalgebra K hx)

/-- Every element of `E(L; K)` stabilizes `K` (`σ(K) = K`). -/
theorem elementaryAutSubgroup_stabilizes [CharZero F] [IsAlgClosed F]
    {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] (K : LieSubalgebra F L)
    {σ : HumphreysCh1.autGroup F L} (hσ : σ ∈ elementaryAutSubgroup F L K) :
    K.map (HumphreysCh1.autGroupToLieEquiv σ).toLieHom = K := by
  letI : LieAlgebra ℚ L := TauCeti.ratLieAlgebra F L
  letI : LieAlgebra ℚ K := TauCeti.ratLieAlgebra F K
  induction hσ using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with ⟨x, hx, rfl⟩
    have hxK := isNilpotent_ad_of_isStronglyAdNilpotent hx
    have hxL := isNilpotent_ad_of_isStronglyAdNilpotent (isStronglyAdNilpotent_coe_of_subalgebra K hx)
    ext y
    simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom, autGroupToLieEquiv_lieEquivToAutGroup]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hcomm := K.incl.map_expAd hxK.exists_pow_apply_eq_zero hxL.exists_pow_apply_eq_zero ⟨z, hz⟩
      convert (TauCeti.expAd x hxK.exists_pow_apply_eq_zero ⟨z, hz⟩).2 using 1
      exact hcomm.symm
    · intro hy
      refine ⟨((TauCeti.expAd x hxK.exists_pow_apply_eq_zero).symm ⟨y, hy⟩ : K).1,
        ((TauCeti.expAd x hxK.exists_pow_apply_eq_zero).symm ⟨y, hy⟩).2, ?_⟩
      have hcomm := K.incl.map_expAd hxK.exists_pow_apply_eq_zero hxL.exists_pow_apply_eq_zero
        ((TauCeti.expAd x hxK.exists_pow_apply_eq_zero).symm ⟨y, hy⟩)
      refine hcomm.symm.trans ?_
      rw [LieEquiv.apply_symm_apply]
      rfl
  | one => exact map_autGroup_one K
  | mul a b _ _ ha hb => rw [map_autGroup_mul, hb, ha]
  | inv a _ ha => exact (map_autGroup_inv_eq_iff K K a).mpr ha.symm

/-- Every `σ' ∈ E(K)` is the restriction to `K` of some `σ ∈ E(L; K) ≤ E(L)`
(Humphreys §16.1, p. 82). -/
theorem elementaryAutSubgroup_restrict_surjective [CharZero F] [IsAlgClosed F]
    {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] (K : LieSubalgebra F L)
    {σ' : HumphreysCh1.autGroup F K} (hσ' : σ' ∈ elementaryAutGroup F K) :
    ∃ σ ∈ elementaryAutSubgroup F L K,
      ∀ x : K, HumphreysCh1.autGroupToLieEquiv σ (x : L) =
        (HumphreysCh1.autGroupToLieEquiv σ' x : L) := by
  letI : LieAlgebra ℚ L := TauCeti.ratLieAlgebra F L
  letI : LieAlgebra ℚ K := TauCeti.ratLieAlgebra F K
  induction hσ' using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with ⟨x, hx, rfl⟩
    have hxK := isNilpotent_ad_of_isStronglyAdNilpotent hx
    have hxL := isNilpotent_ad_of_isStronglyAdNilpotent (isStronglyAdNilpotent_coe_of_subalgebra K hx)
    refine ⟨HumphreysCh1.lieEquivToAutGroup (TauCeti.expAd (x : L) hxL.exists_pow_apply_eq_zero),
      Subgroup.subset_closure ⟨x, hx, rfl⟩, fun z => ?_⟩
    simp only [autGroupToLieEquiv_lieEquivToAutGroup]
    exact (K.incl.map_expAd hxK.exists_pow_apply_eq_zero hxL.exists_pow_apply_eq_zero z).symm
  | one => exact ⟨1, one_mem _, fun _ => rfl⟩
  | mul a b _ _ ha hb =>
    rcases ha with ⟨σa, hσa, ha_eq⟩
    rcases hb with ⟨σb, hσb, hb_eq⟩
    refine ⟨σa * σb, mul_mem hσa hσb, fun x => ?_⟩
    simp only [autGroupToLieEquiv_mul_apply, hb_eq x, ha_eq]
  | inv a _ ha =>
    rcases ha with ⟨σa, hσa, ha_eq⟩
    refine ⟨σa⁻¹, inv_mem hσa, fun x => ?_⟩
    have h := ha_eq ((HumphreysCh1.autGroupToLieEquiv a).symm x)
    simp only [LieEquiv.apply_symm_apply] at h
    simp only [autGroupToLieEquiv_inv]
    rw [← h, LieEquiv.symm_apply_apply]

/-- **Lemma 16.1** (Humphreys §16.1, p. 82): Let `φ : L → L'` be a Lie epimorphism
(`CharZero F`, `IsAlgClosed F`, finite dimensional). For every `σ' ∈ E(L')`, there exists
`σ ∈ E(L)` such that `φ ∘ σ = σ' ∘ φ`. -/
theorem lemma_16_1 [CharZero F] [IsAlgClosed F]
    {L L' : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    [LieRing L'] [LieAlgebra F L'] [FiniteDimensional F L']
    {φ : L →ₗ⁅F⁆ L'} (hφ : Function.Surjective φ)
    {σ' : HumphreysCh1.autGroup F L'} (hσ' : σ' ∈ elementaryAutGroup F L') :
    ∃ σ ∈ elementaryAutGroup F L,
      ∀ z : L, φ (HumphreysCh1.autGroupToLieEquiv σ z) =
        HumphreysCh1.autGroupToLieEquiv σ' (φ z) := by
  letI : LieAlgebra ℚ L := TauCeti.ratLieAlgebra F L
  letI : LieAlgebra ℚ L' := TauCeti.ratLieAlgebra F L'
  induction hσ' using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with ⟨x', hx', rfl⟩
    have hx'_img : x' ∈ φ '' stronglyAdNilpotentSet F L := by
      rw [map_stronglyAdNilpotentSet_of_surjective hφ]; exact hx'
    rcases hx'_img with ⟨x, hx, rfl⟩
    have hxL := isNilpotent_ad_of_isStronglyAdNilpotent hx
    have hxL' := isNilpotent_ad_of_isStronglyAdNilpotent hx'
    refine ⟨HumphreysCh1.lieEquivToAutGroup (TauCeti.expAd x hxL.exists_pow_apply_eq_zero),
      expAd_mem_elementaryAutGroup x hx, fun z => ?_⟩
    simp only [autGroupToLieEquiv_lieEquivToAutGroup]
    exact φ.map_expAd hxL.exists_pow_apply_eq_zero hxL'.exists_pow_apply_eq_zero z
  | one => exact ⟨1, one_mem _, fun _ => rfl⟩
  | mul a b _ _ ha hb =>
    rcases ha with ⟨σa, hσa, ha_eq⟩
    rcases hb with ⟨σb, hσb, hb_eq⟩
    refine ⟨σa * σb, mul_mem hσa hσb, fun z => ?_⟩
    simp only [autGroupToLieEquiv_mul_apply, ha_eq, hb_eq]
  | inv a _ ha =>
    rcases ha with ⟨σa, hσa, ha_eq⟩
    refine ⟨σa⁻¹, inv_mem hσa, fun z => ?_⟩
    have h := ha_eq ((HumphreysCh1.autGroupToLieEquiv σa).symm z)
    simp only [LieEquiv.apply_symm_apply] at h
    simp only [autGroupToLieEquiv_inv]
    rw [h, LieEquiv.symm_apply_apply]


/-- Adjoining zero leaves the generated group unchanged, since its exponential is the identity.
The right-hand side uses only elements of the printed set `N(L)`. -/
theorem elementaryAutGroup_eq_closure_eigenvalueSet [CharZero F] [IsAlgClosed F]
    (L : Type*) [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] :
    letI : LieAlgebra ℚ L := TauCeti.ratLieAlgebra F L
    elementaryAutGroup F L = Subgroup.closure {g | ∃ (x : L)
      (hx : IsStronglyAdNilpotent F x), x ∈ stronglyAdNilpotentEigenvalueSet F L ∧
      HumphreysCh1.lieEquivToAutGroup
        (TauCeti.expAd x (isNilpotent_ad_of_isStronglyAdNilpotent hx).exists_pow_apply_eq_zero) = g} := by
  letI : LieAlgebra ℚ L := TauCeti.ratLieAlgebra F L
  apply le_antisymm
  · rw [elementaryAutGroup, Subgroup.closure_le]
    rintro _ ⟨x, hx, rfl⟩
    by_cases h : x = 0
    · subst x
      have he : HumphreysCh1.lieEquivToAutGroup
          (TauCeti.expAd (0 : L) (isNilpotent_ad_of_isStronglyAdNilpotent hx).exists_pow_apply_eq_zero) = 1 := by
        apply Subtype.ext; apply Units.ext; apply LinearMap.ext; intro z
        exact TauCeti.expAd_apply_of_lie_eq_zero
          (isNilpotent_ad_of_isStronglyAdNilpotent hx).exists_pow_apply_eq_zero (zero_lie z)
      rw [he]
      exact one_mem _
    · have hmem : x ∈ stronglyAdNilpotentSet F L := hx
      rw [stronglyAdNilpotentSet_eq_insert_zero] at hmem
      exact Subgroup.subset_closure ⟨x, hx, (Set.mem_insert_iff.mp hmem).resolve_left h, rfl⟩
  · rw [Subgroup.closure_le]
    rintro _ ⟨x, hx, _, rfl⟩
    exact expAd_mem_elementaryAutGroup x hx

end Sec16_1

end HumphreysCh4
