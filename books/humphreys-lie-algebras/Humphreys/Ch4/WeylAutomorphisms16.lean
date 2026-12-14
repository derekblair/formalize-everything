/-
Copyright (c) 2026 Formalize Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Humphreys.Ch4.ElementaryAutomorphisms16
import Humphreys.Ch4.StandardBorel16
import TauCeti.Algebra.Lie.Sl2.Weyl.Cartan
import TauCeti.LinearAlgebra.RootSystem.Weyl.Bases

/-!
# Weyl representatives and conjugacy of standard Borel subalgebras

An elementary automorphism realizes each Weyl reflection. Weyl group
transitivity on bases then proves the conjugacy assertion of Lemma 16.3C.
-/

open LieAlgebra LieSubalgebra LieModule Module Submodule
noncomputable section
namespace HumphreysCh4
variable {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]
/-- The Weyl automorphism of an `sl₂` triple belongs to the elementary group (Humphreys §16.3, p. 84). -/
theorem weylAut_mem_elementaryAutGroup {L : Type*} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] [LieAlgebra.IsKilling F L]
    {h e f : L} (t : IsSl2Triple h e f)
    (he : IsNilpotent (ad F L e)) (hf : IsNilpotent (ad F L f)) :
    letI : LieAlgebra ℚ L := TauCeti.ratLieAlgebra F L
    HumphreysCh1.lieEquivToAutGroup
      (TauCeti.weylAut t he.exists_pow_apply_eq_zero hf.exists_pow_apply_eq_zero) ∈
      elementaryAutGroup F L := by
  let : LieAlgebra ℚ L := TauCeti.ratLieAlgebra F L
  have heN : IsStronglyAdNilpotent F e := by
    refine ⟨h, 2, two_ne_zero, ?_⟩
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨1, ?_⟩
    simp only [pow_one, LinearMap.sub_apply, ad_apply, LinearMap.smul_apply, one_apply_eq_self]
    have := t.lie_h_e_nsmul
    rw [← Nat.cast_smul_eq_nsmul F] at this
    simpa using sub_eq_zero.mpr this
  have hnfN : IsStronglyAdNilpotent F (-f) := by
    refine ⟨h, -2, neg_ne_zero.mpr two_ne_zero, ?_⟩
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨1, ?_⟩
    simp only [pow_one, LinearMap.sub_apply, ad_apply, LinearMap.smul_apply, one_apply_eq_self]
    have := t.lie_h_f_nsmul
    rw [← Nat.cast_smul_eq_nsmul F] at this
    rw [lie_neg, this, neg_neg, neg_smul, smul_neg, neg_neg]
    norm_num
  have hmul : HumphreysCh1.lieEquivToAutGroup
      (TauCeti.weylAut t he.exists_pow_apply_eq_zero hf.exists_pow_apply_eq_zero) =
      HumphreysCh1.lieEquivToAutGroup (TauCeti.expAd e he.exists_pow_apply_eq_zero) *
      HumphreysCh1.lieEquivToAutGroup (TauCeti.expAd (-f)
        (isNilpotent_ad_of_isStronglyAdNilpotent hnfN).exists_pow_apply_eq_zero) *
      HumphreysCh1.lieEquivToAutGroup (TauCeti.expAd e he.exists_pow_apply_eq_zero) := by
    apply Subtype.ext; apply Units.ext; apply LinearMap.ext; intro y
    change TauCeti.weylAut t he.exists_pow_apply_eq_zero hf.exists_pow_apply_eq_zero y = _
    rw [TauCeti.weylAut_apply]
    rfl
  rw [hmul]
  exact mul_mem (mul_mem (expAd_mem_elementaryAutGroup e heN)
    (expAd_mem_elementaryAutGroup (-f) hnfN)) (expAd_mem_elementaryAutGroup e heN)

/-- Every Weyl group element `w ∈ W` is realized by an automorphism `σ ∈ E(L)` normalizing `H`
and mapping `L_α` to `L_{w α}`. -/
theorem exists_mem_elementaryAutGroup_weylGroup {L : Type*} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] [LieAlgebra.IsKilling F L]
    (H : LieSubalgebra F L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L]
    (w : (IsKilling.rootSystem H).weylGroup) :
    ∃ σ ∈ elementaryAutGroup F L,
      (∀ h : H, HumphreysCh1.autGroupToLieEquiv σ (h : L) =
        ((w⁻¹ : (IsKilling.rootSystem H).weylGroup).1.coweightEquiv h : L)) ∧
      (∀ α : H.root, ∀ x ∈ rootSpace H ((α : Weight F H L) : H → F),
        HumphreysCh1.autGroupToLieEquiv σ x ∈
          rootSpace H ((((IsKilling.rootSystem H).weylGroupToPerm w α : H.root) : Weight F H L) : H → F)) := by
  let : LieAlgebra ℚ L := TauCeti.ratLieAlgebra F L
  suffices ∀ (w : (IsKilling.rootSystem H).Aut) (hw : w ∈ (IsKilling.rootSystem H).weylGroup),
      ∃ σ ∈ elementaryAutGroup F L,
        (∀ h : H, HumphreysCh1.autGroupToLieEquiv σ (h : L) =
          (w⁻¹.coweightEquiv h : L)) ∧
        (∀ α : H.root, ∀ x ∈ rootSpace H ((α : Weight F H L) : H → F),
          HumphreysCh1.autGroupToLieEquiv σ x ∈
            rootSpace H ((((IsKilling.rootSystem H).weylGroupToPerm ⟨w, hw⟩ α : H.root) : Weight F H L) : H → F)) from
    this w.1 w.2
  intro w hw
  induction hw using RootPairing.weylGroup.induction with
  | mem i =>
    have hα : (i : Weight F H L).IsNonZero := H.isNonZero_coe_root i
    obtain ⟨h, e, f, t, heα, hfα⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
    have he := LieAlgebra.isNilpotent_ad_of_mem_rootSpace H (χ := (i : Weight F H L)) hα heα
    have hf := LieAlgebra.isNilpotent_ad_of_mem_rootSpace H (χ := -(i : Weight F H L)) hα.neg hfα
    refine ⟨HumphreysCh1.lieEquivToAutGroup
      (TauCeti.weylAut t he.exists_pow_apply_eq_zero hf.exists_pow_apply_eq_zero),
      weylAut_mem_elementaryAutGroup t he hf, fun y => ?_, fun α x hx => ?_⟩
    · simp only [autGroupToLieEquiv_lieEquivToAutGroup]
      rw [t.weylAut_apply_coe_of_mem_rootSpace he.exists_pow_apply_eq_zero
        hf.exists_pow_apply_eq_zero heα hfα y]
      have hinv : (RootPairing.Equiv.reflection (IsKilling.rootSystem H) i)⁻¹ =
          RootPairing.Equiv.reflection (IsKilling.rootSystem H) i := by
        exact RootPairing.Equiv.reflection_inv (IsKilling.rootSystem H) i
      rw [hinv]
      rfl
    · simp only [autGroupToLieEquiv_lieEquivToAutGroup]
      have hmem := TauCeti.weylAut_mem_rootSpace t heα hfα hα hx
      have hwt_eq : ((α : Weight F H L) : H → F) -
          (α : Weight F H L) (IsKilling.coroot (i : Weight F H L)) • ((i : Weight F H L) : H → F) =
          (((IsKilling.rootSystem H).weylGroupToPerm
            ⟨RootPairing.Equiv.reflection (IsKilling.rootSystem H) i,
              RootPairing.reflection_mem_weylGroup _ i⟩ α : H.root) : Weight F H L) := by
        ext y
        have h1 : (IsKilling.rootSystem H).root
            ((IsKilling.rootSystem H).reflectionPerm i α) =
            (IsKilling.rootSystem H).reflection i ((IsKilling.rootSystem H).root α) :=
          RootPairing.root_reflectionPerm (IsKilling.rootSystem H) i α
        have h2 := LinearMap.congr_fun h1 y
        simp only [IsKilling.rootSystem_root_apply, RootPairing.reflection_apply,
          LinearMap.sub_apply, LinearMap.smul_apply, Weight.toLinear_apply] at h2
        exact h2.symm
      rwa [← hwt_eq]
  | one =>
    refine ⟨1, one_mem _, fun y => by simp, fun α x hx => ?_⟩
    simpa using hx
  | mul x z hx_mem hz_mem ihx ihz =>
    rcases ihx with ⟨σx, hσx, hxh, hxr⟩
    rcases ihz with ⟨σz, hσz, hzh, hzr⟩
    refine ⟨σx * σz, mul_mem hσx hσz, fun y => ?_, fun α u hu => ?_⟩
    · simp only [autGroupToLieEquiv_mul_apply, hzh y, hxh]
      rw [mul_inv_rev, RootPairing.Equiv.mul_eq_comp, RootPairing.Equiv.coweightEquiv_comp_toLin,
        LinearEquiv.trans_apply]
    · simp only [autGroupToLieEquiv_mul_apply]
      have h1 := hzr α u hu
      have h2 := hxr _ _ h1
      have hperm : (IsKilling.rootSystem H).weylGroupToPerm ⟨x * z, mul_mem hx_mem hz_mem⟩ α =
          (IsKilling.rootSystem H).weylGroupToPerm ⟨x, hx_mem⟩
            ((IsKilling.rootSystem H).weylGroupToPerm ⟨z, hz_mem⟩ α) := by
        change (IsKilling.rootSystem H).weylGroupToPerm
            (⟨x, hx_mem⟩ * ⟨z, hz_mem⟩) α = _
        rw [map_mul, Equiv.Perm.mul_apply]
      rwa [hperm]

/-- **Lemma 16.3C** (Humphreys §16.3, p. 84): Let `L` be a finite-dimensional semisimple Lie
algebra (`CharZero F`, `IsAlgClosed F`), `H` a CSA of `L`.
1. For every base `b` of `IsKilling.rootSystem H`, the standard Borel `B(b) = H + N(b)` is a
   Borel subalgebra of `L`.
2. All standard Borel subalgebras relative to `H` are conjugate under `E(L)`. -/
theorem lemma_16_3C {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    [LieAlgebra.IsKilling F L]
    (H : LieSubalgebra F L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L] :
    (∀ b : (IsKilling.rootSystem H).Base, IsBorelSubalgebra (TauCeti.borelSubalgebra H b)) ∧
    (∀ b₁ b₂ : (IsKilling.rootSystem H).Base,
      ∃ σ ∈ elementaryAutGroup F L,
        (TauCeti.borelSubalgebra H b₁).map (HumphreysCh1.autGroupToLieEquiv σ).toLieHom =
          TauCeti.borelSubalgebra H b₂) := by
  classical
  have hB_borel := isBorelSubalgebra_standard H
  refine ⟨hB_borel, fun b₁ b₂ => ?_⟩
  obtain ⟨w, hw, -⟩ := b₁.existsUnique_map_eq b₂
  have hmaps := (TauCeti.map_eq_iff_mapsTo_posRoots (b := b₁) (b' := b₂) (w := w)).mp hw
  obtain ⟨σ, hσ, hσH, hσrt⟩ := exists_mem_elementaryAutGroup_weylGroup H w
  refine ⟨σ, hσ, ?_⟩
  have hle : (TauCeti.borelSubalgebra H b₁).map (HumphreysCh1.autGroupToLieEquiv σ).toLieHom ≤
      TauCeti.borelSubalgebra H b₂ := by
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ (TauCeti.borelSubalgebra H b₁).toSubmodule at hx
    rw [TauCeti.borelSubalgebra_toSubmodule, Submodule.mem_sup] at hx
    rcases hx with ⟨h, hh, n, hn, rfl⟩
    rw [map_add]
    refine (TauCeti.borelSubalgebra H b₂).add_mem ?_ ?_
    · change (HumphreysCh1.autGroupToLieEquiv σ) (⟨h, hh⟩ : H) ∈ _
      rw [hσH]
      exact TauCeti.le_borelSubalgebra H b₂ (Subtype.prop _)
    · have hn' : n ∈ ⨆ α : TauCeti.posRoots (IsKilling.rootSystem H) b₁,
          (rootSpace H ((α : H.root) : H → F)).toSubmodule := by
        have := (TauCeti.mem_positiveNilradical H b₁ n).mp hn
        rw [TauCeti.rootSpaceSpan_eq_iSup, ← LieSubmodule.mem_toSubmodule,
          LieSubmodule.iSup_toSubmodule] at this
        exact this
      refine Submodule.iSup_induction
        (p := fun α : TauCeti.posRoots (IsKilling.rootSystem H) b₁ =>
          (rootSpace H ((α : H.root) : H → F)).toSubmodule)
        (motive := fun u => HumphreysCh1.autGroupToLieEquiv σ u ∈ TauCeti.borelSubalgebra H b₂)
        hn' (fun α u hu => ?_) (by simp)
        (fun _ _ h1 h2 => by rw [map_add]; exact (TauCeti.borelSubalgebra H b₂).add_mem h1 h2)
      exact TauCeti.positiveNilradical_le_borelSubalgebra H b₂
        (TauCeti.mem_positiveNilradical_of_mem_rootSpace H b₂ (hmaps α.2) (hσrt α.1 u hu))
  have hB1' := isBorelSubalgebra_map_equiv (HumphreysCh1.autGroupToLieEquiv σ) (hB_borel b₁)
  exact hB1'.2 _ (hB_borel b₂).1 hle

end HumphreysCh4
