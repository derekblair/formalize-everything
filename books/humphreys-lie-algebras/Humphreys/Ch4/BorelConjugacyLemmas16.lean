/-
Copyright (c) 2026 Formalize Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Humphreys.Ch4.SolvableConjugacy16
import Humphreys.Ch4.WeylAutomorphisms16

/-! # Borel and Cartan conjugacy lemmas for Humphreys §16.4 -/

open LieAlgebra LieSubalgebra LieModule Module Submodule
noncomputable section
namespace HumphreysCh4

variable {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]
variable {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]

/-- Two Cartan subalgebras of the ambient algebra contained in a solvable
subalgebra are conjugate by an elementary automorphism stabilizing that subalgebra. -/
theorem exists_elementaryAutSubgroup_map_cartan (B : LieSubalgebra F L)
    [LieAlgebra.IsSolvable B] (H H' : LieSubalgebra F L)
    (hH : H.IsCartanSubalgebra) (hH' : H'.IsCartanSubalgebra) (hHB : H ≤ B) (hH'B : H' ≤ B) :
    ∃ σ ∈ elementaryAutSubgroup F L B, H.map (HumphreysCh1.autGroupToLieEquiv σ).toLieHom = H' := by
  obtain ⟨τ', hτ', hτ'_eq⟩ := theorem_16_2 (H.comap B.incl) (H'.comap B.incl)
    (isCartanSubalgebra_comap_of_le B H hHB hH)
    (isCartanSubalgebra_comap_of_le B H' hH'B hH')
  obtain ⟨τ, hτB, hτ_res⟩ := elementaryAutSubgroup_restrict_surjective B hτ'
  refine ⟨τ, hτB, ?_⟩
  ext z
  simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [hτ_res ⟨w, hHB hw⟩]
    have hmem : HumphreysCh1.autGroupToLieEquiv τ' ⟨w, hHB hw⟩ ∈ H'.comap B.incl := by
      rw [← hτ'_eq]; exact ⟨⟨w, hHB hw⟩, hw, rfl⟩
    exact hmem
  · intro hz
    have hz' : (⟨z, hH'B hz⟩ : B) ∈ H'.comap B.incl := hz
    rw [← hτ'_eq] at hz'
    rcases hz' with ⟨⟨w, hwB⟩, hw, hwz⟩
    refine ⟨w, hw, ?_⟩
    rw [hτ_res ⟨w, hwB⟩]
    exact congrArg Subtype.val hwz

/-- An elementary conjugacy between the images of two Borels in the quotient
by the radical lifts to an elementary conjugacy of the original Borels. -/
theorem conjugate_borels_of_conjugate_mod_radical (B₁ B₂ : LieSubalgebra F L)
    (hB₁ : IsBorelSubalgebra B₁) (hB₂ : IsBorelSubalgebra B₂)
    {σ' : HumphreysCh1.autGroup F (L ⧸ radical F L)}
    (hσ' : σ' ∈ elementaryAutGroup F (L ⧸ radical F L))
    (hσ'_eq : (B₁.map (radical F L).mkQ).map (HumphreysCh1.autGroupToLieEquiv σ').toLieHom =
      B₂.map (radical F L).mkQ) :
    ∃ σ ∈ elementaryAutGroup F L, B₁.map (HumphreysCh1.autGroupToLieEquiv σ).toLieHom = B₂ := by
  let φ := (radical F L).mkQ
  obtain ⟨σ, hσ, hσφ⟩ := lemma_16_1 (radical F L).surjective_mkQ hσ'
  refine ⟨σ, hσ, ?_⟩
  obtain ⟨_, e, he_map, _⟩ := lemma_16_3B (F := F) (L := L)
  have heq : (B₁.map (HumphreysCh1.autGroupToLieEquiv σ).toLieHom).map φ = B₂.map φ := by
    refine Eq.trans ?_ hσ'_eq
    ext y
    simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨φ x, ⟨x, hx, rfl⟩, (hσφ x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, hσφ x⟩
  have hB := isBorelSubalgebra_map_equiv (HumphreysCh1.autGroupToLieEquiv σ) hB₁
  have hpair : e ⟨_, hB⟩ = e ⟨B₂, hB₂⟩ := by
    apply Subtype.ext
    simpa only [he_map] using heq
  exact congrArg Subtype.val (e.injective hpair)

omit [IsAlgClosed F] in
/-- A Lie automorphism stabilizing a split Cartan subalgebra permutes its
standard Borel subalgebras. -/
theorem exists_map_standardBorel_of_normalizes_cartan [LieAlgebra.IsKilling F L]
    (H : LieSubalgebra F L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L]
    (φ : L ≃ₗ⁅F⁆ L) (hσH : H.map φ.toLieHom = H) (b₀ : (IsKilling.rootSystem H).Base) :
    ∃ b : (IsKilling.rootSystem H).Base,
      (TauCeti.borelSubalgebra H b₀).map φ.toLieHom = TauCeti.borelSubalgebra H b := by
  classical
  let eH : H ≃ₗ[F] H :=
    { toFun := fun h => ⟨φ h.1, hσH.le (show φ h.1 ∈ H.map φ.toLieHom from ⟨h.1, h.2, rfl⟩)⟩
      invFun := fun h => ⟨φ.symm h.1, by
        have hh : h.1 ∈ H.map φ.toLieHom := hσH.symm ▸ h.2
        rcases hh with ⟨u, hu, huh⟩
        change φ u = h.1 at huh
        rwa [← huh, LieEquiv.symm_apply_apply]⟩
      left_inv := fun h => Subtype.ext (φ.symm_apply_apply h.1)
      right_inv := fun h => Subtype.ext (φ.apply_symm_apply h.1)
      map_add' := fun _ _ => Subtype.ext (map_add φ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul φ _ _) }
  have hmap_rt : ∀ (α : Weight F H L) (x : L), x ∈ rootSpace H (α : H → F) →
      φ x ∈ rootSpace H (fun h : H => α (eH.symm h)) := by
    intro α x hx
    apply LieModule.weightSpace_le_genWeightSpace
    rw [LieModule.mem_weightSpace]
    intro h
    change ⁅(h : L), φ x⁆ = α (eH.symm h) • φ x
    calc
      ⁅(h : L), φ x⁆ = φ ⁅(eH.symm h : L), x⁆ := by
        rw [LieEquiv.map_lie, show φ (eH.symm h : L) = h from φ.apply_symm_apply h.1]
      _ = _ := (congrArg φ (IsKilling.lie_eq_smul_of_mem_rootSpace hx (eH.symm h))).trans
        (map_smul φ _ _)
  let dualMap : Module.Dual F H ≃ₗ[F] Module.Dual F H := eH.symm.dualMap
  have hdual_root : ∀ α : H.root, ∃ β : H.root,
      (IsKilling.rootSystem H).root β = dualMap ((IsKilling.rootSystem H).root α) := by
    intro α
    obtain ⟨x, hx_rt, hx0⟩ := Weight.exists_ne_zero (R := F) (L := H) (M := L) α.1
    have hφx_rt := hmap_rt α.1 x hx_rt
    have hne_bot : rootSpace H (fun h : H => α.1 (eH.symm h)) ≠ ⊥ := fun hbot => by
      rw [hbot] at hφx_rt
      exact hx0 (φ.injective (hφx_rt.trans (map_zero φ).symm))
    let w : Weight F H L := ⟨fun h : H => α.1 (eH.symm h), hne_bot⟩
    have hw_nz : w.IsNonZero := fun h0 => H.isNonZero_coe_root α (funext fun h => by
      have := congrFun h0 (eH h)
      simpa [w] using this)
    refine ⟨⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_nz⟩⟩, ?_⟩
    ext h; rfl
  choose permFun hpermFun using hdual_root
  have hperm_inj : Function.Injective permFun := fun α₁ α₂ h => by
    have h1 := (hpermFun α₁).symm.trans ((congrArg (IsKilling.rootSystem H).root h).trans (hpermFun α₂))
    have h2 := dualMap.injective h1
    exact (IsKilling.rootSystem H).root.injective h2
  let permEquiv : H.root ≃ H.root := Equiv.ofBijective permFun
    ((Finite.injective_iff_bijective (f := permFun)).mp hperm_inj)
  let gAut : (IsKilling.rootSystem H).Aut :=
    RootPairing.Equiv.mk' _ _ dualMap permEquiv (fun α => (hpermFun α).symm)
  let b : (IsKilling.rootSystem H).Base := b₀.map gAut
  refine ⟨b, ?_⟩
  have hle : (TauCeti.borelSubalgebra H b₀).map φ.toLieHom ≤ TauCeti.borelSubalgebra H b := by
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ (TauCeti.borelSubalgebra H b₀).toSubmodule at hx
    rw [TauCeti.borelSubalgebra_toSubmodule, Submodule.mem_sup] at hx
    rcases hx with ⟨h, hh, n, hn, rfl⟩
    rw [map_add]
    refine (TauCeti.borelSubalgebra H b).add_mem ?_ ?_
    · apply TauCeti.le_borelSubalgebra H b
      rw [← hσH]; exact ⟨h, hh, rfl⟩
    · have hn' : n ∈ ⨆ α : TauCeti.posRoots (IsKilling.rootSystem H) b₀,
          (rootSpace H ((α : H.root) : H → F)).toSubmodule := by
        have := (TauCeti.mem_positiveNilradical H b₀ n).mp hn
        rw [TauCeti.rootSpaceSpan_eq_iSup, ← LieSubmodule.mem_toSubmodule,
          LieSubmodule.iSup_toSubmodule] at this
        exact this
      refine Submodule.iSup_induction
        (p := fun α : TauCeti.posRoots (IsKilling.rootSystem H) b₀ =>
          (rootSpace H ((α : H.root) : H → F)).toSubmodule)
        (motive := fun u => φ u ∈ TauCeti.borelSubalgebra H b) hn'
        (fun α u hu => ?_) (by simp)
        (fun _ _ h1 h2 => by rw [map_add]; exact (TauCeti.borelSubalgebra H b).add_mem h1 h2)
      have hφu : φ u ∈ rootSpace H (((permEquiv α.1 : H.root) : Weight F H L) : H → F) := by
        have h1 := hmap_rt α.1.1 u hu
        have h2 : (fun h : H => α.1.1 (eH.symm h)) = (((permEquiv α.1 : H.root) : Weight F H L) : H → F) := by
          ext h; exact (LinearMap.congr_fun (hpermFun α.1) h).symm
        rwa [← h2]
      have hpos_b : permEquiv α.1 ∈ TauCeti.posRoots (IsKilling.rootSystem H) b := by
        let P := IsKilling.rootSystem H
        have hcone : ∀ x ∈ TauCeti.posRootCone P b₀, dualMap x ∈ TauCeti.posRootCone P b := by
          intro x hx
          induction hx using AddSubmonoid.closure_induction with
          | mem x hx =>
            obtain ⟨j, hj, rfl⟩ := hx
            change dualMap (P.root j) ∈ _
            rw [← hpermFun j]
            apply AddSubmonoid.subset_closure
            refine ⟨permEquiv j, ?_, rfl⟩
            rw [show b = b₀.map gAut from rfl, RootPairing.Base.support_map_eq]
            exact Finset.mem_image_of_mem gAut.indexEquiv hj
          | zero => simp
          | add x y _ _ hx hy => simpa using (TauCeti.posRootCone P b).add_mem hx hy
        apply (TauCeti.mem_posRoots_iff_root_mem_posRootCone P b).mpr
        change P.root (permFun α.1) ∈ _
        rw [hpermFun]
        exact hcone _ ((TauCeti.mem_posRoots_iff_root_mem_posRootCone P b₀).mp α.2)
      exact TauCeti.positiveNilradical_le_borelSubalgebra H b
        (TauCeti.mem_positiveNilradical_of_mem_rootSpace H b hpos_b hφu)
  have hB := isBorelSubalgebra_map_equiv φ (isBorelSubalgebra_standard H b₀)
  exact hB.2 _ (isBorelSubalgebra_standard H b).1 hle

end HumphreysCh4
