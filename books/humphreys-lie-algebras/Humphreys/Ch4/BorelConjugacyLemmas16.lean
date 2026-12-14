/-
Copyright (c) 2026 Formalize Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Humphreys.Ch4.SolvableConjugacy16
import Humphreys.Ch4.WeylAutomorphisms16
import Mathlib.LinearAlgebra.RootSystem.BaseExists

/-! # Borel and Cartan conjugacy lemmas for Humphreys §16.4 -/

open scoped Cardinal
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

section RootFunctionals

open IsAddIndecomposable

/-- The roots on the positive side of a rational additive functional can all
be made positive for one choice of base. The functional may vanish on roots. -/
lemma exists_base_of_positive_functional {ι F M N : Type*} [Field F] [CharZero F]
    [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N] [Finite ι]
    (P : RootPairing ι F M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (f : M →+ ℚ) : ∃ b : P.Base, ∀ i, 0 < f (P.root i) → i ∈ TauCeti.posRoots P b := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Module ℚ M := Module.compHom M (algebraMap ℚ F)
  obtain ⟨g, hg⟩ : ∃ g : Dual ℚ M, ∀ i, g (P.root i) ≠ 0 :=
    exists_dual_forall_apply_ne_zero P.root (by simp [P.ne_zero])
  let a : ℚ := (∑ i, |g (P.root i) / f (P.root i)|) + 1
  let p : M →+ ℚ := a • f + g.toAddMonoidHom
  have hpos (i : ι) : 0 < a + g (P.root i) / f (P.root i) := by
    have hbound := Finset.single_le_sum (f := fun j : ι => |g (P.root j) / f (P.root j)|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have := neg_abs_le (g (P.root i) / f (P.root i))
    dsimp only [a]
    linarith
  have hfactor (i : ι) (hi : f (P.root i) ≠ 0) :
      p (P.root i) = (a + g (P.root i) / f (P.root i)) * f (P.root i) := by
    change a * f (P.root i) + g (P.root i) = _
    rw [add_mul a (g (P.root i) / f (P.root i)) _, div_mul_cancel₀ _ hi]
  have hp (i : ι) : p (P.root i) ≠ 0 := by
    by_cases hi : f (P.root i) = 0
    · simpa [p, hi] using hg i
    · rw [hfactor i hi]
      exact mul_ne_zero (hpos i).ne' hi
  let := P.indexNeg
  let b := RootPairing.Base.mk' P (baseOf P.root p) (P.linearIndepOn_root_baseOf p hp)
    (fun i => mem_or_neg_mem_closure_baseOf P.root p i (hp i) (by simp))
  refine ⟨b, fun i hi => ?_⟩
  apply (TauCeti.mem_posRoots_iff_root_mem_posRootCone P b).mpr
  change P.root i ∈ AddSubmonoid.closure (P.root '' ((Set.toFinite (baseOf P.root p)).toFinset : Set ι))
  rw [Set.Finite.coe_toFinset, AddSubmonoid.closure_image_isAddIndecomposable_baseOf]
  exact AddSubmonoid.subset_closure ⟨i, by simpa [hfactor i hi.ne'] using mul_pos (hpos i) hi, rfl⟩

/-- One standard Borel contains the whole generalized eigenspace for a nonzero
eigenvalue of any element of the split Cartan subalgebra. -/
theorem exists_standardBorel_ge_genWeightSpaceOf {F L : Type*} [Field F] [CharZero F]
    [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [LieAlgebra.IsKilling F L]
    (H : LieSubalgebra F L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L]
    (t : H) {μ : F} (hμ : μ ≠ 0) : ∃ b : (IsKilling.rootSystem H).Base,
      (genWeightSpaceOf L μ t).toSubmodule ≤ (TauCeti.borelSubalgebra H b).toSubmodule := by
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one ℚ hμ
  let f : Module.Dual F H →+ ℚ := g.toAddMonoidHom.comp ((Module.Dual.eval F H) t).toAddMonoidHom
  obtain ⟨b, hb⟩ := exists_base_of_positive_functional (IsKilling.rootSystem H) f
  refine ⟨b, ?_⟩
  rw [LieModule.eq_iSup_inf_genWeightSpace F H L (genWeightSpaceOf L μ t), LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun χ => ?_
  by_cases hχ : χ t = μ
  · have hχ₀ : χ.IsNonZero := fun h => hμ (hχ.symm.trans (congrFun h t))
    let α : H.root := ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ₀⟩⟩
    have hp : α ∈ TauCeti.posRoots (IsKilling.rootSystem H) b := by
      apply hb
      change 0 < g (χ t)
      rw [hχ, hg]
      decide
    exact fun x hx => TauCeti.positiveNilradical_le_borelSubalgebra H b
      (TauCeti.mem_positiveNilradical_of_mem_rootSpace H b hp hx.2)
  · have hd := (LieModule.disjoint_genWeightSpaceOf F H L (x := t) (Ne.symm hχ)).mono_right
        (LieModule.genWeightSpace_le_genWeightSpaceOf L t χ)
    rw [hd.eq_bot]
    exact bot_le

/-- If an element of a subalgebra acts nontrivially on that subalgebra
and lies in a Cartan, a standard Borel enlarges their intersection. -/
theorem exists_standardBorel_inf_lt_of_bracket_ne_zero {F L : Type*} [Field F]
    [CharZero F] [IsAlgClosed F] [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    [LieAlgebra.IsKilling F L] (H W : LieSubalgebra F L) [H.IsCartanSubalgebra]
    [LieModule.IsTriangularizable F H L] {t u : L} (htH : t ∈ H) (htW : t ∈ W)
    (huW : u ∈ W) (htu : ⁅t, u⁆ ≠ 0) :
    ∃ b : (IsKilling.rootSystem H).Base, H ⊓ W < TauCeti.borelSubalgebra H b ⊓ W := by
  let tH : H := ⟨t, htH⟩
  have hstable (w : L) (hw : w ∈ W.toSubmodule) : ad F L t w ∈ W.toSubmodule :=
    W.lie_mem htW hw
  let A : Module.End F W := (ad F L t).restrict hstable
  have hA : A ≠ 0 := fun hz => htu (congrArg (fun w : W => (w : L))
    (LinearMap.congr_fun hz (⟨u, huW⟩ : W)))
  have hss : A.IsSemisimple := (IsKilling.isSemisimple_ad_of_mem_isCartanSubalgebra htH).restrict hstable
  have hnon := mt hss.eq_zero_iff_forall_eigenvalue.mpr hA
  push Not at hnon
  obtain ⟨μ, heig, hμ⟩ := hnon
  obtain ⟨w, hw, hw₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot heig
  have htw : ⁅t, (w : L)⁆ = μ • (w : L) :=
    congrArg (fun w : W => (w : L)) (Module.End.mem_eigenspace_iff.mp hw)
  obtain ⟨b, hb⟩ := exists_standardBorel_ge_genWeightSpaceOf H tH hμ
  have hwB : (w : L) ∈ TauCeti.borelSubalgebra H b := by
    apply hb
    change (w : L) ∈ genWeightSpaceOf L μ tH
    rw [LieModule.mem_genWeightSpaceOf]
    refine ⟨1, ?_⟩
    simp only [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, sub_eq_zero]
    exact htw
  refine ⟨b, lt_of_le_of_ne (inf_le_inf_right _ (TauCeti.le_borelSubalgebra H b)) ?_⟩
  intro he
  have hwH : (w : L) ∈ H := (he.ge (show (w : L) ∈ TauCeti.borelSubalgebra H b ⊓ W from ⟨hwB, w.2⟩)).1
  have haz : ⁅t, (w : L)⁆ = 0 := LieSubalgebra.lie_eq_zero_of_mem htH hwH
  exact hw₀ (Subtype.ext ((smul_eq_zero.mp (htw.symm.trans haz)).resolve_left hμ))

end RootFunctionals

/-- A pairwise commuting family of elements with semisimple adjoint actions
is contained in a Cartan subalgebra. -/
theorem exists_cartan_ge_commuting_semisimple {F L : Type*} [Field F] [Infinite F] [LieRing L]
    [LieAlgebra F L] [FiniteDimensional F L] (S : Set L)
    (hc : ∀ x ∈ S, ∀ y ∈ S, ⁅x, y⁆ = 0)
    (hs : ∀ x ∈ S, (ad F L x).IsSemisimple) :
    ∃ H : LieSubalgebra F L, H.IsCartanSubalgebra ∧ S ⊆ H := by
  let C : LieSubalgebra F L :=
    { carrier := {z | ∀ t ∈ S, ⁅t, z⁆ = 0}
      add_mem' := fun ha hb t ht => by rw [lie_add, ha t ht, hb t ht, add_zero]
      zero_mem' := fun t _ => lie_zero t
      smul_mem' := fun c _ ha t ht => by rw [lie_smul, ha t ht, smul_zero]
      lie_mem' := fun {a b} ha hb t ht => by rw [leibniz_lie, ha t ht, hb t ht, zero_lie, lie_zero, add_zero] }
  have hSC (t : L) (ht : t ∈ S) : t ∈ C := fun u hu => hc u hu t ht
  have hcard : (Module.finrank F C : Cardinal) ≤ #F :=
    Cardinal.natCast_le_aleph0.trans (Cardinal.infinite_iff.mp inferInstance)
  obtain ⟨A, hA⟩ := (theorem_15_3 hcard).2
  let H := A.map C.incl
  have hHC : H ≤ C := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hmem {x : C} : (x : L) ∈ H ↔ x ∈ A := by
    refine ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
    rintro ⟨y, hy, he⟩
    exact (Subtype.ext he : y = x) ▸ hy
  have hSH : S ⊆ H := by
    intro t ht
    apply (hmem (x := ⟨t, hSC t ht⟩)).mpr
    rw [← hA.self_normalizing, LieSubalgebra.mem_normalizer_iff]
    intro z _
    have hz : ⁅(⟨t, hSC t ht⟩ : C), z⁆ = 0 := Subtype.ext (z.2 t ht)
    rw [hz]; exact A.zero_mem
  refine ⟨H, ⟨(A.equivMapOfInjective C.incl Subtype.val_injective).nilpotent_iff_equiv_nilpotent.mp
    hA.nilpotent, le_antisymm ?_ (LieSubalgebra.le_normalizer _)⟩, hSH⟩
  intro z hz
  have hzC : z ∈ C := by
    intro t ht
    have htz : ⁅t,z⁆ ∈ H := (LieSubalgebra.mem_normalizer_iff' _ _).mp hz t (hSH ht)
    have hzero : ⁅t, ⁅t,z⁆⁆ = 0 := hHC htz t ht
    have hzgen : z ∈ (ad F L t).maxGenEigenspace 0 := by
      rw [Module.End.mem_maxGenEigenspace]
      exact ⟨2, by simpa [pow_two, mul_apply_eq_comp] using hzero⟩
    rw [(hs t ht).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, Module.End.mem_eigenspace_iff,
      zero_smul] at hzgen
    exact hzgen
  apply (hmem (x := ⟨z, hzC⟩)).mpr
  rw [← hA.self_normalizing, LieSubalgebra.mem_normalizer_iff]
  intro a ha
  exact hmem.mp ((LieSubalgebra.mem_normalizer_iff _ _).mp hz a (hmem.mpr ha))

end HumphreysCh4
