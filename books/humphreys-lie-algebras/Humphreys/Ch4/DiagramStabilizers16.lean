/-
Copyright (c) 2026 Formalize-Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Humphreys.Ch2.RootRealSpace
import TauCeti.Algebra.Lie.Weights.Automorphism
import TauCeti.Algebra.Lie.Weights.Borel
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # The action of a Cartan and Borel stabilizer on the simple roots (§16.5) -/

open LieAlgebra LieModule
open scoped TensorProduct
noncomputable section

namespace HumphreysCh4

variable {F L : Type*} [Field F] [CharZero F] [LieRing L] [LieAlgebra F L]
  [FiniteDimensional F L] [LieAlgebra.IsKilling F L] {H : LieSubalgebra F L}
  [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L]

/-- Restrict the weight permutation of a Cartan normalizer to the nonzero weights. -/
def normalizerRootPerm (σ : L ≃ₗ⁅F⁆ L) (hσ : H.map σ.toLieHom = H) : Equiv.Perm H.root where
  toFun i := ⟨TauCeti.weightPerm σ hσ i.1, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, TauCeti.weightPerm_isNonZero σ hσ (H.isNonZero_coe_root i)⟩⟩
  invFun i := ⟨(TauCeti.weightPerm σ hσ).symm i.1, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, TauCeti.weightPerm_symm_isNonZero σ hσ (H.isNonZero_coe_root i)⟩⟩
  left_inv i := Subtype.ext ((TauCeti.weightPerm σ hσ).symm_apply_apply i.1)
  right_inv i := Subtype.ext ((TauCeti.weightPerm σ hσ).apply_symm_apply i.1)

omit [CharZero F] [LieAlgebra.IsKilling F L] [LieModule.IsTriangularizable F H L] in
theorem normalizerRootPerm_apply (σ : L ≃ₗ⁅F⁆ L) (hσ : H.map σ.toLieHom = H)
    (i : H.root) (h : H) : (normalizerRootPerm σ hσ i).1 (σ.ofSubalgebras H H hσ h) = i.1 h := by
  change i.1 ((σ.ofSubalgebras H H hσ).symm (σ.ofSubalgebras H H hσ h)) = _
  rw [LieEquiv.symm_apply_apply]

private theorem normalizerRootPerm_add (σ : L ≃ₗ⁅F⁆ L) (hσ : H.map σ.toLieHom = H)
    (a i j : H.root) : (IsKilling.rootSystem H).root (normalizerRootPerm σ hσ a) =
      (IsKilling.rootSystem H).root (normalizerRootPerm σ hσ i) +
        (IsKilling.rootSystem H).root (normalizerRootPerm σ hσ j) ↔
      (IsKilling.rootSystem H).root a = (IsKilling.rootSystem H).root i +
        (IsKilling.rootSystem H).root j := by
  let e := (σ.ofSubalgebras H H hσ).toLinearEquiv.symm.dualMap
  change e ((IsKilling.rootSystem H).root a) = e ((IsKilling.rootSystem H).root i) +
      e ((IsKilling.rootSystem H).root j) ↔ _
  rw [← map_add, e.injective.eq_iff]

private theorem isPos_normalizerRootPerm_iff (b : (IsKilling.rootSystem H).Base)
    (σ : L ≃ₗ⁅F⁆ L) (hσ : H.map σ.toLieHom = H)
    (hB : (TauCeti.borelSubalgebra H b).map σ.toLieHom = TauCeti.borelSubalgebra H b)
    (i : H.root) : b.IsPos (normalizerRootPerm σ hσ i) ↔ b.IsPos i := by
  have forward (σ' : L ≃ₗ⁅F⁆ L) (hH' : H.map σ'.toLieHom = H)
      (hB' : (TauCeti.borelSubalgebra H b).map σ'.toLieHom = TauCeti.borelSubalgebra H b)
      (i : H.root) (hi : b.IsPos i) : b.IsPos (normalizerRootPerm σ' hH' i) := by
    by_contra hn
    obtain ⟨x, hx, hx0⟩ := i.1.exists_ne_zero
    have hxB := TauCeti.positiveNilradical_le_borelSubalgebra H b
      (TauCeti.mem_positiveNilradical_of_mem_rootSpace H b hi hx)
    have him : σ' x ∈ TauCeti.borelSubalgebra H b := hB' ▸ ⟨x, hxB, rfl⟩
    have hneg := TauCeti.mem_negativeNilradical_of_mem_rootSpace H b
      (α := normalizerRootPerm σ' hH' i) hn (TauCeti.map_mem_rootSpace_weightPerm σ' hH' hx)
    have hzero : σ' x = 0 :=
      (TauCeti.isCompl_negativeNilradical_borelSubalgebra H b).disjoint.le_bot ⟨hneg, him⟩
    exact hx0 (σ'.injective (hzero.trans (map_zero _).symm))
  refine ⟨fun hi => ?_, forward σ hσ hB i⟩
  have hH' := LieSubalgebra.map_symm_eq_self_of_map_eq_self σ hσ
  have hB' := LieSubalgebra.map_symm_eq_self_of_map_eq_self σ hB
  have heq : normalizerRootPerm σ.symm hH' (normalizerRootPerm σ hσ i) = i :=
    (normalizerRootPerm σ hσ).symm_apply_apply i
  exact heq ▸ forward σ.symm hH' hB' _ hi

/-- An automorphism normalizing the Cartan subalgebra stabilizes the standard Borel exactly
when it carries the simple roots into themselves. -/
theorem map_standardBorel_eq_iff_mapsTo_simple (b : (IsKilling.rootSystem H).Base)
    (σ : L ≃ₗ⁅F⁆ L) (hσ : H.map σ.toLieHom = H) :
    (TauCeti.borelSubalgebra H b).map σ.toLieHom = TauCeti.borelSubalgebra H b ↔
      Set.MapsTo (normalizerRootPerm σ hσ) (↑b.support : Set H.root) b.support := by
  let p := normalizerRootPerm σ hσ
  have hadd := normalizerRootPerm_add σ hσ
  constructor
  · intro hB i hi
    have hpos := isPos_normalizerRootPerm_iff b σ hσ hB
    change p i ∈ b.support
    change i ∈ b.support at hi
    rw [TauCeti.mem_support_iff_isPos_and_forall_ne_add] at hi ⊢
    refine ⟨(hpos i).mpr hi.1, ?_⟩
    intro j k hj hk
    obtain ⟨j, rfl⟩ := p.surjective j
    obtain ⟨k, rfl⟩ := p.surjective k
    exact fun h => hi.2 j k ((hpos j).mp hj) ((hpos k).mp hk) ((hadd i j k).mp h)
  · intro hs
    have hpos (i : H.root) (hi : b.IsPos i) : b.IsPos (p i) := by
      exact hi.induction_on_add (fun j hj => b.isPos_of_mem_support (hs hj))
        (fun i j k hijk hi hj => hi.add (b.isPos_of_mem_support (hs hj)) ((hadd k i j).mpr hijk))
    let B := TauCeti.borelSubalgebra H b
    have hle : B.map σ.toLieHom ≤ B := by
      rw [LieSubalgebra.map_le_iff_le_comap]
      change TauCeti.borelSubalgebra H b ≤ B.comap σ.toLieHom
      rw [TauCeti.borelSubalgebra_eq_sup, sup_le_iff, TauCeti.positiveNilradical_le_iff]
      refine ⟨fun x hx => TauCeti.le_borelSubalgebra H b (hσ ▸ ⟨x, hx, rfl⟩), ?_⟩
      intro i hi x hx
      exact TauCeti.positiveNilradical_le_borelSubalgebra H b
        (TauCeti.mem_positiveNilradical_of_mem_rootSpace H b (hpos i hi)
          (TauCeti.map_mem_rootSpace_weightPerm σ hσ hx))
    exact LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_eq hle
      (LinearEquiv.finrank_eq (σ.ofSubalgebras B (B.map σ.toLieHom) rfl).toLinearEquiv).symm)

/-- The rational root span is invariant under the contragredient Cartan action. Base change
therefore gives a real linear action carrying each root to its induced image. -/
theorem exists_real_root_equiv_of_normalizes_cartan (σ : L ≃ₗ⁅F⁆ L) (hσ : H.map σ.toLieHom = H) :
    ∃ g : HumphreysCh2.rootRealSpace H ≃ₗ[ℝ] HumphreysCh2.rootRealSpace H,
      ∀ i : H.root, g (HumphreysCh2.rootToReal H i) =
        HumphreysCh2.rootToReal H (normalizerRootPerm σ hσ i) := by
  let e := ((σ.ofSubalgebras H H hσ).toLinearEquiv.symm.dualMap).restrictScalars ℚ
  let r (i : H.root) := (i.1 : Module.Dual F H)
  have hmap : (HumphreysCh2.rootRationalSpan H).map e.toLinearMap = HumphreysCh2.rootRationalSpan H := by
    change (Submodule.span ℚ (Set.range r)).map e.toLinearMap = Submodule.span ℚ (Set.range r)
    rw [Submodule.map_span, ← Set.range_comp]
    exact congrArg (Submodule.span ℚ) ((normalizerRootPerm σ hσ).surjective.range_comp r)
  let f := e.ofSubmodules _ _ hmap
  refine ⟨f.baseChange ℚ ℝ _ _, fun i => ?_⟩
  change f.baseChange ℚ ℝ _ _ ((1 : ℝ) ⊗ₜ[ℚ] HumphreysCh2.rootToRational H i) = _
  rw [LinearEquiv.baseChange_tmul]
  rfl

/-- The real action of a simultaneous Cartan and Borel stabilizer preserves both the roots
and the set of simple roots in the real realization. -/
theorem exists_real_diagram_action_of_stabilizes_borel (b : (IsKilling.rootSystem H).Base)
    (Δ : Set (HumphreysCh2.rootRealSpace H)) (hΔ : Δ ⊆ Set.range (HumphreysCh2.rootToReal H))
    (hb : ∀ i : H.root, i ∈ b.support ↔ HumphreysCh2.rootToReal H i ∈ Δ)
    (σ : L ≃ₗ⁅F⁆ L) (hσ : H.map σ.toLieHom = H)
    (hB : (TauCeti.borelSubalgebra H b).map σ.toLieHom = TauCeti.borelSubalgebra H b) :
    ∃ g : HumphreysCh2.rootRealSpace H ≃ₗ[ℝ] HumphreysCh2.rootRealSpace H,
      Set.MapsTo g (Set.range (HumphreysCh2.rootToReal H)) (Set.range (HumphreysCh2.rootToReal H)) ∧
      g '' Δ = Δ ∧ ∀ i, g (HumphreysCh2.rootToReal H i) =
        HumphreysCh2.rootToReal H (normalizerRootPerm σ hσ i) := by
  obtain ⟨g, hg⟩ := exists_real_root_equiv_of_normalizes_cartan σ hσ
  have hs := (map_standardBorel_eq_iff_mapsTo_simple b σ hσ).mp hB
  have hdir : Set.MapsTo g Δ Δ := by
    intro v hv
    obtain ⟨i, rfl⟩ := hΔ hv
    exact hg i ▸ (hb _).mp (hs ((hb i).mpr hv))
  have hfin := (Set.finite_range (HumphreysCh2.rootToReal H)).subset hΔ
  exact ⟨g, fun _ ⟨i, hi⟩ => hi ▸ ⟨_, (hg i).symm⟩,
    ((hfin.injOn_iff_bijOn_of_mapsTo hdir).mp g.injective.injOn).image_eq, hg⟩

/-- Cartan elements are determined by their values under all roots. -/
theorem cartan_ext_by_roots {h k : H} (heq : ∀ i : H.root, i.1 h = i.1 k) : h = k := by
  apply (Module.evalEquiv F H).injective
  apply LinearMap.ext_on_range (RootPairing.IsRootSystem.span_root_eq_top (P := IsKilling.rootSystem H))
  exact heq

omit [CharZero F] [LieAlgebra.IsKilling F L] [LieModule.IsTriangularizable F H L] in
/-- A permutation paired with the Cartan action by evaluation is its induced root permutation. -/
theorem normalizerRootPerm_eq_of_root_apply (σ : L ≃ₗ⁅F⁆ L) (hσ : H.map σ.toLieHom = H)
    (p : Equiv.Perm H.root) (happly : ∀ i (h : H), (p i).1 (σ.ofSubalgebras H H hσ h) = i.1 h) :
    normalizerRootPerm σ hσ = p := by
  apply Equiv.ext
  intro i
  apply Subtype.ext
  apply LieModule.Weight.ext
  intro h
  obtain ⟨h, rfl⟩ := (σ.ofSubalgebras H H hσ).surjective h
  exact (normalizerRootPerm_apply σ hσ i h).trans (happly i h).symm

/-- The Cartan action induced by a real diagram automorphism agrees with a given Cartan
normalizer whenever their real root actions agree. -/
theorem cartanAction_eq_of_real_root_action (σ : L ≃ₗ⁅F⁆ L) (hσ : H.map σ.toLieHom = H)
    (g : HumphreysCh2.rootRealSpace H ≃ₗ[ℝ] HumphreysCh2.rootRealSpace H)
    (hg : ∀ i, g (HumphreysCh2.rootToReal H i) = HumphreysCh2.rootToReal H (normalizerRootPerm σ hσ i))
    (p : Equiv.Perm H.root) (e : H ≃ₗ⁅F⁆ H)
    (hp : ∀ i, HumphreysCh2.rootToReal H (p i) = g (HumphreysCh2.rootToReal H i))
    (he : ∀ i (h : H), (p i).1 (e h) = i.1 h) (hinj : Function.Injective (HumphreysCh2.rootToReal H))
    (h : H) : (e h : L) = σ h := by
  have hcartan : e h = σ.ofSubalgebras H H hσ h := by
    apply cartan_ext_by_roots
    intro i
    obtain ⟨j, rfl⟩ := p.surjective i
    have heq : p j = normalizerRootPerm σ hσ j := hinj ((hp j).trans (hg j))
    exact (he j h).trans (heq.symm ▸ (normalizerRootPerm_apply σ hσ j h).symm)
  exact congrArg Subtype.val hcartan

/-- Any lift of a real diagram automorphism with the induced Cartan action preserves both the
Cartan subalgebra and its standard Borel. -/
theorem stabilizes_cartan_borel_of_diagram_lift (b : (IsKilling.rootSystem H).Base)
    (Δ : Set (HumphreysCh2.rootRealSpace H))
    (hb : ∀ i : H.root, i ∈ b.support ↔ HumphreysCh2.rootToReal H i ∈ Δ)
    (g : HumphreysCh2.rootRealSpace H ≃ₗ[ℝ] HumphreysCh2.rootRealSpace H) (hg : g '' Δ = Δ)
    (σ : L ≃ₗ⁅F⁆ L) (e : H ≃ₗ⁅F⁆ H) (hσ : ∀ h : H, σ h = (e h : L))
    (p : Equiv.Perm H.root) (hp : ∀ i, HumphreysCh2.rootToReal H (p i) = g (HumphreysCh2.rootToReal H i))
    (he : ∀ i (h : H), (p i).1 (e h) = i.1 h) :
    H.map σ.toLieHom = H ∧
      (TauCeti.borelSubalgebra H b).map σ.toLieHom = TauCeti.borelSubalgebra H b := by
  have hn : H.map σ.toLieHom = H := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hσ ⟨x, hx⟩).symm ▸ (e ⟨x, hx⟩).2
    · intro hy
      obtain ⟨x, hx⟩ := e.surjective ⟨y, hy⟩
      exact ⟨x.1, x.2, (hσ x).trans (congrArg Subtype.val hx)⟩
  refine ⟨hn, (map_standardBorel_eq_iff_mapsTo_simple b σ hn).mpr ?_⟩
  have hrest (h : H) : σ.ofSubalgebras H H hn h = e h := Subtype.ext (hσ h)
  have hperm : normalizerRootPerm σ hn = p :=
    normalizerRootPerm_eq_of_root_apply σ hn p fun i h => hrest h ▸ he i h
  intro i hi
  rw [hperm]
  exact (hb _).mpr ((hp i).symm ▸ hg.subset ⟨_, (hb _).mp hi, rfl⟩)

/-- An element of a real diagram subgroup with trivial Cartan action is the identity.
All root functionals are fixed by the dual Cartan action, and the real roots span. -/
theorem diagram_eq_one_of_fixes_cartan
    (D : Subgroup (HumphreysCh2.rootRealSpace H ≃ₗ[ℝ] HumphreysCh2.rootRealSpace H)) (g : D)
    (hspan : Submodule.span ℝ (Set.range (HumphreysCh2.rootToReal H)) = ⊤)
    (p : Equiv.Perm H.root) (e : H ≃ₗ⁅F⁆ H)
    (hp : ∀ i, HumphreysCh2.rootToReal H (p i) = g.1 (HumphreysCh2.rootToReal H i))
    (he : ∀ i (h : H), (p i).1 (e h) = i.1 h) (hfix : ∀ h, e h = h) : g = 1 := by
  have hfixed (i : H.root) : p i = i := by
    apply Subtype.ext
    exact LieModule.Weight.ext fun h => by simpa only [hfix h] using he i h
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.ext_on_range hspan
  intro i
  exact (hp i).symm.trans (congrArg (HumphreysCh2.rootToReal H) (hfixed i))

end HumphreysCh4
