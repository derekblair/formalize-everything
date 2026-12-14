/-
Copyright (c) 2026 Formalize Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Humphreys.Ch4.WeylAutomorphisms16
import TauCeti.Algebra.Lie.AdjointAction.GradingAut
import Mathlib.Algebra.Lie.Basis.Base
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Diagonal automorphisms (§16.5)

The coroot grading automorphisms are products of Weyl representatives. The Cartan
matrix and its adjugate express a prescribed set of simple-root scalars as a product
of these coroot automorphisms.
-/

open scoped BigOperators Matrix
open LieAlgebra LieSubalgebra LieModule Module Submodule

noncomputable section
namespace HumphreysCh4

variable {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]

/-- **Diagonal automorphism** (Humphreys §16.5, p. 87): an automorphism `δ ∈ Aut L` that acts as
the identity on `H` and by scalar multiplication on each root space `L_α`. -/
def IsDiagonalAut {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    [LieAlgebra.IsKilling F L] (H : LieSubalgebra F L) [H.IsCartanSubalgebra]
    [LieModule.IsTriangularizable F H L] (δ : HumphreysCh1.autGroup F L) : Prop :=
  (∀ h : H, HumphreysCh1.autGroupToLieEquiv δ (h : L) = h) ∧
  ∀ α : H.root, ∃ c : F, c ≠ 0 ∧ ∀ x ∈ rootSpace H ((α : Weight F H L) : H → F),
    HumphreysCh1.autGroupToLieEquiv δ x = c • x

omit [IsAlgClosed F] in
/-- An automorphism fixing the Cartan pointwise acts by a nonzero scalar on
each one-dimensional root space. -/
theorem isDiagonalAut_iff_fixes_cartan {L : Type*} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] [LieAlgebra.IsKilling F L] (H : LieSubalgebra F L)
    [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L] (δ : HumphreysCh1.autGroup F L) :
    IsDiagonalAut H δ ↔ ∀ h : H, HumphreysCh1.autGroupToLieEquiv δ (h : L) = h := by
  refine ⟨fun h => h.1, fun fixH => ⟨fixH, fun α => ?_⟩⟩
  let e := HumphreysCh1.autGroupToLieEquiv δ
  let U := (rootSpace H ((α : Weight F H L) : H → F)).toSubmodule
  have dimU : finrank F U = 1 := IsKilling.finrank_rootSpace_eq_one _ (H.isNonZero_coe_root α)
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (by
    intro he; have := dimU; rw [he, finrank_bot] at this; contradiction : U ≠ ⊥)
  have spanU : span F {v} = U := Submodule.eq_of_le_of_finrank_eq
    ((span_singleton_le_iff_mem _ _).mpr hv) ((finrank_span_singleton hv0).trans dimU.symm)
  have mem : e v ∈ U := by
    apply LieModule.weightSpace_le_genWeightSpace
    rw [LieModule.mem_weightSpace]
    intro h
    change ⁅(h : L), e v⁆ = _
    rw [← fixH h, ← e.map_lie]
    exact (congrArg e (IsKilling.lie_eq_smul_of_mem_rootSpace hv h)).trans (e.map_smul _ _)
  obtain ⟨c,hc⟩ := mem_span_singleton.mp (spanU.symm ▸ mem)
  have c0 : c ≠ 0 := by
    intro zero
    rw [zero,zero_smul] at hc
    exact hv0 (e.injective (hc.symm.trans e.map_zero.symm))
  refine ⟨c,c0, fun w hw => ?_⟩
  have hw' : w ∈ span F {v} := spanU.symm.le hw
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp hw'
  change e (a • v) = _
  rw [map_smul, ← hc, smul_comm]

omit [IsAlgClosed F] in
/-- For any root `α` of a semisimple Lie algebra `L`, `L` is the internal direct sum of the
integer eigenspaces of `ad (coroot α)`. -/
private lemma isInternal_eigenspace_coroot {L : Type*} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] [LieAlgebra.IsKilling F L]
    (H : LieSubalgebra F L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L]
    (α : H.root) :
    DirectSum.IsInternal (fun j : ℤ => (ad F L ((IsKilling.rootSystem H).coroot α : L)).eigenspace (j : F)) := by
  classical
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, ?_⟩
  · exact (Module.End.eigenspaces_iSupIndep (ad F L _)).comp (fun a b h => Int.cast_injective h)
  · refine le_antisymm le_top ?_
    have htop : (⨆ χ : Weight F H L, (genWeightSpace L (χ : H → F)).toSubmodule) = ⊤ := by
      rw [← LieSubmodule.iSup_toSubmodule, LieModule.iSup_genWeightSpace_eq_top' F H L]; rfl
    rw [← htop]
    refine iSup_le fun χ => ?_
    by_cases hnz : χ.IsNonZero
    · let β : H.root := ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩⟩
      let j : ℤ := (IsKilling.rootSystem H).pairingIn ℤ β α
      refine le_trans ?_ (le_iSup (fun m : ℤ => (ad F L ((IsKilling.rootSystem H).coroot α : L)).eigenspace (m : F)) j)
      intro x hx
      have hl := IsKilling.lie_eq_smul_of_mem_rootSpace hx ((IsKilling.rootSystem H).coroot α)
      rw [LieSubalgebra.coe_bracket_of_module] at hl
      rw [Module.End.mem_eigenspace_iff, ad_apply, hl]
      have hpair : (χ : H → F) ((IsKilling.rootSystem H).coroot α) = (j : F) := by
        have := (IsKilling.rootSystem H).algebraMap_pairingIn ℤ β α
        simpa [j, LieAlgebra.IsKilling.rootSystem_pairing_apply] using this.symm
      rw [hpair]
    · have h0 : (χ : H → F) = 0 := not_not.mp hnz
      refine le_trans ?_ (le_iSup (fun m : ℤ => (ad F L ((IsKilling.rootSystem H).coroot α : L)).eigenspace (m : F)) 0)
      intro x hx
      rw [Module.End.mem_eigenspace_iff, ad_apply]
      have hxH : x ∈ H := by
        have : x ∈ rootSpace H (0 : H → F) := h0 ▸ hx
        rwa [LieAlgebra.rootSpace_zero_eq F L H] at this
      rw [LieSubalgebra.lie_eq_zero_of_mem ((IsKilling.rootSystem H).coroot α).2 hxH]
      simp

/-- For any root `α` and any unit `c ∈ Fˣ`, the grading automorphism `gradingAut (coroot α) c`
(acting on `L_β` by `c ^ ⟨β, α⟩` and fixing `H`) belongs to `E(L)` (via `w_α(c) ∘ w_α(1)⁻¹`,
Humphreys §16.5, p. 87 & Exercise 16.7). -/
theorem gradingAut_coroot_mem_elementaryAutGroup {L : Type*} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] [LieAlgebra.IsKilling F L]
    (H : LieSubalgebra F L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L]
    (α : H.root) (c : Fˣ) :
    HumphreysCh1.lieEquivToAutGroup
      (TauCeti.gradingAut (isInternal_eigenspace_coroot H α) c) ∈ elementaryAutGroup F L := by
  let : LieAlgebra ℚ L := TauCeti.ratLieAlgebra F L
  have hh := isInternal_eigenspace_coroot H α
  obtain ⟨s0, hs0⟩ := IsAlgClosed.exists_pow_nat_eq (c : F) (show 0 < 2 by omega)
  have hs0_ne : s0 ≠ 0 := fun h => c.ne_zero (by rw [← hs0, h]; simp)
  let s : Fˣ := Units.mk0 s0 hs0_ne
  have hs2 : s * s = c := Units.ext (by rw [Units.val_mul]; change s0 * s0 = _; rw [← sq, hs0])
  have hα := H.isNonZero_coe_root α
  obtain ⟨h, e, f, t, heα, hfα⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
  have hh_eq : h = ((IsKilling.rootSystem H).coroot α : L) := by
    have := t.h_eq_coroot hα heα hfα
    simpa [IsKilling.rootSystem_coroot_apply] using this
  have he_nil := LieAlgebra.isNilpotent_ad_of_mem_rootSpace H (χ := (α : Weight F H L)) hα heα
  have hf_nil := LieAlgebra.isNilpotent_ad_of_mem_rootSpace H (χ := -(α : Weight F H L)) hα.neg hfα
  -- The two root vectors have degrees 2 and −2 in the coroot grading.
  let gs : L ≃ₗ⁅F⁆ L := TauCeti.gradingAut hh s
  have he_eig : e ∈ (ad F L ((IsKilling.rootSystem H).coroot α : L)).eigenspace ((2 : ℤ) : F) := by
    rw [Module.End.mem_eigenspace_iff, ad_apply, ← hh_eq]
    rw [t.lie_h_e_nsmul]; simp [two_smul]
  have hf_eig : f ∈ (ad F L ((IsKilling.rootSystem H).coroot α : L)).eigenspace ((-2 : ℤ) : F) := by
    rw [Module.End.mem_eigenspace_iff, ad_apply, ← hh_eq]
    rw [t.lie_h_f_nsmul]; simp [two_smul]
  have hgs_e : gs e = (c : F) • e := by
    rw [TauCeti.gradingAut_apply_of_mem hh s he_eig]
    have : ((s ^ (2 : ℤ) : Fˣ) : F) = (c : F) := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, Units.val_pow_eq_pow_val]
      exact hs0
    rw [this]
  have hgs_f : gs f = ((c⁻¹ : Fˣ) : F) • f := by
    rw [TauCeti.gradingAut_apply_of_mem hh s hf_eig]
    have : ((s ^ (-2 : ℤ) : Fˣ) : F) = ((c⁻¹ : Fˣ) : F) := by
      rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
      have : s ^ 2 = c := by rw [sq]; exact hs2
      rw [this]
    rw [this]
  -- Rescaling the triple conjugates its Weyl representative.
  let tc : IsSl2Triple h ((c : F) • e) (((c⁻¹ : Fˣ) : F) • f) :=
    { h_ne_zero := t.h_ne_zero
      lie_e_f := by
        rw [smul_lie, lie_smul, smul_smul, Units.mul_inv, one_smul, t.lie_e_f]
      lie_h_e_nsmul := by rw [lie_smul, t.lie_h_e_nsmul, smul_comm]
      lie_h_f_nsmul := by rw [lie_smul, t.lie_h_f_nsmul, smul_neg, smul_comm] }
  have hec_nil : IsNilpotent (ad F L ((c : F) • e)) := by
    rw [map_smul]; exact he_nil.smul (c : F)
  have hfc_nil : IsNilpotent (ad F L (((c⁻¹ : Fˣ) : F) • f)) := by
    rw [map_smul]; exact hf_nil.smul ((c⁻¹ : Fˣ) : F)
  let w1 := TauCeti.weylAut t he_nil.exists_pow_apply_eq_zero hf_nil.exists_pow_apply_eq_zero
  let wc := TauCeti.weylAut tc hec_nil.exists_pow_apply_eq_zero hfc_nil.exists_pow_apply_eq_zero
  -- Compare the product of the Weyl representatives on each graded component.
  have hconj_w : ∀ z : L, gs (w1 z) = wc (gs z) := by
    intro z
    exact gs.toLieHom.map_weylAut_of_eq t tc
      he_nil.exists_pow_apply_eq_zero hf_nil.exists_pow_apply_eq_zero
      hec_nil.exists_pow_apply_eq_zero hfc_nil.exists_pow_apply_eq_zero
      hgs_e hgs_f z
  have hw1_symm_h : w1.symm ((IsKilling.rootSystem H).coroot α : L) =
      -((IsKilling.rootSystem H).coroot α : L) := by
    rw [← hh_eq, LieEquiv.symm_apply_eq, map_neg, TauCeti.weylAut_apply_h, neg_neg]
  have hgc_eq : TauCeti.gradingAut hh c = w1.symm.trans wc := by
    apply LieEquiv.ext
    intro z
    have hmap := TauCeti.eq_gradingAut hh (s := c) (φ := (w1.symm.trans wc).toLinearMap) fun j x hx => by
      change wc (w1.symm x) = ((c ^ j : Fˣ) : F) • x
      have hx_neg : w1.symm x ∈ (ad F L ((IsKilling.rootSystem H).coroot α : L)).eigenspace ((-j : ℤ) : F) := by
        rw [Module.End.mem_eigenspace_iff, ad_apply] at hx ⊢
        apply w1.injective
        change w1 _ = w1 _
        rw [w1.map_lie, map_smul, LieEquiv.apply_symm_apply, ← hh_eq, TauCeti.weylAut_apply_h,
          neg_lie, hh_eq, hx, Int.cast_neg, neg_smul]
      have h1 : gs.symm (w1.symm x) = ((s ^ j : Fˣ) : F) • w1.symm x := by
        rw [TauCeti.gradingAut_symm, TauCeti.gradingAut_apply_of_mem hh s⁻¹ hx_neg,
          zpow_neg, inv_zpow, inv_inv]
      have h2 : wc (w1.symm x) = gs (w1 (gs.symm (w1.symm x))) := by
        rw [hconj_w, LieEquiv.apply_symm_apply]
      rw [h2, h1, map_smul, map_smul, LieEquiv.apply_symm_apply,
        TauCeti.gradingAut_apply_of_mem hh s hx, smul_smul]
      congr 1
      rw [← hs2, mul_zpow, Units.val_mul]
    have := LinearMap.congr_fun hmap z
    exact this.symm
  rw [hgc_eq, lieEquivToAutGroup_trans, lieEquivToAutGroup_symm]
  exact mul_mem (weylAut_mem_elementaryAutGroup tc hec_nil hfc_nil)
    (inv_mem (weylAut_mem_elementaryAutGroup t he_nil hf_nil))

/-- The map on a split torus defined by a nonsingular integer matrix is surjective
over an algebraically closed field. -/
private lemma exists_prod_zpow_eq {F ι : Type*} [Field F] [IsAlgClosed F] [Fintype ι]
    [DecidableEq ι] (C : Matrix ι ι ℤ) (hC : C.det ≠ 0) (d : ι → Fˣ) :
    ∃ c : ι → Fˣ, ∀ i, ∏ j, (c j) ^ C i j = d i := by
  classical
  have roots (u : Fˣ) : ∃ r : Fˣ, r ^ C.det = u := by
    have hp : 0 < C.det.natAbs := Int.natAbs_pos.mpr hC
    have natRoots (v : Fˣ) : ∃ r : Fˣ, r ^ C.det.natAbs = v := by
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (v : F) hp
      have hr₀ : r ≠ 0 := fun h => v.ne_zero (by rw [← hr, h, zero_pow hp.ne'])
      exact ⟨Units.mk0 r hr₀, Units.ext hr⟩
    rcases le_or_gt 0 C.det with h | h
    · obtain ⟨r, hr⟩ := natRoots u
      exact ⟨r, by calc
        r ^ C.det = r ^ (C.det.natAbs : ℤ) := congrArg (r ^ ·) (Int.natAbs_of_nonneg h).symm
        _ = u := hr⟩
    · obtain ⟨r, hr⟩ := natRoots u⁻¹
      have hd : C.det = -(C.det.natAbs : ℤ) := by omega
      exact ⟨r, by rw [hd, zpow_neg, zpow_natCast, hr, inv_inv]⟩
  choose r hr using fun i => roots (d i)
  refine ⟨fun j => ∏ k, (r k) ^ C.adjugate j k, fun i => ?_⟩
  calc
    (∏ j, (∏ k, r k ^ C.adjugate j k) ^ C i j)
        = ∏ j, ∏ k, r k ^ (C i j * C.adjugate j k) := by
          simp_rw [← Finset.prod_zpow, ← zpow_mul, mul_comm]
    _ = ∏ k, r k ^ ((C * C.adjugate) i k) := by
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun k _ => ?_
          change (∏ j, r k ^ (C i j * C.adjugate j k)) = r k ^ (∑ j, C i j * C.adjugate j k)
          induction (Finset.univ : Finset ι) using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add, ih]
    _ = r i ^ C.det := by
          rw [Matrix.mul_adjugate, Finset.prod_eq_single i]
          · simp
          · intro j _ hji
            simp [Ne.symm hji]
          · simp
    _ = d i := hr i

/-- Diagonal automorphisms agreeing on the Cartan subalgebra and the simple positive
root spaces also agree on the opposite generators and hence on the whole algebra. -/
private lemma diagonal_eq_of_agree_on_simple
    {F L : Type*} [Field F] [CharZero F] [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] [IsKilling F L] (H : LieSubalgebra F L) [H.IsCartanSubalgebra]
    [IsTriangularizable F H L] (b : (IsKilling.rootSystem H).Base) (u v : L ≃ₗ⁅F⁆ L)
    (hH : ∀ h : H, u h = v h)
    (hpos : ∀ i : b.support, ∀ x ∈ rootSpace H (i : Weight F H L), u x = v x)
    (hneg : ∀ i : b.support, ∀ y ∈ rootSpace H (-(i : Weight F H L)),
      ∃ a c : F, u y = a • y ∧ v y = c • y) : u = v := by
  classical
  choose h e f ht he hf using fun i : b.support =>
    IsKilling.exists_isSl2Triple_of_weight_isNonZero (H.isNonZero_coe_root i.1)
  have hh (i : b.support) : h i = ((IsKilling.rootSystem H).coroot i : L) :=
    (ht i).h_eq_coroot (H.isNonZero_coe_root i.1) (he i) (hf i)
  have hgen : lieSpan F L (Set.range e ∪ Set.range f) = ⊤ :=
    LieAlgebra.lieSpan_range_union_eq_top_of_mem_rootSpace b e f (fun i => hh i ▸ ht i) he hf
  have heqf (i : b.support) : u (f i) = v (f i) := by
    obtain ⟨a, c, ha, hc⟩ := hneg i _ (hf i)
    have hb : ⁅u (e i), u (f i)⁆ = ⁅v (e i), v (f i)⁆ := by
      rw [← u.map_lie, ← v.map_lie, (ht i).lie_e_f, hh]
      exact hH _
    have hn : ⁅v (e i), f i⁆ ≠ 0 := by
      intro hz
      have h0 : v (h i) = 0 := by rw [← (ht i).lie_e_f, v.map_lie, hc, lie_smul, hz, smul_zero]
      exact (ht i).h_ne_zero (v.injective (h0.trans (map_zero v).symm))
    rw [hpos i _ (he i), ha, hc, lie_smul, lie_smul] at hb
    rw [ha, hc, smul_left_injective F hn hb]
  ext x
  have hx : x ∈ lieSpan F L (Set.range e ∪ Set.range f) := hgen.symm ▸ trivial
  refine lieSpan_induction F (p := fun z _ => u z = v z) ?_ (by simp)
    (fun _ _ _ _ h₁ h₂ => by simp [h₁, h₂]) (fun _ _ _ h => by simp [h])
    (fun _ _ _ _ h₁ h₂ => by rw [u.map_lie, v.map_lie, h₁, h₂]) hx
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact hpos i _ (he i)
  · exact heqf i

/-- **Every diagonal automorphism of a semisimple Lie algebra lies in `E(L)`**
(Humphreys §16.5, p. 87, proving Jacobson's theorem directly via `gradingAut` and the Cartan
matrix adjugate). -/
theorem isDiagonalAut_mem_elementaryAutGroup {L : Type*} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] [LieAlgebra.IsKilling F L]
    (H : LieSubalgebra F L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L]
    {δ : HumphreysCh1.autGroup F L} (hδ : IsDiagonalAut H δ) :
    δ ∈ elementaryAutGroup F L := by
  classical
  obtain ⟨b⟩ := (IsKilling.rootSystem H).nonempty_base
  have hd_ex : ∀ α : b.support, ∃ d : Fˣ, ∀ x ∈ rootSpace H ((α.1 : Weight F H L) : H → F),
      HumphreysCh1.autGroupToLieEquiv δ x = (d : F) • x := by
    intro α
    obtain ⟨c, hc0, hc⟩ := hδ.2 α.1
    exact ⟨Units.mk0 c hc0, hc⟩
  choose d hd using hd_ex
  let C : Matrix b.support b.support ℤ := b.cartanMatrix
  have hC_det : C.det ≠ 0 :=
    Matrix.nondegenerate_iff_det_ne_zero.mp b.cartanMatrix_nondegenerate
  obtain ⟨c, hc⟩ := exists_prod_zpow_eq C hC_det d
  have h1app : ∀ x : L, HumphreysCh1.autGroupToLieEquiv (1 : HumphreysCh1.autGroup F L) x = x :=
    fun x => by
      change ((1 : HumphreysCh1.autGroup F L) : LinearMap.GeneralLinearGroup F L) • x = _
      rw [Subgroup.coe_one, one_smul]
  -- Each factor fixes the Cartan subalgebra and multiplies a root space by a scalar.
  have hex : ∀ S : Finset b.support, ∃ σ : HumphreysCh1.autGroup F L,
      σ ∈ elementaryAutGroup F L ∧
      (∀ h : H, HumphreysCh1.autGroupToLieEquiv σ (h : L) = (h : L)) ∧
      ∀ (γ : H.root) (x : L), x ∈ rootSpace H ((γ : Weight F H L) : H → F) →
        HumphreysCh1.autGroupToLieEquiv σ x =
          ((∏ β ∈ S, (c β) ^ ((IsKilling.rootSystem H).pairingIn ℤ γ β.1) : Fˣ) : F) • x := by
    intro S
    induction S using Finset.induction with
    | empty =>
      refine ⟨1, one_mem _, fun h => h1app _, fun γ x _ => ?_⟩
      rw [h1app, Finset.prod_empty, Units.val_one, one_smul]
    | insert a s ha ih =>
      obtain ⟨σ, hσE, hσH, hσr⟩ := ih
      refine ⟨HumphreysCh1.lieEquivToAutGroup
          (TauCeti.gradingAut (isInternal_eigenspace_coroot H a.1) (c a)) * σ,
        mul_mem (gradingAut_coroot_mem_elementaryAutGroup H a.1 (c a)) hσE,
        fun h => ?_, fun γ x hx => ?_⟩
      · rw [autGroupToLieEquiv_mul_apply, hσH, autGroupToLieEquiv_lieEquivToAutGroup]
        have hh0 : (h : L) ∈ (ad F L ((IsKilling.rootSystem H).coroot a.1 : L)).eigenspace ((0 : ℤ) : F) := by
          rw [Module.End.mem_eigenspace_iff, ad_apply,
            LieSubalgebra.lie_eq_zero_of_mem ((IsKilling.rootSystem H).coroot a.1).2 h.2]; simp
        rw [TauCeti.gradingAut_apply_of_mem _ _ hh0, zpow_zero, Units.val_one, one_smul]
      · rw [Finset.prod_insert ha, autGroupToLieEquiv_mul_apply, hσr γ x hx,
          map_smul, autGroupToLieEquiv_lieEquivToAutGroup]
        have hx_eig : x ∈ (ad F L ((IsKilling.rootSystem H).coroot a.1 : L)).eigenspace
            (((IsKilling.rootSystem H).pairingIn ℤ γ a.1 : ℤ) : F) := by
          have hl := IsKilling.lie_eq_smul_of_mem_rootSpace hx ((IsKilling.rootSystem H).coroot a.1)
          rw [LieSubalgebra.coe_bracket_of_module] at hl
          rw [Module.End.mem_eigenspace_iff, ad_apply, hl]
          have hpair := (IsKilling.rootSystem H).algebraMap_pairingIn ℤ γ a.1
          simpa [LieAlgebra.IsKilling.rootSystem_pairing_apply] using congrArg (· • x) hpair.symm
        rw [TauCeti.gradingAut_apply_of_mem _ _ hx_eig, smul_smul, Units.val_mul, mul_comm]
  obtain ⟨σ, hσ_mem, hσ_H, hprod_rt⟩ := hex Finset.univ
  have hσ_simple : ∀ α : b.support, ∀ x ∈ rootSpace H ((α.1 : Weight F H L) : H → F),
      HumphreysCh1.autGroupToLieEquiv σ x = (d α : F) • x := by
    intro α x hx
    have h := hc α
    change (∏ β : b.support, (c β) ^ ((IsKilling.rootSystem H).pairingIn ℤ α.1 β.1)) = d α at h
    rw [hprod_rt α.1 x hx, h]
  have hδ_eq_σ : δ = σ := by
    have heq := diagonal_eq_of_agree_on_simple H b
      (HumphreysCh1.autGroupToLieEquiv δ) (HumphreysCh1.autGroupToLieEquiv σ)
      (fun h => (hδ.1 h).trans (hσ_H h).symm)
      (fun i x hx => (hd i x hx).trans (hσ_simple i x hx).symm) (fun i y hy => by
        have hmem : y ∈ rootSpace H (((-i.1 : H.root) : Weight F H L) : H → F) := by
          simpa only [IsKilling.val_neg_root, Weight.coe_neg] using hy
        obtain ⟨a, _, ha⟩ := hδ.2 (-i.1)
        exact ⟨a, _, ha y hmem, hprod_rt (-i.1) y hmem⟩)
    apply Subtype.ext
    apply Units.ext
    apply LinearMap.ext
    exact fun x => DFunLike.congr_fun heq x
  rwa [hδ_eq_σ]

end HumphreysCh4
