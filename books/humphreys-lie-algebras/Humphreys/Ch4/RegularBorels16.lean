/-
Copyright (c) 2026 Formalize-Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Humphreys.Ch4.ParabolicSubalgebras16
import Humphreys.Ch4.EngelSubalgebras15
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import TauCeti.Algebra.Lie.InnerAutomorphism
import Mathlib.Algebra.Lie.CartanCriterion

/-! # Regular Cartan elements and Borel subalgebras (Humphreys, Exercise 16.5) -/

open LieAlgebra LieModule
noncomputable section
namespace HumphreysCh4
variable {F L : Type*} [Field F] [CharZero F] [IsAlgClosed F]
  [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [LieAlgebra.IsKilling F L]

/-- A vanishing root gives a one-parameter family of distinct Borels containing the element. -/
theorem infinite_borels_of_vanishing_root (H : LieSubalgebra F L) [H.IsCartanSubalgebra]
    (x : H) (α : H.root) (hx : α.1 x = 0) :
    Set.Infinite {B : LieSubalgebra F L | IsBorelSubalgebra B ∧ (x : L) ∈ B} := by
  classical
  obtain ⟨b⟩ := (IsKilling.rootSystem H).nonempty_base
  obtain ⟨γ, hγ, hγx⟩ : ∃ γ : H.root, γ ∈ TauCeti.negRoots (IsKilling.rootSystem H) b ∧
      γ.1 x = 0 := by
    rcases TauCeti.mem_posRoots_or_mem_negRoots (IsKilling.rootSystem H) b α with h | h
    · let γ := (IsKilling.rootSystem H).reflectionPerm α α
      apply Exists.intro γ
      refine ⟨(TauCeti.reflectionPerm_self_mem_negRoots_iff_mem_posRoots _ _ α).2 h, ?_⟩
      have hneg : γ.1 x = -(α.1 x) := LinearMap.congr_fun
        (((IsKilling.rootSystem H).root_reflectionPerm α α).trans
          ((IsKilling.rootSystem H).reflection_apply_self α)) x
      simpa [hx] using hneg
    · exact ⟨α, h, hx⟩
  obtain ⟨f, hf, hne⟩ := γ.1.exists_ne_zero
  let B := TauCeti.borelSubalgebra H b
  have hfB : f ∉ B := by
    intro h
    exact hne ((TauCeti.isCompl_negativeNilradical_borelSubalgebra H b).disjoint.le_bot
      ⟨TauCeti.mem_negativeNilradical_of_mem_rootSpace H b hγ hf, h⟩)
  have hnil (c : F) : IsNilpotent (ad F L (c • f)) := by
    rw [map_smul]
    exact (LieAlgebra.isNilpotent_ad_of_mem_rootSpace H (H.isNonZero_coe_root γ) hf).smul c
  let : LieAlgebra ℚ L := TauCeti.ratLieAlgebra F L
  let e (c : F) := TauCeti.expAd (c • f) (hnil c).exists_pow_apply_eq_zero
  let Bc (c : F) := B.map (e c).toLieHom
  have hef (c : F) : e c f = f :=
    TauCeti.expAd_apply_of_lie_eq_zero _ (by rw [smul_lie, lie_self, smul_zero])
  have heh (c : F) (h : H) : e c h = (h : L) - (c * γ.1 h) • f := by
    have hh : ⁅c • f, (h : L)⁆ = -((c * γ.1 h) • f) := by
      have ha : ⁅(h : L), f⁆ = γ.1 h • f := IsKilling.lie_eq_smul_of_mem_rootSpace hf h
      rw [smul_lie, ← lie_skew f, ha,
        smul_neg, smul_smul]
    have hh' : ⁅c • f, ⁅c • f, (h : L)⁆⁆ = 0 := by rw [hh, lie_neg, lie_smul, smul_lie,
      lie_self, smul_zero, smul_zero, neg_zero]
    exact (TauCeti.expAd_apply_of_lie_lie_eq_zero _ hh').trans (by rw [hh, sub_eq_add_neg])
  have hmem (c : F) : Bc c ∈ {B' : LieSubalgebra F L | IsBorelSubalgebra B' ∧ (x : L) ∈ B'} := by
    refine ⟨isBorelSubalgebra_map_equiv _ (isBorelSubalgebra_standard H b), x,
      TauCeti.le_borelSubalgebra H b x.2, ?_⟩
    change e c (x : L) = (x : L)
    simpa only [hγx, mul_zero, zero_smul, sub_zero] using heh c x
  have hfn (c : F) : f ∉ Bc c := by
    rintro ⟨y, hy, heq⟩
    exact hfB (((e c).injective (heq.trans (hef c).symm)) ▸ hy)
  obtain ⟨h, hh⟩ : ∃ h : H, γ.1 h ≠ 0 := by
    by_contra! hall
    exact H.isNonZero_coe_root γ (funext hall)
  have inj : Function.Injective Bc := by
    intro c d hcd
    have h₁ : (h : L) - (c * γ.1 h) • f ∈ Bc d := by
      rw [← heh, ← hcd]
      exact ⟨h, TauCeti.le_borelSubalgebra H b h.2, rfl⟩
    have h₂ : (h : L) - (d * γ.1 h) • f ∈ Bc d := by
      rw [← heh]
      exact ⟨h, TauCeti.le_borelSubalgebra H b h.2, rfl⟩
    by_contra hne'
    apply hfn d
    apply ((Bc d).toSubmodule.smul_mem_iff (mul_ne_zero (sub_ne_zero.mpr hne') hh)).1
    have hdiff := (Bc d).sub_mem h₂ h₁
    have eqv : ((c - d) * γ.1 h) • f = ((h : L) - (d * γ.1 h) • f) - ((h : L) - (c * γ.1 h) • f) := by module
    rw [eqv]; exact hdiff
  exact (Set.infinite_range_of_injective inj).mono (by rintro _ ⟨c, rfl⟩; exact hmem c)

/-- If a Cartan element is not regular, some root vanishes on it. In a semisimple Lie algebra,
nonvanishing on every root forces its Engel subalgebra to be its Cartan subalgebra. -/
theorem exists_vanishing_root_of_not_regular (H : LieSubalgebra F L) [hH : H.IsCartanSubalgebra]
    (x : H) (hn : ¬ IsRegularElem F (x : L)) : ∃ α : H.root, α.1 x = 0 := by
  classical
  by_contra! hall
  apply hn
  let E := LieSubalgebra.engel F (x : L)
  have hHE : H ≤ E := nilpotentSubalgebra_le_engel H x
  suffices h : E = H by change E.IsCartanSubalgebra; rwa [h]
  apply le_antisymm _ hHE
  change E.toSubmodule ≤ H.toSubmodule
  rw [submodule_eq_iSup_inf_rootSpace_of_triangularizable H E.toSubmodule
    (fun h hh u hu => E.lie_mem (hHE hh) hu)]
  refine iSup_le fun w => ?_
  by_cases hw : w.IsZero
  · intro z hz
    have hmem := hz.2
    rw [show (w : H → F) = 0 from hw, LieAlgebra.rootSpace_zero_eq F L H] at hmem
    exact hmem
  · intro z hz
    let α : H.root := ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
    have hgen : z ∈ (ad F L (x : L)).maxGenEigenspace (w x) :=
      genWeightSpace_le_genWeightSpaceOf L x (w : H → F) hz.2
    have hz0 : z ∈ (ad F L (x : L)).maxGenEigenspace 0 := by
      obtain ⟨n, h⟩ := (LieSubalgebra.mem_engel_iff F (x : L) z).1 hz.1
      exact (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨n, by simpa using h⟩
    have hzero : z = 0 :=
      (ad F L (x : L)).independent_maxGenEigenspace.pairwiseDisjoint (hall α) |>.le_bot ⟨hgen, hz0⟩
    rw [hzero]; exact H.zero_mem

/-- A nonregular element of a Cartan subalgebra lies in infinitely many Borels (Exercise 16.5). -/
theorem infinite_borels_of_not_regular_cartan (H : LieSubalgebra F L) [H.IsCartanSubalgebra]
    (x : H) (hn : ¬ IsRegularElem F (x : L)) :
    Set.Infinite {B : LieSubalgebra F L | IsBorelSubalgebra B ∧ (x : L) ∈ B} := by
  obtain ⟨α, hα⟩ := exists_vanishing_root_of_not_regular H x hn
  exact infinite_borels_of_vanishing_root H x α hα

end HumphreysCh4
