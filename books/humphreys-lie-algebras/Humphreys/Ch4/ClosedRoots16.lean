/-
Copyright (c) 2026 Formalize-Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import Mathlib.Tactic
import TauCeti.LinearAlgebra.RootSystem.Weyl.Bases
import TauCeti.LinearAlgebra.RootSystem.Height

/-! # Closed asymmetric sets of roots (Humphreys, Exercise 16.3)

Among Weyl chambers with the fewest negative roots from the given set, choose an offending root
closest to height zero. A simple reflection either reduces its distance or gives a simple root
whose sum with it belongs to the set and has smaller distance. -/

open RootPairing
namespace HumphreysCh4

/-- Every addition-closed set containing no opposite roots lies in a positive system. -/
theorem exists_base_of_closed_asymmetric_roots
    {ι F M N : Type*} [Field F] [CharZero F] [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] [Finite ι] (P : RootPairing ι F M N)
    [P.IsRootSystem] [P.IsReduced] [P.IsCrystallographic]
    (S : Set ι) (hclosed : ∀ i ∈ S, ∀ j ∈ S, ∀ k, P.root i + P.root j = P.root k → k ∈ S)
    (hasym : ∀ i ∈ S, ∀ j ∈ S, P.root i + P.root j ≠ 0) :
    ∃ b : P.Base, S ⊆ TauCeti.posRoots P b := by
  classical
  obtain ⟨b⟩ := P.nonempty_base
  let := Fintype.ofFinite ι
  have : Finite P.weylGroup := P.finite_weylGroup
  let bad (w : P.weylGroup) := Finset.univ.filter fun i => i ∈ S ∧ ¬ b.IsPos (P.weylGroupToPerm w i)
  have mem_bad {w : P.weylGroup} {i : ι} : i ∈ bad w ↔ i ∈ S ∧ ¬ b.IsPos (P.weylGroupToPerm w i) := by
    simp [bad]
  obtain ⟨w₀, hw₀⟩ := Finite.exists_min (fun w : P.weylGroup => (bad w).card)
  suffices hempty : bad w₀ = ∅ by
    let b' := b.map (w₀⁻¹ : P.Aut)
    refine ⟨b', fun i hi => ?_⟩
    have hp : b.IsPos (P.weylGroupToPerm w₀ i) := by
      by_contra hn
      have h := mem_bad.2 (And.intro hi hn)
      simp [hempty] at h
    have hinv : Set.MapsTo (P.weylGroupToPerm w₀⁻¹) (TauCeti.posRoots P b) (TauCeti.posRoots P b') :=
      TauCeti.map_eq_iff_mapsTo_posRoots.mp rfl
    simpa using hinv hp
  by_contra hne
  -- Minimize the distance of a negative root from height zero over all chambers attaining the
  -- optimal number of negatives.
  let T : Set (P.weylGroup × ι) := {p | (bad p.1).card = (bad w₀).card ∧ p.2 ∈ bad p.1}
  have hT : T.Nonempty := by
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hne
    exact ⟨(w₀, i), rfl, hi⟩
  obtain ⟨⟨w,i⟩, hw, hmin⟩ :=
    T.exists_min_image (fun p => -b.height (P.weylGroupToPerm p.1 p.2)) (Set.toFinite _) hT
  obtain ⟨hwcard, hi⟩ := hw
  obtain ⟨hiS, hiNeg⟩ := mem_bad.1 hi
  let a := P.weylGroupToPerm w i
  have ha : b.height a < 0 := TauCeti.height_neg_of_mem_negRoots P b hiNeg
  have hapos : b.IsPos (P.reflectionPerm a a) := (TauCeti.isPos_reflectionPerm_self_iff_mem_negRoots P b a).2 hiNeg
  obtain ⟨j, hj, hpair⟩ := hapos.exists_mem_support_pos_pairingIn
  rw [P.zero_lt_pairingIn_iff', P.pairingIn_reflectionPerm_self_left] at hpair
  have hn : P.pairingIn ℤ a j < 0 := by omega
  by_cases hjS : ∃ u ∈ S, P.weylGroupToPerm w u = j
  · -- The simple root is in the transported set. Closure gives a root of height one greater.
    obtain ⟨u, hu, rfl⟩ := hjS
    have hne' : P.root a ≠ -P.root (P.weylGroupToPerm w u) := by
      intro heq
      apply hasym i hiS u hu
      apply MulAction.injective w
      change w • (P.root i + P.root u) = w • (0 : M)
      rw [smul_zero, smul_add, P.weylGroup_apply_root, P.weylGroup_apply_root]
      exact eq_neg_iff_add_eq_zero.mp heq
    obtain ⟨k, hk⟩ := P.root_add_root_mem_of_pairingIn_neg hn hne'
    obtain ⟨v, rfl⟩ := (P.weylGroupToPerm w).surjective k
    have hvS : v ∈ S := by
      apply hclosed i hiS u hu
      apply MulAction.injective w
      simpa only [smul_add, P.weylGroup_apply_root] using hk.symm
    have hht := b.height_add hk
    rw [b.height_one_of_mem_support hj] at hht
    have hz := b.height_ne_zero (P.weylGroupToPerm w v)
    have hneg : b.height (P.weylGroupToPerm w v) < 0 := by omega
    have hvT : (w, v) ∈ T := ⟨hwcard, mem_bad.2 ⟨hvS, fun hp => by
      exact (not_lt_of_ge hneg.le) (b.isPos_iff.1 hp)⟩⟩
    have bound := hmin (w,v) hvT
    change -b.height a ≤ -b.height (P.weylGroupToPerm w v) at bound
    omega
  · -- Otherwise the wall crossing introduces no new negatives. Minimality of the count forces
    -- this root to stay negative, but the reflection strictly increases its height.
    let w' := weylGroup.ofIdx P j * w
    have hsub : bad w' ⊆ bad w := by
      intro v hv
      obtain ⟨hvS, hvneg⟩ := mem_bad.1 hv
      refine mem_bad.2 ⟨hvS, fun hp => hvneg ?_⟩
      change b.IsPos (P.weylGroupToPerm (weylGroup.ofIdx P j * w) v)
      rw [P.weylGroupToPerm_ofIdx_mul_apply]
      exact hp.reflectionPerm hj (fun h => hjS ⟨v, hvS, h⟩)
    have heq : bad w' = bad w := Finset.eq_of_subset_of_card_le hsub (hwcard.trans_le (hw₀ w'))
    have hiT : (w',i) ∈ T := ⟨by change (bad w').card = _; rw [heq]; exact hwcard, heq.symm ▸ hi⟩
    have hht : b.height (P.weylGroupToPerm w' i) = b.height a - P.pairingIn ℤ a j := by
      rw [show P.weylGroupToPerm w' i = P.reflectionPerm j a from P.weylGroupToPerm_ofIdx_mul_apply w j i,
        b.height_reflectionPerm_of_mem_support hj]
    have bound := hmin (w', i) hiT
    change -b.height a ≤ -b.height (P.weylGroupToPerm w' i) at bound
    omega

/-- **Exercise 16.3** (Humphreys p. 87). -/
alias exercise_16_3 := exists_base_of_closed_asymmetric_roots

end HumphreysCh4
