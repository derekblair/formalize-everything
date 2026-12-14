/-
Copyright (c) 2026 Formalize-Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Humphreys.Ch4.ElementaryAutomorphisms16
import Mathlib.GroupTheory.Index

/-! # Humphreys, Exercise 16.1

The elementary automorphism group of a finite-dimensional Lie algebra over an algebraically
closed field of characteristic zero has order one exactly when the Lie algebra is nilpotent. -/

open LieAlgebra LieModule

noncomputable section

namespace HumphreysCh4

/-- In characteristic 0, if a nilpotent endomorphism `N` satisfies `exp N = 1`, then `N = 0`. -/
private lemma eq_zero_of_exp_eq_one {A : Type*} [Ring A] [Module ℚ A]
    {N : A} (hN : IsNilpotent N) (hexp : IsNilpotent.exp N = 1) : N = 0 := by
  have kills : ∀ (k : ℕ) (y : A), N ^ k * y = 0 → N * y = 0 := by
    intro k
    induction k with
    | zero =>
      intro y hy
      simp only [pow_zero, one_mul] at hy
      simp [hy]
    | succ k ih =>
      intro y hy
      have htwo : N ^ 2 * y = 0 := by
        rw [sq, mul_assoc]
        exact ih (N * y) (by rwa [← mul_assoc, ← pow_succ])
      have hsum := IsNilpotent.exp_smul_eq_sum (M := A) (m := y) (k := 2) htwo hN
      simpa [hexp, Finset.sum_range_succ] using hsum.symm
  obtain ⟨k, hk⟩ := hN
  simpa using kills k 1 (by simp [hk])

/-! ## Exercise 16.1 (p. 87): `ℰ(L) = 1 ↔ L` is nilpotent -/

section Ex16_1

variable {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]

omit [CharZero F] [IsAlgClosed F] in
private lemma nilpotent_iff_zero_space_top {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (f : Module.End F V) :
    IsNilpotent f ↔ f.maxGenEigenspace 0 = ⊤ := by
  constructor
  · rintro ⟨k, hk⟩
    apply top_unique
    intro v _
    exact (Module.End.mem_maxGenEigenspace f 0 v).2 ⟨k, by simp [hk]⟩
  · intro h
    refine ⟨Module.finrank F V, LinearMap.ext fun v => ?_⟩
    have hv : v ∈ f.maxGenEigenspace 0 := by rw [h]; trivial
    rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.End.mem_genEigenspace_nat,
      LinearMap.mem_ker] at hv
    simpa using hv

/-- **Exercise 16.1** (Humphreys p. 87): For a finite-dimensional Lie algebra `L` over an
algebraically closed field `F` of characteristic 0, `ℰ(L)` has order one
(`elementaryAutGroup F L = ⊥`, equivalently `Nat.card (elementaryAutGroup F L) = 1`)
if and only if `L` is nilpotent. -/
theorem exercise_16_1 {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] :
    (elementaryAutGroup F L = ⊥ ↔ LieRing.IsNilpotent L) ∧
    (Nat.card (elementaryAutGroup F L) = 1 ↔ LieRing.IsNilpotent L) := by
  classical
  let : LieAlgebra ℚ L := TauCeti.ratLieAlgebra F L
  have hmain : elementaryAutGroup F L = ⊥ ↔ LieRing.IsNilpotent L := by
    constructor
    · intro hbot
      have had_nil : ∀ x : L, IsNilpotent (ad F L x) := by
        intro x
        have hgen_zero : ∀ a : F, a ≠ 0 → Module.End.maxGenEigenspace (ad F L x) a = ⊥ := by
          intro a ha
          rw [_root_.eq_bot_iff]
          intro z hz
          have hz_str : IsStronglyAdNilpotent F z := ⟨x, a, ha, hz⟩
          have hz_nil : IsNilpotent (ad F L z) := isNilpotent_ad_of_isStronglyAdNilpotent hz_str
          have hexp_mem : HumphreysCh1.lieEquivToAutGroup
              (TauCeti.expAd z hz_nil.exists_pow_apply_eq_zero) ∈ elementaryAutGroup F L :=
            expAd_mem_elementaryAutGroup z hz_str
          rw [hbot, Subgroup.mem_bot] at hexp_mem
          have hexp1 : IsNilpotent.exp (ad F L z) = 1 := by
            apply LinearMap.ext; intro v
            have hv := congrArg (fun g : HumphreysCh1.autGroup F L =>
              HumphreysCh1.autGroupToLieEquiv g v) hexp_mem
            rw [one_apply_eq_self, ← TauCeti.expAd_apply (K := F) z hz_nil v]
            simpa only [autGroupToLieEquiv_lieEquivToAutGroup, autGroupToLieEquiv_one,
              LieEquiv.refl_apply] using hv
          have hadz0 : ad F L z = 0 := eq_zero_of_exp_eq_one hz_nil hexp1
          have hxz : ⁅x, z⁆ = 0 := by
            have hzx : ⁅z, x⁆ = 0 := LinearMap.congr_fun hadz0 x
            rw [← lie_skew, hzx, neg_zero]
          have hz₀ : z ∈ (ad F L x).maxGenEigenspace 0 := by
            apply Module.End.eigenspace_le_maxGenEigenspace
            exact Module.End.mem_eigenspace_iff.mpr (by simpa using hxz)
          exact (ad F L x).independent_maxGenEigenspace.pairwiseDisjoint ha |>.le_bot ⟨hz, hz₀⟩
        have htop : Module.End.maxGenEigenspace (ad F L x) 0 = ⊤ := by
          have hsup := Module.End.iSup_maxGenEigenspace_eq_top (ad F L x)
          rw [eq_top_iff, ← hsup]
          refine iSup_le fun a => ?_
          by_cases ha : a = 0
          · subst ha; exact le_rfl
          · rw [hgen_zero a ha]; exact bot_le
        exact (nilpotent_iff_zero_space_top _).mpr htop
      exact (LieAlgebra.isNilpotent_iff_forall (R := F) (L := L)).mpr had_nil
    · intro hnil
      rw [_root_.eq_bot_iff, elementaryAutGroup, Subgroup.closure_le]
      rintro g ⟨x, ⟨y, a, ha, hx⟩, rfl⟩
      have hy_nil := (LieAlgebra.isNilpotent_iff_forall (R := F) (L := L)).mp hnil y
      have hx₀ : x ∈ (ad F L y).maxGenEigenspace 0 := by
        rw [(nilpotent_iff_zero_space_top _).mp hy_nil]
        trivial
      have hx0 : x = 0 :=
        (ad F L y).independent_maxGenEigenspace.pairwiseDisjoint ha |>.le_bot ⟨hx, hx₀⟩
      subst hx0
      apply Subgroup.mem_bot.mpr
      apply Subtype.ext; apply Units.ext; apply LinearMap.ext; intro v
      have hzero : IsStronglyAdNilpotent F (0 : L) := ⟨y, a, ha, hx⟩
      exact TauCeti.expAd_apply_of_lie_eq_zero
        (isNilpotent_ad_of_isStronglyAdNilpotent hzero).exists_pow_apply_eq_zero (zero_lie v)
  exact ⟨hmain, Subgroup.card_eq_one.trans hmain⟩

end Ex16_1

end HumphreysCh4
