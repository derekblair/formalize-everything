import Humphreys.Ch6.CharacterBasis

/-! # Exercise 24.8. Cancellation in a singular orbit -/
namespace HumphreysCh6
open LieAlgebra Module TauCeti RootPairing
open scoped Classical
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  (b : (IsKilling.rootSystem H).Base)
local notation "P" => IsKilling.rootSystem H

theorem dominant_translate [Finite (IsKilling.rootSystem H).weylGroup] {μ : Dual K H}
    (hint : IsIntegralWeight μ) :
    ∃ w : (P).weylGroup, IsDominantIntegral b (w • μ) := by
  obtain ⟨ν, hν, hmax⟩ := maximal_in_finset b ((P).weylWeightOrbit μ)
    ⟨μ, self_mem_weylWeightOrbit μ⟩
  obtain ⟨w, rfl⟩ := mem_weylWeightOrbit.mp hν
  refine ⟨w, dominant_of_maximal b hmax ?_ ?_⟩
  · intro i
    have h := smul_mem_weylWeightOrbit (weylGroup.ofIdx P i * w) μ
    rwa [mul_smul, weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul] at h
  · intro i
    rw [show (P).coroot' i (w • μ) = _ from (P).coroot'_smul w.val i μ]
    obtain ⟨z, hz⟩ := hint.exists_int_apply_coroot
      (w.val.indexEquiv.symm i : LieModule.Weight K H L)
    exact ⟨z, by rw [rootSystem_coroot'_apply, IsKilling.rootSystem_coroot_apply, hz]⟩

theorem exercise_24_8 [Fintype (IsKilling.rootSystem H).weylGroup] {μ : Dual K H}
    (hint : IsIntegralWeight μ) {w : (P).weylGroup} (hne : w ≠ 1) (hw : w • μ = μ) :
    ∑ g : (P).weylGroup, (if g • μ = μ then (weylSign P b g : ℤ) else 0) = 0 := by
  have := (P).flip_isReduced
  obtain ⟨v, hv⟩ := dominant_translate b hint
  obtain ⟨i, hi, hz⟩ : ∃ i ∈ b.support, (P).coroot' i (v • μ) = 0 := by
    by_contra! h
    have ht : v * w * v⁻¹ = 1 := by
      apply eq_one_of_smul_eq_self_of_forall_coroot'_eq_natCast_add_one (b := b)
        (x := v • μ)
      · intro i hi
        obtain ⟨n, hn⟩ := isDominantIntegral_iff_forall_coroot'.mp hv i hi
        cases n with
        | zero => exact (h i hi (by simpa using hn)).elim
        | succ k => exact ⟨k, by simpa using hn⟩
      · rw [mul_smul, inv_smul_smul, mul_smul, hw]
    exact hne (by simpa [mul_assoc] using congrArg (fun a => v⁻¹ * a * v) ht)
  let r := v⁻¹ * weylGroup.ofIdx P i * v
  have hr : r • μ = μ := by
    dsimp [r]
    rw [mul_smul, mul_smul, weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
      (P).reflection_apply, hz, zero_smul, sub_zero, inv_smul_smul]
  have hs : weylSign P b r = -1 := by simp [r, weylSign_ofIdx]
  let f := fun g : (P).weylGroup => if g • μ = μ then (weylSign P b g : ℤ) else 0
  have h := Equiv.sum_comp (Equiv.mulRight r) f
  have hf (g : (P).weylGroup) : f (Equiv.mulRight r g) = -f g := by
    simp [f, mul_smul, hr, hs, apply_ite]
  simp only [hf, Finset.sum_neg_distrib] at h
  change ∑ g, f g = 0
  omega
end HumphreysCh6
