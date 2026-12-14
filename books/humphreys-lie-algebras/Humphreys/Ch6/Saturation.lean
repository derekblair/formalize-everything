import TauCeti.Algebra.Lie.HighestWeight.Reflection
import TauCeti.Algebra.Lie.Weights.WeightLattice
import Humphreys.Ch6.Singular
import TauCeti.LinearAlgebra.RootSystem.Opposition
import TauCeti.Algebra.Lie.Weights.Integrality
import TauCeti.Algebra.Lie.Weights.WeylInvariance

/-! # Proposition 21.3. Saturation and the orbit test -/
namespace HumphreysCh6
open LieAlgebra LieModule Module TauCeti
open scoped Classical
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  (b : (IsKilling.rootSystem H).Base)
local notation "P" => IsKilling.rootSystem H

private theorem positive_direction {d : Dual K H} (hd : d ≠ 0) (f : H.root → ℕ)
    (hf : d = ∑ i ∈ b.support, f i • (P).root i) :
    ∃ i ∈ b.support, 0 < f i ∧ ∃ z : ℤ, (P).coroot' i d = (z : K) ∧ 0 < z := by
  have hm := (mem_posRootCone P b).mpr ⟨f,hf⟩
  by_contra! hn
  have hneg : ∀ i ∈ b.support, ∃ n : ℕ, (P).coroot' i (-d) = (n : K) := by
    intro i hi
    let z := ∑ j ∈ b.support, (f j : ℤ) * (P).pairingIn ℤ j i
    have hz : (P).coroot' i d = (z : K) := by
      rw [hf, map_sum]
      unfold z
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      have hp := (P).algebraMap_pairingIn ℤ j i
      rw [map_nsmul, (P).root_coroot'_eq_pairing, nsmul_eq_mul]
      simp only [algebraMap_int_eq, Int.coe_castRingHom] at hp
      rw [hp]
    have hz' : z ≤ 0 := by
      by_cases h : 0 < f i
      · exact hn i hi h z hz
      apply Finset.sum_nonpos
      intro j hj
      by_cases he : j = i
      · simp [he, Nat.eq_zero_of_not_pos h]
      exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _)
        (b.pairingIn_le_zero_of_ne he hj hi)
    refine ⟨(-z).toNat, ?_⟩
    rw [map_neg, hz, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_neg]
  have := (P).flip_isReduced
  have h1 := sub_weylGroup_smul_mem_posRootCone_of_dominantIntegral hneg (longestElement P b)
  have h2 := neg_smul_mem_posRootCone_longestElement hm
  exact hd (eq_zero_of_add_eq_zero_of_mem_posRootCone P b hm
    (add_mem h1 h2) (by rw [smul_neg]; abel))

variable {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [FiniteDimensional K M]

theorem dominant_below_weight {μ χ : Dual K H} (hm : IsDominantIntegral b μ)
    (hc : genWeightSpace M (χ : H → K) ≠ ⊥) (hu : χ - μ ∈ posRootCone P b) :
    genWeightSpace M (μ : H → K) ≠ ⊥ := by
  obtain ⟨f,hf⟩ := (mem_posRootCone P b).mp hu
  clear hu
  generalize hn : ∑ i ∈ b.support, f i = n
  induction n using Nat.strong_induction_on generalizing χ f with
  | ind n ih =>
    by_cases h : χ - μ = 0
    · rwa [← sub_eq_zero.mp h]
    obtain ⟨i, hi, hfi, z, hz, hp⟩ := positive_direction b h f hf
    obtain ⟨m, hm'⟩ := isDominantIntegral_iff_forall_coroot'.mp hm i hi
    rw [map_sub, hm', sub_eq_iff_eq_add, rootSystem_coroot'_apply] at hz
    have hl := genWeightSpace_sub_root_ne_bot_of_one_le hc
      (i := i) (z := z + m) (by simpa using hz) (by omega)
    let g := fun j => if j = i then f j - 1 else f j
    have hg (j) : f j = g j + if j = i then 1 else 0 := by
      by_cases e : j = i
      · subst j; simp [g]; omega
      · simp [g, e]
    have hsum := hn
    simp_rw [hg] at hsum hf
    simp only [Finset.sum_add_distrib, add_smul, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', ite_eq_left hi] at hsum hf
    exact ih (∑ j ∈ b.support, g j) (by omega) hl g (by
      rw [sub_right_comm, hf, add_sub_cancel_right]) rfl


variable [Finite (IsKilling.rootSystem H).weylGroup] {lam μ : Dual K H}

theorem proposition_21_3 (hl : IsDominantIntegral b lam) (hm : IsIntegralWeight μ) :
    genWeightSpace (irreducibleQuotient b lam) (μ : H → K) ≠ ⊥ ↔
      ∀ w : (P).weylGroup, lam - w • μ ∈ posRootCone P b := by
  let _ := isIrreducible_irreducibleQuotient b lam
  let _ := finiteDimensional_irreducibleQuotient_of_isDominantIntegral hl
  have hv := isHighestWeightVector_irreducibleQuotientGenerator b lam
  constructor
  · exact fun h w =>
      sub_weylGroup_smul_mem_posRootCone_of_genWeightSpace_ne_bot_of_isHighestWeightVector
        hv hl w h
  · intro h
    obtain ⟨w, hw⟩ := dominant_translate b hm
    apply (genWeightSpace_weylGroup_smul_eq_bot_iff hv hl w μ).not.mp
    exact dominant_below_weight b hw hv.genWeightSpace_ne_bot (h w)

omit [Finite (IsKilling.rootSystem H).weylGroup] in
private theorem cone_segment {x d : Dual K H} {k z : ℤ}
    (hx : x ∈ posRootCone P b) (hz : x + z • d ∈ posRootCone P b)
    (hd : d ∈ posRootCone P b ∨ -d ∈ posRootCone P b)
    (hk : 0 ≤ k ∧ k ≤ z ∨ z ≤ k ∧ k ≤ 0) : x + k • d ∈ posRootCone P b := by
  have step {a : ℤ} {v : Dual K H} (ha : 0 ≤ a) (hv : v ∈ posRootCone P b) :
      a • v ∈ posRootCone P b := by
    simpa only [← natCast_zsmul, Int.toNat_of_nonneg ha] using
      (posRootCone P b).nsmul_mem hv a.toNat
  rcases hk with h | h <;> rcases hd with h' | h'
  · exact add_mem hx (step h.1 h')
  · convert add_mem hz (step (show 0 ≤ z-k by omega) h') using 1
    rw [smul_neg, sub_smul]; abel
  · convert add_mem hz (step (show 0 ≤ k-z by omega) h') using 1
    rw [sub_smul]; abel
  · simpa using add_mem hx (step (show 0 ≤ -k by omega) h')

theorem proposition_21_3_string (hl : IsDominantIntegral b lam)
    (hμ : genWeightSpace (irreducibleQuotient b lam) (μ : H → K) ≠ ⊥)
    (i : H.root) {k z : ℤ} (hz : (P).coroot' i μ = (z : K))
    (hk : 0 ≤ k ∧ k ≤ z ∨ z ≤ k ∧ k ≤ 0) :
    genWeightSpace (irreducibleQuotient b lam)
      ((μ - k • (P).root i : Dual K H) : H → K) ≠ ⊥ := by
  let _ := finiteDimensional_irreducibleQuotient_of_isDominantIntegral hl
  have hm : IsIntegralWeight μ := isIntegralWeight_of_weight
    (⟨μ,hμ⟩ : Weight K H (irreducibleQuotient b lam))
  have hi : IsIntegralWeight ((P).root i) := isIntegralWeight_of_weight (i : Weight K H L)
  apply (proposition_21_3 b hl (hm.sub (hi.zsmul k))).mpr
  intro w
  have hu := (proposition_21_3 b hl hm).mp hμ
  have hr := hu (w * RootPairing.weylGroup.ofIdx P i)
  rw [mul_smul, RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
    (P).reflection_apply, hz, Int.cast_smul_eq_zsmul, smul_sub, smul_comm w, show ∀ a b c : Dual K H, a - (b-c) = a-b+c by intros; abel] at hr
  rw [smul_sub, smul_comm w, show ∀ a b c : Dual K H, a - (b-c) = a-b+c by intros; abel]
  apply cone_segment b (hu w) _ _ hk
  · exact hr
  · rw [show w • (P).root i = _ from (RootPairing.Equiv.root_indexEquiv_eq_smul P i w.val).symm]
    exact b.root_mem_or_neg_mem _

omit [Finite (IsKilling.rootSystem H).weylGroup] in
/-- A dominant element of the root lattice has no negative simple
coefficients. Apply the positive-direction argument to its negative part. -/
theorem dominant_root_span (hl : IsDominantIntegral b lam)
    (h : lam ∈ Submodule.span ℤ (Set.range (P).root)) : lam ∈ posRootCone P b := by
  have h' : lam ∈ Submodule.span ℤ ((P).root '' b.support) :=
    Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact b.root_mem_span_int j) h
  obtain ⟨f,hf⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℤ).mp h'
  let p := fun i => (f i).toNat
  let n := fun i => (-f i).toNat
  let d := ∑ i ∈ b.support, n i • (P).root i
  have he : lam + d = ∑ i ∈ b.support, p i • (P).root i := by
    rw [← hf, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← natCast_zsmul, ← add_smul, ← natCast_zsmul]
    congr 1
    simp only [n,p]; omega
  by_cases hd : d = 0
  · rw [hd, add_zero] at he
    exact (mem_posRootCone P b).mpr ⟨p,he⟩
  obtain ⟨i, hi, hni, z, hz, hp⟩ := positive_direction b hd n rfl
  have hpi : p i = 0 := by simp only [n] at hni; simp only [p]; omega
  obtain ⟨m,hm⟩ := isDominantIntegral_iff_forall_coroot'.mp hl i hi
  let t := ∑ j ∈ b.support, (p j : ℤ) * (P).pairingIn ℤ j i
  have ht : t ≤ 0 := by
    apply Finset.sum_nonpos
    intro j hj
    by_cases hj' : j = i
    · simp [hj', hpi]
    exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _)
      (b.pairingIn_le_zero_of_ne hj' hj hi)
  have hc : (((m : ℤ) + z : ℤ) : K) = (t : K) := by
    rw [Int.cast_add, Int.cast_natCast, ← hm, ← hz, ← map_add, he, map_sum]
    unfold t
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    have hq := (P).algebraMap_pairingIn ℤ j i
    rw [map_nsmul, (P).root_coroot'_eq_pairing, nsmul_eq_mul]
    simp only [algebraMap_int_eq, Int.coe_castRingHom] at hq
    rw [hq]
  have := Int.cast_injective hc
  omega

theorem exercise_21_3 (hl : IsDominantIntegral b lam) :
    genWeightSpace (irreducibleQuotient b lam) ((0 : Dual K H) : H → K) ≠ ⊥ ↔
      lam ∈ Submodule.span ℤ (Set.range (P).root) := by
  rw [proposition_21_3 b hl isIntegralWeight_zero]
  simp only [smul_zero, sub_zero, forall_const]
  refine ⟨fun h => ?_, dominant_root_span b hl⟩
  obtain ⟨f, hf⟩ := (mem_posRootCone P b).mp h
  rw [hf]
  exact Submodule.sum_mem _ fun i _ =>
    nsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _

end HumphreysCh6
