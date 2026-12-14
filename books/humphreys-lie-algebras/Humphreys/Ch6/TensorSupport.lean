import Humphreys.Ch6.Saturation
import Humphreys.Ch6.Tensor
import Humphreys.Ch6.Diagrams

/-! # Exercise 24.12. Support and stable range of tensor products -/
namespace HumphreysCh6
open LieAlgebra LieModule Module TauCeti RootPairing
open scoped Classical
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  (b : (IsKilling.rootSystem H).Base)
local notation "P" => IsKilling.rootSystem H
local notation "ρ" => weylVector P b
variable [Fintype (IsKilling.rootSystem H).weylGroup] {lam mu nu : Dual K H}

private theorem move_to_top (hm : IsDominantIntegral b mu)
    {a q : Dual K H} (ha : IsDominantIntegral b a) (hq : IsDominantIntegral b q)
    (w : (P).weylGroup)
    (hw : genWeightSpace (irreducibleQuotient b mu) ((q - w • a : Dual K H) : H → K) ≠ ⊥) :
    genWeightSpace (irreducibleQuotient b mu) ((q - a : Dual K H) : H → K) ≠ ⊥ := by
  let S := ((P).weylWeightOrbit a).filter fun x =>
    genWeightSpace (irreducibleQuotient b mu) ((q - x : Dual K H) : H → K) ≠ ⊥
  obtain ⟨x,hx,hmax⟩ := maximal_in_finset b S
    ⟨_, Finset.mem_filter.mpr ⟨smul_mem_weylWeightOrbit w a,hw⟩⟩
  obtain ⟨ho, hχ⟩ := Finset.mem_filter.mp hx
  obtain ⟨v,rfl⟩ := mem_weylWeightOrbit.mp ho
  have hd : IsDominantIntegral b (v • a) := by
    rw [isDominantIntegral_iff_forall_coroot']
    intro i hi
    obtain ⟨z,hz⟩ := ha.isIntegralWeight.exists_int_apply_coroot
      (v.val.indexEquiv.symm i : Weight K H L)
    have he : (P).coroot' i (v • a) = (z : K) := by
      rw [show (P).coroot' i (v • a) = _ from (P).coroot'_smul v.val i a,
        rootSystem_coroot'_apply, IsKilling.rootSystem_coroot_apply, hz]
    cases z with
    | ofNat k => exact ⟨k, by simpa using he⟩
    | negSucc k =>
      let y := (P).reflection i (v • a)
      have hy : y = v • a + (k+1) • (P).root i := by
        rw [show y = _ from (P).reflection_apply i (v • a), he, Int.cast_smul_eq_zsmul,
          negSucc_zsmul, sub_neg_eq_add]
      have hr : y ∈ (P).weylWeightOrbit a := by
        have h := smul_mem_weylWeightOrbit (weylGroup.ofIdx P i * v) a
        rwa [mul_smul, weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul] at h
      obtain ⟨m,hm'⟩ := isDominantIntegral_iff_forall_coroot'.mp hq i hi
      have hp : (P).coroot' i (q - v • a) = (((m : ℤ) - Int.negSucc k : ℤ) : K) := by
        rw [map_sub, he, hm', Int.cast_sub, Int.cast_natCast]
      have hs := proposition_21_3_string b hm hχ i hp
        (k := ((k+1 : ℕ) : ℤ)) (Or.inl ⟨by omega, by omega⟩)
      rw [natCast_zsmul, ← sub_add_eq_sub_sub, ← hy] at hs
      have hy' : y - v • a = (k+1) • (P).root i := by rw [hy, add_sub_cancel_left]
      have hn := hmax y (Finset.mem_filter.mpr ⟨hr,hs⟩) (hy'.symm ▸ nsmul_mem
        (root_mem_posRootCone_of_mem_posRoots P b (support_subset_posRoots P b hi)) (k+1))
      rw [hn, sub_self] at hy'
      exact False.elim ((smul_ne_zero (Nat.succ_ne_zero k) ((P).ne_zero i)) hy'.symm)
  have := (P).flip_isReduced
  rwa [weylGroup_smul_eq_self_of_dominantIntegral
    (isDominantIntegral_iff_forall_coroot'.mp ha)
    (isDominantIntegral_iff_forall_coroot'.mp hd)] at hχ

theorem exercise_24_12_support (hl : IsDominantIntegral b lam) (hm : IsDominantIntegral b mu)
    (hn : IsDominantIntegral b nu) (h : tensorMultiplicity b lam mu nu ≠ 0) :
    genWeightSpace (irreducibleQuotient b mu) ((nu - lam : Dual K H) : H → K) ≠ ⊥ := by
  let _ := finiteDimensional_irreducibleQuotient_of_isDominantIntegral hm
  have h' : (tensorMultiplicity b lam mu nu : ℤ) ≠ 0 := by exact_mod_cast h
  rw [tensorMultiplicity_eq_sum_weylSign_mul_formalCharacter_coeff b hl hm hn] at h'
  obtain ⟨w,_,hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
  have hw' := (formalCharacter_coeff_eq_zero_iff.not).mp (right_ne_zero_of_mul hw)
  have hd : IsDominantIntegral b ρ := isDominantIntegral_iff_forall_coroot'.mpr
    fun i hi => ⟨1, by rw [coroot'_weylVector P b hi, Nat.cast_one]⟩
  rw [dotAction_def, show nu - (w • (lam + ρ) - ρ) = nu + ρ - w • (lam + ρ) by abel] at hw'
  simpa using move_to_top b hm (hl.add hd) (hn.add hd) w hw'

theorem exercise_24_12_stable (hl : IsDominantIntegral b lam) (hm : IsDominantIntegral b mu)
    (hn : IsDominantIntegral b nu)
    (hall : ∀ χ : Dual K H, genWeightSpace (irreducibleQuotient b mu) (χ : H → K) ≠ ⊥ →
      IsDominantIntegral b (lam + χ)) :
    tensorMultiplicity b lam mu nu =
      finrank K (genWeightSpace (irreducibleQuotient b mu) ((nu-lam : Dual K H) : H → K)) := by
  let _ := finiteDimensional_irreducibleQuotient_of_isDominantIntegral hm
  have := (P).flip_isReduced
  apply Int.ofNat_inj.mp
  rw [exercise_24_9 b hl hm hn]
  let c := (formalCharacter K H (irreducibleQuotient b mu)).coeff
  change ∑ χ ∈ c.support, c χ * _ = _
  have he (χ) (hχ : χ ∈ c.support) (w : (P).weylGroup) :
      dotAction P b w (lam + χ) = nu ↔ w = 1 ∧ χ = nu - lam := by
    constructor
    · intro hw
      have hχ' := hall χ (formalCharacter_coeff_eq_zero_iff.not.mp (Finsupp.mem_support_iff.mp hχ))
      have hx := dotAction_eq_self_of_dominantIntegral
        (isDominantIntegral_iff_forall_coroot'.mp hχ')
        (w := w) (by rw [hw]; exact isDominantIntegral_iff_forall_coroot'.mp hn)
      exact ⟨exercise_24_9_unique b hn hw (by rw [dotAction_one, ← hx, hw]),
        by rw [← hw, hx, add_sub_cancel_left]⟩
    · rintro ⟨rfl,rfl⟩
      rw [dotAction_one]; abel
  trans ∑ χ ∈ c.support, if χ = nu - lam then c χ else 0
  · refine Finset.sum_congr rfl fun χ hχ => ?_
    simp [he χ hχ, ite_and]
  · rw [Finset.sum_ite_eq']
    by_cases h : nu - lam ∈ c.support
    · rw [ite_eq_left h]; exact formalCharacter_coeff _
    · rw [ite_eq_right h, ← Finsupp.notMem_support_iff.mp h]; exact formalCharacter_coeff _

omit [Fintype (IsKilling.rootSystem H).weylGroup] in
theorem exercise_24_12_example :
    (expand 1 exampleOne).all (fun p => decide (0 ≤ p.1+4 ∧ 0 ≤ p.2+4)) = true ∧
    exampleOne.map (fun row => ((orbit 1 row.1).map (plusPoint (4,4)), row.2)) =
      [([(5,7),(0,5),(7,0),(3,8),(1,3),(8,1)],1),
       ([(6,5),(1,6),(5,1),(2,7),(3,2),(7,3)],1),
       ([(4,6),(2,4),(6,2)],2), ([(5,4),(3,5),(4,3)],2)] := by decide

end HumphreysCh6
