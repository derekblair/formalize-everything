import Humphreys.Ch2.Sl2Representations7
import Humphreys.Ch6.RankOne

/-! # Exercise 20.4. Comparing the two rank-one Verma modules -/
namespace HumphreysCh6
open LieAlgebra LieModule Module TauCeti HumphreysCh1 HumphreysCh2 HumphreysCh2.VermaSl2
variable (K : Type*) [Field K] [CharZero K]
local notation "H₀" => slTwoDiagonalCartan K
local notation "Δ" => slTwoPositiveBase K

private theorem x_mem :
    sl2X K ∈ rootSpace H₀ (slTwoRoot K) := by
  rw [← slFinTwoBasis_zero_eq_sl2X, slFinTwoBasis_zero]
  exact single_zero_one_mem_rootSpace_slTwoRoot 1

private theorem y_mem :
    sl2Y K ∈ rootSpace H₀ (-slTwoRoot K) := by
  rw [← slFinTwoBasis_one_eq_sl2Y, slFinTwoBasis_one]
  exact single_one_zero_mem_rootSpace_neg_slTwoRoot 1

private theorem only_positive (i : (H₀).root) (hi : i ∈ posRoots (IsKilling.rootSystem H₀) Δ) :
    i = slTwoRootIndex K := by
  rwa [← mem_posRootsFinset, posRootsFinset_slTwoPositiveBase, Finset.mem_singleton] at hi

private theorem negative_line {x : Sl2 K} (hx : x ∈ negativeNilradical H₀ Δ) :
    ∃ t : K, t • sl2Y K = x := by
  classical
  let _ := Fintype.ofFinite (posRoots (IsKilling.rootSystem H₀) Δ)
  let B := negativeNilradicalBasis H₀ Δ
  let u : negativeNilradical H₀ Δ := ⟨x,hx⟩
  have he : (u : Sl2 K) ∈ K ∙ sl2Y K := by
    change (negativeNilradical H₀ Δ).incl u ∈ _
    rw [← B.sum_repr u, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    apply Submodule.smul_mem
    have hi := negativeNilradicalBasis_mem_rootSpace Δ i
    rw [only_positive K i i.property, coe_slTwoRootIndex] at hi
    rw [← IsKilling.toSubmodule_rootSpace_eq_span (-slTwoRoot K)
      (slTwoRoot_isNonZero.neg) _ (isSl2Triple_sl2 (F := K)).f_ne_zero (y_mem K)]
    exact hi
  exact Submodule.mem_span_singleton.mp he

private theorem explicit_highest (t : K) :
    IsHighestWeightVector Δ (slTwoWeight t) (v K t 0) := by
  refine isHighestWeightVector_of_forall_rootSpace ?_ (fun x => ?_) ?_
  · intro h
    have hh := congrArg (fun w : VermaSl2 K t => w 0) h
    simp at hh
  · have he : (slTwoCartanGenerator K : Sl2 K) = sl2H K := by
      rw [← slFinTwoBasis_two_eq_sl2H, slFinTwoBasis_two, coe_slTwoCartanGenerator]
    rw [show (x : Sl2 K) = x.val.val 0 0 • (slTwoCartanGenerator K : Sl2 K) from congrArg Subtype.val (eq_smul_slTwoCartanGenerator x), smul_lie, he,
      lie_sl2H_v, show slTwoWeight t x = t * x.val.val 0 0 by rfl, mul_comm t, mul_smul]
    simp
  intro i hi x hx
  rw [only_positive K i hi, coe_slTwoRootIndex] at hx
  have he := IsKilling.toSubmodule_rootSpace_eq_span (slTwoRoot K)
    slTwoRoot_isNonZero _ (isSl2Triple_sl2 (F := K)).e_ne_zero (x_mem K)
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp (he ▸
    (show x ∈ (rootSpace H₀ (slTwoRoot K)).toSubmodule from hx))
  rw [smul_lie,lie_sl2X_v_zero,smul_zero]

theorem exercise_20_4 (t : K) :
    Nonempty (VermaModule Δ (slTwoWeight t) ≃ₗ⁅K,Sl2 K⁆ VermaSl2 K t) := by
  have hg : LieSubmodule.lieSpan K (Sl2 K) {v K t 0} = ⊤ := by
    apply top_unique
    intro w _
    rw [← sum_single w]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (v_mem_of_le _
      (LieSubmodule.subset_lieSpan (Set.mem_singleton _)) (Nat.zero_le k))
  obtain ⟨φ,hs,hφ⟩ := exists_surjective_lieModuleHom_of_isHighestWeightVector _ _
    (explicit_highest K t) hg
  let V := VermaModule Δ (slTwoWeight t)
  let u : ℕ → V := Nat.rec (vermaGenerator Δ (slTwoWeight t))
    (fun n y => ((n+1 : ℕ) : K)⁻¹ • ⁅sl2Y K,y⁆)
  have hu (n) : u (n+1) = ((n+1 : ℕ) : K)⁻¹ • ⁅sl2Y K,u n⁆ := rfl
  have hp (n) : φ (u n) = v K t n := by
    induction n with
    | zero => exact hφ
    | succ n ih =>
      rw [hu,map_smul,φ.map_lie,ih,lie_sl2Y_v,inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]
  let g : VermaSl2 K t →ₗ[K] V :=
    Finsupp.lsum K fun n => LinearMap.smulRight LinearMap.id (u n)
  have he : Submodule.span K (Set.range u) = ⊤ := by
    refine eq_top_of_isHighestWeightVector_of_lieSpan_eq_top
      (isHighestWeightVector_vermaGenerator Δ (slTwoWeight t))
      (lieSpan_vermaGenerator_eq_top _ _) (Submodule.subset_span ⟨0,rfl⟩) ?_
    intro x hx y hy
    obtain ⟨a,rfl⟩ := negative_line K hx
    rw [smul_lie]
    apply Submodule.smul_mem
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨n,rfl⟩ := hz
      have h := Submodule.smul_mem (Submodule.span K (Set.range u)) ((n+1 : ℕ) : K)
        (Submodule.subset_span (Set.mem_range_self (f := u) (n+1)))
      rwa [hu,smul_inv_smul₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))] at h
    | zero => simp
    | add _ _ _ _ ha hb => rw [lie_add]; exact add_mem ha hb
    | smul c _ _ ih => rw [lie_smul]; exact Submodule.smul_mem _ _ ih
  have hi : Function.LeftInverse g φ := by
    intro x
    have hx : x ∈ Submodule.span K (Set.range u) := by rw [he]; trivial
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨n,rfl⟩ := hz
      rw [hp]
      change Finsupp.lsum K _ (Finsupp.single n (1 : K)) = _
      rw [Finsupp.lsum_single]; simp
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add,map_add,ha,hb]
    | smul c _ _ ih => rw [map_smul,map_smul,ih]
  exact ⟨LieModuleEquiv.ofBijective φ ⟨hi.injective,hs⟩⟩

theorem exercise_20_4_finite [IsAlgClosed K] (lam : Dual K H₀) :
    FiniteDimensional K (irreducibleQuotient Δ lam) ↔
      ∃ m : ℕ, lam (slTwoCartanGenerator K) = (m : K) := by
  let _ := isIrreducible_irreducibleQuotient Δ lam
  rw [finiteDimensional_iff_isDominantIntegral_of_isHighestWeightVector
    (isHighestWeightVector_irreducibleQuotientGenerator Δ lam), isDominantIntegral_iff]
  simp [slTwoPositiveBase_support, coe_slTwoRootIndex, coroot_slTwoRoot]
end HumphreysCh6
