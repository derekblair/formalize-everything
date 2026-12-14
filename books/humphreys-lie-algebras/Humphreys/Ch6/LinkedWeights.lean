import Humphreys.Ch6.CharacterBasis
import Humphreys.Ch6.Cyclic

/-! # Linkage and existence of maximal vectors (§§23–24) -/
namespace HumphreysCh6
open TauCeti LieModule LieAlgebra Module

variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  (b : (IsKilling.rootSystem H).Base)
local notation "P" => IsKilling.rootSystem H

theorem verma_support {lam mu : Dual K H} (hm : lam - mu ∈ posRootCone P b) :
    weightSpace (VermaModule b lam) (mu : H → K) ≠ ⊥ := by
  classical
  obtain ⟨f, hf⟩ := (mem_posRootCone P b).mp hm
  rw [weightSpace_vermaModule_ne_bot_iff]
  let c := fun i => if i ∈ b.support then f i else 0
  refine ⟨c, ?_, ?_⟩
  · intro i hi
    exact support_subset_posRoots P b (show i ∈ b.support from by
      by_contra hn
      exact hi (by simp [c, hn]))
  · have hs : b.support ⊆ posRootsFinset P b := fun i hi =>
      (mem_posRootsFinset P b i).mpr (support_subset_posRoots P b hi)
    rw [← Finset.sum_subset hs (fun i _ hi => by simp [c, hi]), hf]
    exact Finset.sum_congr rfl fun i hi => by simp [c, hi]

theorem exercise_23_6 {lam mu : Dual K H} (hl : IsDominantIntegral b lam)
    (hlink : ∃ w, dotAction P b w lam = mu) :
    lam - mu ∈ posRootCone P b ∧ weightSpace (VermaModule b lam) (mu : H → K) ≠ ⊥ := by
  obtain ⟨w, rfl⟩ := hlink
  have h := sub_dotAction_mem_posRootCone_of_dominantIntegral
    (isDominantIntegral_iff_forall_coroot'.mp hl) w
  exact ⟨h, verma_support b h⟩

/-- In a finite union of downward cones, the height above a fixed weight
is bounded. Each upper bound contributes at most one possible total height. -/
private theorem maximal_of_bounded_support (S : Set (Dual K H)) (hne : S.Nonempty)
    (t : Finset (Dual K H)) (ht : ∀ μ ∈ S, ∃ ν ∈ t, ν - μ ∈ posRootCone P b) :
    ∃ μ ∈ S, ∀ i ∈ posRoots P b, (P).root i + μ ∉ S := by
  classical
  obtain ⟨x, hx⟩ := hne
  let height := heightLinearMap P b
  let d := fun y : Dual K H => if h : ∃ n : ℕ, height (y - x) = (n : K) then h.choose else 0
  have hd (y : Dual K H) (hy : y - x ∈ posRootCone P b) :
      height (y - x) = (d y : K) := by
    have h := exists_natCast_eq_heightLinearMap_of_mem_posRootCone P b hy
    unfold d
    split
    · exact Exists.choose_spec ‹_›
    · contradiction
  have step (y z : Dual K H) (hy : y - x ∈ posRootCone P b)
      (hz : z - y ∈ posRootCone P b) :
      d y ≤ d z ∧ (d y = d z → z = y) := by
    have hz' : z - x ∈ posRootCone P b := by simpa using add_mem hz hy
    obtain ⟨n, hn⟩ := exists_natCast_eq_heightLinearMap_of_mem_posRootCone P b hz
    have he : d z = n + d y := by
      apply Nat.cast_injective (R := K)
      rw [Nat.cast_add, ← hd y hy, ← hd z hz', ← hn, ← map_add, sub_add_sub_cancel]
    refine ⟨by omega, fun h => sub_eq_zero.mp
      (eq_zero_of_mem_posRootCone_of_heightLinearMap_eq_zero P b hz ?_)⟩
    rw [hn, show n = 0 by omega, Nat.cast_zero]
  let T := {y | y ∈ S ∧ y - x ∈ posRootCone P b}
  have hfin : (d '' T).Finite := by
    refine (Set.finite_Iic (t.sup d)).subset ?_
    rintro _ ⟨y, ⟨hy, hxy⟩, rfl⟩
    obtain ⟨z, hz, hzy⟩ := ht y hy
    exact (step y z hxy hzy).1.trans (Finset.le_sup hz)
  obtain ⟨_, ⟨y, ⟨hy, hxy⟩, rfl⟩, hmax⟩ :=
    hfin.exists_maximal (Set.Nonempty.image d (show T.Nonempty from ⟨x, hx, by simp⟩))
  refine ⟨y, hy, fun i hi hi' => ?_⟩
  have hr := root_mem_posRootCone_of_mem_posRoots P b hi
  have hle := step y ((P).root i + y) hxy (by simpa)
  have hmem : (P).root i + y ∈ T := ⟨hi', by rw [add_sub_assoc]; exact add_mem hr hxy⟩
  have he := hle.2 (le_antisymm hle.1 (hmax (Set.mem_image_of_mem d hmem) hle.1))
  exact (P).ne_zero i (add_right_cancel (he.trans (zero_add y).symm))

/-- Neither scalar central action nor finite weight multiplicities are
needed for this step. The two hypotheses follow from (1) and (3) on p. 137. -/
theorem lemma_24_2 {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M]
    [LieModule K L M] [Nontrivial M]
    (hspan : ⨆ μ : Dual K H, weightSpace M (μ : H → K) = ⊤)
    (t : Finset (Dual K H)) (ht : ∀ μ : Dual K H, weightSpace M (μ : H → K) ≠ ⊥ →
      ∃ ν ∈ t, ν - μ ∈ posRootCone P b) :
    ∃ (μ : Dual K H) (v : M), IsHighestWeightVector b μ v := by
  let S := {μ : Dual K H | weightSpace M (μ : H → K) ≠ ⊥}
  have hne : S.Nonempty := by
    by_contra h
    have hbot : ∀ μ : Dual K H, weightSpace M (μ : H → K) = ⊥ :=
      fun μ => not_ne_iff.mp fun hμ => h ⟨μ, hμ⟩
    simp [hbot] at hspan
  obtain ⟨μ, hμ, hmax⟩ := maximal_of_bounded_support b S hne t ht
  obtain ⟨v, hv, hv0⟩ : ∃ v : M, v ∈ weightSpace M (μ : H → K) ∧ v ≠ 0 := by
    by_contra! h
    exact hμ (bot_unique fun v hv => by rw [LieSubmodule.mem_bot]; exact h v hv)
  refine ⟨μ, v, isHighestWeightVector_of_forall_rootSpace hv0
    (fun x => (mem_weightSpace _ _).mp hv x) ?_⟩
  intro i hi x hx
  have hzero := not_ne_iff.mp (show ¬ weightSpace M (((P).root i + μ : Dual K H) : H → K) ≠ ⊥
    from hmax i hi)
  rw [LinearMap.coe_add, IsKilling.rootSystem_root_apply] at hzero
  have hw := lemma_20_1a hx hv
  rwa [hzero, LieSubmodule.mem_bot] at hw

end HumphreysCh6
