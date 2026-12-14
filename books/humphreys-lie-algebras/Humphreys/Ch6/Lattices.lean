import Humphreys.Ch6.Saturation
import Humphreys.Ch6.HighestWeights
import TauCeti.Algebra.Lie.Weights.Prod

/-! # Exercise 21.5. Weight lattices of faithful representations -/
namespace HumphreysCh6
open LieAlgebra LieModule Module TauCeti
open scoped Classical
universe u v
variable {K : Type u} {L : Type v} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
local notation "P" => IsKilling.rootSystem H

def weightsZ (H : LieSubalgebra K L) [H.IsCartanSubalgebra] (M : Type*) [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] :=
  Submodule.span ℤ {μ : Dual K H | genWeightSpace M (μ : H → K) ≠ ⊥}

theorem exercise_21_5_bounds (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
    (M : Type*) [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] [IsFaithful K L M] :
    Submodule.span ℤ (Set.range (IsKilling.rootSystem H).root) ≤ weightsZ H M ∧
      weightsZ H M ≤ integralWeightLattice H := by
  constructor
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨x,hx,hx0⟩ := (i : Weight K H L).exists_ne_zero
    by_contra hn
    apply hx0
    apply (isFaithful_iff' K L M).mp inferInstance
    intro m
    have hm : m ∈ ⨆ χ : Weight K H M, weightSpace M (χ : H → K) := by
      rw [lemma_20_1c]; trivial
    refine LieSubmodule.iSup_induction _ (motive := fun y => ⁅x,y⁆ = 0) hm ?_ (lie_zero _)
      (fun _ _ hy hz => by rw [lie_add,hy,hz,add_zero])
    · intro χ y hy
      by_contra hxy
      let μ : Dual K H := χ
      have hμ : μ ∈ weightsZ H M := Submodule.subset_span χ.genWeightSpace_ne_bot
      have hw : (IsKilling.rootSystem H).root i + μ ∈ weightsZ H M := by
        apply Submodule.subset_span
        change genWeightSpace M _ ≠ ⊥
        rw [LinearMap.coe_add, IsKilling.rootSystem_root_apply, TauCeti.genWeightSpace_eq_weightSpace]
        intro he
        have hu := lemma_20_1a hx hy
        exact hxy (show ⁅x,y⁆ ∈ (⊥ : LieSubmodule K H M) from he.le hu)
      exact hn (by simpa using sub_mem hw hμ)
  · apply Submodule.span_le.mpr
    intro μ hμ
    exact isIntegralWeight_of_weight (⟨μ,hμ⟩ : Weight K H M)

private theorem lattice_fg (D : Submodule ℤ (Dual K H)) (hd : D ≤ integralWeightLattice H) :
    D.FG := by
  let f : D →ₗ[ℤ] (H.root → ℤ) :=
    { toFun := fun x i => coweightPairing x.val i
      map_add' := fun x y => funext (coweightPairing_add (hd x.property) (hd y.property))
      map_smul' := fun a x => funext (coweightPairing_zsmul (hd x.property) a) }
  apply Module.Finite.iff_fg.mp
  apply Module.Finite.of_injective f
  intro x y he
  apply Subtype.ext
  apply LinearMap.ext
  intro h
  have hm : h ∈ Submodule.span K (Set.range (P).coroot) := by
    rw [RootPairing.IsRootSystem.span_coroot_eq_top]; trivial
  induction hm using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    rw [← intCast_coweightPairing (hd x.property), ← intCast_coweightPairing (hd y.property)]
    exact congrArg (Int.cast (R := K)) (congrFun he i)
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul _ _ _ hx => rw [map_smul,map_smul,hx]

private theorem ad_weights (H : LieSubalgebra K L) [H.IsCartanSubalgebra] :
    weightsZ H L ≤ Submodule.span ℤ (Set.range (IsKilling.rootSystem H).root) := by
  apply Submodule.span_le.mpr
  intro μ hμ
  by_cases h : μ = 0
  · exact h.symm ▸ zero_mem _
  let i : H.root := ⟨⟨μ,hμ⟩,by rw [LieSubalgebra.root, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; intro he; exact h (LinearMap.ext fun x => congrFun he x)⟩
  exact Submodule.subset_span (Set.mem_range.mpr ⟨i,rfl⟩)

variable (b : (IsKilling.rootSystem H).Base)
  [Finite (IsKilling.rootSystem H).weylGroup]

private theorem simple_in_lattice (D : Submodule ℤ (Dual K H))
    (hr : Submodule.span ℤ (Set.range (P).root) ≤ D)
    {μ : Dual K H} (hi : IsIntegralWeight μ) (hm : μ ∈ D) :
    ∃ ν : Dual K H, IsDominantIntegral b ν ∧
      weightsZ H (irreducibleQuotient b ν) ≤ D ∧ μ ∈ weightsZ H (irreducibleQuotient b ν) := by
  have cone {χ : Dual K H} (hc : χ ∈ posRootCone P b) : χ ∈ D := by
    obtain ⟨f,rfl⟩ := (mem_posRootCone P b).mp hc
    exact sum_mem fun i _ => D.nsmul_mem (hr (Submodule.subset_span (Set.mem_range_self i))) _
  obtain ⟨w, hw⟩ := dominant_translate b hi
  have hv := isHighestWeightVector_irreducibleQuotientGenerator b (w • μ)
  have := finiteDimensional_irreducibleQuotient_of_isDominantIntegral hw
  refine ⟨_,hw,?_,Submodule.subset_span ?_⟩
  · have h := cone (sub_weylGroup_smul_mem_posRootCone_of_dominantIntegral
      (isDominantIntegral_iff_forall_coroot'.mp hw) w⁻¹)
    rw [inv_smul_smul] at h
    apply Submodule.span_le.mpr
    intro χ hχ
    have he := cone (theorem_20_2b hv (lieSpan_irreducibleQuotientGenerator_eq_top _ _)
      (chi := χ) hχ)
    simpa using sub_mem (add_mem h hm) he
  · exact (genWeightSpace_weylGroup_smul_eq_bot_iff hv hw w μ).not.mp hv.genWeightSpace_ne_bot

omit [CharZero K] [IsAlgClosed K] [IsKilling K L] [FiniteDimensional K L] in
private theorem product_weights (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
    (M : Type*) (N : Type*) [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [AddCommGroup N] [Module K N] [LieRingModule L N] [LieModule K L N] :
    weightsZ H (M × N) = weightsZ H M ⊔ weightsZ H N := by
  unfold weightsZ
  rw [← Submodule.span_union]
  congr 1
  ext μ
  simp only [Set.mem_ofPred_eq,Set.mem_union,ne_eq]
  rw [genWeightSpace_prod_eq_bot_iff]
  tauto


include b in
theorem exercise_21_5 (D : Submodule ℤ (Dual K H))
    (hr : Submodule.span ℤ (Set.range (P).root) ≤ D) (hd : D ≤ integralWeightLattice H) :
    ∃ (M : Type (max u v)) (_ : AddCommGroup M) (_ : Module K M) (_ : LieRingModule L M)
      (_ : LieModule K L M) (_ : FiniteDimensional K M), IsFaithful K L M ∧ weightsZ H M = D := by
  have construct (s : Finset (Dual K H)) (hs : ∀ μ ∈ s, μ ∈ D) :
      ∃ (M : Type (max u v)) (_ : AddCommGroup M) (_ : Module K M) (_ : LieRingModule L M)
        (_ : LieModule K L M) (_ : FiniteDimensional K M),
        weightsZ H M ≤ D ∧ ∀ μ ∈ s, μ ∈ weightsZ H M := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨ν,hν,ht,_⟩ := simple_in_lattice b D hr isIntegralWeight_zero (zero_mem D)
      have := finiteDimensional_irreducibleQuotient_of_isDominantIntegral hν
      exact ⟨irreducibleQuotient b ν, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, ht, by simp⟩
    | @insert μ s _ ih =>
      obtain ⟨M,_,_,_,_,_,hM,hMs⟩ := ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))
      have hμ := hs μ (Finset.mem_insert_self μ s)
      obtain ⟨ν,hν,ht,hm⟩ := simple_in_lattice b D hr (hd hμ) hμ
      have := finiteDimensional_irreducibleQuotient_of_isDominantIntegral hν
      refine ⟨M × irreducibleQuotient b ν, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, ?_⟩
      rw [product_weights]
      refine ⟨sup_le hM ht, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Submodule.mem_sup_right hm
      · exact Submodule.mem_sup_left (hMs x hx)
  obtain ⟨s,hs⟩ := lattice_fg D hd
  obtain ⟨M,_,_,_,_,_,hle,hm⟩ := construct s
    (fun μ hμ => hs ▸ Submodule.subset_span (show μ ∈ (s : Set _) from hμ))
  refine ⟨L × M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · apply (isFaithful_iff' K L (L × M)).mpr
    intro x hx
    exact (isFaithful_iff' K L L).mp inferInstance x fun y => congrArg Prod.fst (hx (y,0))
  · rw [product_weights]
    refine le_antisymm (sup_le ((ad_weights H).trans hr) hle) ?_
    apply le_trans _ le_sup_right
    rw [← hs]
    exact Submodule.span_le.mpr fun μ hμ => hm μ hμ

end HumphreysCh6
