import Humphreys.Ch5.Enveloping17
import Humphreys.Ch6.HighestWeights
import TauCeti.Algebra.Lie.HighestWeight.Multiplicity

/-! # Theorem 20.2. Standard cyclic modules -/

namespace HumphreysCh6
open LieAlgebra LieModule Module TauCeti

variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]

omit [H.IsCartanSubalgebra] in
/-- Isolate a chosen component by repeatedly killing another weight with
h − χ(h). Only the support of the given vector needs to be finite. -/
private theorem component (N : LieSubmodule K L M) (μ : Dual K H)
    (s : Finset (Dual K H)) (f : Dual K H → M) (hf : ∀ χ : Dual K H, f χ ∈ weightSpace M (χ : H → K))
    (hm : μ ∈ s) (hs : ∑ χ ∈ s, f χ ∈ N) : f μ ∈ N := by
  classical
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    by_cases h : ∀ χ ∈ s, χ = μ
    · rwa [show s = {μ} from Finset.ext fun χ => by
        simp only [Finset.mem_singleton]; exact ⟨h χ, fun he => he.symm ▸ hm⟩,
        Finset.sum_singleton] at hs
    push Not at h
    obtain ⟨χ, hχ, hne⟩ := h
    obtain ⟨x, hx⟩ : ∃ x, μ x ≠ χ x := not_forall.mp fun he => hne (LinearMap.ext he).symm
    let g := fun ν : Dual K H => (ν x - χ x) • f ν
    have hg : ∑ ν ∈ s.erase χ, g ν ∈ N := by
      rw [show ∑ ν ∈ s.erase χ, g ν = ∑ ν ∈ s, g ν from by simpa only [show g χ = 0 by simp [g], add_zero] using Finset.sum_erase_add _ g hχ]
      have hw (ν : Dual K H) : g ν = ⁅(x : L), f ν⁆ - χ x • f ν := by
        have he := (mem_weightSpace _ _).mp (hf ν) x
        rw [LieSubalgebra.coe_bracket_of_module] at he
        rw [he, ← sub_smul]
      simp only [hw, Finset.sum_sub_distrib, ← lie_sum, ← Finset.smul_sum]
      exact sub_mem (N.lie_mem hs) (N.smul_mem _ hs)
    have hu := ih _ (Finset.erase_ssubset hχ) g
      (fun ν => (weightSpace M (ν : H → K)).smul_mem _ (hf ν))
      (Finset.mem_erase.mpr ⟨Ne.symm hne, hm⟩) hg
    simpa [g, inv_smul_smul₀ (sub_ne_zero.mpr hx)] using N.smul_mem (μ x - χ x)⁻¹ hu

variable [CharZero K] [IsKilling K L] [FiniteDimensional K L] [IsTriangularizable K H L]
  {b : (IsKilling.rootSystem H).Base} {lam : Dual K H} {v : M}
  (hv : IsHighestWeightVector b lam v) (hgen : LieSubmodule.lieSpan K L {v} = ⊤)

include hv hgen

theorem theorem_20_2a {σ : Type*} [LinearOrder σ] (B : Basis σ K (negativeNilradical H b)) :
    ∃ φ : VermaModule b lam →ₗ⁅K,L⁆ M, φ (vermaGenerator b lam) = v ∧
      Submodule.span K (Set.range fun n => φ (vermaBasis b lam B n)) = ⊤ := by
  obtain ⟨φ, hs, he⟩ := exists_surjective_lieModuleHom_of_isHighestWeightVector b lam hv hgen
  refine ⟨φ, he, ?_⟩
  have hr := congrArg (Submodule.map φ.toLinearMap) (vermaBasis b lam B).span_eq
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearMap.range_eq_top.mpr hs] at hr
  exact hr

theorem theorem_20_2c (χ : H → K) : FiniteDimensional K (weightSpace M χ) :=
  let _ := finiteDimensional_genWeightSpace_of_isHighestWeightVector_of_lieSpan_eq_top hv hgen χ
  FiniteDimensional.of_injective
    (Submodule.inclusion (show (weightSpace M χ).toSubmodule ≤ (genWeightSpace M χ).toSubmodule
      from weightSpace_le_genWeightSpace M χ)) (Submodule.inclusion_injective _)

theorem theorem_20_2d (N : LieSubmodule K L M) :
    N.toSubmodule = ⨆ χ : Dual K H, N.toSubmodule ⊓ (weightSpace M (χ : H → K)).toSubmodule := by
  refine le_antisymm ?_ (iSup_le fun _ => inf_le_left)
  intro x hx
  obtain ⟨φ, hs, _⟩ := exists_surjective_lieModuleHom_of_isHighestWeightVector b lam hv hgen
  obtain ⟨y, rfl⟩ := hs x
  have hy : y ∈ ⨆ χ : Dual K H, weightSpace (VermaModule b lam) (χ : H → K) := by
    rw [iSup_weightSpace_vermaModule_eq_top]; trivial
  have hy' : φ y ∈ ⨆ χ : Dual K H, (weightSpace M (χ : H → K)).toSubmodule := by
    refine LieSubmodule.iSup_induction _ (motive := fun z =>
      φ z ∈ ⨆ χ : Dual K H, (weightSpace M (χ : H → K)).toSubmodule) hy ?_ (by simp) ?_
    · intro χ z hz
      apply Submodule.mem_iSup_of_mem χ
      rw [LieSubmodule.mem_toSubmodule, mem_weightSpace]
      intro h
      rw [LieSubalgebra.coe_bracket_of_module, ← φ.map_lie,
        ← LieSubalgebra.coe_bracket_of_module, (mem_weightSpace _ _).mp hz h, map_smul]
    · intro u w hu hw
      rw [map_add]
      exact add_mem hu hw
  obtain ⟨f, hf, he⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hy'
  rw [← he] at hx ⊢
  exact Submodule.sum_mem _ fun χ hχ =>
    Submodule.mem_iSup_of_mem χ ⟨component N χ f.support f hf hχ hx, hf χ⟩

theorem theorem_20_2e (U W : LieSubmodule K L M) (hs : U ⊔ W = ⊤) : U = ⊤ ∨ W = ⊤ := by
  by_contra! hn
  have h := theorem_20_2_maximal hv hgen
  exact h.1 (top_unique (hs ▸ sup_le (h.2 hn.1) (h.2 hn.2) : ⊤ ≤ maximalSubmodule H M lam))

omit [LieModule K L M] in
theorem theorem_20_2f {Q : Type*} [AddCommGroup Q] [Module K Q] [LieRingModule L Q]
    [LieModule K L Q] [Nontrivial Q] (φ : M →ₗ⁅K,L⁆ Q) (hs : Function.Surjective φ) :
    IsHighestWeightVector b lam (φ v) ∧ LieSubmodule.lieSpan K L {φ v} = ⊤ := by
  have he : LieSubmodule.lieSpan K L {φ v} = ⊤ := by
    apply top_unique
    intro q hq
    clear hq
    obtain ⟨m, rfl⟩ := hs q
    have hm : m ∈ LieSubmodule.lieSpan K L {v} := by rw [hgen]; trivial
    change φ m ∈ LieSubmodule.lieSpan K L {φ v}
    induction hm using LieSubmodule.lieSpan_induction with
    | mem y hy => obtain rfl := Set.mem_singleton_iff.mp hy; exact LieSubmodule.subset_lieSpan rfl
    | zero => simp
    | add _ _ _ _ hu hw => rw [map_add]; exact add_mem hu hw
    | smul _ _ _ hu => rw [map_smul]; exact SMulMemClass.smul_mem _ hu
    | lie _ _ _ hu => rw [φ.map_lie]; exact LieSubmodule.lie_mem _ hu
  refine ⟨hv.map φ ?_, he⟩
  intro hz
  have hle : LieSubmodule.lieSpan K L {φ v} ≤ ⊥ :=
    LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr (by simp [hz]))
  rw [he] at hle
  exact top_ne_bot (top_unique hle).symm

omit hv hgen

/-- A map nonzero on the highest vector becomes right multiplication by
a nonzero element of U(N⁻) under the two PBW identifications. -/
theorem exercise_20_10 {mu : Dual K H} (φ : VermaModule b mu →ₗ⁅K,L⁆ VermaModule b lam)
    (hφ : φ (vermaGenerator b mu) ≠ 0) : Function.Injective φ := by
  let E := universalEnvelopingEquivVermaModule b
  obtain ⟨z, hz⟩ := (E lam).surjective (φ (vermaGenerator b mu))
  have hn : z ≠ 0 := fun h => hφ (hz.symm.trans (by rw [h, map_zero]))
  have he (u : UniversalEnvelopingAlgebra K (negativeNilradical H b)) :
      φ (E mu u) = E lam (u * z) := by
    dsimp only [E] at hz ⊢
    rw [universalEnvelopingEquivVermaModule_mul, hz, universalEnvelopingEquivVermaModule_apply]
    exact TauCeti.UniversalEnvelopingAlgebra.map_smul_of_map_ι_smul (L := L) φ.toLinearMap
      (fun x m => by simp only [LieModuleHom.coe_toLinearMap, vermaModule_ι_smul, φ.map_lie]) _ _
  intro x y h
  obtain ⟨u, rfl⟩ := (E mu).surjective x
  obtain ⟨w, rfl⟩ := (E mu).surjective y
  rw [he, he] at h
  have heq := (E lam).injective h
  have hz' : (u - w) * z = 0 := by rw [sub_mul, heq, sub_self]
  rw [sub_eq_zero.mp ((mul_eq_zero.mp hz').resolve_right hn)]

end HumphreysCh6
