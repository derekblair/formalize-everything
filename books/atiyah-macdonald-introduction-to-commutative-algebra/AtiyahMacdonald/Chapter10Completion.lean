module
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.RingTheory.MvPowerSeries.Evaluation
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Ideal.GoingDown
public section
namespace AtiyahMacdonald.Chapter10

open IsLocalRing Filter

/-- Lift a surjection modulo a finitely generated ideal by evaluating power series. -/
theorem completeQuotient {R S : Type*} [CommRing R] [CommRing S] [IsNoetherianRing R]
    (f : R →+* S) (I : Ideal S) [IsAdicComplete I S] (fg : I.FG)
    (hs : Function.Surjective ((Ideal.Quotient.mk I).comp f)) : IsNoetherianRing S := by
  obtain ⟨s, fin, e⟩ := Submodule.fg_def.mp fg
  let x : s → S := Subtype.val
  have ex : Ideal.span (Set.range x) = I := by simpa [x, Ideal.span] using e
  let : Finite s := fin
  let : WithIdeal R := ⟨⊥⟩
  let : WithIdeal S := ⟨I⟩
  have ht : IsAdic I := rfl
  obtain ⟨hc, ht2⟩ := ht.isAdicComplete_iff.mp (inferInstance : IsAdicComplete I S)
  have hf : Continuous f := (WithIdeal.uniformContinuous_of_map_le (f := f)
    (show (⊥ : Ideal R).map f ≤ I by simp)).continuous
  have hx : MvPowerSeries.HasEval x := by
    refine ⟨fun i => WithIdeal.isTopologicallyNilpotent_of_mem (show x i ∈ I from ?_), ?_⟩
    · rw [← ex]
      exact Ideal.subset_span (Set.mem_range_self i)
    · simp [cofinite_eq_bot]
  let F := MvPowerSeries.eval₂Hom hf hx
  let J : Ideal (MvPowerSeries s R) := Ideal.span (Set.range MvPowerSeries.X)
  have hJ : J.map F = I := by
    rw [show J = _ from rfl, Ideal.map_span, ← Set.range_comp]
    have eq : F ∘ MvPowerSeries.X = x := by
      unfold F
      rw [MvPowerSeries.coe_eval₂Hom]
      exact funext (MvPowerSeries.eval₂_X f x)
    rw [eq, ex]
  have : IsHausdorff (J.map F) S := hJ.symm ▸ (inferInstance : IsHausdorff I S)
  apply isNoetherianRing_of_surjective _ _ F
  apply surjective_of_mk_map_comp_surjective (I := J)
  rw [hJ]
  intro y
  obtain ⟨r, hr⟩ := hs y
  refine ⟨MvPowerSeries.C r, ?_⟩
  unfold F
  rw [RingHom.comp_apply, MvPowerSeries.coe_eval₂Hom]
  rw [MvPowerSeries.eval₂_C]
  exact hr

variable (A : Type*) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]

local notation "Â" => AdicCompletion (maximalIdeal A) A

theorem completionNoetherian : IsNoetherianRing Â := by
  apply completeQuotient (algebraMap A Â) (maximalIdeal Â)
  · rw [AdicCompletion.maximalIdeal_eq_map]
    exact (maximalIdeal A).fg_of_isNoetherianRing.map _
  · intro y
    obtain ⟨r, hr⟩ := (AdicCompletion.residueField_map_bijective A).surjective y
    obtain ⟨x, rfl⟩ := residue_surjective r
    rw [ResidueField.map_residue] at hr
    exact ⟨x, hr⟩

/-- 11.19. Flatness gives going down and the closed fibre is a field. -/
theorem completionDimension : ringKrullDim Â = ringKrullDim A := by
  have := completionNoetherian A
  have : (maximalIdeal Â).LiesOver (maximalIdeal A) :=
    ⟨(maximalIdeal_comap (algebraMap A Â)).symm⟩
  rw [← maximalIdeal_height_eq_ringKrullDim, ← maximalIdeal_height_eq_ringKrullDim,
    Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal A) (maximalIdeal Â),
    ← AdicCompletion.maximalIdeal_eq_map]
  simp

/-- 11.24. -/
theorem completionRegular : IsRegularLocalRing A ↔ IsRegularLocalRing Â := by
  have := completionNoetherian A
  rw [isRegularLocalRing_iff, isRegularLocalRing_iff, AdicCompletion.spanFinrank_maximalIdeal_eq,
    completionDimension]

end AtiyahMacdonald.Chapter10
