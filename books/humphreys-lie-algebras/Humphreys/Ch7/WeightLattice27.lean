import Humphreys.Ch7.AdmissibleLattice27_1

open Humphreys27_1 LieModule Module

namespace HumphreysCh7
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {M : Submodule ℤ V}

/-- A projection preserving a full integral lattice cuts out a full lattice.
For the rank upper bound, the image of M already spans the quotient. -/
theorem full_intersection (hM : IsFullZLattice K M) (W : Submodule K V)
    (p : V →ₗ[K] W) (hp : ∀ w : W, p w = w) (hm : ∀ v ∈ M, (p v : V) ∈ M) :
    IsFullZLattice K (M.comap (W.subtype.restrictScalars ℤ)) := by
  obtain ⟨fg,sp,dim⟩ := (isFullZLattice_iff_fg_and_span_eq_top_and_finrank_le _).mp hM
  let : Module.Finite ℤ M := Module.Finite.of_fg fg
  let A := M.comap (W.subtype.restrictScalars ℤ)
  let q := (W.mkQ.restrictScalars ℤ).comp M.subtype
  let f : A →ₗ[ℤ] M := ((W.subtype.restrictScalars ℤ).comp A.subtype).codRestrict M
    (fun v => v.property)
  have inj : Function.Injective f := fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun m : M => (m : V)) e))
  apply (isFullZLattice_iff_fg_and_span_eq_top_and_finrank_le _).mpr
  refine ⟨Module.Finite.iff_fg.mp (Module.Finite.of_injective f inj), ?_, ?_⟩
  · have surj : Function.Surjective p := fun w => ⟨w,hp w⟩
    rw [← top_le_iff, ← LinearMap.range_eq_top.mpr surj, ← Submodule.map_top,
      ← sp, Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨v,hv,rfl⟩
    exact hm v hv
  · have hq : Submodule.span K (q.range : Set (V ⧸ W)) = ⊤ := by
      rw [← W.range_mkQ, ← Submodule.map_top W.mkQ, ← sp, Submodule.map_span]
      congr 1
      ext z
      exact ⟨fun ⟨m,e⟩ => ⟨m,m.property,e⟩, fun ⟨m,hm,e⟩ => ⟨⟨m,hm⟩,e⟩⟩
    have lower := q.range.finrank_span_le_finrank (K := K) (Module.Finite.iff_fg.mp inferInstance)
    rw [hq, finrank_top] at lower
    have total := Module.finrank_quotient_add_finrank_le q.ker
    rw [q.quotKerEquivRange.finrank_eq] at total
    let g := f.codRestrict q.ker (fun v => (Submodule.Quotient.mk_eq_zero W).mpr v.val.property)
    have upper : finrank ℤ A ≤ finrank ℤ q.ker :=
      LinearMap.finrank_le_finrank_of_injective (f := g)
        (fun _ _ e => inj (congrArg (fun m : q.ker => (m : M)) e))
    have := W.finrank_quotient_add_finrank
    change finrank ℤ A ≤ _
    omega

variable {L : Type*} [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.IsKilling K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] [LieRingModule L V] [LieModule K L V]

/-- Exercise 27.1. Restrict the ambient lattice to one weight space. -/
theorem weight_lattice {ω : L ≃ₗ⁅K⁆ L} {x : Weight K H L → L}
    (hx : TauCeti.IsChevalleySystem ω x) (hM : IsAdmissibleLattice H x M)
    (χ : Weight K H V) :
    IsFullZLattice K (M.comap ((weightSpace V (χ : H → K)).toSubmodule.subtype.restrictScalars ℤ)) := by
  classical
  let W := fun μ : Weight K H V => (weightSpace V (μ : H → K)).toSubmodule
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap W) (TauCeti.isInternal_weightSpace K H V)
  let p := (DirectSum.component K _ (fun μ => ↥(W μ)) χ).comp e.symm.toLinearMap
  apply full_intersection hM.1 (W χ) p
  · intro w
    have eq : e.symm w.val = DirectSum.of (fun μ => ↥(W μ)) χ w :=
      e.symm_apply_eq.mpr (DirectSum.coeLinearMap_of W χ w).symm
    change (e.symm w.val) χ = w
    rw [eq, DirectSum.of_eq_same]
  · intro v hv
    obtain ⟨u,hu,he⟩ := exists_kostantSubring_weightProjector hx χ
    exact he v ▸ hM.2 u hu v hv

end HumphreysCh7
