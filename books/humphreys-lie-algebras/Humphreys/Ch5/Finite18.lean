import Humphreys.Ch5.Separation18
import TauCeti.Algebra.Lie.Presentation.Serre.Injective

/-! # §18.3. Finiteness of the Serre presentation for an arbitrary root system -/
noncomputable section
namespace HumphreysCh5
open LieAlgebra LieSubalgebra TauCeti Matrix
variable (K : Type*) [Field K] [CharZero K]
  {I R M N : Type*} [Fintype I] [DecidableEq I] [CommRing R] [IsDomain R] [CharZero R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing I R M N} [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
local notation "A" => b.cartanMatrixᵀ
local notation "L" => Matrix.ToLieAlgebra K A

theorem serre_finite : FiniteDimensional K L := by
  let H := serreH K A
  have sys := isSerreSystem_serre K A
  have gen := lieSpan_serreE_union_serreF_eq_top K A
  let W := fun χ : b.support → ℤ => ⨅ k, (ad K L (H k)).eigenspace (χ k : K)
  let roots := fun j : I => fun k : b.support => P.pairingIn ℤ j k
  let C := Submodule.span K (Set.range H)
  let V := C ⊔ ⨆ j, W (roots j)
  have hw (j : I) : FiniteDimensional K (W (roots j)) := by
    obtain ⟨v,hv⟩ := sys.exists_iInf_eigenspace_ad_pairingIn_eq_span_singleton gen j
    change W (roots j) = K ∙ v at hv
    rw [hv]; infer_instance
  have hc : FiniteDimensional K C := FiniteDimensional.span_of_finite K (Set.finite_range _)
  have hv : FiniteDimensional K V := by unfold V; infer_instance
  have top : (⊤ : Submodule K L) ≤ V := by
    rw [← sys.iSup_iInf_eigenspace_ad_eq_top gen]
    apply iSup_le
    intro χ
    change W χ ≤ V
    by_cases h0 : χ = 0
    · subst χ
      have eq : W 0 = C := by
        simpa [W,C,H] using iInf_eigenspace_ad_serreH_zero_eq_span A K (by
          rw [transpose_transpose]; exact b.linearIndependent_cartanMatrix_row.zero_notMem_closure_range)
      rw [eq]; exact le_sup_left
    by_cases hroot : ∃ j, χ = roots j
    · obtain ⟨j,rfl⟩ := hroot
      exact le_sup_of_le_right (le_iSup (fun j => W (roots j)) j)
    have eq : W χ = ⊥ := sys.iInf_eigenspace_ad_eq_bot_of_ne_pairingIn gen h0
      (fun j he => hroot ⟨j,he⟩)
    rw [eq]; exact bot_le
  exact FiniteDimensional.of_injective
    (LinearMap.id.codRestrict V (fun x => top (Submodule.mem_top)))
    (fun _ _ e => congrArg Subtype.val e)

omit [P.IsReduced] in
theorem serre_independent : LinearIndependent K (serreH K A) := by
  apply serreH_independent
  · rw [Matrix.nondegenerate_iff_det_ne_zero,det_transpose]; exact b.cartanMatrix_nondegenerate.det_ne_zero
  · intro i; exact b.cartanMatrix_apply_same i
  · intro i j hij; exact b.cartanMatrix_le_zero_of_ne j i hij.symm
  · intro i j; exact b.cartanMatrix_apply_eq_zero_iff_symm.mp

end HumphreysCh5
