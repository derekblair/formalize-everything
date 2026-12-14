import TauCeti.Algebra.Lie.HighestWeight.Verma
import TauCeti.Algebra.Lie.Basis.Borel

/-! # Exercise 20.6. Simple generators of the Verma ideal -/
namespace HumphreysCh6
open LieAlgebra TauCeti Module
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L I : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [Fintype I]
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ι₀" => UniversalEnvelopingAlgebra.ι K

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] [Fintype I] in
private theorem generators_mem (J : Submodule U U) (v : I → L)
    (h : ∀ i, ι₀ (v i) ∈ J) {x : L} (hx : x ∈ LieSubalgebra.lieSpan K L (Set.range v)) :
    ι₀ x ∈ J := by
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx; exact h i
  | zero => rw [map_zero]; exact J.zero_mem
  | add _ _ _ _ hx hy => rw [map_add]; exact J.add_mem hx hy
  | smul a _ _ hx => rw [map_smul]; exact (J.restrictScalars K).smul_mem a hx
  | lie x y _ _ hx hy =>
    rw [LieHom.map_lie, Ring.lie_def]
    exact J.sub_mem (J.smul_mem (ι₀ x) hy) (J.smul_mem (ι₀ y) hx)

theorem exercise_20_6 (B : LieAlgebra.Basis I H) (lam : Dual K H) :
    letI := B.isCartanSubalgebra
    letI := B.isTriangularizable
    vermaIdeal B.base lam = Submodule.span U
      (Set.range (fun i : I => ι₀ (B.e i)) ∪
        Set.range (fun i : B.base.support =>
          ι₀ (B.base.toCoweightBasis i : H).val - algebraMap K U (lam (B.base.toCoweightBasis i)))) := by
  let := B.isCartanSubalgebra
  let := B.isTriangularizable
  let F : H →ₗ[K] U := (UniversalEnvelopingAlgebra.ι K (L := L)).toLinearMap.comp H.incl.toLinearMap -
    (Algebra.linearMap K U).comp lam
  let S := Set.range (fun i : I => ι₀ (B.e i)) ∪ Set.range (F ∘ B.base.toCoweightBasis)
  let J := Submodule.span U S
  change vermaIdeal B.base lam = J
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ (⟨x,rfl⟩ | ⟨x,hx,rfl⟩)
    · change F x ∈ J
      have hx : x ∈ Submodule.span K (Set.range B.base.toCoweightBasis) := by
        rw [Basis.span_eq]; trivial
      induction hx using Submodule.span_induction with
      | mem y hy => obtain ⟨i,rfl⟩ := hy; exact Submodule.subset_span (Or.inr ⟨i,rfl⟩ : _ ∈ S)
      | zero => rw [map_zero]; exact J.zero_mem
      | add _ _ _ _ hy hz => rw [map_add]; exact J.add_mem hy hz
      | smul a _ _ hy => rw [map_smul]; exact (J.restrictScalars K).smul_mem a hy
    · rw [B.positiveNilradical_eq_lieSpan_e] at hx
      exact generators_mem J B.e (fun i => Submodule.subset_span (Or.inl ⟨i,rfl⟩ : _ ∈ S)) hx
  · apply Submodule.span_le.mpr
    rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · apply ι_mem_vermaIdeal_of_mem_positiveNilradical
      rw [B.positiveNilradical_eq_lieSpan_e]
      exact LieSubalgebra.subset_lieSpan (Set.mem_range_self i)
    · exact ι_sub_algebraMap_mem_vermaIdeal _ _ _
end HumphreysCh6
