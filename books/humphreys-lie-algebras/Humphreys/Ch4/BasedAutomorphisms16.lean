/-
Copyright (c) 2026 Formalize Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Humphreys.Ch4.BorelConjugacy16
import Humphreys.Ch4.DiagonalAutomorphisms16

/-! # Reduction of automorphisms to a Cartan and a Borel (Humphreys §16.5) -/

open LieAlgebra LieSubalgebra LieModule HumphreysCh1

noncomputable section
namespace HumphreysCh4

variable {F L : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]

/-- An elementary correction to an arbitrary automorphism simultaneously
stabilizes a given Cartan and a Borel containing it. -/
theorem exists_elementary_mul_stabilizing_cartan_borel (H B : LieSubalgebra F L)
    [H.IsCartanSubalgebra] (borel : IsBorelSubalgebra B) (leB : H ≤ B) (τ : autGroup F L) :
    ∃ σ ∈ elementaryAutGroup F L,
      H.map (autGroupToLieEquiv (σ * τ)).toLieHom = H ∧
      B.map (autGroupToLieEquiv (σ * τ)).toLieHom = B := by
  obtain ⟨a,ha,ea⟩ := theorem_16_4 (B.map (autGroupToLieEquiv τ).toLieHom) B
    (isBorelSubalgebra_map_equiv _ borel) borel
  let g := a * τ
  have bg : B.map (autGroupToLieEquiv g).toLieHom = B := (map_autGroup_mul _ _ _).trans ea
  let K := H.map (autGroupToLieEquiv g).toLieHom
  have cartan : K.IsCartanSubalgebra :=
    (isCartanSubalgebra_map_equiv _ _).mp inferInstance
  have sub : K ≤ B := by
    rw [← bg]
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z,leB hz,rfl⟩
  have := borel.1
  obtain ⟨c,hc,ec⟩ := exists_elementaryAutSubgroup_map_cartan B K H cartan inferInstance sub leB
  refine ⟨c*a, mul_mem (elementaryAutSubgroup_le B hc) ha, ?_, ?_⟩
  · rw [mul_assoc,map_autGroup_mul]
    exact ec
  · rw [mul_assoc,map_autGroup_mul, show B.map _ = B from bg]
    exact elementaryAutSubgroup_stabilizes B hc

/-- Agreement on the Cartan with a member of the diagram subgroup leaves a
diagonal factor. Together with elementary conjugacy of Cartan inside Borel,
this gives the three factors of §16.5. -/
theorem aut_decomposition_of_agreement_on_cartan [IsKilling F L]
    (H : LieSubalgebra F L) [H.IsCartanSubalgebra] [IsTriangularizable F H L]
    (B : LieSubalgebra F L) (borel : IsBorelSubalgebra B) (leB : H ≤ B)
    (G : Subgroup (autGroup F L))
    (agree : ∀ ρ : autGroup F L, H.map (autGroupToLieEquiv ρ).toLieHom = H →
      B.map (autGroupToLieEquiv ρ).toLieHom = B → ∃ γ ∈ G,
        ∀ h : H, autGroupToLieEquiv γ (h : L) = autGroupToLieEquiv ρ h) :
    (∀ τ : autGroup F L, ∃ σ ∈ elementaryAutGroup F L, ∃ γ ∈ G, ∃ δ : autGroup F L,
      IsDiagonalAut H δ ∧ τ = σ * γ * δ) ∧ elementaryAutGroup F L ⊔ G = ⊤ := by
  have dec (τ : autGroup F L) : ∃ σ ∈ elementaryAutGroup F L, ∃ γ ∈ G, ∃ δ : autGroup F L,
      IsDiagonalAut H δ ∧ τ = σ * γ * δ := by
    obtain ⟨s,hs,hH,hB⟩ := exists_elementary_mul_stabilizing_cartan_borel H B borel leB τ
    obtain ⟨γ,hγ,eq⟩ := agree (s * τ) hH hB
    refine ⟨s⁻¹,inv_mem hs,γ,hγ,γ⁻¹ * (s*τ), (isDiagonalAut_iff_fixes_cartan H _).mpr ?_, by group⟩
    intro h
    rw [autGroupToLieEquiv_mul_apply, ← eq h]
    exact (autGroupToLieEquiv γ).symm_apply_apply h
  refine ⟨dec, top_unique fun τ _ => ?_⟩
  obtain ⟨s,hs,γ,hγ,δ,hd,rfl⟩ := dec τ
  exact mul_mem (Subgroup.mul_mem_sup hs hγ)
    ((le_sup_left : elementaryAutGroup F L ≤ elementaryAutGroup F L ⊔ G)
      (isDiagonalAut_mem_elementaryAutGroup H hd))

end HumphreysCh4
