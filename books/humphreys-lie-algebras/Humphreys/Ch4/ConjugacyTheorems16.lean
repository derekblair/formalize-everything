/-
Copyright (c) 2026 Formalize Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Humphreys.Ch4.BasedAutomorphisms16
import Humphreys.Ch4.DiagramStabilizers16
import Humphreys.Ch4.Exercises14
import Humphreys.Ch4.Intertwining16
import TauCeti.Algebra.Lie.HighestWeight.FiniteDimensional
import TauCeti.Algebra.Lie.HighestWeight.Module
import TauCeti.Algebra.Lie.HighestWeight.Verma

/-! # Automorphisms of a semisimple Lie algebra (Humphreys §16.5)

Borel and Cartan conjugacy reduce an automorphism to the stabilizer of a
pinned base. Fundamental highest weights distinguish the action on the
Cartan, and the remaining diagonal factors are elementary.
-/

open LieAlgebra LieSubalgebra LieModule Module Submodule

noncomputable section
namespace HumphreysCh4

variable {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]

/-- **Semidirectness lemma (`Int L ∩ Γ(L) = 1`)** (Humphreys §16.5, p. 87): If `σ ∈ Int L`
normalizes both a CSA `H` and a standard Borel `B = B(H, b)` of a semisimple Lie algebra `L`,
then `σ` acts as the identity on `H` (proved via finite-dimensional irreducible highest-weight
modules `L(ϖ_i)`). -/
theorem innerAut_fixes_cartan_of_stabilizes_borel {L : Type*} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] [LieAlgebra.IsKilling F L]
    (H : LieSubalgebra F L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L]
    (b : (IsKilling.rootSystem H).Base)
    {σ : HumphreysCh1.autGroup F L} (hσ : σ ∈ HumphreysCh1.innerAutSubgroup F L)
    (hσH : H.map (HumphreysCh1.autGroupToLieEquiv σ).toLieHom = H)
    (hσB : (TauCeti.borelSubalgebra H b).map (HumphreysCh1.autGroupToLieEquiv σ).toLieHom =
      TauCeti.borelSubalgebra H b) :
    ∀ h : H, HumphreysCh1.autGroupToLieEquiv σ (h : L) = (h : L) := by
  let e := (HumphreysCh1.autGroupToLieEquiv σ).ofSubalgebras H H hσH
  have fixed : ∀ h : H, e h = h := by
    apply eq_self_of_fixes_dominantWeights H b e.toLinearEquiv
    intro lam dominant
    let M := TauCeti.irreducibleQuotient b lam
    have : FiniteDimensional F M :=
      TauCeti.finiteDimensional_irreducibleQuotient_of_isDominantIntegral
        (show TauCeti.IsDominantIntegral b lam from dominant)
    have hv := TauCeti.isHighestWeightVector_irreducibleQuotientGenerator b lam
    apply innerAut_fixes_highestWeight H b hσ hσH hσB lam hv.ne_zero hv.lie_eq_smul
      (fun _ hn => hv.lie_eq_zero_of_mem_positiveNilradical hn)
    intro μ w hw hwgt hnil
    exact (TauCeti.isHighestWeightVector_iff.mpr ⟨hw,hwgt,hnil⟩).unique_of_isIrreducible hv
  exact fun h => congrArg Subtype.val (fixed h)

/-- **§16.5 Automorphism group decomposition (`Aut L = Int L ⋊ Γ(L)` and `E(L) = Int L`)**
(Humphreys §16.5, p. 87): Let `L` be a finite-dimensional semisimple Lie algebra (`CharZero F`,
`IsAlgClosed F`), `H` a CSA, `Δ` a base of `lieRootSystem H hH`, and `φ : diagramAutGroup hΔ →* Aut L`
the graph-automorphism subgroup `Γ(L) = φ.range` from Exercise 14.6. Then:
1. Every `τ ∈ Aut L` decomposes as `τ = σ * γ * δ` with `σ ∈ E(L)`, `γ ∈ Γ(L)`, and `δ` diagonal.
2. Every diagonal automorphism lies in `E(L)`, hence `E(L) ⊔ Γ(L) = ⊤` (`Aut L = E(L) · Γ(L)`).
3. `Int L ⊓ Γ(L) = ⊥` (semidirect product `Aut L = Int L ⋊ Γ(L)`).
4. `E(L) = Int L` (`elementaryAutGroup F L = HumphreysCh1.innerAutSubgroup F L`). -/
theorem section_16_5_aut_decomp {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    [LieAlgebra.HasTrivialRadical F L]
    (H : LieSubalgebra F L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L]
    (hH : HumphreysCh2.IsMaximalToral H)
    {Δ : Set (HumphreysCh2.rootRealSpace H)} (hΔ : (lieRootSystem H hH).IsBase Δ)
    (x : {α : H.root // HumphreysCh2.rootToReal H α ∈ Δ} → L)
    (hx : ∀ i, x i ∈ rootSpace H ((i.1 : Weight F H L) : H → F) ∧ x i ≠ 0) :
    ∃ (φ : (lieRootSystem H hH).diagramAutGroup hΔ →* HumphreysCh1.autGroup F L),
      Function.Injective φ ∧
      (∀ τ : HumphreysCh1.autGroup F L,
        ∃ σ ∈ elementaryAutGroup F L, ∃ γ ∈ φ.range, ∃ δ : HumphreysCh1.autGroup F L,
          IsDiagonalAut H δ ∧ τ = σ * γ * δ) ∧
      (elementaryAutGroup F L ⊔ φ.range = ⊤) ∧
      (HumphreysCh1.innerAutSubgroup F L ⊓ φ.range = ⊥) ∧
      (elementaryAutGroup F L = HumphreysCh1.innerAutSubgroup F L) := by
  classical
  have : LieAlgebra.IsKilling F L := inferInstance
  obtain ⟨φ, hφ_inj, hφH, _, _⟩ := exercise_14_6 H hH hΔ x hx
  -- Build the TauCeti `RootPairing.Base` corresponding to `Δ` via `mathlibBaseOfHumphreysBase`!
  let R := lieRootSystem H hH
  let b : (IsKilling.rootSystem H).Base := mathlibBaseOfHumphreysBase H hH hΔ
  have hb_supp : ∀ α : H.root, α ∈ b.support ↔ HumphreysCh2.rootToReal H α ∈ Δ :=
    mem_mathlibBaseOfHumphreysBase_support H hH hΔ
  let B : LieSubalgebra F L := TauCeti.borelSubalgebra H b
  have hB : IsBorelSubalgebra B := (lemma_16_3C H).1 b
  have hHB : H ≤ B := TauCeti.le_borelSubalgebra H b
  -- The action on roots identifies the diagram component of a pair stabilizer.
  have hdiag_aut_of_stab : ∀ ρ : HumphreysCh1.autGroup F L,
      H.map (HumphreysCh1.autGroupToLieEquiv ρ).toLieHom = H →
      B.map (HumphreysCh1.autGroupToLieEquiv ρ).toLieHom = B →
      ∃ g : R.diagramAutGroup hΔ,
        ∀ h : H, (inducedCartanEquiv H hH H hH (diagramAutToIso H hH hΔ g) h : L) =
          HumphreysCh1.autGroupToLieEquiv ρ (h : L) := by
    intro ρ hρH hρB
    let σ := HumphreysCh1.autGroupToLieEquiv ρ
    obtain ⟨f, hf, hfΔ, hfroot⟩ :=
      exists_real_diagram_action_of_stabilizes_borel b Δ hΔ.1 hb_supp σ hρH hρB
    let g : R.diagramAutGroup hΔ := ⟨f, fun _ hv => hf hv, hfΔ⟩
    let θ := diagramAutToIso H hH hΔ g
    exact ⟨g, cartanAction_eq_of_real_root_action σ hρH f hfroot
      (inducedRootEquiv H hH H hH θ) (inducedCartanEquiv H hH H hH θ)
      (rootToReal_inducedRootEquiv H hH H hH θ) (inducedCartanEquiv_root_apply H hH H hH θ)
      (rootToReal_injective H)⟩
  obtain ⟨hdecomp, hsup_eq_top⟩ := aut_decomposition_of_agreement_on_cartan H B hB hHB φ.range (by
    intro ρ hρH hρB
    obtain ⟨g,hg⟩ := hdiag_aut_of_stab ρ hρH hρB
    exact ⟨φ g, ⟨g,rfl⟩, fun h => (hφH g h).trans (hg h)⟩)
  -- An inner diagram automorphism fixes the Cartan, hence every simple root.
  have hinf_eq_bot : HumphreysCh1.innerAutSubgroup F L ⊓ φ.range = ⊥ := by
    rw [_root_.eq_bot_iff]
    rintro u ⟨hu_int, g, rfl⟩
    let θ := diagramAutToIso H hH hΔ g
    obtain ⟨hφH_stab, hφB_stab⟩ := stabilizes_cartan_borel_of_diagram_lift b Δ hb_supp
      g.1 g.2.2 (HumphreysCh1.autGroupToLieEquiv (φ g)) (inducedCartanEquiv H hH H hH θ)
      (hφH g) (inducedRootEquiv H hH H hH θ) (rootToReal_inducedRootEquiv H hH H hH θ)
      (inducedCartanEquiv_root_apply H hH H hH θ)
    have hfixH : ∀ h : H, HumphreysCh1.autGroupToLieEquiv (φ g) (h : L) = h :=
      innerAut_fixes_cartan_of_stabilizes_borel H b hu_int hφH_stab hφB_stab
    have hcartan (h : H) : inducedCartanEquiv H hH H hH θ h = h :=
      Subtype.ext ((hφH g h).symm.trans (hfixH h))
    have hg1 := diagram_eq_one_of_fixes_cartan (R.diagramAutGroup hΔ) g R.span_eq_top
      (inducedRootEquiv H hH H hH θ) (inducedCartanEquiv H hH H hH θ)
      (rootToReal_inducedRootEquiv H hH H hH θ) (inducedCartanEquiv_root_apply H hH H hH θ) hcartan
    exact Subgroup.mem_bot.mpr (by rw [hg1, map_one])
  exact ⟨φ, hφ_inj, hdecomp, hsup_eq_top, hinf_eq_bot, elementaryAutGroup_eq_innerAutSubgroup⟩


end HumphreysCh4

end
