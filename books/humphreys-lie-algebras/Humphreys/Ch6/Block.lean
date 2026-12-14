import Humphreys.Ch6.WeightExact
import Humphreys.Ch6.LinkedWeights

/-! # The subquotients of a Verma module (§24.2)

All weights lie below one upper bound. The central character restricts
possible highest weights to a finite shifted orbit. -/

namespace HumphreysCh6
open TauCeti LieAlgebra LieModule Module
open TauCeti.UniversalEnvelopingAlgebra (representation map_representation)

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
  {L : Type*} [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  (b : (IsKilling.rootSystem H).Base) (lam : Dual K H)
  {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
local notation "P" => IsKilling.rootSystem H

structure InBlock (M : Type*) [AddCommGroup M] [Module K M] [LieRingModule L M]
    [LieModule K L M] : Prop where
  split : SplitWeights H M
  finite : ∀ μ : Dual K H, FiniteDimensional K (space M μ)
  below : ∀ μ : Dual K H, space M μ ≠ ⊥ → lam - μ ∈ posRootCone P b
  scalar : ∀ (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)) (m : M),
    representation K L M z.val m = vermaCentralCharacter b lam z • m

theorem verma_inBlock : InBlock b lam (VermaModule b lam) := by
  have hv := isHighestWeightVector_vermaGenerator b lam
  have hg := lieSpan_vermaGenerator_eq_top b lam
  refine ⟨iSup_weightSpace_vermaModule_eq_top b lam, fun μ => theorem_20_2c hv hg μ,
    fun μ h => theorem_20_2b hv hg ?_,
    hv.representation_eq_vermaCentralCharacter_smul_of_lieSpan_eq_top hg⟩
  exact fun he => h (bot_unique ((weightSpace_le_genWeightSpace _ _).trans he.le))

variable {b lam}

omit [CharZero K] [IsAlgClosed K] [IsKilling K L] [FiniteDimensional K L] [H.IsCartanSubalgebra] in
private theorem nonzero_space {μ : Dual K H} (h : space M μ ≠ ⊥) :
    ∃ v : M, v ∈ space M μ ∧ v ≠ 0 := by
  by_contra! hh
  exact h (bot_unique fun v hv => by rw [LieSubmodule.mem_bot]; exact hh v hv)

theorem InBlock.sub (h : InBlock b lam M) (N : LieSubmodule K L M) : InBlock b lam N := by
  refine ⟨split_sub h.split N, fun μ => ?_, fun μ hn => ?_, fun z m => ?_⟩
  · have _ := h.finite μ
    exact FiniteDimensional.of_injective _ (onSpace_injective N.incl (LieSubmodule.injective_incl N) μ)
  · obtain ⟨v, hv, hv0⟩ := nonzero_space hn
    apply h.below
    intro he
    have hu := (onSpace N.incl μ ⟨v, hv⟩).property
    exact hv0 (Subtype.ext ((LieSubmodule.mem_bot _).mp (he.le hu)))
  · apply LieSubmodule.injective_incl N
    rw [map_representation, h.scalar, map_smul]

theorem InBlock.image (h : InBlock b lam M) {Q : Type*} [AddCommGroup Q] [Module K Q]
    [LieRingModule L Q] [LieModule K L Q] (φ : M →ₗ⁅K,L⁆ Q) (hs : Function.Surjective φ) :
    InBlock b lam Q := by
  refine ⟨split_image h.split φ hs, fun μ => ?_, fun μ hn => ?_, fun z m => ?_⟩
  · have _ := h.finite μ
    exact FiniteDimensional.of_surjective _ (onSpace_surjective h.split φ hs μ)
  · obtain ⟨v, hv, hv0⟩ := nonzero_space hn
    obtain ⟨x, hx⟩ := onSpace_surjective h.split φ hs μ ⟨v, hv⟩
    apply h.below
    intro he
    have hmem := x.property
    have hzero := (LieSubmodule.mem_bot _).mp (he.le hmem)
    have hx0 : x = 0 := Subtype.ext hzero
    rw [hx0, map_zero] at hx
    exact hv0 (congrArg Subtype.val hx.symm)
  · obtain ⟨x, rfl⟩ := hs m
    rw [← map_representation, h.scalar, map_smul]

theorem InBlock.highest [Nontrivial M] (h : InBlock b lam M) :
    ∃ (w : (P).weylGroup) (v : M), IsHighestWeightVector b (dotAction P b w lam) v := by
  classical
  obtain ⟨μ, v, hv⟩ := lemma_24_2 b h.split {lam} fun μ hm => ⟨lam, by simp, h.below μ hm⟩
  have he : vermaCentralCharacter b lam = vermaCentralCharacter b μ :=
    AlgHom.ext fun z => (hv.vermaCentralCharacter_eq_of_representation_eq_smul (h.scalar z v)).symm
  obtain ⟨w, rfl⟩ := (vermaCentralCharacter_eq_iff b).mp he
  exact ⟨w, v, hv⟩
end HumphreysCh6
