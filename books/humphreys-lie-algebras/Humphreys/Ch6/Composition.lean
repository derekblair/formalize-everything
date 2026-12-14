import Humphreys.Ch6.Series

/-! # Linkage and multiplicities of the composition factors (§24.2) -/

noncomputable section
namespace HumphreysCh6
open TauCeti LieAlgebra LieModule Module
open scoped Classical
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
  {L : Type*} [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  (b : (IsKilling.rootSystem H).Base) (lam : Dual K H)
local notation "P" => IsKilling.rootSystem H

def belowLinked (μ : Dual K H) : Prop :=
  lam - μ ∈ posRootCone P b ∧ vermaCentralCharacter b lam = vermaCentralCharacter b μ

def charSimple (χ : Dual K H) : ℤ := finrank K (space (irreducibleQuotient b lam) χ)
def charVerma (χ : Dual K H) : ℤ := finrank K (space (VermaModule b lam) χ)

variable {b lam} {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

theorem Series.factors {s : List (Dual K H)} (hs : Series b M s) (h : InBlock b lam M) :
    (∀ μ ∈ s, belowLinked b lam μ) ∧
      ∀ χ : Dual K H, (finrank K (space M χ) : ℤ) = (s.map fun μ => charSimple b μ χ).sum := by
  induction hs with
  | @simple V _ _ _ _ μ e =>
    obtain ⟨e⟩ := e
    have hv := (isHighestWeightVector_irreducibleQuotientGenerator b μ).congr e.symm
    have hg := h.image e.toLieModuleHom e.surjective
    constructor
    · intro ν hν
      obtain rfl := List.mem_singleton.mp hν
      refine ⟨h.below _ ?_, AlgHom.ext fun z =>
        (hv.vermaCentralCharacter_eq_of_representation_eq_smul (h.scalar z _)).symm⟩
      exact fun he => hv.ne_zero ((LieSubmodule.mem_bot _).mp (he.le (highest_mem hv)))
    · intro χ
      have _ := h.finite χ
      have _ := hg.finite χ
      have hi := onSpace_injective e.toLieModuleHom e.injective χ
      have hs := onSpace_surjective h.split e.toLieModuleHom e.surjective χ
      simp only [List.map_singleton, List.sum_singleton, charSimple]
      exact congrArg Nat.cast (LinearEquiv.ofBijective _ ⟨hi,hs⟩).finrank_eq
  | splice N _ _ ih₁ ih₂ =>
    obtain ⟨h₁, e₁⟩ := ih₁ (h.sub N)
    obtain ⟨h₂, e₂⟩ := ih₂ (h.image _ (LieSubmodule.Quotient.surjective_mk' N))
    constructor
    · intro μ hm
      exact (List.mem_append.mp hm).elim (h₁ μ) (h₂ μ)
    · intro χ
      have _ := h.finite χ
      rw [space_dim_add h.split N, Nat.cast_add, e₁, e₂, List.map_append, List.sum_append]

theorem simple_top (b : (IsKilling.rootSystem H).Base) (lam : Dual K H) :
    charSimple b lam lam = 1 := by
  rw [charSimple, top_dimension (isHighestWeightVector_irreducibleQuotientGenerator b lam)
    (lieSpan_irreducibleQuotientGenerator_eq_top b lam), Nat.cast_one]

theorem simple_lower {μ : Dual K H} (hm : belowLinked b lam μ) (hne : μ ≠ lam) :
    charSimple b μ lam = 0 := by
  have hv := isHighestWeightVector_irreducibleQuotientGenerator b μ
  have hg := lieSpan_irreducibleQuotientGenerator_eq_top b μ
  have he : space (irreducibleQuotient b μ) lam = ⊥ := by
    by_contra hn
    have hu : μ - lam ∈ posRootCone P b :=
      theorem_20_2b hv hg (fun he => hn (bot_unique ((weightSpace_le_genWeightSpace _ _).trans he.le)))
    exact hne (sub_eq_zero.mp (eq_zero_of_add_eq_zero_of_mem_posRootCone P b hu hm.1 (by abel)))
  rw [charSimple, ← LieSubmodule.finrank_toSubmodule, he, LieSubmodule.bot_toSubmodule, finrank_bot, Nat.cast_zero]

theorem proposition_24_2 (b : (IsKilling.rootSystem H).Base) (lam : Dual K H) :
    (∃ s, Series b (VermaModule b lam) s) ∧
      ∀ s, Series b (VermaModule b lam) s →
        (∀ μ ∈ s, belowLinked b lam μ) ∧ s.count lam = 1 := by
  have hn := nontrivial_of_ne _ _ (vermaGenerator_ne_zero b lam)
  have h := verma_inBlock b lam
  refine ⟨h.series, fun s hs => ?_⟩
  obtain ⟨hl, he⟩ := hs.factors h
  refine ⟨hl, ?_⟩
  have ht := he lam
  rw [top_dimension (isHighestWeightVector_vermaGenerator b lam) (lieSpan_vermaGenerator_eq_top b lam),
    Nat.cast_one] at ht
  suffices hh : ∀ l : List (Dual K H), (∀ μ ∈ l, belowLinked b lam μ) →
      (l.map fun μ => charSimple b μ lam).sum = (l.count lam : ℤ) by
    rw [hh s hl] at ht
    exact_mod_cast ht.symm
  intro l
  induction l with
  | nil => simp
  | cons μ l ih =>
    intro hall
    have ha := hall μ List.mem_cons_self
    have hh := ih fun ν hν => hall ν (List.mem_cons_of_mem _ hν)
    by_cases heq : μ = lam
    · subst μ; simp [simple_top, hh, add_comm]
    · simp [simple_lower ha heq, hh, heq]

end HumphreysCh6
