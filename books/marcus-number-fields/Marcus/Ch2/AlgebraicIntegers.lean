import Mathlib

/-!
# Marcus, *Number Fields*, Chapter 2 — algebraic integers

Theorem 1 with Corollary 1, and Theorem 2 with Corollaries 1–3 (Marcus, pp. 10–12).

Conventions (see `CONVENTIONS.md`): an algebraic integer is an element `α` with
`IsIntegral ℤ α` (G2); a number field is an abstract field `K` with `[NumberField K]` (G1) and its
number ring `R = 𝔸 ∩ K` is `𝓞 K` (G2). Statements that Marcus makes for `α ∈ ℂ` are stated for
an arbitrary field `L` (of characteristic `0` where needed), which contains the case `L = ℂ`.
-/

open Polynomial NumberField

namespace Marcus

/-- **`T1`** — Marcus, Theorem 1 (p. 10).
For an algebraic number `α` (in any field of characteristic `0`, e.g. `ℂ`), `α` is an algebraic
integer iff every coefficient of its minimal polynomial over `ℚ` is an integer. -/
theorem T1 {L : Type*} [Field L] [CharZero L] {α : L} (hα : IsAlgebraic ℚ α) :
    IsIntegral ℤ α ↔ ∀ i, ∃ z : ℤ, (minpoly ℚ α).coeff i = z := by
  constructor
  · intro h i
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h, coeff_map]
    exact ⟨_, eq_intCast _ _⟩
  · intro h
    have hlifts : minpoly ℚ α ∈ lifts (algebraMap ℤ ℚ) := by
      rw [lifts_iff_coeff_lifts]
      intro n
      obtain ⟨z, hz⟩ := h n
      exact ⟨z, by rw [hz, eq_intCast]⟩
    obtain ⟨q, hq, -, hqm⟩ :=
      lifts_and_degree_eq_and_monic hlifts (minpoly.monic hα.isIntegral)
    refine ⟨q, hqm, ?_⟩
    rw [← aeval_def, ← aeval_map_algebraMap ℚ, hq, minpoly.aeval]

/-- **`T1.C1`** — Marcus, Theorem 1, Corollary 1 (p. 10).
`𝔸 ∩ ℚ = ℤ`: in any field `L` of characteristic `0` (e.g. `ℂ`), the algebraic integers that are
rational numbers are exactly the integers. -/
theorem T1.C1 {L : Type*} [Field L] [CharZero L] :
    {x : L | IsIntegral ℤ x} ∩ Set.range ((↑) : ℚ → L) = Set.range ((↑) : ℤ → L) := by
  ext x
  constructor
  · rintro ⟨hx, q, rfl⟩
    have hq : IsIntegral ℤ q := by
      have h' : IsIntegral ℤ (algebraMap ℚ L q) := by rwa [eq_ratCast]
      exact isIntegral_algebraMap_iff.mp h'
    obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
    exact ⟨z, by simp⟩
  · rintro ⟨z, rfl⟩
    refine ⟨?_, z, by simp⟩
    simpa using (isIntegral_algebraMap (R := ℤ) (A := L) (x := z))

/-- **`T2`** — Marcus, Theorem 2 (p. 11).
For `α` in a field `L` (e.g. `ℂ`), the following are equivalent: (1) `α` is an algebraic integer;
(2) the additive group of `ℤ[α]` is finitely generated; (3) `α` lies in a subring of `L` whose
additive group is finitely generated; (4) `α A ⊆ A` for some nonzero finitely generated additive
subgroup `A` of `L`. -/
theorem T2 {L : Type*} [Field L] (α : L) :
    List.TFAE
      [IsIntegral ℤ α,
        (Algebra.adjoin ℤ ({α} : Set L)).toSubring.toAddSubgroup.FG,
        ∃ S : Subring L, α ∈ S ∧ S.toAddSubgroup.FG,
        ∃ A : AddSubgroup L, A ≠ ⊥ ∧ A.FG ∧ ∀ a ∈ A, α * a ∈ A] := by
  tfae_have 1 → 2 := fun h => (Submodule.fg_iff_addSubgroup_fg _).mp h.fg_adjoin_singleton
  tfae_have 2 → 3 := fun h => ⟨_, Algebra.subset_adjoin (Set.mem_singleton α), h⟩
  tfae_have 3 → 4 := by
    rintro ⟨S, hS, hfg⟩
    refine ⟨S.toAddSubgroup, ?_, hfg, fun a ha => S.mul_mem hS ha⟩
    intro h
    have h1 : (1 : L) ∈ S.toAddSubgroup := S.one_mem
    rw [h, AddSubgroup.mem_bot] at h1
    exact one_ne_zero h1
  tfae_have 4 → 1 := by
    rintro ⟨A, hA, hfg, hmul⟩
    refine isIntegral_of_smul_mem_submodule (R := ℤ) (A := L) (M := L) A.toIntSubmodule ?_ ?_ α ?_
    · intro h
      apply hA
      rw [← AddSubgroup.toIntSubmodule_toAddSubgroup A, h]
      rfl
    · rw [Submodule.fg_iff_addSubgroup_fg, AddSubgroup.toIntSubmodule_toAddSubgroup]
      exact hfg
    · intro n hn
      exact hmul n hn
  tfae_finish

/-- **`T2.C1`** — Marcus, Theorem 2, Corollary 1 (p. 12).
The algebraic integers of a field `L` (e.g. `𝔸 ⊂ ℂ`) form a subring of `L`. -/
theorem T2.C1 {L : Type*} [Field L] : ∃ S : Subring L, (S : Set L) = {α | IsIntegral ℤ α} :=
  ⟨(integralClosure ℤ L).toSubring, by
    ext x
    exact mem_integralClosure_iff ℤ L⟩

/-- **`T2.C2`** — Marcus, Theorem 2, Corollary 2 (p. 12).
For a number field `K`: the algebraic integers of `K` form a subring `R`; every `α ∈ K` has a
nonzero integer multiple `m α` in `R`; and `K` is the field of fractions of `R = 𝓞 K`. -/
theorem T2.C2 (K : Type*) [Field K] [NumberField K] :
    (∃ S : Subring K, (S : Set K) = {x | IsIntegral ℤ x}) ∧
      (∀ α : K, ∃ m : ℤ, m ≠ 0 ∧ IsIntegral ℤ ((m : K) * α)) ∧
      IsFractionRing (𝓞 K) K := by
  refine ⟨T2.C1, fun α => ?_, inferInstance⟩
  have hα : IsAlgebraic ℤ α :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic α)
  obtain ⟨m, hm, hint⟩ := hα.exists_integral_multiple
  exact ⟨m, hm, by rwa [zsmul_eq_mul] at hint⟩

/-- **`T2.C3`** — Marcus, Theorem 2, Corollary 3 (p. 12).
(a) The algebraic integers of a field `L` (e.g. `𝔸 ⊂ ℂ`) are integrally closed in `L`: a root in
`L` of a monic polynomial with algebraic-integer coefficients is an algebraic integer.
(b) For a number field `K`, a root in `K` of a monic polynomial over `R = 𝓞 K` lies in `R`. -/
theorem T2.C3 (L : Type*) [Field L] (K : Type*) [Field K] [NumberField K] :
    (∀ p : (integralClosure ℤ L)[X], p.Monic → ∀ α : L, aeval α p = 0 → IsIntegral ℤ α) ∧
      ∀ p : (𝓞 K)[X], p.Monic → ∀ x : K, aeval x p = 0 → ∃ y : 𝓞 K, (y : K) = x := by
  refine ⟨fun p hp α hα => ?_, fun p hp x hx => ?_⟩
  · exact isIntegral_trans (R := ℤ) (A := integralClosure ℤ L) α ⟨p, hp, by rwa [← aeval_def]⟩
  · have hint : IsIntegral ℤ x :=
      isIntegral_trans (R := ℤ) (A := 𝓞 K) x ⟨p, hp, by rwa [← aeval_def]⟩
    exact ⟨⟨x, hint⟩, rfl⟩

end Marcus
