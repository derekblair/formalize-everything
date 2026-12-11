import Mathlib
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.NumberField.FixedField
import TauCeti.NumberTheory.NumberField.Frobenius.FixedField.Inertia
import TauCeti.NumberTheory.NumberField.Frobenius.FixedField.SplittingType
import TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.RamificationInertia.HilbertTheory.Basic
import TauCeti.NumberTheory.RamificationInertia.HilbertTheory.InertiaOverDecomposition
import TauCeti.NumberTheory.RamificationInertia.HilbertTheory.ResidueDegree
import TauCeti.NumberTheory.RamificationInertia.HilbertTheory.IntermediateRing
import TauCeti.NumberTheory.RamificationInertia.DoubleCoset.Invariant.DecompositionOrbits
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.RingTheory.Invariant.Basic
import TauCeti.GroupTheory.QuotientGroup.Basic
import Marcus.Ch4.Defs
import Marcus.Ch4.Frobenius

/-!
# Marcus, Chapter 4 — the Hilbert ramification tower and its consequences

Theorems 28, 29, 31 and 33 of Marcus, *Number Fields*, with the corollaries of 28, 29 and 31.
Throughout, `L/K` (or `M/K`) is a Galois extension of number fields, `Q` a nonzero prime of the
ring of integers of the top field lying over the prime `P` of `𝓞 K`, `D` its decomposition
group (`MulAction.stabilizer`) and `E` its inertia group (`Ideal.inertia`).

Marcus's "`P` splits completely in `F`" is read as "`P` has `[F : K]` primes above it in `𝓞 F`"
and "`P` is unramified in `F`" as "every prime of `𝓞 F` above `P` has ramification index one".
-/

open NumberField
open scoped Pointwise

namespace Marcus.Aux.ch4

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

omit [NumberField K] in
/-- A maximal ideal of `𝓞 L` lying over `P` is nonzero, and `P` is maximal. -/
theorem ne_bot_and_isMaximal (P : Ideal (𝓞 K)) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver P] : Q ≠ ⊥ ∧ P.IsMaximal := by
  refine ⟨Ring.ne_bot_of_isMaximal_of_not_isField ‹_› (RingOfIntegers.not_isField L), ?_⟩
  rw [Ideal.LiesOver.over (P := Q) (p := P)]
  exact Ideal.IsMaximal.under (𝓞 K) Q

/-- Residue extensions of number fields are separable. -/
theorem isSeparable_residue (Q : Ideal (𝓞 L)) [Q.IsMaximal] :
    Algebra.IsSeparable (𝓞 K ⧸ Q.under (𝓞 K)) (𝓞 L ⧸ Q) := by
  have hQ := (ne_bot_and_isMaximal (Q.under (𝓞 K)) Q).1
  have := (ne_bot_and_isMaximal (Q.under (𝓞 K)) Q).2
  let := Ideal.Quotient.field Q
  let := Ideal.Quotient.field (Q.under (𝓞 K))
  have : Finite (𝓞 L ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hQ
  infer_instance

/-- In a Galois extension, if the decomposition group of one prime above `P` is normal, every
prime above `P` has the same decomposition group. -/
theorem stabilizer_eq_of_normal [IsGalois K L] (P : Ideal (𝓞 K)) (Q Q' : Ideal (𝓞 L))
    [Q.IsPrime] [Q'.IsPrime] [Q.LiesOver P] [Q'.LiesOver P]
    (hD : (MulAction.stabilizer (L ≃ₐ[K] L) Q).Normal) :
    MulAction.stabilizer (L ≃ₐ[K] L) Q' = MulAction.stabilizer (L ≃ₐ[K] L) Q := by
  obtain ⟨σ, rfl⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L) (L ≃ₐ[K] L) Q Q'
    (by rw [← Ideal.LiesOver.over (P := Q) (p := P), ← Ideal.LiesOver.over (P := Q') (p := P)])
  rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj, MulEquiv.toMonoidHom_eq_coe]
  exact Subgroup.normal_iff_map_conj_eq.mp hD σ

/-- In a Galois extension, if the inertia group of one prime above `P` is normal, every prime
above `P` has the same inertia group. -/
theorem inertia_eq_of_normal [IsGalois K L] (P : Ideal (𝓞 K)) (Q Q' : Ideal (𝓞 L))
    [Q.IsPrime] [Q'.IsPrime] [Q.LiesOver P] [Q'.LiesOver P]
    (hE : (Q.inertia (L ≃ₐ[K] L)).Normal) :
    Q'.inertia (L ≃ₐ[K] L) = Q.inertia (L ≃ₐ[K] L) := by
  obtain ⟨σ, rfl⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L) (L ≃ₐ[K] L) Q Q'
    (by rw [← Ideal.LiesOver.over (P := Q) (p := P), ← Ideal.LiesOver.over (P := Q') (p := P)])
  rw [Ideal.inertia_smul]
  exact Subgroup.normal_iff_map_conj_eq.mp hE σ

/-- Marcus's "`P` is unramified in `F`" agrees with Mathlib's `Algebra.IsUnramifiedIn`. -/
theorem isUnramifiedIn_iff {F : Type*} [Field F] [NumberField F] [Algebra K F]
    (P : Ideal (𝓞 K)) :
    Algebra.IsUnramifiedIn (𝓞 F) P ↔
      ∀ Q : Ideal (𝓞 F), Q.IsPrime → Q.LiesOver P → Q.ramificationIdx (𝓞 K) = 1 := by
  rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]

end Marcus.Aux.ch4

namespace Marcus

open Marcus.Aux.ch4

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- **`T28`** (part a) — Marcus, Theorem 28 (p. 70).
For `L/K` Galois and `Q | P`, reduction `D(Q|P) → Gal((𝓞 L ⧸ Q)/(𝓞 K ⧸ P))` is surjective with
kernel the inertia group (read inside `D`), so `D/E` is cyclic of order `f(Q|P)`. -/
theorem T28.a [IsGalois K L] (P : Ideal (𝓞 K)) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver P] :
    Function.Surjective (Ideal.Quotient.stabilizerHom Q P (L ≃ₐ[K] L)) ∧
      (Ideal.Quotient.stabilizerHom Q P (L ≃ₐ[K] L)).ker =
        Q.inertia (MulAction.stabilizer (L ≃ₐ[K] L) Q) ∧
      IsCyclic (MulAction.stabilizer (L ≃ₐ[K] L) Q ⧸
        Q.inertia (MulAction.stabilizer (L ≃ₐ[K] L) Q)) ∧
      Nat.card (MulAction.stabilizer (L ≃ₐ[K] L) Q ⧸
        Q.inertia (MulAction.stabilizer (L ≃ₐ[K] L) Q)) = Q.inertiaDeg (𝓞 K) := by
  obtain ⟨hQ, _⟩ := ne_bot_and_isMaximal P Q
  have hsurj := Ideal.Quotient.stabilizerHom_surjective (L ≃ₐ[K] L) P Q
  have hker := Ideal.Quotient.ker_stabilizerHom Q P (L ≃ₐ[K] L)
  refine ⟨hsurj, hker, ?_, ?_⟩
  · let := Ideal.Quotient.field Q
    let := Ideal.Quotient.field P
    have : Finite (𝓞 L ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hQ
    have e := (QuotientGroup.quotientMulEquivOfEq hker).symm.trans
      (QuotientGroup.quotientKerEquivOfSurjective _ hsurj)
    exact e.isCyclic.mpr inferInstance
  · have h1 := Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G := L ≃ₐ[K] L) P Q
    have h3 : Q.inertia (MulAction.stabilizer (L ≃ₐ[K] L) Q) =
        (Q.inertia (L ≃ₐ[K] L)).subgroupOf (MulAction.stabilizer (L ≃ₐ[K] L) Q) :=
      (AddSubgroup.subgroupOf_inertia _ _).symm
    have h4 : Nat.card (Q.inertia (MulAction.stabilizer (L ≃ₐ[K] L) Q)) =
        Nat.card (Q.inertia (L ≃ₐ[K] L)) := by
      rw [h3]
      exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe (Ideal.inertia_le_stabilizer Q)).toEquiv
    have h2 := (Q.inertia (MulAction.stabilizer (L ≃ₐ[K] L) Q)).card_mul_index
    rw [h4, h1] at h2
    have hpos : 0 < Nat.card (Q.inertia (L ≃ₐ[K] L)) := Nat.card_pos
    exact Nat.eq_of_mul_eq_mul_left hpos h2

/-- **`T28`** (part b) — Marcus, Theorem 28 (p. 70).
In the tower `K ⊆ L^D ⊆ L^E ⊆ L`: `[L^D : K] = r` (the number of primes of `L` above `P`),
`[L^E : L^D] = f(Q|P)` and `[L : L^E] = e(Q|P)`. -/
theorem T28.b [IsGalois K L] (P : Ideal (𝓞 K)) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver P] :
    let LD := IntermediateField.fixedField (MulAction.stabilizer (L ≃ₐ[K] L) Q)
    let LE : IntermediateField LD L := IntermediateField.extendScalars
      (IntermediateField.fixedField_antitone (Ideal.inertia_le_stabilizer Q) :
        LD ≤ IntermediateField.fixedField (Q.inertia (L ≃ₐ[K] L)))
    Module.finrank K LD = (P.primesOver (𝓞 L)).ncard ∧
      Module.finrank LD LE = Q.inertiaDeg (𝓞 K) ∧
      Module.finrank LE L = Q.ramificationIdx (𝓞 K) := by
  intro LD LE
  obtain ⟨-, _⟩ := ne_bot_and_isMaximal P Q
  have hle : LD ≤ IntermediateField.fixedField (Q.inertia (L ≃ₐ[K] L)) :=
    IntermediateField.fixedField_antitone (Ideal.inertia_le_stabilizer Q)
  have : IsDecompositionField K L Q LD :=
    inferInstanceAs (IsDecompositionField K L Q
      (FixedPoints.intermediateField (MulAction.stabilizer (L ≃ₐ[K] L) Q)))
  have : IsGaloisGroup (Q.inertia (L ≃ₐ[K] L))
      (IntermediateField.fixedField (Q.inertia (L ≃ₐ[K] L))) L :=
    inferInstanceAs (IsGaloisGroup (Q.inertia (L ≃ₐ[K] L))
      (FixedPoints.intermediateField (Q.inertia (L ≃ₐ[K] L)) : IntermediateField K L) L)
  have : IsGaloisGroup (Q.inertia (L ≃ₐ[K] L)) LE L := isGaloisGroup_extendScalars hle
  have : IsScalarTower K LE L := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  have : IsScalarTower K LD LE := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  refine ⟨?_, ?_, ?_⟩
  · exact IsDecompositionField.rank_right (𝓞 K) K L P Q LD
  · rw [IsInertiaField.rank_decompositionField (𝓞 K) K L P Q LD LE,
      Ideal.inertiaDegIn_eq_inertiaDeg P Q (L ≃ₐ[K] L)]
  · rw [IsInertiaField.rank_left (𝓞 K) K L P Q LE,
      Ideal.ramificationIdxIn_eq_ramificationIdx P Q (L ≃ₐ[K] L)]

/-- **`T28`** (part c) — Marcus, Theorem 28 (p. 70).
Ramification indices and residue degrees along `P ⊆ Q_D ⊆ Q_E ⊆ Q`: `e = f = 1` for
`Q_D | P`; `e = 1`, `f = f(Q|P)` for `Q_E | Q_D`; `e = e(Q|P)`, `f = 1` for `Q | Q_E`. -/
theorem T28.c [IsGalois K L] (P : Ideal (𝓞 K)) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver P] :
    let LD := IntermediateField.fixedField (MulAction.stabilizer (L ≃ₐ[K] L) Q)
    let LE : IntermediateField LD L := IntermediateField.extendScalars
      (IntermediateField.fixedField_antitone (Ideal.inertia_le_stabilizer Q) :
        LD ≤ IntermediateField.fixedField (Q.inertia (L ≃ₐ[K] L)))
    ((Q.under (𝓞 LD)).ramificationIdx (𝓞 K) = 1 ∧ (Q.under (𝓞 LD)).inertiaDeg (𝓞 K) = 1) ∧
      ((Q.under (𝓞 LE)).ramificationIdx (𝓞 LD) = 1 ∧
        (Q.under (𝓞 LE)).inertiaDeg (𝓞 LD) = Q.inertiaDeg (𝓞 K)) ∧
      (Q.ramificationIdx (𝓞 LE) = Q.ramificationIdx (𝓞 K) ∧ Q.inertiaDeg (𝓞 LE) = 1) := by
  intro LD LE
  have hle : LD ≤ IntermediateField.fixedField (Q.inertia (L ≃ₐ[K] L)) :=
    IntermediateField.fixedField_antitone (Ideal.inertia_le_stabilizer Q)
  have : IsDecompositionField K L Q LD :=
    inferInstanceAs (IsDecompositionField K L Q
      (FixedPoints.intermediateField (MulAction.stabilizer (L ≃ₐ[K] L) Q)))
  have : IsGaloisGroup (Q.inertia (L ≃ₐ[K] L))
      (IntermediateField.fixedField (Q.inertia (L ≃ₐ[K] L))) L :=
    inferInstanceAs (IsGaloisGroup (Q.inertia (L ≃ₐ[K] L))
      (FixedPoints.intermediateField (Q.inertia (L ≃ₐ[K] L)) : IntermediateField K L) L)
  have : IsGaloisGroup (Q.inertia (L ≃ₐ[K] L)) LE L := isGaloisGroup_extendScalars hle
  have : IsScalarTower (𝓞 K) (𝓞 LE) (𝓞 L) := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  have := isSeparable_residue (K := K) Q
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact TauCeti.IsDecompositionField.ramificationIdx_under_eq_one (𝓞 K) K L Q LD (𝓞 LD)
  · exact TauCeti.IsDecompositionField.inertiaDeg_under_eq_one (𝓞 K) K L Q LD (𝓞 LD)
  · exact TauCeti.IsInertiaField.ramificationIdx_under_eq_one_of_isDecompositionField
      (𝓞 K) K L Q LD (𝓞 LD) LE (𝓞 LE)
  · exact TauCeti.IsInertiaField.inertiaDeg_under_eq_of_isDecompositionField
      (𝓞 K) K L Q LD (𝓞 LD) LE (𝓞 LE)
  · exact TauCeti.IsInertiaField.ramificationIdx_eq (𝓞 K) K L Q LE (𝓞 LE)
  · exact TauCeti.IsInertiaField.inertiaDeg_eq_one (𝓞 K) K L Q LE (𝓞 LE)

/-- **`T28`** (part d) — Marcus, Theorem 28 (p. 70).
`|E(Q|P)| = e(Q|P)`, `|D(Q|P)| = e(Q|P) f(Q|P)`, and `[G : D(Q|P)] = r`, the number of primes of
`L` above `P`. -/
theorem T28.d [IsGalois K L] (P : Ideal (𝓞 K)) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver P] :
    Nat.card (Q.inertia (L ≃ₐ[K] L)) = Q.ramificationIdx (𝓞 K) ∧
      Nat.card (MulAction.stabilizer (L ≃ₐ[K] L) Q) =
        Q.ramificationIdx (𝓞 K) * Q.inertiaDeg (𝓞 K) ∧
      (MulAction.stabilizer (L ≃ₐ[K] L) Q).index = (P.primesOver (𝓞 L)).ncard := by
  refine ⟨Ideal.card_inertia_eq_ramificationIdx (𝓞 K) (L ≃ₐ[K] L) Q,
    Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := 𝓞 K) (G := L ≃ₐ[K] L) Q, ?_⟩
  rw [MulAction.index_stabilizer, Algebra.IsInvariant.orbit_eq_primesOver (𝓞 K) (𝓞 L) _ P Q]

/-- **`T28.C1`** — Marcus, Theorem 28, Corollary 1 (p. 71).
`Q_D` is the only prime of `L^D` under `Q`, and `Q` is the only prime of `L` above `Q_D`, and
also the only prime of `L` above `Q_E`. -/
theorem T28.C1 [IsGalois K L] (Q : Ideal (𝓞 L)) [Q.IsMaximal] :
    let LD := IntermediateField.fixedField (MulAction.stabilizer (L ≃ₐ[K] L) Q)
    let LE := IntermediateField.fixedField (Q.inertia (L ≃ₐ[K] L))
    (∀ Q' : Ideal (𝓞 LD), Q.LiesOver Q' → Q' = Q.under (𝓞 LD)) ∧
      (Q.under (𝓞 LD)).primesOver (𝓞 L) = {Q} ∧ (Q.under (𝓞 LE)).primesOver (𝓞 L) = {Q} := by
  intro LD LE
  refine ⟨fun Q' h => h.over, ?_, ?_⟩
  · exact Ideal.primesOver_under_eq_singleton_of_le_stabilizer (Q := Q) (C := 𝓞 LD)
      (H := MulAction.stabilizer (L ≃ₐ[K] L) Q) le_rfl
  · exact Ideal.primesOver_under_eq_singleton_of_le_stabilizer (Q := Q) (C := 𝓞 LE)
      (H := Q.inertia (L ≃ₐ[K] L)) (Ideal.inertia_le_stabilizer Q)

omit [NumberField K] [NumberField L] in
/-- **`T28.C2`** — Marcus, Theorem 28, Corollary 2 (p. 71).
For `σ ∈ Gal(L/K)`: `D(σQ|P) = σ D(Q|P) σ⁻¹`, `E(σQ|P) = σ E(Q|P) σ⁻¹`, and the corresponding
fixed fields are `σ(L^D)` and `σ(L^E)`. -/
theorem T28.C2 (Q : Ideal (𝓞 L)) (σ : L ≃ₐ[K] L) :
    MulAction.stabilizer (L ≃ₐ[K] L) (σ • Q) =
        (MulAction.stabilizer (L ≃ₐ[K] L) Q).map (MulAut.conj σ) ∧
      (σ • Q).inertia (L ≃ₐ[K] L) = (Q.inertia (L ≃ₐ[K] L)).map (MulAut.conj σ) ∧
      IntermediateField.fixedField (MulAction.stabilizer (L ≃ₐ[K] L) (σ • Q)) =
        (IntermediateField.fixedField (MulAction.stabilizer (L ≃ₐ[K] L) Q)).map σ.toAlgHom ∧
      IntermediateField.fixedField ((σ • Q).inertia (L ≃ₐ[K] L)) =
        (IntermediateField.fixedField (Q.inertia (L ≃ₐ[K] L))).map σ.toAlgHom := by
  have h1 : MulAction.stabilizer (L ≃ₐ[K] L) (σ • Q) =
      (MulAction.stabilizer (L ≃ₐ[K] L) Q).map (MulAut.conj σ) := by
    rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj, MulEquiv.toMonoidHom_eq_coe]
  have h2 := Ideal.inertia_smul σ Q (M := L ≃ₐ[K] L)
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h1, Subgroup.fixedField_map_conj]
  · rw [h2, Subgroup.fixedField_map_conj]

/-- **`T29`** (part a) — Marcus, Theorem 29 (p. 71).
For an intermediate field `F` with `Q_F = Q ∩ F`: `F ⊆ L^D` iff `e(Q_F|P) = f(Q_F|P) = 1`, and
`F ⊇ L^D` iff `Q` is the only prime of `L` above `Q_F`. -/
theorem T29.a [IsGalois K L] (P : Ideal (𝓞 K)) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver P] (F : IntermediateField K L) :
    (F ≤ IntermediateField.fixedField (MulAction.stabilizer (L ≃ₐ[K] L) Q) ↔
        (Q.under (𝓞 F)).ramificationIdx (𝓞 K) = 1 ∧ (Q.under (𝓞 F)).inertiaDeg (𝓞 K) = 1) ∧
      (IntermediateField.fixedField (MulAction.stabilizer (L ≃ₐ[K] L) Q) ≤ F ↔
        (Q.under (𝓞 F)).primesOver (𝓞 L) = {Q}) := by
  obtain ⟨H, rfl⟩ : ∃ H, IntermediateField.fixedField H = F :=
    ⟨F.fixingSubgroup, IsGalois.fixedField_fixingSubgroup F⟩
  refine ⟨?_, ?_⟩
  · rw [IntermediateField.le_fixedField_iff_le_fixingSubgroup,
      IntermediateField.fixingSubgroup_fixedField, ← Subgroup.relIndex_eq_one,
      ← Ideal.ramificationIdx_mul_inertiaDeg_under_fixedField_eq_relIndex, mul_eq_one]
  · rw [IsGalois.fixedField_le_iff_fixingSubgroup_le, IntermediateField.fixingSubgroup_fixedField]
    refine ⟨fun hH => Ideal.primesOver_under_eq_singleton_of_le_stabilizer (Q := Q)
      (C := 𝓞 (IntermediateField.fixedField H)) (H := H) hH, fun h σ hσ => ?_⟩
    have hmem : (⟨σ, hσ⟩ : H) • Q ∈
        (Q.under (𝓞 (IntermediateField.fixedField H))).primesOver (𝓞 L) :=
      ⟨inferInstance, ⟨(Ideal.under_smul (G := H) (𝓞 (IntermediateField.fixedField H)) Q
        ⟨σ, hσ⟩).symm⟩⟩
    rw [h] at hmem
    exact MulAction.mem_stabilizer_iff.mpr hmem

/-- **`T29`** (part b) — Marcus, Theorem 29 (p. 71).
For an intermediate field `F` with `Q_F = Q ∩ F`: `F ⊆ L^E` iff `e(Q_F|P) = 1`; `F ⊇ L^E` iff
`Q` is totally ramified over `Q_F` (`e(Q|Q_F) = [L : F]`); and `F ⊇ L^E` forces
`f(Q|Q_F) = 1`. -/
theorem T29.b [IsGalois K L] (P : Ideal (𝓞 K)) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver P] (F : IntermediateField K L) :
    (F ≤ IntermediateField.fixedField (Q.inertia (L ≃ₐ[K] L)) ↔
        (Q.under (𝓞 F)).ramificationIdx (𝓞 K) = 1) ∧
      (IntermediateField.fixedField (Q.inertia (L ≃ₐ[K] L)) ≤ F ↔
        Q.ramificationIdx (𝓞 F) = Module.finrank F L) ∧
      (IntermediateField.fixedField (Q.inertia (L ≃ₐ[K] L)) ≤ F → Q.inertiaDeg (𝓞 F) = 1) := by
  obtain ⟨H, rfl⟩ : ∃ H, IntermediateField.fixedField H = F :=
    ⟨F.fixingSubgroup, IsGalois.fixedField_fixingSubgroup F⟩
  let _ : IsScalarTower K (IntermediateField.fixedField H) L :=
    (IntermediateField.fixedField H).isScalarTower_mid'
  let _ : IsGalois (IntermediateField.fixedField H) L := IsGalois.of_fixed_field L H
  have he : Q.ramificationIdx (𝓞 (IntermediateField.fixedField H)) =
      Nat.card ((Q.inertia (L ≃ₐ[K] L) ⊓ H : Subgroup (L ≃ₐ[K] L))) := by
    rw [← Ideal.card_inertia_fixedField_eq_card_inf Q H,
      Ideal.card_inertia_eq_ramificationIdx (𝓞 (IntermediateField.fixedField H))
        (L ≃ₐ[IntermediateField.fixedField H] L) Q]
  have hiff : IntermediateField.fixedField (Q.inertia (L ≃ₐ[K] L)) ≤
      IntermediateField.fixedField H ↔ H ≤ Q.inertia (L ≃ₐ[K] L) := by
    rw [IsGalois.fixedField_le_iff_fixingSubgroup_le, IntermediateField.fixingSubgroup_fixedField]
  refine ⟨?_, ?_, ?_⟩
  · rw [IntermediateField.le_fixedField_iff_le_fixingSubgroup,
      IntermediateField.fixingSubgroup_fixedField, Ideal.ramificationIdx_under_fixedField_eq_one_iff]
  · rw [hiff, he, IntermediateField.finrank_fixedField_eq_card]
    refine ⟨fun hH => by rw [inf_eq_right.mpr hH], fun hc => ?_⟩
    exact inf_eq_right.mp (Subgroup.eq_of_le_of_card_ge inf_le_right hc.ge)
  · intro hEF
    have hH := hiff.mp hEF
    have hD : H ≤ MulAction.stabilizer (L ≃ₐ[K] L) Q := hH.trans (Ideal.inertia_le_stabilizer Q)
    have hcard := Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg
      (R := 𝓞 (IntermediateField.fixedField H)) (G := L ≃ₐ[IntermediateField.fixedField H] L) Q
    rw [Ideal.card_stabilizer_fixedField_eq_card_inf, inf_eq_right.mpr hD, he,
      inf_eq_right.mpr hH] at hcard
    exact (Nat.mul_eq_left Nat.card_pos.ne').mp hcard.symm

/-- **`T29.C`** (first part) — Marcus, Theorem 29, Corollary (p. 72).
If `D(Q|P)` is normal in `Gal(L/K)`, then `L^D` is the largest intermediate field in which `P`
splits completely (has `[F : K]` primes above it). -/
theorem T29.C.a [IsGalois K L] (P : Ideal (𝓞 K)) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver P] (hD : (MulAction.stabilizer (L ≃ₐ[K] L) Q).Normal) :
    IsGreatest {F : IntermediateField K L | (P.primesOver (𝓞 F)).ncard = Module.finrank K F}
      (IntermediateField.fixedField (MulAction.stabilizer (L ≃ₐ[K] L) Q)) := by
  obtain ⟨-, _⟩ := ne_bot_and_isMaximal P Q
  have key : ∀ F : IntermediateField K L, (P.primesOver (𝓞 F)).ncard = Module.finrank K F ↔
      F ≤ IntermediateField.fixedField (MulAction.stabilizer (L ≃ₐ[K] L) Q) := by
    intro F
    rw [Ideal.ncard_primesOver_eq_finrank_iff_forall_stabilizer_le,
      IntermediateField.le_fixedField_iff_le_fixingSubgroup]
    refine ⟨fun h => h Q ⟨inferInstance, inferInstance⟩, fun h Q' hQ' => ?_⟩
    have := hQ'.1
    have := hQ'.2
    rwa [stabilizer_eq_of_normal P Q Q' hD]
  exact ⟨(key _).mpr le_rfl, fun F hF => (key F).mp hF⟩

/-- **`T29.C`** (second part) — Marcus, Theorem 29, Corollary (p. 72).
If `E(Q|P)` is normal in `Gal(L/K)`, then `L^E` is the largest intermediate field in which `P`
is unramified (every prime above `P` has ramification index one). -/
theorem T29.C.b [IsGalois K L] (P : Ideal (𝓞 K)) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver P] (hE : (Q.inertia (L ≃ₐ[K] L)).Normal) :
    IsGreatest {F : IntermediateField K L | ∀ Q' : Ideal (𝓞 F), Q'.IsPrime → Q'.LiesOver P →
        Q'.ramificationIdx (𝓞 K) = 1}
      (IntermediateField.fixedField (Q.inertia (L ≃ₐ[K] L))) := by
  have key : ∀ F : IntermediateField K L, (∀ Q' : Ideal (𝓞 F), Q'.IsPrime → Q'.LiesOver P →
      Q'.ramificationIdx (𝓞 K) = 1) ↔
      F ≤ IntermediateField.fixedField (Q.inertia (L ≃ₐ[K] L)) := by
    intro F
    rw [← isUnramifiedIn_iff, Ideal.isUnramifiedIn_iff_forall_inertia_le,
      IntermediateField.le_fixedField_iff_le_fixingSubgroup]
    refine ⟨fun h => h Q ⟨inferInstance, inferInstance⟩, fun h Q' hQ' => ?_⟩
    have := hQ'.1
    have := hQ'.2
    rwa [inertia_eq_of_normal P Q Q' hE]
  exact ⟨(key _).mpr le_rfl, fun F hF => (key F).mp hF⟩

/-- **`T31`** (part a) — Marcus, Theorem 31 (p. 74).
For intermediate fields `K₁, K₂` of a finite Galois extension `M/K`, `P` is unramified in the
compositum `K₁K₂` iff it is unramified in `K₁` and in `K₂`. -/
theorem T31.a {M : Type*} [Field M] [NumberField M] [Algebra K M] [IsGalois K M]
    (P : Ideal (𝓞 K)) (K₁ K₂ : IntermediateField K M) :
    (∀ Q : Ideal (𝓞 ↥(K₁ ⊔ K₂)), Q.IsPrime → Q.LiesOver P → Q.ramificationIdx (𝓞 K) = 1) ↔
      (∀ Q : Ideal (𝓞 K₁), Q.IsPrime → Q.LiesOver P → Q.ramificationIdx (𝓞 K) = 1) ∧
      (∀ Q : Ideal (𝓞 K₂), Q.IsPrime → Q.LiesOver P → Q.ramificationIdx (𝓞 K) = 1) := by
  rw [← isUnramifiedIn_iff, ← isUnramifiedIn_iff, ← isUnramifiedIn_iff]
  exact Ideal.isUnramifiedIn_sup_iff P K₁ K₂

/-- **`T31`** (part b) — Marcus, Theorem 31 (p. 74).
For intermediate fields `K₁, K₂` of a finite Galois extension `M/K`, `P` splits completely in
`K₁K₂` iff it splits completely in `K₁` and in `K₂`. -/
theorem T31.b {M : Type*} [Field M] [NumberField M] [Algebra K M] [IsGalois K M]
    (P : Ideal (𝓞 K)) [P.IsPrime] (K₁ K₂ : IntermediateField K M) :
    (P.primesOver (𝓞 ↥(K₁ ⊔ K₂))).ncard = Module.finrank K ↥(K₁ ⊔ K₂) ↔
      (P.primesOver (𝓞 K₁)).ncard = Module.finrank K K₁ ∧
        (P.primesOver (𝓞 K₂)).ncard = Module.finrank K K₂ :=
  Ideal.ncard_primesOver_sup_eq_finrank_iff P K₁ K₂

/-- **`T31.C`** (unramified part) — Marcus, Theorem 31, Corollary (p. 75).
For an intermediate field `L'` of a finite Galois extension `M/K`, `P` is unramified in the
normal closure of `L'/K` iff it is unramified in `L'`. -/
theorem T31.C.a {M : Type*} [Field M] [NumberField M] [Algebra K M] [IsGalois K M]
    (P : Ideal (𝓞 K)) (L' : IntermediateField K M) :
    (∀ Q : Ideal (𝓞 (IntermediateField.normalClosure K L' M)), Q.IsPrime → Q.LiesOver P →
        Q.ramificationIdx (𝓞 K) = 1) ↔
      (∀ Q : Ideal (𝓞 L'), Q.IsPrime → Q.LiesOver P → Q.ramificationIdx (𝓞 K) = 1) := by
  rw [← isUnramifiedIn_iff, ← isUnramifiedIn_iff]
  exact Ideal.isUnramifiedIn_normalClosure_iff P L'

/-- **`T31.C`** (splitting part) — Marcus, Theorem 31, Corollary (p. 75).
For an intermediate field `L'` of a finite Galois extension `M/K`, `P` splits completely in the
normal closure of `L'/K` iff it splits completely in `L'`. -/
theorem T31.C.b {M : Type*} [Field M] [NumberField M] [Algebra K M] [IsGalois K M]
    (P : Ideal (𝓞 K)) [P.IsPrime] (L' : IntermediateField K M) :
    (P.primesOver (𝓞 (IntermediateField.normalClosure K L' M))).ncard = Module.finrank K (IntermediateField.normalClosure K L' M) ↔
      (P.primesOver (𝓞 L')).ncard = Module.finrank K L' :=
  Ideal.ncard_primesOver_normalClosure_eq_finrank_iff P L'

/-- **`T33`** (part a) — Marcus, Theorem 33 (p. 77).
For `M/K` Galois, `H ≤ Gal(M/K)` with fixed field `L = M^H`, and `U | P` in `M`, the primes of
`L` above `P` correspond bijectively to the orbits of `D(U|P)` on `G/H`, the orbit of `σ⁻¹H`
going to `σU ∩ L`. -/
theorem T33.a {M : Type*} [Field M] [NumberField M] [Algebra K M] [IsGalois K M]
    (P : Ideal (𝓞 K)) (U : Ideal (𝓞 M)) [U.IsMaximal] [U.LiesOver P]
    (H : Subgroup (M ≃ₐ[K] M)) :
    ∃ e : MulAction.orbitRel.Quotient (MulAction.stabilizer (M ≃ₐ[K] M) U)
        ((M ≃ₐ[K] M) ⧸ H) ≃ P.primesOver (𝓞 (IntermediateField.fixedField H)),
      ∀ σ : M ≃ₐ[K] M, (e (Quotient.mk'' ((σ⁻¹ : M ≃ₐ[K] M) : (M ≃ₐ[K] M) ⧸ H)) : Ideal _) =
        (σ • U).under (𝓞 (IntermediateField.fixedField H)) := by
  refine ⟨Ideal.orbitQuotientEquivPrimesOver P U H (𝓞 (IntermediateField.fixedField H)),
    fun σ => ?_⟩
  rw [Ideal.orbitQuotientEquivPrimesOver_mk, Ideal.coe_primesOverOfCoset_mk, inv_inv]

/-- **`T33`** (part b) — Marcus, Theorem 33 (p. 77).
With `Q = σU ∩ L`, the `D(U|P)`-orbit of `σ⁻¹H` in `G/H` has `m = e(Q|P) f(Q|P)` elements, and
it splits into `E(U|P)`-orbits each of size `e(Q|P)` (hence `f(Q|P) = m / e(Q|P)` of them). -/
theorem T33.b {M : Type*} [Field M] [NumberField M] [Algebra K M] [IsGalois K M]
    (P : Ideal (𝓞 K)) (U : Ideal (𝓞 M)) [U.IsMaximal] [U.LiesOver P]
    (H : Subgroup (M ≃ₐ[K] M)) (σ : M ≃ₐ[K] M) :
    Nat.card (MulAction.orbit (MulAction.stabilizer (M ≃ₐ[K] M) U)
        ((σ⁻¹ : M ≃ₐ[K] M) : (M ≃ₐ[K] M) ⧸ H)) =
        ((σ • U).under (𝓞 (IntermediateField.fixedField H))).ramificationIdx (𝓞 K) *
          ((σ • U).under (𝓞 (IntermediateField.fixedField H))).inertiaDeg (𝓞 K) ∧
      ∀ y ∈ MulAction.orbit (MulAction.stabilizer (M ≃ₐ[K] M) U)
          ((σ⁻¹ : M ≃ₐ[K] M) : (M ≃ₐ[K] M) ⧸ H),
        Nat.card (MulAction.orbit (U.inertia (M ≃ₐ[K] M)) y) =
          ((σ • U).under (𝓞 (IntermediateField.fixedField H))).ramificationIdx (𝓞 K) := by
  have := isSeparable_residue (K := K) U
  have hcoset (τ : M ≃ₐ[K] M) : (Ideal.primesOverOfCoset P U H
      (𝓞 (IntermediateField.fixedField H)) (τ : (M ≃ₐ[K] M) ⧸ H) : Ideal _) =
      (τ⁻¹ • U).under (𝓞 (IntermediateField.fixedField H)) :=
    Ideal.coe_primesOverOfCoset_mk P U H _ τ
  refine ⟨?_, fun y hy => ?_⟩
  · rw [Ideal.card_orbit_stabilizer_coset P U H (𝓞 (IntermediateField.fixedField H)), hcoset,
      inv_inv]
  · have hy' := (Ideal.primesOverOfCoset_eq_iff P U H (𝓞 (IntermediateField.fixedField H))
      y _).mpr hy
    induction y using QuotientGroup.induction_on with | H τ => ?_
    rw [Subgroup.card_orbit_quotientGroup_mk, ← inv_inv σ, ← hcoset σ⁻¹, ← hy', hcoset,
      Ideal.ramificationIdx_under_smul_eq_relIndex_inertia (A := 𝓞 K) U H
        (𝓞 (IntermediateField.fixedField H)) τ⁻¹]

open scoped Classical in
/-- **`T33`** (part c) — Marcus, Theorem 33 (p. 77).
If `U | P` is unramified and `φ` is its Frobenius automorphism (`φ(α) ≡ α ^ N(P) mod U`), the
cycle lengths of `φ` acting on `G/H` (fixed points included, with multiplicity) are the residue
degrees `f(Q|P)` of the primes `Q` of `M^H` above `P`. -/
theorem T33.c {M : Type*} [Field M] [NumberField M] [Algebra K M] [IsGalois K M]
    (P : Ideal (𝓞 K)) [P.IsMaximal] (U : Ideal (𝓞 M)) [U.IsMaximal] [U.LiesOver P]
    (he : U.ramificationIdx (𝓞 K) = 1) (H : Subgroup (M ≃ₐ[K] M)) (φ : M ≃ₐ[K] M)
    (hφ : ∀ α : 𝓞 M, φ • α - α ^ Ideal.absNorm P ∈ U) :
    (MulAction.toPerm φ : Equiv.Perm ((M ≃ₐ[K] M) ⧸ H)).fullCycleType =
      (Finset.univ : Finset (P.primesOver (𝓞 (IntermediateField.fixedField H)))).val.map
        (fun Q => Q.1.inertiaDeg (𝓞 K)) := by
  have : Algebra.IsUnramifiedAt (𝓞 K) U := (Ideal.ramificationIdx_eq_one_iff).mp he
  exact Ideal.fullCycleType_toPerm_quotient_eq_map_inertiaDeg P U H
    ((isArithFrobAt_iff P U φ).mpr hφ)

end Marcus
