import Mathlib
import TauCeti.NumberTheory.NumberField.AutomorphismAction

/-!
# Marcus, Chapter 4 — decomposition and inertia groups and fields, abelian extensions

Correspondence theorems for Marcus's Chapter 4 definitions `C4.D1`, `C4.D2`, `C4.D3` and
`C4.D7`. The decomposition group is Mathlib's `MulAction.stabilizer` for the pointwise action of
`Gal(L/K)` on ideals of `𝓞 L`, the inertia group is `Ideal.inertia`, and the decomposition and
inertia fields are the fixed fields of these subgroups.

The helper `Marcus.Aux.ch4.isGaloisGroup_extendScalars` is shared with
`Marcus.Ch4.DecompositionInertia`.
-/

open NumberField
open scoped Pointwise

namespace Marcus.Aux.ch4

/-- A Galois-group structure on `E / L` descends to the same field viewed as an intermediate field
over a smaller intermediate field `F ≤ E` (`IntermediateField.extendScalars`). -/
theorem isGaloisGroup_extendScalars {K L : Type*} [Field K] [Field L] [Algebra K L]
    {H : Type*} [Group H] [MulSemiringAction H L] {F E : IntermediateField K L} (h : F ≤ E)
    [hE : IsGaloisGroup H E L] : IsGaloisGroup H (IntermediateField.extendScalars h) L where
  faithful := hE.faithful
  commutes := ⟨fun g a x => hE.commutes.smul_comm g (⟨a.1, a.2⟩ : E) x⟩
  isInvariant := ⟨fun b hb => by
    obtain ⟨a, ha⟩ := hE.isInvariant.isInvariant b hb
    exact ⟨⟨a.1, a.2⟩, ha⟩⟩

end Marcus.Aux.ch4

namespace Marcus

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

omit [NumberField K] [NumberField L] in
/-- **`C4.D1`** — Marcus, Chapter 4, definition of the decomposition group `D(Q|P)` (p. 69).
An automorphism `σ` of `L/K` lies in the stabilizer of the prime `Q` of `𝓞 L` (Mathlib's
decomposition group) exactly when the image `σ(Q)` of `Q` under `σ` equals `Q`. -/
theorem C4.D1 (Q : Ideal (𝓞 L)) (σ : L ≃ₐ[K] L) :
    σ ∈ MulAction.stabilizer (L ≃ₐ[K] L) Q ↔
      {x : 𝓞 L | ∃ y ∈ Q, algebraMap (𝓞 L) L x = σ (algebraMap (𝓞 L) L y)} =
        (Q : Set (𝓞 L)) := by
  have hinj := FaithfulSMul.algebraMap_injective (𝓞 L) L
  have h : {x : 𝓞 L | ∃ y ∈ Q, algebraMap (𝓞 L) L x = σ (algebraMap (𝓞 L) L y)} =
      ((σ • Q : Ideal (𝓞 L)) : Set (𝓞 L)) := by
    ext x
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    constructor
    · rintro ⟨y, hy, hxy⟩
      have hyx : σ⁻¹ • x = y := hinj (by
        rw [algebraMap_smul_eq_apply, hxy, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply])
      rwa [hyx]
    · intro hx
      refine ⟨σ⁻¹ • x, hx, ?_⟩
      rw [algebraMap_smul_eq_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
  rw [MulAction.mem_stabilizer_iff, h, SetLike.coe_set_eq]

omit [NumberField K] [NumberField L] in
/-- **`C4.D2`** — Marcus, Chapter 4, definition of the inertia group `E(Q|P)` (p. 69).
Mathlib's inertia group consists of the `σ ∈ Gal(L/K)` with `σ(α) ≡ α (mod Q)` for every
`α ∈ 𝓞 L`; it lies in the decomposition group, and inside it is the kernel of the reduction map
`D(Q|P) → Gal((𝓞 L ⧸ Q)/(𝓞 K ⧸ P))`. -/
theorem C4.D2 (P : Ideal (𝓞 K)) (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver P] :
    (∀ σ : L ≃ₐ[K] L, σ ∈ Q.inertia (L ≃ₐ[K] L) ↔
        ∀ α : 𝓞 L, Ideal.Quotient.mk Q (σ • α) = Ideal.Quotient.mk Q α) ∧
      Q.inertia (L ≃ₐ[K] L) ≤ MulAction.stabilizer (L ≃ₐ[K] L) Q ∧
      (Ideal.Quotient.stabilizerHom Q P (L ≃ₐ[K] L)).ker =
        (Q.inertia (L ≃ₐ[K] L)).subgroupOf (MulAction.stabilizer (L ≃ₐ[K] L) Q) := by
  refine ⟨fun σ => ?_, Ideal.inertia_le_stabilizer Q, ?_⟩
  · simp only [Ideal.mem_inertia, Ideal.Quotient.eq]
  · rw [Ideal.Quotient.ker_stabilizerHom, AddSubgroup.subgroupOf_inertia]

omit [NumberField K] [NumberField L] in
/-- **`C4.D3`** — Marcus, Chapter 4, decomposition field `L^D` and inertia field `L^E` (p. 69).
For `L/K` Galois and `Q | P`, the fixed fields `L^D ⊆ L^E` of `D(Q|P)` and `E(Q|P)` satisfy
Mathlib's `IsDecompositionField` and `IsInertiaField` (the latter for `L^E` over `L^D`), and the
contractions `Q_D = Q ∩ L^D`, `Q_E = Q ∩ L^E` form a chain of primes `P ⊆ Q_D ⊆ Q_E ⊆ Q`. -/
theorem C4.D3 [IsGalois K L] (P : Ideal (𝓞 K)) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver P] :
    let LD := IntermediateField.fixedField (MulAction.stabilizer (L ≃ₐ[K] L) Q)
    let LE : IntermediateField LD L := IntermediateField.extendScalars
      (IntermediateField.fixedField_antitone (Ideal.inertia_le_stabilizer Q) :
        LD ≤ IntermediateField.fixedField (Q.inertia (L ≃ₐ[K] L)))
    LD ≤ IntermediateField.fixedField (Q.inertia (L ≃ₐ[K] L)) ∧
      IsDecompositionField K L Q LD ∧ IsInertiaField K L Q LE ∧
      (Q.under (𝓞 LD)).IsPrime ∧ (Q.under (𝓞 LD)).LiesOver P ∧
      (Q.under (𝓞 LE)).IsPrime ∧ (Q.under (𝓞 LE)).LiesOver (Q.under (𝓞 LD)) ∧
      Q.LiesOver (Q.under (𝓞 LE)) := by
  intro LD LE
  have hle : LD ≤ IntermediateField.fixedField (Q.inertia (L ≃ₐ[K] L)) :=
    IntermediateField.fixedField_antitone (Ideal.inertia_le_stabilizer Q)
  have hD : IsDecompositionField K L Q LD :=
    inferInstanceAs (IsDecompositionField K L Q
      (FixedPoints.intermediateField (MulAction.stabilizer (L ≃ₐ[K] L) Q)))
  have : IsGaloisGroup (Q.inertia (L ≃ₐ[K] L))
      (IntermediateField.fixedField (Q.inertia (L ≃ₐ[K] L))) L :=
    inferInstanceAs (IsGaloisGroup (Q.inertia (L ≃ₐ[K] L))
      (FixedPoints.intermediateField (Q.inertia (L ≃ₐ[K] L)) : IntermediateField K L) L)
  have : IsGaloisGroup (Q.inertia (L ≃ₐ[K] L)) LE L :=
    Marcus.Aux.ch4.isGaloisGroup_extendScalars hle
  refine ⟨hle, hD, inferInstance, inferInstance, ?_, inferInstance, ?_, inferInstance⟩
  · exact Ideal.LiesOver.tower_bot Q (Q.under (𝓞 LD)) P
  · exact Ideal.LiesOver.tower_bot Q (Q.under (𝓞 LE)) (Q.under (𝓞 LD))

omit [NumberField L] in
/-- **`C4.D7`** — Marcus, Chapter 4, abelian extension (p. 75).
Mathlib's `IsAbelianGalois K L` holds exactly when `L/K` is normal with abelian Galois group. -/
theorem C4.D7 : IsAbelianGalois K L ↔ Normal K L ∧ IsMulCommutative (L ≃ₐ[K] L) := by
  refine ⟨fun h => ⟨inferInstance, inferInstance⟩, fun ⟨hn, hc⟩ => ?_⟩
  have : IsGalois K L := isGalois_iff.mpr ⟨inferInstance, hn⟩
  exact { }

end Marcus
