import Mathlib
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.NumberField.Frobenius.CycleType

/-!
# Marcus, Chapter 4 — the Frobenius automorphism

Definition 4.D4 (Frobenius automorphism and Artin symbol), Theorem 32 (existence, uniqueness,
order and conjugation of the Frobenius) and Exercise 4.6 (cycle type of the Frobenius on the
roots of a polynomial).

Throughout, `σ • α` for `σ : L ≃ₐ[K] L` and `α : 𝓞 L` is `σ` applied to `α`
(`NumberField.algebraMap_smul_eq_apply`), and `σ • Q` is the image ideal `σ(Q)`. Marcus's
`‖P‖ = |R/P|` is `Ideal.absNorm P`.
-/

open NumberField Polynomial
open scoped Pointwise

namespace Marcus

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

namespace Aux.ch4

omit [NumberField L] in
/-- Mathlib's arithmetic Frobenius condition at `Q` is Marcus's congruence
`φ(α) ≡ α ^ ‖P‖ (mod Q)` for all `α ∈ 𝓞 L`, where `P` is the prime below `Q`. -/
theorem isArithFrobAt_iff (P : Ideal (𝓞 K)) (Q : Ideal (𝓞 L)) [Q.LiesOver P]
    (φ : L ≃ₐ[K] L) :
    IsArithFrobAt (𝓞 K) φ Q ↔ ∀ α : 𝓞 L, φ • α - α ^ Ideal.absNorm P ∈ Q := by
  have h : Ideal.absNorm P = Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) := by
    rw [Ideal.absNorm_eq_natCard, ← Ideal.LiesOver.over (P := Q) (p := P)]
  rw [h]
  rfl

/-- Over the base `ℤ`, the arithmetic Frobenius condition at a prime above `p` is the congruence
`φ(α) ≡ α ^ p (mod U)`. -/
theorem isArithFrobAt_int_iff {M : Type*} [Field M] [NumberField M] (p : ℕ)
    (U : Ideal (𝓞 M)) [U.LiesOver (Ideal.span {(p : ℤ)})] (φ : M ≃ₐ[ℚ] M) :
    IsArithFrobAt ℤ φ U ↔ ∀ α : 𝓞 M, φ • α - α ^ p ∈ U := by
  have h : p = Nat.card (ℤ ⧸ U.under ℤ) := by
    rw [← Ideal.LiesOver.over (P := U) (p := Ideal.span {(p : ℤ)}), Int.card_ideal_quot]
  rw [h]
  rfl

end Aux.ch4

/-- **`C4.D4`** — Marcus, Definition 4.D4 (p. 75), Frobenius automorphism.
If `L/K` is Galois and the inertia group of a nonzero prime `Q` over `P` is trivial, exactly one
`φ ∈ Gal(L/K)` satisfies `φ(α) ≡ α ^ ‖P‖ (mod Q)` for all `α ∈ 𝓞 L`, and this `φ` lies in the
decomposition group of `Q`. -/
theorem C4.D4.a [IsGalois K L] (P : Ideal (𝓞 K)) (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver P]
    (hQ : Q ≠ ⊥) (hE : Q.inertia (L ≃ₐ[K] L) = ⊥) :
    ∃! φ : L ≃ₐ[K] L, φ ∈ MulAction.stabilizer (L ≃ₐ[K] L) Q ∧
      ∀ α : 𝓞 L, φ • α - α ^ Ideal.absNorm P ∈ Q := by
  have : Algebra.IsUnramifiedAt (𝓞 K) Q := (Ideal.isUnramifiedAt_iff_inertia_eq_bot Q).mpr hE
  obtain ⟨φ, hφ⟩ := NumberField.exists_isArithFrobAt K Q hQ
  refine ⟨φ, ⟨hφ.mem_stabilizer, (Aux.ch4.isArithFrobAt_iff P Q φ).mp hφ⟩, ?_⟩
  rintro ψ ⟨-, hψ⟩
  exact NumberField.isArithFrobAt_eq_of_isUnramifiedAt
    ((Aux.ch4.isArithFrobAt_iff P Q ψ).mpr hψ) hφ

/-- **`C4.D4`** — Marcus, Definition 4.D4 (p. 75), Artin symbol.
If `L/K` is Galois with commutative Galois group and the nonzero prime `P` has trivial inertia
groups at all primes above it, then a single `φ ∈ Gal(L/K)` is the Frobenius automorphism at
every prime above `P`: the Frobenius depends only on `P`. -/
theorem C4.D4.b [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)] (P : Ideal (𝓞 K))
    [P.IsMaximal] (hP : P ≠ ⊥)
    (hE : ∀ Q ∈ P.primesOver (𝓞 L), Q.inertia (L ≃ₐ[K] L) = ⊥) :
    ∃! φ : L ≃ₐ[K] L, ∀ Q ∈ P.primesOver (𝓞 L), ∀ α : 𝓞 L, φ • α - α ^ Ideal.absNorm P ∈ Q := by
  obtain ⟨⟨Q₀, hQ₀p, hQ₀o⟩⟩ := P.nonempty_primesOver (S := 𝓞 L)
  have hQ₀ : Q₀ ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hP Q₀
  have : Algebra.IsUnramifiedAt (𝓞 K) Q₀ :=
    (Ideal.isUnramifiedAt_iff_inertia_eq_bot Q₀).mpr (hE Q₀ ⟨hQ₀p, hQ₀o⟩)
  obtain ⟨φ, hφ⟩ := NumberField.exists_isArithFrobAt K Q₀ hQ₀
  refine ⟨φ, fun Q hQ => ?_, fun ψ hψ => ?_⟩
  · -- every prime above `P` is a translate `τ • Q₀`, whose Frobenius is `τ φ τ⁻¹ = φ`
    have : Q.IsPrime := hQ.1
    have : Q.LiesOver P := hQ.2
    obtain ⟨τ, rfl⟩ := Ideal.exists_smul_eq_of_isGaloisGroup P Q₀ Q (L ≃ₐ[K] L)
    have hconj : τ * φ * τ⁻¹ = φ := by
      rw [(IsMulCommutative.is_comm (M := L ≃ₐ[K] L)).comm τ φ, mul_assoc, mul_inv_cancel,
        mul_one]
    have h := hφ.conj τ
    rw [hconj] at h
    exact (Aux.ch4.isArithFrobAt_iff P (τ • Q₀) φ).mp h
  · exact NumberField.isArithFrobAt_eq_of_isUnramifiedAt
      ((Aux.ch4.isArithFrobAt_iff P Q₀ ψ).mpr (hψ Q₀ ⟨hQ₀p, hQ₀o⟩)) hφ

/-- **`T32`** — Marcus, Theorem 32 (p. 76), existence and uniqueness.
For `L/K` Galois and a nonzero prime `Q` over `P` with `e(Q|P) = 1`, there is exactly one
`φ ∈ Gal(L/K)` with `φ(α) ≡ α ^ ‖P‖ (mod Q)` for all `α ∈ 𝓞 L`. -/
theorem T32.a [IsGalois K L] (P : Ideal (𝓞 K)) (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver P]
    (hQ : Q ≠ ⊥) (he : Q.ramificationIdx (𝓞 K) = 1) :
    ∃! φ : L ≃ₐ[K] L, ∀ α : 𝓞 L, φ • α - α ^ Ideal.absNorm P ∈ Q := by
  have : Algebra.IsUnramifiedAt (𝓞 K) Q := (Ideal.ramificationIdx_eq_one_iff).mp he
  obtain ⟨φ, hφ⟩ := NumberField.exists_isArithFrobAt K Q hQ
  refine ⟨φ, (Aux.ch4.isArithFrobAt_iff P Q φ).mp hφ, fun ψ hψ => ?_⟩
  exact NumberField.isArithFrobAt_eq_of_isUnramifiedAt
    ((Aux.ch4.isArithFrobAt_iff P Q ψ).mpr hψ) hφ

/-- **`T32`** — Marcus, Theorem 32 (p. 76), generation and order.
For `L/K` Galois and `Q` over `P` with `e(Q|P) = 1`, the Frobenius `φ` of `Q` generates the
decomposition group of `Q` and has order `f(Q|P)`. -/
theorem T32.b [IsGalois K L] (P : Ideal (𝓞 K)) (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver P]
    (he : Q.ramificationIdx (𝓞 K) = 1) (φ : L ≃ₐ[K] L)
    (hφ : ∀ α : 𝓞 L, φ • α - α ^ Ideal.absNorm P ∈ Q) :
    Subgroup.zpowers φ = MulAction.stabilizer (L ≃ₐ[K] L) Q ∧
      orderOf φ = Q.inertiaDeg (𝓞 K) := by
  have : Algebra.IsUnramifiedAt (𝓞 K) Q := (Ideal.ramificationIdx_eq_one_iff).mp he
  have hφ' := (Aux.ch4.isArithFrobAt_iff P Q φ).mpr hφ
  exact ⟨Ideal.zpowers_eq_stabilizer_of_isArithFrobAt Q hφ',
    Ideal.orderOf_eq_inertiaDeg_of_isArithFrobAt Q hφ'⟩

/-- **`T32`** — Marcus, Theorem 32 (p. 76), conjugation.
For `L/K` Galois, `Q` over `P` with `e(Q|P) = 1` and Frobenius `φ`, and any `σ ∈ Gal(L/K)`, an
automorphism `ψ` satisfies `ψ(α) ≡ α ^ ‖P‖ (mod σ(Q))` for all `α` iff `ψ = σ φ σ⁻¹`; that is,
`φ(σQ|P) = σ φ(Q|P) σ⁻¹`. -/
theorem T32.c [IsGalois K L] (P : Ideal (𝓞 K)) (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver P]
    (he : Q.ramificationIdx (𝓞 K) = 1) (φ : L ≃ₐ[K] L)
    (hφ : ∀ α : 𝓞 L, φ • α - α ^ Ideal.absNorm P ∈ Q) (σ ψ : L ≃ₐ[K] L) :
    (∀ α : 𝓞 L, ψ • α - α ^ Ideal.absNorm P ∈ σ • Q) ↔ ψ = σ * φ * σ⁻¹ := by
  have : Algebra.IsUnramifiedAt (𝓞 K) Q := (Ideal.ramificationIdx_eq_one_iff).mp he
  have hφ' := (Aux.ch4.isArithFrobAt_iff P Q φ).mpr hφ
  rw [← Aux.ch4.isArithFrobAt_iff P (σ • Q) ψ]
  exact Ideal.isArithFrobAt_pointwise_smul_iff_eq_conj Q hφ' σ ψ

open scoped Classical in
/-- **`X27`** — Marcus, Exercise 4.6 (p. 81).
Let `f ∈ ℤ[x]` be monic with `p ∤ disc f`, and let `M` be a Galois number field containing all
roots of `f` (for instance its splitting field), with a prime `U` above `p`. A Frobenius
`φ ∈ Gal(M/ℚ)` at `U` exists, and for every such `φ` the cycle lengths (fixed points included) of
`φ` acting on the roots of `f` are the degrees of the irreducible factors of `f mod p`. -/
theorem X27 (f : ℤ[X]) (hf : f.Monic) (p : ℕ) [Fact p.Prime] (hp : ¬ (p : ℤ) ∣ f.discr)
    (M : Type*) [Field M] [NumberField M] [IsGalois ℚ M]
    [Fact (((f.map (Int.castRingHom ℚ)).map (algebraMap ℚ M)).Splits)]
    (U : Ideal (𝓞 M)) [U.IsPrime] [U.LiesOver (Ideal.span {(p : ℤ)})] :
    (∃ φ : M ≃ₐ[ℚ] M, ∀ α : 𝓞 M, φ • α - α ^ p ∈ U) ∧
      ∀ φ : M ≃ₐ[ℚ] M, (∀ α : 𝓞 M, φ • α - α ^ p ∈ U) →
        (Gal.galActionHom (f.map (Int.castRingHom ℚ)) M
          (Gal.restrict (f.map (Int.castRingHom ℚ)) M φ)).fullCycleType = f.factorDegrees p := by
  have hsq : Squarefree (f.map (Int.castRingHom (ZMod p))) :=
    ((hf.separable_map_zmod_iff_not_dvd_discr p).mpr hp).squarefree
  refine ⟨?_, fun φ hφ => ?_⟩
  · obtain ⟨φ, hφ⟩ := NumberField.exists_isArithFrobAt_int_of_liesOver (K := M) (p := p) U
    exact ⟨φ, (Aux.ch4.isArithFrobAt_int_iff p U φ).mp hφ⟩
  · exact TauCeti.NumberField.fullCycleType_galActionHom_restrict_eq_factorDegrees hf hsq U
      ((Aux.ch4.isArithFrobAt_int_iff p U φ).mpr hφ)

end Marcus
