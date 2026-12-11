/-
Marcus, *Number Fields*, Chapter 2: discriminants of `n`-tuples and of number rings
(Theorems 6, 7, 8, 11 and the corollary to Theorem 6).

Representation. Marcus defines `disc(α₁, …, αₙ)` as the square of the determinant
`|σᵢ(αⱼ)|` built from the `n` embeddings `σᵢ : K → ℂ`. Mathlib's `Algebra.discr ℚ α` is the
determinant of the trace matrix `[T(αᵢαⱼ)]`. Theorem 6 (`Marcus.T6`) is exactly the identity
between the two, so it is stated with Marcus's embedding determinant on one side; the later
theorems use `Algebra.discr ℚ` as `disc`, and `NumberField.discr K` as `disc(R)`.
-/
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.RingTheory.Adjoin.PowerBasis

open Module NumberField Polynomial

namespace Marcus

namespace Aux.ch2b

/-- Marcus's embedding determinant squared is the image of `Algebra.discr ℚ`. -/
theorem algebraMap_discr_eq_det_sq {K : Type*} [Field K] [NumberField K] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (α : ι → K) (σ : ι ≃ (K →+* ℂ)) :
    algebraMap ℚ ℂ (Algebra.discr ℚ α) = (Matrix.of fun i j => σ i (α j)).det ^ 2 := by
  let e : ι ≃ (K →ₐ[ℚ] ℂ) := σ.trans (RingHom.equivRatAlgHom K ℂ)
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ α e
  have h2 : Algebra.embeddingsMatrixReindex ℚ ℂ α e =
      (Matrix.of fun i j => σ i (α j)).transpose := by
    ext i j
    simp [Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix, e]
  rw [h2, Matrix.det_transpose] at h
  exact h

/-- The discriminant over `ℚ` of the image in `K` of a `ℤ`-basis of `𝓞 K` is `disc(K)`. -/
theorem discr_coe_basis {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Basis ι ℤ (𝓞 K)) :
    Algebra.discr ℚ (fun i => ((b i : 𝓞 K) : K)) = NumberField.discr K := by
  rw [← NumberField.discr_eq_discr K b, ← eq_intCast (algebraMap ℤ ℚ),
    ← Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) K]
  congr 1
  ext i
  simp

/-- The entries of the adjugate of a matrix with integral entries are integral. -/
theorem isIntegral_adjugate_apply {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n A}
    (h : ∀ i j, IsIntegral R (M i j)) (i j : n) : IsIntegral R (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  refine IsIntegral.det fun k l => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact isIntegral_one
    · exact isIntegral_zero
  · exact h k l

end Aux.ch2b

open Aux.ch2b

/-- **`T6`** — Marcus, Theorem 6 (p. 18).
For a number field `K` of degree `n`, elements `α₁, …, αₙ ∈ K` and any enumeration `σ₁, …, σₙ`
of the embeddings `K → ℂ`, the square of `det[σᵢ(αⱼ)]` (Marcus's `disc(α₁, …, αₙ)`) equals the
determinant of the trace matrix `[T(αᵢαⱼ)]`. -/
theorem T6 {K : Type*} [Field K] [NumberField K] (α : Fin (finrank ℚ K) → K)
    (σ : Fin (finrank ℚ K) ≃ (K →+* ℂ)) :
    (Matrix.of fun i j => σ i (α j)).det ^ 2 =
      ((Matrix.of fun i j => Algebra.trace ℚ K (α i * α j)).det : ℂ) := by
  rw [← algebraMap_discr_eq_det_sq α σ, Algebra.discr_def, eq_ratCast]
  congr 2

/-- **`T6.C`** — Marcus, Corollary to Theorem 6 (p. 18).
Marcus's `disc(α₁, …, αₙ) = det[σᵢ(αⱼ)]²` is a rational number, and it is a rational integer
when every `αᵢ` is an algebraic integer. -/
theorem T6.C {K : Type*} [Field K] [NumberField K] (α : Fin (finrank ℚ K) → K)
    (σ : Fin (finrank ℚ K) ≃ (K →+* ℂ)) :
    (∃ q : ℚ, (Matrix.of fun i j => σ i (α j)).det ^ 2 = (q : ℂ)) ∧
      ((∀ i, IsIntegral ℤ (α i)) →
        ∃ z : ℤ, (Matrix.of fun i j => σ i (α j)).det ^ 2 = (z : ℂ)) := by
  refine ⟨⟨Algebra.discr ℚ α, ?_⟩, fun h => ?_⟩
  · rw [← algebraMap_discr_eq_det_sq α σ, eq_ratCast]
  · obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.discr_isIntegral ℚ h)
    refine ⟨z, ?_⟩
    rw [← algebraMap_discr_eq_det_sq α σ, ← hz, eq_ratCast, eq_intCast, Rat.cast_intCast]

/-- **`T7`** — Marcus, Theorem 7 (p. 18).
For `α₁, …, αₙ` in a number field of degree `n`: `disc(α₁, …, αₙ) = 0` iff the `αᵢ` are linearly
dependent over `ℚ`; equivalently, they form a `ℚ`-basis of `K` iff `disc(α₁, …, αₙ) ≠ 0`. -/
theorem T7 {K : Type*} [Field K] [NumberField K] (α : Fin (finrank ℚ K) → K) :
    (Algebra.discr ℚ α = 0 ↔ ¬LinearIndependent ℚ α) ∧
      ((LinearIndependent ℚ α ∧ Submodule.span ℚ (Set.range α) = ⊤) ↔
        Algebra.discr ℚ α ≠ 0) := by
  have : Nonempty (Fin (finrank ℚ K)) := ⟨⟨0, Module.finrank_pos⟩⟩
  have key : LinearIndependent ℚ α → Algebra.discr ℚ α ≠ 0 := fun hli => by
    have hb := Algebra.discr_not_zero_of_basis ℚ
      (basisOfLinearIndependentOfCardEqFinrank hli (Fintype.card_fin _))
    rwa [coe_basisOfLinearIndependentOfCardEqFinrank] at hb
  have h1 : Algebra.discr ℚ α = 0 ↔ ¬LinearIndependent ℚ α :=
    ⟨fun h hli => key hli h, Algebra.discr_zero_of_not_linearIndependent ℚ⟩
  refine ⟨h1, ⟨fun h => key h.1, fun h => ?_⟩⟩
  have hli : LinearIndependent ℚ α := by
    by_contra hli
    exact h (h1.mpr hli)
  refine ⟨hli, ?_⟩
  have := (basisOfLinearIndependentOfCardEqFinrank hli (Fintype.card_fin _)).span_eq
  rwa [coe_basisOfLinearIndependentOfCardEqFinrank] at this

namespace Aux.ch2b

/-- The power basis `1, α, …, α^(n-1)` of `K = ℚ[α]`, indexed by `Fin (finrank ℚ K)`. -/
noncomputable def powerBasisOfAdjoin {K : Type*} [Field K] [NumberField K] {α : K}
    (hα : Algebra.adjoin ℚ {α} = ⊤) : PowerBasis ℚ K where
  gen := α
  dim := finrank ℚ K
  basis := (PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral (R := ℚ) α) hα).basis.reindex
    (finCongr (PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral (R := ℚ) α) hα).finrank.symm)
  basis_eq_pow i := by
    rw [Basis.reindex_apply, PowerBasis.basis_eq_pow, PowerBasis.ofAdjoinEqTop_gen]
    rfl

theorem powerBasisOfAdjoin_gen {K : Type*} [Field K] [NumberField K] {α : K}
    (hα : Algebra.adjoin ℚ {α} = ⊤) : (powerBasisOfAdjoin hα).gen = α := rfl

/-- For `K = ℚ[α]`, the embeddings `K → ℂ` (as `ℚ`-algebra maps) correspond bijectively to the
roots in `ℂ` of the minimal polynomial of `α`, via `σ ↦ σ α`. -/
theorem exists_rootSet_equiv_algHom {K : Type*} [Field K] [NumberField K] {α : K}
    (hα : Algebra.adjoin ℚ {α} = ⊤) :
    ∃ e : (minpoly ℚ α).rootSet ℂ ≃ (K →ₐ[ℚ] ℂ), ∀ y, e y α = y := by
  let pb := powerBasisOfAdjoin hα
  let f : (minpoly ℚ α).rootSet ℂ ≃ { y : ℂ // y ∈ (minpoly ℚ pb.gen).aroots ℂ } :=
    Equiv.subtypeEquivRight fun y => by
      rw [Polynomial.mem_rootSet', Polynomial.mem_aroots']
      rfl
  refine ⟨f.trans pb.liftEquiv'.symm, fun y => ?_⟩
  have h := congrArg Subtype.val (pb.liftEquiv'.apply_symm_apply (f y))
  rw [PowerBasis.liftEquiv'_apply_coe] at h
  exact h

/-- The discriminant of `1, α, …, α^(n-1)` is that of the power basis of `ℚ[α]`. -/
theorem discr_pow_eq_discr_powerBasis {K : Type*} [Field K] [NumberField K] {α : K}
    (hα : Algebra.adjoin ℚ {α} = ⊤) :
    Algebra.discr ℚ (fun i : Fin (finrank ℚ K) => α ^ (i : ℕ)) =
      Algebra.discr ℚ (powerBasisOfAdjoin hα).basis := by
  show Algebra.discr ℚ (fun i : Fin (powerBasisOfAdjoin hα).dim => α ^ (i : ℕ)) = _
  congr 1
  funext i
  exact ((powerBasisOfAdjoin hα).basis_eq_pow i).symm

end Aux.ch2b

/-- **`T8`** — Marcus, Theorem 8 (p. 19).
Let `K = ℚ[α]` have degree `n`, and let `α₁, …, αₙ` enumerate the conjugates of `α` (the roots
in `ℂ` of its minimal polynomial `f`). Then `disc(1, α, …, α^(n-1)) = ∏_{r<s} (αᵣ - αₛ)²`, and
`disc(1, α, …, α^(n-1)) = (-1)^(n choose 2) · N(f'(α))`. -/
theorem T8 {K : Type*} [Field K] [NumberField K] {α : K} (hα : Algebra.adjoin ℚ {α} = ⊤)
    (c : Fin (finrank ℚ K) ≃ (minpoly ℚ α).rootSet ℂ) :
    algebraMap ℚ ℂ (Algebra.discr ℚ fun i : Fin (finrank ℚ K) => α ^ (i : ℕ)) =
        ∏ r : Fin (finrank ℚ K), ∏ s ∈ Finset.Ioi r, ((c r : ℂ) - c s) ^ 2 ∧
      Algebra.discr ℚ (fun i : Fin (finrank ℚ K) => α ^ (i : ℕ)) =
        (-1) ^ (finrank ℚ K).choose 2 *
          Algebra.norm ℚ (aeval α (minpoly ℚ α).derivative) := by
  rw [discr_pow_eq_discr_powerBasis hα]
  constructor
  · obtain ⟨e, he⟩ := exists_rootSet_equiv_algHom hα
    have h1 := Algebra.discr_powerBasis_eq_prod ℚ ℂ (powerBasisOfAdjoin hα) (c.trans e)
    rw [h1]
    refine Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun s _ => ?_
    show (e (c s) α - e (c r) α) ^ 2 = ((c r : ℂ) - c s) ^ 2
    rw [he, he]
    ring
  · rw [Algebra.discr_powerBasis_eq_norm ℚ (powerBasisOfAdjoin hα), Nat.choose_two_right,
      powerBasisOfAdjoin_gen]

/-- **`T11`** — Marcus, Theorem 11 (p. 24).
Any two integral bases `β`, `γ` of `R = 𝓞 K` are related by an integer matrix `M` with
`det M = ±1`, `disc(β) = (det M)² disc(γ)`; hence all integral bases have the same discriminant,
which is `NumberField.discr K` (Marcus's `disc(R)`). -/
theorem T11 {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β γ : Basis ι ℤ (𝓞 K)) :
    (∃ M : Matrix ι ι ℤ, (M.det = 1 ∨ M.det = -1) ∧ (∀ i, β i = ∑ j, M i j • γ j) ∧
        Algebra.discr ℚ (fun i => (β i : K)) =
          (M.det : ℚ) ^ 2 * Algebra.discr ℚ (fun i => (γ i : K))) ∧
      Algebra.discr ℚ (fun i => (β i : K)) = Algebra.discr ℚ (fun i => (γ i : K)) ∧
      Algebra.discr ℚ (fun i => (β i : K)) = NumberField.discr K := by
  let M : Matrix ι ι ℤ := (γ.toMatrix β).transpose
  have hM : ∀ i, β i = ∑ j, M i j • γ j := fun i => by
    simp only [M, Matrix.transpose_apply, Basis.toMatrix_apply]
    exact (γ.sum_repr (β i)).symm
  have hunit : IsUnit M.det := by
    rw [Matrix.det_transpose]
    have := γ.invertibleToMatrix β
    exact (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_of_invertible _)
  have hdet : M.det = 1 ∨ M.det = -1 := Int.isUnit_iff.mp hunit
  have hsq : ((M.det : ℚ)) ^ 2 = 1 := by
    rcases hdet with h | h <;> simp [h]
  refine ⟨⟨M, hdet, hM, ?_⟩, ?_, discr_coe_basis β⟩
  · rw [hsq, one_mul, discr_coe_basis, discr_coe_basis]
  · rw [discr_coe_basis, discr_coe_basis]

end Marcus
