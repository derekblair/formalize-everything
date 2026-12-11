import Mathlib

/-!
# Marcus, *Number Fields*, Chapter 3 — the norm of an ideal

Theorem 22 (multiplicativity of `‖·‖`, norms of principal ideals, of primes and of extended
ideals), its lemma on indices of full-rank subgroups (`|B/A| = |det M|`), and Definition 3.D9
(the relative norm `N^L_K(I) = R ∩ ∏ σ(I)` for a Galois extension).

Statements are paraphrased; no proofs or exposition from the book are reproduced.
-/

open NumberField
open scoped Pointwise nonZeroDivisors

namespace Marcus

/-- **`T22.L`** — Marcus, Lemma for Theorem 22 (p. 48).
Let `B` be a free abelian group with basis `(b_j)_{j < n}` and `A ⊆ B` a subgroup with basis
`(a_i)_{i < n}`, where `a_i = ∑_j M_{ij} b_j` for an integer matrix `M`. Then `B ⧸ A` is finite
and `|B ⧸ A| = |det M|`. -/
theorem T22.L {B : Type*} [AddCommGroup B] {n : ℕ} (bB : Module.Basis (Fin n) ℤ B)
    (A : AddSubgroup B) (bA : Module.Basis (Fin n) ℤ A) (M : Matrix (Fin n) (Fin n) ℤ)
    (hM : ∀ i, (bA i : B) = ∑ j, M i j • bB j) :
    Finite (B ⧸ A) ∧ Nat.card (B ⧸ A) = M.det.natAbs := by
  -- the coordinate matrix of the `a_i` in the basis `b` is the transpose of `M`
  have hmat : bB.toMatrix (fun i => (bA i : B)) = M.transpose := by
    ext i j
    rw [Module.Basis.toMatrix_apply, hM j, Module.Basis.repr_sum_self, Matrix.transpose_apply]
  have hcard : Nat.card (B ⧸ A) = M.det.natAbs := by
    have h := AddSubgroup.index_eq_natAbs_det bB A bA
    rw [Module.Basis.det_apply, hmat, Matrix.det_transpose] at h
    exact h
  -- `det M ≠ 0`, because the `a_i` are linearly independent
  have hdet : M.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
    apply hv0
    have hcol : ∀ j, ∑ i, v i * M i j = 0 := fun j => by
      have := congrFun hv j
      simpa [Matrix.vecMul, dotProduct] using this
    have hB : ∑ i, v i • (bA i : B) = 0 := by
      simp_rw [hM, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul, hcol, zero_smul, Finset.sum_const_zero]
    have hA : ∑ i, v i • bA i = 0 := by
      apply Subtype.ext
      simpa using hB
    exact funext (Fintype.linearIndependent_iff.mp bA.linearIndependent v hA)
  refine ⟨Nat.finite_of_card_ne_zero ?_, hcard⟩
  rw [hcard]
  exact Int.natAbs_ne_zero.mpr hdet

/-- **`T22`** — Marcus, Theorem 22 (a) (p. 48).
The ideal norm on `𝓞 K` is multiplicative: `‖I J‖ = ‖I‖ ‖J‖`. -/
theorem T22.a (K : Type*) [Field K] [NumberField K] (I J : Ideal (𝓞 K)) :
    Ideal.absNorm (I * J) = Ideal.absNorm I * Ideal.absNorm J :=
  map_mul Ideal.absNorm I J

/-- **`T22`** — Marcus, Theorem 22 (b) (p. 48).
For `α ∈ 𝓞 K`, `‖α 𝓞 K‖ = |N^K_ℚ(α)|`. -/
theorem T22.b (K : Type*) [Field K] [NumberField K] (α : 𝓞 K) :
    (Ideal.absNorm (Ideal.span {α}) : ℚ) = |Algebra.norm ℚ (α : K)| := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs, Algebra.coe_norm_int]

section Extension

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

/-- **`T22`** — Marcus, Theorem 22 (c) (p. 48).
For a prime `Q` of `𝓞 L` lying over an ideal `P` of `𝓞 K`, `‖Q‖ = ‖P‖ ^ f(Q|P)`. -/
theorem T22.c (P : Ideal (𝓞 K)) (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver P] :
    Ideal.absNorm Q = Ideal.absNorm P ^ Q.inertiaDeg (𝓞 K) :=
  (Ideal.absNorm_pow_inertiaDeg P Q).symm

/-- **`T22`** — Marcus, Theorem 22 (d) (p. 48).
For an ideal `I` of `𝓞 K`, `‖I · 𝓞 L‖ = ‖I‖ ^ [L:K]`. -/
theorem T22.d (I : Ideal (𝓞 K)) :
    Ideal.absNorm (I.map (algebraMap (𝓞 K) (𝓞 L))) = Ideal.absNorm I ^ Module.finrank K L := by
  rw [Ideal.absNorm_algebraMap (𝓞 K) (𝓞 L) I, IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]

/-- The relative norm of a principal ideal, pushed back up to `𝓞 L`, is the product of the
Galois conjugates of the ideal. -/
private theorem map_relNorm_span_singleton [IsGalois K L] (α : 𝓞 L) :
    (Ideal.relNorm (𝓞 K) (Ideal.span {α})).map (algebraMap (𝓞 K) (𝓞 L)) =
      ∏ σ : L ≃ₐ[K] L, σ • Ideal.span {α} := by
  have key : algebraMap (𝓞 K) (𝓞 L) (Algebra.intNorm (𝓞 K) (𝓞 L) α) =
      ∏ σ : L ≃ₐ[K] L, σ • α := by
    apply (RingOfIntegers.coe_injective : Function.Injective (algebraMap (𝓞 L) L))
    rw [map_prod, ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
      IsScalarTower.algebraMap_apply (𝓞 K) K L,
      Algebra.algebraMap_intNorm (K := K) (L := L), Algebra.norm_eq_prod_automorphisms]
    rfl
  rw [Ideal.relNorm_singleton, Ideal.map_span, Set.image_singleton, key,
    ← Ideal.prod_span_singleton]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [Ideal.pointwise_smul_def, Ideal.map_span, Set.image_singleton]
  rfl

/-- The relative norm of any ideal, pushed back up to `𝓞 L`, is the product of its Galois
conjugates (reduction to the principal case through the finiteness of the class group). -/
private theorem map_relNorm_eq_prod [IsGalois K L] (I : Ideal (𝓞 L)) :
    (Ideal.relNorm (𝓞 K) I).map (algebraMap (𝓞 K) (𝓞 L)) = ∏ σ : L ≃ₐ[K] L, σ • I := by
  classical
  by_cases hI : I = ⊥
  · subst hI
    rw [Ideal.relNorm_eq_bot_iff.mpr rfl, Ideal.map_bot]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ 1) (Ideal.smul_bot 1)
  -- some power `I ^ h` is principal, `h` the class number of `L`
  have hmem : I ∈ (Ideal (𝓞 L))⁰ := mem_nonZeroDivisors_of_ne_zero hI
  set h := Fintype.card (ClassGroup (𝓞 L)) with hh
  have hpos : h ≠ 0 := Fintype.card_ne_zero
  have hprinc : (I ^ h).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff (pow_mem hmem h)]
    have : ClassGroup.mk0 ⟨I ^ h, pow_mem hmem h⟩ = ClassGroup.mk0 ⟨I, hmem⟩ ^ h := by
      rw [← map_pow]
      rfl
    rw [this, hh, pow_card_eq_one]
  obtain ⟨⟨α, hα⟩⟩ := hprinc
  apply pow_left_injective hpos
  change ((Ideal.relNorm (𝓞 K) I).map (algebraMap (𝓞 K) (𝓞 L))) ^ h =
    (∏ σ : L ≃ₐ[K] L, σ • I) ^ h
  rw [← Ideal.map_pow, ← map_pow, ← Finset.prod_pow]
  have hsmul : ∀ σ : L ≃ₐ[K] L, (σ • I) ^ h = σ • (I ^ h) := fun σ => by
    rw [Ideal.pointwise_smul_def, Ideal.pointwise_smul_def, Ideal.map_pow]
  simp_rw [hsmul]
  rw [hα]
  exact map_relNorm_span_singleton K L α

/-- **`C3.D9`** — Marcus, Definition 3.D9 (p. 58).
For a Galois extension `L/K` of number fields and an ideal `I` of `𝓞 L`, Mathlib's relative
norm `Ideal.relNorm (𝓞 K) I` equals `𝓞 K ∩ ∏_{σ ∈ Gal(L/K)} σ(I)`. -/
theorem C3.D9 [IsGalois K L] (I : Ideal (𝓞 L)) :
    Ideal.relNorm (𝓞 K) I =
      (∏ σ : L ≃ₐ[K] L, σ • I).comap (algebraMap (𝓞 K) (𝓞 L)) := by
  rw [← map_relNorm_eq_prod K L I, Ideal.comap_map_eq_self_of_faithfullyFlat]

end Extension

end Marcus
