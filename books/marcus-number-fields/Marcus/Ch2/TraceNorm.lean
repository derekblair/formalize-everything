import Mathlib

/-!
# Marcus, *Number Fields*, Chapter 2 — trace and norm

Definition [2.D5], Theorems 4, 4′ and 5 with their corollaries (Marcus, pp. 14–17).

Marcus defines `T` and `N` as the sum and the product of the images of `α` under the embeddings
into `ℂ`; Mathlib defines `Algebra.trace` and `Algebra.norm` through the matrix of multiplication
by `α`. `C2.D5` identifies the two, and the later nodes are stated with Mathlib's objects.
In the relative case a number field `K ⊂ ℂ` is an abstract field with a fixed embedding into `ℂ`
(an instance `[Algebra K ℂ]`), and the embeddings of `L` fixing `K` are `L →ₐ[K] ℂ` (G1).
-/

open Polynomial NumberField

namespace Marcus

namespace Aux.ch2a

/-- The absolute trace of an element of a number field, viewed in `ℂ`, is the sum of its images
under the complex embeddings. -/
theorem trace_eq_sum_ringHom (K : Type*) [Field K] [NumberField K] (α : K) :
    ((Algebra.trace ℚ K α : ℚ) : ℂ) = ∑ σ : K →+* ℂ, σ α := by
  have h := trace_eq_sum_embeddings (K := ℚ) (L := K) ℂ (x := α)
  rw [eq_ratCast] at h
  rw [h]
  exact Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ).symm _ _ (fun σ => rfl)

/-- The absolute norm of an element of a number field, viewed in `ℂ`, is the product of its images
under the complex embeddings. -/
theorem norm_eq_prod_ringHom (K : Type*) [Field K] [NumberField K] (α : K) :
    ((Algebra.norm ℚ α : ℚ) : ℂ) = ∏ σ : K →+* ℂ, σ α := by
  have h := Algebra.norm_eq_prod_embeddings ℚ ℂ α
  rw [eq_ratCast] at h
  rw [h]
  exact Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ).symm _ _ (fun σ => rfl)

/-- For a finite extension `L/K` and `α ∈ L`, `deg_K(α) · [L : K(α)] = [L : K]`. -/
theorem natDegree_minpoly_mul_finrank {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (α : L) :
    (minpoly K α).natDegree * Module.finrank (IntermediateField.adjoin K {α}) L =
      Module.finrank K L := by
  rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite K α)]
  exact Module.finrank_mul_finrank K (IntermediateField.adjoin K {α}) L

end Aux.ch2a

open Aux.ch2a

/-- **`C2.D5`** — Marcus, Definition [2.D5] (pp. 14–17).
(Absolute) For a number field `F` of degree `n`, there are `n` complex embeddings, and Mathlib's
`Algebra.trace ℚ F α` and `Algebra.norm ℚ α` are the sum and the product of the `σ(α)`.
(Relative) For a finite extension `L/K` (characteristic `0`) and a fixed embedding of `K` into `ℂ`,
there are `[L : K]` embeddings `σ : L → ℂ` extending it, and `Algebra.trace K L α`,
`Algebra.norm K α` are the sum and the product of the `σ(α)`. -/
theorem C2.D5 (F : Type*) [Field F] [NumberField F] (K L : Type*) [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [CharZero K] [Algebra K ℂ] :
    (∀ α : F, Fintype.card (F →+* ℂ) = Module.finrank ℚ F ∧
        ((Algebra.trace ℚ F α : ℚ) : ℂ) = ∑ σ : F →+* ℂ, σ α ∧
        ((Algebra.norm ℚ α : ℚ) : ℂ) = ∏ σ : F →+* ℂ, σ α) ∧
      ∀ α : L, Fintype.card (L →ₐ[K] ℂ) = Module.finrank K L ∧
        algebraMap K ℂ (Algebra.trace K L α) = ∑ σ : L →ₐ[K] ℂ, σ α ∧
        algebraMap K ℂ (Algebra.norm K α) = ∏ σ : L →ₐ[K] ℂ, σ α :=
  ⟨fun α => ⟨Embeddings.card F ℂ, trace_eq_sum_ringHom F α, norm_eq_prod_ringHom F α⟩,
    fun α => ⟨AlgHom.card K L ℂ, trace_eq_sum_embeddings ℂ, Algebra.norm_eq_prod_embeddings K ℂ α⟩⟩

/-- **`T4p`** — Marcus, Theorem 4′ (p. 17).
Let `L/K` be a finite field extension (e.g. number fields `K ⊂ L`) with `[L : K] = n`, and let
`α ∈ L` have degree `d` over `K`, with minimal polynomial `x^d + a_{d-1} x^{d-1} + ⋯ + a_0`.
Then `T^L_K` is `K`-linear, `N^L_K` is multiplicative, `d ∣ n`,
`T^L_K(α) = -(n/d) a_{d-1}` and `N^L_K(α) = (-1)^n a_0^{n/d}` (both in `K`), and both are
algebraic integers when `α` is. -/
theorem T4p {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] (α : L) :
    (∀ (a b : K) (x y : L), Algebra.trace K L (a • x + b • y) =
        a * Algebra.trace K L x + b * Algebra.trace K L y) ∧
      (∀ x y : L, Algebra.norm K (x * y) = Algebra.norm K x * Algebra.norm K y) ∧
      (minpoly K α).natDegree ∣ Module.finrank K L ∧
      Algebra.trace K L α = -((Module.finrank K L / (minpoly K α).natDegree : ℕ) : K) *
        (minpoly K α).coeff ((minpoly K α).natDegree - 1) ∧
      Algebra.norm K α = (-1) ^ Module.finrank K L *
        (minpoly K α).coeff 0 ^ (Module.finrank K L / (minpoly K α).natDegree) ∧
      (IsIntegral ℤ α → IsIntegral ℤ (Algebra.trace K L α) ∧ IsIntegral ℤ (Algebra.norm K α)) := by
  have hint : IsIntegral K α := .of_finite K α
  have hd : 0 < (minpoly K α).natDegree := minpoly.natDegree_pos hint
  have hmul := natDegree_minpoly_mul_finrank (K := K) α
  have hq : Module.finrank (IntermediateField.adjoin K {α}) L =
      Module.finrank K L / (minpoly K α).natDegree := by
    rw [← hmul, Nat.mul_div_cancel_left _ hd]
  refine ⟨fun a b x y => by simp [smul_eq_mul], fun x y => map_mul _ x y, ⟨_, hmul.symm⟩, ?_, ?_,
    fun h => ⟨Algebra.isIntegral_trace h, Algebra.isIntegral_norm K h⟩⟩
  · rw [trace_eq_finrank_mul_minpoly_nextCoeff, hq, nextCoeff_of_natDegree_pos hd]
    ring
  · have hgen : Algebra.norm K (IntermediateField.AdjoinSimple.gen K α) =
        (-1) ^ (minpoly K α).natDegree * (minpoly K α).coeff 0 := by
      rw [← IntermediateField.adjoin.powerBasis_gen hint,
        Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, IntermediateField.adjoin.powerBasis_dim,
        IntermediateField.adjoin.powerBasis_gen hint, IntermediateField.minpoly_gen]
    rw [Algebra.norm_eq_norm_adjoin, hq, hgen, mul_pow, ← pow_mul,
      Nat.mul_div_cancel' ⟨_, hmul.symm⟩]

/-- **`T4`** — Marcus, Theorem 4 (p. 15).
Let `K` be a number field of degree `n` and `α ∈ K` of degree `d` with minimal polynomial
`x^d + a_{d-1} x^{d-1} + ⋯ + a_0` over `ℚ`. Then `T = Tr_{K/ℚ}` is `ℚ`-linear,
`N = N_{K/ℚ}` is multiplicative, `d ∣ n`, `T(α) = -(n/d) a_{d-1}` and `N(α) = (-1)^n a_0^{n/d}`. -/
theorem T4 (K : Type*) [Field K] [NumberField K] (α : K) :
    (∀ (a b : ℚ) (x y : K), Algebra.trace ℚ K (a • x + b • y) =
        a * Algebra.trace ℚ K x + b * Algebra.trace ℚ K y) ∧
      (∀ x y : K, Algebra.norm ℚ (x * y) = Algebra.norm ℚ x * Algebra.norm ℚ y) ∧
      (minpoly ℚ α).natDegree ∣ Module.finrank ℚ K ∧
      Algebra.trace ℚ K α = -((Module.finrank ℚ K / (minpoly ℚ α).natDegree : ℕ) : ℚ) *
        (minpoly ℚ α).coeff ((minpoly ℚ α).natDegree - 1) ∧
      Algebra.norm ℚ α = (-1) ^ Module.finrank ℚ K *
        (minpoly ℚ α).coeff 0 ^ (Module.finrank ℚ K / (minpoly ℚ α).natDegree) :=
  let h := T4p (K := ℚ) α
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- **`T4.C1`** — Marcus, Theorem 4, Corollary 1 (p. 15).
For `α` in a number field `K`, the complex numbers `T(α) = ∑ σ(α)` and `N(α) = ∏ σ(α)` (over the
complex embeddings `σ` of `K`) are rational. -/
theorem T4.C1 (K : Type*) [Field K] [NumberField K] (α : K) :
    (∑ σ : K →+* ℂ, σ α) ∈ Set.range ((↑) : ℚ → ℂ) ∧
      (∏ σ : K →+* ℂ, σ α) ∈ Set.range ((↑) : ℚ → ℂ) :=
  ⟨⟨_, trace_eq_sum_ringHom K α⟩, ⟨_, norm_eq_prod_ringHom K α⟩⟩

/-- **`T4.C2`** — Marcus, Theorem 4, Corollary 2 (p. 15).
For a number field `K` and `α ∈ R = 𝓞 K`: `T(α)` and `N(α)` are integers; `α` is a unit of `R`
iff `N(α) = ±1`; and every nonzero non-unit of `R` is a (nonempty) product of irreducibles. -/
theorem T4.C2 (K : Type*) [Field K] [NumberField K] :
    (∀ x : 𝓞 K, (∃ z : ℤ, Algebra.trace ℚ K x = z) ∧ ∃ z : ℤ, Algebra.norm ℚ (x : K) = z) ∧
      (∀ x : 𝓞 K, IsUnit x ↔ Algebra.norm ℚ (x : K) = 1 ∨ Algebra.norm ℚ (x : K) = -1) ∧
      ∀ x : 𝓞 K, x ≠ 0 → ¬ IsUnit x →
        ∃ l : List (𝓞 K), l ≠ [] ∧ (∀ y ∈ l, Irreducible y) ∧ l.prod = x := by
  refine ⟨fun x => ?_, fun x => ?_, fun x hx hxu => ?_⟩
  · have hx : IsIntegral ℤ (x : K) := RingOfIntegers.isIntegral_coe x
    obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L := ℚ) hx)
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hx)
    exact ⟨⟨t, by rw [← ht, eq_intCast]⟩, ⟨n, by rw [← hn, eq_intCast]⟩⟩
  · rw [isUnit_iff_norm, RingOfIntegers.coe_norm, abs_eq zero_le_one]
  · obtain ⟨f, hirr, hassoc⟩ := WfDvdMonoid.exists_factors x hx
    obtain ⟨u, hu⟩ := hassoc
    have hf : f.toList ≠ [] := by
      intro h
      apply hxu
      rw [← Multiset.prod_toList, h, List.prod_nil, one_mul] at hu
      rw [← hu]
      exact u.isUnit
    obtain ⟨y, rest, hyr⟩ := List.exists_cons_of_ne_nil hf
    have hy : Irreducible y := hirr y (Multiset.mem_toList.mp (by rw [hyr]; exact List.mem_cons_self))
    refine ⟨(y * u) :: rest, List.cons_ne_nil _ _, fun z hz => ?_, ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact (irreducible_mul_units u).mpr hy
      · exact hirr z (Multiset.mem_toList.mp (by rw [hyr]; exact List.mem_cons_of_mem _ hz))
    · rw [← hu, ← Multiset.prod_toList, hyr, List.prod_cons, List.prod_cons]
      ring

/-- **`T5`** — Marcus, Theorem 5 (p. 16).
For a tower of finite field extensions `K ⊂ L ⊂ M` (e.g. number fields) and `α ∈ M`:
`T^M_K(α) = T^L_K(T^M_L(α))` and `N^M_K(α) = N^L_K(N^M_L(α))`. -/
theorem T5 {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra L M]
    [Algebra K M] [IsScalarTower K L M] [FiniteDimensional K L] [FiniteDimensional L M]
    (α : M) :
    Algebra.trace K M α = Algebra.trace K L (Algebra.trace L M α) ∧
      Algebra.norm K α = Algebra.norm K (Algebra.norm L α) :=
  ⟨(Algebra.trace_trace α).symm, Algebra.norm_norm.symm⟩

/-- **`T4p.C`** — Marcus, Theorem 4′, Corollary (p. 17).
For number fields `K ⊂ L` with `R = 𝓞 K`, `S = 𝓞 L`, an element `α ∈ S` is a unit of `S` iff
`N^L_K(α)` (which lies in `R`) is a unit of `R`. -/
theorem T4p.C {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (x : 𝓞 L) :
    ((RingOfIntegers.norm K x : 𝓞 K) : K) = Algebra.norm K (x : L) ∧
      (IsUnit x ↔ IsUnit (RingOfIntegers.norm K x)) :=
  ⟨RingOfIntegers.coe_norm K x, (RingOfIntegers.isUnit_norm K).symm⟩

end Marcus
