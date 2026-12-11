/-
Marcus, *Number Fields*, Chapter 2: flagged exercises of unit `ch2b`
(Exercises 2.11, 2.18, 2.22, 2.23, 2.28/2.45, 2.29–2.30, 2.35, 2.41, 2.42).

Only the exercises recorded as `covered` or `partial` in `fidelity/ch2b.json` have declarations
here; the others are recorded `open` there, with the exact gap.
-/
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import TauCeti.NumberTheory.NumberField.Discriminant.Stickelberger
import TauCeti.RingTheory.Discriminant.Tower
import Marcus.Ch2.Discriminant

open Module NumberField Polynomial IntermediateField

namespace Marcus

/-- **`X7`** — Marcus, Exercise 2.11 (p. 29), Kronecker's theorem.
A nonzero algebraic integer `α ∈ ℂ` all of whose conjugates (the complex roots of its minimal
polynomial over `ℚ`) have absolute value at most `1` is a root of unity. -/
theorem X7 {α : ℂ} (hα : IsIntegral ℤ α) (h0 : α ≠ 0)
    (h : ∀ β ∈ (minpoly ℚ α).rootSet ℂ, ‖β‖ ≤ 1) : ∃ n : ℕ, 0 < n ∧ α ^ n = 1 := by
  have hαQ : IsIntegral ℚ α := hα.tower_top
  have : FiniteDimensional ℚ ℚ⟮α⟯ := IntermediateField.adjoin.finiteDimensional hαQ
  have : NumberField ℚ⟮α⟯ := { }
  have hxα : algebraMap ℚ⟮α⟯ ℂ (AdjoinSimple.gen ℚ α) = α := AdjoinSimple.algebraMap_gen ℚ α
  have hx0 : AdjoinSimple.gen ℚ α ≠ 0 := by
    intro hx0
    apply h0
    rw [← hxα, hx0, map_zero]
  have hxi : IsIntegral ℤ (AdjoinSimple.gen ℚ α) := by
    rw [← isIntegral_algebraMap_iff (A := ℚ⟮α⟯) (B := ℂ), hxα]
    exact hα
  have hφ : ∀ φ : ℚ⟮α⟯ →+* ℂ, ‖φ (AdjoinSimple.gen ℚ α)‖ ≤ 1 := by
    intro φ
    apply h
    rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hαQ), ← minpoly_gen ℚ α]
    have h1 := Polynomial.aeval_algHom_apply (φ.toRatAlgHom) (AdjoinSimple.gen ℚ α)
      (minpoly ℚ (AdjoinSimple.gen ℚ α))
    rw [minpoly.aeval, map_zero] at h1
    exact h1
  obtain ⟨n, hn, hxn⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one ℚ⟮α⟯ ℂ hx0 hxi hφ
  refine ⟨n, hn, ?_⟩
  rw [← hxα, ← map_pow, hxn, map_one]

/-- **`X9`** — Marcus, Exercise 2.18 (p. 30), Brill's theorem.
If the number field `K` has `2s` non-real embeddings into `ℂ`, then the sign of `disc(K)` is
`(-1)^s`. -/
theorem X9 (K : Type*) [Field K] [NumberField K] (s : ℕ)
    (hs : Nat.card {φ : K →+* ℂ // ¬ComplexEmbedding.IsReal φ} = 2 * s) :
    (NumberField.discr K).sign = (-1) ^ s := by
  classical
  rw [Nat.card_eq_fintype_card, InfinitePlace.card_complex_embeddings] at hs
  have hs' : InfinitePlace.nrComplexPlaces K = s := by omega
  rw [NumberField.sign_discr, hs']

/-- **`X10`** — Marcus, Exercise 2.22 (p. 31), Stickelberger's theorem.
The discriminant of the ring of integers of a number field is congruent to `0` or `1` modulo `4`;
it is of the form `s² - 4p` with `s p ∈ ℤ`. -/
theorem X10 (K : Type*) [Field K] [NumberField K] :
    (∃ s p : ℤ, NumberField.discr K = s ^ 2 - 4 * p) ∧
      (NumberField.discr K % 4 = 0 ∨ NumberField.discr K % 4 = 1) :=
  ⟨TauCeti.NumberField.exists_discr_eq_sq_sub_four_mul K,
    TauCeti.NumberField.discr_emod_four_eq_zero_or_one K⟩

/-- **`X11`** — Marcus, Exercise 2.23 (p. 31).
Let `K ⊆ L` be number fields with `[L : K] = m`, and suppose `𝓞 L` has a basis `β₁, …, βₘ` as a
module over `𝓞 K`. Then `disc(𝓞 L) = disc(𝓞 K)^m · N^K_ℚ(disc^L_K(β₁, …, βₘ))`, where
`disc^L_K` is the discriminant of the `βᵢ` relative to `L/K`. -/
theorem X11 {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (β : Basis κ (𝓞 K) (𝓞 L)) :
    (NumberField.discr L : ℚ) = (NumberField.discr K : ℚ) ^ finrank K L *
      Algebra.norm ℚ (Algebra.discr K (fun i => ((β i : 𝓞 L) : L))) := by
  classical
  have : IsLocalization (Algebra.algebraMapSubmonoid (𝓞 L) (nonZeroDivisors (𝓞 K))) L :=
    IsIntegralClosure.isLocalization (𝓞 K) K L (𝓞 L)
  set α := RingOfIntegers.basis K
  have h1 : NumberField.discr L = Algebra.discr ℤ (α.smulTower β) :=
    (NumberField.discr_eq_discr L _).symm
  rw [Module.Basis.discr_smulTower, NumberField.discr_eq_discr K α] at h1
  set β' := β.localizationLocalization K (nonZeroDivisors (𝓞 K)) L
  have hβ' : ⇑β' = fun i => ((β i : 𝓞 L) : L) := by
    funext i
    rw [Basis.localizationLocalization_apply]
  have hdisc : Algebra.discr K (fun i => ((β i : 𝓞 L) : L)) =
      ((Algebra.discr (𝓞 K) β : 𝓞 K) : K) := by
    rw [← hβ', Algebra.discr_localizationLocalization]
  have hcard : Fintype.card κ = finrank K L := (finrank_eq_card_basis β').symm
  rw [hdisc, ← Algebra.coe_norm_int, ← hcard, h1]
  push_cast
  ring

namespace Aux.ch2b

/-- For `K = ℚ[α]` and `r ∈ ℚ`, `N(r - α) = f(r)` where `f` is the minimal polynomial of `α`. -/
theorem norm_algebraMap_sub {K : Type*} [Field K] [NumberField K] {α : K}
    (hα : Algebra.adjoin ℚ {α} = ⊤) (r : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ K r - α) = (minpoly ℚ α).eval r := by
  classical
  rw [Algebra.norm_eq_matrix_det (powerBasisOfAdjoin hα).basis, map_sub, AlgHom.commutes]
  conv_rhs => rw [← powerBasisOfAdjoin_gen hα,
    ← charpoly_leftMulMatrix (powerBasisOfAdjoin hα), Matrix.eval_charpoly]
  rw [powerBasisOfAdjoin_gen hα]
  congr 2

/-- The trinomial `X^n + a X + b` (`n ≥ 2`) is monic of degree `n`. -/
theorem trinomial_monic_natDegree {n : ℕ} (hn : 2 ≤ n) (a b : ℚ) :
    (X ^ n + C a * X + C b : ℚ[X]).Monic ∧ (X ^ n + C a * X + C b : ℚ[X]).natDegree = n := by
  have hlt : (C a * X + C b : ℚ[X]).degree < (X ^ n : ℚ[X]).degree := by
    rw [degree_X_pow]
    calc (C a * X + C b : ℚ[X]).degree ≤ 1 := degree_linear_le
      _ < n := by exact_mod_cast (show 1 < n by omega)
  have hf : (X ^ n + C a * X + C b : ℚ[X]) = X ^ n + (C a * X + C b) := by ring
  rw [hf]
  exact ⟨(monic_X_pow n).add_of_left hlt, by
    rw [natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]⟩

/-- For `K = ℚ[α]` with `α` a root of `X^(m+2) + aX + b` of degree `m + 2`, the norm of
`cα + d` (`c d ∈ ℚ`) is `d^(m+2) + (-1)^(m+2) c^(m+1) (bc - ad)`. -/
theorem norm_mul_add_of_trinomial {K : Type*} [Field K] [NumberField K] {α : K}
    (hα : Algebra.adjoin ℚ {α} = ⊤) {m : ℕ} {a b : ℚ}
    (hmin : minpoly ℚ α = X ^ (m + 2) + C a * X + C b) (hfin : finrank ℚ K = m + 2)
    (c d : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ K c * α + algebraMap ℚ K d) =
      d ^ (m + 2) + (-1) ^ (m + 2) * c ^ (m + 1) * (b * c - a * d) := by
  by_cases hc : c = 0
  · subst hc
    rw [map_zero, zero_mul, zero_add, Algebra.norm_algebraMap, hfin]
    simp
  · have h : algebraMap ℚ K c * α + algebraMap ℚ K d =
        algebraMap ℚ K (-c) * (algebraMap ℚ K (-d / c) - α) := by
      rw [mul_sub, ← map_mul, show -c * (-d / c) = d by field_simp, map_neg]
      ring
    rw [h, map_mul, Algebra.norm_algebraMap, hfin, norm_algebraMap_sub hα, hmin]
    simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C]
    have h1 : ((-1 : ℚ)) ^ (m * 2) = 1 := by
      rw [mul_comm, pow_mul]
      norm_num
    rw [div_pow, neg_pow d, neg_pow c]
    field_simp
    linear_combination (d ^ 2 * d ^ m * c) * h1

end Aux.ch2b

open Aux.ch2b

/-- **`X12.b`** — Marcus, Exercise 2.45 (p. 37).
Let `K = ℚ[α]` where `α` is a root of the irreducible trinomial `f = Xⁿ + aX + b ∈ ℚ[X]`,
`n ≥ 2`. Then `disc(1, α, …, α^(n-1)) = (-1)^(n choose 2) ((1-n)^(n-1) aⁿ + nⁿ b^(n-1))`. -/
theorem X12.b {K : Type*} [Field K] [NumberField K] {α : K} (hα : Algebra.adjoin ℚ {α} = ⊤)
    {n : ℕ} (hn : 2 ≤ n) (a b : ℚ) (hirr : Irreducible (X ^ n + C a * X + C b : ℚ[X]))
    (hroot : aeval α (X ^ n + C a * X + C b : ℚ[X]) = 0) :
    Algebra.discr ℚ (fun i : Fin n => α ^ (i : ℕ)) =
      (-1) ^ n.choose 2 * ((1 - n) ^ (n - 1) * a ^ n + n ^ n * b ^ (n - 1)) := by
  obtain ⟨hmon, hdeg⟩ := trinomial_monic_natDegree hn a b
  have hmin : minpoly ℚ α = X ^ n + C a * X + C b :=
    (minpoly.eq_of_irreducible_of_monic hirr hroot hmon).symm
  have hfin : finrank ℚ K = n := by
    have hint : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
    rw [(PowerBasis.ofAdjoinEqTop hint hα).finrank, PowerBasis.ofAdjoinEqTop_dim, hmin, hdeg]
  subst hfin
  obtain ⟨m, hm⟩ : ∃ m, finrank ℚ K = m + 2 := ⟨finrank ℚ K - 2, by omega⟩
  -- the discriminant in terms of the norm of `f'(α)` (Theorem 8)
  rw [discr_pow_eq_discr_powerBasis hα,
    Algebra.discr_powerBasis_eq_norm ℚ (powerBasisOfAdjoin hα), powerBasisOfAdjoin_gen, hmin,
    Nat.choose_two_right]
  congr 1
  rw [hm] at hmin ⊢
  -- `α f'(α) = -(m+1) a α - (m+2) b`, and `N(α) = (-1)^(m+2) b ≠ 0`
  have hroot' : α ^ (m + 2) = -(algebraMap ℚ K a * α + algebraMap ℚ K b) := by
    have := minpoly.aeval ℚ α
    rw [hmin] at this
    simp only [map_add, map_pow, aeval_X, map_mul, aeval_C] at this
    linear_combination this
  have hb : b ≠ 0 := by
    intro hb0
    rw [hb0, map_zero, add_zero] at hroot'
    have := degree_eq_one_of_irreducible_of_root hirr (x := 0) (by simp [hb0, hm])
    rw [degree_eq_natDegree hmon.ne_zero, hdeg, hm] at this
    norm_cast at this
    omega
  have hNα : Algebra.norm ℚ α = (-1) ^ (m + 2) * b := by
    have := norm_mul_add_of_trinomial hα hmin hm 1 0
    simpa using this
  have hder : aeval α (derivative (X ^ (m + 2) + C a * X + C b : ℚ[X])) =
      algebraMap ℚ K ((m + 2 : ℕ) : ℚ) * α ^ (m + 1) + algebraMap ℚ K a := by
    simp only [derivative_X_pow, derivative_mul, derivative_C, derivative_X,
      zero_mul, zero_add, mul_one, add_zero, map_add, map_mul, aeval_C, map_pow, aeval_X,
      map_natCast]
    push_cast
    ring_nf
  have hprod : α * aeval α (derivative (X ^ (m + 2) + C a * X + C b : ℚ[X])) =
      algebraMap ℚ K (-((m + 1 : ℕ) : ℚ) * a) * α + algebraMap ℚ K (-((m + 2 : ℕ) : ℚ) * b) := by
    rw [hder]
    have : α * (algebraMap ℚ K ((m + 2 : ℕ) : ℚ) * α ^ (m + 1)) =
        algebraMap ℚ K ((m + 2 : ℕ) : ℚ) * α ^ (m + 2) := by ring
    rw [mul_add, this, hroot']
    simp only [map_mul, map_neg, map_natCast]
    push_cast
    ring
  have hN := congrArg (Algebra.norm ℚ) hprod
  rw [map_mul, hNα, norm_mul_add_of_trinomial hα hmin hm] at hN
  have hs : ((-1 : ℚ) ^ (m + 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have e1 : m + 2 - 1 = m + 1 := by omega
  have e2 : (1 : ℚ) - ((m + 2 : ℕ) : ℚ) = -((m + 1 : ℕ) : ℚ) := by push_cast; ring
  rw [e1, e2]
  apply mul_left_cancel₀ (mul_ne_zero hs hb)
  rw [hN]
  simp only [mul_pow]
  rw [neg_pow ((m + 2 : ℕ) : ℚ), neg_pow ((m + 1 : ℕ) : ℚ)]
  push_cast
  ring

/-- **`X12.a`** — Marcus, Exercise 2.28 (p. 32).
Let `K = ℚ[α]` where `α` is a root of the irreducible cubic `X³ + aX + b ∈ ℚ[X]`. Then
`disc(1, α, α²) = -4a³ - 27b²`. -/
theorem X12.a {K : Type*} [Field K] [NumberField K] {α : K} (hα : Algebra.adjoin ℚ {α} = ⊤)
    (a b : ℚ) (hirr : Irreducible (X ^ 3 + C a * X + C b : ℚ[X]))
    (hroot : aeval α (X ^ 3 + C a * X + C b : ℚ[X]) = 0) :
    Algebra.discr ℚ (fun i : Fin 3 => α ^ (i : ℕ)) = -4 * a ^ 3 - 27 * b ^ 2 := by
  rw [X12.b hα (by norm_num) a b hirr hroot, Nat.choose_two_right]
  norm_num
  ring

end Marcus
