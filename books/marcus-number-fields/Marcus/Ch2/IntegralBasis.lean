/-
Marcus, *Number Fields*, Chapter 2: integral bases
(Theorem 9 and its corollary; Theorem 13).

Representation. `disc(α₁, …, αₙ)` is `Algebra.discr ℚ α` (Theorem 6, `Marcus.T6`, identifies it
with Marcus's embedding determinant squared). "Free abelian group of rank `n`" is the existence
of a `ℤ`-basis indexed by `Fin n`.
-/
import Mathlib.LinearAlgebra.FreeModule.PID
import Marcus.Ch2.Discriminant

open Module NumberField

namespace Marcus

namespace Aux.ch2b

variable {K : Type*} [Field K] [NumberField K]

/-- A rational number that is an algebraic integer in `ℂ` is a rational integer. -/
theorem exists_int_of_isIntegral_complex {q : ℚ} (h : IsIntegral ℤ (algebraMap ℚ ℂ q)) :
    ∃ z : ℤ, (z : ℚ) = q := by
  rw [isIntegral_algebraMap_iff] at h
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  exact ⟨z, by simpa using hz⟩

/-- An enumeration of the embeddings `K → ℂ` by `Fin (finrank ℚ K)`. -/
theorem nonempty_equiv_algHom (K : Type*) [Field K] [NumberField K] :
    Nonempty (Fin (finrank ℚ K) ≃ (K →ₐ[ℚ] ℂ)) :=
  ⟨Fintype.equivOfCardEq (by rw [Fintype.card_fin, AlgHom.card])⟩

/-- For a `ℚ`-basis `b` of algebraic integers and an algebraic integer `x`, the product of the
embedding determinant `δ = det[σⱼ(bᵢ)]` with each coordinate of `x` is an algebraic integer
(Cramer's rule with the adjugate). -/
theorem isIntegral_det_mul_repr {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K)
    (hb : ∀ i, IsIntegral ℤ (b i)) (e : ι ≃ (K →ₐ[ℚ] ℂ)) {x : K} (hx : IsIntegral ℤ x)
    (i : ι) :
    IsIntegral ℤ ((Algebra.embeddingsMatrixReindex ℚ ℂ b e).det *
      algebraMap ℚ ℂ (b.repr x i)) := by
  set M := Algebra.embeddingsMatrixReindex ℚ ℂ b e with hM
  set c : ι → ℂ := fun i => algebraMap ℚ ℂ (b.repr x i) with hc
  set w : ι → ℂ := fun j => e j x with hw'
  have hMij : ∀ k j, M k j = e j (b k) := fun k j => by
    simp [hM, Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix]
  have hw : M.transpose.mulVec c = w := by
    funext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hMij, hc, hw']
    conv_rhs => rw [← b.sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, mul_comm]
  have h2 : M.transpose.adjugate.mulVec w = M.det • c := by
    rw [← hw, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have h3 : M.det * c i = ∑ j, M.transpose.adjugate i j * w j := by
    have := congrFun h2 i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  rw [show algebraMap ℚ ℂ (b.repr x i) = c i from rfl, h3]
  refine IsIntegral.sum _ fun j _ =>
    IsIntegral.mul (isIntegral_adjugate_apply (fun k l => ?_) i j) (map_isIntegral_int (e j) hx)
  rw [Matrix.transpose_apply, hMij]
  exact map_isIntegral_int (e k) (hb l)

end Aux.ch2b

open Aux.ch2b

/-- **`T9`** — Marcus, Theorem 9 (p. 20).
Let `α₁, …, αₙ` be a `ℚ`-basis of `K` made of algebraic integers and `d = disc(α₁, …, αₙ)`
(an integer). Every `ℤ`-combination of the `αᵢ` is an algebraic integer; every algebraic integer
of `K` is `∑ (mᵢ/d) αᵢ` with `mᵢ ∈ ℤ` and `d ∣ mᵢ²`; and `𝓞 K` has a `ℤ`-basis of size `n`. -/
theorem T9 {K : Type*} [Field K] [NumberField K] (α : Basis (Fin (finrank ℚ K)) ℚ K)
    (hα : ∀ i, IsIntegral ℤ (α i)) :
    ∃ d : ℤ, (d : ℚ) = Algebra.discr ℚ α ∧
      (∀ m : Fin (finrank ℚ K) → ℤ, IsIntegral ℤ (∑ i, (m i : K) * α i)) ∧
      (∀ x : K, IsIntegral ℤ x →
        ∃ m : Fin (finrank ℚ K) → ℤ, x = ∑ i, ((m i : K) / d) * α i ∧ ∀ i, d ∣ m i ^ 2) ∧
      Nonempty (Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) := by
  classical
  obtain ⟨d, hd⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.discr_isIntegral ℚ hα)
  rw [eq_intCast] at hd
  refine ⟨d, hd, fun m => ?_, fun x hx => ?_,
    ⟨Module.finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank K)⟩⟩
  · exact IsIntegral.sum _ fun i _ => (isIntegral_algebraMap (x := m i)).mul (hα i)
  obtain ⟨e⟩ := nonempty_equiv_algHom K
  set M := Algebra.embeddingsMatrixReindex ℚ ℂ α e with hM
  have hδ : algebraMap ℚ ℂ (Algebra.discr ℚ α) = M.det ^ 2 :=
    Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ α e
  have hδint : IsIntegral ℤ M.det := IsIntegral.det fun k j => by
    simp only [hM, Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Equiv.refl_symm,
      Equiv.coe_refl, id_eq, Equiv.symm_symm]
    exact map_isIntegral_int _ (hα k)
  have hd0 : (d : ℚ) ≠ 0 := by
    rw [hd]
    exact Algebra.discr_not_zero_of_basis ℚ α
  have hdC : ((d : ℚ) : ℂ) = M.det ^ 2 := by
    rw [← hδ, ← hd]
    simp
  -- integrality of `d·cᵢ` and of `d·cᵢ²`, where `cᵢ` are the coordinates of `x`
  have hm : ∀ i, ∃ z : ℤ, (z : ℚ) = d * α.repr x i := fun i => by
    apply exists_int_of_isIntegral_complex
    have h := hδint.mul (isIntegral_det_mul_repr α hα e hx i)
    convert h using 1
    rw [map_mul, eq_ratCast, hdC]
    simp only [eq_ratCast]
    ring
  have hk : ∀ i, ∃ z : ℤ, (z : ℚ) = d * α.repr x i ^ 2 := fun i => by
    apply exists_int_of_isIntegral_complex
    have h := (isIntegral_det_mul_repr α hα e hx i).pow 2
    convert h using 1
    rw [map_mul, map_pow, eq_ratCast, hdC]
    simp only [eq_ratCast]
    ring
  choose m hm using hm
  choose k hk using hk
  refine ⟨m, ?_, fun i => ⟨k i, ?_⟩⟩
  · conv_lhs => rw [← α.sum_repr x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def]
    congr 1
    have : (α.repr x i : ℚ) = (m i : ℚ) / d := by
      rw [hm i]
      field_simp
    rw [this]
    simp
  · have : ((m i ^ 2 : ℤ) : ℚ) = ((d * k i : ℤ) : ℚ) := by
      push_cast
      rw [hm i, hk i]
      ring
    exact_mod_cast this

/-- **`T9.C`** — Marcus, Corollary to Theorem 9 (p. 21).
Every nonzero ideal `I` of `𝓞 K`, viewed as an additive group, is free abelian of rank
`n = [K : ℚ]`: it has a `ℤ`-basis indexed by `Fin n`. -/
theorem T9.C {K : Type*} [Field K] [NumberField K] (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    Nonempty (Basis (Fin (finrank ℚ K)) ℤ I) :=
  ⟨Ideal.selfBasis (Module.finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank K)) I hI⟩

section Triangular

open Polynomial

namespace Aux.ch2b

variable {K : Type*} [Field K] [NumberField K] {α : K}

/-- The basis `1, α, …, α^(n-1)` of `K = ℚ[α]` over `ℚ`, indexed by `Fin (finrank ℚ K)`. -/
noncomputable def powBasis (hα : Algebra.adjoin ℚ {α} = ⊤) : Basis (Fin (finrank ℚ K)) ℚ K :=
  (powerBasisOfAdjoin hα).basis

/-- The `i`-th vector of `powBasis` is `α ^ i`. -/
theorem powBasis_apply (hα : Algebra.adjoin ℚ {α} = ⊤) (i : Fin (finrank ℚ K)) :
    powBasis hα i = α ^ (i : ℕ) :=
  (powerBasisOfAdjoin hα).basis_eq_pow i

/-- The coordinates of `g(α)`, for `g ∈ ℚ[X]` of degree `< n`, are the coefficients of `g`. -/
theorem repr_aeval_of_natDegree_lt (hα : Algebra.adjoin ℚ {α} = ⊤) {g : ℚ[X]}
    (hg : g.natDegree < finrank ℚ K) (k : Fin (finrank ℚ K)) :
    (powBasis hα).repr (aeval α g) k = g.coeff k := by
  have h1 : aeval α g =
      ∑ i : Fin (finrank ℚ K), g.coeff i • powBasis hα i := by
    rw [aeval_eq_sum_range' hg, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [powBasis_apply]
  rw [h1, ← (powBasis hα).equivFun_symm_apply, ← Basis.equivFun_apply,
    LinearEquiv.apply_symm_apply]

/-- The coordinates of `α ^ j`. -/
theorem repr_pow (hα : Algebra.adjoin ℚ {α} = ⊤) (j k : Fin (finrank ℚ K)) :
    (powBasis hα).repr (α ^ (j : ℕ)) k = if j = k then 1 else 0 := by
  rw [← powBasis_apply hα, Basis.repr_self, Finsupp.single_apply]

/-- Multiplying by `α` shifts coordinates up by one, for elements whose coordinates vanish
beyond `t` with `t + 1 < n`. -/
theorem repr_mul_gen (hα : Algebra.adjoin ℚ {α} = ⊤) (y : K) {t : ℕ}
    (ht : t + 1 < finrank ℚ K)
    (hy : ∀ k : Fin (finrank ℚ K), t < (k : ℕ) → (powBasis hα).repr y k = 0) :
    (powBasis hα).repr (α * y) ⟨t + 1, ht⟩ =
        (powBasis hα).repr y ⟨t, by omega⟩ ∧
      ∀ k : Fin (finrank ℚ K), t + 1 < (k : ℕ) →
        (powBasis hα).repr (α * y) k = 0 := by
  obtain ⟨g, hgn, hgy⟩ := (powerBasisOfAdjoin hα).exists_eq_aeval y
  rw [powerBasisOfAdjoin_gen] at hgy
  subst hgy
  have hgn' : g.natDegree < finrank ℚ K := hgn
  have hcoef : ∀ k : ℕ, t < k → g.coeff k = 0 := by
    intro k hk
    by_cases hkn : k < finrank ℚ K
    · have := hy ⟨k, hkn⟩ hk
      rwa [repr_aeval_of_natDegree_lt hα hgn'] at this
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hgt : g.natDegree ≤ t := natDegree_le_iff_coeff_eq_zero.mpr fun k hk =>
    hcoef k (by exact_mod_cast hk)
  have hXg : α * aeval α g = aeval α (X * g) := by rw [map_mul, aeval_X]
  have hdeg : (X * g).natDegree < finrank ℚ K := by
    have := (natDegree_mul_le : (X * g).natDegree ≤ (X : ℚ[X]).natDegree + g.natDegree)
    rw [natDegree_X] at this
    omega
  rw [hXg]
  refine ⟨?_, fun k hk => ?_⟩
  · rw [repr_aeval_of_natDegree_lt hα hdeg, repr_aeval_of_natDegree_lt hα hgn']
    show (X * g).coeff (t + 1) = g.coeff t
    exact Polynomial.coeff_X_mul g t
  · rw [repr_aeval_of_natDegree_lt hα hdeg]
    obtain ⟨k', hk'⟩ : ∃ k', (k : ℕ) = k' + 1 := ⟨(k : ℕ) - 1, by omega⟩
    rw [hk', Polynomial.coeff_X_mul g k']
    exact hcoef k' (by omega)

/-- Coordinates of `f(α)/e` for `f ∈ ℤ[X]` of degree `< n`. -/
theorem repr_aeval_div (hα : Algebra.adjoin ℚ {α} = ⊤) {f : ℤ[X]}
    (hf : f.natDegree < finrank ℚ K) (e : ℕ) (k : Fin (finrank ℚ K)) :
    (powBasis hα).repr (aeval α f / e) k = (f.coeff k : ℚ) / e := by
  have h1 : aeval α f / (e : K) = aeval α (C ((e : ℚ)⁻¹) * f.map (algebraMap ℤ ℚ)) := by
    rw [map_mul, aeval_C, aeval_map_algebraMap, div_eq_inv_mul, map_inv₀, map_natCast]
  have hdeg : (C ((e : ℚ)⁻¹) * f.map (algebraMap ℤ ℚ)).natDegree < finrank ℚ K := by
    calc _ ≤ (f.map (algebraMap ℤ ℚ)).natDegree := natDegree_C_mul_le _ _
      _ ≤ f.natDegree := natDegree_map_le
      _ < finrank ℚ K := hf
  rw [h1, repr_aeval_of_natDegree_lt hα hdeg, coeff_C_mul, coeff_map, eq_intCast]
  ring

/-- For `f ∈ ℤ[X]` monic of degree `i < n`, the coordinates of `f(α)/e` vanish beyond `i`, and
the `i`-th one is `1/e`. -/
theorem repr_aeval_div_of_monic (hα : Algebra.adjoin ℚ {α} = ⊤) {f : ℤ[X]}
    {i : Fin (finrank ℚ K)} (hf : f.Monic) (hfi : f.natDegree = i) (e : ℕ) :
    (∀ k, i < k → (powBasis hα).repr (aeval α f / e) k = 0) ∧
      (powBasis hα).repr (aeval α f / e) i = (e : ℚ)⁻¹ := by
  have hlt : f.natDegree < finrank ℚ K := by rw [hfi]; exact i.2
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [repr_aeval_div hα hlt, coeff_eq_zero_of_natDegree_lt (by rw [hfi]; exact hk)]
    simp
  · have : f.coeff i = 1 := by
      have := hf.coeff_natDegree
      rwa [hfi] at this
    rw [repr_aeval_div hα hlt, this]
    simp

/-- Coordinates of an integer `x` with respect to a triangular integral basis `bᵢ = fᵢ(α)/dᵢ`:
if the coordinates of `x` in `1, α, …` vanish beyond `j`, so do its `b`-coordinates, and its
`j`-th coordinate is the `j`-th `b`-coordinate divided by `dⱼ`. -/
theorem triangular_repr (hα : Algebra.adjoin ℚ {α} = ⊤) (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K))
    (f : Fin (finrank ℚ K) → ℤ[X]) (d : Fin (finrank ℚ K) → ℕ) (hd : ∀ i, 0 < d i)
    (hf : ∀ i, (f i).Monic ∧ (f i).natDegree = i)
    (hb : ∀ i, ((b i : 𝓞 K) : K) = aeval α (f i) / d i) (x : 𝓞 K) (j : Fin (finrank ℚ K))
    (hx : ∀ k, j < k → (powBasis hα).repr (x : K) k = 0) :
    (∀ i, j < i → b.repr x i = 0) ∧
      (powBasis hα).repr (x : K) j = b.repr x j / d j := by
  have hcb_gt : ∀ i k, i < k → (powBasis hα).repr ((b i : 𝓞 K) : K) k = 0 := fun i k hik => by
    rw [hb]
    exact (repr_aeval_div_of_monic hα (hf i).1 (hf i).2 (d i)).1 k hik
  have hcb_eq : ∀ i, (powBasis hα).repr ((b i : 𝓞 K) : K) i = (d i : ℚ)⁻¹ := fun i => by
    rw [hb]
    exact (repr_aeval_div_of_monic hα (hf i).1 (hf i).2 (d i)).2
  have hsum : ∀ k, (powBasis hα).repr (x : K) k =
      ∑ i, (b.repr x i : ℚ) * (powBasis hα).repr ((b i : 𝓞 K) : K) k := by
    intro k
    have hx' : (x : K) = ∑ i, (b.repr x i) • ((b i : 𝓞 K) : K) := by
      conv_lhs => rw [← b.sum_repr x]
      simp only [RingOfIntegers.coe_eq_algebraMap, map_sum, map_zsmul]
    rw [hx', map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, Finsupp.smul_apply, zsmul_eq_mul]
  have hgt : ∀ i, j < i → b.repr x i = 0 := by
    suffices H : ∀ t : ℕ, ∀ i : Fin (finrank ℚ K), j < i → finrank ℚ K - (i : ℕ) ≤ t →
        b.repr x i = 0 from fun i hi => H _ i hi le_rfl
    intro t
    induction t with
    | zero =>
      intro i _ hi
      have := i.2
      omega
    | succ t ih =>
      intro i hji hi
      have h1 := hsum i
      rw [hx i hji, Finset.sum_eq_single i] at h1
      · rw [hcb_eq] at h1
        have hd0 : (d i : ℚ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (hd i).ne')
        exact_mod_cast (mul_eq_zero.mp h1.symm).resolve_right hd0
      · intro i' _ hi'
        rcases lt_or_gt_of_ne hi' with h | h
        · rw [hcb_gt i' i h, mul_zero]
        · rw [ih i' (lt_trans hji h) (by omega), Int.cast_zero, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ i) h
  refine ⟨hgt, ?_⟩
  rw [hsum j, Finset.sum_eq_single j, hcb_eq, div_eq_mul_inv]
  · intro i' _ hi'
    rcases lt_or_gt_of_ne hi' with h | h
    · rw [hcb_gt i' j h, mul_zero]
    · rw [hgt i' h, Int.cast_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- In two triangular integral bases, the denominators divide each other. -/
theorem dvd_of_triangular (hα : Algebra.adjoin ℚ {α} = ⊤)
    (b b' : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (f f' : Fin (finrank ℚ K) → ℤ[X])
    (d d' : Fin (finrank ℚ K) → ℕ) (hd : ∀ i, 0 < d i) (hd' : ∀ i, 0 < d' i)
    (hf : ∀ i, (f i).Monic ∧ (f i).natDegree = i) (hf' : ∀ i, (f' i).Monic ∧ (f' i).natDegree = i)
    (hb : ∀ i, ((b i : 𝓞 K) : K) = aeval α (f i) / d i)
    (hb' : ∀ i, ((b' i : 𝓞 K) : K) = aeval α (f' i) / d' i) (j : Fin (finrank ℚ K)) :
    d' j ∣ d j := by
  obtain ⟨h0, h1⟩ := repr_aeval_div_of_monic hα (hf' j).1 (hf' j).2 (d' j)
  obtain ⟨-, h2⟩ := triangular_repr hα b f d hd hf hb (b' j) j (by rw [hb' j]; exact h0)
  rw [hb' j, h1] at h2
  have hdj : (d j : ℚ) ≠ 0 := by exact_mod_cast (hd j).ne'
  have hd'j : (d' j : ℚ) ≠ 0 := by exact_mod_cast (hd' j).ne'
  rw [inv_eq_one_div, div_eq_div_iff hd'j hdj, one_mul] at h2
  have h3 : ((d j : ℤ) : ℚ) = ((d' j * b.repr (b' j) j : ℤ) : ℚ) := by
    push_cast
    rw [h2, mul_comm]
  exact Int.natCast_dvd_natCast.mp ⟨b.repr (b' j) j, by exact_mod_cast h3⟩

/-- For a triangular integral basis `bᵢ = fᵢ(α)/dᵢ`, the index `(𝓞 K : ℤ[α])` is `∏ dᵢ`. -/
theorem card_quot_eq_prod (α : 𝓞 K) (hα : Algebra.adjoin ℚ {(α : K)} = ⊤)
    (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (f : Fin (finrank ℚ K) → ℤ[X])
    (d : Fin (finrank ℚ K) → ℕ) (hd : ∀ i, 0 < d i)
    (hf : ∀ i, (f i).Monic ∧ (f i).natDegree = i)
    (hb : ∀ i, ((b i : 𝓞 K) : K) = aeval (α : K) (f i) / d i) :
    Nat.card (𝓞 K ⧸ Subalgebra.toSubmodule (Algebra.adjoin ℤ {α})) = ∏ i, d i := by
  classical
  have hαi : IsIntegral ℤ α := RingOfIntegers.isIntegral α
  have hdim : (minpoly ℤ α).natDegree = finrank ℚ K := by
    have h1 : minpoly ℤ (α : K) = minpoly ℤ α :=
      minpoly.algebraMap_eq (B' := K) RingOfIntegers.coe_injective α
    have h2 : minpoly ℚ (α : K) = (minpoly ℤ (α : K)).map (algebraMap ℤ ℚ) :=
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (RingOfIntegers.isIntegral_coe α)
    have h3 : (minpoly ℚ (α : K)).natDegree = finrank ℚ K :=
      (powerBasisOfAdjoin hα).natDegree_minpoly
    rw [← h1, ← (minpoly.monic (RingOfIntegers.isIntegral_coe α)).natDegree_map
      (algebraMap ℤ ℚ), ← h2, h3]
  let pbZ := Algebra.adjoin.powerBasis' hαi
  let bN : Basis (Fin (finrank ℚ K)) ℤ (Subalgebra.toSubmodule (Algebra.adjoin ℤ {α})) :=
    (pbZ.basis.reindex (finCongr hdim)).map (Subalgebra.toSubmoduleEquiv _).symm
  have hbN : ((↑) ∘ bN : Fin (finrank ℚ K) → 𝓞 K) =
      fun j : Fin (finrank ℚ K) => α ^ (j : ℕ) := by
    funext j
    show (((pbZ.basis.reindex (finCongr hdim)) j : Algebra.adjoin ℤ {α}) : 𝓞 K) = α ^ (j : ℕ)
    rw [Basis.reindex_apply, PowerBasis.basis_eq_pow, Algebra.adjoin.powerBasis'_gen,
      SubmonoidClass.coe_pow]
    rfl
  have key := Submodule.natAbs_det_basis_change b
    (Subalgebra.toSubmodule (Algebra.adjoin ℤ {α})) bN
  rw [hbN, Basis.det_apply] at key
  rw [← key]
  have hpow : ∀ j : ℕ, ((α ^ j : 𝓞 K) : K) = (α : K) ^ j := fun j =>
    map_pow (algebraMap (𝓞 K) K) α j
  have hrepr : ∀ j : Fin (finrank ℚ K), (∀ i, j < i → b.repr (α ^ (j : ℕ)) i = 0) ∧
      (powBasis hα).repr ((α ^ (j : ℕ) : 𝓞 K) : K) j = b.repr (α ^ (j : ℕ)) j / d j := by
    intro j
    refine triangular_repr hα b f d hd hf hb _ j fun k hk => ?_
    rw [hpow, repr_pow hα, ite_eq_right hk.ne]
  rw [Matrix.det_of_isUpperTriangular]
  · rw [Int.natAbs_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Basis.toMatrix_apply]
    have h := (hrepr j).2
    rw [hpow, repr_pow hα, ite_eq_left rfl] at h
    have hdj : (d j : ℚ) ≠ 0 := by exact_mod_cast (hd j).ne'
    rw [eq_div_iff hdj, one_mul] at h
    have : b.repr (α ^ (j : ℕ)) j = d j := by exact_mod_cast h.symm
    rw [this, Int.natAbs_natCast]
  · intro i j hij
    rw [Basis.toMatrix_apply]
    exact (hrepr j).1 i hij

/-- A subgroup of `ℚ` containing `1` and contained in `(1/D)ℤ` (`D ≠ 0`) is `(1/e)ℤ` for some
positive integer `e`. -/
theorem exists_inv_nat_generator (L : AddSubgroup ℚ) (h1 : (1 : ℚ) ∈ L) {D : ℤ} (hD : D ≠ 0)
    (hL : ∀ q ∈ L, ∃ m : ℤ, q = m / D) :
    ∃ e : ℕ, 0 < e ∧ ((e : ℚ)⁻¹) ∈ L ∧ ∀ q ∈ L, ∃ m : ℤ, q = m / e := by
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  let φ : ℤ →+ ℚ := (AddMonoidHom.mulRight ((D : ℚ)⁻¹)).comp (Int.castAddHom ℚ)
  have hφ : ∀ m : ℤ, φ m = m / D := fun m => by simp [φ, div_eq_mul_inv]
  let I : Ideal ℤ := (L.comap φ).toIntSubmodule
  obtain ⟨a, ha⟩ := Submodule.IsPrincipal.principal I
  have hmem : ∀ m : ℤ, (m : ℚ) / D ∈ L ↔ ∃ s : ℤ, s * a = m := by
    intro m
    have h : m ∈ I ↔ (m : ℚ) / D ∈ L := by
      show m ∈ L.comap φ ↔ _
      rw [AddSubgroup.mem_comap, hφ]
    rw [← h, ha, Submodule.mem_span_singleton]
    simp only [smul_eq_mul]
  obtain ⟨s, hs⟩ := (hmem D).mp (by rw [div_self hDq]; exact h1)
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hD (by rw [← hs, zero_mul])
  have ha0 : (a : ℚ) ≠ 0 := by
    intro h
    have : a = 0 := by exact_mod_cast h
    exact hD (by rw [← hs, this, mul_zero])
  have hsq : (s : ℚ) ≠ 0 := by exact_mod_cast hs0
  have hdiv : ∀ t : ℤ, ((t * a : ℤ) : ℚ) / D = t / s := by
    intro t
    rw [← hs]
    push_cast
    field_simp
  have hsa : (s : ℚ)⁻¹ ∈ L := by
    have haL := (hmem a).mpr ⟨1, one_mul a⟩
    have := hdiv 1
    rw [one_mul] at this
    rwa [this, Int.cast_one, one_div] at haL
  have hcases : ((s.natAbs : ℕ) : ℚ) = s ∨ ((s.natAbs : ℕ) : ℚ) = -s := by
    simp only [Nat.cast_natAbs, Int.cast_abs]
    exact abs_choice _
  refine ⟨s.natAbs, Int.natAbs_pos.mpr hs0, ?_, fun q hq => ?_⟩
  · rcases hcases with h | h
    · rw [h]
      exact hsa
    · rw [h, inv_neg]
      exact L.neg_mem hsa
  · obtain ⟨m, rfl⟩ := hL q hq
    obtain ⟨t, rfl⟩ := (hmem m).mp hq
    rw [hdiv]
    rcases hcases with h | h
    · exact ⟨t, by rw [h]⟩
    · exact ⟨-t, by rw [h]; push_cast; rw [neg_div_neg_eq]⟩


/-- An element whose coordinates vanish beyond index `0` is rational. -/
theorem eq_algebraMap_of_repr (hα : Algebra.adjoin ℚ {α} = ⊤) (y : K) (h0 : 0 < finrank ℚ K)
    (hy : ∀ k : Fin (finrank ℚ K), 0 < (k : ℕ) → (powBasis hα).repr y k = 0) :
    y = algebraMap ℚ K ((powBasis hα).repr y ⟨0, h0⟩) := by
  conv_lhs => rw [← (powBasis hα).sum_repr y]
  rw [Finset.sum_eq_single ⟨0, h0⟩, powBasis_apply, pow_zero, Algebra.smul_def, mul_one]
  · intro k _ hk
    rw [hy k (Nat.pos_of_ne_zero fun h => hk (Fin.ext h)), zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- An element of `ℤ[α]` whose coordinates vanish beyond `t`, with `t`-th coordinate `1`, is
`f(α)` for a monic `f ∈ ℤ[X]` of degree `t`. -/
theorem exists_monic_of_mem_adjoin (hα : Algebra.adjoin ℚ {α} = ⊤) (hαi : IsIntegral ℤ α)
    {y : K} (hy : y ∈ Algebra.adjoin ℤ {α}) (t : Fin (finrank ℚ K))
    (hgt : ∀ k, t < k → (powBasis hα).repr y k = 0) (ht : (powBasis hα).repr y t = 1) :
    ∃ f : ℤ[X], f.Monic ∧ f.natDegree = t ∧ aeval α f = y := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨g, hg⟩ := hy
  replace hg : aeval α g = y := hg
  subst hg
  have hq : (minpoly ℤ α).Monic := minpoly.monic hαi
  have hqdeg : (minpoly ℤ α).natDegree = finrank ℚ K := by
    rw [← hq.natDegree_map (algebraMap ℤ ℚ),
      ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hαi]
    exact (powerBasisOfAdjoin hα).natDegree_minpoly
  have hq1 : minpoly ℤ α ≠ 1 := minpoly.ne_one ℤ α
  have hfe : aeval α (g %ₘ minpoly ℤ α) = aeval α g :=
    aeval_modByMonic_eq_self_of_root (minpoly.aeval ℤ α)
  have hfdeg : (g %ₘ minpoly ℤ α).natDegree < finrank ℚ K := by
    rw [← hqdeg]
    exact natDegree_modByMonic_lt g hq hq1
  have hcoef : ∀ k : Fin (finrank ℚ K),
      (((g %ₘ minpoly ℤ α).coeff k : ℤ) : ℚ) = (powBasis hα).repr (aeval α g) k := by
    intro k
    have hdeg' : ((g %ₘ minpoly ℤ α).map (algebraMap ℤ ℚ)).natDegree < finrank ℚ K :=
      lt_of_le_of_lt natDegree_map_le hfdeg
    rw [← hfe, ← aeval_map_algebraMap ℚ, repr_aeval_of_natDegree_lt hα hdeg', coeff_map,
      eq_intCast]
  have hle : (g %ₘ minpoly ℤ α).natDegree ≤ t := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
    have hN' : (t : ℕ) < N := by exact_mod_cast hN
    by_cases hNn : N < finrank ℚ K
    · have h := hcoef ⟨N, hNn⟩
      rw [hgt ⟨N, hNn⟩ hN'] at h
      exact_mod_cast h
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hct : (g %ₘ minpoly ℤ α).coeff t = 1 := by
    have h := hcoef t
    rw [ht] at h
    exact_mod_cast h
  have hnat : (g %ₘ minpoly ℤ α).natDegree = t :=
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hct]; exact one_ne_zero)
  refine ⟨g %ₘ minpoly ℤ α, ?_, hnat, hfe⟩
  rw [Monic, leadingCoeff, hnat, hct]

/-- Existence of a triangular integral basis `bᵢ = fᵢ(α)/dᵢ`. -/
theorem exists_triangular_basis (α : 𝓞 K) (hα : Algebra.adjoin ℚ {(α : K)} = ⊤) :
    ∃ (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (f : Fin (finrank ℚ K) → ℤ[X])
      (d : Fin (finrank ℚ K) → ℕ), (∀ i, 0 < d i) ∧ (∀ i, (f i).Monic ∧ (f i).natDegree = i) ∧
      (∀ i, ((b i : 𝓞 K) : K) = aeval (α : K) (f i) / d i) ∧ (∀ i j, i ≤ j → d i ∣ d j) ∧
      (∀ i : Fin (finrank ℚ K), (i : ℕ) = 0 → d i = 1) := by
  classical
  have hpow : ∀ j : ℕ, ((α ^ j : 𝓞 K) : K) = (α : K) ^ j := fun j =>
    map_pow (algebraMap (𝓞 K) K) α j
  have hcadd : ∀ (x y : 𝓞 K) k, (powBasis hα).repr ((x + y : 𝓞 K) : K) k =
      (powBasis hα).repr (x : K) k + (powBasis hα).repr (y : K) k := by
    intro x y k
    rw [show ((x + y : 𝓞 K) : K) = (x : K) + (y : K) from map_add (algebraMap (𝓞 K) K) x y,
      map_add, Finsupp.add_apply]
  have hczsmul : ∀ (m : ℤ) (x : 𝓞 K) k, (powBasis hα).repr ((m • x : 𝓞 K) : K) k =
      m * (powBasis hα).repr (x : K) k := by
    intro m x k
    rw [show ((m • x : 𝓞 K) : K) = m • (x : K) from map_zsmul (algebraMap (𝓞 K) K) m x,
      map_zsmul, Finsupp.smul_apply, zsmul_eq_mul]
  -- the denominator bound from Theorem 9
  obtain ⟨D, hD0, hD⟩ : ∃ D : ℤ, D ≠ 0 ∧
      ∀ x : 𝓞 K, ∀ k, ∃ m : ℤ, (powBasis hα).repr (x : K) k = m / D := by
    have hint : ∀ i, IsIntegral ℤ (powBasis hα i) := fun i => by
      rw [powBasis_apply]
      exact (RingOfIntegers.isIntegral_coe α).pow _
    obtain ⟨D, hDdisc, -, hrep, -⟩ := Marcus.T9 (powBasis hα) hint
    refine ⟨D, fun h0 => ?_, fun x k => ?_⟩
    · rw [h0, Int.cast_zero] at hDdisc
      exact Algebra.discr_not_zero_of_basis ℚ (powBasis hα) hDdisc.symm
    · obtain ⟨m, hm, -⟩ := hrep x (RingOfIntegers.isIntegral_coe x)
      refine ⟨m k, ?_⟩
      have : (x : K) = (powBasis hα).equivFun.symm (fun i => (m i : ℚ) / D) := by
        rw [hm, Basis.equivFun_symm_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, map_div₀, map_intCast, map_intCast]
      rw [this, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  -- each level `t` has a least denominator `d t`, attained by some `θ t`
  have hlev : ∀ t : Fin (finrank ℚ K), ∃ e : ℕ, ∃ θ : 𝓞 K, 0 < e ∧
      (∀ k, t < k → (powBasis hα).repr (θ : K) k = 0) ∧
      (powBasis hα).repr (θ : K) t = (e : ℚ)⁻¹ ∧
      ∀ x : 𝓞 K, (∀ k, t < k → (powBasis hα).repr (x : K) k = 0) →
        ∃ m : ℤ, (powBasis hα).repr (x : K) t = m / e := by
    intro t
    let L : AddSubgroup ℚ :=
      { carrier := {q | ∃ x : 𝓞 K, (∀ k, t < k → (powBasis hα).repr (x : K) k = 0) ∧
          (powBasis hα).repr (x : K) t = q}
        add_mem' := by
          rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
          exact ⟨x + y, fun k hk => by rw [hcadd, hx k hk, hy k hk, add_zero], hcadd x y t⟩
        zero_mem' := ⟨0, fun k _ => by simp, by simp⟩
        neg_mem' := by
          rintro _ ⟨x, hx, rfl⟩
          refine ⟨-x, fun k hk => ?_, ?_⟩
          · have := hczsmul (-1) x k
            rw [neg_one_zsmul] at this
            rw [this, hx k hk, mul_zero]
          · have := hczsmul (-1) x t
            rw [neg_one_zsmul] at this
            rw [this]
            simp }
    have h1 : (1 : ℚ) ∈ L := ⟨α ^ (t : ℕ), fun k hk => by
        rw [hpow, repr_pow hα]
        simp [hk.ne], by
        rw [hpow, repr_pow hα]
        simp⟩
    obtain ⟨e, he, heL, hgen⟩ := exists_inv_nat_generator L h1 hD0
      (fun q ⟨x, _, hq⟩ => by rw [← hq]; exact hD x t)
    obtain ⟨θ, hθ, hθt⟩ := heL
    exact ⟨e, θ, he, hθ, hθt, fun x hx => hgen _ ⟨x, hx, rfl⟩⟩
  choose d θ hdpos hθS hθt hgen using hlev
  -- `α θₜ` sits at level `t + 1` with leading coordinate `1/dₜ`
  have hθmul : ∀ (t : ℕ) (ht : t + 1 < finrank ℚ K),
      (powBasis hα).repr ((α * θ ⟨t, by omega⟩ : 𝓞 K) : K) ⟨t + 1, ht⟩ =
          (d ⟨t, by omega⟩ : ℚ)⁻¹ ∧
        ∀ k : Fin (finrank ℚ K), t + 1 < (k : ℕ) →
          (powBasis hα).repr ((α * θ ⟨t, by omega⟩ : 𝓞 K) : K) k = 0 := by
    intro t ht
    have hcoe : ((α * θ ⟨t, by omega⟩ : 𝓞 K) : K) = (α : K) * (θ ⟨t, by omega⟩ : K) :=
      map_mul (algebraMap (𝓞 K) K) _ _
    obtain ⟨h1, h2⟩ := repr_mul_gen hα (θ ⟨t, by omega⟩ : K) ht (fun k hk => hθS _ k hk)
    rw [hcoe]
    exact ⟨h1.trans (hθt _), h2⟩
  have hdvd_succ : ∀ (t : ℕ) (ht : t + 1 < finrank ℚ K), d ⟨t, by omega⟩ ∣ d ⟨t + 1, ht⟩ := by
    intro t ht
    obtain ⟨h1, h2⟩ := hθmul t ht
    obtain ⟨m, hm⟩ := hgen ⟨t + 1, ht⟩ (α * θ ⟨t, by omega⟩) h2
    rw [h1] at hm
    have hdt : (d ⟨t, by omega⟩ : ℚ) ≠ 0 := by exact_mod_cast (hdpos _).ne'
    have hdt1 : (d ⟨t + 1, ht⟩ : ℚ) ≠ 0 := by exact_mod_cast (hdpos _).ne'
    rw [inv_eq_one_div, div_eq_div_iff hdt hdt1, one_mul] at hm
    have h3 : ((d ⟨t + 1, ht⟩ : ℤ) : ℚ) = ((d ⟨t, by omega⟩ * m : ℤ) : ℚ) := by
      push_cast
      rw [hm, mul_comm]
    exact Int.natCast_dvd_natCast.mp ⟨m, by exact_mod_cast h3⟩
  have hdvd : ∀ i j : Fin (finrank ℚ K), i ≤ j → d i ∣ d j := by
    intro i j hij
    have hij' : (i : ℕ) ≤ j := hij
    obtain ⟨m, hm⟩ : ∃ m, (j : ℕ) = i + m := ⟨j - i, by omega⟩
    induction m generalizing j with
    | zero =>
      have : j = i := Fin.ext (by omega)
      rw [this]
    | succ m ih =>
      have hj := j.2
      have hlt : (i : ℕ) + m < finrank ℚ K := by omega
      have h1 := ih ⟨i + m, hlt⟩ (by rw [Fin.le_def]; simp) (by simp) rfl
      have h2 := hdvd_succ (i + m) (by omega)
      have : j = ⟨i + m + 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [this]
      exact h1.trans h2
  -- `dₜ x ∈ ℤ[α]` for every integer `x` at level `t`
  have hP : ∀ (t : ℕ) (ht : t < finrank ℚ K) (x : 𝓞 K),
      (∀ k : Fin (finrank ℚ K), t < (k : ℕ) → (powBasis hα).repr (x : K) k = 0) →
      (d ⟨t, ht⟩ : K) * x ∈ Algebra.adjoin ℤ {(α : K)} := by
    intro t
    induction t with
    | zero =>
      intro ht x hx
      obtain ⟨m, hm⟩ := hgen ⟨0, ht⟩ x hx
      have hxeq := eq_algebraMap_of_repr hα (x : K) ht hx
      rw [hm] at hxeq
      have hd0 : (d ⟨0, ht⟩ : K) ≠ 0 := by exact_mod_cast (hdpos _).ne'
      have : (d ⟨0, ht⟩ : K) * x = (m : K) := by
        rw [hxeq, map_div₀, map_intCast, map_natCast]
        field_simp
      rw [this]
      exact intCast_mem _ m
    | succ t ih =>
      intro ht x hx
      obtain ⟨e, he⟩ := hdvd_succ t ht
      obtain ⟨h1, h2⟩ := hθmul t ht
      obtain ⟨m, hm⟩ := hgen ⟨t + 1, ht⟩ x hx
      have hdt : (d ⟨t, by omega⟩ : ℚ) ≠ 0 := by exact_mod_cast (hdpos _).ne'
      have he0 : (e : ℚ) ≠ 0 := by
        have := hdpos ⟨t + 1, ht⟩
        rw [he] at this
        exact_mod_cast (Nat.pos_of_mul_pos_left this).ne'
      set w : 𝓞 K := (e : ℤ) • x + (-m) • (α * θ ⟨t, by omega⟩) with hw_def
      have hw : ∀ k : Fin (finrank ℚ K), t < (k : ℕ) → (powBasis hα).repr (w : K) k = 0 := by
        intro k hk
        rw [hw_def, hcadd, hczsmul, hczsmul]
        rcases Nat.lt_or_ge (t + 1) k with hk' | hk'
        · rw [hx k hk', h2 k hk', mul_zero, mul_zero, add_zero]
        · have hkeq : k = ⟨t + 1, ht⟩ := Fin.ext (by simp; omega)
          rw [hkeq, hm, h1, he]
          push_cast
          field_simp
          ring
      have hwK : ((w : 𝓞 K) : K) = (e : K) * (x : K) - (m : K) * ((α : K) * (θ ⟨t, by omega⟩ : K)) := by
        rw [hw_def]
        simp only [RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, zsmul_eq_mul, map_intCast,
          Int.cast_natCast, map_natCast, Int.cast_neg, map_neg]
        ring
      have hfinal : (d ⟨t + 1, ht⟩ : K) * x = (d ⟨t, by omega⟩ : K) * w +
          (m : K) * (α : K) * ((d ⟨t, by omega⟩ : K) * θ ⟨t, by omega⟩) := by
        rw [hwK, he]
        push_cast
        ring
      rw [hfinal]
      refine add_mem (ih (by omega) w hw) (mul_mem (mul_mem (intCast_mem _ m)
        (Algebra.subset_adjoin rfl)) (ih (by omega) _ fun k hk => hθS _ k hk))
  -- the `θₜ` span `𝓞 K` over `ℤ`
  have hspan : ∀ (s : ℕ) (x : 𝓞 K),
      (∀ k : Fin (finrank ℚ K), s ≤ (k : ℕ) → (powBasis hα).repr (x : K) k = 0) →
      x ∈ Submodule.span ℤ (Set.range θ) := by
    intro s
    induction s with
    | zero =>
      intro x hx
      have hx0 : (x : K) = 0 := by
        apply (powBasis hα).repr.injective
        ext k
        rw [hx k (Nat.zero_le _), map_zero, Finsupp.zero_apply]
      have : x = 0 := RingOfIntegers.coe_injective (by
        rw [← RingOfIntegers.coe_eq_algebraMap, hx0, map_zero])
      rw [this]
      exact zero_mem _
    | succ s ih =>
      intro x hx
      by_cases hs : s < finrank ℚ K
      · obtain ⟨m, hm⟩ := hgen ⟨s, hs⟩ x (fun k hk => hx k hk)
        have hy : ∀ k : Fin (finrank ℚ K), s ≤ (k : ℕ) →
            (powBasis hα).repr ((x + (-m) • θ ⟨s, hs⟩ : 𝓞 K) : K) k = 0 := by
          intro k hk
          rw [hcadd, hczsmul]
          rcases Nat.lt_or_ge s k with hk' | hk'
          · rw [hx k hk', hθS ⟨s, hs⟩ k hk', mul_zero, add_zero]
          · have hkeq : k = ⟨s, hs⟩ := Fin.ext (by simp; omega)
            have hds : (d ⟨s, hs⟩ : ℚ) ≠ 0 := by exact_mod_cast (hdpos _).ne'
            rw [hkeq, hm, hθt]
            push_cast
            field_simp
            ring
        have hxe : x = (x + (-m) • θ ⟨s, hs⟩) + m • θ ⟨s, hs⟩ := by
          rw [neg_smul]
          abel
        rw [hxe]
        exact add_mem (ih _ hy) (Submodule.smul_mem _ m (Submodule.subset_span ⟨_, rfl⟩))
      · exact ih x (fun k hk => hx k (by have := k.2; omega))
  -- the `θₜ` are linearly independent over `ℤ`
  have hli : LinearIndependent ℤ θ := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hrep : ∀ k, ∑ i, (g i : ℚ) * (powBasis hα).repr (θ i : K) k = 0 := by
      intro k
      have h := congrArg (fun z : 𝓞 K => (powBasis hα).repr (z : K) k) hg
      simp only [RingOfIntegers.coe_eq_algebraMap, map_sum, map_zsmul, map_zero,
        Finsupp.zero_apply] at h
      rw [Finsupp.finsetSum_apply] at h
      rw [← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.smul_apply, zsmul_eq_mul]
    suffices H : ∀ t : ℕ, ∀ i : Fin (finrank ℚ K), finrank ℚ K - (i : ℕ) ≤ t → g i = 0 from
      fun i => H _ i le_rfl
    intro t
    induction t with
    | zero =>
      intro i hi
      have := i.2
      omega
    | succ t ih =>
      intro i hi
      have h1 := hrep i
      rw [Finset.sum_eq_single i] at h1
      · rw [hθt] at h1
        have hd0 : (d i : ℚ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (hdpos i).ne')
        exact_mod_cast (mul_eq_zero.mp h1).resolve_right hd0
      · intro i' _ hi'
        rcases lt_or_gt_of_ne hi' with h | h
        · rw [hθS i' i h, mul_zero]
        · rw [ih i' (by omega), Int.cast_zero, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ i) h
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range θ) := fun x _ =>
    hspan (finrank ℚ K) x (fun k hk => absurd k.2 (by omega))
  -- the numerators `dₜ θₜ = fₜ(α)`
  have hf : ∀ i : Fin (finrank ℚ K), ∃ f : ℤ[X], f.Monic ∧ f.natDegree = i ∧
      aeval (α : K) f = (d i : K) * θ i := by
    intro i
    have hmem : (d i : K) * θ i ∈ Algebra.adjoin ℤ {(α : K)} := hP i i.2 (θ i) (hθS i)
    have hsmul : (d i : K) * (θ i : K) = (d i : ℚ) • (θ i : K) := by
      rw [Algebra.smul_def, map_natCast]
    have hdi : (d i : ℚ) ≠ 0 := by exact_mod_cast (hdpos i).ne'
    refine exists_monic_of_mem_adjoin hα (RingOfIntegers.isIntegral_coe α) hmem i
      (fun k hk => ?_) ?_
    · rw [hsmul, map_smul, Finsupp.smul_apply, hθS i k hk, smul_zero]
    · rw [hsmul, map_smul, Finsupp.smul_apply, hθt, smul_eq_mul, mul_inv_cancel₀ hdi]
  choose f hfm hfdeg hfeval using hf
  have hd0 : ∀ i : Fin (finrank ℚ K), (i : ℕ) = 0 → d i = 1 := by
    intro i hi
    have hf1 : f i = 1 := eq_one_of_monic_natDegree_zero (hfm i) (by rw [hfdeg i, hi])
    have h := hfeval i
    rw [hf1, map_one] at h
    have hdi : (d i : K) ≠ 0 := by exact_mod_cast (hdpos i).ne'
    have hθi : (θ i : K) = algebraMap ℚ K ((d i : ℚ)⁻¹) := by
      rw [map_inv₀, map_natCast]
      field_simp
      rw [mul_comm, ← h]
    have hint : IsIntegral ℤ ((d i : ℚ)⁻¹) := by
      have h' : IsIntegral ℤ (θ i : K) := RingOfIntegers.isIntegral_coe (θ i)
      rw [hθi] at h'
      exact isIntegral_algebraMap_iff.mp h'
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    have h1 : (z : ℚ) * d i = 1 := by
      rw [← eq_intCast (algebraMap ℤ ℚ), hz]
      exact inv_mul_cancel₀ (by exact_mod_cast (hdpos i).ne')
    have h2 : z * (d i : ℤ) = 1 := by exact_mod_cast h1
    have h3 : (d i : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) ⟨z, by rw [mul_comm, h2]⟩
    exact_mod_cast h3
  refine ⟨Basis.mk hli hsp, f, d, hdpos, fun i => ⟨hfm i, hfdeg i⟩, fun i => ?_, hdvd, hd0⟩
  have hdi : (d i : K) ≠ 0 := by exact_mod_cast (hdpos i).ne'
  rw [Basis.mk_apply, hfeval i, mul_div_cancel_left₀ _ hdi]

end Aux.ch2b

/-- **`T13`** — Marcus, Theorem 13 (p. 27).
Let `α ∈ 𝓞 K` have degree `n = [K : ℚ]` (i.e. `ℚ[α] = K`). Then `𝓞 K` has an integral basis
`1, f₁(α)/d₁, …, f_{n-1}(α)/d_{n-1}` with `fᵢ ∈ ℤ[X]` monic of degree `i`, `dᵢ > 0` and
`d₁ ∣ d₂ ∣ ⋯ ∣ d_{n-1}`; the `dᵢ` are the same for every such basis, and
`(𝓞 K : ℤ[α]) = d₁ ⋯ d_{n-1}`. Index `0` carries `f₀ = 1`, `d₀ = 1`. -/
theorem T13 {K : Type*} [Field K] [NumberField K] (α : 𝓞 K)
    (hα : Algebra.adjoin ℚ {(α : K)} = ⊤) :
    ∃ d : Fin (finrank ℚ K) → ℕ, (∀ i, 0 < d i) ∧
      (∀ i : Fin (finrank ℚ K), (i : ℕ) = 0 → d i = 1) ∧ (∀ i j, i ≤ j → d i ∣ d j) ∧
      (∃ (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (f : Fin (finrank ℚ K) → ℤ[X]),
        (∀ i, (f i).Monic ∧ (f i).natDegree = i) ∧
        (∀ i, ((b i : 𝓞 K) : K) = aeval (α : K) (f i) / d i) ∧
        ∀ i : Fin (finrank ℚ K), (i : ℕ) = 0 → b i = 1) ∧
      (∀ (b' : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (f' : Fin (finrank ℚ K) → ℤ[X])
          (d' : Fin (finrank ℚ K) → ℕ), (∀ i, 0 < d' i) →
          (∀ i, (f' i).Monic ∧ (f' i).natDegree = i) →
          (∀ i, ((b' i : 𝓞 K) : K) = aeval (α : K) (f' i) / d' i) → d' = d) ∧
      Nat.card (𝓞 K ⧸ Subalgebra.toSubmodule (Algebra.adjoin ℤ {α})) = ∏ i, d i := by
  obtain ⟨b, f, d, hd, hf, hb, hdvd, hd0⟩ := exists_triangular_basis α hα
  refine ⟨d, hd, hd0, hdvd, ⟨b, f, hf, hb, fun i hi => ?_⟩, fun b' f' d' hd' hf' hb' => ?_,
    card_quot_eq_prod α hα b f d hd hf hb⟩
  · have hf1 : f i = 1 := eq_one_of_monic_natDegree_zero (hf i).1 (by rw [(hf i).2, hi])
    apply RingOfIntegers.coe_injective
    rw [map_one, ← RingOfIntegers.coe_eq_algebraMap, hb i, hf1, map_one, hd0 i hi, Nat.cast_one,
      div_one]
  · funext j
    exact Nat.dvd_antisymm (dvd_of_triangular hα b b' f f' d d' hd hd' hf hf' hb hb' j)
      (dvd_of_triangular hα b' b f' f d' d hd' hd hf' hf hb' hb j)

end Triangular

end Marcus
