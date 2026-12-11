import Mathlib
import TauCeti.NumberTheory.NumberField.Discriminant.OfIntegralBasis

/-!
# Marcus, *Number Fields*, Chapter 2 — definitions

Correspondence theorems for Definitions [2.D1]–[2.D3] and [2.D6]–[2.D10] (Marcus, pp. 9–27). Each
identifies the Mathlib/TauCeti object used in this formalization with Marcus's definition; the
pure cubic fields of [2.D10] have no upstream counterpart and are defined here.
Definitions [2.D4] and [2.D5] are treated in `Marcus/Ch2/Cyclotomic.lean` and
`Marcus/Ch2/TraceNorm.lean`, and [2.D11] in `Marcus/Ch2/Quadratic.lean`.
-/

open Polynomial NumberField

namespace Marcus

namespace Aux.ch2a

/-- A subgroup of full rank in a free abelian group of finite rank has finite index. -/
theorem finite_quotient_of_finrank_eq {M : Type*} [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] (H : Submodule ℤ M) (hH : Module.finrank ℤ H = Module.finrank ℤ M) :
    Finite (M ⧸ H) ∧ H.cardQuot = Nat.card (M ⧸ H) ∧ H.cardQuot ≠ 0 := by
  have hfin : Finite (M ⧸ H) := Submodule.finiteQuotientOfFreeOfRankEq H hH
  have hfin' : Finite (M ⧸ H.toAddSubgroup) := hfin
  exact ⟨hfin, Submodule.cardQuot_apply H, AddSubgroup.index_ne_zero_of_finite⟩

/-- For a field `L` embedded in `ℂ` by `τ`, the image of `𝓞 L` is `τ(L) ∩ 𝔸`. -/
theorem range_ringOfIntegers {L : Type*} [Field L] (τ : L →+* ℂ) :
    Set.range (fun x : 𝓞 L => τ x) = {α : ℂ | IsIntegral ℤ α} ∩ Set.range τ := by
  ext α
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(isIntegral_algHom_iff τ.toIntAlgHom τ.injective).mpr (RingOfIntegers.isIntegral_coe x),
      x, rfl⟩
  · rintro ⟨hα, x, rfl⟩
    exact ⟨⟨x, (isIntegral_algHom_iff τ.toIntAlgHom τ.injective).mp hα⟩, rfl⟩

/-- The product over ordered pairs `i ≠ j` regrouped over unordered pairs `r < s`. -/
theorem prod_ne_eq_prod_lt {R : Type*} [CommMonoid R] {n : ℕ} (g : Fin n → Fin n → R) :
    ∏ j, ∏ i ∈ Finset.univ.erase j, g j i = ∏ r, ∏ s ∈ Finset.Ioi r, (g r s * g s r) := by
  have h1 : ∀ j : Fin n, ∏ i ∈ Finset.univ.erase j, g j i =
      (∏ i ∈ Finset.Iio j, g j i) * ∏ i ∈ Finset.Ioi j, g j i := by
    intro j
    have hsplit : Finset.univ.erase j = Finset.Iio j ∪ Finset.Ioi j := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Iio,
        Finset.mem_Ioi]
      exact ⟨fun h => lt_or_gt_of_ne h, fun h => h.elim ne_of_lt ne_of_gt⟩
    have hdisj : Disjoint (Finset.Iio j) (Finset.Ioi j) :=
      Finset.disjoint_left.mpr fun i h1 h2 =>
        lt_asymm (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2)
    rw [hsplit, Finset.prod_union hdisj]
  simp only [h1, Finset.prod_mul_distrib]
  rw [mul_comm]
  congr 1
  exact Finset.prod_comm' fun x y => by simp

/-- `∑_{r < n} #{s : r < s < n} = n (n - 1) / 2`. -/
theorem sum_card_Ioi (n : ℕ) : ∑ r : Fin n, (Finset.Ioi r).card = n * (n - 1) / 2 := by
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => n - 1 - i) n, Finset.sum_range_reflect (fun j => j) n,
    Finset.sum_range_id]

end Aux.ch2a

open Aux.ch2a

/-- **`C2.D1`** — Marcus, Definition [2.D1] (p. 9).
A subfield `F ⊆ ℂ` is a number field (Mathlib's `NumberField F`) iff `[F : ℚ]` is finite; and every
abstract number field `K` (convention G1) is ring-isomorphic to a subfield of `ℂ` of the same
finite degree. -/
theorem C2.D1 (K : Type*) [Field K] [NumberField K] :
    (∀ F : Subfield ℂ, NumberField F ↔ FiniteDimensional ℚ F) ∧
      ∃ F : Subfield ℂ, FiniteDimensional ℚ F ∧ Module.finrank ℚ F = Module.finrank ℚ K ∧
        Nonempty (K ≃+* F) := by
  refine ⟨fun F => ⟨fun h => h.to_finiteDimensional, fun h => NumberField.mk⟩, ?_⟩
  obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := inferInstance
  let e : K ≃ₐ[ℚ] σ.fieldRange := σ.rangeRestrictFieldEquiv.toRatAlgEquiv
  exact ⟨σ.fieldRange, e.toLinearEquiv.finiteDimensional, e.toLinearEquiv.finrank_eq.symm,
    ⟨σ.rangeRestrictFieldEquiv⟩⟩

/-- **`C2.D2`** — Marcus, Definition [2.D2] (p. 9).
`α ∈ ℂ` is integral over `ℤ` (Mathlib's `IsIntegral ℤ α`) iff it is a root of a monic polynomial
over `ℤ`; for a subfield `F ⊆ ℂ`, `𝓞 F` is `F ∩ 𝔸`; and for any field `K` with an embedding
`σ : K → ℂ`, `σ(𝓞 K) = σ(K) ∩ 𝔸`. -/
theorem C2.D2 (K : Type*) [Field K] (σ : K →+* ℂ) :
    (∀ α : ℂ, IsIntegral ℤ α ↔ ∃ f : ℤ[X], f.Monic ∧ aeval α f = 0) ∧
      (∀ F : Subfield ℂ,
        Set.range (fun x : 𝓞 F => ((x : F) : ℂ)) = {α : ℂ | IsIntegral ℤ α} ∩ (F : Set ℂ)) ∧
      Set.range (fun x : 𝓞 K => σ x) = {α : ℂ | IsIntegral ℤ α} ∩ Set.range σ := by
  refine ⟨fun α => Iff.rfl, fun F => ?_, range_ringOfIntegers σ⟩
  have h := range_ringOfIntegers F.subtype
  rwa [Subfield.coe_subtype, Subtype.range_coe] at h

/-- **`C2.D3`** — Marcus, Definition [2.D3] (p. 10).
`z ∈ ℂ` is algebraic over `ℚ` (Mathlib's `IsAlgebraic ℚ z`) iff it is a root of a nonzero rational
polynomial, and the algebraic numbers form an algebraic closure of `ℚ` inside `ℂ`. For `α` algebraic
over a field `K`, `minpoly K α` is monic, vanishes at `α`, has least degree among such monic
polynomials, and is the only monic polynomial with these properties. -/
theorem C2.D3 {K L : Type*} [Field K] [Field L] [Algebra K L] {α : L} (hα : IsAlgebraic K α) :
    (∀ z : ℂ, IsAlgebraic ℚ z ↔ ∃ f : ℚ[X], f ≠ 0 ∧ aeval z f = 0) ∧
      (∀ z : ℂ, z ∈ algebraicClosure ℚ ℂ ↔ IsAlgebraic ℚ z) ∧
      IsAlgClosure ℚ (algebraicClosure ℚ ℂ) ∧
      (minpoly K α).Monic ∧ aeval α (minpoly K α) = 0 ∧
      (∀ f : K[X], f.Monic → aeval α f = 0 → (minpoly K α).degree ≤ f.degree) ∧
      ∀ p : K[X], p.Monic → aeval α p = 0 →
        (∀ f : K[X], f.Monic → aeval α f = 0 → p.degree ≤ f.degree) → p = minpoly K α := by
  have hint : IsIntegral K α := hα.isIntegral
  exact ⟨fun z => Iff.rfl, fun z => mem_algebraicClosure_iff, inferInstance, minpoly.monic hint,
    minpoly.aeval K α, fun f hf h => minpoly.min K α hf h,
    fun p hp h hmin => minpoly.unique K α hp h hmin⟩

/-- **`C2.D6`** — Marcus, Definition [2.D6] (p. 17).
For a number field `K` of degree `n`, any enumeration `σ₁, …, σₙ` of its complex embeddings and
`α₁, …, αₙ ∈ K`, Mathlib's `Algebra.discr ℚ α` equals `det [σᵢ(αⱼ)]²` (computed in `ℂ`) and
`det [T(αᵢ αⱼ)]`. -/
theorem C2.D6 (K : Type*) [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : ι ≃ (K →+* ℂ)) (α : ι → K) :
    ((Algebra.discr ℚ α : ℚ) : ℂ) = (Matrix.of fun i j => σ i (α j)).det ^ 2 ∧
      Algebra.discr ℚ α = (Matrix.of fun i j => Algebra.trace ℚ K (α i * α j)).det := by
  constructor
  · have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ α
      (σ.trans (RingHom.equivRatAlgHom K ℂ))
    rw [eq_ratCast] at h
    rw [h]
    congr 1
    rw [← Matrix.det_transpose]
    congr 1
  · rw [Algebra.discr_def]
    rfl

/-- **`C2.D7`** — Marcus, Definition [2.D7] (pp. 20–24).
The number ring `𝓞 K` has a `ℤ`-basis (an integral basis) with `n = [K : ℚ]` elements; every integral
basis `β` has `n` elements, and `disc(β₁, …, βₙ)` equals Mathlib's `NumberField.discr K`, so it does
not depend on the choice of `β`. -/
theorem C2.D7 (K : Type*) [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Nonempty (Module.Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K)) ∧
      ∀ b : Module.Basis ι ℤ (𝓞 K), Fintype.card ι = Module.finrank ℚ K ∧
        Algebra.discr ℚ (fun i => (b i : K)) = (NumberField.discr K : ℚ) := by
  refine ⟨⟨Module.finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank K)⟩, fun b => ⟨?_, ?_⟩⟩
  · rw [← Module.finrank_eq_card_basis b, RingOfIntegers.rank]
  · exact NumberField.discr_eq_of_integralBasis b

/-- **`C2.D8`** — Marcus, Definition [2.D8] (pp. 21–24).
(a) If `H` is a subgroup of the same rank as a free abelian group `G` of finite rank, `G/H` is finite
and the index `cardQuot H` is `|G/H| ≠ 0`. (b) For `α ∈ 𝓞 K` of degree `n = [K : ℚ]`, the index
`(𝓞 K : ℤ[α])` is finite and nonzero, and `disc(1, α, …, α^{n-1}) = (𝓞 K : ℤ[α])² · disc(𝓞 K)`. -/
theorem C2.D8 (G : Type*) [AddCommGroup G] [Module.Free ℤ G] [Module.Finite ℤ G]
    (K : Type*) [Field K] [NumberField K] :
    (∀ H : Submodule ℤ G, Module.finrank ℤ H = Module.finrank ℤ G →
        Finite (G ⧸ H) ∧ H.cardQuot = Nat.card (G ⧸ H) ∧ H.cardQuot ≠ 0) ∧
      ∀ α : 𝓞 K, (minpoly ℚ (α : K)).natDegree = Module.finrank ℚ K →
        (Subalgebra.toSubmodule (Algebra.adjoin ℤ {α})).cardQuot ≠ 0 ∧
        Algebra.discr ℚ (fun i : Fin (Module.finrank ℚ K) => (α : K) ^ (i : ℕ)) =
          ((Subalgebra.toSubmodule (Algebra.adjoin ℤ {α})).cardQuot : ℚ) ^ 2 *
            (NumberField.discr K : ℚ) := by
  refine ⟨fun H hH => finite_quotient_of_finrank_eq H hH, fun α hα => ?_⟩
  have hint : IsIntegral ℤ α := Algebra.IsIntegral.isIntegral α
  set S := Algebra.adjoin ℤ ({α} : Set (𝓞 K)) with hS
  let pb := Algebra.adjoin.powerBasis' hint
  let b : Module.Basis (Fin pb.dim) ℤ (Subalgebra.toSubmodule S) :=
    pb.basis.map (Subalgebra.toSubmoduleEquiv S).symm
  have hdim : pb.dim = Module.finrank ℚ K := by
    rw [Algebra.adjoin.powerBasis'_dim, ← hα, ← RingOfIntegers.minpoly_coe,
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (RingOfIntegers.isIntegral_coe α),
      (minpoly.monic (RingOfIntegers.isIntegral_coe α)).natDegree_map]
  have hcard : Fintype.card (Fin pb.dim) = Module.finrank ℤ (𝓞 K) := by
    rw [Fintype.card_fin, hdim, RingOfIntegers.rank]
  have hb : ∀ i, algebraMap (𝓞 K) K (b i : 𝓞 K) = (α : K) ^ (i : ℕ) := by
    intro i
    have hbi : (b i : 𝓞 K) = ((pb.basis i : S) : 𝓞 K) := rfl
    rw [hbi, PowerBasis.coe_basis, Algebra.adjoin.powerBasis'_gen, SubmonoidClass.coe_pow, map_pow]
  have key := Submodule.discr_eq_cardQuot_sq_mul_discr (Subalgebra.toSubmodule S) b hcard
  simp only [hb] at key
  have hreindex : ∀ {m n : ℕ}, m = n →
      Algebra.discr ℚ (fun i : Fin m => (α : K) ^ (i : ℕ)) =
        Algebra.discr ℚ (fun i : Fin n => (α : K) ^ (i : ℕ)) := by
    intro m n h
    subst h
    rfl
  refine ⟨(finite_quotient_of_finrank_eq (Subalgebra.toSubmodule S) ?_).2.2, ?_⟩
  · rw [Module.finrank_eq_card_basis b, hcard]
  · rw [← hreindex hdim, key]

/-- **`C2.D9`** — Marcus, Definition [2.D9] (p. 19).
For the monic polynomial `f = ∏ᵢ (x - αᵢ)` of degree `n` with roots `α₁, …, αₙ` (in any field, e.g.
`ℂ`), Mathlib's `Polynomial.discr f` equals `∏_{r < s} (αᵣ - αₛ)²`. -/
theorem C2.D9 {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) :
    (∏ i, (X - C (α i))).discr = ∏ r, ∏ s ∈ Finset.Ioi r, (α r - α s) ^ 2 := by
  classical
  set p : F[X] := ∏ i, (X - C (α i)) with hp
  have hmonic : p.Monic := Lagrange.nodal_monic
  have hdeg : p.natDegree = n := by
    rw [show p = Lagrange.nodal Finset.univ α from rfl, Lagrange.natDegree_nodal, Finset.card_univ,
      Fintype.card_fin]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hp1 : p = C 1 := by simp [hp]
    rw [hp1, discr_C]
    simp
  have hpos : 0 < p.degree := natDegree_pos_iff_degree_pos.mp (hdeg ▸ hn)
  have hsplits : p.Splits := Splits.prod fun i _ => Splits.X_sub_C (α i)
  have hpm : p = ((Finset.univ.val.map α).map fun a => X - C a).prod := by
    rw [Multiset.map_map]
    rfl
  have hroots : p.roots = Finset.univ.val.map α := by
    rw [hpm, roots_multiset_prod_X_sub_C]
  have h1 := resultant_deriv hpos
  have h2 := resultant_eq_prod_eval p (derivative p) (p.natDegree - 1) (natDegree_derivative_le p)
    hsplits
  rw [h1, hmonic.leadingCoeff, one_pow, one_mul, mul_one, hroots, Multiset.map_map] at h2
  have hder : ∀ j, eval (α j) (derivative p) = ∏ i ∈ Finset.univ.erase j, (α j - α i) := by
    intro j
    rw [show p = Lagrange.nodal Finset.univ α from rfl,
      Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ j), Lagrange.eval_nodal]
  have hprod : ((Finset.univ.val.map ((derivative p).eval ∘ α))).prod =
      (-1) ^ (n * (n - 1) / 2) * ∏ r, ∏ s ∈ Finset.Ioi r, (α r - α s) ^ 2 := by
    rw [← Finset.prod_eq_multiset_prod]
    simp only [Function.comp_apply, hder]
    rw [prod_ne_eq_prod_lt (fun j i => α j - α i)]
    have hpair : ∀ r s : Fin n, (α r - α s) * (α s - α r) = (-1) * (α r - α s) ^ 2 := by
      intro r s
      ring
    simp only [hpair, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum,
      sum_card_Ioi]
  rw [hprod, hdeg] at h2
  have hu : ((-1 : F) ^ (n * (n - 1) / 2)) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  exact mul_left_cancel₀ hu h2

/-- Marcus's pure cubic field (Definition [2.D10]): `K` is generated over `ℚ` by a cube root of an
integer `m` that is not a cube. -/
def C2.D10.IsPureCubicField (K : Type*) [Field K] [CharZero K] : Prop :=
  ∃ m : ℤ, (¬ ∃ k : ℤ, k ^ 3 = m) ∧ ∃ θ : K, θ ^ 3 = m ∧ IntermediateField.adjoin ℚ {θ} = ⊤

/-- **`C2.D10`** — Marcus, Definition [2.D10] (p. 27).
A pure cubic field `K = ℚ(∛m)` (`m ∈ ℤ` not a cube) is a number field of degree `3`: `x³ - m` is
irreducible over `ℚ` and is the minimal polynomial of the generator. -/
theorem C2.D10 (K : Type*) [Field K] [CharZero K] (hK : C2.D10.IsPureCubicField K) :
    NumberField K ∧ Module.finrank ℚ K = 3 ∧
      ∃ m : ℤ, ∃ θ : K, θ ^ 3 = m ∧ IntermediateField.adjoin ℚ {θ} = ⊤ ∧
        Irreducible (X ^ 3 - C (m : ℚ)) ∧ minpoly ℚ θ = X ^ 3 - C (m : ℚ) := by
  obtain ⟨m, hm, θ, hθ, htop⟩ := hK
  have hirr : Irreducible (X ^ 3 - C (m : ℚ)) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [natDegree_X_pow_sub_C]
      decide
    · intro q hq
      rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hq
      have hint : IsIntegral ℤ q :=
        ⟨X ^ 3 - C m, monic_X_pow_sub_C _ (by norm_num), by
          rw [eval₂_sub, eval₂_X_pow, eval₂_C, hq]
          simp⟩
      obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
      rw [algebraMap_int_eq, eq_intCast] at hk
      exact hm ⟨k, by exact_mod_cast hk ▸ hq⟩
  have hmonic : (X ^ 3 - C (m : ℚ)).Monic := monic_X_pow_sub_C _ (by norm_num)
  have hroot : aeval θ (X ^ 3 - C (m : ℚ)) = 0 := by simp [hθ]
  have hmin : minpoly ℚ θ = X ^ 3 - C (m : ℚ) :=
    (minpoly.eq_of_irreducible_of_monic hirr hroot hmonic).symm
  have hint : IsIntegral ℚ θ := ⟨_, hmonic, by rw [← aeval_def, hroot]⟩
  have hfr : Module.finrank ℚ K = 3 := by
    rw [← IntermediateField.finrank_top', ← htop, IntermediateField.adjoin.finrank hint, hmin,
      natDegree_X_pow_sub_C]
  have : FiniteDimensional ℚ K := Module.finite_of_finrank_pos (by rw [hfr]; norm_num)
  exact ⟨NumberField.mk, hfr, m, θ, hθ, htop, hirr, hmin⟩

end Marcus
