module

public import AtiyahMacdonald.Chapter05Valuations
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.LinearAlgebra.Dimension.Free

public section

namespace AtiyahMacdonald.Chapter05

open MvPolynomial Algebra

variable {k A σ : Type*} [Field k] [CommRing A] [Algebra k A]

namespace Normalization

/-- Read the highest coefficient after substitution along an affine line. -/
private theorem line (p : MvPolynomial σ k) (v : σ → k) (y : σ → A) :
    let f := aeval (fun i ↦ Polynomial.C (y i) +
      Polynomial.C (algebraMap k A (v i)) * Polynomial.X)
    (f p).natDegree ≤ p.totalDegree ∧
    (f p).coeff p.totalDegree =
      algebraMap k A (eval v (homogeneousComponent p.totalDegree p)) := by
  intro f
  have hm (s : σ →₀ ℕ) (a : k) :
      (f (monomial s a)).natDegree ≤ s.degree ∧
      (f (monomial s a)).coeff s.degree = algebraMap k A (eval v (monomial s a)) := by
    induction s using Finsupp.induction₂ with
    | zero => simp [← C_apply, f, Polynomial.algebraMap_apply]
    | add_single i n s _ _ ih =>
      have hd : (f (X i)).natDegree ≤ 1 := by
        unfold f
        rw [aeval_X]
        exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
          ((Polynomial.natDegree_C_mul_le ..).trans Polynomial.natDegree_X_le))
      have hn : (f (X i) ^ n).natDegree ≤ n := by
        simpa using (Polynomial.natDegree_pow_le (p := f (X i)) (n := n)).trans
          (Nat.mul_le_mul_left n hd)
      rw [monomial_add_single, map_add, Finsupp.degree_single, map_mul, map_pow,
        map_mul, map_pow, map_mul, map_pow]
      refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add ih.1 hn), ?_⟩
      rw [Polynomial.coeff_mul_add_eq_of_natDegree_le ih.1 hn, ih.2]
      have hpow : (f (X i) ^ n).coeff n = (f (X i)).coeff 1 ^ n := by
        simpa using Polynomial.coeff_pow_of_natDegree_le (m := n) hd
      rw [hpow]
      simp [f]
  have e := congrArg f p.as_sum
  rw [map_sum] at e
  rw [e, Polynomial.finsetSum_coeff, homogeneousComponent_apply, map_sum, map_sum,
    Finset.sum_filter]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦
    (hm s _).1.trans (le_totalDegree hs), Finset.sum_congr rfl ?_⟩
  intro s hs
  split
  next h => rw [← h, (hm s _).2]
  next h =>
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (hm s _).1 (lt_of_le_of_ne (le_totalDegree hs) h))

private theorem direction [Infinite k] (p : MvPolynomial σ k) (hp : p ≠ 0) :
    ∃ v : σ → k, (∀ i, v i ≠ 0) ∧ eval v (homogeneousComponent p.totalDegree p) ≠ 0 := by
  classical
  obtain ⟨s, hs, he⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr hp)
    (fun d : σ →₀ ℕ ↦ d.degree)
  have hn : homogeneousComponent p.totalDegree p ≠ 0 := by
    intro h
    have eq : p.totalDegree = s.degree := he
    exact mem_support_iff.mp hs (by
      simpa [coeff_homogeneousComponent, eq] using congrArg (fun q : MvPolynomial σ k ↦ q.coeff s) h)
  by_contra! h
  apply hn
  apply MvPolynomial.funext_set (fun _ ↦ ({0} : Set k)ᶜ)
    (fun _ ↦ (Set.finite_singleton _).infinite_compl)
  intro v hv
  rw [map_zero]
  exact h v fun i ↦ hv i (Set.mem_univ _)

variable [Nontrivial A]

/-- Integrality along a direction on which the top form does not vanish. -/
private theorem along (B : Subalgebra k A) (p : MvPolynomial σ k) (v : σ → k)
    (hv : eval v (homogeneousComponent p.totalDegree p) ≠ 0)
    (x : σ → A) (hp : aeval x p = 0) (z : A)
    (hy : ∀ i, IsIntegral B (x i - v i • z)) : IsIntegral B z := by
  let D := integralClosure B A
  let y : σ → D := fun i ↦ ⟨_, hy i⟩
  let f : MvPolynomial σ k →ₐ[k] Polynomial D := aeval (fun i ↦ Polynomial.C (y i) +
      Polynomial.C (algebraMap k D (v i)) * Polynomial.X)
  let c := eval v (homogeneousComponent p.totalDegree p)
  have h : (f p).natDegree ≤ p.totalDegree ∧
      (f p).coeff p.totalDegree = algebraMap k D c := line p v y
  have hc : IsUnit (algebraMap k D c) := (isUnit_iff_ne_zero.mpr hv).map _
  have hl : (f p).leadingCoeff = algebraMap k D c := by
    rw [Polynomial.leadingCoeff, le_antisymm h.1
      (Polynomial.le_natDegree_of_ne_zero (h.2 ▸ hc.ne_zero))]
    exact h.2
  have he : ((Polynomial.aeval z : Polynomial D →ₐ[D] A).restrictScalars k).comp f =
      aeval x := by
    ext i
    change Polynomial.aeval z (f (X i)) = aeval x (X i)
    simp only [f, aeval_X, map_add, map_mul,
      Polynomial.aeval_C, Polynomial.aeval_X, ← IsScalarTower.algebraMap_apply k D A]
    change x i - v i • z + algebraMap k A (v i) * z = x i
    rw [Algebra.smul_def, sub_add_cancel]
  have hz := isIntegral_leadingCoeff_smul (f p) z ((DFunLike.congr_fun he p).trans hp)
  rw [hl, algebraMap_smul] at hz
  have hz' := hz.smul c⁻¹
  rw [inv_smul_smul₀ hv] at hz'
  exact isIntegral_trans (A := D) _ hz'

private theorem reduce [Infinite k] {n : ℕ} (x : Fin n → A) (V : Submodule k A)
    (hx : ∀ i, x i ∈ V) :
    ∃ r ≤ n, ∃ y : Fin r → A, (∀ i, y i ∈ V) ∧ AlgebraicIndependent k y ∧
      ∀ i, IsIntegral (adjoin k (Set.range y)) (x i) := by
  induction n with
  | zero => exact ⟨0, le_rfl, x, hx, algebraicIndependent_empty_type, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    by_cases hi : AlgebraicIndependent k x
    · exact ⟨_, le_rfl, x, hx, hi, fun i ↦ isIntegral_algebraMap
        (x := (⟨x i, subset_adjoin (Set.mem_range_self i)⟩ : adjoin k (Set.range x)))⟩
    rw [algebraicIndependent_iff] at hi
    push Not at hi
    obtain ⟨p, hp, hne⟩ := hi
    obtain ⟨v, hv, hc⟩ := direction p hne
    let z := (v 0)⁻¹ • x 0
    let t (i : Fin n) := x i.succ - v i.succ • z
    obtain ⟨r, hr, y, hy, hi, ht⟩ := ih t fun i ↦
      V.sub_mem (hx _) (V.smul_mem _ (V.smul_mem _ (hx _)))
    refine ⟨r, hr.trans (Nat.le_succ _), y, hy, hi, ?_⟩
    let B := adjoin k (Set.range y)
    have h (i) : IsIntegral B (x i - v i • z) := by
      cases i using Fin.cases with
      | zero => simp [z, smul_inv_smul₀ (hv 0), isIntegral_zero]
      | succ j => exact ht j
    have hz := along B p v hc x hp z h
    intro i
    simpa using (h i).add (hz.smul (v i))

end Normalization

/-- Exercise 16, over any field. The images of the variables of the
injective polynomial map are the independent normalizing family. -/
theorem exercise16 (k A : Type*) [Field k] [CommRing A] [Nontrivial A] [Algebra k A]
    [Algebra.FiniteType k A] :
    ∃ r : ℕ, ∃ g : MvPolynomial (Fin r) k →ₐ[k] A, Function.Injective g ∧ g.IsIntegral :=
  exists_integral_inj_algHom_of_fg k A

/-- Over an infinite field the normalizing family can be chosen inside
the linear span of the given algebra generators. -/
theorem exercise16linear [Infinite k] [Nontrivial A] {n : ℕ} (x : Fin n → A)
    (hx : adjoin k (Set.range x) = ⊤) :
    ∃ r ≤ n, ∃ y : Fin r → A, (∀ i, y i ∈ Submodule.span k (Set.range x)) ∧
      AlgebraicIndependent k y ∧ Algebra.IsIntegral (adjoin k (Set.range y)) A := by
  obtain ⟨r, hr, y, hy, hi, ht⟩ := Normalization.reduce x (Submodule.span k (Set.range x))
    fun i ↦ Submodule.subset_span (Set.mem_range_self i)
  refine ⟨r, hr, y, hy, hi, ⟨fun a ↦ ?_⟩⟩
  have h : adjoin k (Set.range x) ≤
      (integralClosure (adjoin k (Set.range y)) A).restrictScalars k := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    exact ht i
  exact h (show a ∈ adjoin k (Set.range x) by rw [hx]; trivial)

namespace Normalization

/-- A linear combination of generators evaluates as the same linear form
at every rational point. -/
private theorem form {n : ℕ} (x : Fin n → A) {a : A}
    (ha : a ∈ Submodule.span k (Set.range x)) :
    ∃ l : (Fin n → k) →ₗ[k] k, ∀ g : A →ₐ[k] k, l (g ∘ x) = g a := by
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨i, rfl⟩ := h
    exact ⟨LinearMap.proj i, fun _ ↦ rfl⟩
  | zero => exact ⟨0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨l, hl⟩ := ha
    obtain ⟨m, hm⟩ := hb
    exact ⟨l + m, by simp [hl, hm]⟩
  | smul c a _ ha =>
    obtain ⟨l, hl⟩ := ha
    exact ⟨c • l, by simp [hl]⟩

private theorem lift [IsAlgClosed k] {r : ℕ} {y : Fin r → A}
    (hy : AlgebraicIndependent k y) [Algebra.IsIntegral (adjoin k (Set.range y)) A]
    (b : Fin r → k) : ∃ g : A →ₐ[k] k, ∀ i, g (y i) = b i := by
  let B := adjoin k (Set.range y)
  let f : B →ₐ[k] k := (aeval b).comp hy.aevalEquiv.symm.toAlgHom
  obtain ⟨g, hg⟩ := exercise02 A f.toRingHom
  have hc (c : k) : g (algebraMap k A c) = algebraMap k k c := by
    rw [IsScalarTower.algebraMap_apply k B A, hg]
    exact f.commutes c
  refine ⟨⟨g, hc⟩, fun i ↦ ?_⟩
  change g (y i) = b i
  rw [← aeval_X (R := k) y i, ← hy.algebraMap_aevalEquiv, hg]
  change aeval b (hy.aevalEquiv.symm (hy.aevalEquiv (X i))) = b i
  simp

end Normalization

namespace Normalization

/-- The construction behind the geometric form of Exercise 16. Besides the
properties stated there, the projection of a rational point of the zero set
determines the values of the normalizing family at that point. -/
theorem projection [IsAlgClosed k] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) k)) (hI : I ≠ ⊤) :
    ∃ (r : ℕ) (y : Fin r → MvPolynomial (Fin n) k ⧸ I),
      AlgebraicIndependent k y ∧ Algebra.IsIntegral (adjoin k (Set.range y))
        (MvPolynomial (Fin n) k ⧸ I) ∧
      ∃ (L : Submodule k (Fin n → k)) (π : (Fin n → k) →ₗ[k] L),
        Module.finrank k L = r ∧ Function.Surjective π ∧
        Set.SurjOn π (zeroLocus k I) Set.univ ∧
        ∀ g g' : MvPolynomial (Fin n) k ⧸ I →ₐ[k] k,
          π (fun i ↦ g (Ideal.Quotient.mk I (X i))) =
              π (fun i ↦ g' (Ideal.Quotient.mk I (X i))) →
            ∀ i, g (y i) = g' (y i) := by
  let A := MvPolynomial (Fin n) k ⧸ I
  have : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr hI
  let q := Ideal.Quotient.mkₐ k I
  let x : Fin n → A := fun i ↦ q (X i)
  have hx : adjoin k (Set.range x) = ⊤ := by
    rw [adjoin_range_eq_range_aeval, show aeval x = q from by ext; simp [x]]
    exact (AlgHom.range_eq_top q).mpr Ideal.Quotient.mk_surjective
  obtain ⟨r, hr, y, hlin, hi, hint⟩ := exercise16linear x hx
  choose l hl using fun i ↦ form x (hlin i)
  let F := LinearMap.pi l
  have hs : Set.SurjOn F (zeroLocus k I) Set.univ := by
    intro b _
    obtain ⟨g, hg⟩ := lift hi b
    refine ⟨g ∘ x, ?_, funext fun i ↦ (hl i g).trans (hg i)⟩
    have he : aeval (g ∘ x) = g.comp q := by ext; simp [x]
    intro p hp
    rw [he, AlgHom.comp_apply, show q p = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hp,
      map_zero]
  obtain ⟨j, hj⟩ := finrank_le_iff_exists_linearMap.mp
    (show Module.finrank k (Fin r → k) ≤ Module.finrank k (Fin n → k) by simpa using hr)
  let π := j.rangeRestrict.comp F
  have hπ : Set.SurjOn π (zeroLocus k I) Set.univ := by
    rintro ⟨_, b, rfl⟩ _
    obtain ⟨a, ha, e⟩ := hs (Set.mem_univ b)
    exact ⟨a, ha, Subtype.ext (congrArg j e)⟩
  refine ⟨r, y, hi, hint, LinearMap.range j, π, ?_, ?_, hπ, fun g g' e i ↦ ?_⟩
  · simp [LinearMap.finrank_range_of_inj hj]
  · intro b
    obtain ⟨a, _, e⟩ := hπ (Set.mem_univ b)
    exact ⟨a, e⟩
  · have e' : l i (g ∘ x) = l i (g' ∘ x) := congrFun (hj (congrArg Subtype.val e)) i
    exact (hl i g).symm.trans (e'.trans (hl i g'))

end Normalization

/-- Exercise 16, geometric form. For every proper defining ideal, a linear
map onto an r-dimensional subspace is already onto there on the zero set.
The same r counts the independent normalizing linear forms. -/
theorem exercise16projection [IsAlgClosed k] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) k)) (hI : I ≠ ⊤) :
    ∃ (r : ℕ) (y : Fin r → MvPolynomial (Fin n) k ⧸ I),
      AlgebraicIndependent k y ∧ Algebra.IsIntegral (adjoin k (Set.range y))
        (MvPolynomial (Fin n) k ⧸ I) ∧
      ∃ (L : Submodule k (Fin n → k)) (π : (Fin n → k) →ₗ[k] L),
        Module.finrank k L = r ∧ Function.Surjective π ∧
        Set.SurjOn π (zeroLocus k I) Set.univ := by
  obtain ⟨r, y, hi, hint, L, π, hr, hπ, hon, -⟩ := Normalization.projection I hI
  exact ⟨r, y, hi, hint, L, π, hr, hπ, hon⟩

end AtiyahMacdonald.Chapter05
