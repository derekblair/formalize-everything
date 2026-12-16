module

public import AtiyahMacdonald.Chapter05Normalization
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Exercise 8.5 · The normalization projection is a finite covering

Let `k`-algebra homomorphisms `A → k` agree on a subalgebra `B`. If `A` is
generated as a `B`-module by `m` elements, there are at most `m` of them.
A linear relation among their values on the generators extends to all of
`A`, and distinct characters are linearly independent (Dedekind). For the
projection of Chapter 5, Exercise 16, the points of `X` over a point of `L`
are such homomorphisms on the coordinate ring.
-/

public section

namespace AtiyahMacdonald.Chapter08.Exercises

open MvPolynomial Algebra

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- At most `m` homomorphisms `A → k` agree on `B` when `m` elements generate `A`
as a `B`-module. -/
theorem card_algHom_le (B : Subalgebra k A) {m : ℕ} (a : Fin m → A)
    (ha : Submodule.span B (Set.range a) = ⊤) (s : Finset (A →ₐ[k] k))
    (hs : ∀ g ∈ s, ∀ g' ∈ s, ∀ b : B, g b = g' b) : s.card ≤ m := by
  let Φ : (s → k) →ₗ[k] (Fin m → k) :=
    { toFun := fun c i ↦ ∑ g : s, c g * (g : A →ₐ[k] k) (a i)
      map_add' := fun c c' ↦ by
        funext i
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        funext i
        simp [Finset.mul_sum, mul_assoc] }
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have hall (x : A) : ∑ g : s, c g * (g : A →ₐ[k] k) x = 0 := by
      have hx : x ∈ Submodule.span B (Set.range a) := ha ▸ Submodule.mem_top
      induction hx using Submodule.span_induction with
      | mem x h =>
        obtain ⟨i, rfl⟩ := h
        exact congrFun hc i
      | zero => simp
      | add x y _ _ hx hy =>
        simp only [map_add, mul_add, Finset.sum_add_distrib]
        rw [hx, hy, add_zero]
      | smul b x _ hx =>
        rcases isEmpty_or_nonempty s with hs' | hne
        · simp
        let g₀ : s := hne.some
        have (g : s) : (g : A →ₐ[k] k) (b • x) = g₀.1 b * (g : A →ₐ[k] k) x := by
          rw [Subalgebra.smul_def, smul_eq_mul, map_mul, hs g g.2 g₀ g₀.2 b]
        simp_rw [this, mul_left_comm (c _), ← Finset.mul_sum, hx, mul_zero]
    have hli : LinearIndependent k fun g : s ↦ ((g : A →ₐ[k] k) : A → k) :=
      (linearIndependent_monoidHom A k).comp
        (fun g : s ↦ ((g : A →ₐ[k] k) : A →* k)) fun g g' e ↦
          Subtype.ext (AlgHom.ext fun x ↦ DFunLike.congr_fun e x)
    funext g
    exact Fintype.linearIndependent_iff.mp hli c (funext fun x ↦ by simpa using hall x) g
  simpa using LinearMap.finrank_le_finrank_of_injective hΦ

/-- The set form of `card_algHom_le`. -/
theorem finite_algHom (B : Subalgebra k A) {m : ℕ} (a : Fin m → A)
    (ha : Submodule.span B (Set.range a) = ⊤) (T : Set (A →ₐ[k] k))
    (hT : ∀ g ∈ T, ∀ g' ∈ T, ∀ b : B, g b = g' b) : T.Finite ∧ T.ncard ≤ m := by
  have hfin : T.Finite := by
    by_contra h
    obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq h (m + 1)
    have := card_algHom_le B a ha t fun g hg g' hg' ↦ hT g (ht hg) g' (ht hg')
    omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card T hfin]
  exact card_algHom_le B a ha _ fun g hg g' hg' ↦
    hT g (hfin.mem_toFinset.mp hg) g' (hfin.mem_toFinset.mp hg')

/-- Exercise 5. In Chapter 5, Exercise 16, `X` is a finite covering of `L`: the
projection constructed there has finite fibers on `X`, of uniformly bounded
size. The bound is the size of a generating family of the coordinate ring as a
module over the normalizing polynomial subalgebra. -/
theorem finiteCovering [IsAlgClosed k] {n : ℕ} (I : Ideal (MvPolynomial (Fin n) k))
    (hI : I ≠ ⊤) :
    ∃ (r : ℕ) (y : Fin r → MvPolynomial (Fin n) k ⧸ I),
      AlgebraicIndependent k y ∧ Algebra.IsIntegral (adjoin k (Set.range y))
        (MvPolynomial (Fin n) k ⧸ I) ∧
      ∃ (L : Submodule k (Fin n → k)) (π : (Fin n → k) →ₗ[k] L),
        Module.finrank k L = r ∧ Function.Surjective π ∧
        Set.SurjOn π (zeroLocus k I) Set.univ ∧
        ∃ N : ℕ, ∀ b : L, (zeroLocus k I ∩ π ⁻¹' {b}).Finite ∧
          (zeroLocus k I ∩ π ⁻¹' {b}).ncard ≤ N := by
  obtain ⟨r, y, hi, hint, L, π, hr, hπ, hon, hdet⟩ := Chapter05.Normalization.projection I hI
  let R := MvPolynomial (Fin n) k ⧸ I
  let B := adjoin k (Set.range y)
  have : Algebra.IsIntegral B R := hint
  have : Algebra.FiniteType B R := Algebra.FiniteType.of_restrictScalars_finiteType k B R
  have : Module.Finite B R := Algebra.IsIntegral.finite (R := B) (A := R)
  obtain ⟨m, a, ha⟩ := Module.Finite.exists_fin (R := B) (M := R)
  refine ⟨r, y, hi, hint, L, π, hr, hπ, hon, m, fun b ↦ ?_⟩
  let point : (R →ₐ[k] k) → Fin n → k := fun g i ↦ g (Ideal.Quotient.mk I (X i))
  let T := {g : R →ₐ[k] k | π (point g) = b}
  have hT : ∀ g ∈ T, ∀ g' ∈ T, ∀ c : B, g c = g' c := by
    intro g hg g' hg' c
    have hy := hdet g g' (hg.trans hg'.symm)
    have hle : B ≤ AlgHom.equalizer g g' :=
      adjoin_le (by rintro _ ⟨i, rfl⟩; exact hy i)
    exact hle c.2
  obtain ⟨hfin, hcard⟩ := finite_algHom B a ha T hT
  have hsub : zeroLocus k I ∩ π ⁻¹' {b} ⊆ point '' T := by
    rintro P ⟨hP, hb⟩
    have hpt : point (Ideal.Quotient.liftₐ I (aeval P) fun p hp ↦ hP p hp) = P := by
      funext i
      change aeval P (X i) = P i
      exact aeval_X P i
    exact ⟨_, show π _ = b by rw [hpt]; exact hb, hpt⟩
  exact ⟨(hfin.image point).subset hsub,
    (Set.ncard_le_ncard hsub (hfin.image point)).trans ((Set.ncard_image_le hfin).trans hcard)⟩

end AtiyahMacdonald.Chapter08.Exercises
