import Mathlib
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.Chebotarev.SplitsCompletely
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.RamificationInertia.Splitting
import TauCeti.NumberTheory.NumberField.WorkedExamples.DedekindCubic.PrimesOverTwo

/-!
# Marcus, Chapter 3: exercises (prime splitting, relative norms, fractional ideals)

* Ex. 3.12–3.13: explicit prime splittings in `ℤ[∛2]` and in `ℤ[α]`, `α³ = α + 1`, and
  Dedekind's non-monogenic cubic (`X17`).
* Ex. 3.14–3.15: the relative ideal norm `N^L_K` (`X18`), which is Mathlib's `Ideal.relNorm`.
* Ex. 3.30: infinitely many rational primes split completely in a number field (`X22`).
* Ex. 3.31–3.32: the nonzero fractional ideals of a Dedekind domain form the free abelian group
  on the nonzero primes (`X23`).

Ex. 3.26 (prime splitting in pure cubic fields, `X20`) is not formalized here.
-/

open NumberField Polynomial IsDedekindDomain
open scoped nonZeroDivisors Pointwise

namespace Marcus

/-! ### Ex. 3.12–3.13 and Dedekind's cubic -/

section Cubics

/-- **`X17.a`** — Marcus, Ex. 3.12–3.13 (p. 58); the prime `5` and `∛2` (Ex. 3.12).
In any commutative ring containing `α` with `α³ = 2` (for instance `ℤ[∛2]`),
`5 S = (5, α + 2)(5, α² + 3α - 1)`. -/
theorem X17.a {S : Type*} [CommRing S] (α : S) (hα : α ^ 3 = 2) :
    Ideal.span {(5 : S)} =
      Ideal.span {(5 : S), α + 2} * Ideal.span {(5 : S), α ^ 2 + 3 * α - 1} := by
  rw [Ideal.span_mul_span]
  apply le_antisymm
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    have hmem : ∀ x ∈ ({(5 : S), α + 2} : Set S) * {(5 : S), α ^ 2 + 3 * α - 1},
        x ∈ Ideal.span (({(5 : S), α + 2} : Set S) * {(5 : S), α ^ 2 + 3 * α - 1}) :=
      fun x hx => Ideal.subset_span hx
    have h1 := hmem (5 * 5) (Set.mul_mem_mul (by simp) (by simp))
    have h2 := hmem ((α + 2) * 5) (Set.mul_mem_mul (by simp) (by simp))
    have h3 := hmem ((α + 2) * (α ^ 2 + 3 * α - 1)) (Set.mul_mem_mul (by simp) (by simp))
    have key := Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ 1 h1)
      (Ideal.mul_mem_left _ (2 * (α - 1)) h2)) (Ideal.mul_mem_left _ (-2) h3)
    have : (1 : S) * (5 * 5) + (2 * (α - 1)) * ((α + 2) * 5) +
        (-2) * ((α + 2) * (α ^ 2 + 3 * α - 1)) = 5 := by
      linear_combination (-2 : S) * hα
    rwa [this] at key
  · rw [Ideal.span_le]
    rintro x ⟨a, ha, b, hb, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Dvd.dvd.mul_right (dvd_refl _) _
    · exact Dvd.dvd.mul_right (dvd_refl _) _
    · exact Dvd.dvd.mul_left (dvd_refl _) _
    · exact ⟨α ^ 2 + α, by linear_combination hα⟩

/-- **`X17.b`** — Marcus, Ex. 3.12–3.13 (p. 58); the prime `23` and `x³ - x - 1` (Ex. 3.13).
In any commutative ring containing a root `α` of `x³ - x - 1`: `23 S = (23, α - 10)² (23, α - 3)`
and `(23, α - 10, α - 3) = S`, so the two factors are coprime. -/
theorem X17.b {S : Type*} [CommRing S] (α : S) (hα : α ^ 3 = α + 1) :
    Ideal.span {(23 : S)} =
        Ideal.span {(23 : S), α - 10} ^ 2 * Ideal.span {(23 : S), α - 3} ∧
      Ideal.span {(23 : S), α - 10, α - 3} = ⊤ ∧
      Ideal.span {(23 : S), α - 10} ⊔ Ideal.span {(23 : S), α - 3} = ⊤ := by
  have hcop : (1 : S) = (-3) * 23 + (-10) * (α - 10) + 10 * (α - 3) := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [pow_two, Ideal.span_mul_span, Ideal.span_mul_span]
    apply le_antisymm
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
      have hmem : ∀ a ∈ ({(23 : S), α - 10} : Set S), ∀ b ∈ ({(23 : S), α - 10} : Set S),
          ∀ c ∈ ({(23 : S), α - 3} : Set S),
          a * b * c ∈ Ideal.span (({(23 : S), α - 10} : Set S) * {(23 : S), α - 10} *
            {(23 : S), α - 3}) :=
        fun a ha b hb c hc => Ideal.subset_span (Set.mul_mem_mul (Set.mul_mem_mul ha hb) hc)
      have h1 := hmem 23 (by simp) 23 (by simp) 23 (by simp)
      have h2 := hmem 23 (by simp) (α - 10) (by simp) (α - 3) (by simp)
      have h3 := hmem (α - 10) (by simp) (α - 10) (by simp) 23 (by simp)
      have h4 := hmem (α - 10) (by simp) (α - 10) (by simp) (α - 3) (by simp)
      have key := Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _
        (Ideal.mul_mem_left _ (-33) h1) (Ideal.mul_mem_left _ (-754) h2))
        (Ideal.mul_mem_left _ 348 h3)) (Ideal.mul_mem_left _ (-406) h4)
      have : (-33 : S) * (23 * 23 * 23) + (-754) * (23 * (α - 10) * (α - 3)) +
          348 * ((α - 10) * (α - 10) * 23) + (-406) * ((α - 10) * (α - 10) * (α - 3)) = 23 := by
        linear_combination (-406 : S) * hα
      rwa [this] at key
    · rw [Ideal.span_le]
      rintro x ⟨y, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
      rw [SetLike.mem_coe, Ideal.mem_span_singleton]
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl _) _) _
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_refl _) _) _
      · exact Dvd.dvd.mul_left (dvd_refl _) _
      · exact ⟨-α ^ 2 + 7 * α - 13, by linear_combination hα⟩
  · rw [Ideal.eq_top_iff_one, hcop]
    refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_ <;>
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · rw [Ideal.eq_top_iff_one, hcop]
    refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
    · exact Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    · exact Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    · exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

/-- **`X17.c`** — Marcus, Ex. 3.12–3.13 (p. 58); Dedekind's non-monogenic cubic.
Let `θ` generate `K` with minimal polynomial `x³ - x² - 2x - 8`. Then `2 𝓞 K = P₁ P₂ P₃` for three
distinct primes, `2` divides the index `|𝓞 K / ℤ[β]|` of every `β ∈ 𝓞 K` generating `K`, and
`𝓞 K ≠ ℤ[β]` for every `β ∈ 𝓞 K`. -/
theorem X17.c {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K)
    (hmin : minpoly ℤ θ = X ^ 3 - X ^ 2 - C 2 * X - C 8)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    (∃ P₁ P₂ P₃ : Ideal (𝓞 K), P₁.IsMaximal ∧ P₂.IsMaximal ∧ P₃.IsMaximal ∧
        P₁ ≠ P₂ ∧ P₁ ≠ P₃ ∧ P₂ ≠ P₃ ∧ Ideal.span {(2 : 𝓞 K)} = P₁ * P₂ * P₃) ∧
      (∀ β : 𝓞 K, Algebra.adjoin ℚ {(β : K)} = ⊤ →
        2 ∣ Nat.card (𝓞 K ⧸ Subalgebra.toSubmodule (Algebra.adjoin ℤ {β}))) ∧
      ∀ β : 𝓞 K, Algebra.adjoin ℤ {β} ≠ ⊤ := by
  refine ⟨⟨_, _, _, TauCeti.NumberField.isMaximal_dedekindPrimeOne hmin hgen,
    TauCeti.NumberField.isMaximal_dedekindPrimeTwo hmin hgen,
    TauCeti.NumberField.isMaximal_dedekindPrimeThree hmin hgen,
    TauCeti.NumberField.dedekindPrimeOne_ne_dedekindPrimeTwo hmin hgen,
    TauCeti.NumberField.dedekindPrimeOne_ne_dedekindPrimeThree hmin hgen,
    TauCeti.NumberField.dedekindPrimeTwo_ne_dedekindPrimeThree hmin hgen, ?_⟩,
    fun β hβ => ?_, fun β hβ => TauCeti.NumberField.dedekindCubic_not_isMonogenic hmin hgen
      ⟨β, hβ⟩⟩
  · rw [← TauCeti.NumberField.dedekindCubic_map_span_two_eq hmin hgen, Ideal.map_span,
      Set.image_singleton, map_ofNat]
  · have h := (TauCeti.NumberField.isCommonIndexDivisor_iff.mp
      (TauCeti.NumberField.dedekindCubic_isCommonIndexDivisor_two hmin hgen)) ⟨β, hβ⟩
    exact (TauCeti.NumberField.IntegralPrimitiveElement.index_def ⟨β, hβ⟩) ▸ h


namespace Aux.ch3b

variable (f g : ℤ[X]) (p : ℕ) [Fact p.Prime]

/-- The ring map `ℤ[x]/(f) → 𝔽_p[x]/(ḡ)`, `x ↦ x`, available when `ḡ ∣ f̄` (bars: reduction mod
`p`). -/
noncomputable def toResidue
    (hdvd : g.map (Int.castRingHom (ZMod p)) ∣ f.map (Int.castRingHom (ZMod p))) :
    AdjoinRoot f →+* AdjoinRoot (g.map (Int.castRingHom (ZMod p))) :=
  AdjoinRoot.lift ((AdjoinRoot.of _).comp (Int.castRingHom (ZMod p))) (AdjoinRoot.root _) (by
    obtain ⟨h, hh⟩ := hdvd
    rw [← Polynomial.eval₂_map, hh, Polynomial.eval₂_mul, AdjoinRoot.eval₂_root, zero_mul])

theorem toResidue_eq_zero
    (hdvd : g.map (Int.castRingHom (ZMod p)) ∣ f.map (Int.castRingHom (ZMod p))) :
    ∀ a ∈ Ideal.span {(p : AdjoinRoot f), AdjoinRoot.mk f g}, toResidue f g p hdvd a = 0 := by
  have hle : Ideal.span {(p : AdjoinRoot f), AdjoinRoot.mk f g} ≤
      RingHom.ker (toResidue f g p hdvd) := by
    rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases hx with rfl | rfl
    · rw [map_natCast, ← map_natCast (AdjoinRoot.of (g.map (Int.castRingHom (ZMod p)))),
        ZMod.natCast_self, map_zero]
    · rw [toResidue, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map, AdjoinRoot.eval₂_root]
  exact fun a ha => (RingHom.mem_ker).mp (hle ha)

omit [Fact p.Prime] in
theorem natCast_eq_zero_quot :
    ((p : ℕ) : AdjoinRoot f ⧸ Ideal.span {(p : AdjoinRoot f), AdjoinRoot.mk f g}) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_insert _ _)

/-- `ℤ → ℤ[x]/(f, p, g(x))` factors through `ℤ/p`. -/
noncomputable def zmodToQuot :
    ZMod p →+* AdjoinRoot f ⧸ Ideal.span {(p : AdjoinRoot f), AdjoinRoot.mk f g} :=
  (Ideal.Quotient.lift (Ideal.span {(p : ℤ)}) (Int.castRingHom _) (fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, map_natCast, natCast_eq_zero_quot, zero_mul])).comp
    (Int.quotientSpanNatEquivZMod p).symm.toRingHom

/-- The inverse map `𝔽_p[x]/(ḡ) → ℤ[x]/(f, p, g(x))`, `x ↦ x`. -/
noncomputable def fromResidue :
    AdjoinRoot (g.map (Int.castRingHom (ZMod p))) →+*
      AdjoinRoot f ⧸ Ideal.span {(p : AdjoinRoot f), AdjoinRoot.mk f g} :=
  AdjoinRoot.lift (zmodToQuot f g p) (Ideal.Quotient.mk _ (AdjoinRoot.root f)) (by
    rw [Polynomial.eval₂_map, show (zmodToQuot f g p).comp (Int.castRingHom (ZMod p)) =
      (Ideal.Quotient.mk _).comp (algebraMap ℤ (AdjoinRoot f)) from RingHom.ext_int _ _,
      ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, AdjoinRoot.aeval_eq,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

/-- `ℤ[x]/(f, p, g(x)) ≅ 𝔽_p[x]/(ḡ)` whenever `ḡ ∣ f̄`. -/
noncomputable def quotEquivResidue
    (hdvd : g.map (Int.castRingHom (ZMod p)) ∣ f.map (Int.castRingHom (ZMod p))) :
    (AdjoinRoot f ⧸ Ideal.span {(p : AdjoinRoot f), AdjoinRoot.mk f g}) ≃+*
      AdjoinRoot (g.map (Int.castRingHom (ZMod p))) :=
  RingEquiv.ofRingHom (Ideal.Quotient.lift _ (toResidue f g p hdvd) (toResidue_eq_zero f g p hdvd))
    (fromResidue f g p)
    (by
      apply AdjoinRoot.ringHom_ext
      · exact RingHom.ext_zmod _ _
      · simp [toResidue, fromResidue])
    (by
      apply Ideal.Quotient.ringHom_ext
      apply AdjoinRoot.ringHom_ext
      · exact RingHom.ext_int _ _
      · simp [toResidue, fromResidue])

/-- If `g` is monic and `ḡ` is irreducible and divides `f̄`, then `(p, g(x))` is a maximal ideal of
`ℤ[x]/(f)` with residue field of order `p ^ deg g`. -/
theorem isMaximal_and_card (hg : g.Monic) (hirr : Irreducible (g.map (Int.castRingHom (ZMod p))))
    (hdvd : g.map (Int.castRingHom (ZMod p)) ∣ f.map (Int.castRingHom (ZMod p))) :
    (Ideal.span {(p : AdjoinRoot f), AdjoinRoot.mk f g}).IsMaximal ∧
      Nat.card (AdjoinRoot f ⧸ Ideal.span {(p : AdjoinRoot f), AdjoinRoot.mk f g}) =
        p ^ g.natDegree := by
  have : Fact (Irreducible (g.map (Int.castRingHom (ZMod p)))) := ⟨hirr⟩
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let e := quotEquivResidue f g p hdvd
  refine ⟨Ideal.Quotient.maximal_of_isField _ (MulEquiv.isField (Field.toIsField _) e.toMulEquiv),
    ?_⟩
  let pb := AdjoinRoot.powerBasis' (hg.map (Int.castRingHom (ZMod p)))
  rw [Nat.card_congr e.toEquiv, Nat.card_congr pb.basis.equivFun.toEquiv, Nat.card_fun,
    Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin, ← hg.natDegree_map
    (Int.castRingHom (ZMod p))]
  rfl

end Aux.ch3b

section CubicModels

/-- `ℤ[∛2]`, modelled as `ℤ[x]/(x³ - 2)`. -/
local notation "𝔖" => AdjoinRoot (X ^ 3 - 2 : ℤ[X])

/-- `∛2 ∈ ℤ[∛2]`. -/
local notation "ϑ" => AdjoinRoot.root (X ^ 3 - 2 : ℤ[X])

/-- **`X17.d`** — Marcus, Ex. 3.12–3.13 (p. 58); the splitting of `5` in `ℤ[∛2]` (Ex. 3.12).
In `ℤ[∛2] = ℤ[x]/(x³ - 2)` with `α = ∛2`: `5 = (5, α + 2)(5, α² + 3α - 1)`, where `(5, α + 2)` is
a prime with residue field of order `5` and `(5, α² + 3α - 1)` is a prime with residue field of
order `25`. -/
theorem X17.d :
    Ideal.span {(5 : 𝔖)} = Ideal.span {(5 : 𝔖), ϑ + 2} * Ideal.span {(5 : 𝔖), ϑ ^ 2 + 3 * ϑ - 1} ∧
      (Ideal.span {(5 : 𝔖), ϑ + 2}).IsMaximal ∧ Nat.card (𝔖 ⧸ Ideal.span {(5 : 𝔖), ϑ + 2}) = 5 ∧
      (Ideal.span {(5 : 𝔖), ϑ ^ 2 + 3 * ϑ - 1}).IsMaximal ∧
      Nat.card (𝔖 ⧸ Ideal.span {(5 : 𝔖), ϑ ^ 2 + 3 * ϑ - 1}) = 25 := by
  have hroots : ∀ x : ZMod 5, x ^ 2 + 3 * x - 1 ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hα : ϑ ^ 3 = 2 := by
    have h : AdjoinRoot.mk (X ^ 3 - 2 : ℤ[X]) (X ^ 3 - 2) = 0 := AdjoinRoot.mk_self
    rw [map_sub, map_pow, AdjoinRoot.mk_X, map_ofNat] at h
    exact sub_eq_zero.mp h
  have h5 : (5 : (ZMod 5)[X]) = 0 := by
    rw [← map_ofNat C 5, show (5 : ZMod 5) = 0 from rfl, map_zero]
  have hf : (X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom (ZMod 5)) =
      (X + 2) * (X ^ 2 + 3 * X - 1) := by
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
    linear_combination (-(X ^ 2 + X)) * h5
  have hg1 : (X + 2 : ℤ[X]).map (Int.castRingHom (ZMod 5)) = X + 2 := by
    simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_ofNat]
  have hg2 : (X ^ 2 + 3 * X - 1 : ℤ[X]).map (Int.castRingHom (ZMod 5)) = X ^ 2 + 3 * X - 1 := by
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_one]
  have hirr2 : Irreducible (X ^ 2 + 3 * X - 1 : (ZMod 5)[X]) := by
    have hdeg : (X ^ 2 + 3 * X - 1 : (ZMod 5)[X]).natDegree = 2 := by compute_degree!
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
      (by rw [hdeg]; decide) fun x => ?_
    rw [Polynomial.IsRoot.def]
    simp only [eval_sub, eval_add, eval_pow, eval_mul, eval_X, eval_ofNat, eval_one]
    exact hroots x
  obtain ⟨hmax1, hcard1⟩ := Aux.ch3b.isMaximal_and_card (X ^ 3 - 2) (X + 2) 5 (by monicity!)
    (by rw [hg1]; exact Polynomial.irreducible_of_degree_eq_one (by compute_degree!))
    (by rw [hg1, hf]; exact dvd_mul_right _ _)
  obtain ⟨hmax2, hcard2⟩ := Aux.ch3b.isMaximal_and_card (X ^ 3 - 2) (X ^ 2 + 3 * X - 1) 5
    (by monicity!) (by rw [hg2]; exact hirr2) (by rw [hg2, hf]; exact dvd_mul_left _ _)
  have hmk1 : AdjoinRoot.mk (X ^ 3 - 2 : ℤ[X]) (X + 2) = ϑ + 2 := by
    rw [map_add, AdjoinRoot.mk_X, map_ofNat]
  have hmk2 : AdjoinRoot.mk (X ^ 3 - 2 : ℤ[X]) (X ^ 2 + 3 * X - 1) = ϑ ^ 2 + 3 * ϑ - 1 := by
    rw [map_sub, map_add, map_pow, map_mul, AdjoinRoot.mk_X, map_ofNat, map_one]
  have hd1 : (X + 2 : ℤ[X]).natDegree = 1 := by compute_degree!
  have hd2 : (X ^ 2 + 3 * X - 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  rw [hmk1, Nat.cast_ofNat] at hmax1 hcard1
  rw [hmk2, Nat.cast_ofNat] at hmax2 hcard2
  rw [hd1, pow_one] at hcard1
  rw [hd2, show (5 : ℕ) ^ 2 = 25 by norm_num] at hcard2
  exact ⟨X17.a ϑ hα, hmax1, hcard1, hmax2, hcard2⟩

/-- **`X17.e`** — Marcus, Ex. 3.12–3.13 (p. 58); the ramified primes `2, 3` in `ℤ[∛2]` (Ex. 3.12).
In `ℤ[∛2] = ℤ[x]/(x³ - 2)` with `α = ∛2`: `2 = (α)³` and `3 = (α + 1)³`, where `(α)` and `(α + 1)`
are primes with residue fields of orders `2` and `3`. -/
theorem X17.e :
    Ideal.span {(2 : 𝔖)} = Ideal.span {ϑ} ^ 3 ∧ (Ideal.span {ϑ}).IsMaximal ∧
      Nat.card (𝔖 ⧸ Ideal.span {ϑ}) = 2 ∧
      Ideal.span {(3 : 𝔖)} = Ideal.span {ϑ + 1} ^ 3 ∧ (Ideal.span {ϑ + 1}).IsMaximal ∧
      Nat.card (𝔖 ⧸ Ideal.span {ϑ + 1}) = 3 := by
  have hα : ϑ ^ 3 = 2 := by
    have h : AdjoinRoot.mk (X ^ 3 - 2 : ℤ[X]) (X ^ 3 - 2) = 0 := AdjoinRoot.mk_self
    rw [map_sub, map_pow, AdjoinRoot.mk_X, map_ofNat] at h
    exact sub_eq_zero.mp h
  have h3a : (3 : 𝔖) = (ϑ + 1) ^ 3 * (ϑ - 1) := by linear_combination (-(ϑ + 2)) * hα
  have h3b : (ϑ + 1) ^ 3 = 3 * (ϑ ^ 2 + ϑ + 1) := by linear_combination hα
  -- the prime `2`
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2z : (2 : (ZMod 2)[X]) = 0 := by
    rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
  obtain ⟨hmax2, hcard2⟩ := Aux.ch3b.isMaximal_and_card (X ^ 3 - 2) X 2 monic_X
    (by rw [Polynomial.map_X]; exact irreducible_X)
    (by
      rw [Polynomial.map_X]
      refine ⟨X ^ 2, ?_⟩
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
      linear_combination (-1 : (ZMod 2)[X]) * h2z)
  have hJ2 : Ideal.span {((2 : ℕ) : 𝔖), AdjoinRoot.mk (X ^ 3 - 2 : ℤ[X]) X} = Ideal.span {ϑ} := by
    rw [AdjoinRoot.mk_X, Nat.cast_ofNat]
    refine le_antisymm (Ideal.span_le.mpr fun x hx => ?_) (Ideal.span_mono (by simp))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Ideal.mem_span_singleton.mpr ⟨ϑ ^ 2, by rw [← hα]; ring⟩
    · exact Ideal.subset_span rfl
  rw [hJ2] at hmax2 hcard2
  rw [natDegree_X, pow_one] at hcard2
  -- the prime `3`
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3z : (3 : (ZMod 3)[X]) = 0 := by
    rw [← map_ofNat C 3, show (3 : ZMod 3) = 0 from rfl, map_zero]
  have hg3 : (X + 1 : ℤ[X]).map (Int.castRingHom (ZMod 3)) = X + 1 := by
    simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_one]
  obtain ⟨hmax3, hcard3⟩ := Aux.ch3b.isMaximal_and_card (X ^ 3 - 2) (X + 1) 3 (by monicity!)
    (by rw [hg3]; exact Polynomial.irreducible_of_degree_eq_one (by compute_degree!))
    (by
      rw [hg3]
      refine ⟨(X + 1) ^ 2, ?_⟩
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
      linear_combination (-(X ^ 2 + X + 1) : (ZMod 3)[X]) * h3z)
  have hJ3 : Ideal.span {((3 : ℕ) : 𝔖), AdjoinRoot.mk (X ^ 3 - 2 : ℤ[X]) (X + 1)} =
      Ideal.span {ϑ + 1} := by
    rw [map_add, AdjoinRoot.mk_X, map_one, Nat.cast_ofNat]
    refine le_antisymm (Ideal.span_le.mpr fun x hx => ?_) (Ideal.span_mono (by simp))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Ideal.mem_span_singleton.mpr ⟨(ϑ + 1) ^ 2 * (ϑ - 1), by rw [h3a]; ring⟩
    · exact Ideal.subset_span rfl
  have hd3 : (X + 1 : ℤ[X]).natDegree = 1 := by compute_degree!
  rw [hJ3] at hmax3 hcard3
  rw [hd3, pow_one] at hcard3
  refine ⟨by rw [Ideal.span_singleton_pow, hα], hmax2, hcard2, ?_, hmax3, hcard3⟩
  rw [Ideal.span_singleton_pow]
  exact le_antisymm (Ideal.span_singleton_le_span_singleton.mpr ⟨ϑ - 1, h3a⟩)
    (Ideal.span_singleton_le_span_singleton.mpr ⟨ϑ ^ 2 + ϑ + 1, h3b⟩)

/-- `ℤ[α]` with `α³ = α + 1`, modelled as `ℤ[x]/(x³ - x - 1)`. -/
local notation "𝔗" => AdjoinRoot (X ^ 3 - X - 1 : ℤ[X])

/-- The root `α` of `x³ - x - 1` in `ℤ[α]`. -/
local notation "τ" => AdjoinRoot.root (X ^ 3 - X - 1 : ℤ[X])

/-- **`X17.f`** — Marcus, Ex. 3.12–3.13 (p. 58); the splitting of `23` for `x³ - x - 1` (Ex. 3.13).
In `ℤ[α] = ℤ[x]/(x³ - x - 1)`: `23 = (23, α - 10)² (23, α - 3)`, where `(23, α - 10)` and
`(23, α - 3)` are coprime primes, each with residue field of order `23`. -/
theorem X17.f :
    Ideal.span {(23 : 𝔗)} = Ideal.span {(23 : 𝔗), τ - 10} ^ 2 * Ideal.span {(23 : 𝔗), τ - 3} ∧
      Ideal.span {(23 : 𝔗), τ - 10} ⊔ Ideal.span {(23 : 𝔗), τ - 3} = ⊤ ∧
      (Ideal.span {(23 : 𝔗), τ - 10}).IsMaximal ∧
      Nat.card (𝔗 ⧸ Ideal.span {(23 : 𝔗), τ - 10}) = 23 ∧
      (Ideal.span {(23 : 𝔗), τ - 3}).IsMaximal ∧
      Nat.card (𝔗 ⧸ Ideal.span {(23 : 𝔗), τ - 3}) = 23 := by
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  have hα : τ ^ 3 = τ + 1 := by
    have h : AdjoinRoot.mk (X ^ 3 - X - 1 : ℤ[X]) (X ^ 3 - X - 1) = 0 := AdjoinRoot.mk_self
    rw [map_sub, map_sub, map_pow, AdjoinRoot.mk_X, map_one] at h
    linear_combination h
  have h23 : (23 : (ZMod 23)[X]) = 0 := by
    rw [← map_ofNat C 23, show (23 : ZMod 23) = 0 from rfl, map_zero]
  have hf : (X ^ 3 - X - 1 : ℤ[X]).map (Int.castRingHom (ZMod 23)) =
      (X - 10) * ((X - 10) * (X - 3)) := by
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    linear_combination (X ^ 2 - 7 * X + 13) * h23
  have hg1 : (X - 10 : ℤ[X]).map (Int.castRingHom (ZMod 23)) = X - 10 := by
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_ofNat]
  have hg2 : (X - 3 : ℤ[X]).map (Int.castRingHom (ZMod 23)) = X - 3 := by
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_ofNat]
  obtain ⟨hmax1, hcard1⟩ := Aux.ch3b.isMaximal_and_card (X ^ 3 - X - 1) (X - 10) 23
    (by monicity!) (by rw [hg1]; exact Polynomial.irreducible_of_degree_eq_one (by compute_degree!))
    (by rw [hg1, hf]; exact dvd_mul_right _ _)
  obtain ⟨hmax2, hcard2⟩ := Aux.ch3b.isMaximal_and_card (X ^ 3 - X - 1) (X - 3) 23
    (by monicity!) (by rw [hg2]; exact Polynomial.irreducible_of_degree_eq_one (by compute_degree!))
    (by rw [hg2, hf]; exact Dvd.dvd.mul_left (dvd_mul_left _ _) _)
  have hmk1 : AdjoinRoot.mk (X ^ 3 - X - 1 : ℤ[X]) (X - 10) = τ - 10 := by
    rw [map_sub, AdjoinRoot.mk_X, map_ofNat]
  have hmk2 : AdjoinRoot.mk (X ^ 3 - X - 1 : ℤ[X]) (X - 3) = τ - 3 := by
    rw [map_sub, AdjoinRoot.mk_X, map_ofNat]
  have hd1 : (X - 10 : ℤ[X]).natDegree = 1 := by compute_degree!
  have hd2 : (X - 3 : ℤ[X]).natDegree = 1 := by compute_degree!
  rw [hmk1, Nat.cast_ofNat] at hmax1 hcard1
  rw [hmk2, Nat.cast_ofNat] at hmax2 hcard2
  rw [hd1, pow_one] at hcard1
  rw [hd2, pow_one] at hcard2
  obtain ⟨hprod, -, hcop⟩ := X17.b τ hα
  exact ⟨hprod, hcop, hmax1, hcard1, hmax2, hcard2⟩

/-- **`X17.g`** — Marcus, Ex. 3.12–3.13 (p. 58); the cubic of Ex. 3.13 has discriminant `-23`. -/
theorem X17.g : (X ^ 3 - X - 1 : ℤ[X]).discr = -23 := by
  rw [Polynomial.discr_of_degree_eq_three (by compute_degree <;> norm_num)]
  norm_num [coeff_sub, coeff_X_pow, coeff_X, coeff_one]

end CubicModels

end Cubics

/-! ### Ex. 3.14–3.15: the relative ideal norm -/

section RelNorm

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- **`X18.a`** — Marcus, Ex. 3.14–3.15 (pp. 58–59); the norm of a prime.
For a prime `Q` of `𝓞 L` over the prime `P` of `𝓞 K`, `N^L_K(Q) = P ^ f(Q|P)`. -/
theorem X18.a (P : Ideal (𝓞 K)) [P.IsMaximal] (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver P] :
    Ideal.relNorm (𝓞 K) Q = P ^ Q.inertiaDeg (𝓞 K) :=
  Ideal.relNorm_eq_pow_of_isMaximal Q P

/-- **`X18.b`** — Marcus, Ex. 3.14–3.15 (pp. 58–59); multiplicativity.
`N^L_K(I J) = N^L_K(I) N^L_K(J)`. -/
theorem X18.b (I J : Ideal (𝓞 L)) :
    Ideal.relNorm (𝓞 K) (I * J) = Ideal.relNorm (𝓞 K) I * Ideal.relNorm (𝓞 K) J :=
  map_mul _ I J

/-- **`X18.c`** — Marcus, Ex. 3.14–3.15 (pp. 58–59); principal ideals.
`N^L_K(α 𝓞 L)` is the principal ideal generated by `N^L_K(α) ∈ 𝓞 K`, the field norm of `α`. -/
theorem X18.c (α : 𝓞 L) :
    Ideal.relNorm (𝓞 K) (Ideal.span {α}) = Ideal.span {Algebra.intNorm (𝓞 K) (𝓞 L) α} ∧
      algebraMap (𝓞 K) K (Algebra.intNorm (𝓞 K) (𝓞 L) α) =
        Algebra.norm K (algebraMap (𝓞 L) L α) :=
  ⟨Ideal.relNorm_singleton _ α, Algebra.algebraMap_intNorm α⟩

/-- **`X18.d`** — Marcus, Ex. 3.14–3.15 (pp. 58–59); extended ideals.
`N^L_K(I 𝓞 L) = I ^ [L : K]`. -/
theorem X18.d (I : Ideal (𝓞 K)) :
    Ideal.relNorm (𝓞 K) (I.map (algebraMap (𝓞 K) (𝓞 L))) = I ^ Module.finrank K L := by
  rw [Ideal.relNorm_algebraMap, IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]

/-- **`X18.e`** — Marcus, Ex. 3.14–3.15 (pp. 58–59); absolute norms.
`‖N^L_K(I)‖ = ‖I‖`. -/
theorem X18.e (I : Ideal (𝓞 L)) :
    Ideal.absNorm (Ideal.relNorm (𝓞 K) I) = Ideal.absNorm I :=
  Ideal.absNorm_relNorm (𝓞 K) (𝓞 L) I

end RelNorm

/-! ### Ex. 3.30: completely split primes -/

section SplitPrimes

namespace Aux.ch3b

/-- If a rational prime splits completely in a number field `M` containing `K`, it splits
completely in `K`. -/
theorem ncard_primesOver_eq_finrank_of_tower (K M : Type*) [Field K] [NumberField K] [Field M]
    [NumberField M] [Algebra K M] (P : Ideal ℤ) [P.IsMaximal]
    (hM : (P.primesOver (𝓞 M)).ncard = Module.finrank ℤ (𝓞 M)) :
    (P.primesOver (𝓞 K)).ncard = Module.finrank ℤ (𝓞 K) := by
  rw [Ideal.ncard_primesOver_eq_finrank_iff_forall_ramificationIdx_eq_one_and_inertiaDeg_eq_one]
    at hM ⊢
  rintro Q ⟨hQ, hQP⟩
  have : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q P
  obtain ⟨Q', hQ'm, hQ'Q⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) Q
  have : Q'.LiesOver P := Ideal.LiesOver.trans Q' Q P
  obtain ⟨he, hf⟩ := hM Q' ⟨hQ'm.isPrime, this⟩
  rw [Ideal.ramificationIdx_tower (R := ℤ) Q Q'] at he
  rw [Ideal.inertiaDeg_tower (R := ℤ) Q Q'] at hf
  exact ⟨Nat.eq_one_of_mul_eq_one_right he, Nat.eq_one_of_mul_eq_one_right hf⟩

end Aux.ch3b

/-- **`X22`** — Marcus, Ex. 3.30 (p. 62).
In every number field `K`, infinitely many rational primes `p` split completely in `𝓞 K`, i.e.
have `[K : ℚ]` primes of `𝓞 K` above them. -/
theorem X22 (K : Type*) [Field K] [NumberField K] :
    {p : ℕ | p.Prime ∧
      ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = Module.finrank ℚ K}.Infinite := by
  -- A finite Galois extension `M / ℚ` containing `K`: the normal closure in an algebraic closure.
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := Algebra.IsAlgebraic.trans ℚ K _
  have : IsAlgClosure ℚ (AlgebraicClosure K) := ⟨inferInstance, inferInstance⟩
  have : Normal ℚ (AlgebraicClosure K) := IsAlgClosure.normal ℚ _
  let M := IntermediateField.normalClosure ℚ K (AlgebraicClosure K)
  have : NumberField M := {}
  have : IsGalois ℚ M := {}
  -- Chebotarev: infinitely many primes of `𝓞 ℚ` split completely in `M`.
  have hinf := NumberField.Chebotarev.infinite_frobeniusPrimeSet ℚ M 1
  rw [NumberField.Chebotarev.frobeniusPrimeSet_one_eq_setOf_ncard_primesOver_eq_finrank] at hinf
  have hinj : Set.InjOn (fun v : HeightOneSpectrum (𝓞 ℚ) => Rat.HeightOneSpectrum.natGenerator v)
      {v | (v.asIdeal.primesOver (𝓞 M)).ncard = Module.finrank ℚ M} := by
    intro v _ w _ h
    exact HeightOneSpectrum.ext (by
      rw [Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator v,
        Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator w]
      exact congrArg (fun n : ℕ => Ideal.span {(n : 𝓞 ℚ)}) h)
  refine (hinf.image hinj).mono ?_
  rintro _ ⟨v, hv, rfl⟩
  have hp := Rat.HeightOneSpectrum.prime_natGenerator v
  refine ⟨hp, ?_⟩
  -- The primes of `𝓞 M` over `v` are those over the rational prime `p` of `v`.
  have hvv : v.asIdeal.LiesOver v.asIdeal :=
    ⟨by rw [Ideal.under_def, Algebra.algebraMap_self, Ideal.comap_id]⟩
  have : v.asIdeal.LiesOver (Ideal.span {((Rat.HeightOneSpectrum.natGenerator v : ℕ) : ℤ)}) := by
    have := Rat.HeightOneSpectrum.liesOver_span_absNorm v v.asIdeal
    rwa [Rat.HeightOneSpectrum.absNorm_asIdeal] at this
  have hset := Ideal.primesOver_under_ringOfIntegers_rat_eq (S := 𝓞 M)
    (p := Ideal.span {((Rat.HeightOneSpectrum.natGenerator v : ℕ) : ℤ)}) v.asIdeal
  rw [← hvv.over] at hset
  have : Fact (Rat.HeightOneSpectrum.natGenerator v).Prime := ⟨hp⟩
  have hM : ((Ideal.span {((Rat.HeightOneSpectrum.natGenerator v : ℕ) : ℤ)}).primesOver
      (𝓞 M)).ncard = Module.finrank ℤ (𝓞 M) := by
    rw [← hset, RingOfIntegers.rank]
    exact hv
  rw [← RingOfIntegers.rank]
  exact Aux.ch3b.ncard_primesOver_eq_finrank_of_tower K M _ hM

end SplitPrimes

/-! ### Ex. 3.31: the group of fractional ideals -/

section FractionalIdeals

variable (R : Type*) [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K]

namespace Aux.ch3b

/-- The exponent vector `v ↦ ord_v(I)` of a fractional ideal, as a finitely supported function. -/
noncomputable def fracIdealExps (I : FractionalIdeal R⁰ K) : HeightOneSpectrum R →₀ ℤ :=
  Finsupp.ofSupportFinite (fun v => FractionalIdeal.count K v I)
    (Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors I))

theorem fracIdealExps_apply (I : FractionalIdeal R⁰ K) (v : HeightOneSpectrum R) :
    fracIdealExps R K I v = FractionalIdeal.count K v I :=
  rfl

/-- The product `∏ v ^ n_v` of a finitely supported exponent vector. -/
noncomputable def fracIdealProd (n : HeightOneSpectrum R →₀ ℤ) : FractionalIdeal R⁰ K :=
  n.prod fun v k => (v.asIdeal : FractionalIdeal R⁰ K) ^ k

theorem fracIdealProd_ne_zero (n : HeightOneSpectrum R →₀ ℤ) : fracIdealProd R K n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun v _ =>
    zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)

/-- Two nonzero fractional ideals with the same exponents are equal. -/
theorem eq_of_count_eq {I J : FractionalIdeal R⁰ K} (hI : I ≠ 0) (hJ : J ≠ 0)
    (h : ∀ v, FractionalIdeal.count K v I = FractionalIdeal.count K v J) : I = J := by
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' K hI,
    ← FractionalIdeal.finprod_heightOneSpectrum_factorization' K hJ]
  exact finprod_congr fun v => by rw [h v]

/-- The group of nonzero fractional ideals is the free abelian group on the primes. -/
noncomputable def fracIdealEquiv :
    (FractionalIdeal R⁰ K)ˣ ≃* Multiplicative (HeightOneSpectrum R →₀ ℤ) where
  toFun I := Multiplicative.ofAdd (fracIdealExps R K I)
  invFun n := Units.mk0 (fracIdealProd R K n.toAdd) (fracIdealProd_ne_zero R K _)
  left_inv I := by
    apply Units.ext
    change fracIdealProd R K (fracIdealExps R K I) = I
    refine eq_of_count_eq R K (fracIdealProd_ne_zero R K _) I.ne_zero fun v => ?_
    rw [fracIdealProd, FractionalIdeal.count_finsuppProd, fracIdealExps_apply]
  right_inv n := by
    apply Multiplicative.toAdd.injective
    ext v
    rw [toAdd_ofAdd, fracIdealExps_apply, Units.val_mk0, fracIdealProd,
      FractionalIdeal.count_finsuppProd]
  map_mul' I J := by
    apply Multiplicative.toAdd.injective
    ext v
    rw [toAdd_ofAdd, toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, Finsupp.add_apply,
      fracIdealExps_apply, fracIdealExps_apply, fracIdealExps_apply, Units.val_mul,
      FractionalIdeal.count_mul K v I.ne_zero J.ne_zero]

end Aux.ch3b

/-- **`X23`** — Marcus, Ex. 3.31–3.32 (pp. 62–63).
For a Dedekind domain `R` with fraction field `K`, the nonzero fractional ideals form a group
(each `I ≠ 0` has inverse `I⁻¹ = {x : x I ⊆ R}`), every nonzero fractional ideal is uniquely
`∏ P ^ m_P` with finitely many nonzero `m_P ∈ ℤ`, and so this group is the free abelian group on
the nonzero primes. -/
theorem X23 :
    (∀ I : FractionalIdeal R⁰ K, I ≠ 0 →
      I * I⁻¹ = 1 ∧ ∀ x : K, x ∈ I⁻¹ ↔ ∀ y ∈ I, ∃ r : R, algebraMap R K r = x * y) ∧
    (∀ I : FractionalIdeal R⁰ K, IsUnit I ↔ I ≠ 0) ∧
    (∀ I : FractionalIdeal R⁰ K, I ≠ 0 →
      ∃! n : HeightOneSpectrum R →₀ ℤ,
        n.prod (fun v k => (v.asIdeal : FractionalIdeal R⁰ K) ^ k) = I) ∧
    ∃ e : (FractionalIdeal R⁰ K)ˣ ≃* Multiplicative (HeightOneSpectrum R →₀ ℤ),
      ∀ v : HeightOneSpectrum R,
        ((e.symm (Multiplicative.ofAdd (Finsupp.single v 1)) : (FractionalIdeal R⁰ K)ˣ) :
          FractionalIdeal R⁰ K) = v.asIdeal := by
  refine ⟨fun I hI => ⟨mul_inv_cancel₀ hI, fun x => ?_⟩, fun I => isUnit_iff_ne_zero,
    fun I hI => ⟨Aux.ch3b.fracIdealExps R K I, ?_, fun n hn => ?_⟩,
    ⟨Aux.ch3b.fracIdealEquiv R K, fun v => ?_⟩⟩
  · rw [FractionalIdeal.mem_inv_iff hI]
    exact forall₂_congr fun y _ => FractionalIdeal.mem_one_iff R⁰
  · exact Aux.ch3b.eq_of_count_eq R K (Aux.ch3b.fracIdealProd_ne_zero R K _) hI fun v => by
      rw [FractionalIdeal.count_finsuppProd, Aux.ch3b.fracIdealExps_apply]
  · ext v
    rw [Aux.ch3b.fracIdealExps_apply, ← hn, FractionalIdeal.count_finsuppProd]
  · change Aux.ch3b.fracIdealProd R K (Finsupp.single v 1) = _
    rw [Aux.ch3b.fracIdealProd, Finsupp.prod_single_index (zpow_zero _), zpow_one]

end FractionalIdeals

end Marcus
