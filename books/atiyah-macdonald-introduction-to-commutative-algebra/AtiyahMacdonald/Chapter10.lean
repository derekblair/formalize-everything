module

public import Mathlib.Algebra.Module.SpanRankOperations
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Ideal.IsPrimary

public section

/-! Dimension theory (FE #200). Numbers refer to the supplied edition, chapter 11. -/
namespace AtiyahMacdonald.Chapter10

open IsLocalRing
open scoped nonZeroDivisors

variable (A : Type*) [CommRing A]

/-- Exercise 6. -/
theorem polynomialBounds :
    ringKrullDim A + 1 ≤ ringKrullDim (Polynomial A) ∧
    ringKrullDim (Polynomial A) ≤ 2 * ringKrullDim A + 1 :=
  ⟨ringKrullDim_succ_le_ringKrullDim_polynomial, Polynomial.ringKrullDim_le⟩

variable [IsNoetherianRing A]

/-- Exercise 7. -/
theorem polynomialDimension (n : ℕ) :
    ringKrullDim (Polynomial A) = ringKrullDim A + 1 ∧
    ringKrullDim (MvPolynomial (Fin n) A) = ringKrullDim A + n := by
  refine ⟨Polynomial.ringKrullDim_of_isNoetherianRing, ?_⟩
  simp [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite]

/-- 11.12. Height strictly decreases along any proper descent. -/
theorem primeDescent :
    (∀ p : Ideal A, p.IsPrime → p.height < ⊤) ∧ WellFoundedLT (PrimeSpectrum A) := by
  refine ⟨fun p hp => Ideal.height_lt_top_of_isPrime, ?_⟩
  exact Subrelation.wf (r := InvImage (· < ·) (fun p : PrimeSpectrum A => p.asIdeal.height))
    (fun {p q} h => Ideal.height_strict_mono_of_isPrime_of_isPrime (I := p.asIdeal) (J := q.asIdeal) h)
    (InvImage.wf _ wellFounded_lt)

/-- 11.16. Repeated generators are allowed. -/
theorem heightBound {r : ℕ} (x : Fin r → A) (p : Ideal A)
    (hp : p ∈ (Ideal.span (Set.range x)).minimalPrimes) : p.height ≤ r := by
  apply (Ideal.height_le_ncard_of_mem_minimalPrimes_span (Set.finite_range x) hp).trans
  rw [← Set.image_univ]
  exact_mod_cast (show (x '' Set.univ).ncard ≤ r from by simpa using Set.ncard_image_le (s := Set.univ) (f := x))

/-- 11.17. -/
theorem principalHeight (x : A) (hx : x ∈ A⁰) (hu : ¬ IsUnit x)
    (p : Ideal A) (hp : p ∈ (Ideal.span {x}).minimalPrimes) : p.height = 1 :=
  le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hp)
    ((Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors hx hu).symm.le.trans
      (Ideal.height_mono hp.1.2))

variable [IsLocalRing A]

/-- 11.11. -/
theorem finiteDimension : FiniteRingKrullDim A := inferInstance

/-- 11.15. -/
theorem embeddingDimension :
    ringKrullDim A ≤ Module.finrank (ResidueField A) (CotangentSpace A) := by
  rw [← spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
  exact ringKrullDim_le_spanFinrank_maximalIdeal A

/-- 11.18. -/
theorem hypersurfaceDimension (x : A) (hx : x ∈ maximalIdeal A) (hr : x ∈ A⁰) :
    ringKrullDim (A ⧸ Ideal.span {x}) + 1 = ringKrullDim A :=
  ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors hr hx

/-- The last two conditions in 11.22. -/
theorem regularCriteria :
    Module.finrank (ResidueField A) (CotangentSpace A) = ringKrullDim A ↔
      (maximalIdeal A).spanFinrank = ringKrullDim A := by
  rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]

end AtiyahMacdonald.Chapter10
