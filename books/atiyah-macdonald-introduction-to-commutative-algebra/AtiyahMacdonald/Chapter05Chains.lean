module

public import Mathlib.RingTheory.IntegralClosure.GoingDown
public import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
public import Mathlib.Tactic.TFAE

public section

namespace AtiyahMacdonald.Chapter05

open Algebra Ideal

/-- Successive comparisons suffice, in either direction. Only the first n
entries of a sequence matter. -/
def ChainPrefix {X : Type*} (r : X → X → Prop) (p : ℕ → X) (n : ℕ) :=
  ∀ i, i + 1 < n → r (p i) (p (i + 1))

theorem extendChain {X Y : Type*} {r : X → X → Prop} {s : Y → Y → Prop}
    (f : Y → X) (onto : Function.Surjective f)
    (step : ∀ y x, r (f y) x → ∃ z, s y z ∧ f z = x)
    {m n : ℕ} (hm : m ≤ n) (p : ℕ → X) (q : ℕ → Y)
    (hp : ChainPrefix r p n) (hq : ChainPrefix s q m) (e : ∀ i < m, f (q i) = p i) :
    ∃ t, ChainPrefix s t n ∧ (∀ i < n, f (t i) = p i) ∧ ∀ i < m, t i = q i := by
  induction n, hm using Nat.le_induction with
  | base => exact ⟨q, hq, e, fun _ _ ↦ rfl⟩
  | succ n hn ih =>
    obtain ⟨t, ht, he, eq⟩ := ih fun i hi ↦ hp i (by omega)
    obtain ⟨z, hz, hs⟩ : ∃ z, f z = p n ∧ ∀ i, i + 1 = n → s (t i) z := by
      cases n with
      | zero =>
        obtain ⟨z, hz⟩ := onto (p 0)
        exact ⟨z, hz, by simp⟩
      | succ k =>
        obtain ⟨z, h, hz⟩ := step (t k) (p (k+1)) (by rw [he k (by omega)]; exact hp k (by omega))
        exact ⟨z, hz, by simpa⟩
    refine ⟨fun i ↦ if i = n then z else t i, ?_, ?_, ?_⟩
    · intro i hi
      dsimp
      rw [ite_eq_right (show i ≠ n by omega)]
      split
      · exact hs i ‹_›
      · exact ht i (by omega)
    · intro i hi
      by_cases h : i = n
      · simpa [h] using hz
      · simpa [h] using he i (by omega)
    · intro i hi
      simpa [show i ≠ n by omega] using eq i hi

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

open PrimeSpectrum

variable [Algebra.IsIntegral A B] [FaithfulSMul A B]

theorem ontoSpec : Function.Surjective (PrimeSpectrum.comap (algebraMap A B)) := by
  intro p
  obtain ⟨Q, hp, he⟩ := (inferInstance : Nonempty (primesOver p.asIdeal B)).some
  exact ⟨⟨Q, hp⟩, PrimeSpectrum.ext he.over.symm⟩

/-- 5.11 -/
theorem goingUp {m n : ℕ} (hm : m < n) (p : ℕ → PrimeSpectrum A) (q : ℕ → PrimeSpectrum B)
    (hp : ChainPrefix (· ≤ ·) p n) (hq : ChainPrefix (· ≤ ·) q m)
    (e : ∀ i < m, (q i).asIdeal.under A = (p i).asIdeal) :
    ∃ t : ℕ → PrimeSpectrum B, ChainPrefix (· ≤ ·) t n ∧
      (∀ i < n, (t i).asIdeal.under A = (p i).asIdeal) ∧ ∀ i < m, t i = q i := by
  have step : ∀ (y : PrimeSpectrum B) (x : PrimeSpectrum A), PrimeSpectrum.comap (algebraMap A B) y ≤ x →
      ∃ z ≥ y, PrimeSpectrum.comap (algebraMap A B) z = x := by
    intro y x h
    obtain ⟨Q, hl, hQ, eQ⟩ := exists_ideal_over_prime_of_isIntegral x.asIdeal y.asIdeal h
    exact ⟨⟨Q, hQ⟩, hl, PrimeSpectrum.ext eQ⟩
  obtain ⟨t, ht, he, eq⟩ := extendChain _ ontoSpec step hm.le p q hp hq
    fun i hi ↦ PrimeSpectrum.ext (e i hi)
  exact ⟨t, ht, fun i hi ↦ congrArg asIdeal (he i hi), eq⟩

/-- 5.16 -/
theorem goingDown [IsDomain A] [IsDomain B] [IsIntegrallyClosed A]
    {m n : ℕ} (hm : m < n) (p : ℕ → PrimeSpectrum A) (q : ℕ → PrimeSpectrum B)
    (hp : ChainPrefix (· ≥ ·) p n) (hq : ChainPrefix (· ≥ ·) q m)
    (e : ∀ i < m, (q i).asIdeal.under A = (p i).asIdeal) :
    ∃ t : ℕ → PrimeSpectrum B, ChainPrefix (· ≥ ·) t n ∧
      (∀ i < n, (t i).asIdeal.under A = (p i).asIdeal) ∧ ∀ i < m, t i = q i := by
  have step : ∀ (y : PrimeSpectrum B) (x : PrimeSpectrum A), PrimeSpectrum.comap (algebraMap A B) y ≥ x →
      ∃ z ≤ y, PrimeSpectrum.comap (algebraMap A B) z = x := by
    intro y x h
    obtain ⟨Q, hl, hQ, eQ⟩ := exists_ideal_le_liesOver_of_le (p := x.asIdeal)
      (q := y.asIdeal.under A) y.asIdeal h
    exact ⟨⟨Q, hQ⟩, hl, PrimeSpectrum.ext eQ.over.symm⟩
  obtain ⟨t, ht, he, eq⟩ := extendChain _ ontoSpec step hm.le p q hp hq
    fun i hi ↦ PrimeSpectrum.ext (e i hi)
  exact ⟨t, ht, fun i hi ↦ congrArg asIdeal (he i hi), eq⟩

/-- 5.13 -/
theorem normalLocal (R : Type*) [CommRing R] [IsDomain R] :
    List.TFAE [IsIntegrallyClosed R,
      ∀ p : Ideal R, [p.IsPrime] → IsIntegrallyClosed (Localization.AtPrime p),
      ∀ p : Ideal R, [p.IsMaximal] → IsIntegrallyClosed (Localization.AtPrime p)] := by
  tfae_have 1 → 2 := fun _ p _ ↦
    isIntegrallyClosed_of_isLocalization _ p.primeCompl p.primeCompl_le_nonZeroDivisors
  tfae_have 2 → 3 := fun h p _ ↦ h p
  tfae_have 3 → 1 := fun h ↦ .of_localization_maximal fun p _ _ ↦ h p
  tfae_finish

end AtiyahMacdonald.Chapter05
