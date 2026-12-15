module

public import Mathlib.RingTheory.Lasker

public section

namespace AtiyahMacdonald.Chapter04

open Ideal Submodule

variable {A : Type*} [CommRing A] {I Q P : Ideal A} {t : Finset (Ideal A)}

/-- 4.1 -/
theorem leastPrime (h : Q.IsPrimary) :
    IsLeast {J : Ideal A | J.IsPrime ∧ Q ≤ J} Q.radical :=
  ⟨⟨isPrime_radical h, le_radical⟩, fun _ hJ ↦ hJ.1.radical_le_iff.mpr hJ.2⟩

/-- 4.2 -/
theorem maximalRadical (h : I.radical.IsMaximal) : I.IsPrimary :=
  isPrimary_of_isMaximal_radical h

theorem maximalPower (h : P.IsMaximal) {n : ℕ} (hn : n ≠ 0) :
    (P ^ n).IsPrimary ∧ (P ^ n).radical = P := by
  have e := (radical_pow P hn).trans h.isPrime.radical
  exact ⟨maximalRadical (e.symm ▸ h), e⟩

/-- 4.3 -/
theorem primaryIntersection (ht : t.Nonempty)
    (h : ∀ J ∈ t, J.IsPrimary ∧ J.radical = P) :
    (t.inf id).IsPrimary ∧ (t.inf id).radical = P := by
  obtain ⟨J, hj⟩ := ht
  have e : ∀ ⦃K⦄, K ∈ t → (id K).radical = (id J).radical :=
    fun K hk ↦ (h K hk).2.trans (h J hj).2.symm
  exact ⟨Ideal.isPrimary_finsetInf hj (fun K hk ↦ (h K hk).1) e,
    (radical_finset_inf hj e).trans (h J hj).2⟩

/-- 4.4 -/
theorem primaryColon (h : Q.IsPrimary) (x : A) :
    (x ∈ Q → Q.colon {x} = ⊤) ∧
    (x ∉ Q → (Q.colon {x}).IsPrimary ∧ (Q.colon {x}).radical = Q.radical) ∧
    (x ∉ Q.radical → Q.colon {x} = Q) := by
  refine ⟨fun hx ↦ top_unique fun a _ ↦ mem_colon_singleton.mpr (Q.mul_mem_left a hx), ?_, ?_⟩
  · intro hx
    have e : (Q.colon {x}).radical = Q.radical := by
      simpa using h.radical_colon_singleton_of_notMem hx
    refine ⟨Ideal.isPrimary_iff.mpr ⟨?_, ?_⟩, e⟩
    · intro he
      have hm : (1 : A) ∈ Q.colon {x} := he.symm ▸ Submodule.mem_top
      exact hx (by simpa using mem_colon_singleton.mp hm)
    · intro a b hab
      rw [mem_colon_singleton, smul_eq_mul, e]
      apply (Ideal.isPrimary_iff.mp h).2
      rw [mul_right_comm]
      exact mem_colon_singleton.mp hab
  · intro hx
    exact le_antisymm (fun _ ha ↦ ((Ideal.isPrimary_iff.mp h).2
      (mem_colon_singleton.mp ha)).resolve_right hx)
      (fun _ ha ↦ mem_colon_singleton.mpr (Q.mul_mem_right x ha))

/-- A decomposition can always be reduced before applying the uniqueness results. -/
theorem reduceDecomposition (e : t.inf id = I) (ht : ∀ J ∈ t, J.IsPrimary) :
    ∃ u : Finset (Ideal A), I.IsMinimalPrimaryDecomposition u := by
  obtain ⟨u, hu, hp, hd, hm⟩ :=
    exists_minimal_isPrimary_decomposition_of_isPrimary_decomposition e (fun J ↦ ht J)
  exact ⟨u, hu, hp, hd, hm⟩

/-- 4.5. Membership in associatedPrimes means primality and equality to √(I:x)
for some x, even without a chain condition. -/
theorem firstUniqueness (h : I.IsMinimalPrimaryDecomposition t) :
    Ideal.radical '' (t : Set (Ideal A)) = I.associatedPrimes := by
  simpa using h.image_radical_eq_associated_primes

/-- Existence under the additional chain condition, used later in Chapter 7. -/
theorem noetherianDecomposition [IsNoetherianRing A] (J : Ideal A) :
    ∃ u : Finset (Ideal A), J.IsMinimalPrimaryDecomposition u :=
  Submodule.IsLasker.exists_isMinimalPrimaryDecomposition (Submodule.isLasker A A) J

/-- 4.6. Minimality among associated primes agrees with minimality over I. -/
theorem minimalPrimes (h : I.IsMinimalPrimaryDecomposition t) :
    (∀ J : Ideal A, J.IsPrime → I ≤ J → ∃ K, Minimal (· ∈ I.associatedPrimes) K ∧ K ≤ J) ∧
    ∀ J, Minimal (· ∈ I.associatedPrimes) J ↔ J ∈ I.minimalPrimes := by
  have sub : I.minimalPrimes ⊆ I.associatedPrimes := by
    rw [← firstUniqueness h]
    exact Ideal.IsMinimalPrimaryDecomposition.minimalPrimes_subset_image_radical h
  have above {J : Ideal A} (hj : J ∈ I.associatedPrimes) : J.IsPrime ∧ I ≤ J := by
    refine ⟨hj.1, ?_⟩
    obtain ⟨x, rfl⟩ := hj.2
    exact fun _ ha ↦ le_radical (mem_colon_singleton.mpr (I.mul_mem_right x ha))
  have below (J : Ideal A) (hj : J.IsPrime) (e : I ≤ J) :
      ∃ K, Minimal (· ∈ I.associatedPrimes) K ∧ K ≤ J := by
    obtain ⟨K, hk, hle⟩ := Ideal.exists_minimalPrimes_le e
    exact ⟨K, ⟨sub hk, fun _ ha ↦ hk.2 (above ha)⟩, hle⟩
  refine ⟨below, fun J ↦ ⟨fun hj ↦ ⟨above hj.1, ?_⟩,
    fun hj ↦ ⟨sub hj, fun _ ha ↦ hj.2 (above ha)⟩⟩⟩
  intro K hk hle
  obtain ⟨L, hl, hlk⟩ := below K hk.1 hk.2
  exact (hj.2 hl.1 (hlk.trans hle)).trans hlk

/-- 4.7. A colon changes exactly when the multiplier lies in a component radical. -/
theorem colonLocus (h : I.IsMinimalPrimaryDecomposition t) (x : A) :
    (∃ J ∈ t, x ∈ J.radical) ↔ I.colon {x} ≠ I := by
  constructor
  · rintro ⟨J, hj, hx⟩ he
    have cancel (y : A) (hy : y * x ∈ I) : y ∈ I :=
      he ▸ (show y ∈ I.colon {x} from mem_colon_singleton.mpr hy)
    have ha : J.radical ∈ I.associatedPrimes := by
      rw [← firstUniqueness h]
      exact Set.mem_image_of_mem _ hj
    obtain ⟨y, hy⟩ := ha.2
    rw [hy] at hx
    obtain ⟨n, hn⟩ := hx
    have hp : x ^ n * y ∈ I := mem_colon_singleton.mp hn
    have yi : y ∈ I := by
      clear hn
      induction n with
      | zero => simpa using hp
      | succ n ih => exact ih (cancel _ (by rwa [pow_succ, mul_right_comm] at hp))
    apply ha.1.ne_top
    rw [hy, show I.colon {y} = ⊤ from top_unique fun a _ ↦
      mem_colon_singleton.mpr (I.mul_mem_left a yi), radical_top]
  · contrapose!
    intro he
    rw [← h.inf_eq, colon_finsetInf]
    exact Finset.inf_congr rfl fun J hj ↦ (primaryColon (h.primary hj) x).2.2 (he J hj)

/-- 4.7, zero ideal case. -/
theorem zeroDivisors (h : (⊥ : Ideal A).IsMinimalPrimaryDecomposition t) (x : A) :
    (∃ J ∈ t, x ∈ J.radical) ↔ ∃ y ≠ 0, x * y = 0 := by
  rw [colonLocus h, ne_eq, eq_bot_iff, IsConcreteLE.not_le_iff_exists]
  simp only [mem_colon_singleton, smul_eq_mul, Submodule.mem_bot, mul_comm x, ne_eq, and_comm]

end AtiyahMacdonald.Chapter04
