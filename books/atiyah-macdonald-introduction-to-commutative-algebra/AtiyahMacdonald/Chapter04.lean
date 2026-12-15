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

/-- 4.5. Membership in associatedPrimes means primality and equality to √(I:x)
for some x, even without a chain condition. -/
theorem firstUniqueness (h : I.IsMinimalPrimaryDecomposition t) :
    Ideal.radical '' (t : Set (Ideal A)) = I.associatedPrimes := by
  simpa using h.image_radical_eq_associated_primes

/-- Existence under the additional chain condition, used later in Chapter 7. -/
theorem noetherianDecomposition [IsNoetherianRing A] (J : Ideal A) :
    ∃ u : Finset (Ideal A), J.IsMinimalPrimaryDecomposition u :=
  Submodule.IsLasker.exists_isMinimalPrimaryDecomposition (Submodule.isLasker A A) J

end AtiyahMacdonald.Chapter04
