module

public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import Mathlib.RingTheory.Nakayama

public section

namespace AtiyahMacdonald.Chapter08

open IsLocalRing

variable (A : Type*) [CommRing A]

/-- 8.1 -/
theorem primeMaximal [IsArtinianRing A] (p : Ideal A) (hp : p.IsPrime) : p.IsMaximal :=
  (IsArtinianRing.isPrime_iff_isMaximal p).mp hp

/-- 8.2 -/
theorem radicals [IsArtinianRing A] : nilradical A = Ring.jacobson A := by
  rw [nilradical, ← IsArtinianRing.jacobson_eq_radical, Ideal.zero_eq_bot, Ideal.jacobson_bot]

/-- 8.3 -/
theorem finiteMaximals [IsArtinianRing A] : {m : Ideal A | m.IsMaximal}.Finite :=
  IsArtinianRing.setOfPred_isMaximal_finite A

/-- 8.4 -/
theorem nilpotentRadical [IsArtinianRing A] : IsNilpotent (nilradical A) :=
  IsArtinianRing.isNilpotent_nilradical A

/-- 8.5. Dimension zero in the sense that every prime is maximal. -/
theorem artinianCriterion :
    IsArtinianRing A ↔ IsNoetherianRing A ∧ ∀ p : Ideal A, p.IsPrime → p.IsMaximal := by
  rw [isArtinianRing_iff_isNoetherianRing_krullDimLE_zero, Ring.krullDimLE_zero_iff]

/-- 8.5 with the numerical dimension used on p. 90 for nonzero rings. -/
theorem dimensionCriterion [Nontrivial A] :
    IsArtinianRing A ↔ IsNoetherianRing A ∧ ringKrullDim A = 0 := by
  rw [isArtinianRing_iff_isNoetherianRing_krullDimLE_zero,
    ringKrullDimZero_iff_ringKrullDim_eq_zero]

/-- Why literal equality with zero cannot be extended to the zero ring
under the WithBot convention for the dimension of the empty spectrum. -/
theorem zeroRingDimension [Subsingleton A] :
    IsArtinianRing A ∧ ringKrullDim A ≠ 0 := by
  refine ⟨Ring.isArtinian_of_zero_eq_one (Subsingleton.elim _ _), ?_⟩
  rw [ringKrullDim_eq_bot_of_subsingleton]
  exact WithBot.bot_ne_coe

/-- 8.6. Stabilization forces the very power at which it occurs to vanish. -/
theorem powerDichotomy [IsNoetherianRing A] [IsLocalRing A] :
    Xor (∀ n : ℕ, maximalIdeal A ^ n ≠ maximalIdeal A ^ (n + 1))
      ((∃ n : ℕ, maximalIdeal A ^ n = 0) ∧ IsArtinianRing A) := by
  by_cases h : ∀ n : ℕ, maximalIdeal A ^ n ≠ maximalIdeal A ^ (n + 1)
  · refine Or.inl ⟨h, ?_⟩
    rintro ⟨⟨n, hn⟩, _⟩
    exact h n (by rw [pow_succ, hn, zero_mul])
  · refine Or.inr ⟨?_, h⟩
    obtain ⟨n, hn⟩ := not_forall.mp h
    have hz : IsNilpotent (maximalIdeal A) := by
      refine ⟨n, Submodule.eq_bot_of_le_smul_of_le_jacobson _ _
        (IsNoetherian.noetherian _) ?_ (ringJacobson_eq_maximalIdeal A).ge⟩
      rw [pow_succ'] at hn
      exact (not_not.mp hn).le
    exact ⟨hz, (isArtinianRing_iff_isNilpotent_maximalIdeal A).mpr hz⟩

end AtiyahMacdonald.Chapter08
