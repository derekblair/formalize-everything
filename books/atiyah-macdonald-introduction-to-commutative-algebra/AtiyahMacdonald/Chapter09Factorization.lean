module

public import AtiyahMacdonald.Chapter09
public import AtiyahMacdonald.Chapter04Localization

public section

namespace AtiyahMacdonald.Chapter09

open Chapter04 Ideal UniqueFactorizationMonoid IsLocalRing
open scoped Classical

variable {A : Type*} [CommRing A] {I : Ideal A} {t : Finset (Ideal A)}

private theorem componentMax [Ring.DimensionLEOne A] (hi : I ≠ ⊥)
    (hl : I ≤ t.inf id) (hp : ∀ J ∈ t, J.IsPrimary) {J : Ideal A} (hj : J ∈ t) :
    J.radical.IsMaximal :=
  (leastPrime (hp J hj)).1.1.isMaximal
    (ne_bot_of_le_ne_bot hi (hl.trans ((Finset.inf_le hj).trans le_radical)))

private theorem productInf [Ring.DimensionLEOne A] (hi : I ≠ ⊥)
    (hl : I ≤ t.inf id) (hp : ∀ J ∈ t, J.IsPrimary)
    (hd : Set.InjOn Ideal.radical (t : Set (Ideal A))) :
    t.prod id = t.inf id := by
  rw [Finset.inf_eq_iInf]
  apply Ideal.prod_eq_iInf_of_pairwise_isCoprime
  intro J hj K hk hne
  apply Ideal.isCoprime_iff_sup_eq.mpr
  by_contra h
  obtain ⟨P, hm, hle⟩ := Ideal.exists_le_maximal _ h
  apply hne
  apply hd hj hk
  exact ((componentMax hi hl hp hj).eq_of_le hm.ne_top
    (hm.isPrime.radical_le_iff.mpr (le_sup_left.trans hle))).trans
      ((componentMax hi hl hp hk).eq_of_le hm.ne_top
        (hm.isPrime.radical_le_iff.mpr (le_sup_right.trans hle))).symm

private theorem minimalProduct [Ring.DimensionLEOne A] (hi : I ≠ ⊥)
    (h : t.prod id = I ∧ (∀ J ∈ t, J.IsPrimary) ∧
      Set.InjOn Ideal.radical (t : Set (Ideal A))) : I.IsMinimalPrimaryDecomposition t := by
  obtain ⟨he, hp, hd⟩ := h
  have hl : I ≤ t.inf id := he ▸ Ideal.prod_le_inf
  refine ⟨(productInf hi hl hp hd).symm.trans he, fun J ↦ hp J,
    by simpa using Set.injOn_iff_pairwise_ne.mp hd, ?_⟩
  intro J hj hr
  have hm := componentMax hi hl hp hj
  obtain ⟨K, hk, hle⟩ := hm.isPrime.inf_le'.mp (hr.trans le_radical)
  obtain ⟨hne, hk⟩ := Finset.mem_erase.mp hk
  exact hne (hd hk hj ((componentMax hi hl hp hk).eq_of_le hm.ne_top
    (hm.isPrime.radical_le_iff.mpr hle)))

private theorem componentsSubset [Ring.DimensionLEOne A] (hi : I ≠ ⊥)
    {u : Finset (Ideal A)} (h : I.IsMinimalPrimaryDecomposition t)
    (k : I.IsMinimalPrimaryDecomposition u) : t ⊆ u := by
  intro J hj
  have hmem : J.radical ∈ Ideal.radical '' (u : Set (Ideal A)) := by
    rw [firstUniqueness k, ← firstUniqueness h]
    exact ⟨J, hj, rfl⟩
  obtain ⟨K, hk, e⟩ := hmem
  have := (leastPrime (h.primary hj)).1.1
  have hm : J.radical ∈ I.minimalPrimes :=
    Ideal.mem_minimalPrimes_of_ne_bot hi
      (h.inf_eq.ge.trans ((Finset.inf_le hj).trans le_radical))
  rw [isolatedComponent h k hj hk e.symm hm]
  exact hk

/-- 9.1. A finset forgets order and radical injectivity rules out repeats. -/
theorem primaryProductOfBound [IsDomain A] [IsNoetherianRing A] [Ring.DimensionLEOne A]
    (hi : I ≠ ⊥) :
    ∃! t : Finset (Ideal A), t.prod id = I ∧ (∀ J ∈ t, J.IsPrimary) ∧
      Set.InjOn Ideal.radical (t : Set (Ideal A)) := by
  obtain ⟨t, h⟩ := noetherianDecomposition I
  have inj : Set.InjOn Ideal.radical (t : Set (Ideal A)) := by simpa using h.injOn _ _
  have hp : ∀ J ∈ t, J.IsPrimary := fun _ hj ↦ h.primary hj
  refine ⟨t, ⟨(productInf hi h.inf_eq.ge hp inj).trans h.inf_eq, hp, inj⟩, ?_⟩
  intro u hu
  have k := minimalProduct hi hu
  exact Finset.Subset.antisymm (componentsSubset hi k h) (componentsSubset hi h k)

theorem primaryProduct [IsDomain A] [IsNoetherianRing A] (hd : ringKrullDim A = 1)
    (hi : I ≠ ⊥) :
    ∃! t : Finset (Ideal A), t.prod id = I ∧ (∀ J ∈ t, J.IsPrimary) ∧
      Set.InjOn Ideal.radical (t : Set (Ideal A)) := by
  have := dimensionBound A hd
  exact primaryProductOfBound hi

/-- 9.4. Multisets retain multiplicities. -/
theorem primeProduct [IsDedekindDomain A] (hi : I ≠ ⊥) :
    ∃! s : Multiset (Ideal A), s.prod = I ∧ ∀ P ∈ s, P ≠ ⊥ ∧ P.IsPrime := by
  refine ⟨normalizedFactors I, ⟨Ideal.prod_normalizedFactors_eq_self hi, fun P hp ↦
    ⟨(prime_of_normalized_factor P hp).ne_zero,
      Ideal.isPrime_of_prime (prime_of_normalized_factor P hp)⟩⟩, ?_⟩
  rintro s ⟨rfl, h⟩
  exact (normalizedFactors_prod_of_prime fun P hp ↦
    Ideal.prime_of_isPrime (h P hp).1 (h P hp).2).symm

private theorem primaryPower [IsDedekindDomain A] (hq : I.IsPrimary) :
    ∃ P : Ideal A, P.IsPrime ∧ ∃ n : ℕ, 0 < n ∧ I = P ^ n := by
  have hr := (leastPrime hq).1.1
  by_cases h : I = ⊥
  · exact ⟨⊥, isPrime_bot, 1, Nat.one_pos, by simpa⟩
  obtain ⟨s, ⟨he, hp⟩, _⟩ := primeProduct h
  have hm := hr.isMaximal (ne_bot_of_le_ne_bot h le_radical)
  have e : s = Multiset.replicate s.card I.radical := by
    apply Multiset.eq_replicate_card.mpr
    intro P hP
    have hle : I ≤ P := he ▸ Ideal.multiset_prod_le_inf.trans (Multiset.inf_le hP)
    exact (hm.eq_of_le (hp P hP).2.ne_top
      ((hp P hP).2.radical_le_iff.mpr hle)).symm
  have eq : I = I.radical ^ s.card := he.symm.trans (by rw [e, Multiset.prod_replicate]; simp)
  refine ⟨I.radical, hr, s.card, Nat.pos_of_ne_zero fun hz ↦ hq.ne_top ?_, eq⟩
  simpa [hz] using eq

private theorem localPowers [IsDomain A] [IsNoetherianRing A] [Ring.DimensionLEOne A]
    (h : ∀ Q : Ideal A, Q.IsPrimary → ∃ P : Ideal A, P.IsPrime ∧
      ∃ n : ℕ, 0 < n ∧ Q = P ^ n)
    (p : Ideal A) (hp : p ≠ ⊥) [p.IsPrime] :
    IsDiscreteValuationRing (Localization.AtPrime p) := by
  let B := Localization.AtPrime p
  let f := algebraMap A B
  have := Ring.DimensionLEOne.localization B p.primeCompl_le_nonZeroDivisors
  apply ((IsDiscreteValuationRing.TFAE B (IsLocalization.AtPrime.not_isField A hp B)).out 7 1).mp
  intro J hj
  by_cases ht : J = ⊤
  · exact ⟨0, by simp [ht]⟩
  have hr : J.radical = maximalIdeal B := by
    refine le_antisymm ((maximalIdeal.isMaximal B).isPrime.radical_le_iff.mpr
      (le_maximalIdeal ht)) ?_
    rw [Ideal.radical_eq_sInf]
    exact le_sInf fun P hP ↦ (eq_maximalIdeal
      (hP.2.isMaximal (ne_bot_of_le_ne_bot hj hP.1))).ge
  have hJ := maximalRadical (I := J) (hr.symm ▸ maximalIdeal.isMaximal B)
  obtain ⟨P, hP, n, hn, he⟩ := h _ (hJ.comap f)
  have ep : P = p := by
    calc
      P = (J.comap f).radical := by rw [he, Ideal.radical_pow _ hn.ne', hP.radical]
      _ = p := by
        rw [← Ideal.comap_radical, hr]
        exact IsLocalization.AtPrime.under_maximalIdeal B p
  refine ⟨n, ?_⟩
  calc
    J = (J.comap f).map f := (IsLocalization.map_under p.primeCompl B J).symm
    _ = maximalIdeal B ^ n := by
      rw [he, ep, Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal p B]

/-- 9.3 -/
theorem dedekindCriteriaOfBound (A : Type*) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [Ring.DimensionLEOne A] :
    List.TFAE [IsIntegrallyClosed A,
      ∀ Q : Ideal A, Q.IsPrimary → ∃ P : Ideal A, P.IsPrime ∧ ∃ n : ℕ, 0 < n ∧ Q = P ^ n,
      ∀ p : Ideal A, p ≠ ⊥ → ∀ _ : p.IsPrime, IsDiscreteValuationRing (Localization.AtPrime p)] := by
  tfae_have 1 → 2
  | _ => by
    have : IsDedekindDomain A := {}
    exact fun _ ↦ primaryPower
  tfae_have 2 → 3 := fun h p hp _ ↦ localPowers h p hp
  tfae_have 3 → 1
  | h => by
    have : IsDedekindDomain A :=
      isDedekindDomain_iff_isDiscreteValuationRing_atPrime.mpr ⟨inferInstance, h⟩
    infer_instance
  tfae_finish

theorem dedekindCriteria (A : Type*) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (hd : ringKrullDim A = 1) :
    List.TFAE [IsIntegrallyClosed A,
      ∀ Q : Ideal A, Q.IsPrimary → ∃ P : Ideal A, P.IsPrime ∧ ∃ n : ℕ, 0 < n ∧ Q = P ^ n,
      ∀ p : Ideal A, p ≠ ⊥ → ∀ _ : p.IsPrime, IsDiscreteValuationRing (Localization.AtPrime p)] := by
  have := dimensionBound A hd
  exact dedekindCriteriaOfBound A

end AtiyahMacdonald.Chapter09
