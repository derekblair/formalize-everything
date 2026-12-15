module

public import AtiyahMacdonald.Chapter08Exercises
public import AtiyahMacdonald.Chapter07

public section

namespace AtiyahMacdonald.Chapter08.Exercises

open Chapter04 Chapter04.Exercises
open scoped Classical

variable {A : Type*} [CommRing A] {t : Finset (Ideal A)} {q : Ideal A}

/-- Shrinking a component without changing its radical preserves minimality.
After removing redundancies, first uniqueness forces every component back. -/
private theorem replaceComponent (h : (⊥ : Ideal A).IsMinimalPrimaryDecomposition t)
    (hq : q ∈ t) {s : Ideal A} (hs : s.IsPrimary) (hle : s ≤ q)
    (he : s.radical = q.radical) :
    (⊥ : Ideal A).IsMinimalPrimaryDecomposition (insert s (t.erase q)) := by
  let u := insert s (t.erase q)
  have hu : u.inf id = ⊥ := by
    apply bot_unique
    rw [← h.inf_eq]
    exact Finset.le_inf fun J hj ↦ by
      by_cases e : J = q
      · subst J
        exact (Finset.inf_le (Finset.mem_insert_self _ _)).trans hle
      exact Finset.inf_le (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨e, hj⟩))
  have prim : ∀ ⦃J⦄, J ∈ u → J.IsPrimary := by
    intro J hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hs
    exact h.primary (Finset.mem_erase.mp hj).2
  have inj : Set.InjOn Ideal.radical (u : Set (Ideal A)) := by
    have old : Set.InjOn Ideal.radical (t : Set (Ideal A)) := by
      simpa using h.injOn _ _
    intro J hj K hk eq
    rcases Finset.mem_insert.mp hj with rfl | hj2 <;>
      rcases Finset.mem_insert.mp hk with rfl | hk
    · rfl
    · obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hk
      exact (hne (old hmem hq (eq.symm.trans he))).elim
    · obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj2
      exact (hne (old hmem hq (eq.trans he))).elim
    · exact old (Finset.mem_erase.mp hj2).2 (Finset.mem_erase.mp hk).2 eq
  obtain ⟨v, hv, ev, mv⟩ := Submodule.decomposition_erase_inf hu
  have dv : (⊥ : Ideal A).IsMinimalPrimaryDecomposition v :=
    ⟨ev, fun _ hj ↦ prim (hv hj), by
      simpa using Set.injOn_iff_pairwise_ne.mp (inj.mono (show (v : Set (Ideal A)) ⊆ (u : Set (Ideal A)) from hv)), mv⟩
  have eq : v = u := by
    refine Finset.Subset.antisymm hv fun J hj ↦ ?_
    have ha : Ideal.radical J ∈ (⊥ : Ideal A).associatedPrimes := by
      rw [← firstUniqueness h]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨q, hq, he.symm⟩
      exact ⟨J, (Finset.mem_erase.mp hj).2, rfl⟩
    rw [← firstUniqueness dv] at ha
    obtain ⟨K, hk, ek⟩ := ha
    exact inj (hv hk) hj ek ▸ (show K ∈ v from hk)
  rw [eq] at dv
  exact dv

variable [IsNoetherianRing A] (p : Ideal A) [p.IsPrime]

/-- Exercise 1. All sufficiently high symbolic powers give valid replacements.
For an isolated component they must give the same ideal. -/
theorem replacements (h : (⊥ : Ideal A).IsMinimalPrimaryDecomposition t)
    (hq : q ∈ t) (hp : q.radical = p) :
    ∃ r : ℕ, 0 < r ∧ ∀ n ≥ r,
      (⊥ : Ideal A).IsMinimalPrimaryDecomposition
        (insert (sat p.primeCompl (p ^ n)) (t.erase q)) ∧
      (p ∈ (⊥ : Ideal A).minimalPrimes → q = sat p.primeCompl (p ^ n)) := by
  obtain ⟨r, hr, hle⟩ := eventualContainment q p (h.primary hq) hp
  refine ⟨r, hr, fun n hn ↦ ?_⟩
  obtain ⟨hs, he⟩ := symbolicPrimary p (hr.trans_le hn).ne'
  have d := replaceComponent h hq hs (hle n hn) (he.trans hp.symm)
  exact ⟨d, fun hm ↦ isolatedComponent h d hq (Finset.mem_insert_self _ _)
    (hp.trans he.symm) (hp.symm ▸ hm)⟩

/-- Embedded primes give a strictly decreasing sequence after localization.
A nilpotent maximal ideal would put p below every prime contained in it. -/
theorem embeddedPowers (hp : p ∉ (⊥ : Ideal A).minimalPrimes) :
    StrictAnti (fun n : ℕ ↦ sat p.primeCompl (p ^ n)) := by
  let L := Localization.AtPrime p
  have : IsNoetherianRing L := Chapter07.atPrime p
  let f := algebraMap A L
  have hm : p.map f = IsLocalRing.maximalIdeal L := Localization.AtPrime.map_eq_maximalIdeal
  have hpow (n : ℕ) : (sat p.primeCompl (p ^ n)).map f = IsLocalRing.maximalIdeal L ^ n := by
    exact (IsLocalization.map_under p.primeCompl L ((p ^ n).map f)).trans
      (by rw [Ideal.map_pow, hm])
  have hn : ¬ IsNilpotent (IsLocalRing.maximalIdeal L) := by
    rintro ⟨n, hn⟩
    apply hp
    refine ⟨⟨inferInstance, bot_le⟩, fun J hJ hj x hx ↦ ?_⟩
    have hx' : x ^ n ∈ sat p.primeCompl (⊥ : Ideal A) := by
      change f (x ^ n) ∈ Ideal.map f ⊥
      rw [Ideal.map_bot, map_pow]
      have hh := Ideal.pow_mem_pow (Ideal.mem_map_of_mem f hx) n
      rwa [hm, hn] at hh
    obtain ⟨s, hs, he⟩ := (mem_sat _).mp hx'
    exact hJ.1.mem_of_pow_mem n ((hJ.1.mem_or_mem (hJ.2 he)).resolve_left fun h ↦ hs (hj h))
  have hd : ∀ n : ℕ, IsLocalRing.maximalIdeal L ^ n ≠ IsLocalRing.maximalIdeal L ^ (n+1) :=
    (powerDichotomy L).elim And.left (fun h ↦ (hn h.1.1).elim)
  apply strictAnti_nat_of_succ_lt
  intro n
  refine lt_of_le_of_ne (Ideal.comap_mono (Ideal.map_mono
    (Ideal.pow_le_pow_right (Nat.le_succ n)))) fun he ↦ hd n ?_
  rw [← hpow, ← hpow, he]

/-- Infinitely many minimal decompositions with the other components fixed. -/
theorem infiniteDecompositions (h : (⊥ : Ideal A).IsMinimalPrimaryDecomposition t)
    (hq : q ∈ t) (he : q.radical = p) (hp : p ∉ (⊥ : Ideal A).minimalPrimes) :
    {u : Finset (Ideal A) | (⊥ : Ideal A).IsMinimalPrimaryDecomposition u ∧
      ∃ s : Ideal A, s.radical = p ∧ u = insert s (t.erase q)}.Infinite := by
  obtain ⟨r, hr, hd⟩ := replacements p h hq he
  let s (n : ℕ) := sat p.primeCompl (p ^ (r + n))
  have hs (n : ℕ) : (s n).radical = p :=
    (symbolicPrimary p (hr.trans_le (Nat.le_add_right r n)).ne').2
  have hn (n : ℕ) : s n ∉ t.erase q := by
    intro ha
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp ha
    exact h.distinct hmem hq hne (by simpa using (hs n).trans he.symm)
  let d (n : ℕ) := insert (s n) (t.erase q)
  have hi : Function.Injective d := by
    intro n m e
    have hm : s n ∈ d m := e ▸ (show s n ∈ d n from Finset.mem_insert_self _ _)
    exact Nat.add_left_cancel ((embeddedPowers p hp).injective
      ((Finset.mem_insert.mp hm).resolve_right (hn n)))
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨n, rfl⟩
  exact ⟨(hd _ (Nat.le_add_right r n)).1, s n, hs n, rfl⟩

end AtiyahMacdonald.Chapter08.Exercises
