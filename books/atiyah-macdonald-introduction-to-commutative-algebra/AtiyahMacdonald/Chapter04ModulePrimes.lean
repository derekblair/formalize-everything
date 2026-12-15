module

public import AtiyahMacdonald.Chapter04Modules

public section

namespace AtiyahMacdonald.Chapter04.Exercises.ModulePrimes

open Ideal Submodule
open scoped Classical

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  {N : Submodule A M} {t : Finset (Submodule A M)}

/-- Exercise 23, analogue of 4.6. -/
theorem minimalPrimes (h : N.IsMinimalPrimaryDecomposition t) :
    (∀ J : Ideal A, J.IsPrime → N.colon Set.univ ≤ J →
      ∃ K, Minimal (· ∈ N.associatedPrimes) K ∧ K ≤ J) ∧
    ∀ J, Minimal (· ∈ N.associatedPrimes) J ↔ J ∈ (N.colon Set.univ).minimalPrimes := by
  have sub : (N.colon Set.univ).minimalPrimes ⊆ N.associatedPrimes := by
    intro P hp
    have le := hp.1.2
    rw [← h.inf_eq, colon_finsetInf] at le
    obtain ⟨J, hj, hjp⟩ := hp.1.1.inf_le'.mp le
    have jr := hp.1.1.radical_le_iff.mpr hjp
    have e := le_antisymm jr (hp.2 ⟨(h.primary hj).isPrime_radical_colon,
      (colon_mono (h.inf_eq.ge.trans (Finset.inf_le hj)) le_rfl).trans le_radical⟩ jr)
    exact e ▸ h.mem_associatedPrimes hj
  have above {J : Ideal A} (hj : J ∈ N.associatedPrimes) :
      J.IsPrime ∧ N.colon Set.univ ≤ J := by
    refine ⟨hj.1, ?_⟩
    obtain ⟨x, rfl⟩ := hj.2
    exact (colon_mono le_rfl (Set.subset_univ _)).trans le_radical
  have below (J : Ideal A) (hj : J.IsPrime) (e : N.colon Set.univ ≤ J) :
      ∃ K, Minimal (· ∈ N.associatedPrimes) K ∧ K ≤ J := by
    obtain ⟨K, hk, hle⟩ := Ideal.exists_minimalPrimes_le e
    exact ⟨K, ⟨sub hk, fun _ ha ↦ hk.2 (above ha)⟩, hle⟩
  refine ⟨below, fun J ↦ ⟨fun hj ↦ ⟨above hj.1, ?_⟩,
    fun hj ↦ ⟨sub hj, fun _ ha ↦ hj.2 (above ha)⟩⟩⟩
  intro K hk hle
  obtain ⟨L, hl, hlk⟩ := below K hk.1 hk.2
  exact (hj.2 hl.1 (hlk.trans hle)).trans hlk

/-- 4.7. A zero-divisor on M/N has a witness in M outside N. -/
theorem zeroDivisors (h : N.IsMinimalPrimaryDecomposition t) (a : A) :
    (∃ J ∈ t, a ∈ moduleRad J) ↔ ∃ x ∉ N, a • x ∈ N := by
  constructor
  · rintro ⟨J, hj, ha⟩
    obtain ⟨_, x, e⟩ := h.mem_associatedPrimes hj
    rw [show moduleRad J = _ from e] at ha
    obtain ⟨n, hn⟩ := ha
    by_contra! no
    have hx : x ∈ N := by
      have hx := mem_colon_singleton.mp hn
      clear hn
      induction n with
      | zero => simpa using hx
      | succ n ih =>
        apply ih
        by_contra bad
        exact no _ bad (by rwa [pow_succ', mul_smul] at hx)
    have top : N.colon {x} = ⊤ := colon_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr hx)
    exact (h.primary hj).isPrime_radical_colon.ne_top (e.trans (radical_eq_top.mpr top))
  · rintro ⟨x, hx, ha⟩
    rw [← h.inf_eq, mem_finsetInf] at hx ha
    push Not at hx
    obtain ⟨J, hj, hn⟩ := hx
    exact ⟨J, hj, ((h.primary hj).mem_or_mem (ha J hj)).resolve_left hn⟩

/-- The scalar colon formulation of 4.7. -/
theorem colonLocus (h : N.IsMinimalPrimaryDecomposition t) (a : A) :
    (∃ J ∈ t, a ∈ moduleRad J) ↔ N.comap (LinearMap.lsmul A M a) ≠ N := by
  rw [zeroDivisors h, ne_eq, le_antisymm_iff, and_iff_left
    (show N ≤ N.comap (LinearMap.lsmul A M a) from fun _ hx ↦ N.smul_mem a hx),
    IsConcreteLE.not_le_iff_exists]
  exact exists_congr fun _ ↦ and_comm

/-- 4.10. Compare the intersections selected by the same lower set in two
minimal decompositions. The lower set is finite by 4.5. -/
theorem secondUniqueness {v : Finset (Submodule A M)}
    (h : N.IsMinimalPrimaryDecomposition t) (k : N.IsMinimalPrimaryDecomposition v)
    (p : Finset N.associatedPrimes) (hp : IsLowerSet (p : Set N.associatedPrimes))
    {u w : Finset (Submodule A M)} (hu : u ⊆ t) (hw : w ⊆ v)
    (eu : u.image moduleRad = p.image Subtype.val)
    (ew : w.image moduleRad = p.image Subtype.val) :
    u.inf id = w.inf id := by
  rw [Finset.inf_eq_iInf, Finset.inf_eq_iInf]
  exact (h.comap_localized₀_eq_iInf p hp u hu eu).symm.trans
    (k.comap_localized₀_eq_iInf p hp w hw ew)

/-- 4.11 -/
theorem isolatedComponent {v : Finset (Submodule A M)} {J K : Submodule A M}
    (h : N.IsMinimalPrimaryDecomposition t) (k : N.IsMinimalPrimaryDecomposition v)
    (hj : J ∈ t) (hk : K ∈ v) (he : moduleRad J = moduleRad K)
    (hm : moduleRad J ∈ (N.colon Set.univ).minimalPrimes) : J = K := by
  have ha := ((minimalPrimes h).2 _).mpr hm
  let p : N.associatedPrimes := ⟨moduleRad J, ha.1⟩
  have hp : IsLowerSet (↑({p} : Finset N.associatedPrimes) : Set N.associatedPrimes) := by
    simpa only [Finset.coe_singleton, IsLowerSet, Set.mem_singleton_iff] using
      (show ∀ ⦃a b : N.associatedPrimes⦄, b ≤ a → a = p → b = p from by
        rintro a b hba rfl
        exact le_antisymm hba (ha.2 b.2 hba))
  simpa using secondUniqueness h k {p} hp (Finset.singleton_subset_iff.mpr hj)
    (Finset.singleton_subset_iff.mpr hk) (by simp [p]) (by simp [p, he])

end AtiyahMacdonald.Chapter04.Exercises.ModulePrimes
