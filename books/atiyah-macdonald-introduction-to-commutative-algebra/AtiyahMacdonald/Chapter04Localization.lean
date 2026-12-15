module

public import AtiyahMacdonald.Chapter04
public import AtiyahMacdonald.Chapter03Ideals

public section

namespace AtiyahMacdonald.Chapter04

open IsLocalization
open scoped Classical

variable {A : Type*} [CommRing A] (S : Submonoid A)
  {I Q : Ideal A} {t : Finset (Ideal A)}

local notation "L" => Localization S
local notation "ι" => algebraMap A L

/-- 4.8, correspondence on contracted ideals. -/
theorem primaryCorrespondence (J : Ideal L) : J.IsPrimary ↔ (J.comap ι).IsPrimary := by
  refine ⟨fun h ↦ Ideal.IsPrimary.comap h ι, fun h ↦ Ideal.isPrimary_iff.mpr ⟨?_, ?_⟩⟩
  · rintro rfl
    exact h.ne_top Ideal.comap_top
  · intro x y hxy
    obtain ⟨a, s, rfl⟩ := exists_mk'_eq S x
    obtain ⟨b, u, rfl⟩ := exists_mk'_eq S y
    rw [← mk'_mul, mk'_mem_iff, ← Ideal.mem_comap] at hxy
    rw [mk'_mem_iff, mk'_mem_iff, ← Ideal.mem_comap, ← Ideal.mem_comap,
      Ideal.comap_radical]
    exact (Ideal.isPrimary_iff.mp h).2 hxy

/-- 4.8(i) -/
theorem meetsRadical (hd : ¬Disjoint (S : Set A) (Q.radical : Set A)) :
    Q.map ι = ⊤ := by
  rw [← Ideal.radical_eq_top, ← map_radical S L]
  exact by_contra fun hn ↦ hd ((map_algebraMap_ne_top_iff_disjoint S L _).mp hn)

/-- 4.8(ii) -/
theorem avoidsRadical (h : Q.IsPrimary) (hd : Disjoint (S : Set A) (Q.radical : Set A)) :
    (Q.map ι).IsPrimary ∧ (Q.map ι).radical = Q.radical.map ι ∧ (Q.map ι).comap ι = Q := by
  have e : (Q.map ι).comap ι = Q :=
    under_map_of_isPrimary_disjoint S L h (hd.mono_right Ideal.le_radical)
  exact ⟨(primaryCorrespondence S _).mpr (e.symm ▸ h), (map_radical S L Q).symm, e⟩

/-- Every subfamily retains irredundancy. -/
theorem subfamily (h : I.IsMinimalPrimaryDecomposition t) {u : Finset (Ideal A)} (hu : u ⊆ t) :
    (u.inf id).IsMinimalPrimaryDecomposition u := by
  refine ⟨rfl, fun _ hj ↦ h.primary (hu hj), h.distinct.mono hu, ?_⟩
  intro J hj he
  apply h.minimal (hu hj)
  exact (Finset.inf_mono (Finset.erase_subset_erase J hu)).trans he

/-- 4.9. The selected family consists exactly of components whose radicals miss S. -/
theorem localDecomposition (h : I.IsMinimalPrimaryDecomposition t) :
    let u := t.filter fun J ↦ Disjoint (S : Set A) (J.radical : Set A)
    (I.map ι).IsMinimalPrimaryDecomposition (u.image (Ideal.map ι)) ∧
    ((I.map ι).comap ι).IsMinimalPrimaryDecomposition u := by
  intro u
  have hu : u ⊆ t := Finset.filter_subset _ _
  have hu' := subfamily h hu
  have back {J} (hj : J ∈ u) := avoidsRadical S (hu'.primary hj) (Finset.mem_filter.mp hj).2
  have eq : (u.image (Ideal.map ι)).inf id = I.map ι := by
    rw [Finset.inf_image, ← h.inf_eq, ← mapFrameHom_apply S L, map_finset_inf]
    refine le_antisymm (Finset.le_inf fun J hj ↦ ?_) (Finset.inf_mono hu)
    by_cases hd : Disjoint (S : Set A) (Ideal.radical J : Set A)
    · exact Finset.inf_le (show J ∈ u from Finset.mem_filter.mpr ⟨hj, hd⟩)
    · change _ ≤ Ideal.map ι J
      rw [meetsRadical S hd]
      exact le_top
  have ec : (I.map ι).comap ι = u.inf id := by
    rw [← eq, Finset.inf_image]
    ext x
    simp only [Ideal.mem_comap, Submodule.mem_finsetInf, Function.comp_apply, id_eq]
    exact forall_congr' fun J ↦ forall_congr' fun hj ↦
      show x ∈ (J.map ι).comap ι ↔ x ∈ J by rw [(back hj).2.2]
  refine ⟨⟨eq, ?_, ?_, ?_⟩, ec.symm ▸ hu'⟩
  · intro K hk
    obtain ⟨J, hj, rfl⟩ := Finset.mem_image.mp hk
    exact (back hj).1
  · intro B hb C hc hne he
    obtain ⟨J, hj, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨K, hk, rfl⟩ := Finset.mem_image.mp hc
    have e := congrArg (Ideal.comap ι) he
    simp only [Submodule.colon_univ, Ideal.comap_radical,
      (back hj).2.2, (back hk).2.2] at e
    exact hu'.distinct hj hk (fun h ↦ hne (congrArg _ h)) (by simpa using e)
  · intro B hb he
    obtain ⟨J, hj, rfl⟩ := Finset.mem_image.mp hb
    apply hu'.minimal hj
    intro x hx
    rw [← (back hj).2.2]
    apply he
    rw [Submodule.mem_finsetInf]
    intro C hc
    obtain ⟨hne, hc⟩ := Finset.mem_erase.mp hc
    obtain ⟨K, hk, rfl⟩ := Finset.mem_image.mp hc
    exact Ideal.mem_map_of_mem ι ((Submodule.mem_finsetInf.mp hx) K
      (Finset.mem_erase.mpr ⟨fun h ↦ hne (congrArg _ h), hk⟩))

/-- 4.10. Compare the intersections selected by the same lower set in two
minimal decompositions. The lower set is finite by 4.5. -/
theorem secondUniqueness {v : Finset (Ideal A)}
    (h : I.IsMinimalPrimaryDecomposition t) (k : I.IsMinimalPrimaryDecomposition v)
    (p : Finset I.associatedPrimes) (hp : IsLowerSet (p : Set I.associatedPrimes))
    {u w : Finset (Ideal A)} (hu : u ⊆ t) (hw : w ⊆ v)
    (eu : u.image Ideal.radical = p.image Subtype.val)
    (ew : w.image Ideal.radical = p.image Subtype.val) :
    u.inf id = w.inf id := by
  rw [Finset.inf_eq_iInf, Finset.inf_eq_iInf]
  exact (h.comap_localized₀_eq_iInf p hp u hu (by simpa using eu)).symm.trans
    (k.comap_localized₀_eq_iInf p hp w hw (by simpa using ew))

/-- 4.11 -/
theorem isolatedComponent {v : Finset (Ideal A)} {J K : Ideal A}
    (h : I.IsMinimalPrimaryDecomposition t) (k : I.IsMinimalPrimaryDecomposition v)
    (hj : J ∈ t) (hk : K ∈ v) (he : J.radical = K.radical)
    (hm : J.radical ∈ I.minimalPrimes) : J = K := by
  have ha := ((minimalPrimes h).2 _).mpr hm
  let p : I.associatedPrimes := ⟨J.radical, ha.1⟩
  have hp : IsLowerSet (↑({p} : Finset I.associatedPrimes) : Set I.associatedPrimes) := by
    simpa only [Finset.coe_singleton, IsLowerSet, Set.mem_singleton_iff] using
      (show ∀ ⦃a b : I.associatedPrimes⦄, b ≤ a → a = p → b = p from by
        rintro a b hba rfl
        exact le_antisymm hba (ha.2 b.2 hba))
  simpa using secondUniqueness h k {p} hp (Finset.singleton_subset_iff.mpr hj)
    (Finset.singleton_subset_iff.mpr hk) (by simp [p]) (by simp [p, he])

end AtiyahMacdonald.Chapter04
