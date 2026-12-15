module

public import AtiyahMacdonald.Chapter04Modules

public section

namespace AtiyahMacdonald.Chapter04.Exercises.ModulePrimes

open Submodule LocalizedModule IsLocalization
open scoped Classical

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  (S : Submonoid A) {Q N : Submodule A M}

local notation "L" => Localization S
local notation "V" => LocalizedModule S M
local notation "ι" => algebraMap A L
local notation "f" => mkLinearMap S M

noncomputable abbrev contract (U : Submodule L V) :=
  (U.restrictScalars A).comap f

private theorem fraction (U : Submodule L V) (x : M) (s : S) :
    LocalizedModule.mk x s ∈ U ↔ x ∈ contract S U := by
  rw [← U.smul_mem_iff_of_isUnit (map_units L s), algebraMap_smul, smul'_mk]
  change LocalizedModule.mk (s • x) s ∈ U ↔ LocalizedModule.mk x 1 ∈ U
  rw [LocalizedModule.mk_cancel]

theorem extendContract (U : Submodule L V) : (contract S U).localized S = U :=
  (localized'gi L S f).l_u_eq U

theorem contractRad (U : Submodule L V) :
    Ideal.comap ι (moduleRad U) = moduleRad (contract S U) := by
  unfold moduleRad
  rw [Ideal.comap_radical]
  congr 1
  ext a
  rw [Ideal.mem_comap, mem_colon, mem_colon]
  constructor
  · intro h x _
    have hx := h (f x) trivial
    rw [algebraMap_smul, ← map_smul] at hx
    exact hx
  · intro h z _
    induction z using LocalizedModule.induction_on with
    | _ x s =>
      rw [algebraMap_smul, smul'_mk]
      exact (fraction S U (a • x) s).mpr (h x trivial)

theorem primaryCorrespondence (U : Submodule L V) :
    U.IsPrimary ↔ (contract S U).IsPrimary := by
  have e : contract S U = ⊤ ↔ U = ⊤ := by
    refine ⟨fun h ↦ ?_, by rintro rfl; rfl⟩
    rw [← extendContract S U, h]
    exact localized'_top ..
  constructor
  · intro hu
    refine ⟨mt e.mp hu.ne_top, ?_⟩
    intro a x hx
    have he : ι a • f x ∈ U := by rw [algebraMap_smul, ← map_smul]; exact hx
    rcases hu.mem_or_mem he with h|h
    · exact Or.inl h
    · right
      change a ∈ moduleRad (contract S U)
      rw [← contractRad]
      exact h
  · intro hc
    refine ⟨mt e.mpr hc.ne_top, ?_⟩
    intro b z hz
    obtain ⟨a, s, rfl⟩ := exists_mk'_eq S b
    induction z using LocalizedModule.induction_on with
    | _ x t =>
      rw [← Localization.mk_eq_mk', mk_smul_mk, fraction] at hz
      rcases hc.mem_or_mem hz with h|h
      · exact Or.inl ((fraction S U x t).mpr h)
      · right
        change mk' L a s ∈ moduleRad U
        rw [mk'_mem_iff, ← Ideal.mem_comap, contractRad]
        exact h

/-- Exercise 23, analogue of 4.8(i). -/
theorem meetsRadical (hd : ¬Disjoint (S : Set A) (moduleRad Q : Set A)) :
    Q.localized S = ⊤ := by
  obtain ⟨a, ha, n, hn⟩ := Set.not_disjoint_iff.mp hd
  apply top_unique
  intro z _
  induction z using LocalizedModule.induction_on with
  | _ x t =>
    rw [fraction]
    apply ((Q.localized S).smul_mem_iff_of_isUnit (map_units L (⟨a ^ n, S.pow_mem ha n⟩ : S))).mp
    rw [algebraMap_smul, ← map_smul]
    exact (localized'gi L S f).gc.le_u_l Q (mem_colon.mp hn x trivial)

/-- 4.8(ii). No finiteness condition on M is needed. -/
theorem avoidsRadical (hq : Q.IsPrimary) (hd : Disjoint (S : Set A) (moduleRad Q : Set A)) :
    (Q.localized S).IsPrimary ∧ moduleRad (Q.localized S) = (moduleRad Q).map ι ∧
    contract S (Q.localized S) = Q := by
  have e : contract S (Q.localized S) = Q := by
    refine le_antisymm ?_ ((localized'gi L S f).gc.le_u_l Q)
    rintro x ⟨b, hb, a, ha⟩
    rw [IsLocalizedModule.mk'_eq_iff, ← LinearMap.map_smul_of_tower] at ha
    obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_iff_exists S f).mp ha
    replace hb := Q.smul_mem c hb
    rw [← Submonoid.smul_def, hc, smul_smul] at hb
    exact (hq.mem_or_mem hb).resolve_right (Set.disjoint_left.mp hd (c * a).property)
  refine ⟨(primaryCorrespondence S _).mpr (e.symm ▸ hq), ?_, e⟩
  rw [← map_under S L (moduleRad (Q.localized S))]
  change Ideal.map ι (Ideal.comap ι _) = _
  rw [contractRad, e]

variable {t : Finset (Submodule A M)}

private theorem subfamily (h : N.IsMinimalPrimaryDecomposition t)
    {u : Finset (Submodule A M)} (hu : u ⊆ t) :
    (u.inf id).IsMinimalPrimaryDecomposition u := by
  refine ⟨rfl, fun _ hj ↦ h.primary (hu hj), h.distinct.mono hu, ?_⟩
  intro J hj he
  apply h.minimal (hu hj)
  exact (Finset.inf_mono (Finset.erase_subset_erase J hu)).trans he

/-- 4.9. Localizing exactly the surviving components gives a minimal
decomposition upstairs. They also minimally decompose the contraction. -/
theorem localDecomposition (h : N.IsMinimalPrimaryDecomposition t) :
    let u := t.filter fun J ↦ Disjoint (S : Set A) (moduleRad J : Set A)
    (N.localized S).IsMinimalPrimaryDecomposition (u.image (localized S)) ∧
    (contract S (N.localized S)).IsMinimalPrimaryDecomposition u := by
  intro u
  have hu : u ⊆ t := Finset.filter_subset _ _
  have hu' := subfamily h hu
  have back {J} (hj : J ∈ u) := avoidsRadical S (hu'.primary hj) (Finset.mem_filter.mp hj).2
  have eq : (u.image (localized S)).inf id = N.localized S := by
    change _ = localized' L S f N
    rw [Finset.inf_image, ← h.inf_eq, ← Submodule.IsLocalizedModule.localized'FrameHom_apply,
      map_finset_inf]
    refine le_antisymm (Finset.le_inf fun J hj ↦ ?_) (Finset.inf_mono hu)
    by_cases hd : Disjoint (S : Set A) (moduleRad J : Set A)
    · exact Finset.inf_le (show J ∈ u from Finset.mem_filter.mpr ⟨hj, hd⟩)
    · change _ ≤ J.localized S
      rw [meetsRadical S hd]
      exact le_top
  have ec : contract S (N.localized S) = u.inf id := by
    rw [← eq, Finset.inf_image]
    ext x
    change f x ∈ u.inf (id ∘ localized S) ↔ x ∈ u.inf id
    simp only [Submodule.mem_finsetInf, Function.comp_apply, id_eq]
    exact forall_congr' fun J ↦ forall_congr' fun hj ↦
      show x ∈ contract S (J.localized S) ↔ x ∈ J by rw [(back hj).2.2]
  refine ⟨⟨eq, ?_, ?_, ?_⟩, ec.symm ▸ hu'⟩
  · intro K hk
    obtain ⟨J, hj, rfl⟩ := Finset.mem_image.mp hk
    exact (back hj).1
  · intro B hb C hc hne he
    obtain ⟨J, hj, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨K, hk, rfl⟩ := Finset.mem_image.mp hc
    change moduleRad (J.localized S) = moduleRad (K.localized S) at he
    have e := congrArg (Ideal.comap ι) he
    rw [contractRad, contractRad, (back hj).2.2, (back hk).2.2] at e
    exact hu'.distinct hj hk (fun h ↦ hne (congrArg _ h)) e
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
    exact (localized'gi L S f).gc.le_u_l K ((Submodule.mem_finsetInf.mp hx) K
      (Finset.mem_erase.mpr ⟨fun h ↦ hne (congrArg _ h), hk⟩))

end AtiyahMacdonald.Chapter04.Exercises.ModulePrimes
