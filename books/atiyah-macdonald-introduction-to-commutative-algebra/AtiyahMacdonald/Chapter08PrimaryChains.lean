module

public import Mathlib.Order.JordanHolder
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Submodule

/-!
# Exercise 8.6 · Chains of primary ideals between `q` and `p`

Localization at `p` identifies the primary ideals between `q` and `p` with
the interval from `q_p` to the maximal ideal of `A_p` (4.8 and its converse).
Passing to `A_p/q_p`, an Artinian local ring, shows that every chain is
bounded by its length. A maximal chain becomes a composition series between
`q_p` and the maximal ideal in the modular lattice of ideals of `A_p`, and
the Jordan–Hölder theorem gives the common length.
-/

@[expose] public section

namespace AtiyahMacdonald.Chapter08.Exercises

open IsLocalRing

variable {A : Type*} [CommRing A]

/-- The primary ideals `I` with `q ⊆ I ⊆ p`, ordered by inclusion. -/
abbrev PrimaryInterval (q p : Ideal A) : Type _ := {I : Ideal A // I.IsPrimary ∧ q ≤ I ∧ I ≤ p}

namespace PrimaryInterval

variable {q p : Ideal A} [p.IsPrime]

local notation "Aₚ" => Localization.AtPrime p

/-- Extension to `A_p`. Primary ideals inside `p` are recovered by contraction. -/
noncomputable def extend : PrimaryInterval q p ↪o Ideal Aₚ :=
  OrderEmbedding.ofMapLEIff (fun I ↦ I.1.map (algebraMap A Aₚ)) fun I J ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ Ideal.map_mono h⟩
    have hd (K : PrimaryInterval q p) : Disjoint (p.primeCompl : Set A) K.1 :=
      Set.disjoint_left.mpr fun _ hx hK ↦ hx (K.2.2.2 hK)
    change I.1 ≤ J.1
    calc I.1 = (I.1.map (algebraMap A Aₚ)).under A :=
          (IsLocalization.under_map_of_isPrimary_disjoint p.primeCompl Aₚ I.2.1 (hd I)).symm
      _ ≤ (J.1.map (algebraMap A Aₚ)).under A := Ideal.comap_mono h
      _ = J.1 := IsLocalization.under_map_of_isPrimary_disjoint p.primeCompl Aₚ J.2.1 (hd J)

theorem extend_apply (I : PrimaryInterval q p) : extend I = I.1.map (algebraMap A Aₚ) := rfl

theorem extend_bounds (I : PrimaryInterval q p) :
    q.map (algebraMap A Aₚ) ≤ extend I ∧ extend I ≤ maximalIdeal Aₚ :=
  ⟨Ideal.map_mono I.2.2.1, (Ideal.map_mono I.2.2.2).trans
    (IsLocalization.AtPrime.map_eq_maximalIdeal p Aₚ).le⟩

variable (hqp : q.radical = p)
include hqp

theorem le_radical : maximalIdeal Aₚ ≤ (q.map (algebraMap A Aₚ)).radical := by
  have e : q.radical.map (algebraMap A Aₚ) = maximalIdeal Aₚ := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p Aₚ]
    exact congrArg (Ideal.map (algebraMap A Aₚ)) hqp
  rw [← e]
  exact Ideal.map_radical_le _

/-- Every ideal between `q_p` and the maximal ideal is extended from the interval. -/
theorem exists_extend (K : Ideal Aₚ) (h₁ : q.map (algebraMap A Aₚ) ≤ K)
    (h₂ : K ≤ maximalIdeal Aₚ) : ∃ I : PrimaryInterval q p, extend I = K := by
  have hrad : K.radical = maximalIdeal Aₚ :=
    le_antisymm ((Ideal.radical_mono h₂).trans (maximalIdeal.isMaximal Aₚ).isPrime.radical.le)
      ((le_radical hqp).trans (Ideal.radical_mono h₁))
  have hK : K.IsPrimary := Ideal.isPrimary_of_isMaximal_radical (hrad ▸ maximalIdeal.isMaximal Aₚ)
  refine ⟨⟨K.comap (algebraMap A Aₚ), hK.comap _, ?_, ?_⟩,
    IsLocalization.map_under p.primeCompl Aₚ K⟩
  · exact Ideal.le_comap_map.trans (Ideal.comap_mono h₁)
  · exact (Ideal.comap_mono (h₂.trans (IsLocalization.AtPrime.map_eq_maximalIdeal p Aₚ).ge)).trans
      (IsLocalization.under_map_of_isPrime_disjoint p.primeCompl Aₚ ‹p.IsPrime›
        (Set.disjoint_left.mpr fun _ hx hp ↦ hx hp)).le

/-- Extension carries a covering in the interval to a covering of ideals of `A_p`. -/
theorem covBy_extend {I J : PrimaryInterval q p} (h : I ⋖ J) : extend I ⋖ extend J := by
  refine ⟨extend.strictMono h.1, fun K hIK hKJ ↦ ?_⟩
  obtain ⟨L, rfl⟩ := exists_extend hqp K ((extend_bounds I).1.trans hIK.le)
    (hKJ.le.trans (extend_bounds J).2)
  exact h.2 (extend.lt_iff_lt.mp hIK) (extend.lt_iff_lt.mp hKJ)

/-- `A_p/q_p` is Artinian. -/
theorem isArtinianRing [IsNoetherianRing A] : IsArtinianRing (Aₚ ⧸ q.map (algebraMap A Aₚ)) := by
  have : IsNoetherianRing Aₚ := IsLocalization.isNoetherianRing p.primeCompl _ inferInstance
  refine quotient_artinian_of_mem_minimalPrimes_of_isLocalRing _ ⟨⟨inferInstance,
    (Ideal.le_radical).trans ((maximalIdeal.isMaximal Aₚ).isPrime.radical_le_iff.mpr ?_)⟩,
    fun P hP hPm ↦ (le_radical hqp).trans (hP.1.radical_le_iff.mpr hP.2)⟩
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p Aₚ]
  exact Ideal.map_mono (hqp ▸ Ideal.le_radical)

end PrimaryInterval

open PrimaryInterval

/-- Exercise 6. Let `q` be `p`-primary in a Noetherian ring. Chains of primary
ideals between `q` and `p` have bounded length. Maximal chains from `q` to `p`
(those that admit no further primary ideal between consecutive terms) all have
the same length. -/
theorem primaryChains [IsNoetherianRing A] (q p : Ideal A) (hq : q.IsPrimary)
    (hqp : q.radical = p) :
    (∃ N : ℕ, ∀ s : LTSeries (PrimaryInterval q p), s.length ≤ N) ∧
    ∀ s t : RelSeries {(I, J) : PrimaryInterval q p × PrimaryInterval q p | I ⋖ J},
      s.head.1 = q → s.last.1 = p → t.head.1 = q → t.last.1 = p → s.length = t.length := by
  have : p.IsPrime := hqp ▸ Ideal.isPrime_radical hq
  let Q := q.map (algebraMap A (Localization.AtPrime p))
  constructor
  · have := isArtinianRing hqp
    let ψ : PrimaryInterval q p → Ideal (Localization.AtPrime p ⧸ Q) := fun I ↦
      (extend I).map (Ideal.Quotient.mk Q)
    have hψ : StrictMono ψ := by
      refine strictMono_of_le_iff_le fun I J ↦ ⟨fun h ↦ Ideal.map_mono (extend.monotone h),
        fun h ↦ extend.le_iff_le.mp ?_⟩
      rw [← Ideal.comap_map_mk (extend_bounds I).1,
        ← Ideal.comap_map_mk (extend_bounds J).1]
      exact Ideal.comap_mono h
    refine ⟨(Module.length (Localization.AtPrime p ⧸ Q) (Localization.AtPrime p ⧸ Q)).toNat,
      fun s ↦ ?_⟩
    have h := Order.LTSeries.length_le_krullDim (s.map ψ hψ)
    rw [show Order.krullDim (Ideal (Localization.AtPrime p ⧸ Q)) = _ from
      (Module.coe_length _ _).symm, ← ENat.natCast_toNat Module.length_ne_top] at h
    exact_mod_cast h
  · intro s t hs₀ hs₁ ht₀ ht₁
    let f : SetRel.Hom {(I, J) : PrimaryInterval q p × PrimaryInterval q p | I ⋖ J}
        {(x, y) : Ideal (Localization.AtPrime p) × Ideal (Localization.AtPrime p) |
          JordanHolderLattice.IsMaximal x y} :=
      ⟨extend, fun h ↦ covBy_extend hqp h⟩
    have hhead (u : RelSeries {(I, J) : PrimaryInterval q p × PrimaryInterval q p | I ⋖ J})
        (hu : u.head.1 = q) : (u.map f).head = Q := by
      rw [RelSeries.head_map]
      change Ideal.map (algebraMap A (Localization.AtPrime p)) u.head.1 = Q
      rw [hu]
    have hlast (u : RelSeries {(I, J) : PrimaryInterval q p × PrimaryInterval q p | I ⋖ J})
        (hu : u.last.1 = p) :
        (u.map f).last = p.map (algebraMap A (Localization.AtPrime p)) := by
      rw [RelSeries.last_map]
      change Ideal.map (algebraMap A (Localization.AtPrime p)) u.last.1 = _
      rw [hu]
    exact (CompositionSeries.jordan_holder (s.map f) (t.map f)
      ((hhead s hs₀).trans (hhead t ht₀).symm) ((hlast s hs₁).trans (hlast t ht₁).symm)).length_eq

end AtiyahMacdonald.Chapter08.Exercises
