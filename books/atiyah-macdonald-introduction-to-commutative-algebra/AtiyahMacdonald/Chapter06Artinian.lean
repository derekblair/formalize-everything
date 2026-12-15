module

public import Mathlib.RingTheory.KrullDimension.PID
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

public section

namespace AtiyahMacdonald.Chapter06

open Submodule

/-- Once a descending sequence leaves the top it lies in an Artinian interval. -/
private theorem artinianOfProper {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (h : ∀ N : Submodule A M, N ≠ ⊤ → IsArtinian A N) : IsArtinian A M := by
  apply monotone_stabilizes_iff_artinian.mp
  intro c
  by_cases hc : ∀ n, (c n).ofDual = ⊤
  · exact ⟨0, fun m _ ↦ (hc 0).trans (hc m).symm⟩
  obtain ⟨k, hk⟩ := not_forall.mp hc
  let N := (c k).ofDual
  have := h N hk
  let d : ℕ →o (Submodule A N)ᵒᵈ :=
    ⟨fun n ↦ OrderDual.toDual ((c n).ofDual.comap N.subtype),
      fun _ _ hle ↦ comap_mono (c.monotone hle)⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_artinian.mpr this d
  have he (i : ℕ) (hi : k ≤ i) : (d i).ofDual.map N.subtype = (c i).ofDual :=
    (map_comap_subtype N _).trans (inf_eq_right.mpr (c.monotone hi))
  refine ⟨max k n, fun m hm ↦ ?_⟩
  exact (he _ (le_max_left k n)).symm.trans
    ((congrArg (fun p ↦ (OrderDual.ofDual p).map N.subtype)
      ((hn _ (le_max_right k n)).symm.trans (hn m ((le_max_right k n).trans hm)))).trans
      (he m ((le_max_left k n).trans hm)))

variable (A K : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Algebra A K] [IsFractionRing A K]

/-- Every proper submodule of K/A is contained in a cyclic submodule killed
by a nonzero denominator. -/
private theorem artinianFractionQuotient :
    IsArtinian A (K ⧸ LinearMap.range (Algebra.linearMap A K)) := by
  let P := LinearMap.range (Algebra.linearMap A K)
  apply artinianOfProper
  intro N hn
  obtain ⟨z, _, hz⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hn)
  obtain ⟨x, rfl⟩ := P.mkQ_surjective z
  have hx : x ≠ 0 := by
    rintro rfl
    exact hz (by simp)
  let f := LinearMap.toSpanSingleton A (K ⧸ P) (P.mkQ x)
  have hle : N ≤ LinearMap.range f := by
    intro w hw
    obtain ⟨y, rfl⟩ := P.mkQ_surjective w
    by_cases hy : y = 0
    · simp [hy]
    rcases ValuationRing.isInteger_or_isInteger A (y / x) with ⟨a, ha⟩ | ⟨a, ha⟩
    · refine ⟨a, ?_⟩
      change a • P.mkQ x = P.mkQ y
      rw [← map_smul, Algebra.smul_def, ha, div_mul_cancel₀ _ hx]
    · rw [inv_div] at ha
      apply (hz ?_).elim
      have ht := N.smul_mem a hw
      rwa [← map_smul, Algebra.smul_def, ha, div_mul_cancel₀ _ hy] at ht
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A) x
  let I := Ideal.span ({b.val} : Set A)
  have hi : I ≤ LinearMap.ker f := by
    apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    change b.val • P.mkQ x = 0
    change x * algebraMap A K b.val = algebraMap A K a at hab
    rw [← map_smul, Algebra.smul_def, mul_comm, hab]
    exact LinearMap.mem_ker.mp (by rw [ker_mkQ]; exact ⟨a, rfl⟩)
  have := (isFiniteLength_iff_isNoetherian_isArtinian.mp
    (isFiniteLength_quotient_span_singleton A b.property)).2
  rw [← I.range_liftQ f hi] at hle
  exact isArtinian_of_le hle

/-- Exercise 4, negative part. For instance take the rational power series
ring and its fraction field. The quotient module has zero annihilator. -/
theorem exercise04Artinian :
    IsArtinian A (K ⧸ LinearMap.range (Algebra.linearMap A K)) ∧
    ¬IsArtinianRing (A ⧸ Module.annihilator A (K ⧸ LinearMap.range (Algebra.linearMap A K))) := by
  refine ⟨artinianFractionQuotient A K, ?_⟩
  let P := LinearMap.range (Algebra.linearMap A K)
  have ha : Module.annihilator A (K ⧸ P) = ⊥ := by
    apply eq_bot_iff.mpr
    intro a h
    change a = 0
    by_contra hne
    have hmap := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hne
    obtain ⟨π, hp⟩ := IsDiscreteValuationRing.exists_irreducible A
    have hπ := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hp.ne_zero
    have he := Module.mem_annihilator.mp h
      (P.mkQ ((algebraMap A K π)⁻¹ / algebraMap A K a))
    rw [← map_smul, Algebra.smul_def, mul_div_cancel₀ _ hmap, ← LinearMap.mem_ker, ker_mkQ] at he
    obtain ⟨u, hu⟩ := he
    apply hp.not_isUnit
    refine isUnit_iff_exists_inv.mpr ⟨u, ?_⟩
    apply IsFractionRing.injective A K
    rw [map_mul, map_one, show algebraMap A K u = _ from hu, mul_inv_cancel₀ hπ]
  rw [ha]
  intro h
  have := (RingEquiv.quotientBot A).isArtinianRing
  exact IsDiscreteValuationRing.not_isField A (IsArtinianRing.isField_of_isDomain A)

example := exercise04Artinian (PowerSeries ℚ) (FractionRing (PowerSeries ℚ))

end AtiyahMacdonald.Chapter06
