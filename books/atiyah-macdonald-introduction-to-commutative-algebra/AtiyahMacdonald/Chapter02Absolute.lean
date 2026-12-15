module

public import Mathlib.RingTheory.Ideal.Pure
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-! # Absolutely flat rings (Exercises 27–28) -/

public section

namespace AtiyahMacdonald.Chapter02.Exercises

universe u v

def AbsolutelyFlat (R : Type u) [CommRing R] :=
  ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.Flat R M

variable {R : Type u} [CommRing R]

theorem flatOfSummands (h : ∀ I : Ideal R, I.FG → ∃ J : Ideal R, IsCompl I J)
    (M : Type v) [AddCommGroup M] [Module R M] : Module.Flat R M := by
  apply Module.Flat.iff_rTensor_injective.mpr
  intro I hI
  obtain ⟨J, hJ⟩ := h I hI
  have he := congrArg (LinearMap.rTensor M) (Submodule.projectionOnto_comp_subtype hJ)
  rw [LinearMap.rTensor_comp, LinearMap.rTensor_id] at he
  exact Function.LeftInverse.injective (g := (I.projectionOnto J hJ).rTensor M)
    (fun x => DFunLike.congr_fun he x)

theorem summandsOfPrincipal
    (h : ∀ x : R, IsIdempotentElem (Ideal.span {x})) (I : Ideal R) (hi : I.FG) :
    ∃ J : Ideal R, IsCompl I J := by
  have hI : IsIdempotentElem I := by
    apply le_antisymm Ideal.mul_le_left
    intro x hx
    have le : Ideal.span {x} ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)
    exact mul_le_mul' le le ((h x).symm ▸ Ideal.mem_span_singleton_self x)
  obtain ⟨e, he, heI⟩ := (Ideal.isIdempotentElem_iff_of_fg I hi).mp hI
  rw [Ideal.submodule_span_eq] at heI
  have em : e ∈ I := heI.symm ▸ Ideal.mem_span_singleton_self e
  let f := LinearMap.toSpanSingleton R I ⟨e, em⟩
  refine ⟨LinearMap.ker f, LinearMap.isCompl_of_proj ?_⟩
  intro x
  apply Subtype.ext
  change x.val * e = x.val
  have hx := heI.le x.property
  rw [Ideal.mem_span_singleton] at hx
  obtain ⟨a, ha⟩ := hx
  rw [ha, mul_right_comm, he.eq]

theorem exercise27 (R : Type u) [CommRing R] :
    List.TFAE [AbsolutelyFlat R, ∀ x : R, IsIdempotentElem (Ideal.span {x}),
      ∀ I : Ideal R, I.FG → ∃ J : Ideal R, IsCompl I J] := by
  tfae_have 1 → 2 := by
    intro h x
    have : (Ideal.span {x}).Pure := h _
    exact Ideal.isIdempotentElem_of_pure _
  tfae_have 2 → 3 := summandsOfPrincipal
  tfae_have 3 → 1 := fun h M _ _ => flatOfSummands h M
  tfae_finish

theorem absoluteCriterion : AbsolutelyFlat R ↔ ∀ x : R, ∃ a : R, x = x * x * a := by
  refine ((exercise27 R).out 1 2).trans ?_
  apply forall_congr'
  intro x
  rw [IsIdempotentElem, Ideal.span_singleton_mul_span_singleton]
  constructor
  · intro h
    apply Ideal.mem_span_singleton.mp
    rw [h]
    exact Ideal.mem_span_singleton_self _
  · intro h
    exact le_antisymm (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (Ideal.mem_span_singleton.mpr ⟨x, rfl⟩)))
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton.mpr h)))

theorem exercise28Boolean (h : ∀ x : R, x * x = x) : AbsolutelyFlat R :=
  absoluteCriterion.mpr fun x => ⟨1, by rw [h, mul_one]⟩

theorem exercise28Power (h : ∀ x : R, ∃ n : ℕ, 1 < n ∧ x ^ n = x) : AbsolutelyFlat R := by
  apply absoluteCriterion.mpr
  intro x
  obtain ⟨n, hn, hx⟩ := h x
  exact ⟨x ^ (n - 2), by rw [← pow_two, ← pow_add, Nat.add_sub_of_le hn, hx]⟩

theorem exercise28Image {S : Type*} [CommRing S] (h : AbsolutelyFlat R)
    (f : R →+* S) (hf : Function.Surjective f) : AbsolutelyFlat S := by
  apply absoluteCriterion.mpr
  intro y
  obtain ⟨x, rfl⟩ := hf y
  obtain ⟨a, ha⟩ := absoluteCriterion.mp h x
  exact ⟨f a, by simpa only [map_mul] using congrArg f ha⟩

theorem exercise28Local [IsLocalRing R] (h : AbsolutelyFlat R) : IsField R := by
  apply IsLocalRing.isField_iff_maximalIdeal_eq.mpr
  apply bot_unique
  intro x hx
  obtain ⟨a, ha⟩ := absoluteCriterion.mp h x
  have hu := (IsLocalRing.isUnit_or_isUnit_one_sub_self (x * a)).resolve_left
    (fun hu => (show ¬ IsUnit x from hx) (isUnit_of_mul_isUnit_left hu))
  exact hu.mul_left_inj.mp (by rw [mul_sub, mul_one, ← mul_assoc, ← ha, sub_self, zero_mul])

theorem exercise28Nonunit (h : AbsolutelyFlat R) (x : R) (hx : ¬ IsUnit x) :
    x ∉ nonZeroDivisors R := by
  obtain ⟨a, ha⟩ := absoluteCriterion.mp h x
  intro hr
  have hz := mem_nonZeroDivisors_iff_left.mp hr (1 - x * a)
    (by rw [mul_sub, mul_one, ← mul_assoc, ← ha, sub_self])
  exact hx (isUnit_of_mul_isUnit_left (show IsUnit (x * a) by rw [← sub_eq_zero.mp hz]; exact isUnit_one))

end AtiyahMacdonald.Chapter02.Exercises
