module

public import AtiyahMacdonald.Chapter05Exercises
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.MonoidAlgebra.Support

public section

namespace AtiyahMacdonald.Chapter05.Prescribed

open AddMonoidAlgebra
open scoped Pointwise

variable {k Γ : Type*} [Field k] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

theorem domain (k Γ : Type*) [Field k] [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] : IsDomain (AddMonoidAlgebra k Γ) := inferInstance

/-- A total representative of the least exponent, with an unused default at zero. -/
noncomputable def least (f : AddMonoidAlgebra k Γ) : Γ := by
  classical
  exact if h : f.coeff.support.Nonempty then f.coeff.support.min' h else 0

omit [IsOrderedAddMonoid Γ] in
theorem least_mem {f : AddMonoidAlgebra k Γ} (hf : f ≠ 0) :
    least f ∈ f.coeff.support := by
  have h : f.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr
    (mt coeff_eq_zero.mp hf)
  rw [least, dite_eq_left h]
  exact Finset.min'_mem _ _

omit [IsOrderedAddMonoid Γ] in
theorem least_le {f : AddMonoidAlgebra k Γ} {a : Γ} (ha : a ∈ f.coeff.support) :
    least f ≤ a := by
  rw [least, dite_eq_left (show f.coeff.support.Nonempty from ⟨a, ha⟩)]
  exact Finset.min'_le _ _ ha

theorem least_mul (f g : AddMonoidAlgebra k Γ) (hf : f ≠ 0) (hg : g ≠ 0) :
    least (f * g) = least f + least g := by
  classical
  have hu : UniqueAdd f.coeff.support g.coeff.support (least f) (least g) := by
    intro a b ha hb e
    have ea := (least_le ha).eq_or_lt.resolve_right fun h ↦
      (add_lt_add_of_lt_of_le h (least_le hb)).ne e.symm
    rw [ea] at e
    exact ⟨ea.symm, add_left_cancel e⟩
  apply le_antisymm
  · apply least_le
    rw [Finsupp.mem_support_iff, coeff_mul_add_of_uniqueAdd hu]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp (least_mem hf))
      (Finsupp.mem_support_iff.mp (least_mem hg))
  · obtain ⟨a, ha, b, hb, he⟩ := Finset.mem_add.mp
      (support_coeff_mul_subset f g (least_mem (mul_ne_zero hf hg)))
    exact he ▸ add_le_add (least_le ha) (least_le hb)

omit [IsOrderedAddMonoid Γ] in
theorem least_add (f g : AddMonoidAlgebra k Γ) (h : f + g ≠ 0) :
    min (least f) (least g) ≤ least (f + g) := by
  classical
  have hm := least_mem h
  rw [coeff_add] at hm
  rcases Finset.mem_union.mp (Finsupp.support_add hm) with ha | hb
  · exact (min_le_left ..).trans (least_le ha)
  · exact (min_le_right ..).trans (least_le hb)

/-- Extension to fractions. Requiring agreement also at zero fixes the
arbitrary default there. All valuation laws concern nonzero arguments. -/
theorem extend {R : Type*} [CommRing R] [IsDomain R] (K : Type*) [Field K]
    [Algebra R K] [IsFractionRing R K] (v : R → Γ)
    (hm : ∀ a b, a ≠ 0 → b ≠ 0 → v (a*b) = v a + v b)
    (ha : ∀ a b, a + b ≠ 0 → min (v a) (v b) ≤ v (a+b)) :
    ∃! w : K → Γ, (∀ a, w (algebraMap R K a) = v a) ∧
      (∀ x y, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y) ∧
      ∀ x y, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (w x) (w y) ≤ w (x+y) := by
  classical
  let j := algebraMap R K
  have inj : Function.Injective j := IsFractionRing.injective R K
  have nz {a : R} : j a ≠ 0 ↔ a ≠ 0 := map_ne_zero_iff _ inj
  choose a b hb he using IsFractionRing.div_surjective R (K := K)
  let w (x : K) := if x = 0 then v 0 else v (a x) - v (b x)
  have num (x : K) (hx : x ≠ 0) : a x ≠ 0 :=
    fun h ↦ hx (by rw [← he x, h, map_zero, zero_div])
  have eq (x : K) (hx : x ≠ 0) (c d : R) (hd : d ≠ 0) (e : j c / j d = x) :
      w x = v c - v d := by
    have hcd : c ≠ 0 := by rintro rfl; simp at e; exact hx e.symm
    have hax := num x hx
    have hbx := nonZeroDivisors.ne_zero (hb x)
    have H : a x * d = c * b x := inj (by
      rw [map_mul, map_mul]
      exact (div_eq_div_iff (nz.mpr hbx) (nz.mpr hd)).mp ((he x).trans e.symm))
    rw [show w x = _ from ite_eq_right hx, sub_eq_sub_iff_add_eq_add,
      ← hm _ _ hax hd, ← hm _ _ hcd hbx, H]
  have h1 : v 1 = 0 := by simpa using hm 1 1 one_ne_zero one_ne_zero
  refine ⟨w, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro c
    by_cases hc : c = 0
    · simp [hc, w]
    simpa [h1] using eq (j c) (nz.mpr hc) c 1 one_ne_zero (by simp)
  · intro x y hx hy
    have hax := num x hx
    have hay := num y hy
    have bx := nonZeroDivisors.ne_zero (hb x)
    have by' := nonZeroDivisors.ne_zero (hb y)
    have e : j (a x * a y) / j (b x * b y) = x * y := by
      rw [map_mul, map_mul, ← div_mul_div_comm]
      exact congrArg₂ (· * ·) (he x) (he y)
    rw [eq _ (mul_ne_zero hx hy) _ _ (mul_ne_zero bx by') e,
      hm _ _ hax hay, hm _ _ bx by', eq x hx _ _ bx (he x), eq y hy _ _ by' (he y)]
    abel
  · intro x y hx hy hs
    have hax := num x hx
    have hay := num y hy
    have bx := nonZeroDivisors.ne_zero (hb x)
    have by' := nonZeroDivisors.ne_zero (hb y)
    have e : j (a x * b y + b x * a y) / j (b x * b y) = x + y := by
      rw [map_add, map_mul, map_mul, map_mul, ← div_add_div _ _ (nz.mpr bx) (nz.mpr by')]
      exact congrArg₂ (· + ·) (he x) (he y)
    have hn : a x * b y + b x * a y ≠ 0 := by
      intro h
      rw [h, map_zero, zero_div] at e
      exact hs e.symm
    rw [eq _ hs _ _ (mul_ne_zero bx by') e, hm _ _ bx by', eq x hx _ _ bx (he x),
      eq y hy _ _ by' (he y), le_sub_iff_add_le, ← min_add_add_right]
    refine le_trans ?_ (ha _ _ hn)
    rw [hm _ _ hax by', hm _ _ bx hay]
    apply le_of_eq
    congr 1 <;> abel
  · rintro u ⟨hu, um, -⟩
    funext x
    by_cases hx : x = 0
    · simpa [hx, w] using hu 0
    have bx := nonZeroDivisors.ne_zero (hb x)
    have h := um x (j (b x)) hx (nz.mpr bx)
    rw [← (div_eq_iff (nz.mpr bx)).mp (he x)] at h
    rw [eq x hx _ _ bx (he x), eq_sub_iff_add_eq, ← hu, ← hu]
    exact h.symm

/-- Exercise 33. Every exponent is attained on a nonzero monomial. -/
theorem exercise33 (k Γ : Type*) [Field k] [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (K : Type*) [Field K] [Algebra (AddMonoidAlgebra k Γ) K]
    [IsFractionRing (AddMonoidAlgebra k Γ) K] :
    ∃! w : K → Γ, (∀ a, w (algebraMap (AddMonoidAlgebra k Γ) K a) = least a) ∧
      (∀ x y, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y) ∧
      (∀ x y, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (w x) (w y) ≤ w (x+y)) ∧
      ∀ γ : Γ, ∃ x : Kˣ, w x = γ := by
  obtain ⟨w, ⟨hw, hm, ha⟩, hu⟩ := extend (R := AddMonoidAlgebra k Γ) K least least_mul least_add
  refine ⟨w, ⟨hw, hm, ha, ?_⟩, fun u h ↦ hu u ⟨h.1, h.2.1, h.2.2.1⟩⟩
  intro γ
  let a : AddMonoidAlgebra k Γ := single γ 1
  have hn : a ≠ 0 := by simp [a]
  have he := least_mem hn
  rw [show a.coeff.support = {γ} by simp [a], Finset.mem_singleton] at he
  exact ⟨Units.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective _ K)).mpr hn),
    (hw a).trans he⟩

end AtiyahMacdonald.Chapter05.Prescribed
