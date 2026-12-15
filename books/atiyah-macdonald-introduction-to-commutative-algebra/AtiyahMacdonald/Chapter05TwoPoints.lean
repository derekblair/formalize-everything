module

public import AtiyahMacdonald.Chapter05Exercises

public section

namespace AtiyahMacdonald.Chapter05.TwoPoints

open Polynomial IsLocalization

noncomputable section

abbrev base : Subalgebra ℚ ℚ[X] := Algebra.adjoin ℚ {X ^ 2 - 1}
abbrev incl : base →+* ℚ[X] := base.val.toRingHom
abbrev point (a : ℚ) := (aeval a : ℚ[X] →ₐ[ℚ] ℚ).toRingHom
abbrev upstairs := RingHom.ker (point 1)
abbrev downstairs := Ideal.comap incl upstairs

instance : upstairs.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun a ↦ ⟨C a, by simp [point]⟩

instance : downstairs.IsMaximal := by
  change (RingHom.ker ((point 1).comp incl)).IsMaximal
  apply RingHom.ker_isMaximal_of_surjective
  intro a
  refine ⟨algebraMap ℚ base a, ?_⟩
  change aeval (1 : ℚ) (algebraMap ℚ ℚ[X] a) = a
  exact (aeval (1 : ℚ)).commutes a

theorem integral : incl.IsIntegral := by
  have hx : IsIntegral base (X : ℚ[X]) := by
    apply IsIntegral.of_pow (show 0 < 2 by decide)
    have h : (X : ℚ[X]) ^ 2 ∈ base := by
      have h' : (X : ℚ[X]) ^ 2 - 1 ∈ base := Algebra.subset_adjoin (Set.mem_singleton _)
      simpa using base.add_mem h' base.one_mem
    exact isIntegral_algebraMap (x := (⟨_, h⟩ : base))
  intro p
  change IsIntegral base p
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => exact hp.add hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    exact (isIntegral_algebraMap (x := algebraMap ℚ base a)).mul (hx.pow n)

theorem samePoint (a : base) : point 1 (incl a) = point (-1) (incl a) := by
  have sub : base ≤ (aeval (1 : ℚ)).equalizer (aeval (-1 : ℚ)) := by
    apply Algebra.adjoin_le
    rw [Set.singleton_subset_iff]
    apply (AlgHom.mem_equalizer ..).mpr
    simp
  exact sub a.property

abbrev localMap : Localization.AtPrime downstairs →+* Localization.AtPrime upstairs :=
  Localization.localRingHom downstairs upstairs incl rfl

/-- The unit-reflection argument needs only integrality of the inverse.
Use the reciprocal polynomial as in RingHom.IsIntegral.isLocalHom. -/
private theorem reflect {R T : Type*} [CommRing R] [CommRing T] (g : R →+* T)
    (hg : Function.Injective g) (a : R) (u : IsUnit (g a))
    (hi : g.IsIntegralElem (↑(u.unit⁻¹) : T)) : IsUnit a := by
  obtain ⟨p, hm, hp⟩ := hi
  refine .of_mul_eq_one (-p.reverse.divX.eval a) ?_
  nth_rewrite 1 [mul_neg, ← eval_X (x := a), ← eval_mul, ← hm, ← coeff_zero_reverse,
    ← add_eq_zero_iff_neg_eq, ← eval_C (a := p.reverse.coeff 0), ← eval_add, X_mul_divX_add,
    ← (injective_iff_map_eq_zero' _).mp hg, ← eval₂_hom]
  rwa [← eval₂_reverse_eq_zero_iff] at hp

private theorem inverseObstruction {R D B : Type*} [CommRing R] [CommRing D] [CommRing B]
    (l : R →+* B) (f : R →+* D) (g : D →+* B) (v : D →+* ℚ)
    (fac : l = g.comp f) (inj : Function.Injective g) (a : D) (b : B)
    (e : g a = b) (u : IsUnit b) (z : v a = 0) :
    ∃ y : B, b * y = 1 ∧ ¬ l.IsIntegralElem y := by
  subst b
  subst l
  refine ⟨↑(u.unit⁻¹), u.unit.mul_inv, fun hi ↦ ?_⟩
  have bad := (reflect g inj a u (RingHom.isIntegralElem.of_comp f g hi)).map v
  simp [z] at bad

/-- Keep both points before passing to the single local ring. An integral
inverse would already make X+1 invertible at the second point. -/
theorem obstruction :
    ∃ y : Localization.AtPrime upstairs,
      algebraMap ℚ[X] _ (X + 1) * y = 1 ∧
      ¬ RingHom.IsIntegralElem (R := Localization.AtPrime downstairs) localMap y := by
  let B := Localization.AtPrime upstairs
  let S := downstairs.primeCompl.map incl
  let D := Localization S
  let j := algebraMap ℚ[X] D
  let k := algebraMap ℚ[X] B
  have sub : S ≤ upstairs.primeCompl := by
    rintro _ ⟨a, ha, rfl⟩
    exact ha
  have units (s : S) : IsUnit (k s) := map_units B (⟨s, sub s.property⟩ : upstairs.primeCompl)
  let g : D →+* B := IsLocalization.lift units
  have inj : Function.Injective g := by
    apply (IsLocalization.lift_injective_iff units).mpr
    intro x y
    rw [(IsLocalization.injective D (sub.trans upstairs.primeCompl_le_nonZeroDivisors)).eq_iff,
      (IsLocalization.injective B upstairs.primeCompl_le_nonZeroDivisors).eq_iff]
  have hu (s : downstairs.primeCompl) : IsUnit ((j.comp incl) s) :=
    map_units D (⟨incl s, ⟨s, s.property, rfl⟩⟩ : S)
  let f : Localization.AtPrime downstairs →+* D := IsLocalization.lift hu
  have fac : localMap = g.comp f := by
    apply IsLocalization.ringHom_ext downstairs.primeCompl
    ext a
    simp only [RingHom.comp_apply, localMap, Localization.localRingHom_to_map, f, g,
      IsLocalization.lift_eq]
    exact (IsLocalization.lift_eq units (incl a) (S := D)).symm
  have hv (s : S) : IsUnit (point (-1) s) := by
    obtain ⟨a, ha, e⟩ := s.property
    rw [← e, ← samePoint, isUnit_iff_ne_zero]
    exact ha
  let v : D →+* ℚ := IsLocalization.lift hv
  have hx : X + 1 ∈ upstairs.primeCompl := by
    change point 1 (X + 1) ≠ 0
    norm_num [point]
  refine inverseObstruction (R := Localization.AtPrime downstairs) (B := B) (D := D) localMap f g v
    fac inj (j (X + 1)) (k (X + 1))
    (IsLocalization.lift_eq (S := D) units (X + 1)) (map_units B (⟨_, hx⟩ : upstairs.primeCompl)) ?_
  rw [show v (j (X + 1)) = point (-1) (X + 1) from IsLocalization.lift_eq hv _]
  simp [point]

end
end AtiyahMacdonald.Chapter05.TwoPoints

namespace AtiyahMacdonald.Chapter05
open TwoPoints

/-- 4. The map on local rings need not be integral. -/
theorem exercise04 :
    Function.Injective incl ∧ incl.IsIntegral ∧ upstairs.IsMaximal ∧
    downstairs = Ideal.comap incl upstairs ∧ downstairs.IsMaximal ∧
    ¬ RingHom.IsIntegral (R := Localization.AtPrime downstairs) (A := Localization.AtPrime upstairs) localMap := by
  obtain ⟨y, _, hy⟩ := obstruction
  exact ⟨fun _ _ ↦ Subtype.ext, integral, inferInstance, rfl, inferInstance, fun h ↦ hy (h y)⟩

end AtiyahMacdonald.Chapter05
