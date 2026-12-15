module

public import Mathlib.RingTheory.Localization.Defs

/-! # Chapter 3. The universal property of fractions -/

public section

namespace AtiyahMacdonald.Chapter03

open IsLocalization

variable {A B : Type*} [CommRing A] [CommRing B] (S : Submonoid A)
  (g : A →+* B) (units : ∀ s : S, IsUnit (g s))

/-- Unnumbered exercise, p. 37. Both formulas compute operations of the
commutative ring on equivalence classes, hence respect representatives. -/
theorem fractionOperations :
    Nonempty (CommRing (Localization S)) ∧
    ∀ (a b : A) (s t : S),
      Localization.mk a s + Localization.mk b t =
        Localization.mk (a * t.val + b * s.val) (s*t) ∧
      Localization.mk a s * Localization.mk b t = Localization.mk (a*b) (s*t) := by
  refine ⟨⟨inferInstance⟩, fun a b s t => ⟨?_, Localization.mk_mul ..⟩⟩
  rw [Localization.add_mk, mul_comm a, mul_comm b, add_comm]

include units

/-- 3.1 -/
theorem factor :
    ∃! h : Localization S →+* B, h.comp (algebraMap A _) = g :=
  ⟨lift units, lift_comp units, fun j h =>
    (lift_unique (j := j) units (fun x => DFunLike.congr_fun h x)).symm⟩

/-- 3.2. Write the fraction condition after clearing its unit denominator. -/
theorem characterize (kill : ∀ a, g a = 0 → ∃ s : S, a * s.val = 0)
    (fractions : ∀ b : B, ∃ a : A, ∃ s : S, b * g s = g a) :
    ∃! h : Localization S ≃+* B, h.toRingHom.comp (algebraMap A _) = g := by
  obtain ⟨f, hf, unique⟩ := factor S g units
  have eq (x : A) : f (algebraMap A _ x) = g x := DFunLike.congr_fun hf x
  have bij : Function.Bijective f := by
    constructor
    · apply (injective_iff_map_algebraMap_eq S f).2
      intro x y
      refine ⟨fun e => congrArg f e, ?_⟩
      rw [eq, eq]
      intro h
      obtain ⟨s, hs⟩ := kill (x - y) (by rw [map_sub, h, sub_self])
      rw [← sub_eq_zero, ← map_sub]
      exact (map_eq_zero_iff S _ _).2 ⟨s, (mul_comm _ _).trans hs⟩
    · rw [← lift_unique units eq, lift_surjective_iff]
      intro b
      obtain ⟨a, s, e⟩ := fractions b
      exact ⟨(a, s), e⟩
  refine ⟨RingEquiv.ofBijective f bij, hf, fun e he => ?_⟩
  exact RingEquiv.ext fun x => DFunLike.congr_fun (unique e.toRingHom he) x

end AtiyahMacdonald.Chapter03
