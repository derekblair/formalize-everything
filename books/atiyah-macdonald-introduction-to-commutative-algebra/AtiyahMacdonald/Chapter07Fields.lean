module

public import Mathlib.RingTheory.Adjoin.Tower
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.FieldTheory.IsAlgClosed.Basic

public section

namespace AtiyahMacdonald.Chapter07

/-- 7.8. Artin–Tate, with both alternatives for the upper extension. -/
theorem artinTate (A B C : Type*) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    (_ : Function.Injective (algebraMap A B)) (hi : Function.Injective (algebraMap B C))
    [IsNoetherianRing A] [Algebra.FiniteType A C]
    (h : Module.Finite B C ∨ Algebra.IsIntegral B C) : Algebra.FiniteType A B := by
  have hf : Module.Finite B C := h.elim id fun hInt ↦
    Algebra.finite_iff_isIntegral_and_finiteType.mpr
      ⟨hInt, Algebra.FiniteType.of_restrictScalars_finiteType A B C⟩
  exact ⟨fg_of_fg_of_fg A B C (Algebra.FiniteType.out) hf.fg_top hi⟩

variable (k : Type*) [Field k]

/-- 7.9. Zariski's lemma. -/
theorem finiteFieldExtension (E : Type*) [Field E] [Algebra k E] [Algebra.FiniteType k E] :
    Module.Finite k E ∧ Algebra.IsAlgebraic k E := by
  have := finite_of_finite_type_of_isJacobsonRing k E
  exact ⟨this, inferInstance⟩

/-- 7.10. Weak Nullstellensatz, including the algebraically closed case. -/
theorem residueExtension {A : Type*} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (m : Ideal A) [m.IsMaximal] :
    Module.Finite k (A ⧸ m) ∧ Algebra.IsAlgebraic k (A ⧸ m) ∧
      (IsAlgClosed k → Nonempty ((A ⧸ m) ≃ₐ[k] k)) := by
  let := Ideal.Quotient.field m
  obtain ⟨hf, ha⟩ := finiteFieldExtension k (A ⧸ m)
  refine ⟨hf, ha, fun _ ↦ ?_⟩
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral).symm⟩

end AtiyahMacdonald.Chapter07
