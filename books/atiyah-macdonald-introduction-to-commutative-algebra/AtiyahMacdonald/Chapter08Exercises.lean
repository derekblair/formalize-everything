module

public import AtiyahMacdonald.Chapter08
public import AtiyahMacdonald.Chapter04Symbolic
public import AtiyahMacdonald.Chapter07Primary
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.Tactic.TFAE

public section

namespace AtiyahMacdonald.Chapter08.Exercises

open Chapter04.Exercises

variable {A : Type*} [CommRing A]

/-- Exercise 1. The power bound works for any primary ideal. -/
theorem eventualContainment [IsNoetherianRing A] (q p : Ideal A) [p.IsPrime]
    (hq : q.IsPrimary) (hp : q.radical = p) :
    ∃ r : ℕ, 0 < r ∧ ∀ n ≥ r, sat p.primeCompl (p ^ n) ≤ q := by
  obtain ⟨r, hr, h⟩ := Chapter07.radicalPower q
  rw [hp] at h
  have he := (Chapter04.avoidsRadical p.primeCompl hq (by
    rw [hp]
    exact Set.disjoint_left.mpr fun _ hs hx ↦ hs hx)).2.2
  refine ⟨r, hr, fun n hn ↦ ?_⟩
  exact (Ideal.comap_mono (Ideal.map_mono ((Ideal.pow_le_pow_right hn).trans h))).trans he.le

/-- Exercise 2 -/
theorem discreteSpectrum [IsNoetherianRing A] :
    List.TFAE [IsArtinianRing A,
      DiscreteTopology (PrimeSpectrum A) ∧ Finite (PrimeSpectrum A),
      DiscreteTopology (PrimeSpectrum A)] := by
  tfae_have 1 → 2 := fun _ ↦ ⟨inferInstance, inferInstance⟩
  tfae_have 2 → 3 := And.left
  tfae_have 3 → 1 := fun h ↦ isArtinianRing_iff_krullDimLE_zero.mpr
    (PrimeSpectrum.discreteTopology_iff_finite_and_krullDimLE_zero.mp h).2
  tfae_finish

/-- Exercise 3 -/
theorem finiteAlgebra (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] : IsArtinianRing A ↔ Module.Finite k A :=
  (Module.finite_iff_isArtinianRing k A).symm

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]

/-- Exercise 4. The algebra structure specifies the ring map. -/
theorem fibers [Algebra.FiniteType A B] :
    (Module.Finite A B →
      ∀ x, IsDiscrete (PrimeSpectrum.comap (algebraMap A B) ⁻¹' {x})) ∧
    ((∀ x, IsDiscrete (PrimeSpectrum.comap (algebraMap A B) ⁻¹' {x})) ↔
      ∀ p : Ideal A, ∀ [p.IsPrime], Module.Finite p.ResidueField (p.Fiber B)) ∧
    ((∀ p : Ideal A, ∀ [p.IsPrime], Module.Finite p.ResidueField (p.Fiber B)) →
      ∀ x, (PrimeSpectrum.comap (algebraMap A B) ⁻¹' {x}).Finite) := by
  have hf : Algebra.QuasiFinite A B ↔ ∀ p : Ideal A, ∀ [p.IsPrime],
      Module.Finite p.ResidueField (p.Fiber B) := ⟨fun h ↦ h.finite_fiber, fun h ↦ ⟨h⟩⟩
  rw [← hf]
  refine ⟨fun _ x ↦ Algebra.QuasiFinite.isDiscrete_comap_preimage_singleton x,
    ⟨fun h ↦ ?_, fun _ x ↦ Algebra.QuasiFinite.isDiscrete_comap_preimage_singleton x⟩,
    fun _ x ↦ Algebra.QuasiFinite.finite_comap_preimage_singleton x⟩
  apply Algebra.QuasiFinite.iff_finite_comap_preimage_singleton.mpr
  intro x
  let e := PrimeSpectrum.preimageHomeomorphFiber A B x
  have := (h x).to_subtype
  have := e.discreteTopology
  exact e.toEquiv.finite_iff.mpr finite_of_compact_of_discrete

/-- Exercise 4, retaining finite type. No fiber assumption is needed. -/
theorem finiteIntegral [Algebra.FiniteType A B] [Algebra.IsIntegral A B] :
    Module.Finite A B :=
  Algebra.finite_iff_isIntegral_and_finiteType.mpr ⟨inferInstance, inferInstance⟩

/-- Exercise 4, dropping finite type. Take an algebraic closure of a finite field. -/
theorem integralCounterexample (k : Type*) [Field k] [Finite k] :
    Algebra.IsIntegral k (AlgebraicClosure k) ∧
    (∀ x, (PrimeSpectrum.comap (algebraMap k (AlgebraicClosure k)) ⁻¹' {x}).Finite) ∧
    ¬ Module.Finite k (AlgebraicClosure k) := by
  refine ⟨inferInstance, fun _ ↦ Set.toFinite _, fun _ ↦ ?_⟩
  have := Module.finite_of_finite k (M := AlgebraicClosure k)
  exact not_finite (AlgebraicClosure k)

end AtiyahMacdonald.Chapter08.Exercises
