module

public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley

public section

namespace AtiyahMacdonald.Chapter07

open TopologicalSpace MvPolynomial PrimeSpectrum Topology

theorem exercise07 {k ι : Type*} [Field k] {n : ℕ} (f : ι → MvPolynomial (Fin n) k) :
    ∃ s : Set ι, s.Finite ∧ ∀ x : Fin n → k,
      (∀ i, aeval x (f i) = 0) ↔ ∀ i ∈ s, aeval x (f i) = 0 := by
  obtain ⟨t, ht, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial (Fin n) k)
    (Set.range f)).mp (IsNoetherian.noetherian _)
  obtain ⟨s, -, hs, hst⟩ := t.finite_toSet.exists_subset_finite_image_eq
    (f := f) (s := Set.univ) (by rwa [Set.image_univ])
  change Ideal.span (Set.range f) = Ideal.span (t : Set (MvPolynomial (Fin n) k)) at he
  rw [← hst] at he
  refine ⟨s, hs, fun x ↦ ?_⟩
  have H := congrArg (fun I ↦ x ∈ MvPolynomial.zeroLocus k I) he
  simpa [MvPolynomial.zeroLocus_span] using H

theorem exercise14 (k : Type*) [Field k] [IsAlgClosed k] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) k)) :
    vanishingIdeal k (MvPolynomial.zeroLocus k I) = I.radical :=
  vanishingIdeal_zeroLocus_eq_radical I

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] [Algebra.FiniteType A B]

private theorem fiberNoetherian (p : PrimeSpectrum A) : IsNoetherianRing (p.asIdeal.Fiber B) :=
  Algebra.FiniteType.isNoetherianRing p.asIdeal.ResidueField _

theorem exercise13 (p : PrimeSpectrum A) :
    NoetherianSpace ↥(comap (algebraMap A B) ⁻¹' {p}) := by
  have := fiberNoetherian A B p
  exact (noetherianSpace_iff_of_homeomorph (preimageHomeomorphFiber A B p)).mpr inferInstance

variable [IsNoetherianRing A]

theorem exercise23 {E : Set (PrimeSpectrum B)} (hE : IsConstructible E) :
    IsConstructible (comap (algebraMap A B) '' E) :=
  isConstructible_comap_image (RingHom.finitePresentation_algebraMap.mpr
    (Algebra.FinitePresentation.of_finiteType.mp inferInstance)) hE

/-- For the converse, the closure of a fiber is covered by the closures
of its finitely many minimal points. -/
theorem exercise24 : IsOpenMap (comap (algebraMap A B)) ↔ Algebra.HasGoingDown A B := by
  constructor
  · rw [Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap]
    intro ho y p hp
    have := fiberNoetherian A B p
    let e := preimageOrderIsoFiber A B p
    let C (z : PrimeSpectrum (p.asIdeal.Fiber B)) := closure {(e.symm z).val}
    have hclosed : IsClosed (⋃ z ∈ {z | IsMin z}, C z) :=
      (finite_setOfPred_isMin _).isClosed_biUnion fun _ _ ↦ isClosed_closure
    have hy : y ∈ closure (comap (algebraMap A B) ⁻¹' {p}) :=
      ho.preimage_closure_subset_closure_preimage (s := {p}) hp.mem_closure
    have hsub : comap (algebraMap A B) ⁻¹' {p} ⊆ ⋃ z ∈ {z | IsMin z}, C z := by
      intro x hx
      let w := e ⟨x, hx⟩
      obtain ⟨q, hq, hle⟩ := Ideal.exists_minimalPrimes_le (J := w.asIdeal) bot_le
      let z : PrimeSpectrum (p.asIdeal.Fiber B) := ⟨q, hq.1.1⟩
      have hz : e.symm z ≤ (⟨x, hx⟩ : ↥(comap (algebraMap A B) ⁻¹' {p})) :=
        e.symm_apply_le.mpr hle
      exact Set.mem_biUnion (isMin_iff.mpr hq : IsMin z) ((le_iff_mem_closure _ _).mp hz)
    obtain ⟨z, -, hz⟩ := Set.mem_iUnion₂.mp (closure_minimal hsub hclosed hy)
    exact ⟨(e.symm z).val, specializes_iff_mem_closure.mpr hz, (e.symm z).property⟩
  · intro h
    have := Algebra.FinitePresentation.of_finiteType.mp (inferInstance : Algebra.FiniteType A B)
    exact isOpenMap_comap_of_hasGoingDown_of_finitePresentation

theorem exercise25 [Module.Flat A B] : IsOpenMap (comap (algebraMap A B)) :=
  (exercise24 A B).mpr inferInstance

end AtiyahMacdonald.Chapter07
