module

public import AtiyahMacdonald.Chapter02Absolute
public import AtiyahMacdonald.Chapter01Spectral
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.Topology.Connected.Separation

/-! # Absolute flatness and zero-dimensional spectra (Exercises 10–11) -/

public section

namespace AtiyahMacdonald.Chapter03

open Chapter02.Exercises PrimeSpectrum

variable {R : Type*} [CommRing R]

theorem exercise10Localization (h : AbsolutelyFlat R) (S : Submonoid R)
    (B : Type*) [CommRing B] [Algebra R B] [IsLocalization S B] : AbsolutelyFlat B := by
  apply absoluteCriterion.mpr
  intro z
  obtain ⟨⟨x, s⟩, he⟩ := IsLocalization.surj S z
  obtain ⟨a, ha⟩ := absoluteCriterion.mp h x
  let f := algebraMap R B
  change z * f s = f x at he
  refine ⟨f s * f a, ?_⟩
  apply (IsLocalization.map_units B s).mul_left_inj.mp
  calc
    z * f s = f x := he
    _ = f x * f x * f a := by simpa only [map_mul] using congrArg f ha
    _ = _ := by rw [← he]; ring

theorem exercise10 (R : Type*) [CommRing R] :
    AbsolutelyFlat R ↔ ∀ (P : Ideal R) (_ : P.IsMaximal), IsField (Localization.AtPrime P) := by
  constructor
  · intro h P hm
    exact exercise28Local (exercise10Localization h P.primeCompl _)
  · intro h
    apply absoluteCriterion.mpr
    intro x
    apply Ideal.mem_span_singleton.mp
    apply Ideal.mem_of_localization_maximal
    intro P hp
    rw [Ideal.map_span, Set.image_singleton, map_mul, Ideal.mem_span_singleton]
    let y := algebraMap R (Localization.AtPrime P) x
    change y * y ∣ y
    by_cases hy : y = 0
    · simp [hy]
    obtain ⟨a, ha⟩ := (h P hp).mul_inv_cancel hy
    exact ⟨a, by rw [mul_assoc, ha, mul_one]⟩

theorem t1OfPrimes (R : Type*) [CommRing R] :
    (∀ P : Ideal R, P.IsPrime → P.IsMaximal) ↔ T1Space (PrimeSpectrum R) :=
  ⟨fun h => ⟨fun p => (isClosed_singleton_iff_isMaximal p).mpr (h _ p.isPrime)⟩,
    fun _ P hp => (isClosed_singleton_iff_isMaximal ⟨P, hp⟩).mp isClosed_singleton⟩

theorem t2OfAbsolute (h : AbsolutelyFlat R) : T2Space (PrimeSpectrum R) := by
  have cl (x : R) : IsClopen (basicOpen x : Set (PrimeSpectrum R)) := by
    obtain ⟨a, ha⟩ := absoluteCriterion.mp h x
    have he : IsIdempotentElem (x * a) := by
      rw [IsIdempotentElem, mul_mul_mul_comm, ← mul_assoc, ← ha]
    apply PrimeSpectrum.isClopen_iff.mpr
    refine ⟨x * a, he, ?_⟩
    have hb := congrArg basicOpen ha
    rw [basicOpen_mul, basicOpen_mul, inf_idem] at hb
    rw [basicOpen_mul, ← hb]
  have : ZeroDimensionalSpace (PrimeSpectrum R) := by
    apply zeroDimensionalSpace_iff_isTopologicalBasis_isClopen.mpr
    refine TopologicalSpace.IsTopologicalBasis.of_isOpen_of_subset
      (fun s hs => (show IsClopen s from hs).isOpen) isTopologicalBasis_basic_opens ?_
    rintro _ ⟨x, rfl⟩
    exact cl x
  infer_instance

theorem exercise11 (R : Type*) [CommRing R] :
    List.TFAE [AbsolutelyFlat (R ⧸ nilradical R), ∀ P : Ideal R, P.IsPrime → P.IsMaximal,
      T1Space (PrimeSpectrum R), T2Space (PrimeSpectrum R),
      CompactSpace (PrimeSpectrum R) ∧ TotallyDisconnectedSpace (PrimeSpectrum R) ∧
        T2Space (PrimeSpectrum R)] := by
  let e := (Chapter01.Exercises.exercise21 (RingHom.id R) (RingHom.id R)).2.2.2.2.2.1.homeomorph
  tfae_have 1 → 4 := fun h => by
    have := t2OfAbsolute h
    exact e.t2Space
  tfae_have 4 → 5 := fun _ => ⟨inferInstance, inferInstance, inferInstance⟩
  tfae_have 5 → 3 := fun h => by
    have := h.2.2
    infer_instance
  tfae_have 2 ↔ 3 := t1OfPrimes R
  tfae_have 3 → 1 := by
    intro h
    let A := R ⧸ nilradical R
    have : IsReduced A := (Chapter01.nilpotents R).2
    have : Ring.KrullDimLE 0 A := Ring.KrullDimLE.mk₀ ((t1OfPrimes A).mpr e.symm.t1Space)
    apply (exercise10 A).mpr
    intro P hp
    have hmin : P ∈ minimalPrimes A := by
      rw [Ring.KrullDimLE.minimalPrimes_eq_setOfPred_isPrime]
      exact hp.isPrime
    have := Ring.KrullDimLE.of_isLocalization P hmin (Localization.AtPrime P)
    exact Ring.KrullDimLE.isField_of_isReduced
  tfae_finish

end AtiyahMacdonald.Chapter03
