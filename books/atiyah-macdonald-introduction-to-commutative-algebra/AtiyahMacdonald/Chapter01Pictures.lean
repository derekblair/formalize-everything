module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.PolynomialAlgebra
public import Mathlib.RingTheory.Int.Basic

/-! # The five spectra of Exercise 16

The pictures in QUEUE.md use arrows from a point to its specializations.
For the arithmetic plane we give the topology of every fiber and an
incidence test that also works across different fibers. -/

public noncomputable section

namespace AtiyahMacdonald.Chapter01.Exercises

open PrimeSpectrum Polynomial Submodule.IsPrincipal
open scoped TensorProduct

theorem exercise16PID {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (x y : PrimeSpectrum R) :
    (x.asIdeal = ⊥ ∨ ∃ a : R, Prime a ∧ x.asIdeal = Ideal.span {a}) ∧
    (x ⤳ y ↔ x.asIdeal = ⊥ ∨ x = y) := by
  by_cases hx : x.asIdeal = ⊥
  · exact ⟨Or.inl hx, iff_of_true ((le_iff_specializes _ _).mp
      (show x.asIdeal ≤ y.asIdeal by rw [hx]; exact bot_le)) (Or.inl hx)⟩
  refine ⟨Or.inr ⟨_, prime_generator_of_isPrime _ hx, (Ideal.span_singleton_generator _).symm⟩,
    ?_⟩
  rw [← le_iff_specializes, or_iff_right hx]
  exact ⟨fun h => PrimeSpectrum.ext ((IsPrime.to_maximal_ideal hx).eq_of_le y.isPrime.ne_top h),
    le_of_eq⟩

theorem exercise16Base (p : PrimeSpectrum ℤ) (r : PrimeSpectrum ℝ) :
    (p.asIdeal = ⊥ ∨ ∃ n : ℕ, n.Prime ∧ p.asIdeal = Ideal.span {(n : ℤ)}) ∧
    r.asIdeal = ⊥ := by
  refine ⟨?_, r.asIdeal.eq_bot_or_top.resolve_right r.isPrime.ne_top⟩
  rcases (exercise16PID p p).1 with h | ⟨a, ha, h⟩
  · exact Or.inl h
  exact Or.inr ⟨a.natAbs, Int.prime_iff_natAbs_prime.mp ha,
    h.trans (Ideal.span_singleton_eq_span_singleton.mpr (Int.associated_natAbs a))⟩

theorem exercise16Lines (z : PrimeSpectrum ℂ[X]) (r : PrimeSpectrum ℝ[X]) :
    (z.asIdeal = ⊥ ∨ ∃ f : ℂ[X], Irreducible f ∧ f.degree = 1 ∧ z.asIdeal = Ideal.span {f}) ∧
    (r.asIdeal = ⊥ ∨ ∃ f : ℝ[X], Irreducible f ∧ (f.natDegree = 1 ∨ f.natDegree = 2) ∧
      r.asIdeal = Ideal.span {f}) := by
  constructor
  · rcases (exercise16PID z z).1 with h | ⟨a, ha, h⟩
    · exact Or.inl h
    exact Or.inr ⟨a, ha.irreducible, IsAlgClosed.degree_eq_one_of_irreducible ℂ ha.irreducible, h⟩
  · rcases (exercise16PID r r).1 with h | ⟨a, ha, h⟩
    · exact Or.inl h
    have := ha.irreducible.natDegree_le_two
    have := ha.irreducible.natDegree_pos
    exact Or.inr ⟨a, ha.irreducible, by omega, h⟩

variable {R : Type*} [CommRing R]

def polynomialFiber (p : PrimeSpectrum R) :
    PrimeSpectrum (p.asIdeal.ResidueField[X]) ≃ₜ
      ↥(comap (algebraMap R R[X]) ⁻¹' {p}) :=
  (homeomorphOfRingEquiv (polyEquivTensor R p.asIdeal.ResidueField).toRingEquiv).trans
    (preimageHomeomorphFiber R R[X] p).symm

theorem polynomialFiber_mem (p : PrimeSpectrum R)
    (x : PrimeSpectrum (p.asIdeal.ResidueField[X])) (f : R[X]) :
    f ∈ (polynomialFiber p x).val.asIdeal ↔
      generator x.asIdeal ∣ f.map (algebraMap R p.asIdeal.ResidueField) := by
  rw [← mem_iff_generator_dvd]
  change (polyEquivTensor R p.asIdeal.ResidueField).symm (1 ⊗ₜ[R] f) ∈ x.asIdeal ↔ _
  rw [polyEquivTensor_symm_apply_tmul_eq_smul, one_smul]

theorem exercise16Plane (p q : PrimeSpectrum ℤ)
    (x : PrimeSpectrum (p.asIdeal.ResidueField[X]))
    (y : PrimeSpectrum (q.asIdeal.ResidueField[X])) :
    (polynomialFiber p x).val ⤳ (polynomialFiber q y).val ↔
      ∀ f : ℤ[X], generator x.asIdeal ∣ f.map (algebraMap ℤ p.asIdeal.ResidueField) →
        generator y.asIdeal ∣ f.map (algebraMap ℤ q.asIdeal.ResidueField) := by
  rw [← le_iff_specializes]
  simp only [← polynomialFiber_mem]
  rfl

end AtiyahMacdonald.Chapter01.Exercises
