module

public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.PrincipalIdealDomain

public section

namespace AtiyahMacdonald.Chapter07

variable {A B : Type*} [CommRing A] [CommRing B] [IsNoetherianRing A]

/-- 7.1. Surjective images. -/
theorem image (f : A →+* B) (hf : Function.Surjective f) : IsNoetherianRing B :=
  isNoetherianRing_of_surjective A B f hf

/-- 7.2. Module-finite extensions of a Noetherian subring. -/
theorem extension [Algebra A B] (_ : Function.Injective (algebraMap A B))
    [Module.Finite A B] : IsNoetherianRing B :=
  IsNoetherianRing.of_finite A B

/-- 7.3. Arbitrary multiplicative sets, including those containing zero. -/
theorem localization (S : Submonoid A) : IsNoetherianRing (Localization S) :=
  inferInstance

/-- 7.4. Localization at a prime. -/
theorem atPrime (p : Ideal A) [p.IsPrime] : IsNoetherianRing (Localization.AtPrime p) :=
  localization p.primeCompl

variable (A) in
/-- 7.5. Hilbert basis theorem. -/
theorem polynomial : IsNoetherianRing (Polynomial A) := inferInstance

variable (A) in
/-- 7.6. Finitely many indeterminates. -/
theorem polynomials (n : ℕ) : IsNoetherianRing (MvPolynomial (Fin n) A) := inferInstance

variable (A B) in
/-- 7.7. Finite type algebras. -/
theorem finiteType [Algebra A B] [Algebra.FiniteType A B] : IsNoetherianRing B :=
  Algebra.FiniteType.isNoetherianRing A B

/-- 7.7, over the integers and over a field. -/
theorem finiteTypeRing [Algebra.FiniteType ℤ B] : IsNoetherianRing B := finiteType ℤ B

theorem finiteTypeOverField (k : Type*) [Field k] [Algebra k B] [Algebra.FiniteType k B] :
    IsNoetherianRing B := finiteType k B

end AtiyahMacdonald.Chapter07
