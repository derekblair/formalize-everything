import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Ideal classes of `ℤ[ω_p]` and regular primes (Marcus, Chapter 1, Definition [1.D2])

Marcus calls two nonzero ideals `A`, `B` of `R = ℤ[ω]` *equivalent* when `αA = βB` for some
nonzero `α, β ∈ R`, calls the classes of this relation *ideal classes*, writes `h` for their
number, and calls an odd prime `p` *regular* when `p ∤ h` for `R = ℤ[ω_p]`.

This file defines these notions literally, in `Marcus.C1.D2`:

* `IdealEquiv A B` : `αA = βB` for some nonzero `α, β`, where `αA` is the ideal `(α) * A`
  (`C1.D2.coe_span_singleton_mul` shows it is the set `{α a | a ∈ A}`);
* `idealSetoid`, `IdealClasses R` : the relation on nonzero ideals and its classes;
* `numClasses R` : the number `h` of ideal classes;
* `IsRegularPrime p` : `p` is an odd prime with `p ∤ numClasses (𝓞 ℚ(ζ_p))`.

The ring `ℤ[ω_p]` is represented by `𝓞 (CyclotomicField p ℚ)`; `C1.D2.adjoin_eq_top` records
that it is generated over `ℤ` by any primitive `p`-th root of unity, so it is Marcus's ring.

The correspondence theorems identify the notions with Mathlib's: `C1.D2` (two nonzero ideals are
equivalent iff they have the same class in `ClassGroup R`), `C1.D2.classesEquiv` and
`C1.D2.numClasses_eq` (the ideal classes are the class group, and `h` is
`NumberField.classNumber`), `C1.D2.finite` (`h` is finite), `C1.D2.isRegularPrime_iff`
(regularity is `p ∤ classNumber ℚ(ζ_p)`) and `C1.D2.isRegularPrime_iff_principal` (the
equivalent form: `A ^ p` principal implies `A` principal, for every ideal `A`).
-/

open NumberField
open scoped nonZeroDivisors

namespace Marcus

namespace C1.D2

section General

variable {R : Type*} [CommRing R]

/-- **`C1.D2`** — Marcus, Definition [1.D2] (pp. 4, 6).
Marcus's equivalence of ideals: `A ∼ B` iff `αA = βB` for some nonzero `α, β ∈ R`, where `αA` is
the ideal `(α) * A`, i.e. the set `{α a | a ∈ A}` (`C1.D2.coe_span_singleton_mul`). -/
def IdealEquiv (A B : Ideal R) : Prop :=
  ∃ α β : R, α ≠ 0 ∧ β ≠ 0 ∧ Ideal.span {α} * A = Ideal.span {β} * B

variable [IsDomain R]

/-- **`C1.D2`** — Marcus, Definition [1.D2] (pp. 4, 6).
Marcus's relation `∼` on the nonzero ideals of a domain; it is an equivalence relation. -/
def idealSetoid : Setoid {A : Ideal R // A ≠ ⊥} where
  r A B := IdealEquiv A.1 B.1
  iseqv :=
    { refl := fun _ ↦ ⟨1, 1, one_ne_zero, one_ne_zero, rfl⟩
      symm := fun ⟨α, β, hα, hβ, h⟩ ↦ ⟨β, α, hβ, hα, h.symm⟩
      trans := fun ⟨α, β, hα, hβ, h⟩ ⟨γ, δ, hγ, hδ, h'⟩ ↦
        ⟨γ * α, β * δ, mul_ne_zero hγ hα, mul_ne_zero hβ hδ, by
          rw [← Ideal.span_singleton_mul_span_singleton,
            ← Ideal.span_singleton_mul_span_singleton, mul_assoc, h, mul_left_comm, h',
            mul_assoc]⟩ }

variable (R) in
/-- **`C1.D2`** — Marcus, Definition [1.D2] (pp. 4, 6).
Marcus's ideal classes: the equivalence classes of nonzero ideals under `∼`. -/
def IdealClasses : Type _ := Quotient (idealSetoid (R := R))

variable (R) in
/-- **`C1.D2`** — Marcus, Definition [1.D2] (pp. 4, 6).
Marcus's `h`: the number of ideal classes (a natural number; finite by `C1.D2.finite`). -/
noncomputable def numClasses : ℕ := Nat.card (IdealClasses R)

end General

/-- **`C1.D2`** — Marcus, Definition [1.D2] (pp. 4, 6).
Regular primes: `p` is an odd prime that does not divide the number `h` of ideal classes of
`ℤ[ω_p]`, represented by the ring of integers of `CyclotomicField p ℚ`. -/
def IsRegularPrime (p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ numClasses (𝓞 (CyclotomicField p ℚ))

end C1.D2

/-- **`C1.D2`** — Marcus, Definition [1.D2] (pp. 4, 6).
In a Dedekind domain (in particular `ℤ[ω] = 𝓞 ℚ(ω)`), two nonzero ideals are equivalent
(`αA = βB` for some nonzero `α, β`) exactly when they have the same class in Mathlib's ideal
class group `ClassGroup R`. -/
theorem C1.D2 {R : Type*} [CommRing R] [IsDedekindDomain R] {A B : Ideal R}
    (hA : A ≠ ⊥) (hB : B ≠ ⊥) :
    C1.D2.IdealEquiv A B ↔
      ClassGroup.mk0 ⟨A, mem_nonZeroDivisors_of_ne_zero hA⟩ =
        ClassGroup.mk0 ⟨B, mem_nonZeroDivisors_of_ne_zero hB⟩ := by
  rw [ClassGroup.mk0_eq_mk0_iff]
  constructor
  · rintro ⟨α, β, hα, hβ, h⟩
    exact ⟨α, β, hα, hβ, h⟩
  · rintro ⟨α, β, hα, hβ, h⟩
    exact ⟨α, β, hα, hβ, h⟩

namespace C1.D2

/-- **`C1.D2`** — Marcus, Definition [1.D2] (pp. 4, 6).
The ideal `(α) * A` used in `IdealEquiv` is the set `{α a | a ∈ A}`. -/
theorem coe_span_singleton_mul {R : Type*} [CommRing R] (α : R) (A : Ideal R) :
    ((Ideal.span {α} * A : Ideal R) : Set R) = (α * ·) '' (A : Set R) := by
  ext x
  simp [Ideal.mem_span_singleton_mul]

variable (R : Type*) [CommRing R] [IsDedekindDomain R]

/-- **`C1.D2`** — Marcus, Definition [1.D2] (pp. 4, 6).
Marcus's ideal classes of a Dedekind domain are the elements of Mathlib's ideal class group: the
class of a nonzero ideal `A` goes to `ClassGroup.mk0 A`. -/
noncomputable def classesEquiv : IdealClasses R ≃ ClassGroup R :=
  Equiv.ofBijective
    (Quotient.lift (s := idealSetoid (R := R))
      (fun A ↦ ClassGroup.mk0 ⟨A.1, mem_nonZeroDivisors_of_ne_zero A.2⟩)
      (fun A B h ↦ (C1.D2 A.2 B.2).1 h))
    ⟨by
      intro x y hxy
      induction x using Quotient.inductionOn with | h A => ?_
      induction y using Quotient.inductionOn with | h B => ?_
      exact Quotient.sound ((C1.D2 A.2 B.2).2 hxy),
    by
      intro g
      obtain ⟨⟨I, hI⟩, rfl⟩ := ClassGroup.mk0_surjective g
      exact ⟨Quotient.mk (idealSetoid (R := R)) ⟨I, mem_nonZeroDivisors_iff_ne_zero.mp hI⟩,
        rfl⟩⟩

/-- **`C1.D2`** — Marcus, Definition [1.D2] (pp. 4, 6).
`classesEquiv` sends the class of a nonzero ideal `A` to `ClassGroup.mk0 A`. -/
theorem classesEquiv_mk (A : {A : Ideal R // A ≠ ⊥}) :
    classesEquiv R (Quotient.mk (idealSetoid (R := R)) A) =
      ClassGroup.mk0 ⟨A.1, mem_nonZeroDivisors_of_ne_zero A.2⟩ := rfl

/-- **`C1.D2`** — Marcus, Definition [1.D2] (pp. 4, 6).
The set of ideal classes of a number ring `𝓞 K` (for example `ℤ[ω]`) is finite. -/
theorem finite (K : Type*) [Field K] [NumberField K] : Finite (IdealClasses (𝓞 K)) :=
  Finite.of_equiv _ (classesEquiv (𝓞 K)).symm

/-- **`C1.D2`** — Marcus, Definition [1.D2] (pp. 4, 6).
Marcus's `h` for `𝓞 K` is Mathlib's class number `NumberField.classNumber K`. -/
theorem numClasses_eq (K : Type*) [Field K] [NumberField K] :
    numClasses (𝓞 K) = classNumber K := by
  rw [numClasses, Nat.card_congr (classesEquiv (𝓞 K)), Nat.card_eq_fintype_card, classNumber]

/-- **`C1.D2`** — Marcus, Definition [1.D2] (pp. 4, 6).
`p` is a regular prime iff it is an odd prime not dividing the class number of `ℚ(ζ_p)`. -/
theorem isRegularPrime_iff (p : ℕ) :
    IsRegularPrime p ↔ p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ classNumber (CyclotomicField p ℚ) := by
  rw [IsRegularPrime, numClasses_eq]

/-- For a prime `p`, `p ∤ classNumber K` iff every ideal of `𝓞 K` whose `p`-th power is
principal is itself principal. -/
private theorem not_dvd_classNumber_iff {K : Type*} [Field K] [NumberField K] {p : ℕ}
    (hp : p.Prime) :
    ¬ p ∣ classNumber K ↔ ∀ A : Ideal (𝓞 K), (A ^ p).IsPrincipal → A.IsPrincipal := by
  constructor
  · intro hndvd A hA
    exact Ideal.IsPrincipal.of_isPrincipal_pow_of_coprime
      ((Nat.Prime.coprime_iff_not_dvd hp).2 hndvd) hA
  · intro hall hdvd
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card p hdvd
    obtain ⟨⟨A, hA⟩, rfl⟩ := ClassGroup.mk0_surjective g
    have hpow : ClassGroup.mk0 (⟨A, hA⟩ ^ p : (Ideal (𝓞 K))⁰) = 1 := by
      rw [map_pow, ← hg, pow_orderOf_eq_one]
    have hApow : (A ^ p).IsPrincipal := by
      have h := (ClassGroup.mk0_eq_one_iff (pow_mem hA p)).1
      exact h (by simpa using hpow)
    have hne : ClassGroup.mk0 (⟨A, hA⟩ : (Ideal (𝓞 K))⁰) ≠ 1 := by
      intro h1
      rw [h1, orderOf_one] at hg
      exact hp.one_lt.ne hg
    exact hne ((ClassGroup.mk0_eq_one_iff hA).2 (hall A hApow))

/-- **`C1.D2`** — Marcus, Definition [1.D2] (pp. 4, 6).
The equivalent form of regularity: `p` is regular iff `p` is an odd prime such that, for every
ideal `A` of `ℤ[ω_p]`, if `A ^ p` is principal then `A` is principal. -/
theorem isRegularPrime_iff_principal (p : ℕ) :
    IsRegularPrime p ↔ p.Prime ∧ p ≠ 2 ∧
      ∀ A : Ideal (𝓞 (CyclotomicField p ℚ)), (A ^ p).IsPrincipal → A.IsPrincipal := by
  rw [isRegularPrime_iff]
  constructor
  · rintro ⟨hp, hp2, h⟩
    exact ⟨hp, hp2, (not_dvd_classNumber_iff hp).1 h⟩
  · rintro ⟨hp, hp2, h⟩
    exact ⟨hp, hp2, (not_dvd_classNumber_iff hp).2 h⟩

/-- **`C1.D2`** — Marcus, Definition [1.D2] (pp. 4, 6).
The representation of `ℤ[ω_p]`: the ring of integers of `CyclotomicField p ℚ` is generated over
`ℤ` by any primitive `p`-th root of unity. -/
theorem adjoin_eq_top (p : ℕ) [NeZero p] {ζ : CyclotomicField p ℚ}
    (hζ : IsPrimitiveRoot ζ p) : Algebra.adjoin ℤ {hζ.toInteger} = ⊤ :=
  haveI : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.instIsCyclotomicExtensionSingletonNatSetOfCharZero p ℚ
  IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hζ

/-- **`C1.D2`** — Marcus, Definition [1.D2] (pp. 4, 6).
Example (the hypothesis is satisfiable): `3` is a regular prime, since `ℤ[ω_3]` is a principal
ideal domain. -/
theorem isRegularPrime_three : IsRegularPrime 3 := by
  have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.instIsCyclotomicExtensionSingletonNatSetOfCharZero 3 ℚ
  have := IsCyclotomicExtension.Rat.three_pid (CyclotomicField 3 ℚ)
  rw [isRegularPrime_iff, classNumber_eq_one_iff.2 this]
  exact ⟨Nat.prime_three, by norm_num, by norm_num⟩

/-- **`C1.D2`** — Marcus, Definition [1.D2] (pp. 4, 6).
Example (the hypothesis of Case I with `p ≥ 5` is satisfiable): `5` is a regular prime, since
`ℤ[ω_5]` is a principal ideal domain. -/
theorem isRegularPrime_five : IsRegularPrime 5 := by
  have : IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) :=
    CyclotomicField.instIsCyclotomicExtensionSingletonNatSetOfCharZero 5 ℚ
  have := IsCyclotomicExtension.Rat.five_pid (CyclotomicField 5 ℚ)
  rw [isRegularPrime_iff, classNumber_eq_one_iff.2 this]
  exact ⟨Nat.prime_five, by norm_num, by norm_num⟩

end C1.D2

end Marcus
