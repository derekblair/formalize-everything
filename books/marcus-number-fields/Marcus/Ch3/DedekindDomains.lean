import Mathlib

/-!
# Marcus, *Number Fields*, Chapter 3 — Dedekind domains

Theorem 14 (number rings are Dedekind domains), Theorem 15 with its two lemmas and three
corollaries (invertibility of nonzero ideals, "to contain is to divide", cancellation, coprime
ideals), Theorem 18 (a Dedekind domain is a UFD iff it is a PID) and Exercise 3.29 (a Dedekind
domain with finitely many primes is a PID).

Statements are paraphrased; no proofs or exposition from the book are reproduced.
-/

open NumberField
open scoped nonZeroDivisors

namespace Marcus

/-- **`T14`** — Marcus, Theorem 14 (p. 39).
The ring of integers `𝓞 K` of a number field `K` (Marcus's number ring `K ∩ 𝔸`) is a Dedekind
domain. -/
theorem T14 (K : Type*) [Field K] [NumberField K] : IsDedekindDomain (𝓞 K) :=
  inferInstance

/-- **`T15`** — Marcus, Theorem 15 (p. 40).
For a nonzero ideal `I` of a Dedekind domain `R` with fraction field `K`: some nonzero ideal `J`
makes `I * J` principal; `I * I⁻¹ = R` as fractional ideals of `K`; and for every ideal `J`,
`J ⊆ I` iff `I ∣ J` ("to contain is to divide"). -/
theorem T15 {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] {I : Ideal R} (hI : I ≠ ⊥) :
    (∃ J : Ideal R, J ≠ ⊥ ∧ (I * J).IsPrincipal) ∧
      (I : FractionalIdeal R⁰ K) * (I : FractionalIdeal R⁰ K)⁻¹ = 1 ∧
      ∀ J : Ideal R, J ≤ I ↔ I ∣ J := by
  refine ⟨?_, FractionalIdeal.coe_ideal_mul_inv I hI, fun J => Ideal.dvd_iff_le.symm⟩
  obtain ⟨α, hαI, hα0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I).mpr hαI)
  refine ⟨J, ?_, ⟨α, hJ.symm⟩⟩
  rintro rfl
  rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hJ
  exact hα0 hJ

/-- **`T15.L1`** — Marcus, Theorem 15, Lemma 1 (p. 40).
In a Noetherian integral domain every nonzero ideal `A` contains a product `P₁ ⋯ P_r` of nonzero
prime ideals (listed with repetitions; `r = 0`, the empty product `R`, occurs only when
`A = R`). -/
theorem T15.L1 {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] {A : Ideal R}
    (hA : A ≠ ⊥) :
    ∃ l : List (Ideal R), (∀ P ∈ l, P.IsPrime ∧ P ≠ ⊥) ∧ l.prod ≤ A := by
  by_cases hF : IsField R
  · -- In a field the nonzero ideal `A` is the whole ring: take the empty product.
    obtain ⟨a, haA, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA
    obtain ⟨b, hab⟩ := hF.mul_inv_cancel ha0
    have hAtop : A = ⊤ := Ideal.eq_top_of_isUnit_mem A haA (IsUnit.of_mul_eq_one b hab)
    exact ⟨[], by simp, by simp [hAtop]⟩
  · obtain ⟨Z, hZle, hZne⟩ :=
      PrimeSpectrum.exists_primeSpectrum_prod_le_and_ne_bot_of_domain hF hA
    refine ⟨(Z.map PrimeSpectrum.asIdeal).toList, fun P hP => ⟨?_, ?_⟩, ?_⟩
    · rw [Multiset.mem_toList, Multiset.mem_map] at hP
      obtain ⟨Q, -, rfl⟩ := hP
      exact Q.isPrime
    · rintro rfl
      rw [Multiset.mem_toList] at hP
      exact hZne (Multiset.prod_eq_zero hP)
    · rwa [Multiset.prod_toList]

/-- **`T15.L2`** — Marcus, Theorem 15, Lemma 2 (p. 41).
For a proper nonzero ideal `P` (in particular a nonzero prime ideal) of a Dedekind domain `R` with
fraction field `K`, there is `γ ∈ K` outside `R` with `γ P ⊆ R`. -/
theorem T15.L2 {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] {P : Ideal R} (hP0 : P ≠ ⊥) (hP1 : P ≠ ⊤) :
    ∃ γ : K, γ ∉ Set.range (algebraMap R K) ∧
      ∀ x ∈ P, γ * algebraMap R K x ∈ Set.range (algebraMap R K) := by
  obtain ⟨γ, hγinv, hγ1⟩ := FractionalIdeal.exists_notMem_one_of_ne_bot (K := K) hP0 hP1
  have hP' : (P : FractionalIdeal R⁰ K) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr hP0
  refine ⟨γ, fun h => hγ1 (FractionalIdeal.mem_one_iff _ |>.mpr h), fun x hx => ?_⟩
  exact (FractionalIdeal.mem_one_iff _).mp <| (FractionalIdeal.mem_inv_iff hP').mp hγinv _
    ((FractionalIdeal.mem_coeIdeal _).mpr ⟨x, hx, rfl⟩)

/-- **`T15.C1`** — Marcus, Theorem 15, Corollary 1 (p. 42).
Cancellation: in a Dedekind domain, if `A ≠ 0` and `A B = A C` then `B = C`. -/
theorem T15.C1 {R : Type*} [CommRing R] [IsDedekindDomain R] {A B C : Ideal R} (hA : A ≠ ⊥)
    (h : A * B = A * C) : B = C :=
  mul_left_cancel₀ hA h

/-- **`T15.C2`** — Marcus, Theorem 15, Corollary 2 (p. 42).
If `I ≠ 0` divides `J` in a Dedekind domain, there is exactly one ideal `A` with `I A = J`. -/
theorem T15.C2 {R : Type*} [CommRing R] [IsDedekindDomain R] {I J : Ideal R} (hI : I ≠ ⊥)
    (h : I ∣ J) : ∃! A : Ideal R, I * A = J := by
  obtain ⟨A, rfl⟩ := h
  exact ⟨A, rfl, fun B hB => mul_left_cancel₀ hI hB⟩

/-- **`T15.C3`** — Marcus, Theorem 15, Corollary 3 (p. 43).
Ideals `I, J` of a Dedekind domain satisfy `I + J = R` iff no prime (maximal) ideal divides both,
and then `I ∩ J = I J`. -/
theorem T15.C3 {R : Type*} [CommRing R] [IsDedekindDomain R] (I J : Ideal R) :
    (I ⊔ J = ⊤ ↔ ∀ P : Ideal R, P.IsMaximal → ¬(P ∣ I ∧ P ∣ J)) ∧
      (I ⊔ J = ⊤ → I ⊓ J = I * J) := by
  refine ⟨⟨fun h P hP hPIJ => ?_, fun h => ?_⟩, fun h => ?_⟩
  · refine hP.ne_top (eq_top_iff.mpr ?_)
    rw [← h]
    exact sup_le (Ideal.le_of_dvd hPIJ.1) (Ideal.le_of_dvd hPIJ.2)
  · by_contra hne
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
    exact h P hP ⟨Ideal.dvd_iff_le.mpr (le_sup_left.trans hle),
      Ideal.dvd_iff_le.mpr (le_sup_right.trans hle)⟩
  · exact (Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.mpr h)).symm

/-- **`T18`** — Marcus, Theorem 18 (p. 44).
A Dedekind domain is a unique factorization domain iff it is a principal ideal domain. -/
theorem T18 {R : Type*} [CommRing R] [IsDedekindDomain R] :
    UniqueFactorizationMonoid R ↔ IsPrincipalIdealRing R :=
  ⟨fun _ => IsPrincipalIdealRing.of_isDedekindDomain_of_uniqueFactorizationMonoid R,
    fun _ => inferInstance⟩

/-- **`X21`** — Marcus, Ex. 3.29 (p. 61), "semilocal PID theorem".
A Dedekind domain with only finitely many nonzero prime ideals is a principal ideal domain. -/
theorem X21 {R : Type*} [CommRing R] [IsDedekindDomain R]
    (h : {P : Ideal R | P.IsPrime ∧ P ≠ ⊥}.Finite) : IsPrincipalIdealRing R := by
  refine IsPrincipalIdealRing.of_finite_primes ((h.insert ⊥).subset fun P hP => ?_)
  by_cases hP0 : P = ⊥
  · exact Or.inl hP0
  · exact Or.inr ⟨hP, hP0⟩

end Marcus
