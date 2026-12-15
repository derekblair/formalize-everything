module

public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Ideal.Quotient.Operations

public section

namespace AtiyahMacdonald.Chapter10

open IsLocalRing

variable {A : Type*} [CommRing A]

/-- 11.4(i). Even stability is unnecessary for finiteness. -/
theorem filtrationLength [IsNoetherianRing A] [IsLocalRing A]
    {M : Type*} [AddCommGroup M] [Module A M] [Module.Finite A M]
    {q : Ideal A} (hq : q.radical = maximalIdeal A)
    (F : q.Filtration M) (hF : F.N 0 = ⊤) (n : ℕ) :
    IsFiniteLength A (M ⧸ F.N n) := by
  by_cases hn : n = 0
  · subst n
    rw [hF]
    exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  have h : q ^ n • (⊤ : Submodule A M) ≤ F.N n := by simpa [hF] using F.pow_smul_le n 0
  let N := q ^ n • (⊤ : Submodule A M)
  have art : IsArtinianRing (A ⧸ q ^ n) := by
    apply quotient_artinian_of_mem_minimalPrimes_of_isLocalRing
    rw [← Ideal.radical_minimalPrimes, q.radical_pow hn, hq,
      Ideal.minimalPrimes_eq_subsingleton_self]
    exact Set.mem_singleton _
  have : Module.Finite (A ⧸ q ^ n) (M ⧸ N) := Module.Finite.of_restrictScalars_finite A _ _
  have : IsArtinian A (M ⧸ N) :=
    isArtinian_of_surjective_algebraMap (R := A ⧸ q ^ n) Ideal.Quotient.mk_surjective
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨inferInstance, isArtinian_of_surjective _ (Submodule.factor h) (Submodule.factor_surjective h)⟩

/-- A realization of the homogeneous classes in the associated graded ring.
Only their kernels, product and unit enter the domain argument. -/
structure InitialForms (I : Ideal A) (G : Type*) [CommRing G] where
  form : ∀ n : ℕ, ↥(I ^ n) → G
  zero_iff : ∀ n x, form n x = 0 ↔ x.val ∈ I ^ (n + 1)
  one : form 0 ⟨1, by simp⟩ = 1
  mul : ∀ i j x y, form i x * form j y =
    form (i + j) ⟨x.val * y.val, by rw [pow_add]; exact Ideal.mul_mem_mul x.property y.property⟩

private theorem firstNonzero {I : Ideal A} (sep : (⨅ n : ℕ, I ^ n) = ⊥)
    {x : A} (hx : x ≠ 0) : ∃ n : ℕ, x ∈ I ^ n ∧ x ∉ I ^ (n + 1) := by
  by_contra! h
  apply hx
  rw [← Ideal.mem_bot, ← sep, Ideal.mem_iInf]
  intro n
  induction n with
  | zero => simp
  | succ n ih => exact h n ih

/-- 11.23. Multiply the first nonvanishing homogeneous classes. -/
theorem domainOfGraded {I : Ideal A} (sep : (⨅ n : ℕ, I ^ n) = ⊥)
    {G : Type*} [CommRing G] [IsDomain G] (g : InitialForms I G) : IsDomain A := by
  have : Nontrivial A := ⟨1, 0, fun e => one_ne_zero
    (g.one.symm.trans ((g.zero_iff _ _).mpr (by simp [e])))⟩
  have : NoZeroDivisors A := by
    constructor
    intro x y he
    by_contra! h
    obtain ⟨i, hi, hi'⟩ := firstNonzero sep h.1
    obtain ⟨j, hj, hj'⟩ := firstNonzero sep h.2
    apply mul_ne_zero (mt (g.zero_iff i ⟨x, hi⟩).mp hi') (mt (g.zero_iff j ⟨y, hj⟩).mp hj')
    rw [g.mul, g.zero_iff]
    simp [he]
  exact NoZeroDivisors.to_isDomain A

end AtiyahMacdonald.Chapter10
