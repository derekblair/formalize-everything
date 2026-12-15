module

public import AtiyahMacdonald.Chapter04Exercises
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Data.ZMod.Basic

public section

namespace AtiyahMacdonald.Chapter04.Exercises

open IsLocalization
open scoped Classical

variable {A : Type*} [CommRing A] (P : Ideal A) [hp : P.IsPrime]

/-- 13(i) -/
theorem symbolicPrimary {n : ℕ} (hn : n ≠ 0) :
    (sat P.primeCompl (P ^ n)).IsPrimary ∧ (sat P.primeCompl (P ^ n)).radical = P := by
  let f := algebraMap A (Localization.AtPrime P)
  have hm : (P.map f).IsMaximal := IsLocalization.AtPrime.isMaximal_map _ _
  have h := maximalPower hm hn
  change ((Ideal.map f (P ^ n)).comap f).IsPrimary ∧ ((Ideal.map f (P ^ n)).comap f).radical = P
  rw [Ideal.map_pow, ← Ideal.comap_radical, h.2]
  exact ⟨Ideal.IsPrimary.comap h.1 f, under_map_of_isPrime_disjoint P.primeCompl _ hp
    (Set.disjoint_left.mpr fun _ hs hx ↦ hs hx)⟩

/-- With prime radical P, localization at P selects precisely the P-component. -/
theorem componentAtRadical {I : Ideal A} (e : I.radical = P) {t : Finset (Ideal A)}
    (h : I.IsMinimalPrimaryDecomposition t) :
    sat P.primeCompl I ∈ t ∧ (sat P.primeCompl I).radical = P := by
  have hm : P ∈ I.minimalPrimes := ⟨⟨hp, e ▸ Ideal.le_radical⟩, fun _ hj _ ↦
    e ▸ hj.1.radical_le_iff.mpr hj.2⟩
  obtain ⟨J, hj, ej⟩ := Ideal.IsMinimalPrimaryDecomposition.minimalPrimes_subset_image_radical h hm
  have eq : (t.filter fun K ↦ Disjoint (P.primeCompl : Set A) (K.radical : Set A)) = {J} := by
    ext K
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hk, hd⟩
      have le : K.radical ≤ P := fun x hx ↦ by
        by_contra hn
        exact Set.disjoint_left.mp hd hn hx
      have ek := le_antisymm le (hm.2 ⟨Ideal.isPrime_radical (h.primary hk),
        h.inf_eq.symm.trans_le ((Finset.inf_le hk).trans Ideal.le_radical)⟩ le)
      by_contra hn
      exact h.distinct hk hj hn (by simpa using ek.trans ej.symm)
    · rintro rfl
      rw [ej]
      exact ⟨hj, Set.disjoint_left.mpr fun _ hs hx ↦ hs hx⟩
  have he : J = sat P.primeCompl I := by
    simpa only [eq, Finset.inf_singleton, id_eq] using! (localDecomposition P.primeCompl h).2.inf_eq
  rw [← he]
  exact ⟨hj, ej⟩

/-- 13(ii) -/
theorem symbolicComponent {n : ℕ} (hn : n ≠ 0) {t : Finset (Ideal A)}
    (h : (P ^ n).IsMinimalPrimaryDecomposition t) :
    sat P.primeCompl (P ^ n) ∈ t ∧ (sat P.primeCompl (P ^ n)).radical = P :=
  componentAtRadical P ((P.radical_pow hn).trans hp.radical) h

/-- 13(iii) -/
theorem symbolicProduct {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {t : Finset (Ideal A)}
    (h : (sat P.primeCompl (P ^ m) * sat P.primeCompl (P ^ n)).IsMinimalPrimaryDecomposition t) :
    sat P.primeCompl (P ^ (m + n)) ∈ t ∧ (sat P.primeCompl (P ^ (m + n))).radical = P := by
  have hd := componentAtRadical P (by
    rw [Ideal.radical_mul, (symbolicPrimary P hm).2, (symbolicPrimary P hn).2, inf_idem]) h
  unfold sat at hd ⊢
  rw [Ideal.map_mul, Chapter03.extended, Chapter03.extended, ← Ideal.map_mul, ← pow_add] at hd
  exact hd

/-- The valid criterion tests the ordinary power. -/
theorem ordinaryPowerCriterion {n : ℕ} (hn : n ≠ 0) :
    sat P.primeCompl (P ^ n) = P ^ n ↔ (P ^ n).IsPrimary ∧ (P ^ n).radical = P := by
  constructor
  · intro he
    simpa only [he] using symbolicPrimary P hn
  · rintro ⟨hq, he⟩
    exact (avoidsRadical P.primeCompl hq (by
      rw [he]
      exact Set.disjoint_left.mpr fun _ hs hx ↦ hs hx)).2.2

/-- 13(iv), printed version. The square-zero summand is killed by 2,
which lies outside the prime. -/
theorem symbolicObstruction :
    ∃ (R : Type) (_ : CommRing R) (p : Ideal R) (_ : p.IsPrime),
      (sat p.primeCompl (p ^ 2)).IsPrimary ∧ (sat p.primeCompl (p ^ 2)).radical = p ∧
      sat p.primeCompl (p ^ 2) ≠ p ^ 2 := by
  let : Module ℤᵐᵒᵖ (ZMod 2) :=
    Module.compHom _ ((RingHom.id ℤ).fromOpposite (fun _ _ ↦ mul_comm _ _))
  let : IsCentralScalar ℤ (ZMod 2) := ⟨fun _ _ ↦ rfl⟩
  let R := TrivSqZeroExt ℤ (ZMod 2)
  let p : Ideal R := RingHom.ker (TrivSqZeroExt.fstHom ℤ ℤ (ZMod 2)).toRingHom
  have hp' : p.IsPrime := RingHom.ker_isPrime _
  have zero : p ^ 2 ≤ ⊥ := by
    rw [sq, Ideal.mul_le]
    intro x hx y hy
    change x.fst = 0 at hx
    change y.fst = 0 at hy
    apply (Submodule.mem_bot _).mpr
    unfold R at x y ⊢
    apply TrivSqZeroExt.ext <;> simp [hx, hy]
  have h := symbolicPrimary p (n := 2) (by decide)
  refine ⟨R, inferInstance, p, hp', h.1, h.2, fun he ↦ ?_⟩
  let x : R := TrivSqZeroExt.inr 1
  have hx : x ∈ sat p.primeCompl (p ^ 2) := by
    refine (mem_sat _).mpr ⟨TrivSqZeroExt.inl 2, ?_, ?_⟩
    · change (2 : ℤ) ≠ 0
      decide
    · have e : (TrivSqZeroExt.inl 2 : R) * x = 0 := by
        apply TrivSqZeroExt.ext <;> decide
      rw [e]
      exact Ideal.zero_mem _
  rw [he] at hx
  have eq : x = 0 := (Submodule.mem_bot _).mp (zero hx)
  exact one_ne_zero (α := ZMod 2) (congrArg TrivSqZeroExt.snd eq)

end AtiyahMacdonald.Chapter04.Exercises
