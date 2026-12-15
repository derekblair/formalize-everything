module

public import AtiyahMacdonald.Chapter04Localization
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.Flat.EquationalCriterion

public section

namespace AtiyahMacdonald.Chapter04.Exercises

open Submodule IsLocalization
open scoped Classical

universe u
variable {A : Type u} [CommRing A] {I P : Ideal A} {t : Finset (Ideal A)}

/-- 1 -/
theorem exercise01 (h : I.IsMinimalPrimaryDecomposition t) :
    (irreducibleComponents (PrimeSpectrum (A ⧸ I))).Finite := by
  have hf : I.minimalPrimes.Finite := (t.finite_toSet.image Ideal.radical).subset
    (Ideal.IsMinimalPrimaryDecomposition.minimalPrimes_subset_image_radical h)
  rw [Ideal.minimalPrimes_eq_comap] at hf
  have hq := hf.of_finite_image
    (Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective).injOn
  let := hq.to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_equiv _
    (_root_.minimalPrimes.equivIrreducibleComponents (A ⧸ I)).toEquiv)

/-- 2. No decomposition is needed with the radical-colon definition. -/
theorem exercise02 (h : I.radical = I) (hp : P ∈ I.associatedPrimes) :
    P ∈ I.minimalPrimes := by
  obtain ⟨hp, x, rfl⟩ := hp
  have hx : x ∉ (I.colon {x}).radical := by
    rintro ⟨n, hn⟩
    have hi : x ∈ I := h ▸ (show x ∈ I.radical from
      ⟨n + 1, by rw [pow_succ]; exact mem_colon_singleton.mp hn⟩)
    exact hp.ne_top (Ideal.radical_eq_top.mpr (top_unique fun a _ ↦
      mem_colon_singleton.mpr (I.mul_mem_left a hi)))
  refine ⟨⟨hp, fun _ hy ↦ Ideal.le_radical (mem_colon_singleton.mpr
    (I.mul_mem_right x hy))⟩, ?_⟩
  intro J hj hle
  exact hj.1.radical_le_iff.mpr fun _ hy ↦
    (hj.1.mem_or_mem (hj.2 (mem_colon_singleton.mp hy))).resolve_right (mt (@hle x) hx)

/-- 3. Apply flatness of the residue field to a single relation. -/
theorem exercise03 (flat : ∀ (M : Type u) [AddCommGroup M] [Module A M], Module.Flat A M)
    (h : I.IsPrimary) : I.IsMaximal := by
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal I h.ne_top
  suffices m ≤ I from le_antisymm hle this ▸ hm
  intro x hx
  by_contra hn
  let := flat (A ⧸ m)
  obtain ⟨k, a, y, e, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := fun _ : Unit ↦ x) (x := fun _ ↦ (1 : A ⧸ m)) (by
      simp [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem, hx])
  apply one_ne_zero (α := A ⧸ m)
  refine (e ()).trans ?_
  apply Finset.sum_eq_zero
  intro j _
  have hj : x * a () j = 0 := by simpa using ha j
  have hmj := hm.isPrime.radical_le_iff.mpr hle
    (((Ideal.isPrimary_iff.mp h).2 (show x * a () j ∈ I by rw [hj]; exact I.zero_mem)).resolve_left hn)
  simp [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr hmj]

/-- 14 -/
theorem exercise14 (hp : Maximal (fun J ↦ ∃ x ∉ I, J = I.colon {x}) P) :
    P ∈ I.associatedPrimes := by
  obtain ⟨⟨x, hx, rfl⟩, hmax⟩ := hp
  have prime : (I.colon {x}).IsPrime := by
    refine ⟨?_, ?_⟩
    · intro e
      have hu : (1 : A) ∈ I.colon {x} := by rw [e]; trivial
      exact hx (by simpa using mem_colon_singleton.mp hu)
    intro a b hab
    by_cases ha : a ∈ I.colon {x}
    · exact Or.inl ha
    right
    apply hmax ⟨a * x, mt mem_colon_singleton.mpr ha, rfl⟩
    · intro c hc
      rw [mem_colon_singleton, smul_eq_mul, mul_left_comm]
      exact I.mul_mem_left _ (mem_colon_singleton.mp hc)
    · rw [mem_colon_singleton, smul_eq_mul, mul_left_comm, ← mul_assoc]
      exact mem_colon_singleton.mp hab
  exact ⟨prime, x, prime.radical.symm⟩

/-- 16 -/
theorem exercise16 (h : IsLasker A A) (S : Submonoid A) :
    IsLasker (Localization S) (Localization S) := by
  intro J
  obtain ⟨u, hu⟩ := Submodule.IsLasker.exists_isMinimalPrimaryDecomposition h
    (Ideal.comap (algebraMap A (Localization S)) J)
  have hd := (localDecomposition S hu).1
  rw [Chapter03.extended] at hd
  exact ⟨_, hd.inf_eq, hd.primary⟩

/-- 22 -/
theorem exercise22 {M : Type*} [AddCommGroup M] [Module A M] {N : Submodule A M}
    {u : Finset (Submodule A M)} (h : N.IsMinimalPrimaryDecomposition u) :
    (fun J : Submodule A M ↦ (J.colon Set.univ).radical) '' u = N.associatedPrimes ∧
    N.associatedPrimes = (⊥ : Submodule A (M ⧸ N)).associatedPrimes := by
  refine ⟨h.image_radical_eq_associated_primes, ?_⟩
  have e (x : M) : (⊥ : Submodule A (M ⧸ N)).colon {Submodule.Quotient.mk x} = N.colon {x} := by
    ext a
    rw [mem_colon_singleton, mem_colon_singleton, Submodule.mem_bot,
      ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  ext J
  constructor
  · rintro ⟨hj, x, he⟩
    exact ⟨hj, Submodule.Quotient.mk x, by rwa [e]⟩
  · rintro ⟨hj, y, he⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N y
    exact ⟨hj, x, by rwa [e] at he⟩

section Saturation

variable (S T : Submonoid A)

@[expose] noncomputable def sat (J : Ideal A) : Ideal A :=
  (J.map (algebraMap A (Localization S))).comap (algebraMap A (Localization S))

theorem mem_sat {x : A} : x ∈ sat S I ↔ ∃ s ∈ S, s * x ∈ I :=
  algebraMap_mem_map_algebraMap_iff S (Localization S) I x

/-- 12(i–iv) -/
theorem exercise12 (J K : Ideal A) :
    sat S J ⊓ sat S K = sat S (J ⊓ K) ∧ sat S J.radical = (sat S J).radical ∧
    (sat S J = ⊤ ↔ ∃ s : S, s.val ∈ J) ∧ sat S (sat T J) = sat (S ⊔ T) J := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold sat
    rw [IsLocalization.map_inf S, Ideal.comap_inf]
  · unfold sat
    rw [map_radical S, Ideal.comap_radical]
  · rw [Ideal.eq_top_iff_one, mem_sat]
    simp [Subtype.exists]
  · ext x
    simp only [mem_sat, Submonoid.mem_sup]
    constructor
    · rintro ⟨s, hs, r, hr, h⟩
      exact ⟨s * r, ⟨s, hs, r, hr, rfl⟩, by rwa [mul_comm s r, mul_assoc]⟩
    · rintro ⟨_, ⟨s, hs, r, hr, rfl⟩, h⟩
      exact ⟨s, hs, r, hr, by rwa [mul_comm s r, mul_assoc] at h⟩

/-- 12, finiteness. -/
theorem finiteSaturations (h : I.IsMinimalPrimaryDecomposition t) :
    (Set.range fun U : Submonoid A ↦ sat U I).Finite := by
  apply (t.powerset.finite_toSet.image fun u ↦ u.inf id).subset
  rintro _ ⟨U, rfl⟩
  exact ⟨_, Finset.mem_powerset.mpr (Finset.filter_subset _ _), (localDecomposition U h).2.inf_eq⟩

/-- 15. The membership test on f describes the selected components directly. -/
theorem exercise15 (h : I.IsMinimalPrimaryDecomposition t) (f : A) :
    (t.filter fun J ↦ f ∉ J.radical).inf id = sat (Submonoid.powers f) I ∧
    ∃ N : ℕ, ∀ n ≥ N, sat (Submonoid.powers f) I = I.colon {f ^ n} := by
  have e : (t.filter fun J ↦ f ∉ J.radical).inf id = sat (Submonoid.powers f) I := by
    refine Eq.trans ?_ (localDecomposition (Submonoid.powers f) h).2.inf_eq
    apply congrArg (fun u : Finset (Ideal A) ↦ u.inf id)
    refine Finset.filter_congr fun J hj ↦ ?_
    rw [Set.disjoint_left]
    exact ⟨fun hf _ ⟨n, hn⟩ hx ↦ hf ((Ideal.isPrime_radical (h.primary hj)).mem_of_pow_mem n
      ((show f ^ n = _ from hn).symm ▸ hx)), fun hd ↦ hd (Submonoid.mem_powers f)⟩
  have bounds (J : Ideal A) : ∃ n : ℕ, f ∈ J.radical → f ^ n ∈ J := by
    by_cases hj : f ∈ J.radical
    · obtain ⟨n, hn⟩ := hj
      exact ⟨n, fun _ ↦ hn⟩
    exact ⟨0, fun hf ↦ (hj hf).elim⟩
  choose b hb using bounds
  refine ⟨e, t.sup b, fun n hn ↦ le_antisymm ?_ ?_⟩
  · intro x hx
    rw [← e, Submodule.mem_finsetInf] at hx
    rw [mem_colon_singleton, smul_eq_mul, ← h.inf_eq, Submodule.mem_finsetInf]
    intro J hj
    by_cases hf : f ∈ Ideal.radical J
    · exact Ideal.mul_mem_left _ x (Ideal.pow_mem_of_pow_mem _ (hb J hf)
        ((Finset.le_sup hj).trans hn))
    exact Ideal.mul_mem_right _ _ (hx J (Finset.mem_filter.mpr ⟨hj, hf⟩))
  · intro x hx
    rw [mem_colon_singleton, smul_eq_mul, mul_comm] at hx
    exact (mem_sat _).mpr ⟨_, ⟨n, rfl⟩, hx⟩

end Saturation

end AtiyahMacdonald.Chapter04.Exercises
