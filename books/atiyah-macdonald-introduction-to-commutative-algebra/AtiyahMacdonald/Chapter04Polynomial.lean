module

public import AtiyahMacdonald.Chapter04
public import AtiyahMacdonald.Chapter01Exercises
public import Mathlib.RingTheory.Polynomial.Basic

public section

namespace AtiyahMacdonald.Chapter04.Exercises

open Polynomial Ideal
open scoped Classical

variable {A : Type*} [CommRing A] {I P Q : Ideal A}

/-- 7(i) -/
theorem exercise07i (f : A[X]) : (∀ n, f.coeff n ∈ I) ↔ f ∈ I.map C :=
  mem_map_C_iff.symm

/-- 7(ii) -/
theorem exercise07ii (h : P.IsPrime) : (P.map C).IsPrime :=
  (isPrime_map_C_iff_isPrime P).mpr h

private theorem contractC (J : Ideal A) : comap C (J.map C) = J := by
  exact le_antisymm (fun a ha ↦ by simpa using (mem_map_C_iff.mp
    (show C a ∈ J.map C from ha) 0)) le_comap_map

/-- 7(iii). Apply McCoy over A/Q to obtain a constant multiplier. -/
theorem exercise07iii (h : Q.IsPrimary) :
    (Q.map C).IsPrimary ∧ (Q.map C).radical = Q.radical.map C := by
  have hp := exercise07ii (isPrime_radical h)
  have er := le_antisymm (hp.radical_le_iff.mpr (Ideal.map_mono le_radical))
    (Ideal.map_radical_le C (I := Q))
  refine ⟨isPrimary_iff.mpr ⟨fun e ↦ hp.ne_top (top_unique
    (e ▸ (show Q.map C ≤ Q.radical.map C from Ideal.map_mono le_radical))), ?_⟩, er⟩
  intro f g hfg
  let π := Ideal.Quotient.mk Q
  have test (p : A[X]) : p ∈ Q.map C ↔ p.map π = 0 := by
    rw [mem_map_C_iff, Polynomial.ext_iff]
    simp [π, coeff_map, Ideal.Quotient.eq_zero_iff_mem]
  rw [test, Polynomial.map_mul] at hfg
  rw [test, er]
  refine or_iff_not_imp_left.mpr fun hf ↦ ?_
  obtain ⟨b, hb, hbg⟩ := Polynomial.notMem_nonZeroDivisors_iff.mp
    (show g.map π ∉ nonZeroDivisors (A ⧸ Q)[X] from
      fun hn ↦ hf ((mem_nonZeroDivisors_iff.mp hn).2 _ hfg))
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  apply mem_map_C_iff.mpr
  intro n
  have ha : a ∉ Q := fun ha ↦ hb (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  apply Or.resolve_left ((isPrimary_iff.mp h).2 (x := a) (y := g.coeff n) ?_) ha
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  simpa [coeff_smul, coeff_map, π] using congrArg (fun p ↦ Polynomial.coeff p n) hbg

private theorem infC (s : Finset (Ideal A)) :
    (s.image (Ideal.map C)).inf id = (s.inf id).map C := by
  ext f
  rw [Finset.inf_image, Submodule.mem_finsetInf, mem_map_C_iff]
  simp only [Function.comp_apply, id_eq, mem_map_C_iff, Submodule.mem_finsetInf]
  exact ⟨fun h n J hj ↦ h J hj n, fun h J hj n ↦ h n J hj⟩

/-- 7(iv) -/
theorem exercise07iv {t : Finset (Ideal A)} (h : I.IsMinimalPrimaryDecomposition t) :
    (I.map C).IsMinimalPrimaryDecomposition (t.image (Ideal.map C)) := by
  have inj : Function.Injective (Ideal.map (C : A →+* A[X])) :=
    Function.LeftInverse.injective (show Function.LeftInverse (comap C) (Ideal.map C) from contractC)
  refine ⟨by rw [infC, h.inf_eq], ?_, ?_, ?_⟩
  · intro J hj
    obtain ⟨K, hk, rfl⟩ := Finset.mem_image.mp hj
    exact (exercise07iii (h.primary hk)).1
  · intro J hj K hk hne
    obtain ⟨U, hu, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨V, hv, rfl⟩ := Finset.mem_image.mp hk
    have hd := h.distinct (x := U) hu (y := V) hv (fun e ↦ hne (congrArg _ e))
    simp only [Function.onFun, Submodule.colon_univ, (exercise07iii (h.primary hu)).2,
      (exercise07iii (h.primary hv)).2] at hd ⊢
    exact fun e ↦ hd (inj e)
  · intro J hj
    obtain ⟨K, hk, rfl⟩ := Finset.mem_image.mp hj
    rw [← Finset.image_erase inj, infC, map_le_iff_le_comap, contractC]
    exact h.minimal hk

/-- 7(v) -/
theorem exercise07v (h : P ∈ I.minimalPrimes) : P.map C ∈ (I.map C).minimalPrimes := by
  refine ⟨⟨exercise07ii h.1.1, Ideal.map_mono h.1.2⟩, fun J hj hle ↦ ?_⟩
  have := hj.1
  apply map_le_iff_le_comap.mpr
  apply h.2 ⟨comap_isPrime C J, map_le_iff_le_comap.mp hj.2⟩
  exact (Ideal.comap_mono hle).trans_eq (contractC P)

end AtiyahMacdonald.Chapter04.Exercises
