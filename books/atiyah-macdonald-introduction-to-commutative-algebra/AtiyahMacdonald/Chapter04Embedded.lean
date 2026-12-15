module

public import AtiyahMacdonald.Chapter04
public import Mathlib.RingTheory.MvPolynomial.Ideal

public section

namespace AtiyahMacdonald.Chapter04.Exercises

open Ideal MvPolynomial
open scoped Classical

variable {A : Type*} [CommRing A] {P Q M : Ideal A}

private theorem isolatedProduct (hp : P.IsPrime) (hn : ¬ Q ≤ P) :
    P ∈ (P * Q).minimalPrimes := by
  refine ⟨⟨hp, Ideal.mul_le_left⟩, fun J hJ hle ↦ ?_⟩
  exact (hJ.1.mul_le.mp hJ.2).resolve_right fun h ↦ hn (h.trans hle)

private theorem triple (hp : P.IsPrime) (hq : Q.IsPrime) (hm : M.IsMaximal)
    (hpq : ¬ P ≤ Q) (hqp : ¬ Q ≤ P) (hpm : P ≤ M) (hqm : Q ≤ M)
    (hx : ¬ P ⊓ Q ≤ M ^ 2) (he : P ⊓ Q ⊓ M ^ 2 = P * Q) :
    (P * Q).IsMinimalPrimaryDecomposition {P, Q, M ^ 2} ∧
    (P * Q).minimalPrimes = {P, Q} ∧ M ∉ (P * Q).minimalPrimes := by
  have pp := isolatedProduct hp hqp
  have qq := isolatedProduct hq hpq
  rw [mul_comm] at qq
  have pq : P ≠ Q := fun e ↦ hpq e.le
  have pm : P ≠ M := fun e ↦ hqp (e ▸ hqm : Q ≤ P)
  have qm : Q ≠ M := fun e ↦ hpq (e ▸ hpm : P ≤ Q)
  obtain ⟨prim, rad⟩ := maximalPower hm (show 2 ≠ (0 : ℕ) by decide)
  have ps : P ≠ M ^ 2 := fun e ↦ pm (hp.radical.symm.trans
    ((congrArg Ideal.radical e).trans rad))
  have qs : Q ≠ M ^ 2 := fun e ↦ qm (hq.radical.symm.trans
    ((congrArg Ideal.radical e).trans rad))
  have mins : (P * Q).minimalPrimes = {P, Q} := by
    ext J
    constructor
    · intro hj
      rcases hj.1.1.mul_le.mp hj.1.2 with h|h
      · exact Or.inl (le_antisymm (hj.2 pp.1 h) h)
      · exact Or.inr (le_antisymm (hj.2 qq.1 h) h)
    · rintro (rfl|h)
      · exact pp
      · exact Set.mem_singleton_iff.mp h ▸ qq
  refine ⟨⟨?_, ?_, ?_, ?_⟩, mins, by simp [mins, Ne.symm pm, Ne.symm qm]⟩
  · simpa [inf_assoc] using he
  · simp [hp.isPrimary, hq.isPrimary, prim]
  · intro I hi J hj hij
    simp at hi hj
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
      simp_all only [Function.onFun, Submodule.colon_univ, hp.radical, hq.radical,
        ne_eq, not_true_eq_false, not_false_eq_true] <;> grind
  · intro I hi
    simp at hi
    rcases hi with rfl|rfl|rfl
    · simp [pq, ps]
      intro h
      apply hqp
      rw [← hp.radical]
      exact fun x hx ↦ ⟨2, h ⟨Ideal.pow_mem_of_mem _ hx 2 (by decide), Ideal.pow_mem_pow (hqm hx) _⟩⟩
    · simp [Finset.erase_insert_of_ne, pq, qs]
      intro h
      apply hpq
      rw [← hq.radical]
      exact fun x hx ↦ ⟨2, h ⟨Ideal.pow_mem_of_mem _ hx 2 (by decide), Ideal.pow_mem_pow (hpm hx) _⟩⟩
    · simpa [Finset.erase_insert_of_ne, ps, qs, Ne.symm ps, Ne.symm qs] using hx

variable (K : Type*) [Field K]

theorem originMaximal (σ : Type*) : (idealOfVars σ K).IsMaximal := by
  have e : idealOfVars σ K = RingHom.ker constantCoeff := by
    ext f
    rw [← pow_one (idealOfVars σ K), mem_pow_idealOfVars_iff', RingHom.mem_ker]
    simp [Finsupp.degree_eq_zero_iff, constantCoeff_eq]
  rw [e]
  exact RingHom.ker_isMaximal_of_surjective _ fun a ↦ ⟨C a, by simp⟩

private noncomputable abbrev plane (i : Fin 3) : Ideal (MvPolynomial (Fin 3) K) :=
  span (X '' ({0, i} : Set (Fin 3)))

private theorem pairFactor (d : Fin 3 →₀ ℕ) (a : K) (i j : Fin 3)
    (hi : i ∈ ({0, 1} : Set (Fin 3))) (hj : j ∈ ({0, 2} : Set (Fin 3)))
    (hd : Finsupp.single i 1 + Finsupp.single j 1 ≤ d) :
    monomial d a ∈ plane K 1 * plane K 2 := by
  obtain ⟨b, hb⟩ := exists_add_of_le hd
  have h : X i * X j ∈ plane K 1 * plane K 2 :=
    mul_mem_mul (subset_span ⟨i, hi, rfl⟩) (subset_span ⟨j, hj, rfl⟩)
  simpa [X, monomial_mul_monomial, ← hb] using
    (plane K 1 * plane K 2).mul_mem_right (monomial b a) h

private theorem intersection :
    plane K 1 ⊓ plane K 2 ⊓ idealOfVars (Fin 3) K ^ 2 = plane K 1 * plane K 2 := by
  have leM (i) : plane K i ≤ idealOfVars (Fin 3) K :=
    span_mono (Set.image_subset_range _ _)
  refine le_antisymm ?_ (le_inf (le_inf Ideal.mul_le_left Ideal.mul_le_right)
    (by rw [sq]; exact mul_le_mul' (leM 1) (leM 2)))
  intro f hf
  rw [f.as_sum]
  apply Ideal.sum_mem
  intro d hd
  have h1 := mem_ideal_span_X_image.mp hf.1.1 d hd
  have h2 := mem_ideal_span_X_image.mp hf.1.2 d hd
  have ht := (mem_pow_idealOfVars_iff 2 f).mp hf.2 d hd
  simp [Finsupp.degree_eq_sum, Fin.sum_univ_three] at ht
  simp at h1 h2
  have cases : (2 ≤ d 0) ∨ (1 ≤ d 0 ∧ 1 ≤ d 2) ∨ (1 ≤ d 1 ∧ 1 ≤ d 0) ∨
      (1 ≤ d 1 ∧ 1 ≤ d 2) := by omega
  rcases cases with h|h|h|h
  · apply pairFactor K d _ 0 0 (by simp) (by simp)
    intro k
    fin_cases k <;> simp; omega
  · apply pairFactor K d _ 0 2 (by simp) (by simp)
    intro k
    fin_cases k <;> simp <;> omega
  · apply pairFactor K d _ 1 0 (by simp) (by simp)
    intro k
    fin_cases k <;> simp <;> omega
  · apply pairFactor K d _ 1 2 (by simp) (by simp)
    intro k
    fin_cases k <;> simp <;> omega

/-- 5. The variables numbered 0, 1, 2 are x, y, z. The first two
components are isolated and the square of the origin ideal is embedded. -/
theorem exercise05 :
    let p := span (X '' ({0, 1} : Set (Fin 3)) : Set (MvPolynomial (Fin 3) K))
    let q := span (X '' ({0, 2} : Set (Fin 3)) : Set (MvPolynomial (Fin 3) K))
    let m := idealOfVars (Fin 3) K
    p.IsPrime ∧ q.IsPrime ∧ m.IsMaximal ∧
    (p * q).IsMinimalPrimaryDecomposition {p, q, m ^ 2} ∧
    (p * q).minimalPrimes = {p, q} ∧ m ∉ (p * q).minimalPrimes := by
  intro p q m
  have hp : p.IsPrime := span_X_image_isPrime ..
  have hq : q.IsPrime := span_X_image_isPrime ..
  have hm := originMaximal K (Fin 3)
  refine ⟨hp, hq, hm, triple hp hq hm ?_ ?_ (span_mono (Set.image_subset_range _ _))
    (span_mono (Set.image_subset_range _ _)) ?_ (intersection K)⟩
  · intro h
    have bad := h (show X 1 ∈ p from subset_span ⟨1, by simp, rfl⟩)
    unfold q at bad
    rw [mem_ideal_span_X_image] at bad
    simp [support_X] at bad
  · intro h
    have bad := h (show X 2 ∈ q from subset_span ⟨2, by simp, rfl⟩)
    unfold p at bad
    rw [mem_ideal_span_X_image] at bad
    simp [support_X] at bad
  · intro h
    have bad := h (show X 0 ∈ p ⊓ q from
      ⟨subset_span ⟨0, by simp, rfl⟩, subset_span ⟨0, by simp, rfl⟩⟩)
    simp [m, mem_pow_idealOfVars_iff, support_X] at bad

end AtiyahMacdonald.Chapter04.Exercises
