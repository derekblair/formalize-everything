module

public import AtiyahMacdonald.Chapter10Parameters
public import AtiyahMacdonald.Chapter10
public import Mathlib.RingTheory.Nakayama

@[expose] public section
namespace AtiyahMacdonald.Chapter10

open MvPolynomial IsLocalRing
variable {A : Type*} [CommRing A] {d : ℕ}

private theorem linearRepresentative (x : Fin d → A) {a : A}
    (ha : a ∈ Ideal.span (Set.range x)) :
    ∃ f : MvPolynomial (Fin d) A, f.IsHomogeneous 1 ∧ eval x f = a := by
  induction ha using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact ⟨X i, isHomogeneous_X _ _, by simp⟩
  | zero => exact ⟨0, isHomogeneous_zero _ _ _, map_zero _⟩
  | add a b _ _ ha hb =>
    obtain ⟨f, hf, rfl⟩ := ha
    obtain ⟨g, hg, rfl⟩ := hb
    exact ⟨f+g, hf.add hg, map_add _ _ _⟩
  | smul a b _ h =>
    obtain ⟨f, hf, rfl⟩ := h
    exact ⟨C a * f, (isHomogeneous_C _ a).mul hf, by simp [smul_eq_mul]⟩

theorem powerRepresentative (x : Fin d → A) (n : ℕ) {a : A}
    (ha : a ∈ Ideal.span (Set.range x) ^ n) :
    ∃ f : MvPolynomial (Fin d) A, f.IsHomogeneous n ∧ eval x f = a := by
  induction n generalizing a with
  | zero => exact ⟨C a, isHomogeneous_C _ _, by simp⟩
  | succ n ih =>
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro a ha b hb
      obtain ⟨f, hf, rfl⟩ := ih ha
      obtain ⟨g, hg, rfl⟩ := linearRepresentative x hb
      exact ⟨f*g, hf.mul hg, map_mul _ _ _⟩
    · intro a b ha hb
      obtain ⟨f, hf, rfl⟩ := ha
      obtain ⟨g, hg, rfl⟩ := hb
      exact ⟨f+g, hf.add hg, map_add _ _ _⟩

variable [IsLocalRing A]

/-- A polynomial presentation of grₘ(A) over A/m, in homogeneous components.
Representatives lift the variables in degree one. The kernel condition says
exactly which homogeneous polynomials become zero in mⁿ/mⁿ⁺¹. -/
def PolynomialGraded (A : Type*) [CommRing A] [IsLocalRing A] (d : ℕ) : Prop :=
  ∃ x : Fin d → A, (∀ i, x i ∈ maximalIdeal A) ∧ ∀ n : ℕ,
    (∀ a ∈ maximalIdeal A ^ n, ∃ f : MvPolynomial (Fin d) A,
      f.IsHomogeneous n ∧ a - eval x f ∈ maximalIdeal A ^ (n+1)) ∧
    (∀ f : MvPolynomial (Fin d) A, f.IsHomogeneous n →
      (eval x f ∈ maximalIdeal A ^ (n+1) ↔ ∀ m, f.coeff m ∈ maximalIdeal A))

private theorem evalDeep (x : Fin d → A) (hx : ∀ i, x i ∈ maximalIdeal A)
    {n : ℕ} {f : MvPolynomial (Fin d) A} (hf : f.IsHomogeneous n)
    (hc : ∀ m, f.coeff m ∈ maximalIdeal A) : eval x f ∈ maximalIdeal A ^ (n+1) := by
  rw [as_sum f, map_sum, pow_succ']
  apply Ideal.sum_mem
  intro m hm
  rw [eval_monomial]
  apply Ideal.mul_mem_mul (hc _)
  have e : ∑ i ∈ m.support, m i = n := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hf (mem_support_iff.mp hm)
  rw [← e, ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (hx i) _

variable [IsNoetherianRing A]

/-- 11.22. The three conditions are given as two adjacent equivalences. -/
theorem regularEquivalences (hd : ringKrullDim A = d) :
    (PolynomialGraded A d ↔ Module.finrank (ResidueField A) (CotangentSpace A) = d) ∧
    (Module.finrank (ResidueField A) (CotangentSpace A) = d ↔ (maximalIdeal A).spanFinrank = d) := by
  rw [← spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
  refine ⟨⟨?_, ?_⟩, Iff.rfl⟩
  · rintro ⟨x, hx, h⟩
    have le : maximalIdeal A ≤ Ideal.span (Set.range x) := by
      apply Submodule.le_of_le_smul_of_le_jacobson (maximalIdeal A).fg_of_isNoetherianRing
        (ringJacobson_eq_maximalIdeal A).ge
      intro a ha
      obtain ⟨f, hf, he⟩ := (h 1).1 a (by simpa using ha)
      have hm := evalOrder x f 1 (by
        intro m hm
        by_contra hne
        have e : m.degree = 1 := by rw [Finsupp.degree_eq_weight_one]; exact hf hne
        omega)
      rw [pow_one] at hm
      rw [pow_succ, pow_one] at he
      exact (Submodule.sub_mem_iff_left _ (Submodule.mem_sup_left hm)).mp (Submodule.mem_sup_right he)
    have eq := le_antisymm le (Ideal.span_le.mpr (Set.range_subset_iff.mpr hx))
    have lo := ringKrullDim_le_spanFinrank_maximalIdeal A
    rw [hd] at lo
    apply le_antisymm _ (by exact_mod_cast lo)
    rw [eq]
    apply (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range x)).trans
    rw [← Set.image_univ]
    simpa using Set.ncard_image_le (s := Set.univ) (f := x)
  · intro e
    obtain ⟨s, hs, gen⟩ := (IsNoetherian.noetherian (maximalIdeal A)).exists_span_finset_card_eq_spanFinrank
    let b := Fintype.equivFinOfCardEq (show Fintype.card s = d by simpa using hs.trans e)
    let x : Fin d → A := fun i => (b.symm i).val
    have hgen : Ideal.span (Set.range x) = maximalIdeal A := by
      have : Set.range x = (s : Set A) := by
        ext a
        exact ⟨by rintro ⟨i, rfl⟩; exact (b.symm i).property,
          fun h => ⟨b ⟨a, h⟩, by simp [x]⟩⟩
      rw [this]; exact gen
    have hx (i) : x i ∈ maximalIdeal A := hgen.le (Ideal.subset_span (Set.mem_range_self i))
    refine ⟨x, hx, fun n => ⟨?_, fun f hf => ⟨?_, evalDeep x hx hf⟩⟩⟩
    · intro a ha
      obtain ⟨f, hf, rfl⟩ := powerRepresentative x n (a := a) (by rwa [hgen])
      exact ⟨f, hf, by simp⟩
    · intro h
      exact parameterCoefficients x hd (by rw [hgen, Ideal.IsPrime.radical inferInstance]) hf
        (by rwa [hgen])

end AtiyahMacdonald.Chapter10
