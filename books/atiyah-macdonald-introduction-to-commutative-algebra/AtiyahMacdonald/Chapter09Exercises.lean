module

public import AtiyahMacdonald.Chapter09
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Polynomial.ContentIdeal
public import Mathlib.RingTheory.LocalProperties.Basic

public section

namespace AtiyahMacdonald.Chapter09.Exercises

open IsLocalRing Polynomial
open scoped nonZeroDivisors

variable {A : Type*} [CommRing A]

/-- Exercise 1. Distinguish the field case even under the strict convention. -/
theorem localizationCases [IsDedekindDomain A] (S : Submonoid A) (hs : S ≤ A⁰)
    (B : Type*) [CommRing B] [Algebra A B] [IsLocalization S B] :
    (IsDedekindDomain B ∧ ringKrullDim B = 1) ∨ IsFractionRing A B := by
  have := IsLocalization.isDomain_of_le_nonZeroDivisors B hs
  have hb := IsLocalization.isDedekindDomain A hs B
  by_cases hf : IsField B
  · right
    let := hf.toField
    apply IsLocalization.of_le S A⁰ hs
    intro x hx
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsLocalization.injective B hs)).mpr
      (nonZeroDivisors.ne_zero hx))
  exact Or.inl ⟨hb, (dimensionOne B).mpr hf⟩

/-- Exercise 1. Every nonzero integral ideal upstairs is extended. -/
theorem classSurjection [IsDedekindDomain A] (S : Submonoid A) (hs : S ≤ A⁰)
    (B : Type*) [CommRing B] [Algebra A B] [IsLocalization S B] :
    IsDedekindDomain B ∧
      letI := IsLocalization.isDomain_of_le_nonZeroDivisors B hs
      Function.Surjective (ClassGroup.map (algebraMap A B) (IsLocalization.injective B hs)) := by
  let := IsLocalization.isDomain_of_le_nonZeroDivisors B hs
  have hb := IsLocalization.isDedekindDomain A hs B
  refine ⟨hb, ?_⟩
  intro c
  obtain ⟨J, rfl⟩ := ClassGroup.mk0_surjective c
  have he : (J.val.comap (algebraMap A B)).map (algebraMap A B) = J.val :=
    IsLocalization.map_under S B J.val
  have hn : J.val.comap (algebraMap A B) ≠ ⊥ := by
    intro h
    rw [h, Ideal.map_bot] at he
    exact nonZeroDivisors.ne_zero J.prop he.symm
  refine ⟨ClassGroup.mk0 ⟨_, mem_nonZeroDivisors_iff_ne_zero.mpr hn⟩, ?_⟩
  rw [ClassGroup.map_mk0]
  exact congrArg ClassGroup.mk0 (Subtype.ext he)

theorem zeroDenominator (S : Submonoid A) (h : 0 ∈ S) :
    Subsingleton (Localization S) := IsLocalization.subsingleton h

private theorem pidContent [IsDomain A] [IsPrincipalIdealRing A] (f g : A[X]) :
    (f * g).contentIdeal = f.contentIdeal * g.contentIdeal := by
  let := Classical.choice (nonempty_strongNormalizedGCDMonoid_iff.mpr
    (show IsGCDMonoid A ∧ Nonempty (StrongNormalizationMonoid A) from
      ⟨inferInstance, inferInstance⟩))
  have e (p : A[X]) : p.contentIdeal = Ideal.span {p.content} :=
    Submodule.IsPrincipal.contentIdeal_eq_span_content_of_isPrincipal inferInstance
  rw [e, e, e, content_mul, Ideal.span_singleton_mul_span_singleton]

/-- Exercise 2 -/
theorem gauss [IsDedekindDomain A] (f g : A[X]) :
    (f * g).contentIdeal = f.contentIdeal * g.contentIdeal := by
  apply Ideal.eq_of_localization_maximal
  intro p hp
  rw [Ideal.map_mul, ← contentIdeal_map_eq_map_contentIdeal,
    ← contentIdeal_map_eq_map_contentIdeal, ← contentIdeal_map_eq_map_contentIdeal,
    Polynomial.map_mul]
  exact pidContent _ _

/-- Exercise 3 -/
theorem valuationCriterion [IsDomain A] [ValuationRing A] (hf : ¬ IsField A) :
    IsNoetherianRing A ↔ IsDiscreteValuationRing A :=
  ⟨fun _ ↦ ((IsDiscreteValuationRing.TFAE A hf).out 2 1).mp (inferInstance : ValuationRing A),
    fun _ ↦ inferInstance⟩

/-- Exercise 4. Stop dividing at the first power missing the element. -/
theorem separated [IsDomain A] [IsLocalRing A] (hf : ¬ IsField A)
    (hm : (maximalIdeal A).IsPrincipal) (hs : (⨅ n : ℕ, maximalIdeal A ^ (n + 1)) = ⊥) :
    IsDiscreteValuationRing A := by
  classical
  obtain ⟨x, hx : _ = Ideal.span _⟩ := hm
  have hn := isField_iff_maximalIdeal_eq.not.mp hf
  have hx0 : x ≠ 0 := by rintro rfl; simp [hx] at hn
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  refine ⟨x, IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal x hx0 hx, ?_⟩
  intro a ha
  have h : ∃ n : ℕ, a ∉ maximalIdeal A ^ (n + 1) := by
    by_contra! h
    exact ha (show a ∈ (⊥ : Ideal A) by rw [← hs]; exact Submodule.mem_iInf _ |>.mpr h)
  let n := Nat.find h
  have hprev : a ∈ maximalIdeal A ^ n := by
    cases he : n with
    | zero => simp
    | succ k => exact of_not_not (Nat.find_min h (show k < n by omega))
  have hnext : a ∉ maximalIdeal A ^ (n + 1) := Nat.find_spec h
  rw [hx, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hprev hnext
  obtain ⟨b, eb⟩ := hprev
  have hu : IsUnit b := by
    by_contra hb
    have hmem : b ∈ maximalIdeal A := hb
    rw [hx, Ideal.mem_span_singleton] at hmem
    exact hnext (by rw [eb, pow_succ]; exact mul_dvd_mul_left _ hmem)
  exact ⟨n, hu.unit, eb.symm⟩

/-- Exercise 5 -/
theorem flatCriterion (A M : Type*) [CommRing A] [IsDedekindDomain A]
    [AddCommGroup M] [Module A M] [Module.Finite A M] :
    Module.Flat A M ↔ Module.IsTorsionFree A M := by
  rw [IsDedekindDomain.flat_iff_torsion_eq_bot, Submodule.isTorsionFree_iff_torsion_eq_bot]

/-- Exercise 7, quotient assertion. -/
theorem quotientPrincipal [IsDedekindDomain A] (I : Ideal A) (hi : I ≠ ⊥)
    (J : Ideal (A ⧸ I)) : J.IsPrincipal := by
  let f := Ideal.Quotient.mk I
  have hl : I ≤ J.comap f := by
    exact Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_quotient_self]; exact bot_le)
  obtain ⟨a, he⟩ := IsDedekindDomain.exists_sup_span_eq hl hi
  have eq := congrArg (Ideal.map f) he
  rw [Ideal.map_sup, Ideal.map_quotient_self, sup_eq_right.mpr bot_le,
    Ideal.map_span, Set.image_singleton,
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at eq
  exact ⟨_, eq.symm⟩

theorem twoGenerators [IsDedekindDomain A] (I : Ideal A) :
    ∃ x y : A, I = Ideal.span {x, y} := by
  by_cases h : I = ⊥
  · exact ⟨0, 0, by simp [h]⟩
  obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨x, IsDedekindDomain.exists_eq_span_pair hx hn⟩

/-- Exercise 8. Check both identities on the chains of localized ideals. -/
theorem distributivity [IsDedekindDomain A] (I J K : Ideal A) :
    I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K) ∧
    I ⊔ (J ⊓ K) = (I ⊔ J) ⊓ (I ⊔ K) := by
  constructor <;> apply Ideal.eq_of_localization_maximal <;> intro p hp <;>
    simp only [Ideal.map_sup, IsLocalization.map_inf p.primeCompl] <;>
    let f := algebraMap A (Localization.AtPrime p)
  · rcases (ValuationRing.iff_ideal_total.mp (inferInstance :
        ValuationRing (Localization.AtPrime p))).total (J.map f) (K.map f) with h | h
    · rw [sup_eq_right.mpr h, sup_eq_right.mpr (inf_le_inf_left _ h)]
    · rw [sup_eq_left.mpr h, sup_eq_left.mpr (inf_le_inf_left _ h)]
  · rcases (ValuationRing.iff_ideal_total.mp (inferInstance :
        ValuationRing (Localization.AtPrime p))).total (J.map f) (K.map f) with h | h
    · rw [inf_eq_left.mpr h, inf_eq_left.mpr (sup_le_sup_left h _)]
    · rw [inf_eq_right.mpr h, inf_eq_right.mpr (sup_le_sup_left h _)]

private theorem distributeFinset [IsDedekindDomain A] {ι : Type*}
    (I : Ideal A) (J : ι → Ideal A) (s : Finset ι) :
    I ⊔ s.inf J = s.inf (fun i ↦ I ⊔ J i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.inf_insert, Finset.inf_insert, (distributivity ..).2, ih]

/-- Exercise 9. The moduli need not be pairwise comaximal. -/
theorem compatible [IsDedekindDomain A] {ι : Type*} (s : Finset ι) (I : ι → Ideal A)
    (x : ι → A) :
    (∃ y, ∀ i ∈ s, y - x i ∈ I i) ↔
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → x i - x j ∈ I i ⊔ I j := by
  classical
  constructor
  · rintro ⟨y, hy⟩ i hi j hj _
    rw [show x i - x j = -(y - x i) + (y - x j) by abel]
    exact Submodule.add_mem_sup ((I i).neg_mem (hy i hi)) (hy j hj)
  induction s using Finset.induction_on with
  | empty => exact fun _ ↦ ⟨0, by simp⟩
  | @insert i s hi ih =>
    intro h
    obtain ⟨z, hz⟩ := ih fun j hj k hk ↦
      h j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)
    have he : z - x i ∈ I i ⊔ s.inf I := by
      rw [distributeFinset, Submodule.mem_finsetInf]
      intro j hj
      have ne : i ≠ j := by rintro rfl; exact hi hj
      have hc := h i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) ne
      rw [show z - x i = (z - x j) - (x i - x j) by abel]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right (hz j hj)) hc
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp he
    refine ⟨z - v, fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rwa [sub_right_comm, ← huv, add_sub_cancel_right]
    rw [sub_right_comm]
    exact (I j).sub_mem (hz j hj) (Submodule.mem_finsetInf.mp hv j hj)

end AtiyahMacdonald.Chapter09.Exercises
