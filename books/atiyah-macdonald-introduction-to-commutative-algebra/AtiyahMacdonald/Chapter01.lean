module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.Ideal.Colon

/-! # Chapter 1. Rings and ideals -/

public section

open Ideal
open scoped Function

namespace AtiyahMacdonald.Chapter01

universe u v
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]

/-- 1.1. The forward map is contraction along the quotient projection. -/
def quotientIdeals (I : Ideal R) : Ideal (R ⧸ I) ≃o Set.Ici I where
  toFun J := ⟨J.comap (Ideal.Quotient.mk I), fun _ hx =>
    mem_comap.mpr ((Ideal.Quotient.eq_zero_iff_mem.mpr hx).symm ▸ J.zero_mem)⟩
  invFun J := J.val.map (Ideal.Quotient.mk I)
  left_inv := map_comap_of_surjective _ Ideal.Quotient.mk_surjective
  right_inv J := Subtype.ext (comap_map_mk J.property)
  map_rel_iff' := comap_le_comap_iff_of_surjective _ Ideal.Quotient.mk_surjective ..

theorem injectiveOfTrivialIdeals [Nontrivial S]
    (h : ∀ I : Ideal R, I = ⊥ ∨ I = ⊤) (f : R →+* S) : Function.Injective f :=
  (RingHom.injective_iff_ker_eq_bot f).mpr ((h _).resolve_right (RingHom.ker_ne_top f))

/-- 1.2. Testing in the source universe includes all quotient projections. -/
theorem fieldCriteria (R : Type u) [CommRing R] [Nontrivial R] :
    (IsField R ↔ ∀ I : Ideal R, I = ⊥ ∨ I = ⊤) ∧
    ((∀ I : Ideal R, I = ⊥ ∨ I = ⊤) ↔
      ∀ (B : Type u) [CommRing B] [Nontrivial B] (f : R →+* B), Function.Injective f) := by
  refine ⟨Ring.isField_iff_isSimpleOrder_ideal.trans
    ⟨fun h => h.eq_bot_or_eq_top, fun h => ⟨h⟩⟩, ?_⟩
  refine ⟨fun h _ _ _ => injectiveOfTrivialIdeals h, fun h I => ?_⟩
  by_cases hi : I = ⊤
  · exact Or.inr hi
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hi
  left
  simpa only [mk_ker] using
    (RingHom.injective_iff_ker_eq_bot _).mp (h _ (Ideal.Quotient.mk I))

theorem existsMaximal (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ M : Ideal R, M.IsMaximal := Ideal.exists_maximal R

theorem maximalAbove (I : Ideal R) (h : I ≠ ⊤) :
    ∃ M : Ideal R, M.IsMaximal ∧ I ≤ M := exists_le_maximal I h

theorem maximalContaining {x : R} (h : ¬ IsUnit x) :
    ∃ M : Ideal R, M.IsMaximal ∧ x ∈ M := exists_max_ideal_of_mem_nonunits h

theorem localOfOutside (M : Ideal R) (hm : M ≠ ⊤) (h : ∀ x ∉ M, IsUnit x) :
    IsLocalRing R ∧ M.IsMaximal := by
  have unique : ∀ J : Ideal R, J.IsMaximal → J = M := by
    intro J hj
    exact hj.eq_of_le hm fun x hx =>
      Classical.byContradiction fun hn => hj.ne_top (J.eq_top_of_isUnit_mem hx (h x hn))
  obtain ⟨J, hj, _⟩ := maximalAbove M hm
  have hmax : M.IsMaximal := unique J hj ▸ hj
  exact ⟨IsLocalRing.of_unique_max_ideal ⟨M, hmax, unique⟩, hmax⟩

theorem localOfTranslate (M : Ideal R) (hm : M.IsMaximal)
    (h : ∀ x ∈ M, IsUnit (1 + x)) : IsLocalRing R := by
  refine (localOfOutside M hm.ne_top ?_).1
  intro x hx
  obtain ⟨y, i, hi, he⟩ := hm.exists_inv hx
  apply isUnit_of_mul_isUnit_right (x := y)
  rw [eq_sub_of_add_eq he, sub_eq_add_neg]
  exact h _ (M.neg_mem hi)

theorem nilpotents (R : Type*) [CommRing R] :
    (∀ x : R, x ∈ nilradical R ↔ IsNilpotent x) ∧ IsReduced (R ⧸ nilradical R) :=
  ⟨fun _ => mem_nilradical, (isRadical_iff_quotient_reduced _).mp (radical_isRadical ⊥)⟩

theorem nilradicalPrimes (R : Type*) [CommRing R] :
    nilradical R = sInf {P : Ideal R | P.IsPrime} := nilradical_eq_sInf R

theorem jacobsonTest (x : R) :
    x ∈ Ring.jacobson R ↔ ∀ y, IsUnit (1 - x * y) := by
  rw [Ring.mem_jacobson_iff]
  constructor <;> intro h y <;>
    simpa [sub_eq_add_neg, add_comm] using h (-y)

section FiniteFamilies

variable {ι : Type*} (I : ι → Ideal R)

theorem coprimeProduct [Fintype ι] (h : Pairwise (IsCoprime on I)) :
    ∏ i, I i = ⨅ i, I i := by
  simpa using prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ) (J := I)
    (fun _ _ _ _ hij => h hij)

theorem residueSurjective [Finite ι] :
    Function.Surjective (RingHom.pi fun i => Ideal.Quotient.mk (I i)) ↔
      Pairwise (IsCoprime on I) := by
  classical
  constructor
  · intro h i j hij
    obtain ⟨x, hx⟩ := h (fun k => if k = i then 0 else 1)
    have hi : Ideal.Quotient.mk (I i) x = 0 := by simpa using congrFun hx i
    have hj : Ideal.Quotient.mk (I j) x = 1 := by simpa [hij.symm] using congrFun hx j
    refine isCoprime_iff_exists.mpr
      ⟨x, Ideal.Quotient.eq_zero_iff_mem.mp hi, 1 - x, ?_, add_sub_cancel ..⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [_root_.map_sub, map_one, hj, sub_self])
  · intro h y
    obtain ⟨x, hx⟩ := pi_quotient_surjective h y
    exact ⟨x, funext hx⟩

theorem residueInjective :
    Function.Injective (RingHom.pi fun i => Ideal.Quotient.mk (I i)) ↔
      (⨅ i, I i) = ⊥ := by
  rw [RingHom.injective_iff_ker_eq_bot, ker_Pi_Quotient_mk]

theorem primeAvoidance (s : Finset ι) (hp : ∀ i ∈ s, (I i).IsPrime)
    (J : Ideal R) (h : (J : Set R) ⊆ ⋃ i ∈ s, (I i : Set R)) : ∃ i ∈ s, J ≤ I i := by
  obtain ⟨i, _⟩ := Set.mem_iUnion.mp (h J.zero_mem)
  exact (subset_union_prime (s := s) (f := I) i i (fun j hj _ _ => hp j hj)).mp h

theorem primeIntersection (s : Finset ι) {P : Ideal R} (hp : P.IsPrime)
    (h : s.inf I ≤ P) : ∃ i ∈ s, I i ≤ P := hp.inf_le'.mp h

theorem primeIntersectionEq (s : Finset ι) {P : Ideal R} (hp : P.IsPrime)
    (h : P = s.inf I) : ∃ i ∈ s, P = I i := by
  obtain ⟨i, hi, hle⟩ := primeIntersection I s hp h.ge
  exact ⟨i, hi, le_antisymm (h.le.trans (Finset.inf_le hi)) hle⟩

end FiniteFamilies

theorem radicalPrimes (I : Ideal R) :
    I.radical = sInf {P : Ideal R | I ≤ P ∧ P.IsPrime} := radical_eq_sInf I

theorem zeroDivisors (R : Type*) [CommRing R] :
    {x : R | ∃ y ≠ 0, x * y = 0} =
      ⋃ y ≠ (0 : R), (((⊥ : Ideal R).colon {y}).radical : Set R) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, SetLike.mem_coe, mem_radical_iff,
    Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot]
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨y, hy, 1, by rwa [pow_one]⟩
  · rintro ⟨y, hy, n, h⟩
    by_contra! hn
    induction n with
    | zero => exact hy (by simpa using h)
    | succ n ih =>
      rw [pow_succ', mul_assoc] at h
      exact ih (Classical.byContradiction fun ne => hn _ ne h)

theorem coprimeOfRadicals (I J : Ideal R) (h : IsCoprime I.radical J.radical) :
    IsCoprime I J := by
  rw [isCoprime_iff_sup_eq, ← radical_eq_top, radical_sup, h.sup_eq, radical_top]

section Correspondence

variable (f : R →+* S)

theorem extensionContraction (I : Ideal R) (J : Ideal S) :
    I ≤ (I.map f).comap f ∧ (J.comap f).map f ≤ J ∧
    ((J.comap f).map f).comap f = J.comap f ∧
    ((I.map f).comap f).map f = I.map f :=
  ⟨le_comap_map, map_comap_le, comap_map_comap f J, map_comap_map f I⟩

theorem contractedIff (I : Ideal R) :
    I ∈ Set.range (Ideal.comap f) ↔ (I.map f).comap f = I := by
  constructor
  · rintro ⟨J, rfl⟩
    exact comap_map_comap f J
  · exact fun h => ⟨_, h⟩

theorem extendedIff (J : Ideal S) :
    J ∈ Set.range (Ideal.map f) ↔ (J.comap f).map f = J := by
  constructor
  · rintro ⟨I, rfl⟩
    exact map_comap_map f I
  · exact fun h => ⟨_, h⟩

def idealEquiv : Set.range (Ideal.comap f) ≃ Set.range (Ideal.map f) where
  toFun I := ⟨I.val.map f, I.val, rfl⟩
  invFun J := ⟨J.val.comap f, J.val, rfl⟩
  left_inv I := Subtype.ext ((contractedIff f _).mp I.property)
  right_inv J := Subtype.ext ((extendedIff f _).mp J.property)

end Correspondence

end AtiyahMacdonald.Chapter01
