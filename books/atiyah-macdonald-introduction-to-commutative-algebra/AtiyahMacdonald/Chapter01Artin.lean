module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.Algebra.Polynomial.Eval.Subring
public import Mathlib.FieldTheory.IntermediateField.Algebraic

/-! # Artin's simultaneous root adjunction (Exercise 13)

Realize each quotient inside a fixed algebraic closure. Its image is an
intermediate field since every element of the ambient field is algebraic.
The argument that the union is algebraically closed uses only the roots
adjoined by the tower. -/

public noncomputable section

namespace AtiyahMacdonald.Chapter01.Exercises.Artin

open Polynomial IntermediateField

variable (K : Type*) [Field K]

abbrev Index := {p : K[X] // p.Monic ∧ Irreducible p}

def relations : Ideal (MvPolynomial (Index K) K) :=
  Ideal.span (Set.range fun p : Index K => aeval (MvPolynomial.X p) p.val)

variable (L : Type*) [Field L] [Algebra K L] [IsAlgClosed L]

theorem rootExists (p : Index K) : ∃ x : L, aeval x p.val = 0 :=
  IsAlgClosed.exists_aeval_eq_zero L _ (ne_of_gt
    (degree_pos_of_irreducible p.property.2))

def root (p : Index K) : L := (rootExists K L p).choose

def specialize : MvPolynomial (Index K) K →ₐ[K] L := MvPolynomial.aeval (root K L)

variable [Algebra.IsAlgebraic K L]

def step : IntermediateField K L :=
  Algebra.IsAlgebraic.toIntermediateField (specialize K L).range

def ontoStep : MvPolynomial (Index K) K →ₐ[K] step K L :=
  (specialize K L).rangeRestrict

theorem step_spec :
    relations K ≠ ⊤ ∧
    (RingHom.ker (ontoStep K L)).IsMaximal ∧
    relations K ≤ RingHom.ker (ontoStep K L) ∧
    Nonempty ((MvPolynomial (Index K) K ⧸ RingHom.ker (ontoStep K L)) ≃ₐ[K] step K L) ∧
    ∀ p : Index K, ∃ x : step K L, aeval x p.val = 0 := by
  have surj : Function.Surjective (ontoStep K L) := by
    rintro ⟨x, y, hy⟩
    exact ⟨y, Subtype.ext hy⟩
  have hm := RingHom.ker_isMaximal_of_surjective _ surj
  have hl : relations K ≤ RingHom.ker (ontoStep K L) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨p, rfl⟩
    apply RingHom.mem_ker.mpr
    apply Subtype.ext
    change specialize K L (aeval (MvPolynomial.X p) p.val) = 0
    rw [← aeval_algHom_apply, specialize, MvPolynomial.aeval_X]
    exact (rootExists K L p).choose_spec
  refine ⟨fun h => hm.ne_top (top_unique (h ▸ hl)), hm, hl,
    ⟨Ideal.quotientKerAlgEquivOfSurjective surj⟩, fun p => ?_⟩
  refine ⟨ontoStep K L (MvPolynomial.X p), ?_⟩
  rw [aeval_algHom_apply]
  exact hl (Ideal.subset_span (Set.mem_range_self p))

variable {K}

def nextField (E : IntermediateField K (AlgebraicClosure K)) :
    IntermediateField K (AlgebraicClosure K) :=
  (step E (AlgebraicClosure K)).restrictScalars K

def stage (K : Type*) [Field K] : ℕ → IntermediateField K (AlgebraicClosure K)
  | 0 => ⊥
  | n + 1 => nextField (stage K n)

theorem increasing : Monotone (stage K) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  exact (step (stage K n) (AlgebraicClosure K)).algebraMap_mem (⟨x, hx⟩ : stage K n)

def unionField (K : Type*) [Field K] := ⨆ n, stage K n

def intoUnion (n : ℕ) : stage K n →ₐ[K] unionField K := inclusion (le_iSup (stage K) n)

theorem descend (p : (unionField K)[X]) :
    ∃ n, ∃ q : (stage K n)[X], q.map (intoUnion n).toRingHom = p := by
  classical
  have cover (i : ℕ) : ∃ n, (p.coeff i).val ∈ stage K n := by
    have h := (p.coeff i).property
    change (p.coeff i).val ∈ (↑(⨆ n, stage K n) : Set (AlgebraicClosure K)) at h
    rw [coe_iSup_of_directed increasing.directed_le, Set.mem_iUnion] at h
    exact h
  choose N hN using cover
  refine ⟨p.support.sup N, (mem_map_range _).mpr ?_⟩
  intro i
  by_cases hi : i ∈ p.support
  · exact ⟨⟨_, increasing (Finset.le_sup hi) (hN i)⟩, rfl⟩
  · rw [notMem_support_iff.mp hi]
    exact Subring.zero_mem _

theorem unionClosed (K : Type*) [Field K] : IsAlgClosed (unionField K) := by
  apply IsAlgClosed.of_exists_root
  intro p hm hi
  obtain ⟨n, q, rfl⟩ := descend p
  have hq := monic_map_iff.mp hm
  obtain ⟨x, hx⟩ := (step_spec (stage K n) (AlgebraicClosure K)).2.2.2.2
    ⟨q, hq, Monic.irreducible_of_irreducible_map _ _ hq hi⟩
  refine ⟨intoUnion (n + 1) x, ?_⟩
  rw [eval_map]
  let j : step (stage K n) (AlgebraicClosure K) →+* unionField K := (intoUnion (K := K) (n + 1)).toRingHom
  have he : (intoUnion (K := K) n).toRingHom =
      j.comp (algebraMap (stage K n) (step (stage K n) (AlgebraicClosure K))) := rfl
  rw [he, ← eval_map]
  change eval (j x) (q.map (j.comp (algebraMap (stage K n) (step (stage K n) (AlgebraicClosure K))))) = 0
  rw [← Polynomial.map_map]
  rw [eval_map, eval₂_at_apply, eval_map]
  exact (congrArg j hx).trans (map_zero j)

theorem exercise13 (K : Type*) [Field K] :
    Monotone (stage K) ∧
    (↑(unionField K) : Set (AlgebraicClosure K)) = ⋃ n, ↑(stage K n) ∧
    IsAlgClosed (unionField K) ∧
    (∀ p : K[X], (p.map (algebraMap K (unionField K))).Splits) ∧
    IsAlgClosure K (algebraicClosure K (unionField K)) := by
  have := unionClosed K
  exact ⟨increasing, coe_iSup_of_directed increasing.directed_le, this,
    fun _ => IsAlgClosed.splits _, inferInstance⟩

end AtiyahMacdonald.Chapter01.Exercises.Artin
