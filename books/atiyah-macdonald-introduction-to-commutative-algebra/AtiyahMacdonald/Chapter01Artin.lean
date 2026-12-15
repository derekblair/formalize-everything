module

public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.Algebra.Polynomial.Eval.Subring
public import Mathlib.FieldTheory.IntermediateField.Algebraic

/-! # Artin's simultaneous root adjunction (Exercise 13)

Finite sets of relations have simultaneous solutions in splitting fields.
Iterate arbitrary maximal quotients and form their directed union. -/

public noncomputable section

namespace AtiyahMacdonald.Chapter01.Exercises.Artin

open Polynomial IntermediateField

variable (K : Type*) [Field K]

abbrev Index := {p : K[X] // p.Monic ∧ Irreducible p}

def relations : Ideal (MvPolynomial (Index K) K) :=
  Ideal.span (Set.range fun p : Index K => aeval (MvPolynomial.X p) p.val)

theorem relations_proper : relations K ≠ ⊤ := by
  rw [Ideal.ne_top_iff_one, relations, Ideal.span, ← Set.image_univ,
    Finsupp.mem_span_image_iff_linearCombination]
  rintro ⟨v, _, hv⟩
  classical
  let L := SplittingField (∏ p ∈ v.support, p.val)
  have roots (p : Index K) (hp : p ∈ v.support) : ∃ x : L, aeval x p.val = 0 := by
    have h : (p.val.map (algebraMap K L)).Splits :=
      (splits_prod_iff fun j _ => map_ne_zero j.property.1.ne_zero).mp
        (by simpa [Polynomial.map_prod] using
          SplittingField.splits (∏ j ∈ v.support, j.val)) p hp
    obtain ⟨x, hx⟩ := h.exists_eval_eq_zero (by
      rw [degree_map]; exact ne_of_gt (degree_pos_of_irreducible p.property.2))
    exact ⟨x, by rwa [eval_map] at hx⟩
  let φ : MvPolynomial (Index K) K →ₐ[K] L := MvPolynomial.aeval fun p : Index K =>
    if hp : p ∈ v.support then (roots p hp).choose else (0 : L)
  replace hv := congrArg φ hv
  rw [map_one, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.sum_eq_zero] at hv
  · exact zero_ne_one hv
  intro p hp
  rw [smul_eq_mul, map_mul, ← aeval_algHom_apply]
  simp only [φ, MvPolynomial.aeval_X, dite_eq_left hp, (roots p hp).choose_spec, mul_zero]

theorem step_spec (m : Ideal (MvPolynomial (Index K) K)) [m.IsMaximal]
    (h : relations K ≤ m) (p : Index K) :
    ∃ x : MvPolynomial (Index K) K ⧸ m, aeval x p.val = 0 := by
  refine ⟨Ideal.Quotient.mkₐ K m (MvPolynomial.X p), ?_⟩
  rw [aeval_algHom_apply]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (h (Ideal.subset_span (Set.mem_range_self p)))

universe u

section Chain
variable (E : ℕ → Type u) [∀ n, Field (E n)] (f : ∀ n, E n →+* E (n+1))

def transition (i j : ℕ) (h : i ≤ j) : E i →+* E j :=
  Nat.leRecOn (motive := fun k => E i →+* E k) h
    (@fun k g => (f k).comp g) (RingHom.id _)

instance : DirectedSystem E (fun i j h => transition E f i j h) where
  map_self := by intros; simp [transition, Nat.leRecOn_self]
  map_map := by
    intro k j i hij hjk x
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
    induction d with
    | zero => simp [transition, Nat.leRecOn_self]
    | succ d ih =>
      have h := Nat.le_add_right j d
      simp only [transition, Nat.leRecOn_succ h, Nat.leRecOn_succ (hij.trans h),
        RingHom.comp_apply]
      exact congrArg (f (j+d)) (ih h)

abbrev unionField := DirectLimit E (transition E f)
abbrev intoUnion := DirectLimit.Ring.of E (transition E f)

theorem cover (x : unionField E f) : ∃ n y, intoUnion E f n y = x :=
  DirectLimit.induction (transition E f) (fun n y => ⟨n, y, rfl⟩) x

theorem descend (p : (unionField E f)[X]) :
    ∃ n, ∃ q : (E n)[X], q.map (intoUnion E f n) = p := by
  classical
  choose N y hy using fun i => cover E f (p.coeff i)
  refine ⟨p.support.sup N, (mem_map_range _).mpr ?_⟩
  intro i
  by_cases hi : i ∈ p.support
  · exact ⟨transition E f _ _ (Finset.le_sup hi) (y i),
      (DirectLimit.Ring.of_f (Finset.le_sup hi) (y i)).trans (hy i)⟩
  · rw [notMem_support_iff.mp hi]
    exact Subring.zero_mem _

theorem increasing (n : ℕ) :
    (intoUnion E f (n+1)).comp (f n) = intoUnion E f n := by
  ext x
  simpa [transition, Nat.leRecOn_succ (le_refl n), Nat.leRecOn_self, intoUnion] using
    (DirectLimit.Ring.of_f (G := E) (f := transition E f) (Nat.le_succ n) x)

theorem unionClosed (roots : ∀ n (p : Index (E n)), ∃ x, eval₂ (f n) x p.val = 0) :
    IsAlgClosed (unionField E f) := by
  apply IsAlgClosed.of_exists_root
  intro p hm hi
  obtain ⟨n, q, rfl⟩ := descend E f p
  have hq := monic_map_iff.mp hm
  obtain ⟨x, hx⟩ := roots n ⟨q, hq, Monic.irreducible_of_irreducible_map _ _ hq hi⟩
  refine ⟨intoUnion E f (n+1) x, ?_⟩
  rw [← increasing E f n, ← Polynomial.map_map, eval_map, eval₂_at_apply, eval_map]
  exact (congrArg (intoUnion E f (n+1)) hx).trans (map_zero _)

end Chain

structure Stage where
  carrier : Type u
  [field : Field carrier]

attribute [instance] Stage.field

/-- The choice may depend on the step as well as the current field. -/
abbrev Selection := ∀ (_ : ℕ) (F : Type u) [Field F],
  {m : Ideal (MvPolynomial (Index F) F) // m.IsMaximal ∧ relations F ≤ m}

def select : Selection.{u} := fun _ F _ =>
  ⟨_, (Ideal.exists_le_maximal _ (relations_proper F)).choose_spec⟩

variable (B : Type u) [Field B] (s : Selection.{u})

def stage : ℕ → Stage.{u}
  | 0 => ⟨B⟩
  | n + 1 =>
    let F := (stage n).carrier
    let m := s n F
    letI := m.property.1
    @Stage.mk (MvPolynomial (Index F) F ⧸ m.val) (Ideal.Quotient.field m.val)

abbrev tower (n : ℕ) := (stage B s n).carrier

def embed (n : ℕ) : tower B s n →+* tower B s (n+1) :=
  algebraMap (tower B s n) (MvPolynomial (Index (tower B s n)) (tower B s n) ⧸
    (s n (tower B s n)).val)

abbrev limit := unionField (tower B s) (embed B s)

def baseMap : B →+* limit B s := intoUnion (tower B s) (embed B s) 0

theorem exercise13 :
    letI := (baseMap B s).toAlgebra
    (∀ x : limit B s, ∃ n y, intoUnion (tower B s) (embed B s) n y = x) ∧
    IsAlgClosed (limit B s) ∧
    (∀ p : B[X], (p.map (baseMap B s)).Splits) ∧
    IsAlgClosure B (algebraicClosure B (limit B s)) := by
  let := (baseMap B s).toAlgebra
  have hc : IsAlgClosed (limit B s) := by
    apply unionClosed (tower B s) (embed B s)
    intro n p
    let m := s n (tower B s n)
    let := m.property.1
    exact step_spec _ m.val m.property.2 p
  exact ⟨cover _ _, hc, fun _ => IsAlgClosed.splits _, inferInstance⟩

end AtiyahMacdonald.Chapter01.Exercises.Artin
