module

public import AtiyahMacdonald.Chapter04Embedded
public import AtiyahMacdonald.Chapter04Polynomial
public import Mathlib.Algebra.MvPolynomial.Equiv

public section

namespace AtiyahMacdonald.Chapter04.Exercises

open MvPolynomial Ideal

variable (K : Type*) [Field K]

/-- 8. Any set of coordinate variables works, in particular the first i.
Powers are indexed by positive exponents, as in 4.2. -/
theorem exercise08 {n : ℕ} (s : Set (Fin n)) :
    let p := span (X '' s : Set (MvPolynomial (Fin n) K))
    p.IsPrime ∧ ∀ r : ℕ, r ≠ 0 → (p ^ r).IsPrimary ∧ (p ^ r).radical = p := by
  intro p
  have hp : p.IsPrime := span_X_image_isPrime ..
  refine ⟨hp, fun r hr ↦ ⟨?_, (radical_pow p hr).trans hp.radical⟩⟩
  clear hp
  unfold p
  clear p
  induction n with
  | zero =>
    have e : s = Set.univ := Set.eq_univ_of_forall fun i ↦ Fin.elim0 i
    rw [e, Set.image_univ]
    exact (maximalPower (originMaximal K _) hr).1
  | succ n ih =>
    by_cases hs : s = Set.univ
    · rw [hs, Set.image_univ]
      exact (maximalPower (originMaximal K _) hr).1
    obtain ⟨i, hi⟩ := not_forall.mp (mt Set.eq_univ_of_forall hs)
    let τ := Equiv.swap i 0
    let e := (renameEquiv K τ).trans (finSuccEquiv K n)
    let t := {j : Fin n | τ.symm j.succ ∈ s}
    have img : e.toRingEquiv '' (X '' s) =
        Polynomial.C '' (X '' t : Set (MvPolynomial (Fin n) K)) := by
      ext f
      constructor
      · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
        have nz : τ j ≠ 0 := fun h ↦ hi ((τ.injective
          (h.trans (show τ i = 0 by simp [τ]).symm)) ▸ hj)
        obtain ⟨l, hl⟩ := Fin.exists_succ_eq_of_ne_zero nz
        refine ⟨_, ⟨l, show τ.symm l.succ ∈ s by rwa [hl, Equiv.symm_apply_apply], rfl⟩, ?_⟩
        simp [e, ← hl, finSuccEquiv_X_succ]
      · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
        refine ⟨_, ⟨τ.symm j.succ, hj, rfl⟩, ?_⟩
        simp [e, finSuccEquiv_X_succ]
    let J := span (X '' s : Set (MvPolynomial (Fin (n+1)) K))
    let φ := e.toRingEquiv.toRingHom
    have eq : Ideal.map φ (J ^ r) =
        Ideal.map Polynomial.C ((span (X '' t : Set (MvPolynomial (Fin n) K))) ^ r) := by
      unfold J
      rw [Ideal.map_pow, Ideal.map_pow, Ideal.map_span, Ideal.map_span]
      exact congrArg (fun u ↦ Ideal.span u ^ r) img
    have h := (exercise07iii (ih t)).1
    rw [← eq] at h
    simpa only [Ideal.comap_map_of_bijective φ (show Function.Bijective φ from e.bijective)] using h.comap φ

end AtiyahMacdonald.Chapter04.Exercises
