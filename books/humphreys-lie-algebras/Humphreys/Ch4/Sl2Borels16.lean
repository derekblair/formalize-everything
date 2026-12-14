/-
Copyright (c) 2026 Formalize Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Humphreys.Ch4.Sl2Automorphisms16
import Humphreys.Ch4.BorelSubalgebras16
import Humphreys.Ch4.EngelSubalgebras15
import Mathlib.Algebra.Lie.LieTheorem

/-! # Borel conjugacy in rank one (Humphreys, Exercise 16.4)

Lie's theorem supplies a common eigenline in the natural two-dimensional module.
Two distinct eigenlines give opposite triangular subalgebras. In this basis a
single Weyl representative interchanges them.
-/

open LieAlgebra LieAlgebra.SpecialLinear Matrix Module HumphreysCh1
open scoped Matrix

noncomputable section
namespace HumphreysCh4.Sl2

variable {F : Type*} [Field F]
private abbrev S (F : Type*) [Field F] := sl (Fin 2) F

/-- The stabilizer of the first coordinate line in the natural module. -/
def upper (F : Type*) [Field F] : LieSubalgebra F (S F) where
  carrier := {a | a.1 1 0 = 0}
  add_mem' := by intro a b ha hb; exact add_eq_zero_iff_eq_neg.mpr (by simp_all)
  zero_mem' := rfl
  smul_mem' := by intro c a ha; change c * a.1 1 0 = 0; rw [ha, mul_zero]
  lie_mem' := by
    intro a b ha hb
    change (a.1 * b.1 - b.1 * a.1) 1 0 = 0
    change a.1 1 0 = 0 at ha
    change b.1 1 0 = 0 at hb
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]

private def strictUpper (F : Type*) [Field F] : LieSubalgebra F (S F) where
  carrier := {a | a.1 1 0 = 0 ∧ a.1 0 0 = 0}
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    change a.1 1 0 + b.1 1 0 = 0 ∧ a.1 0 0 + b.1 0 0 = 0
    simp [ha, hb, ha', hb']
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := by
    rintro c a ⟨ha, ha'⟩
    exact ⟨by change c * _ = _; rw [ha, mul_zero], by change c * _ = _; rw [ha', mul_zero]⟩
  lie_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    change (a.1 * b.1 - b.1 * a.1) 1 0 = 0 ∧ (a.1 * b.1 - b.1 * a.1) 0 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb, ha', hb']

private lemma upper_solvable : IsSolvable (upper F) := by
  have : IsLieAbelian (strictUpper F) := ⟨fun a b => by
    have ha := a.2
    have hb := b.2
    change a.1.1 1 0 = 0 ∧ a.1.1 0 0 = 0 at ha
    change b.1.1 1 0 = 0 ∧ b.1.1 0 0 = 0 at hb
    have tr (v : strictUpper F) (h : v.1.1 0 0 = 0) : v.1.1 1 1 = 0 := by
      have hv := v.1.2
      change v.1.1.trace = 0 at hv
      simpa [Matrix.trace, Fin.sum_univ_two, h] using hv
    apply Subtype.ext; apply Subtype.ext; ext i j
    change (a.1.1 * b.1.1 - b.1.1 * a.1.1) i j = 0
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2, hb.1, hb.2, tr a ha.2, tr b hb.2]⟩
  apply isSolvable_of_derived_le (upper F) (strictUpper F)
  intro u hu
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu
  induction hu using Submodule.span_induction with
  | zero => exact (strictUpper F).zero_mem
  | add _ _ _ _ ha hb => exact (strictUpper F).add_mem ha hb
  | smul c _ _ h => exact (strictUpper F).smul_mem c h
  | mem z hz =>
    obtain ⟨a, _, b, _, rfl⟩ := hz
    have ha : a.1.1 1 0 = 0 := a.2
    have hb : b.1.1 1 0 = 0 := b.2
    change (a.1.1 * b.1.1 - b.1.1 * a.1.1) 1 0 = 0 ∧
      (a.1.1 * b.1.1 - b.1.1 * a.1.1) 0 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb, mul_comm]

private def upperCoords : upper F ≃ₗ[F] (Fin 2 → F) where
  toFun a := ![a.1.1 0 0, a.1.1 0 1]
  invFun v := ⟨⟨!![v 0, v 1; 0, -v 0], by change Matrix.trace (!![v 0, v 1; 0, -v 0]) = 0; simp [Matrix.trace]⟩, rfl⟩
  left_inv a := by
    apply Subtype.ext; apply (sl2CoordEquiv F).injective
    ext i; fin_cases i
    · rfl
    · rfl
    · exact a.2.symm
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' a b := by ext i; fin_cases i <;> rfl
  map_smul' c a := by ext i; fin_cases i <;> rfl

/-- Every Borel stabilizes a line in the natural representation. The displayed
equation eliminates its eigenvalue in homogeneous coordinates. -/
private lemma eigenline [CharZero F] [IsAlgClosed F] (B : LieSubalgebra F (S F))
    (hB : IsBorelSubalgebra B) :
    ∃ u v : F, (u ≠ 0 ∨ v ≠ 0) ∧ ∀ a ∈ B,
      a.1 1 0 * u^2 - 2 * a.1 0 0 * u*v - a.1 0 1 * v^2 = 0 := by
  have := hB.1
  obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable F B (Fin 2 → F)
  obtain ⟨w, hw⟩ := exists_ne (0 : LieModule.weightSpace (Fin 2 → F) χ)
  refine ⟨w.1 0, w.1 1, ?_, fun a ha => ?_⟩
  · by_contra! h
    apply hw; apply Subtype.ext; ext i; fin_cases i <;> tauto
  · have he := (LieModule.mem_weightSpace (χ : B → F) w.1).mp w.2 (⟨a, ha⟩ : B)
    change a.1 *ᵥ w.1 = χ ⟨a, ha⟩ • w.1 at he
    have e0 := congrFun he 0
    have e1 := congrFun he 1
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at e0 e1
    have ht : a.1 0 0 + a.1 1 1 = 0 := by
      have h := a.2
      change a.1.trace = 0 at h
      simpa [Matrix.trace, Fin.sum_univ_two] using h
    linear_combination (w.1 0)*e1 - (w.1 1)*e0 - (w.1 0*w.1 1)*ht

variable [CharZero F] [IsAlgClosed F]

private abbrev move (g : autGroup F (S F)) (B : LieSubalgebra F (S F)) :=
  B.map (autGroupToLieEquiv g).toLieHom

omit [CharZero F] [IsAlgClosed F] in
private lemma move_eq_upper {B : LieSubalgebra F (S F)} (hB : IsBorelSubalgebra B)
    (g : autGroup F (S F)) (h : ∀ p t q, vec p t q ∈ B →
      autGroupToLieEquiv g (vec p t q) ∈ upper F) : move g B = upper F :=
  (isBorelSubalgebra_map_equiv _ hB).2 _ upper_solvable (by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨p, t, q, rfl⟩ := exists_vec a
    exact h p t q ha)

private lemma conjugate_upper (B : LieSubalgebra F (S F)) (hB : IsBorelSubalgebra B) :
    ∃ g ∈ elementaryAutGroup F (S F), move g B = upper F := by
  obtain ⟨u,v, huv, line⟩ := eigenline B hB
  by_cases hu : u = 0
  · subst u
    have hv := huv.resolve_left (not_not.mpr rfl)
    refine ⟨wAut 1, w_mem _, move_eq_upper hB _ (fun p t q h => ?_)⟩
    have eq := line _ h
    change q * 0^2 - 2*t*0*v - p*v^2 = 0 at eq
    have hp : p = 0 := by simpa [hv] using eq
    rw [w_act 1 one_ne_zero]
    change -(1⁻¹ : F)^2 * p = 0
    simp [hp]
  · refine ⟨yAut (-v/u), y_mem _, move_eq_upper hB _ (fun p t q h => ?_)⟩
    have eq := line _ h
    change q*u^2 - 2*t*u*v - p*v^2 = 0 at eq
    rw [y_act]
    change q + 2*(-v/u)*t - (-v/u)^2*p = 0
    field_simp
    linear_combination eq

private lemma finrank_borel (B : LieSubalgebra F (S F)) (hB : IsBorelSubalgebra B) :
    finrank F B = 2 := by
  obtain ⟨g, _, hg⟩ := conjugate_upper B hB
  calc
    _ = finrank F (move g B) := (finrank_map_autGroup B g).symm
    _ = 2 := by rw [hg, upperCoords.finrank_eq]; simp

omit [CharZero F] [IsAlgClosed F] in
private lemma upper_mem (p t q : F) : vec p t q ∈ upper F ↔ q = 0 := Iff.rfl

private abbrev lower (F : Type*) [Field F] [CharZero F] [IsAlgClosed F] :=
  move (wAut (1 : F)) (upper F)

private lemma lower_mem (p t q : F) : vec p t q ∈ lower F ↔ p = 0 := by
  constructor
  · rintro ⟨a, ha, eq⟩
    obtain ⟨r,s,k,rfl⟩ := exists_vec a
    change autGroupToLieEquiv (wAut 1) (vec r s k) = vec p t q at eq
    rw [w_act 1 one_ne_zero, vec_ext] at eq
    rw [(upper_mem _ _ _).mp ha] at eq
    simpa using eq.1.symm
  · rintro rfl
    refine ⟨vec (-q) (-t) 0, rfl, ?_⟩
    change autGroupToLieEquiv (wAut 1) _ = _
    rw [w_act 1 one_ne_zero, vec_ext]
    simp

/-- Once one Borel is upper triangular, an upper unipotent change of basis
takes a distinct Borel to the lower triangular subalgebra. -/
private lemma opposite (B : LieSubalgebra F (S F)) (hB : IsBorelSubalgebra B)
    (hne : B ≠ upper F) :
    ∃ c : F, move (xAut c) (upper F) = upper F ∧ move (xAut c) B = lower F := by
  obtain ⟨u,v, huv, line⟩ := eigenline B hB
  have hv : v ≠ 0 := by
    rintro rfl
    have hu := huv.resolve_right (not_not.mpr rfl)
    apply hne
    apply hB.2 _ upper_solvable
    intro a ha
    specialize line a ha
    change a.1 1 0 = 0
    simpa [hu] using line
  let c := -u/v
  refine ⟨c, ?_, ?_⟩
  · have incl : move (xAut c) (upper F) ≤ upper F := by
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨p,t,q,rfl⟩ := exists_vec a
      change autGroupToLieEquiv (xAut c) _ ∈ _
      rw [x_act]
      exact ha
    apply LieSubalgebra.toSubmodule_injective
    exact Submodule.eq_of_le_of_finrank_eq incl (finrank_map_autGroup _ _)
  · have hsol : IsSolvable (lower F) :=
      (solvable_iff_equiv_solvable (R := F) ((autGroupToLieEquiv (wAut 1)).lieSubalgebraMap
        (upper F))).mp upper_solvable
    apply (isBorelSubalgebra_map_equiv _ hB).2 _ hsol
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨p,t,q,rfl⟩ := exists_vec a
    change autGroupToLieEquiv (xAut c) _ ∈ _
    rw [x_act, lower_mem]
    have eq := line _ ha
    change q*u^2 - 2*t*u*v - p*v^2 = 0 at eq
    dsimp [c]
    field_simp
    linear_combination -eq

private lemma standard_intersection :
    (upper F ⊓ lower F).IsCartanSubalgebra ∧ finrank F (upper F ⊓ lower F : LieSubalgebra F (S F)) = 1 := by
  let H := upper F ⊓ lower F
  have mem (p t q : F) : vec p t q ∈ H ↔ q = 0 ∧ p = 0 :=
    and_congr (upper_mem _ _ _) (lower_mem _ _ _)
  have canon (z : H) : z.1 = vec 0 (z.1.1 0 0) 0 := by
    obtain ⟨p,t,q,e⟩ := exists_vec z.1
    obtain ⟨hq,hp⟩ := (mem _ _ _).mp (e ▸ z.2)
    subst p; subst q
    rw [e]; rfl
  let coord : H ≃ₗ[F] F :=
    { toFun := fun z => z.1.1 0 0
      invFun := fun t => ⟨vec 0 t 0, (mem _ _ _).mpr ⟨rfl, rfl⟩⟩
      left_inv := fun z => Subtype.ext (canon z).symm
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : IsLieAbelian H := ⟨fun a b => by
    apply Subtype.ext
    change ⁅a.1,b.1⁆ = 0
    rw [canon a,canon b,vec_lie]
    simp [vec_zero]⟩
  refine ⟨⟨inferInstanceAs (LieRing.IsNilpotent H), le_antisymm ?_ (LieSubalgebra.le_normalizer H)⟩,
    coord.finrank_eq.trans (Module.finrank_self F)⟩
  intro a ha
  obtain ⟨p,t,q,rfl⟩ := exists_vec a
  have h := (LieSubalgebra.mem_normalizer_iff H _).mp ha (vec 0 1 0)
    ((mem _ _ _).mpr ⟨rfl,rfl⟩)
  rw [vec_lie,mem] at h
  apply (mem _ _ _).mpr
  simpa [two_ne_zero] using h

/-- **Exercise 16.4** (Humphreys p. 87). Every Borel of sl₂ is a plane.
Distinct Borels meet in a one-dimensional Cartan. One Weyl representative
in a basis adapted to the pair interchanges them, eliminating the induction
on intersections in the general proof. -/
theorem exercise_16_4 {F : Type*} [Field F] [CharZero F] [IsAlgClosed F] :
    finrank F (sl (Fin 2) F) = 3 ∧
    (∀ B : LieSubalgebra F (sl (Fin 2) F), IsBorelSubalgebra B → finrank F B = 2) ∧
    ∀ B C : LieSubalgebra F (sl (Fin 2) F), IsBorelSubalgebra B → IsBorelSubalgebra C →
      B ≠ C → (B ⊓ C).IsCartanSubalgebra ∧ finrank F (B ⊓ C : LieSubalgebra F _) = 1 ∧
        ∃ k ∈ elementaryAutGroup F (sl (Fin 2) F),
          k⁻¹ * wAut (1 : F) * k ∈ elementaryAutGroup F (sl (Fin 2) F) ∧
          B.map (autGroupToLieEquiv (k⁻¹ * wAut (1 : F) * k)).toLieHom = C := by
  refine ⟨(sl2CoordEquiv F).finrank_eq.trans (by simp), finrank_borel, ?_⟩
  intro B C hB hC hne
  obtain ⟨g,hg,b⟩ := conjugate_upper B hB
  have neq : move g C ≠ upper F := by
    intro e
    apply hne
    have eq := congrArg (move g⁻¹) (b.trans e.symm)
    simpa only [move, ← map_autGroup_mul, inv_mul_cancel, map_autGroup_one] using eq
  obtain ⟨c,h1,h2⟩ := opposite (move g C) (isBorelSubalgebra_map_equiv _ hC) neq
  let k := xAut c * g
  have hk : k ∈ elementaryAutGroup F _ := mul_mem (x_mem c) hg
  have eb : move k B = upper F := by
    exact (map_autGroup_mul _ _ _).trans ((congrArg (move (xAut c)) b).trans h1)
  have ec : move k C = lower F := (map_autGroup_mul _ _ _).trans h2
  have ei : move k (B ⊓ C) = upper F ⊓ lower F :=
    (map_autGroup_inf _ _ _).trans (congrArg₂ (· ⊓ ·) eb ec)
  have H := standard_intersection (F := F)
  refine ⟨(isCartanSubalgebra_map_equiv (autGroupToLieEquiv k) _).mpr (show (move k (B ⊓ C)).IsCartanSubalgebra by rw [ei]; exact H.1),
    (finrank_map_autGroup _ _).symm.trans ((congrArg (fun K : LieSubalgebra F (S F) =>
      finrank F K) ei).trans H.2), k, hk, mul_mem (mul_mem (inv_mem hk) (w_mem _)) hk, ?_⟩
  rw [mul_assoc, map_autGroup_mul, (map_autGroup_inv_eq_iff _ _ _), map_autGroup_mul]
  rw [show B.map _ = upper F from eb, show C.map _ = lower F from ec]

end HumphreysCh4.Sl2
