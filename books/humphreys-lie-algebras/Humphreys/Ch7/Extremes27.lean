import Humphreys.Ch7.Intermediate27

open TauCeti TauCeti.Sl2Std TauCeti.Associative

namespace HumphreysCh7.RankOne

attribute [local instance] TauCeti.moduleNNRat

variable {K : Type*} [Field K] [CharZero K] [Algebra ℚ K] {n : ℕ}
  {A : Submodule ℤ (Sl2Std K n)}

/-- The Cartan generators used below are in the integral form by Corollary 26.2. -/
def CartanStable (A : Submodule ℤ (Sl2Std K n)) : Prop :=
  ∀ k : ℕ, ∀ v ∈ A, Ring.choose (diag K n) k v ∈ A

omit [CharZero K] in
private theorem shifted (hc : CartanStable A) (k : ℕ) {v} (hv : v ∈ A) :
    ∃ w ∈ A, ∀ i : Fin (n+1), w i = ((2*(n-i.val)).choose k : K) * v i := by
  refine ⟨∑ ij ∈ Finset.antidiagonal k, (Ring.choose (n : ℤ) ij.2) •
    (Ring.choose (diag K n) ij.1 v),
    A.sum_mem (fun ij _ => A.smul_mem _ (hc _ _ hv)), ?_⟩
  intro i
  have eq : ((2*(n-i.val) : ℕ) : K) = ((n : K) - 2 * i.val) + ((n : ℤ) : K) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [Sl2Std.sum_apply, ← Ring.choose_natCast, eq, Ring.add_choose_eq _ (Commute.all _ _),
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij _
  rw [← Int.cast_smul_eq_zsmul K, Sl2Std.smul_apply, ringChoose_diag_apply,
    TauCeti.Ring.choose_intCast]
  ring

theorem coordinate_mem (hc : CartanStable A) (i : Fin (n+1)) {v} (hv : v ∈ A) :
    v i • basis K n i ∈ A := by
  have elim (s : Finset (Fin (n+1))) :
      ∃ w ∈ A, w i = v i ∧ ∀ j ∈ s, j ≠ i → w j = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨v,hv,rfl,by simp⟩
    | @insert j s _ ih =>
      obtain ⟨w,hw,hi,hs⟩ := ih
      by_cases e : j = i
      · subst j
        exact ⟨w,hw,hi,by simpa using hs⟩
      rcases lt_or_gt_of_ne e with h|h
      · obtain ⟨u,hu,he⟩ := shifted hc (2*(n-j.val)) hw
        refine ⟨w-u,A.sub_mem hw hu,?_,?_⟩
        · simp [he, Nat.choose_eq_zero_of_lt (show 2*(n-i.val) < 2*(n-j.val) by omega), hi]
        · intro l hl hl'
          rcases Finset.mem_insert.mp hl with rfl|hl
          · simp [he]
          · simp [he,hs l hl hl']
      · obtain ⟨u,hu,he⟩ := shifted hc (2*(n-i.val)) hw
        refine ⟨u,hu,by simp [he,hi],?_⟩
        intro l hl hl'
        rcases Finset.mem_insert.mp hl with rfl|hl
        · rw [he, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
        · simp [he,hs l hl hl']
  obtain ⟨w,hw,hi,hs⟩ := elim Finset.univ
  convert hw using 1
  funext j
  by_cases e : j = i
  · simp [e,hi]
  · simp [e,hs j (Finset.mem_univ _) e]

/-- Normalize by the intersection with the highest weight line. -/
def Normalized (A : Submodule ℤ (Sl2Std K n)) : Prop :=
  basis K n 0 ∈ A ∧ ∀ c : K, c • basis K n 0 ∈ A → ∃ z : ℤ, c = z

theorem extremes (hs : Stable A) (hc : CartanStable A) (ht : Normalized A) :
    diagonal (n := n) (fun i => (n.choose i.val : K)) ≤ A ∧
    A ≤ diagonal (n := n) (fun _ => (1 : K)) := by
  constructor
  · rw [diagonal_eq_span, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    have e := coordinate_mem hc i (hs i.val _ ht.1).2
    rw [dividedPower_lower_apply, dite_eq_left le_rfl, Nat.sub_add_cancel (by omega),
      basis_apply, ite_eq_left (by ext; simp), mul_one] at e
    exact e
  · intro v hv i
    have e := coordinate_mem hc 0 (hs i.val v hv).1
    rw [dividedPower_raise_apply, dite_eq_left (by simp; omega)] at e
    simpa using ht.2 _ e


omit [CharZero K] [Algebra ℚ K] in
private theorem cyclic_coordinate (i : Fin (n+1)) :
    ∃ a : ℕ, ∀ z : ℤ, (z : K) • basis K n i ∈ A ↔ (a : ℤ) ∣ z := by
  let S : AddSubgroup ℤ :=
    { carrier := {z | (z : K) • basis K n i ∈ A}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        simp only [Set.mem_ofPred_eq, Int.cast_add, add_smul]
        exact A.add_mem hx hy
      neg_mem' := by
        intro x hx
        simp only [Set.mem_ofPred_eq, Int.cast_neg, neg_smul]
        exact A.neg_mem hx }
  obtain ⟨a,ha⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq S).mp inferInstance
  refine ⟨a.natAbs,fun z => ?_⟩
  change z ∈ S ↔ _
  rw [← Int.mem_zmultiples_iff, Int.zmultiples_natAbs, ha]

omit [Algebra ℚ K] in
theorem diagonal_basis (a : Fin (n+1) → ℕ) (hp : ∀ i, 0 < a i) :
    LinearIndependent ℤ (fun i => (a i : K) • basis K n i) ∧
    Submodule.span ℤ (Set.range fun i => (a i : K) • basis K n i) =
      diagonal (fun i => (a i : K)) := by
  let u : Fin (n+1) → Kˣ := fun i => Units.mk0 (a i : K) (by exact_mod_cast (hp i).ne')
  exact ⟨((basis K n).linearIndependent.units_smul u).restrict_scalars' ℤ,
    (diagonal_eq_span _).symm⟩

/-- Exercise 27.9. Extract the positive diagonal generators from an arbitrary
normalized invariant lattice, without assuming it has a weight basis. -/
theorem intermediate_basis (hs : Stable A) (hc : CartanStable A) (ht : Normalized A) :
    ∃ a : Fin (n+1) → ℕ, a 0 = 1 ∧ (∀ i, 0 < a i) ∧ Conditions a ∧
      A = diagonal (fun i => (a i : K)) := by
  choose a ha using fun i => cyclic_coordinate (A := A) i
  have h0 : a 0 = 1 := by
    have h := (ha 0 1).mp (by simpa using ht.1)
    exact Nat.eq_one_of_dvd_one (by exact_mod_cast h)
  have e : A = diagonal (fun i => (a i : K)) := by
    apply le_antisymm
    · intro v hv i
      obtain ⟨z,hz⟩ := (extremes hs hc ht).2 hv i
      rw [one_mul] at hz
      have h := coordinate_mem hc i hv
      rw [hz] at h
      obtain ⟨m,hm⟩ := (ha i z).mp h
      exact ⟨m,by rw [hz,hm,Int.cast_mul,Int.cast_natCast]⟩
    · rw [diagonal_eq_span, Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      simpa using (ha i (a i)).mpr dvd_rfl
  have cond := (criterion K a).mp (e ▸ hs)
  exact ⟨a,h0,fun i => Nat.pos_of_dvd_of_pos (bounds cond h0 i)
    (Nat.choose_pos (by omega)),cond,e⟩

omit [Algebra ℚ K] in
omit [CharZero K] in
theorem ordinary_action (i : Fin n) :
    raise K n (basis K n i.succ) = ((i.val+1 : ℕ) : K) • basis K n i.castSucc ∧
    lower K n (basis K n i.castSucc) = ((n-i.val : ℕ) : K) • basis K n i.succ ∧
    diag K n (basis K n i.succ) = ((n : K) - 2 * i.succ.val) • basis K n i.succ := by
  refine ⟨?_,?_,diag_basis _⟩
  · rw [raise_basis]
    rfl
  · rw [lower_basis _ (by simp), Nat.cast_sub (by omega)]
    rfl

end HumphreysCh7.RankOne
