import TauCeti.Algebra.Lie.Sl2.IntegralLattice
import Mathlib.Data.ZMod.QuotientGroup

open TauCeti TauCeti.Sl2Std TauCeti.Associative

namespace HumphreysCh7.RankOne

variable {n : ℕ} {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]

/-- Coordinates are relative to the monomial basis of §27, Exercise 8. -/
def diagonal (d : Fin (n+1) → K) : Submodule ℤ (Sl2Std K n) where
  carrier := {v | ∀ i, ∃ z : ℤ, v i = d i * z}
  zero_mem' i := ⟨0, by simp⟩
  add_mem' := by
    intro v w hv hw i
    obtain ⟨a, ha⟩ := hv i
    obtain ⟨b, hb⟩ := hw i
    exact ⟨a+b, by rw [Sl2Std.add_apply, ha, hb, Int.cast_add, mul_add]⟩
  smul_mem' := by
    intro c v hv i
    obtain ⟨a, ha⟩ := hv i
    refine ⟨c*a, ?_⟩
    rw [← Int.cast_smul_eq_zsmul K, Sl2Std.smul_apply, ha, Int.cast_mul]
    ring

omit [CharZero K] [Algebra ℚ K] in
theorem generator (d : Fin (n+1) → K) (i : Fin (n+1)) :
    d i • basis K n i ∈ diagonal d := by
  intro j
  by_cases e : j = i
  · exact ⟨1, by simp [e]⟩
  · exact ⟨0, by simp [e]⟩

/-- Stability under the generators of the integral enveloping ring. -/
def Stable (A : Submodule ℤ (Sl2Std K n)) : Prop :=
  ∀ k : ℕ, ∀ v ∈ A, dividedPower k (raise K n) v ∈ A ∧ dividedPower k (lower K n) v ∈ A

omit [CharZero K] in
/-- Inspect both directions between each pair of weights. -/
theorem stable_iff (d : Fin (n+1) → K) :
    Stable (diagonal d) ↔ ∀ i j : Fin (n+1), i ≤ j →
      (∃ z : ℤ, (j.val.choose (j.val-i.val) : K) * d j = d i * z) ∧
      (∃ z : ℤ, ((n-i.val).choose (j.val-i.val) : K) * d i = d j * z) := by
  constructor
  · intro h i j hij
    have e : i.val + (j.val-i.val) = j.val := by omega
    have e' : j.val - (j.val-i.val) = i.val := by omega
    have e'' : n - j.val + (j.val-i.val) = n-i.val := by omega
    constructor
    · obtain ⟨z,hz⟩ := (h (j.val-i.val) _ (generator d j)).1 i
      rw [dividedPower_raise_apply, dite_eq_left (by omega), Sl2Std.smul_apply, basis_apply,
        ite_eq_left (Fin.ext e), mul_one, e] at hz
      exact ⟨z,hz⟩
    · obtain ⟨z,hz⟩ := (h (j.val-i.val) _ (generator d i)).2 j
      rw [dividedPower_lower_apply, dite_eq_left (by omega), Sl2Std.smul_apply, basis_apply,
        ite_eq_left (Fin.ext e'), mul_one, e''] at hz
      exact ⟨z,hz⟩
  · intro h k v hv
    constructor
    · intro i
      rw [dividedPower_raise_apply]
      split
      · next hi =>
          let j : Fin (n+1) := ⟨i.val+k, by omega⟩
          obtain ⟨z,hz⟩ := (h i j (by change i.val ≤ i.val+k; omega)).1
          obtain ⟨a,ha⟩ := hv j
          rw [show j.val-i.val = k by simp [j]] at hz
          refine ⟨z*a, ?_⟩
          change (j.val.choose k : K) * v j = _
          rw [ha, ← mul_assoc, hz, mul_assoc, Int.cast_mul]
      · exact ⟨0, by simp⟩
    · intro j
      rw [dividedPower_lower_apply]
      split
      · next hj =>
          let i : Fin (n+1) := ⟨j.val-k, by omega⟩
          obtain ⟨z,hz⟩ := (h i j (by change j.val-k ≤ j.val; omega)).2
          obtain ⟨a,ha⟩ := hv i
          rw [show j.val-i.val = k by dsimp [i]; omega] at hz
          refine ⟨z*a, ?_⟩
          rw [show n-j.val+k = n-i.val by dsimp [i]; omega]
          change ((n-i.val).choose k : K) * v i = _
          rw [ha, ← mul_assoc, hz, mul_assoc, Int.cast_mul]
      · exact ⟨0, by simp⟩

def Conditions (a : Fin (n+1) → ℕ) : Prop :=
  ∀ i j : Fin (n+1), i ≤ j →
    a i ∣ j.val.choose (j.val-i.val) * a j ∧
    a j ∣ (n-i.val).choose (j.val-i.val) * a i

private theorem cast_dvd (K : Type*) [Field K] [CharZero K] (a b c : ℕ) :
    (∃ z : ℤ, (a : K) * b = (c : K) * z) ↔ c ∣ a*b := by
  rw [← Int.natCast_dvd_natCast]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z, Int.cast_injective (α := K) (by push_cast; exact hz)⟩
  · rintro ⟨z,hz⟩
    exact ⟨z, by simpa using congrArg (Int.cast (R := K)) hz⟩

/-- Exercise 27.10, with signs absorbed into the generators. -/
theorem criterion (K : Type*) [Field K] [CharZero K] [Algebra ℚ K] (a : Fin (n+1) → ℕ) :
    Stable (diagonal fun i => (a i : K)) ↔ Conditions a := by
  simp only [stable_iff, cast_dvd, Conditions]

/-- The §7.2 basis has binomial coordinates in the monomial basis.
Both divisibilities reduce to counting nested subsets. -/
theorem minimal_conditions (n : ℕ) :
    Conditions (n := n) (fun i => n.choose i.val) := by
  intro i j hij
  have h : i.val ≤ j.val := hij
  have eq := Nat.choose_mul (n := n) h
  rw [Nat.choose_symm h, mul_comm (j.val.choose i.val), eq]
  refine ⟨dvd_mul_right _ _, ?_⟩
  rw [mul_comm, ← eq]
  exact dvd_mul_right _ _

theorem maximal_conditions (n : ℕ) : Conditions (n := n) (fun _ => 1) :=
  fun _ _ _ => ⟨one_dvd _, one_dvd _⟩

/-- Every normalized stable diagonal lattice lies between the two extremes. -/
theorem bounds {a : Fin (n+1) → ℕ} (h : Conditions a) (h0 : a 0 = 1)
    (i : Fin (n+1)) : a i ∣ n.choose i.val := by
  simpa [h0] using (h 0 i (Fin.zero_le _)).2

/-- The index in the free abelian group with basis w. -/
theorem minimal_index (n : ℕ) :
    (AddSubgroup.pi Set.univ (fun i : Fin (n+1) =>
      AddSubgroup.zmultiples (n.choose i.val : ℤ))).index =
        ∏ i : Fin (n+1), n.choose i.val := by
  rw [AddSubgroup.index_pi]
  simp

def four (x y z : ℕ) : Fin (4+1) → ℕ := ![1,x,y,z,1]

def allowed (x y z : ℕ) : Prop :=
  z = x ∧ ((x = 1 ∧ (y = 1 ∨ y = 3)) ∨
    (x = 2 ∧ (y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 6)) ∨ (x = 4 ∧ (y = 2 ∨ y = 6)))

private theorem small_table :
    ∀ x : Fin 5, ∀ y : Fin 7, ∀ z : Fin 5,
      Conditions (n := 4) (four x y z) ↔ allowed x y z := by
  unfold Conditions allowed
  set_option maxRecDepth 10000 in
    set_option maxHeartbeats 2000000 in
      decide

/-- Exercise 27.10. Precisely eight normalized possibilities at weight four. -/
theorem four_classification (a : Fin (4+1) → ℕ) (h : a 0 = 1) :
    Conditions (n := 4) a ↔ a 4 = 1 ∧ allowed (a 1) (a 2) (a 3) := by
  have table (h4 : a 4 = 1) (hx : a 1 ≤ 4) (hy : a 2 ≤ 6) (hz : a 3 ≤ 4) :
      Conditions (n := 4) a ↔ allowed (a 1) (a 2) (a 3) := by
    have e : a = four (a 1) (a 2) (a 3) := by
      funext i
      fin_cases i
      · exact h
      · rfl
      · rfl
      · rfl
      · exact h4
    conv => lhs; rw [e]
    exact small_table ⟨_, by omega⟩ ⟨_, by omega⟩ ⟨_, by omega⟩
  constructor
  · intro hc
    have h4 : a 4 = 1 := Nat.eq_one_of_dvd_one (bounds (n := 4) hc h 4)
    have le (i : Fin (4+1)) := Nat.le_of_dvd (Nat.choose_pos (show i.val ≤ 4 by omega))
      (bounds (n := 4) hc h i)
    exact ⟨h4, (table h4 (le 1) (le 2) (le 3)).mp hc⟩
  · rintro ⟨h4,hc⟩
    unfold allowed at hc
    exact (table h4 (by omega) (by omega) (by omega)).mpr hc

omit [CharZero K] [Algebra ℚ K] in
theorem diagonal_eq_span (d : Fin (n+1) → K) :
    diagonal d = Submodule.span ℤ (Set.range fun i => d i • basis K n i) := by
  apply le_antisymm
  · intro v hv
    choose z hz using (show ∀ i, ∃ z : ℤ, v i = d i * z from hv)
    have e : v = ∑ i, z i • (d i • basis K n i) := by
      funext j
      rw [Sl2Std.sum_apply]
      simp only [← Int.cast_smul_eq_zsmul K, Sl2Std.smul_apply, basis_apply]
      rw [Finset.sum_eq_single j]
      · simp [hz, mul_comm]
      · intro i _ hij
        simp [Ne.symm hij]
      · simp
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact generator d i

/-- The §22.2 rescaling is i! / 4^i since the Killing dual of e is f/4.
This is distinct from the monomial basis also called w in §27. -/
noncomputable def traceScale (K : Type*) [Field K] (n : ℕ) (i : Fin (n+1)) : K :=
  (i.val.factorial : K) / 4 ^ i.val * n.choose i.val

theorem exercise_26_1_first (K : Type*) [Field K] [CharZero K] [Algebra ℚ K] (n : ℕ) :
    Stable (diagonal (n := n) fun i => (n.choose i.val : K)) :=
  (criterion K _).mpr (minimal_conditions n)

theorem exercise_26_1_counterexample (K : Type*) [Field K] [CharZero K] [Algebra ℚ K] :
    Stable (diagonal (traceScale K 0)) := by
  have e : traceScale K 0 = fun i => (Nat.choose 0 i.val : K) := by
    funext i
    fin_cases i
    simp [traceScale]
  rw [e]
  exact exercise_26_1_first K 0

theorem exercise_26_1_guarded (K : Type*) [Field K] [CharZero K] [Algebra ℚ K]
    (n : ℕ) (hn : 0 < n) : ¬ Stable (diagonal (traceScale K n)) := by
  intro h
  have test := (stable_iff _).mp h
  by_cases h3 : 3 ≤ n
  · let j : Fin (n+1) := ⟨3, by omega⟩
    obtain ⟨z,hz⟩ := (test 0 j (Fin.zero_le _)).2
    have hne : (n.choose 3 : K) ≠ 0 := by exact_mod_cast (Nat.choose_pos h3).ne'
    norm_num [traceScale, j, Nat.factorial] at hz
    have he : (64 : K) = 6 * (z : K) := by
      apply mul_right_cancel₀ hne
      linear_combination 64 * hz
    have : (64 : ℤ) = 6 * z := by exact_mod_cast he
    omega
  · let j : Fin (n+1) := ⟨1, by omega⟩
    obtain ⟨z,hz⟩ := (test 0 j (Fin.zero_le _)).1
    norm_num [traceScale, j] at hz
    have he : (n : K) = 4 * (z : K) := by linear_combination 4 * hz
    have : (n : ℤ) = 4 * z := by exact_mod_cast he
    omega

end HumphreysCh7.RankOne
