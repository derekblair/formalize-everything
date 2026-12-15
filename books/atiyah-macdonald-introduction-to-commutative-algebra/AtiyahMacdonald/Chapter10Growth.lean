module

public import AtiyahMacdonald.Chapter10Samuel
public import AtiyahMacdonald.Chapter10
public import Mathlib.Analysis.Polynomial.Basic

@[expose] public section
namespace AtiyahMacdonald.Chapter10

open Filter Polynomial IsLocalRing

variable {p r : Polynomial ℚ}

private theorem leadingNonneg (h : ∀ᶠ n : ℕ in atTop, 0 ≤ p.eval (n : ℚ)) :
    0 ≤ p.leadingCoeff := by
  by_cases hz : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hz] at h ⊢
    simpa using h.exists.choose_spec
  by_contra! hn
  have ht := (p.tendsto_atBot_of_leadingCoeff_nonpos
    (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hz)) hn.le).comp
      (tendsto_natCast_atTop_atTop (R := ℚ))
  obtain ⟨n, a, b⟩ := (h.and (ht.eventually (eventually_lt_atBot 0))).exists
  exact (not_lt_of_ge a) b

theorem compareGrowth (h : ∀ᶠ n : ℕ in atTop, 0 ≤ p.eval (n : ℚ) ∧
    p.eval (n : ℚ) ≤ r.eval (n : ℚ)) :
    p.degree ≤ r.degree ∧ (p.degree = r.degree → p.leadingCoeff ≤ r.leadingCoeff) := by
  have hp := leadingNonneg (h.mono fun _ a => a.1)
  have hr : 0 ≤ (r - p).leadingCoeff := leadingNonneg (by
    filter_upwards [h] with n hn
    rw [eval_sub]
    exact sub_nonneg.mpr hn.2)
  constructor
  · by_contra! e
    rw [leadingCoeff_sub_of_degree_lt' e] at hr
    have := leadingCoeff_eq_zero.mp (le_antisymm (neg_nonneg.mp hr) hp)
    simp [this] at e
  · intro eq
    by_contra! lt
    rw [leadingCoeff_sub_of_degree_eq eq.symm lt.ne] at hr
    exact (not_le_of_gt lt) (sub_nonneg.mp hr)

theorem shiftDegree (p : Polynomial ℚ) (k : ℕ) :
    (p.comp (X + C (k : ℚ))).degree = p.degree ∧
    (p.comp (X + C (k : ℚ))).leadingCoeff = p.leadingCoeff := by
  rw [degree_comp (by rw [degree_X_add_C]; decide), leadingCoeff_comp (by rw [natDegree_X_add_C]; decide),
    degree_X_add_C, leadingCoeff_X_add_C, one_pow, mul_one, mul_one]
  exact ⟨rfl, rfl⟩

theorem compareShift (k : ℕ) (h : ∀ᶠ n : ℕ in atTop,
    0 ≤ p.eval (n : ℚ) ∧ p.eval (n : ℚ) ≤ r.eval ((n+k : ℕ) : ℚ)) :
    p.degree ≤ r.degree ∧ (p.degree = r.degree → p.leadingCoeff ≤ r.leadingCoeff) := by
  have e := compareGrowth (p := p) (r := r.comp (X + C (k : ℚ))) (by
    filter_upwards [h] with n hn
    rw [eval_comp, Polynomial.eval_add, eval_X, eval_C, ← Nat.cast_add]
    exact hn)
  rwa [(shiftDegree r k).1, (shiftDegree r k).2] at e

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

theorem colengthAnti {U V : Submodule A M} (h : U ≤ V) (hu : IsFiniteLength A (M ⧸ U)) :
    (colength V : ℚ) ≤ (colength U : ℚ) := by
  unfold colength
  exact_mod_cast ENat.toNat_le_toNat (Module.length_le_of_surjective _
    (Submodule.factor_surjective h)) (Module.length_ne_top_iff.mpr hu)

theorem colengthNonneg (U : Submodule A M) : (0 : ℚ) ≤ colength U := by
  unfold colength
  positivity

variable [IsNoetherianRing A] [IsLocalRing A] [Module.Finite A M] {q : Ideal A}

/-- 11.4(iii). -/
theorem filtrationInvariance (hq : q.radical = maximalIdeal A)
    {F G : q.Filtration M} (hF : F.N 0 = ⊤) (hG : G.N 0 = ⊤)
    (sf : F.Stable) (sg : G.Stable) (hp : Represents F p) (hr : Represents G r) :
    p.degree = r.degree ∧ p.leadingCoeff = r.leadingCoeff := by
  obtain ⟨k, h⟩ := sf.bounded_difference sg (hF.trans hG.symm)
  have t : Tendsto (fun n : ℕ => n+k) atTop atTop := tendsto_atTop_mono
    (fun n => Nat.le_add_right n k) tendsto_id
  have l := compareShift (p := p) (r := r) k (by
    filter_upwards [hp, t.eventually hr] with n hn hm
    rw [hn, hm]
    exact ⟨colengthNonneg _, colengthAnti (h n).2 (filtrationLength hq G hG _)⟩)
  have u := compareShift (p := r) (r := p) k (by
    filter_upwards [hr, t.eventually hp] with n hn hm
    rw [hn, hm]
    exact ⟨colengthNonneg _, colengthAnti (h n).1 (filtrationLength hq F hF _)⟩)
  have eq := le_antisymm l.1 u.1
  exact ⟨eq, le_antisymm (l.2 eq) (u.2 eq.symm)⟩

def Characteristic (q : Ideal A) (p : Polynomial ℚ) : Prop :=
  ∀ᶠ n : ℕ in atTop, p.eval (n : ℚ) = (colength (q ^ n) : ℚ)

theorem powerLength (hq : q.radical = maximalIdeal A) (n : ℕ) :
    IsFiniteLength A (A ⧸ q ^ n) := by
  have e := filtrationLength hq (q.stableFiltration (⊤ : Ideal A)) (by simp [Ideal.stableFiltration]) n
  have eq : (q.stableFiltration (⊤ : Ideal A)).N n = q ^ n := Ideal.mul_top _
  rwa [eq] at e

theorem maxRadical (A : Type*) [CommRing A] [IsLocalRing A] :
    (maximalIdeal A).radical = maximalIdeal A := Ideal.IsPrime.radical inferInstance

/-- 11.6. -/
theorem degreeInvariance (hq : q.radical = maximalIdeal A) (hp : Characteristic q p)
    (hr : Characteristic (maximalIdeal A) r) : p.degree = r.degree := by
  obtain ⟨j, hj⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hq.ge
    (maximalIdeal A).fg_of_isNoetherianRing
  let k := j+1
  have hk : maximalIdeal A ^ k ≤ q := (Ideal.pow_le_pow_right (Nat.le_succ j)).trans hj
  have t : Tendsto (fun n : ℕ => k*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by unfold k; omega)) tendsto_id
  have l := compareGrowth (p := p) (r := r.comp (C (k : ℚ) * X)) (by
    filter_upwards [hp, t.eventually hr] with n hn hm
    rw [hn, eval_comp, Polynomial.eval_mul, eval_C, eval_X, ← Nat.cast_mul, hm]
    refine ⟨colengthNonneg _, colengthAnti ?_ (powerLength (maxRadical A) _)⟩
    rw [pow_mul]
    exact Ideal.pow_right_mono hk _)
  have eq : (C (k : ℚ) * X).degree = 1 := by
    rw [degree_mul, degree_C (by positivity), degree_X, zero_add]
  rw [degree_comp (by rw [eq]; decide), eq, mul_one] at l
  refine le_antisymm l.1 (compareGrowth ?_).1
  filter_upwards [hp, hr] with n hn hm
  rw [hn, hm]
  exact ⟨colengthNonneg _, colengthAnti (Ideal.pow_right_mono
    (Ideal.le_radical.trans hq.le) n) (powerLength hq n)⟩

end AtiyahMacdonald.Chapter10
