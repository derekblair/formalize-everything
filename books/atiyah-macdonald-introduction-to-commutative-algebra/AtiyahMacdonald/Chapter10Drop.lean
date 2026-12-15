module

public import AtiyahMacdonald.Chapter10Growth

@[expose] public section

namespace AtiyahMacdonald.Chapter10
open Filter Polynomial IsLocalRing
variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  {q : Ideal A} {p r : Polynomial ℚ}

/-- Characteristic polynomial of a finite module for the power filtration. -/
def Samuel (q : Ideal A) (M : Type*) [AddCommGroup M] [Module A M] (p : Polynomial ℚ) : Prop :=
  ∀ᶠ n : ℕ in atTop, p.eval (n : ℚ) = (colength (q ^ n • (⊤ : Submodule A M)) : ℚ)

theorem quotientSamuel (N : Submodule A M) :
    Samuel q (M ⧸ N) p ↔ ∀ᶠ n : ℕ in atTop,
      p.eval (n : ℚ) = (colength (N ⊔ q ^ n • (⊤ : Submodule A M)) : ℚ) := by
  unfold Samuel colength
  apply eventually_congr
  filter_upwards with n
  have e := (Submodule.quotientQuotientEquivQuotientSup N (q ^ n • ⊤)).length_eq
  rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ] at e
  rw [e]

variable [IsNoetherianRing A] [IsLocalRing A] [Module.Finite A M]

theorem samuelExists (hq : q.radical = maximalIdeal A)
    (M : Type*) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    ∃ p, Samuel q M p := by
  obtain ⟨p, h, _⟩ := filtrationPolynomial hq (q.stableFiltration (⊤ : Submodule A M))
    (by simp [Ideal.stableFiltration]) (q.stableFiltration_stable _)
  exact ⟨p, h⟩

theorem finitePower (hq : q.radical = maximalIdeal A) (n : ℕ) :
    IsFiniteLength A (M ⧸ q ^ n • (⊤ : Submodule A M)) :=
  filtrationLength hq (q.stableFiltration (⊤ : Submodule A M))
    (by simp [Ideal.stableFiltration]) n

/-- 11.8, allowing any further quotient of M/xM. The zero module gives
the exceptional alternative because the source assigns degree −1 to zero. -/
theorem degreeDrop (hq : q.radical = maximalIdeal A) (f : M →ₗ[A] M)
    (hf : Function.Injective f) (N : Submodule A M) (hn : f.range ≤ N)
    (hp : Samuel q M p) (hr : Samuel q (M ⧸ N) r) :
    r.degree < p.degree ∨ (p = 0 ∧ r = 0) := by
  let V := fun n : ℕ => q ^ n • (⊤ : Submodule A M)
  have fin (n : ℕ) : IsFiniteLength A (M ⧸ V n) := finitePower hq n
  obtain ⟨k, hk⟩ := q.exists_pow_inf_eq_pow_smul f.range
  have bound (n : ℕ) : (V (n+k)).comap f ≤ V n := by
    apply (Submodule.map_le_map_iff_of_injective hf _ _).mp
    unfold V
    rw [Submodule.map_comap_eq, inf_comm, hk (n+k) (by omega),
      Nat.add_sub_cancel, Submodule.map_smul'', Submodule.map_top]
    exact smul_mono_right _ inf_le_right
  let g := p.comp (X + C (k : ℚ))
  let t : ℕ → ℕ := fun n => n+k
  have ht : Tendsto t atTop atTop := tendsto_atTop_mono
    (fun n => Nat.le_add_right n k) tendsto_id
  have le : r.degree ≤ (g - p).degree := by
    rw [← (shiftDegree r k).1]
    apply (compareGrowth ?_).1
    filter_upwards [hp, ht.eventually hp, ht.eventually ((quotientSamuel N).mp hr)] with n e a b
    unfold g
    rw [eval_sub, eval_comp, eval_comp, Polynomial.eval_add, eval_C, eval_X, ← Nat.cast_add, e, a, b]
    refine ⟨colengthNonneg _, ?_⟩
    have inc : V (t n) ≤ (V (t n)).comap f := Submodule.map_le_iff_le_comap.mp (by
      unfold V
      rw [Submodule.map_smul'']
      exact smul_mono_right _ le_top)
    have fk := (fin (t n)).of_surjective (Submodule.factor_surjective inc)
    have d := colengthDifference ⊤ (V (t n)) f (fin _) (by rw [top_inf_eq]; exact fk)
    rw [Submodule.map_top, top_inf_eq, show colength (⊤ : Submodule A M) = 0 by simp [colength],
      sub_zero] at d
    have l := colengthAnti (bound n) fk
    have u := colengthAnti (show V (t n) ⊔ f.range ≤ N ⊔ V (t n) from
      sup_le le_sup_right (hn.trans le_sup_left))
      ((fin _).of_surjective (Submodule.factor_surjective le_sup_left))
    change (colength (N ⊔ V (t n)) : ℚ) ≤ colength (V (t n)) - (colength (V n) : ℚ)
    have d' := congrArg (Int.cast : ℤ → ℚ) d
    rw [Int.cast_sub] at d'
    linarith
  by_cases hz : p = 0
  · right
    simp [g, hz] at le
    exact ⟨hz, le⟩
  · have e := shiftDegree p k
    exact Or.inl (le.trans_lt ((degree_sub_lt_left e.1
      (fun he => hz (degree_eq_bot.mp (e.1.symm.trans (by rw [he, degree_zero])))) e.2).trans_eq e.1))

/-- The literal strict drop in 11.8 holds for a nonzero module. -/
theorem regularModuleDrop [Nontrivial M] (hq : q.radical = maximalIdeal A) (x : A)
    (hx : IsSMulRegular M x) (hp : Samuel q M p)
    (hr : Samuel q (M ⧸ LinearMap.range (x • (LinearMap.id : M →ₗ[A] M))) r) :
    r.degree < p.degree := by
  let f : M →ₗ[A] M := x • LinearMap.id
  refine (degreeDrop hq f hx f.range le_rfl hp hr).resolve_right ?_
  rintro ⟨hz, _⟩
  obtain ⟨n, e, hn⟩ := (hp.and (eventually_gt_atTop 0)).exists
  rw [hz, eval_zero, colength] at e
  have l := (ENat.toNat_eq_zero.mp (show
    (Module.length A (M ⧸ q ^ n • (⊤ : Submodule A M))).toNat = 0 by exact_mod_cast e.symm)).resolve_right
    (Module.length_ne_top_iff.mpr (finitePower hq n))
  have sub := Module.length_eq_zero_iff.mp l
  have htop : q ^ n • (⊤ : Submodule A M) = ⊤ := by
    by_contra h
    exact (not_nontrivial_iff_subsingleton.mpr sub) (Submodule.Quotient.nontrivial_iff.mpr h)
  exact top_ne_bot (Submodule.eq_bot_of_le_smul_of_le_jacobson (q ^ n) (⊤ : Submodule A M)
    (IsNoetherian.noetherian _) htop.ge ((Ideal.pow_le_self hn.ne').trans
      (Ideal.le_radical.trans (hq.trans (ringJacobson_eq_maximalIdeal A).symm).le)))

omit [IsNoetherianRing A] [IsLocalRing A] [Module.Finite A M] in
/-- On the zero module multiplication by one is injective, yet both degrees are −1. -/
theorem zeroModuleObstruction [Subsingleton M] (q : Ideal A) :
    IsSMulRegular M (1 : A) ∧ Samuel q M 0 ∧
      Samuel q (M ⧸ LinearMap.range ((1 : A) • (LinearMap.id : M →ₗ[A] M))) 0 ∧
      ¬ (0 : Polynomial ℚ).degree < (0 : Polynomial ℚ).degree := by
  refine ⟨fun _ _ _ => Subsingleton.elim _ _, ?_, ?_, lt_irrefl _⟩ <;>
    exact Eventually.of_forall fun _ => by simp [colength]

end AtiyahMacdonald.Chapter10
