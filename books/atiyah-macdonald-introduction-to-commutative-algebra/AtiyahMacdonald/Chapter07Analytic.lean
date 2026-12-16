module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import AtiyahMacdonald.Chapter07Jets
public import Mathlib.RingTheory.Localization.Submodule

public section

namespace AtiyahMacdonald.Chapter07.FunctionRings

open Polynomial Filter Topology

/-- Denominators in the regular-fraction presentation of (i). -/
def offCircle : Submonoid ℂ[X] where
  carrier := {p | ∀ z : ℂ, ‖z‖ = 1 → p.eval z ≠ 0}
  one_mem' := by simp
  mul_mem' := fun {p q} hp hq z hz ↦ by rw [eval_mul]; exact mul_ne_zero (hp z hz) (hq z hz)

/-- Positive-radius series represented by their analytic germs at zero. -/
def convergent : Subring (Germ (𝓝 (0 : ℂ)) ℂ) where
  carrier := {x | ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ (f : Germ (𝓝 (0 : ℂ)) ℂ) = x}
  one_mem' := ⟨fun _ ↦ 1, analyticAt_const, rfl⟩
  zero_mem' := ⟨fun _ ↦ 0, analyticAt_const, rfl⟩
  neg_mem' := by rintro _ ⟨f,h,rfl⟩; exact ⟨_, h.neg, rfl⟩
  add_mem' := by rintro _ _ ⟨f,h,rfl⟩ ⟨g,k,rfl⟩; exact ⟨_, h.add k, rfl⟩
  mul_mem' := by rintro _ _ ⟨f,h,rfl⟩ ⟨g,k,rfl⟩; exact ⟨_, h.mul k, rfl⟩

private noncomputable def germOf (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) : convergent :=
  ⟨f, f, hf, rfl⟩

theorem convergent_noetherian : IsNoetherianRing convergent := by
  classical
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  let P := fun n : ℕ ↦ ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g 0, g 0 ≠ 0 ∧
    germOf _ ((analyticAt_id.pow n).mul hg) ∈ I
  have factor (x : convergent) (hx : x ≠ 0) :
      ∃ n : ℕ, ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g 0, g 0 ≠ 0 ∧
        x = germOf _ ((analyticAt_id.pow n).mul hg) := by
    obtain ⟨f,hf,he⟩ := x.property
    obtain ⟨n,g,hg,h0,heq⟩ := hf.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr
      (fun h ↦ hx (Subtype.ext (he.symm.trans ((Germ.coe_eq (g := fun _ ↦ 0)).mpr h))))
    refine ⟨n,g,hg,h0,Subtype.ext (he.symm.trans (Germ.coe_eq.mpr ?_))⟩
    filter_upwards [heq] with z hz
    simpa using hz
  by_cases h : ∃ n, P n
  · obtain ⟨g,hg,h0,hy⟩ := Nat.find_spec h
    refine Submodule.fg_def.mpr ⟨{_}, Set.finite_singleton _, le_antisymm
      ((Ideal.span_singleton_le_iff_mem I).mpr hy) ?_⟩
    intro x hx
    by_cases hz : x = 0
    · exact hz.symm ▸ zero_mem _
    obtain ⟨m,f,hf,hf0,rfl⟩ := factor x hz
    have le : Nat.find h ≤ m := Nat.find_min' h ⟨f,hf,hf0,hx⟩
    refine Ideal.mem_span_singleton.mpr ⟨germOf _
      ((analyticAt_id.pow (m - Nat.find h)).mul (hf.div hg h0)), Subtype.ext ?_⟩
    apply Germ.coe_eq.mpr
    filter_upwards [hg.continuousAt.eventually_ne h0] with z hgz
    change z ^ m * f z = z ^ Nat.find h * g z * (z ^ (m - Nat.find h) * (f z / g z))
    rw [show z ^ m = z ^ Nat.find h * z ^ (m - Nat.find h) by rw [← pow_add, Nat.add_sub_of_le le]]
    field_simp
  · suffices I = ⊥ by rw [this]; exact Submodule.fg_bot
    apply eq_bot_iff.mpr
    intro x hx
    change x = 0
    by_contra hz
    obtain ⟨n,g,hg,h0,rfl⟩ := factor x hz
    exact h ⟨n,g,hg,h0,hx⟩

/-- Infinite-radius series represented by their entire sums. -/
def entire : Subring (ℂ → ℂ) where
  carrier := {f | ∀ z, AnalyticAt ℂ f z}
  one_mem' := fun _ ↦ analyticAt_const
  zero_mem' := fun _ ↦ analyticAt_const
  neg_mem' := fun h z ↦ (h z).neg
  add_mem' := fun h k z ↦ (h z).add (k z)
  mul_mem' := fun h k z ↦ (h z).mul (k z)

/-- A germ lies in (ii) exactly when it is the sum of a unique
positive-radius series. In dimension one the multilinear coefficients
are determined by their values on the constant tuple of ones. -/
theorem mem_convergent (x : Germ (𝓝 (0 : ℂ)) ℂ) :
    x ∈ convergent ↔ ∃! p : FormalMultilinearSeries ℂ ℂ ℂ,
      0 < p.radius ∧ (p.sum : Germ (𝓝 (0 : ℂ)) ℂ) = x := by
  constructor
  · rintro ⟨f,⟨p,r,hp⟩,rfl⟩
    refine ⟨p,⟨hp.radius_pos, Germ.coe_eq.mpr ?_⟩,?_⟩
    · filter_upwards [Metric.eball_mem_nhds 0 hp.r_pos] with z hz
      simpa using (hp.sum hz).symm
    · rintro q ⟨hq,he⟩
      exact ((q.hasFPowerSeriesOnBall hq).hasFPowerSeriesAt.congr
        (Germ.coe_eq.mp he)).eq_formalMultilinearSeries hp.hasFPowerSeriesAt
  · rintro ⟨p,⟨hp,rfl⟩,_⟩
    exact ⟨_,(p.hasFPowerSeriesOnBall hp).analyticAt,rfl⟩

theorem mem_entire (f : ℂ → ℂ) : f ∈ entire ↔
    ∃! p : FormalMultilinearSeries ℂ ℂ ℂ, p.radius = ⊤ ∧ p.sum = f := by
  constructor
  · intro h
    have hd : Differentiable ℂ f := fun z ↦ (h z).differentiableAt
    have hp := hd.hasFPowerSeriesOnBall 0 zero_lt_one
    refine ⟨_,⟨top_unique hp.r_le,?_⟩,?_⟩
    · funext z
      simpa using (hp.sum (y := z) (by simp)).symm
    · rintro q ⟨hq,rfl⟩
      exact (q.hasFPowerSeriesOnBall (by simp [hq])).hasFPowerSeriesAt.eq_formalMultilinearSeries
        hp.hasFPowerSeriesAt
  · rintro ⟨p,⟨hp,rfl⟩,_⟩ z
    exact (p.hasFPowerSeriesOnBall (by simp [hp])).analyticAt_of_mem
      (by simp [hp])

open Complex in
theorem entire_not_noetherian : ¬ IsNoetherianRing entire := by
  intro h
  let e (n : ℕ) : entire := ⟨fun z ↦ exp (z / 2 ^ n), fun z ↦
    (analyticAt_id.div analyticAt_const (by simp : (2 : ℂ) ^ n ≠ 0)).cexp⟩
  let J (n : ℕ) := Ideal.span ({e n - 1} : Set entire)
  have hm : Monotone J := by
    apply monotone_nat_of_le_succ
    intro n
    refine Ideal.span_singleton_le_span_singleton.mpr ⟨e (n+1) + 1, ?_⟩
    rw [mul_comm, ← sq_sub_sq, one_pow]
    congr 1
    apply Subtype.ext
    funext z
    change exp (z / 2 ^ n) = exp (z / 2 ^ (n+1)) ^ 2
    rw [sq, ← exp_add, pow_succ]
    congr 1
    field_simp
    ring
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr h ⟨J,hm⟩
  obtain ⟨a,ha⟩ := Ideal.span_singleton_le_span_singleton.mp
    (show J (n+1) ≤ J n from (hn (n+1) (by omega)).ge)
  let z : ℂ := 2 ^ (n+1) * (Real.pi * I)
  have h1 : z / 2 ^ (n+1) = Real.pi * I := by unfold z; field_simp
  have h2 : z / 2 ^ n = 2 * Real.pi * I := by unfold z; rw [pow_succ]; field_simp
  have eq := congrArg (fun x : entire ↦ x.val z) ha
  change exp (z / 2 ^ (n+1)) - 1 = (exp (z / 2 ^ n) - 1) * a.val z at eq
  rw [h1,h2,exp_pi_mul_I,exp_two_pi_mul_I] at eq
  norm_num at eq

end AtiyahMacdonald.Chapter07.FunctionRings

namespace AtiyahMacdonald.Chapter07

open FunctionRings in
/-- Exercise 7.4, in printed order. See `mem_gap` and `mem_alongAxis` for
the derivative characterizations of the two polynomial rings. -/
theorem exercise04 (k : ℕ) :
    IsNoetherianRing (Localization offCircle) ∧
    IsNoetherianRing convergent ∧ ¬ IsNoetherianRing entire ∧
    IsNoetherianRing (gap k) ∧ ¬ IsNoetherianRing alongAxis :=
  ⟨IsLocalization.isNoetherianRing offCircle _ inferInstance,
    convergent_noetherian, entire_not_noetherian, gap_noetherian k, axis_not_noetherian⟩

end AtiyahMacdonald.Chapter07
