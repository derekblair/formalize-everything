module
public import Mathlib.RingTheory.Support
public import AtiyahMacdonald.CompletionsIdeals
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public section
namespace AtiyahMacdonald.Completions
open scoped nonZeroDivisors
universe u
variable {R : Type u} [CommRing R] [IsNoetherianRing R]

theorem exercise10_4 (I : Ideal R) {x : R} (hx : x ∈ R⁰) :
    algebraMap R (AdicCompletion I R) x ∈ (AdicCompletion I R)⁰ := by
  apply mem_nonZeroDivisors_iff_left.mpr
  intro y hy
  apply Module.Flat.isSMulRegular_of_nonZeroDivisors hx
  simpa [Algebra.smul_def] using hy

open Polynomial in
omit [IsNoetherianRing R] in
private theorem idempotentLift (I : Ideal R) [HenselianRing R I] [Nontrivial R]
    (x : R) (hx : x^2 - x ∈ I) : ∃ y : R, y^2 = y ∧ y - x ∈ I := by
  have hu : IsUnit (Ideal.Quotient.mk I (eval x (derivative (X^2 - X : R[X])))) := by
    apply IsUnit.of_mul_eq_one (Ideal.Quotient.mk I (2*x - 1))
    rw [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]
    have e : eval x (derivative (X^2 - X : R[X])) * (2*x-1) - 1 = 4 * (x^2-x) := by
      simp
      ring
    rw [e]
    exact I.mul_mem_left _ hx
  obtain ⟨y, hy, he⟩ := HenselianRing.is_henselian (I := I) (X^2-X)
    (monic_X_pow_sub (by rw [degree_X]; exact_mod_cast (by decide : 1 < 2))) x
    (by simpa using hx) hu
  exact ⟨y, by simpa [IsRoot, sub_eq_zero] using hy, he⟩

/-- The class of 3 modulo 6 lifts to a nontrivial idempotent. -/
theorem exercise10_4_counterexample :
    ¬ IsDomain (AdicCompletion (Ideal.span {(6 : ℤ)}) ℤ) := by
  let I := Ideal.span {(6 : ℤ)}
  let S := AdicCompletion I ℤ
  let f := algebraMap ℤ S
  let J := I.map f
  intro hd
  have : IsAdicComplete J S := AdicCompletion.isAdicComplete_self I I.fg_of_isNoetherianRing
  have test (x : ℤ) : f x ∈ J ↔ (6 : ℤ) ∣ x := by
    simpa [f, J, I, S, Ideal.mem_span_singleton] using reflectPower I 1 x
  obtain ⟨y, hy, he⟩ := idempotentLift J (f 3) (by
    rw [← map_pow, ← map_sub, test]; decide)
  have e : y * (y-1) = 0 := by rw [mul_sub, ← sq, hy, mul_one, sub_self]
  rcases mul_eq_zero.mp e with h|h
  · rw [h, ← map_zero f, ← map_sub, test] at he
    exact (by decide : ¬ (6 : ℤ) ∣ 0-3) he
  · rw [sub_eq_zero.mp h, ← map_one f, ← map_sub, test] at he
    exact (by decide : ¬ (6 : ℤ) ∣ 1-3) he

theorem exercise10_12 (σ : Type*) [Finite σ] : Module.FaithfullyFlat R (MvPowerSeries σ R) := by
  have : Module.Flat (MvPolynomial σ R) (MvPowerSeries σ R) :=
    Module.Flat.of_linearEquiv (MvPowerSeries.toAdicCompletionAlgEquiv σ R).toLinearEquiv
  have : Module.Flat R (MvPowerSeries σ R) := Module.Flat.trans R (MvPolynomial σ R) _
  refine ⟨fun m hm e => hm.ne_top (top_unique ?_)⟩
  intro x _
  have hx : MvPowerSeries.C x ∈ m • (⊤ : Submodule R (MvPowerSeries σ R)) := by
    rw [e]; exact Submodule.mem_top
  rw [← MvPowerSeries.constantCoeff_C (σ := σ) x]
  generalize MvPowerSeries.C x = p at hx ⊢
  refine Submodule.smul_induction_on hx (fun a ha p _ => ?_) (fun p q hp hq => ?_)
  · rw [MvPowerSeries.constantCoeff_smul]; exact m.mul_mem_right _ ha
  · rw [map_add]; exact m.add_mem hp hq

open AdicCompletion
variable {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]

theorem exercise10_3_kernel (I : Ideal R) (x : M) :
    x ∈ (⨅ n : ℕ, I ^ n • ⊤ : Submodule R M) ↔
      ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal → I ≤ p.asIdeal →
        LocalizedModule.mkLinearMap p.asIdeal.primeCompl M x = 0 := by
  rw [(theorem10_17 I x).2]
  constructor
  · rintro ⟨a, ha, e⟩ p _ hp
    apply (IsLocalizedModule.eq_zero_iff p.asIdeal.primeCompl _).mpr
    have hn : 1 + a ∉ p.asIdeal := fun h =>
      p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using p.asIdeal.sub_mem h (hp ha)))
    exact ⟨⟨1+a, hn⟩, e⟩
  · intro h
    let A := (Submodule.span R {x}).annihilator
    have ht : I ⊔ A = ⊤ := by
      by_contra hn
      obtain ⟨m, hm, le⟩ := (I ⊔ A).exists_le_maximal hn
      obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff m.primeCompl _).mp
        (h ⟨m, hm.isPrime⟩ hm (le_sup_left.trans le))
      exact s.property ((le_sup_right.trans le : A ≤ m)
        ((Submodule.mem_annihilator_span_singleton _ _).mpr hs))
    obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp ht)
    refine ⟨-a, I.neg_mem ha, ?_⟩
    rw [← e, add_comm a b, add_neg_cancel_right]
    exact (Submodule.mem_annihilator_span_singleton _ _).mp hb

theorem exercise10_3_support (I : Ideal R) :
    Subsingleton (AdicCompletion I M) ↔
      Module.support R M ∩ PrimeSpectrum.zeroLocus (I : Set R) = ∅ := by
  constructor
  · intro h
    apply Set.eq_empty_of_forall_notMem
    rintro p ⟨hp, hi⟩
    obtain ⟨x, hx⟩ := Module.mem_support_iff_exists_annihilator.mp hp
    obtain ⟨a, ha, e⟩ := ((theorem10_17 I x).1.trans (theorem10_17 I x).2).mp (h.elim _ _)
    have ha' := hx ((Submodule.mem_annihilator_span_singleton _ _).mpr e)
    exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
      (by simpa using p.asIdeal.sub_mem ha' (hi ha)))
  · intro h
    have zero (x : M) : of I M x = 0 := by
      apply (theorem10_17 I x).1.mpr
      apply (exercise10_3_kernel I x).mpr
      intro p _ hp
      by_contra hn
      have hs : p ∈ Module.support R M := Module.mem_support_iff'.mpr ⟨x, fun r hr e =>
        hn ((IsLocalizedModule.eq_zero_iff p.asIdeal.primeCompl _).mpr ⟨⟨r,hr⟩,e⟩)⟩
      exact Set.notMem_empty p (h ▸ (show p ∈ Module.support R M ∩
        PrimeSpectrum.zeroLocus (I : Set R) from ⟨hs,hp⟩))
    have allZero (y : AdicCompletion I M) : y = 0 := by
      ext n
      obtain ⟨x, hx⟩ := (I ^ n • ⊤ : Submodule R M).mkQ_surjective (y.val n)
      exact hx.symm.trans (congrArg (fun z : AdicCompletion I M => z.val n) (zero x))
    exact ⟨fun x y => (allZero x).trans (allZero y).symm⟩

end AtiyahMacdonald.Completions
