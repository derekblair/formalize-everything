module

public import AtiyahMacdonald.Chapter10Hilbert
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section
namespace AtiyahMacdonald.Chapter10

open PowerSeries

/-- A reduced factorization at 1. Order zero also permits a zero numerator
or a numerator vanishing at 1, since these functions have no pole. -/
def HasPoleOrder (F : PowerSeries ℤ) (d : ℕ) : Prop :=
  ∃ p q : Polynomial ℤ, q.eval 1 ≠ 0 ∧ (d ≠ 0 → p.eval 1 ≠ 0) ∧
    F * (1 - X) ^ d * (q : PowerSeries ℤ) = (p : PowerSeries ℤ)

private theorem cancelPole {F : PowerSeries ℤ} {d k : ℕ} (h : HasPoleOrder F (d+1))
    (hk : 0 < k) : HasPoleOrder (F * (1 - X ^ k)) d := by
  obtain ⟨p, q, hq, hp, eq⟩ := h
  let g : Polynomial ℤ := ∑ i ∈ Finset.range k, Polynomial.X ^ i
  have hg : g.eval 1 ≠ 0 := by
    simp [g, Polynomial.eval_finsetSum, hk.ne']
  have eg : (g : PowerSeries ℤ) * (1 - X) = 1 - X ^ k := by
    have e : g * (1 - Polynomial.X) = 1 - Polynomial.X ^ k := by
      rw [← neg_sub Polynomial.X, mul_neg, show g = _ from rfl, geom_sum_mul, neg_sub]
    simpa using congrArg (fun p : Polynomial ℤ => (p : PowerSeries ℤ)) e
  refine ⟨p*g, q, hq, fun _ => by rw [Polynomial.eval_mul]; exact mul_ne_zero (hp (by omega)) hg, ?_⟩
  rw [Polynomial.coe_mul, ← eq, ← eg, pow_succ]
  ring

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Degree n part of the image of a map of degree k. -/
def shiftedImage (P : ℕ → Submodule R M) (u : M →ₗ[R] M) (k n : ℕ) : Submodule R M :=
  if k ≤ n then (P (n-k)).map u else ⊥

/-- 11.3. The operator may be multiplication by any homogeneous regular
element, independent of the chosen algebra generators. -/
theorem regularPole (w : AdditiveWeight R M ℤ) (P : ℕ → Submodule R M)
    (fin : ∀ n, (P n).FG) (u : M →ₗ[R] M) (inj : Function.Injective u)
    (k : ℕ) (hk : 0 < k) (hu : ∀ n, (P n).map u ≤ P (n+k)) (d : ℕ)
    (h : HasPoleOrder (PowerSeries.mk fun n => w.val (P n)) (d+1)) :
    shiftedImage P u k ≤ P ∧
      HasPoleOrder (GradedData.series w.val P (shiftedImage P u k)) d := by
  constructor
  · intro n
    unfold shiftedImage
    split
    · next hn => simpa [Nat.sub_add_cancel hn] using hu (n-k)
    · exact bot_le
  · have e : GradedData.series w.val P (shiftedImage P u k) =
        (PowerSeries.mk fun n => w.val (P n)) * (1 - X ^ k) := by
      ext n
      rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_mk]
      simp only [GradedData.series, coeff_mk, shiftedImage]
      split
      · have he := w.exact u (P (n-k)) ⊥ (fin _) Submodule.fg_bot
        rw [Submodule.comap_bot, LinearMap.ker_eq_bot.mpr inj, inf_bot_eq,
          bot_sup_eq, w.zero, sub_zero, sub_zero] at he
        rw [he]
      · simp [w.zero]
    rw [e]
    exact cancelPole h hk

/-- The identically zero additive function is allowed, even on nonzero modules. -/
def zeroWeight (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    AdditiveWeight R M ℤ where
  val _ := 0
  zero := rfl
  exact _ _ _ _ _ := rfl

theorem zeroPoleObstruction (P : ℕ → Submodule R M) (u : M →ₗ[R] M) (k : ℕ) :
    HasPoleOrder (PowerSeries.mk fun n => (zeroWeight R M).val (P n)) 0 ∧
    HasPoleOrder (GradedData.series (zeroWeight R M).val P (shiftedImage P u k)) 0 ∧
    (0 : ℤ) ≠ 0 - 1 := by
  have h : HasPoleOrder 0 0 := ⟨0, 1, by simp, by simp, by simp⟩
  have e : PowerSeries.mk (fun _ => (0 : ℤ)) = 0 := by ext; simp
  simpa [GradedData.series, zeroWeight, e] using h

end AtiyahMacdonald.Chapter10
