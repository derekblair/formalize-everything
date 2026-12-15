module

public import Mathlib.RingTheory.Flat.Tensor
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Vanishing of positive Tor (Exercises 24 and 26)

We resolve the first input and tensor on the right by M. Over a commutative
ring this computes Tor with M in either slot. Only vanishing is needed.
At each free presentation K → F → N the degree-one homology vanishes iff
K ⊗ M → F ⊗ M is injective (`homologyTest`). Replacing N by K shifts
the degree down by one. Quantifying over all free presentations keeps the
test independent of choices and includes I → R → R/I verbatim. -/

public section

namespace AtiyahMacdonald.Chapter02.Exercises

open LinearMap Module

universe u v

variable {R : Type u} [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]

/-- At three consecutive free modules the differential into F factors
through the syzygy K. Right exactness identifies the boundaries after
tensoring with the kernel of the surjection onto K ⊗ M. -/
theorem homologyTest {D E K F : Type*} [AddCommGroup D] [AddCommGroup E]
    [AddCommGroup K] [AddCommGroup F] [Module R D] [Module R E] [Module R K] [Module R F]
    (d : D →ₗ[R] E) (q : E →ₗ[R] K) (i : K →ₗ[R] F)
    (he : Function.Exact d q) (hs : Function.Surjective q) :
    Function.Exact (d.rTensor M) ((i ∘ₗ q).rTensor M) ↔
      Function.Injective (i.rTensor M) := by
  rw [rTensor_comp]
  have h := rTensor_exact M he hs
  constructor
  · intro ex
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y, rfl⟩ := rTensor_surjective M hs x
    exact (h y).mpr ((ex y).mp hx)
  · intro hi y
    rw [← h, comp_apply, map_eq_zero_iff _ hi]

/-- Vanishing of Tor in degree n+1, by successive free presentations. -/
def positiveTorZero (n : ℕ) (N : Type u) [AddCommGroup N] [Module R N] : Prop :=
  ∀ (K F : Type u) [AddCommGroup K] [AddCommGroup F] [Module R K] [Module R F]
    [Free R F] (i : K →ₗ[R] F) (p : F →ₗ[R] N),
    Function.Injective i → Function.Exact i p → Function.Surjective p →
      match n with
      | 0 => LinearMap.ker (i.rTensor M) = ⊥
      | m + 1 => positiveTorZero m K

theorem positiveTorZero_of_flat [Flat R M] (n : ℕ) (N : Type u) [AddCommGroup N]
    [Module R N] : positiveTorZero (R := R) M n N := by
  induction n generalizing N with
  | zero =>
    rw [positiveTorZero]
    intro K F _ _ _ _ _ i p hi _ _
    exact ker_eq_bot.mpr (Flat.rTensor_preserves_injective_linearMap i hi)
  | succ n ih =>
    rw [positiveTorZero]
    intro K F _ _ _ _ _ i p hi he hs
    exact ih K

theorem exercise26 :
    Flat R M ↔ ∀ I : Ideal R, I.FG → positiveTorZero (R := R) M 0 (R ⧸ I) := by
  constructor
  · intro h I _
    exact positiveTorZero_of_flat M _ _
  · intro h
    apply Flat.iff_rTensor_injective.mpr
    intro I hI
    have ht := h I hI
    rw [positiveTorZero] at ht
    exact ker_eq_bot.mp (ht I R I.subtype I.mkQ I.injective_subtype
      (exact_subtype_mkQ I) I.mkQ_surjective)

theorem exercise24 :
    List.TFAE [Flat R M,
      ∀ (n : ℕ) (N : Type u) [AddCommGroup N] [Module R N], positiveTorZero (R := R) M n N,
      ∀ (N : Type u) [AddCommGroup N] [Module R N], positiveTorZero (R := R) M 0 N] := by
  tfae_have 1 → 2 := fun _ n N _ _ => positiveTorZero_of_flat M n N
  tfae_have 2 → 3 := fun h => h 0
  tfae_have 3 → 1 := fun h => (exercise26 M).mpr fun _ _ => h _
  tfae_finish

end AtiyahMacdonald.Chapter02.Exercises
