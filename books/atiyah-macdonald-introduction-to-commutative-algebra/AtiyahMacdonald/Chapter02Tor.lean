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

namespace FreeResolution

/-- Bundle the successive targets so a resolution can be shifted. -/
structure Term (R : Type u) [CommRing R] where
  obj : Type u
  [group : AddCommGroup obj]
  [moduleR : Module R obj]

attribute [instance] Term.group Term.moduleR

structure Presentation (N K : Term R) where
  F : Type u
  [group : AddCommGroup F]
  [moduleR : Module R F]
  [free : Free R F]
  i : K.obj →ₗ[R] F
  p : F →ₗ[R] N.obj
  inj : Function.Injective i
  exact : Function.Exact i p
  surj : Function.Surjective p

attribute [instance] Presentation.group Presentation.moduleR Presentation.free

/-- Resolve Z 0 by splicing the short exact sequences Z (n+1) → F n → Z n. -/
structure Resolution (R : Type u) [CommRing R] where
  Z : ℕ → Term R
  P : ∀ n, Presentation (Z n) (Z (n+1))

noncomputable section

def freeCover (N : Term R) : Σ K, Presentation N K :=
  let p := Finsupp.linearCombination R (id : N.obj → N.obj)
  ⟨⟨ker p⟩, ⟨N.obj →₀ R, (ker p).subtype, p, Submodule.injective_subtype _,
    exact_subtype_ker_map p, Finsupp.linearCombination_surjective R Function.surjective_id⟩⟩

def resolve (N : Term R) : Resolution R where
  Z n := Nat.rec N (fun _ K => (freeCover K).1) n
  P n := (freeCover (Nat.rec N (fun _ K => (freeCover K).1) n)).2

variable (Q : Resolution R)

def tail : Resolution R where
  Z n := Q.Z (n+1)
  P n := Q.P (n+1)

def prepend {N : Term R} (P : Presentation N (Q.Z 0)) : Resolution R where
  Z n := Nat.casesOn n N Q.Z
  P
    | 0 => P
    | n+1 => Q.P n

def d (n : ℕ) : (Q.P (n+1)).F →ₗ[R] (Q.P n).F :=
  (Q.P n).i ∘ₗ (Q.P (n+1)).p

theorem exactAt (n : ℕ) : Function.Exact (d Q n) (Q.P n).p := by
  rw [LinearMap.exact_iff, d, range_comp, range_eq_top.mpr (Q.P (n+1)).surj,
    Submodule.map_top]
  exact LinearMap.exact_iff.mp (Q.P n).exact

theorem exactChain (n : ℕ) : Function.Exact (d Q (n+1)) (d Q n) := by
  intro x
  rw [← exactAt, d, comp_apply, map_eq_zero_iff _ (Q.P n).inj]

theorem boundaries_le_cycles (n : ℕ) :
    range ((d Q (n+1)).rTensor M) ≤ ker ((d Q n).rTensor M) := by
  rw [range_le_ker_iff, ← rTensor_comp, range_le_ker_iff.mp
    (LinearMap.exact_iff.mp (exactChain Q n)).ge]
  simp

/-- Tor in degree n+1 computed by Q, as cycles modulo boundaries. -/
abbrev Tor (n : ℕ) :=
  let cycles := ker ((d Q n).rTensor M)
  cycles ⧸ (range ((d Q (n+1)).rTensor M)).comap cycles.subtype

theorem tor_zero_iff (n : ℕ) : Subsingleton (Tor M Q n) ↔
    ker ((Q.P n).i.rTensor M) = ⊥ := by
  unfold Tor
  rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top, ker_eq_bot,
    ← homologyTest M (d Q (n+1)) (Q.P (n+1)).p (Q.P n).i (exactAt Q (n+1))
      (Q.P (n+1)).surj, LinearMap.exact_iff]
  exact ⟨fun h => le_antisymm h (boundaries_le_cycles M Q n), Eq.le⟩

/-- All free resolutions are allowed, including any prescribed finite
prefix followed by the canonical free covers. -/
def vanishes (n : ℕ) (N : Term R) : Prop :=
  ∀ Q : Resolution R, Q.Z 0 = N → Subsingleton (Tor M Q n)

theorem positiveTorZero_iff (n : ℕ) (N : Term R) :
    positiveTorZero (R := R) M n N.obj ↔ vanishes M n N := by
  induction n generalizing N with
  | zero =>
    rw [positiveTorZero]
    constructor
    · intro h Q e
      subst N
      exact (tor_zero_iff M Q 0).mpr (h _ _ (Q.P 0).i (Q.P 0).p
        (Q.P 0).inj (Q.P 0).exact (Q.P 0).surj)
    · intro h K F _ _ _ _ _ i p hi he hs
      let P : Presentation N ⟨K⟩ := ⟨F, i, p, hi, he, hs⟩
      let Q := prepend (resolve (R := R) ⟨K⟩) P
      exact (tor_zero_iff M Q 0).mp (h Q rfl)
  | succ n ih =>
    rw [positiveTorZero]
    constructor
    · intro h Q e
      subst N
      have ht := (ih (Q.Z 1)).mp (h _ _ (Q.P 0).i (Q.P 0).p
        (Q.P 0).inj (Q.P 0).exact (Q.P 0).surj)
      exact ht (tail Q) rfl
    · intro h K F _ _ _ _ _ i p hi he hs
      let P : Presentation N ⟨K⟩ := ⟨F, i, p, hi, he, hs⟩
      apply (ih ⟨K⟩).mpr
      intro Q e
      let P' : Presentation N (Q.Z 0) := e.symm ▸ P
      exact h (prepend Q P') rfl

end
end FreeResolution

open FreeResolution

/-- Specialize the resolution test to the presentation I → R → R/I. -/
theorem injective_of_tor_quotient_zero (I : Ideal R)
    (h : vanishes (R := R) M 0 ⟨R ⧸ I⟩) :
    Function.Injective (I.subtype.rTensor M) := by
  have ht := (positiveTorZero_iff M _ _).mpr h
  rw [positiveTorZero] at ht
  exact ker_eq_bot.mp (ht I R I.subtype I.mkQ I.injective_subtype
    (exact_subtype_mkQ I) I.mkQ_surjective)

theorem exercise26 :
    Flat R M ↔ ∀ I : Ideal R, I.FG → vanishes (R := R) M 0 ⟨R ⧸ I⟩ := by
  constructor
  · intro h I _
    exact (positiveTorZero_iff M _ _).mp (positiveTorZero_of_flat M _ _)
  · intro h
    apply Flat.iff_rTensor_injective.mpr
    intro I hI
    exact injective_of_tor_quotient_zero M I (h I hI)

theorem exercise24 :
    List.TFAE [Flat R M,
      ∀ (n : ℕ) (N : Term R), vanishes M n N,
      ∀ N : Term R, vanishes M 0 N] := by
  tfae_have 1 → 2 := fun _ n N =>
    (positiveTorZero_iff M n N).mp (positiveTorZero_of_flat M n _)
  tfae_have 2 → 3 := fun h => h 0
  tfae_have 3 → 1 := fun h => (exercise26 M).mpr fun _ _ => h _
  tfae_finish

end AtiyahMacdonald.Chapter02.Exercises
