import Humphreys.Ch6.Tensor

/-! # Exercise 21.8. Building simple modules from the fundamental ones -/
namespace HumphreysCh6
open LieAlgebra Module TauCeti
open scoped Classical
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  (b : (IsKilling.rootSystem H).Base)
local notation "P" => IsKilling.rootSystem H

noncomputable def fundamental (i : b.support) : Dual K H := b.toCoweightBasis.dualBasis i

theorem fundamental_dominant (i : b.support) : IsDominantIntegral b (fundamental b i) := by
  apply isDominantIntegral_iff_forall_coroot'.mpr
  intro j hj
  let t : b.support := ⟨j, hj⟩
  refine ⟨if t = i then 1 else 0, ?_⟩
  rw [rootSystem_coroot'_apply]
  change fundamental b i ((P).coroot t) = _
  rw [← b.toCoweightBasis_apply t, fundamental, Basis.dualBasis_apply_self]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, eq_comm]

/-- Start with the empty tensor product. At each step keep the indicated
simple summand of the previous summand tensored with one fundamental module. -/
inductive FundamentalSummand : Dual K H → Prop
  | unit : FundamentalSummand 0
  | step {μ ν : Dual K H} (i : b.support) (prev : FundamentalSummand μ)
      (mult : tensorMultiplicity b μ (fundamental b i) ν = 1) : FundamentalSummand ν

theorem exercise_21_8 [Fintype (P).weylGroup] {lam : Dual K H}
    (h : IsDominantIntegral b lam) : FundamentalSummand b lam := by
  choose c hc using fun i : b.support => isDominantIntegral_iff_forall_coroot'.mp h i i.property
  have he : lam = ∑ i, c i • fundamental b i := by
    refine (b.toCoweightBasis.dualBasis.sum_repr lam).symm.trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Basis.dualBasis_repr, b.toCoweightBasis_apply, ← rootSystem_coroot'_apply, hc,
      Nat.cast_smul_eq_nsmul]
    rfl
  rw [he]
  suffices ∀ s : Finset b.support, ∀ μ : Dual K H, IsDominantIntegral b μ →
      FundamentalSummand b μ → FundamentalSummand b (μ + ∑ i ∈ s, c i • fundamental b i) by
    simpa using this Finset.univ 0 isDominantIntegral_zero .unit
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    intro μ hm hs
    rw [Finset.sum_insert hi, ← add_assoc]
    have aux (n : ℕ) : IsDominantIntegral b (μ + n • fundamental b i) ∧
        FundamentalSummand b (μ + n • fundamental b i) := by
      induction n with
      | zero => simpa using And.intro hm hs
      | succ n hn =>
        rw [succ_nsmul, ← add_assoc]
        have hf := fundamental_dominant b i
        exact ⟨hn.1.add hf, .step i hn.2 (exercise_21_7 b hn.1 hf)⟩
    exact ih _ (aux _).1 (aux _).2
end HumphreysCh6
