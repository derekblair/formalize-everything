import Humphreys.Ch6.Tensor
import TauCeti.Algebra.Lie.HighestWeight.Decomposition

/-! # Exercise 20.8. Finite lists of representatives in bounded dimension -/
noncomputable section
namespace HumphreysCh6
open LieAlgebra LieModule Module TauCeti
open scoped Classical DirectSum
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  (b : (IsKilling.rootSystem H).Base)
local notation "P" => IsKilling.rootSystem H
variable {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [FiniteDimensional K M] {d : ℕ}

/-- Each simple string must fit in the dimension bound. -/
theorem simple_bound {lam : Dual K H} {v : M}
    (hv : IsHighestWeightVector b lam v) (hd : finrank K M ≤ d) (i : b.support) :
    ∃ n : Fin d, lam ((P).coroot i) = (n.val : K) := by
  obtain ⟨n,hn⟩ := isDominantIntegral_iff.mp hv.isDominantIntegral i i.property
  have hi := H.isNonZero_coe_root i
  obtain ⟨h,e,f,t,he,hf⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hi
  have hp : t.HasPrimitiveVectorWith v (n : K) :=
    { ne_zero := hv.ne_zero
      lie_h := by
        rw [t.h_eq_coroot hi he hf, ← hn, IsKilling.rootSystem_coroot_apply]
        exact hv.lie_eq_smul _
      lie_e := hv.lie_eq_zero_of_mem_rootSpace (support_subset_posRoots P b i.property) he }
  have hle := (linearIndependent_pow_toEnd_f hp).fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  exact ⟨⟨n,by omega⟩,hn⟩

def boundedWeight (f : b.support → Fin d) : Dual K H :=
  b.toCoweightBasis.dualBasis.equivFun.symm (fun i => ((f i).val : K))

theorem exercise_20_8_simple [LieModule.IsIrreducible K L M] (hd : finrank K M ≤ d) :
    ∃ f : b.support → Fin d, Nonempty (M ≃ₗ⁅K,L⁆ irreducibleQuotient b (boundedWeight b f)) := by
  obtain ⟨lam,hl,⟨e⟩⟩ :=
    exists_isDominantIntegral_nonempty_lieModuleEquiv_irreducibleQuotient (M := M) b
  let _ := finiteDimensional_irreducibleQuotient_of_isDominantIntegral hl
  rw [e.toLinearEquiv.finrank_eq] at hd
  choose f hf using simple_bound b (isHighestWeightVector_irreducibleQuotientGenerator b lam) hd
  have he : lam = boundedWeight b f := by
    apply b.toCoweightBasis.dualBasis.equivFun.injective
    unfold boundedWeight
    rw [LinearEquiv.apply_symm_apply]
    funext i
    rw [Basis.equivFun_apply, Basis.dualBasis_repr, b.toCoweightBasis_apply, hf]
  exact ⟨f,he ▸ Nonempty.intro e⟩

abbrev Labels (d : ℕ) := Σ k : Fin (d+1), Fin k.val → b.support → Fin d

theorem exercise_20_8_finite (d : ℕ) : Finite (Labels b d) := by infer_instance

theorem exercise_20_8 (hd : finrank K M ≤ d) :
    ∃ s : Labels b d, Nonempty (M ≃ₗ⁅K,L⁆
      ⨁ i : Fin s.1.val, irreducibleQuotient b (boundedWeight b (s.2 i))) := by
  obtain ⟨k,N,hs,hirr⟩ := exists_isInternal_isIrreducible_of_isKilling K L M
  have he : finrank K M = ∑ i, finrank K (N i) := finrank_eq_sum_finrank_of_isInternal hs
  have hk : k ≤ finrank K M := by
    rw [he]
    simpa using Finset.sum_le_sum (s := Finset.univ) (f := fun _ : Fin k => 1)
      (g := fun i => finrank K (N i)) (fun i _ => by
        have := hirr i
        have : Nontrivial (N i) := LieModule.nontrivial_of_isIrreducible K L (N i)
        exact finrank_pos)
  choose f hf using fun i => by
    have := hirr i
    exact exercise_20_8_simple b (M := N i) ((N i).toSubmodule.finrank_le.trans hd)
  refine ⟨⟨⟨k,by omega⟩,f⟩,?_⟩
  exact ⟨(DirectSum.lieModuleEquivOfIsInternal N hs).symm.trans
    (DirectSum.lieModuleEquivCongrRight fun i => (hf i).some)⟩
end HumphreysCh6
