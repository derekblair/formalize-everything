import Humphreys.Ch6.Alternation

/-! # Fundamental highest weights of the special linear algebra -/
namespace HumphreysCh6
open TauCeti exteriorPower LieAlgebra Module Matrix
open scoped Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] {r k : ℕ}
local notation "I" => Fin (r+1)
local notation "H₀" => specialLinearDiagonalCartan r K
local notation "ε" => specialLinearEpsilon r K

theorem exercise_21_11_weight (S : Finset I) (hs : S.card = k) (h : H₀) :
    ⁅h,basisWedge K S hs⁆ = (∑ i ∈ S, ε i) h • basisWedge K S hs := by
  rw [basisWedge_eq_ιMulti,LieSubalgebra.coe_bracket_of_module,
    LieSubalgebra.coe_bracket_of_module,gl_lie_def,glLieMap_apply_ιMulti]
  let f := S.orderEmbOfFin hs
  let v := fun i => (Pi.single (f i) 1 : I → K)
  have e (i : Fin k) : h.val.val *ᵥ v i = ε (f i) h • v i :=
    lie_specialLinearDiagonalCartan_pi_single h (f i)
  have he : (∑ i ∈ S, ε i) = ∑ j, ε (f j) := by
    rw [← Finset.sum_image (f.injective.injOn),show Finset.univ.image f = S from
      S.image_orderEmbOfFin_univ hs]
  rw [he,LinearMap.sum_apply,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  change ιMulti K k (Function.update v i (h.val.val *ᵥ v i)) = _
  rw [e,(ιMulti K k).map_update_smul,Function.update_eq_self]

theorem exercise_21_11_distinct [CharZero K] (S T : Finset I) (hc : S.card = T.card)
    (he : ∑ i ∈ S, ε i = ∑ i ∈ T, ε i) : S = T := by
  by_contra hn
  obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp
    (fun h : S ⊆ T => hn (Finset.eq_of_subset_of_card_le h hc.ge))
  obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp
    (fun h : T ⊆ S => hn (Finset.eq_of_subset_of_card_le h hc.le).symm)
  let a := SpecialLinear.singleSubSingle i j (1 : K)
  have ha : a ∈ H₀ := by
    rw [mem_specialLinearDiagonalCartan_iff]
    intro x y hxy
    simp [a,SpecialLinear.val_singleSubSingle,Matrix.single_apply]
    grind
  let h : H₀ := ⟨a,ha⟩
  have he' := DFunLike.congr_fun he h
  have hval (l : I) : ε l h = (if l = i then 1 else 0) - (if l = j then 1 else 0) := by
    simp [specialLinearEpsilon_apply,h,a,SpecialLinear.val_singleSubSingle,
      Matrix.single_apply,eq_comm]
  simp only [LinearMap.sum_apply,hval,Finset.sum_sub_distrib,Finset.sum_ite_eq',hi,hj,
    ite_true,ite_eq_right hi',ite_eq_right hj'] at he'
  norm_num at he'

/-- Permuting the coordinate functionals is the Weyl action of type A. -/
theorem exercise_21_11_orbit (K : Type*) [Field K] (S T : Finset I) (hc : S.card = T.card) :
    ∃ σ : Equiv.Perm I, ∑ i ∈ S, specialLinearEpsilon r K (σ i) =
      ∑ i ∈ T, specialLinearEpsilon r K i := by
  let f := S.orderEmbOfFin (rfl : S.card = S.card)
  let g := T.orderEmbOfFin hc.symm
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair f g f.injective g.injective
  refine ⟨σ,?_⟩
  have h (U : Finset I) (hu : U.card = S.card) (v : I → Dual K (specialLinearDiagonalCartan r K)) :
      ∑ i ∈ U, v i = ∑ i, v (U.orderEmbOfFin hu i) := by
    rw [← Finset.sum_image (U.orderEmbOfFin hu).injective.injOn, U.image_orderEmbOfFin_univ]
  rw [h S rfl (fun i => specialLinearEpsilon r K (σ i)),h T hc.symm]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (hσ i)

theorem exercise_21_11_highest (i : Fin r) :
    ∃ v : ⋀[K]^(i.val+1) (I → K), v ≠ 0 ∧
      (∀ h : H₀, ⁅h,v⁆ = specialLinearFundamentalWeight r K i h • v) ∧
      ∀ p q : I, p < q → ⁅Matrix.single p q (1 : K), v⁆ = 0 := by
  let S := Finset.Iic i.castSucc
  have hs : S.card = i.val+1 := by simp [S]
  refine ⟨basisWedge K S hs,basisWedge_ne_zero _ _,fun h => ?_,fun p q hpq => ?_⟩
  · rw [specialLinearFundamentalWeight_eq_sum]; exact exercise_21_11_weight S hs h
  exact lie_single_basisWedge_eq_zero_of_ne_of_mem_imp_mem S hs hpq.ne fun h =>
    Finset.mem_Iic.mpr (hpq.le.trans (Finset.mem_Iic.mp h))

open scoped TensorProduct
/-- The alternating basis indexed by k-subsets, with the tensor coordinates
of each basis vector given by the signed sum in exercise_21_11_expansion. -/
noncomputable def alternatingBasis (K : Type*) [Field K] [CharZero K] (n k : ℕ) :
    Module.Basis (Set.powersetCard (Fin n) k) K
      (LinearMap.range (altEmbed (K := K) (V := Fin n → K) (k := k))) :=
  ((Pi.basisFun K (Fin n)).exteriorPower k).map
    (LinearEquiv.ofInjective _ exercise_21_11_embedding)

theorem exercise_21_11_basis [CharZero K] (S : Set.powersetCard I k) :
    (alternatingBasis K (r+1) k S).val = altEmbed (basisWedge K S.val S.property) := by
  rw [alternatingBasis,Module.Basis.map_apply]
  rfl

theorem exercise_21_11_natural [CharZero K] [NeZero r] :
    LieModule.IsIrreducible K (SpecialLinear.sl I K) (I → K) ∧
      (∀ h : H₀, ⁅h, (Pi.single 0 1 : I → K)⁆ =
        specialLinearFundamentalWeight r K 0 h • (Pi.single 0 1 : I → K)) ∧
      (∀ i j : I, i < j → (Matrix.single i j (1 : K)).mulVec (Pi.single 0 1) = 0) := by
  refine ⟨?_,fun h => ?_,?_⟩
  · apply LieModule.IsIrreducible.mk
    intro N hn
    obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      ((LieSubmodule.toSubmodule_eq_bot N).not.mpr hn)
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hv0
    have step (u : I → K) (hu : u ∈ N) (i j : I) (h : i ≠ j) (hj : u j ≠ 0) :
        (Pi.single i 1 : I → K) ∈ N := by
      have he := N.lie_mem (x := SpecialLinear.single i j h (1 : K)) hu
      rw [LieSubalgebra.coe_bracket_of_module,Matrix.lie_apply,SpecialLinear.val_single,
        Matrix.single_mulVec_eq,one_mul] at he
      exact (N.toSubmodule.smul_mem_iff hj).mp he
    apply top_unique
    intro u _
    rw [← (Pi.basisFun K I).sum_repr u]
    apply sum_mem
    intro i _
    apply N.smul_mem
    rw [Pi.basisFun_apply]
    by_cases he : i = j
    · subst i
      obtain ⟨l,hl⟩ := exists_ne j
      exact step _ (step v hv l j hl hj) j l (Ne.symm hl) (by simp)
    exact step v hv i j he hj
  · rw [specialLinearFundamentalWeight_eq_sum,
      show Finset.Iic (Fin.castSucc (0 : Fin r)) = {0} by
        ext j; simp only [Finset.mem_Iic,Finset.mem_singleton,Fin.castSucc_zero]
        exact ⟨fun h => le_antisymm h (Fin.zero_le _),fun e => e.le⟩,Finset.sum_singleton]
    exact lie_specialLinearDiagonalCartan_pi_single h 0
  · intro i j hij
    rw [Matrix.single_mulVec_eq,Pi.single_eq_of_ne
      (lt_of_le_of_lt (Fin.zero_le i) hij).ne',mul_zero,zero_smul]

end HumphreysCh6
