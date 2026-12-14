import Humphreys.Ch7.SquareIdentity25_2c
import TauCeti.Algebra.Lie.Weights.Root.IntegralBasis

open RootPairing LieAlgebra LieAlgebra.IsKilling LieModule TauCeti

namespace HumphreysCh7

variable {ι K M N : Type*} [Finite ι] [Field K] [CharZero K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {P : RootPairing ι K M N} [P.IsCrystallographic] [P.IsReduced]

/-- Proposition 25.1(a,b). Reflection pairs the two ends and the two inner
positions of a string of at most four roots. The second value need not occur. -/
theorem string_lengths (B : P.InvariantForm) {i j : ι}
    (h : LinearIndependent K ![P.root i, P.root j]) :
    P.pairingIn ℤ j i = P.chainBotCoeff i j - P.chainTopCoeff i j ∧
    ∃ a b : K, ∀ n : ℤ, -(P.chainBotCoeff i j : ℤ) ≤ n → n ≤ P.chainTopCoeff i j →
      let v := P.root j + n • P.root i
      B.form v v = a ∨ B.form v v = b := by
  have hp := P.chainBotCoeff_sub_chainTopCoeff h
  refine ⟨hp.symm, ?_⟩
  let r : ℤ := P.chainBotCoeff i j
  let q : ℤ := P.chainTopCoeff i j
  let v (n : ℤ) := P.root j + n • P.root i
  let f (n : ℤ) := B.form (v n) (v n)
  have flip (n : ℤ) : f n = f (q - r - n) := by
    have e : P.reflection i (v n) = v (q - r - n) := by
      dsimp [v]
      rw [map_add, map_zsmul, reflection_apply_self, reflection_apply_root,
        ← P.algebraMap_pairingIn ℤ, ← hp, algebraMap_int_eq, Int.coe_castRingHom, Int.cast_smul_eq_zsmul]
      change P.root j - (r - q) • P.root i + n • -P.root i = _
      rw [sub_smul, sub_smul, sub_smul, smul_neg]
      abel
    exact (B.isOrthogonal_reflection i (v n) (v n)).symm.trans (by rw [e])
  have bound : r + q ≤ 3 := by
    dsimp [r, q]
    exact_mod_cast P.chainBotCoeff_add_chainTopCoeff_le_three (i := i) (j := j)
  refine ⟨f (-r), f (1-r), ?_⟩
  intro n hn hn'
  change -r ≤ n at hn
  change n ≤ q at hn'
  change f n = _ ∨ f n = _
  rcases show n = -r ∨ n = 1-r ∨ q-r-n = -r ∨ q-r-n = 1-r by omega with e|e|e|e
  · left; rw [e]
  · right; rw [e]
  · left; rw [flip n, e]
  · right; rw [flip n, e]

omit [P.IsReduced] in
/-- Equal lengths on the roots of this string rule out a backward step
when there is a forward step, by the parallelogram identity. -/
theorem no_backward_step (B : P.InvariantForm) {i j k : ι}
    (hk : P.root k = P.root i + P.root j)
    (hplus : B.form (P.root k) (P.root k) = B.form (P.root j) (P.root j))
    (hminus : ∀ l, P.root l = P.root j - P.root i →
      B.form (P.root l) (P.root l) = B.form (P.root j) (P.root j)) :
    P.chainBotCoeff i j = 0 := by
  apply P.chainBotCoeff_eq_zero_iff.mpr
  right
  rintro ⟨l, hl⟩
  have hm := hminus l hl
  rw [hk] at hplus
  rw [hl] at hm
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at hplus hm
  apply B.ne_zero i
  linear_combination hplus / 2 + hm / 2

variable {L : Type*} [LieRing L] [LieAlgebra K L] [LieAlgebra.IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H L] {ω : L ≃ₗ⁅K⁆ L} {x : Weight K H L → L}

/-- Theorem 25.2. The coroot lattice is expressed inside the Cartan. -/
theorem chevalley_table (hx : IsChevalleySystem ω x) (b : (rootSystem H).Base)
    (α β : Weight K H L) (ha : α.IsNonZero) (hb : β.IsNonZero) :
    ⁅(coroot α : L), (coroot β : L)⁆ = 0 ∧
    ⁅(coroot α : L), x β⁆ = rootCartanWeight β α • x β ∧
    ⁅x α, x (-α)⁆ = (coroot α : L) ∧
    coroot α ∈ Submodule.span ℤ ((rootSystem H).coroot '' b.support) ∧
    (LieModule.chainTopCoeff α β = 0 → ⁅x α, x β⁆ = 0) ∧
    ∀ γ : Weight K H L, γ.IsNonZero → (γ : H → K) = (α : H → K) + β →
      ⁅x α, x β⁆ = (LieModule.chainBotCoeff α β + 1) • x γ ∨
      ⁅x α, x β⁆ = -((LieModule.chainBotCoeff α β + 1) • x γ) := by
  refine ⟨lie_coroot_coroot_eq_zero α β, ?_, hx.toIsSl2System.lie_neg α ha,
    b.coroot_mem_span_int ⟨α, by simpa⟩, ?_, ?_⟩
  · rw [hx.toIsSl2System.lie_coroot_rootVector, Int.cast_smul_eq_zsmul]
  · intro hq
    apply hx.toIsSl2System.lie_eq_zero_of_rootSpace_add_eq_bot
    have ht := genWeightSpace_chainTopCoeff_add_one_nsmul_add α β (by simpa using ha)
    simpa [hq] using ht
  · intro γ hg h
    rw [hx.lie_eq_intStructureConstant_zsmul α β γ hg h]
    rcases hx.intStructureConstant_eq_natCast_or_eq_neg_natCast α β γ ha hb hg h with e|e
    · left; rw [e, Nat.cast_smul_eq_nsmul]
    · right; rw [e, neg_smul, Nat.cast_smul_eq_nsmul]

open Humphreys25_2c

/-- Exercise 25.3 for a genuine sum. In the absence of a sum both
forward string coefficients vanish for independent roots. -/
theorem string_symmetry (hx : IsChevalleySystem ω x)
    (α β γ : Weight K H L) (ha : α.IsNonZero) (hb : β.IsNonZero) (hg : γ.IsNonZero)
    (h : (γ : H → K) = (α : H → K) + β) :
    ((LieModule.chainTopCoeff α β * (LieModule.chainBotCoeff α β + 1) : ℕ) : K) /
      invForm (β : Module.Dual K H) (β : Module.Dual K H) =
    ((LieModule.chainTopCoeff β α * (LieModule.chainBotCoeff β α + 1) : ℕ) : K) /
      invForm (α : Module.Dual K H) (α : Module.Dual K H) := by
  have h₁ := (isChevalleySystem_structureConstant_sq_eq hx α β γ ha hb hg h).2.1
  have h₂ := (isChevalleySystem_structureConstant_sq_eq hx β α γ hb ha hg
    (h.trans (add_comm _ _))).2.1
  apply mul_right_cancel₀ (invForm_self_ne_zero hg)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc, ← h₁, ← h₂,
    hx.toIsSl2System.structureConstant_skew α β γ hg h, neg_sq]

/-- Exercise 25.4. Only length equalities within the component of
the two summands are used. -/
theorem simply_laced_sign (hx : IsChevalleySystem ω x)
    (α β γ : Weight K H L) (ha : α.IsNonZero) (hb : β.IsNonZero) (hg : γ.IsNonZero)
    (h : (γ : H → K) = (α : H → K) + β)
    (hp : invForm (γ : Module.Dual K H) (γ : Module.Dual K H) =
      invForm (β : Module.Dual K H) (β : Module.Dual K H))
    (hm : ∀ δ : H.root, (rootSystem H).root δ =
      (β : Module.Dual K H) - (α : Module.Dual K H) →
      invForm ((rootSystem H).root δ) ((rootSystem H).root δ) =
        invForm (β : Module.Dual K H) (β : Module.Dual K H)) :
    hx.intStructureConstant α β γ hg h = 1 ∨ hx.intStructureConstant α β γ hg h = -1 := by
  let i : H.root := ⟨α, by simpa⟩
  let j : H.root := ⟨β, by simpa⟩
  let k : H.root := ⟨γ, by simpa⟩
  have hk : (rootSystem H).root k = (rootSystem H).root i + (rootSystem H).root j := by
    ext z
    exact congrFun h z
  have he := no_backward_step (rootInvariantForm (H := H)) hk hp hm
  have hi := (isChevalleySystem_structureConstant_sq_eq hx α β γ ha hb hg h).1
  have hz : LieModule.chainBotCoeff α β = 0 := (rootSystem_chainCoeffs_eq hi).2.symm.trans he
  simpa [hz] using hx.intStructureConstant_eq_natCast_or_eq_neg_natCast α β γ ha hb hg h


/-- Exercise 25.3 including opposite roots and missing sums. For opposite
roots the Lie weight string passes through the zero weight. -/
theorem all_strings (hx : IsChevalleySystem ω x)
    (α β : Weight K H L) (ha : α.IsNonZero) (hb : β.IsNonZero) :
    ((LieModule.chainTopCoeff α β * (LieModule.chainBotCoeff α β + 1) : ℕ) : K) /
      invForm (β : Module.Dual K H) (β : Module.Dual K H) =
    ((LieModule.chainTopCoeff β α * (LieModule.chainBotCoeff β α + 1) : ℕ) : K) /
      invForm (α : Module.Dual K H) (α : Module.Dual K H) := by
  by_cases he : (α : H → K) + β = 0
  · have eq : β = -α := Weight.ext fun y => congrFun (eq_neg_of_add_eq_zero_right he) y
    subst β
    cases subsingleton_or_nontrivial L
    · exact IsEmpty.elim inferInstance α
    have ends (γ : Weight K H L) (hg : γ.IsNonZero) :
        LieModule.chainTopCoeff γ (-γ) = 2 ∧ LieModule.chainBotCoeff γ (-γ) = 0 := by
      have e : ((-γ : Weight K H L) : H → K) = (-1 : ℤ) • (γ : H → K) +
          (0 : Weight K H L) := by simp
      have t := chainTopCoeff_of_eq_zsmul_add γ 0 hg (-γ) (-1) e
      have s := chainBotCoeff_of_eq_zsmul_add γ 0 hg (-γ) (-1) e
      rw [chainTopCoeff_zero_right γ hg] at t
      rw [chainBotCoeff_zero_right γ hg] at s
      omega
    have e := ends (-α) hb
    rw [neg_neg] at e
    rw [(ends α ha).1,(ends α ha).2,e.1,e.2,Weight.toLinear_neg,map_neg,
      map_neg,LinearMap.neg_apply,neg_neg]
  by_cases h : genWeightSpace L ((α : H → K) + (β : H → K)) = ⊥
  · have zero (i j : Weight K H L) (hij : genWeightSpace L ((i : H → K) + (j : H → K)) = ⊥) :
        LieModule.chainTopCoeff i j = 0 := by
      by_contra hn
      apply genWeightSpace_nsmul_add_ne_bot_of_le (i : H → K) j (Nat.one_le_iff_ne_zero.mpr hn)
      rwa [one_smul]
    simp [zero α β h, zero β α (by rwa [add_comm])]
  exact string_symmetry hx α β ⟨_,h⟩ ha hb he rfl
end HumphreysCh7
