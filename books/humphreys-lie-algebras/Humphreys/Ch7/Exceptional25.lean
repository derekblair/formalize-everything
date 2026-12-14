import TauCeti.Algebra.Lie.Sl2.Standard
import Humphreys.Ch5.Cayley19
import Mathlib.Algebra.Lie.Quotient

open TauCeti TauCeti.Octonion Matrix LieAlgebra

noncomputable section
namespace HumphreysCh7.Exceptional

variable {K : Type*} [Field K]
local notation "S" => SpecialLinear.sl (Fin 3) K
local notation "D" => derivationLieAlgebra K (Octonion K)
local notation "V" => Fin 3 → K

/-- Exercise 25.12. In the frame of Exercise 19.6 the printed pair
g₁, g₋₁ corresponds to the lower and upper parameters, in that order.
The coroot normalization would require the opposite eigenvalue. -/
theorem wrong_sign [CharZero K] :
    let u : V := Pi.single 0 1
    ¬ IsSl2Triple ⁅lowerDerivation u,upperDerivation u⁆
      (lowerDerivation u) (upperDerivation u) := by
  intro u h
  have he := h.lie_h_f_nsmul
  rw [← lie_skew (lowerDerivation u) (upperDerivation u),neg_lie,lie_upperDerivation_lowerDerivation,
    lie_slDerivation_upperDerivation,two_smul] at he
  have val := congrArg (fun d : D => (d.val (⟨1,0,0,0⟩ : Octonion K)).v 0) he
  norm_num [u, Matrix.vecMulVec, Matrix.mulVec,dotProduct,Fin.sum_univ_succ] at val

variable [CharP K 3]

def scalar (c : K) : S :=
  ⟨c • 1, LinearMap.mem_ker.mpr (by simp [show (3 : K) = 0 from by
    exact_mod_cast CharP.cast_eq_zero K 3])⟩

variable (K) in
def scalarLine : LieIdeal K S where
  carrier := {x | ∃ c : K, x = scalar c}
  zero_mem' := ⟨0,by ext; simp [scalar]⟩
  add_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b,Subtype.ext (add_smul a b _).symm⟩
  smul_mem' := by
    rintro a _ ⟨b,rfl⟩
    exact ⟨a*b,Subtype.ext (smul_smul a b _)⟩
  lie_mem := by
    rintro x _ ⟨a,rfl⟩
    refine ⟨0,Subtype.ext ?_⟩
    change ⁅x.val,a • (1 : Matrix (Fin 3) (Fin 3) K)⁆ = (0 : K) • 1
    rw [LieRing.of_associative_ring_bracket,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,
      sub_self,zero_smul]

variable (K) in
def block : D →ₗ[K] S :=
  (LinearMap.fst K _ _).comp tripleEquivDerivationLieAlgebra.symm.toLinearMap

omit [CharP K 3] in
@[simp] theorem block_triple (m : S) (u v : V) :
    block K (derivationOfTriple (m,u,v)) = m :=
  congrArg Prod.fst (tripleEquivDerivationLieAlgebra.symm_apply_apply (m,u,v))

omit [CharP K 3] in
@[simp] theorem block_sl (m : S) : block K (slDerivation m) = m := by
  simpa using block_triple m 0 0

omit [CharP K 3] in
@[simp] theorem block_upper (u : V) : block K (upperDerivation u) = 0 := by
  simpa using block_triple (0 : S) u 0

omit [CharP K 3] in
@[simp] theorem block_lower (u : V) : block K (lowerDerivation u) = 0 := by
  simpa using block_triple (0 : S) 0 u

theorem cross_scalar (u v : V) : (scalarLine K).mkQ (slOfVectors u v) = 0 := by
  rw [LieIdeal.mkQ_eq_zero]
  refine ⟨u ⬝ᵥ v, Subtype.ext ?_⟩
  have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  simp [scalar,h3]

variable (K) in
/-- Project off the short root spaces and take the long-root block modulo scalars. -/
def project : D →ₗ⁅K⁆ (↥S ⧸ scalarLine K) where
  __ := (scalarLine K).mkQ.toLinearMap.comp (block K)
  map_lie' := by
    intro x y
    change (scalarLine K).mkQ (block K ⁅x,y⁆) =
      ⁅(scalarLine K).mkQ (block K x),(scalarLine K).mkQ (block K y)⁆
    obtain ⟨⟨m,u,v⟩,rfl⟩ := derivationOfTriple_surjective x
    obtain ⟨⟨p,r,s⟩,rfl⟩ := derivationOfTriple_surjective y
    rw [block_triple, block_triple,derivationOfTriple_apply,derivationOfTriple_apply]
    simp only [add_lie,lie_add]
    rw [← lie_skew (upperDerivation u) (slDerivation p),
      ← lie_skew (lowerDerivation v) (slDerivation p),
      ← lie_skew (lowerDerivation v) (upperDerivation r),
      ← (slDerivation (R := K)).map_lie]
    simp only [lie_upperDerivation_upperDerivation,lie_lowerDerivation_lowerDerivation,
      lie_upperDerivation_lowerDerivation,lie_slDerivation_upperDerivation,
      lie_slDerivation_lowerDerivation,map_neg,map_add,block_sl,block_upper,block_lower,
      neg_zero,add_zero,zero_add,cross_scalar]
    exact (scalarLine K).mkQ.map_lie m p


/-- Exercise 25.10. The quotient representation is the adjoint action
on sl₃ modulo scalars, pulled back along the long-root projection. -/
theorem seven_dimensional (K : Type*) [Field K] [CharP K 3] :
    Module.finrank K (project K).ker = 7 ∧ Function.Surjective (project K) ∧
    ∀ x y, project K ⁅x,y⁆ = ⁅project K x,project K y⁆ := by
  have surj : Function.Surjective (project K) := by
    intro x
    obtain ⟨m,rfl⟩ := (scalarLine K).surjective_mkQ x
    refine ⟨slDerivation m,?_⟩
    change (scalarLine K).mkQ (block K (slDerivation m)) = _
    rw [block_sl]
  refine ⟨?_,surj,fun x y => (project K).map_lie x y⟩
  have hline : (scalarLine K).toSubmodule = Submodule.span K {scalar (1 : K)} := by
    ext m
    rw [Submodule.mem_span_singleton]
    change (∃ c : K, m = scalar c) ↔ _
    have e (c : K) : c • scalar (1 : K) = scalar c := by
      apply Subtype.ext
      change c • ((1 : K) • (1 : Matrix (Fin 3) (Fin 3) K)) = _
      rw [one_smul]
      rfl
    simp only [e,eq_comm]
  have hn : scalar (1 : K) ≠ 0 := by
    intro e
    have := congrArg (fun m : SpecialLinear.sl (Fin 3) K => m.val 0 0) e
    simp [scalar] at this
  have line := (scalarLine K).toSubmodule.finrank_quotient_add_finrank
  have dl : Module.finrank K (scalarLine K).toSubmodule = 1 := by
    rw [hline,finrank_span_singleton hn]
  rw [dl,finrank_sl] at line
  norm_num at line
  have dim := (project K).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,finrank_derivationLieAlgebra] at dim
  change Module.finrank K (project K).toLinearMap.ker = 7
  change Module.finrank K (↥(SpecialLinear.sl (Fin 3) K) ⧸ scalarLine K) = 7 at line
  omega

end HumphreysCh7.Exceptional
