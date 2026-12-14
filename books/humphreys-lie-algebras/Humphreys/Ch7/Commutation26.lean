import Humphreys.Ch7.ChevalleyGroup25_5
import TauCeti.Algebra.Lie.UniversalEnveloping.Commutation
import Mathlib.Algebra.Lie.TensorProduct

open LieModule Polynomial TauCeti.Associative
open scoped TensorProduct

namespace HumphreysCh7
variable {K L V W : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

omit [CharZero K] in
/-- Lemma 26.3D, for any integral eigenvector of the adjoint action. -/
theorem translate_polynomial {h x : L} {z : ℤ} (hz : ⁅h,x⁆ = z • x)
    (k : ℕ) (f : K[X]) :
    (UniversalEnvelopingAlgebra.ι K x)^k * aeval (UniversalEnvelopingAlgebra.ι K h) f =
      aeval (UniversalEnvelopingAlgebra.ι K h - ((k * z : ℤ) : UniversalEnvelopingAlgebra K L)) f *
        (UniversalEnvelopingAlgebra.ι K x)^k := by
  let X' := UniversalEnvelopingAlgebra.ι K x
  let H := UniversalEnvelopingAlgebra.ι K h
  have hrel : X' * H = (H + (-z) • (1 : UniversalEnvelopingAlgebra K L)) * X' := by
    have e : H * X' = X' * (H + z • (1 : UniversalEnvelopingAlgebra K L)) :=
      TauCeti.UniversalEnvelopingAlgebra.ι_mul_ι_eq_ι_mul_ι_add_zsmul_one hz
    rw [add_mul, e, mul_add, mul_smul_comm, mul_one, neg_smul, neg_mul, smul_mul_assoc, one_mul]
    abel
  have e : SemiconjBy (X'^k) H (H - ((k * z : ℤ) : UniversalEnvelopingAlgebra K L)) := by
    unfold SemiconjBy
    simpa only [nsmul_eq_mul, zsmul_eq_mul, mul_one, Int.cast_mul, Int.cast_natCast,
      Int.cast_neg, mul_neg, sub_eq_add_neg] using
        pow_mul_eq_add_nsmul_mul_pow hrel ((Commute.one_left _).smul_left (-z)) k
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, mul_add, add_mul, hp, hq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, aeval_C, aeval_C, map_pow, map_pow,
      aeval_X, aeval_X]
    rw [← mul_assoc, ← Algebra.commutes, mul_assoc, (e.pow_right n).eq, mul_assoc]

/-- Image in the ambient tensor product, with integral coefficients. -/
def tensorSpan (K : Type*) [Field K] [Module K V] [Module K W]
    (A : Submodule ℤ V) (B : Submodule ℤ W) : Submodule ℤ (V ⊗[K] W) :=
  Submodule.span ℤ {u | ∃ v ∈ A, ∃ w ∈ B, u = v ⊗ₜ[K] w}

def StablePowers (f : Module.End K V) (A : Submodule ℤ V) : Prop :=
  ∀ (n : ℕ) ⦃v⦄, v ∈ A → (n.factorial : K)⁻¹ • (f ^ n) v ∈ A

/-- Lemma 26.3A in endomorphism form. -/
theorem StablePowers.tensor {f : Module.End K V} {g : Module.End K W}
    {A : Submodule ℤ V} {B : Submodule ℤ W} (hf : StablePowers f A) (hg : StablePowers g B) :
    StablePowers (f.rTensor W + g.lTensor V) (tensorSpan K A B) := by
  have hc : Commute (f.rTensor W) (g.lTensor V) := by
    change f.rTensor W * g.lTensor V = g.lTensor V * f.rTensor W
    ext v w
    simp
  intro n u hu
  induction hu using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, smul_add]; exact Submodule.add_mem _ ha hb
  | smul z a _ ha => rw [map_zsmul, smul_comm]; exact Submodule.smul_mem _ z ha
  | mem u hu =>
    obtain ⟨v,hv,w,hw,rfl⟩ := hu
    rw [hc.add_pow', LinearMap.sum_apply, Finset.smul_sum]
    apply Submodule.sum_mem
    intro ij hij
    rw [← Nat.cast_smul_eq_nsmul K, LinearMap.smul_apply, smul_smul,
      Nat.inv_factorial_mul_choose n ij.1 ij.2 (Finset.mem_antidiagonal.mp hij),
      LinearMap.rTensor_pow, LinearMap.lTensor_pow, mul_apply_eq_comp,
      LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
    exact Submodule.subset_span ⟨_, hf ij.1 hv, _, hg ij.2 hw,
      by rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]⟩

variable [LieRingModule L V] [LieModule K L V] [LieRingModule L W] [LieModule K L W]

theorem tensor_stable (x : L) {A : Submodule ℤ V} {B : Submodule ℤ W}
    (ha : StablePowers (toEnd K L V x) A) (hb : StablePowers (toEnd K L W x) B) :
    StablePowers (toEnd K L (V ⊗[K] W) x) (tensorSpan K A B) :=
  ha.tensor hb

open LieAlgebra LieAlgebra.IsKilling

/-- Corollary 26.3, in base and induction-step form. The tail can
be any stable lattice, including any previous tensor power. -/
theorem adjoint_tensor_step [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
    {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
    {ω : L ≃ₗ⁅K⁆ L} {x : Weight K H L → L} (hx : TauCeti.IsChevalleySystem ω x)
    (α : Weight K H L) (B : Submodule ℤ V) :
    StablePowers (ad K L (x α)) hx.chevalleyLieLattice.toSubmodule ∧
    (StablePowers (toEnd K L V (x α)) B →
      StablePowers (toEnd K L (L ⊗[K] V) (x α))
        (tensorSpan K hx.chevalleyLieLattice.toSubmodule B)) := by
  have ha : StablePowers (ad K L (x α)) hx.chevalleyLieLattice.toSubmodule :=
    fun n _ hv => hx.inv_factorial_smul_ad_pow_mem_chevalleyLieLattice α n hv
  exact ⟨ha, fun hb => tensor_stable (x α) ha hb⟩

end HumphreysCh7
