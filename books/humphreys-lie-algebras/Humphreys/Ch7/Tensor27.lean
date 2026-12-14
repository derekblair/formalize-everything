import Humphreys.Ch2.CompleteReducibility6
import Humphreys.Ch7.Commutation26
import Humphreys.Ch7.StabilizerLattice27_2
import Mathlib.LinearAlgebra.TensorProduct.Basis

open LieModule LieAlgebra LieAlgebra.IsKilling Humphreys27_1 TauCeti.Associative
open scoped TensorProduct
namespace HumphreysCh7
variable {K L V W : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

omit [CharZero K] in
theorem tensor_full [FiniteDimensional K V] [FiniteDimensional K W]
    {A : Submodule ℤ V} {B : Submodule ℤ W} (ha : IsFullZLattice K A) (hb : IsFullZLattice K B) :
    IsFullZLattice K (tensorSpan K A B) := by
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := hb
  let d := a.tensorProduct b
  refine ⟨d.reindex (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis d).symm), ?_⟩
  rw [Module.Basis.range_reindex]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,w,hw,rfl⟩
    induction hv using Submodule.span_induction with
    | zero => simp
    | add u v _ _ hu hv => rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ hu hv
    | smul z v _ hv => rw [← TensorProduct.smul_tmul']; exact Submodule.smul_mem _ z hv
    | mem v hv =>
      obtain ⟨i,rfl⟩ := hv
      induction hw using Submodule.span_induction with
      | zero => simp
      | add u v _ _ hu hv => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ hu hv
      | smul z v _ hv => rw [TensorProduct.tmul_smul]; exact Submodule.smul_mem _ z hv
      | mem w hw =>
        obtain ⟨j,rfl⟩ := hw
        exact Submodule.subset_span ⟨(i,j), a.tensorProduct_apply b i j⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact Submodule.subset_span ⟨_,Submodule.subset_span (Set.mem_range_self i),
      _,Submodule.subset_span (Set.mem_range_self j), a.tensorProduct_apply b i j⟩

variable [LieRingModule L V] [LieModule K L V] [LieRingModule L W] [LieModule K L W]
  [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  {x : Weight K H L → L}

noncomputable local instance : Algebra ℚ (UniversalEnvelopingAlgebra K L) :=
  Algebra.compHom _ (algebraMap ℚ K)

open TauCeti.UniversalEnvelopingAlgebra in
theorem invariant_iff {A : Submodule ℤ V} : IsKostantInvariant H x A ↔
    ∀ α : H.root, StablePowers (toEnd K L V (x α)) A := by
  have act (y : L) (n : ℕ) (v : V) :
      representation K L V (dividedPower n (UniversalEnvelopingAlgebra.ι K y)) v =
        (n.factorial : K)⁻¹ • (toEnd K L V y ^ n) v := by
    rw [dividedPower_def, Algebra.smul_def ((n.factorial : ℚ)⁻¹) _, map_mul, map_pow,
      representation_ι, mul_apply_eq_comp]
    change representation K L V (algebraMap K _ (algebraMap ℚ K (n.factorial : ℚ)⁻¹)) _ = _
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply]
    simp
  constructor
  · intro h α n v hv
    rw [← act]
    exact h _ (Subring.subset_closure (Set.mem_range_self (α,n))) _ hv
  · intro h u hu
    induction hu using Subring.closure_induction with
    | mem y hy =>
      obtain ⟨⟨α,n⟩,rfl⟩ := hy
      intro v hv
      rw [act]
      exact h α n hv
    | zero => simp
    | one => simp
    | add a b _ _ ha hb =>
      intro v hv
      rw [map_add, LinearMap.add_apply]
      exact A.add_mem (ha v hv) (hb v hv)
    | neg a _ ha =>
      intro v hv
      rw [map_neg, LinearMap.neg_apply]
      exact A.neg_mem (ha v hv)
    | mul a b _ _ ha hb =>
      intro v hv
      rw [map_mul, mul_apply_eq_comp]
      exact ha _ (hb v hv)

theorem tensor_admissible [FiniteDimensional K V] [FiniteDimensional K W]
    {A : Submodule ℤ V} {B : Submodule ℤ W}
    (ha : IsAdmissibleLattice H x A) (hb : IsAdmissibleLattice H x B) :
    IsAdmissibleLattice H x (tensorSpan K A B) :=
  ⟨tensor_full ha.1 hb.1, invariant_iff.mpr fun α =>
    tensor_stable _ (invariant_iff.mp ha.2 α) (invariant_iff.mp hb.2 α)⟩

/-- Test integrality of a covector by all rank-one operators with image in the lattice. -/
def dualTest (K : Type*) [Field K] [Module K V] (A : Submodule ℤ V) :
    Submodule ℤ (Module.Dual K V) where
  carrier := {f | ∀ v ∈ A, ∀ w ∈ A, f v • w ∈ A}
  zero_mem' := by simp
  add_mem' hf hg v hv w hw := by
    rw [LinearMap.add_apply, add_smul]
    exact A.add_mem (hf v hv w hw) (hg v hv w hw)
  smul_mem' z _ hf v hv w hw := by
    rw [LinearMap.smul_apply, smul_assoc]
    exact A.smul_mem z (hf v hv w hw)

omit [CharZero K] [FiniteDimensional K L] in
theorem dual_stable (y : L) {A : Submodule ℤ V} (ha : StablePowers (toEnd K L V y) A) :
    StablePowers (toEnd K L (Module.Dual K V) y) (dualTest K A) := by
  intro n f hf v hv w hw
  have e (m : ℕ) (u : V) :
      ((toEnd K L (Module.Dual K V) y ^ m) f) u =
        (-1 : K)^m * f ((toEnd K L V y ^ m) u) := by
    induction m generalizing u with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, toEnd_apply_apply, Module.Dual.lie_apply,
        ih, pow_succ, pow_succ, mul_apply_eq_comp, toEnd_apply_apply]
      ring
  have h := hf _ (ha n hv) w hw
  rw [map_smul, smul_eq_mul] at h
  rw [LinearMap.smul_apply, e, smul_eq_mul, mul_left_comm, ← smul_smul,
    ← show ((-1 : ℤ) : K) = -1 by simp, ← Int.cast_pow, Int.cast_smul_eq_zsmul]
  exact A.smul_mem _ h

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
omit [FiniteDimensional K L] in
open Module Humphreys27_2 in
/-- Exercise 27.3, second proof. Transport the tensor lattice through §6.1. -/
theorem stabilizer_stable [FiniteDimensional K V] (y : L) {A : Submodule ℤ V}
    (hf : IsFullZLattice K A) (ha : StablePowers (toEnd K L V y) A) :
    StablePowers (ad K L y) (stabilizerLattice L A) := by
  let e := HumphreysCh2.dualTensorHomLieEquiv (F := K) (L := L) (V := V) (W := V)
  obtain ⟨b,hb⟩ := hf
  intro n z hz
  let t := ∑ i, b.coord i ⊗ₜ[K] ⁅z,b i⁆
  have ht : t ∈ tensorSpan K (dualTest K A) A := by
    apply Submodule.sum_mem
    intro i _
    refine Submodule.subset_span ⟨b.coord i, ?_, _, hz _ (hb ▸
      Submodule.subset_span (Set.mem_range_self i)), rfl⟩
    intro v hv w hw
    rw [hb] at hv
    induction hv using Submodule.span_induction with
    | zero => simp
    | add u v _ _ hu hv => rw [map_add, add_smul]; exact A.add_mem hu hv
    | smul r u _ hu => rw [map_zsmul, smul_assoc]; exact A.smul_mem _ hu
    | mem u hu =>
      obtain ⟨j,rfl⟩ := hu
      simp [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
      split <;> simp [hw]
  have he (m : ℕ) : e ((toEnd K L _ y ^ m) t) = toEnd K L V ((ad K L y ^ m) z) := by
    induction m with
    | zero =>
      simp only [pow_zero, one_apply_eq_self, t, map_sum]
      ext v
      change (∑ i, dualTensorHom K V V (b.coord i ⊗ₜ[K] ⁅z,b i⁆)) v = toEnd K L V z v
      simp only [LinearMap.sum_apply, dualTensorHom_apply, Basis.coord_apply]
      simpa only [map_sum, map_smul, toEnd_apply_apply] using congrArg (toEnd K L V z) (b.sum_repr v)
    | succ m ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, toEnd_apply_apply,
        show ∀ u, e ⁅y,u⁆ = ⁅y,e u⁆ from fun _ => e.map_lie', ih, ad_apply, LieHom.map_lie]
      rfl
  have ht' := tensor_stable y (dual_stable y ha) ha n ht
  intro v hv
  suffices h : ∀ u ∈ tensorSpan K (dualTest K A) A, e u v ∈ A by
    have d := h _ ht'
    rw [map_smul, he, ← map_smul] at d
    exact d
  intro u hu
  induction hu using Submodule.span_induction with
  | zero => simp
  | add u w _ _ hu hw => rw [map_add, LinearMap.add_apply]; exact A.add_mem hu hw
  | smul r u _ hu => rw [map_zsmul, LinearMap.smul_apply]; exact A.smul_mem _ hu
  | mem u hu =>
    obtain ⟨f,hf,w,hw,rfl⟩ := hu
    change dualTensorHom K V V (f ⊗ₜ[K] w) v ∈ A
    rw [dualTensorHom_apply]
    exact hf v hv w hw

end HumphreysCh7
