import Mathlib.Basic.Complex.BigOperators
import Humphreys.Ch7.RootStrings25
import Mathlib.LinearAlgebra.Complex.Module

/-! Exercise 25.7. The real generators are indexed by the simple coroots
and two copies of the positive roots. -/
noncomputable section
namespace HumphreysCh7.Compact
open LieAlgebra LieAlgebra.IsKilling LieModule Module Complex
open scoped Classical
variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra ℝ L] [IsScalarTower ℝ ℂ L]
  [IsKilling ℂ L] [FiniteDimensional ℂ L]
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] [IsTriangularizable ℂ H L]
  {ω : L ≃ₗ⁅ℂ⁆ L} {x : Weight ℂ H L → L}
  (hx : TauCeti.IsChevalleySystem ω x) (b : (rootSystem H).Base)
local notation "Z" => hx.chevalleyLieLattice

def family (b : (rootSystem H).Base) (x : Weight ℂ H L → L) :
    b.support ⊕ (Bool × {i : H.root // b.IsPos i}) → L
  | .inl i => I • (coroot (i : Weight ℂ H L) : L)
  | .inr (false,i) => x i.val - x (-(i.val : Weight ℂ H L))
  | .inr (true,i) => I • (x i.val + x (-(i.val : Weight ℂ H L)))

local notation "C₀" => Submodule.span ℝ (Set.range (family b x))
include hx

omit [IsScalarTower ℝ ℂ L] in
private theorem projections (z : L) (hz : z ∈ Z) :
    z + ω z ∈ C₀ ∧ I • (z - ω z) ∈ C₀ := by
  have roots (i : H.root) :
      x i - x (-(i : Weight ℂ H L)) ∈ C₀ ∧ I • (x i + x (-(i : Weight ℂ H L))) ∈ C₀ := by
    rcases RootPairing.Base.IsPos.or_neg b i with hi|hi
    · exact ⟨Submodule.subset_span ⟨.inr (false,⟨i,hi⟩),rfl⟩,
        Submodule.subset_span ⟨.inr (true,⟨i,hi⟩),rfl⟩⟩
    · rw [RootPairing.indexNeg_neg, rootSystem_reflectionPerm_self_eq_neg] at hi
      have h₁ := Submodule.subset_span (R := ℝ)
        (Set.mem_range_self (f := family b x) (.inr (false,⟨-i,hi⟩)))
      have h₂ := Submodule.subset_span (R := ℝ)
        (Set.mem_range_self (f := family b x) (.inr (true,⟨-i,hi⟩)))
      simpa [family, add_comm] using And.intro (Submodule.neg_mem _ h₁) h₂
  have main (a : Z) : a.val + ω a.val ∈ C₀ ∧ I • (a.val - ω a.val) ∈ C₀ := by
    have ha : a ∈ Submodule.span ℤ (Set.range (hx.rootSimpleCorootBasis b)) := by
      rw [Basis.span_eq]; trivial
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      cases i with
      | inl i => simpa [hx.map_root, sub_eq_add_neg] using roots i
      | inr i =>
        have h : I • (coroot (i : Weight ℂ H L) : L) ∈ C₀ :=
          Submodule.subset_span ⟨.inl i,rfl⟩
        simpa [hx.map_coroot, sub_eq_add_neg, smul_add] using And.intro
          (Submodule.zero_mem C₀) (Submodule.add_mem C₀ h h)
    | zero => simp
    | add a c _ _ ha hc =>
      change a.val + c.val + ω (a.val + c.val) ∈ C₀ ∧ I • (a.val + c.val - ω (a.val + c.val)) ∈ C₀
      rw [map_add, add_add_add_comm, add_sub_add_comm, smul_add]
      exact ⟨Submodule.add_mem _ ha.1 hc.1,Submodule.add_mem _ ha.2 hc.2⟩
    | smul r a _ ha =>
      change r • a.val + ω (r • a.val) ∈ C₀ ∧ I • (r • a.val - ω (r • a.val)) ∈ C₀
      rw [map_zsmul, ← smul_add, ← smul_sub, smul_comm I]
      exact ⟨zsmul_mem ha.1 _,zsmul_mem ha.2 _⟩
  exact main ⟨z,hz⟩

theorem basis :
    LinearIndependent ℂ (family b x) ∧ Submodule.span ℂ (Set.range (family b x)) = ⊤ := by
  let D := Submodule.span ℂ (Set.range (family b x))
  have le : C₀ ≤ D.restrictScalars ℝ :=
    Submodule.span_le.mpr fun _ h => Submodule.subset_span h
  have sp : D = ⊤ := by
    apply top_unique
    rw [← hx.span_chevalleyLieLattice_eq_top]
    apply Submodule.span_le.mpr
    intro z hz
    obtain ⟨h,k⟩ := projections hx b z hz
    have d := D.smul_mem (-I) (le k)
    rw [smul_smul, neg_mul, I_mul_I, neg_neg, one_smul] at d
    have e := D.smul_mem (2 : ℂ)⁻¹ (D.add_mem (le h) d)
    rwa [show z + ω z + (z - ω z) = (2 : ℂ) • z by rw [two_smul]; abel,
      inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)] at e
  refine ⟨linearIndependent_of_top_le_span_of_card_eq_finrank sp.ge ?_,sp⟩
  rw [TauCeti.finrank_eq_finrank_cartan_add_two_mul_card_isPos H b,
    finrank_eq_card_basis b.toCoweightBasis, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_subtype, Fintype.card_subtype]

omit [LieAlgebra ℝ L] [IsScalarTower ℝ ℂ L] in
private theorem generators (i : b.support ⊕ (Bool × {i : H.root // b.IsPos i})) :
    ∃ u ∈ Z, (family b x i = u ∧ ω u = u) ∨ (family b x i = I • u ∧ ω u = -u) := by
  rcases i with i|⟨_|_,i⟩
  · exact ⟨_,hx.coroot_mem_chevalleyLieLattice i,Or.inr ⟨rfl,hx.map_coroot _⟩⟩
  · refine ⟨_,(Z).sub_mem (hx.rootVector_mem_chevalleyLieLattice i.val)
      (hx.rootVector_mem_chevalleyLieLattice (-i.val.val)),Or.inl ⟨rfl,?_⟩⟩
    rw [map_sub, hx.map_root, hx.map_root, neg_neg]; abel
  · refine ⟨_,(Z).add_mem (hx.rootVector_mem_chevalleyLieLattice i.val)
      (hx.rootVector_mem_chevalleyLieLattice (-i.val.val)),Or.inr ⟨rfl,?_⟩⟩
    rw [map_add, hx.map_root, hx.map_root, neg_neg]; abel

omit [IsScalarTower ℝ ℂ L] in
theorem closed (z w : L) (hz : z ∈ C₀) (hw : w ∈ C₀) : ⁅z,w⁆ ∈ C₀ := by
  have half (y : L) (h : y + y ∈ C₀) : y ∈ C₀ := by
    rw [← two_smul ℝ] at h
    simpa using Submodule.smul_mem C₀ (2 : ℝ)⁻¹ h
  have even (y : L) (h : y ∈ Z) (e : ω y = y) : y ∈ C₀ :=
    half y (by simpa [e] using (projections hx b y h).1)
  have odd (y : L) (h : y ∈ Z) (e : ω y = -y) : I • y ∈ C₀ :=
    half _ (by simpa [e,smul_add] using (projections hx b y h).2)
  induction hz using Submodule.span_induction with
  | zero => simp
  | add a c _ _ ha hc => rw [add_lie]; exact Submodule.add_mem _ ha hc
  | smul r a _ ha => rw [smul_lie]; exact Submodule.smul_mem _ _ ha
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    induction hw using Submodule.span_induction with
    | zero => simp
    | add a c _ _ ha hc => rw [lie_add]; exact Submodule.add_mem _ ha hc
    | smul r a _ ha => rw [lie_smul]; exact Submodule.smul_mem _ _ ha
    | mem a ha =>
      obtain ⟨j,rfl⟩ := ha
      obtain ⟨u,hu,eu⟩ := generators hx b i
      obtain ⟨v,hv,ev⟩ := generators hx b j
      have h := (Z).lie_mem hu hv
      rcases eu with ⟨e,p⟩|⟨e,p⟩ <;> rcases ev with ⟨d,q⟩|⟨d,q⟩ <;> rw [e,d]
      · exact even _ h (by rw [LieEquiv.map_lie,p,q])
      · rw [lie_smul]; exact odd _ h (by rw [LieEquiv.map_lie,p,q,lie_neg])
      · rw [smul_lie]; exact odd _ h (by rw [LieEquiv.map_lie,p,q,neg_lie])
      · rw [smul_lie, lie_smul, smul_smul, I_mul_I, neg_one_smul]
        exact Submodule.neg_mem _ (even _ h (by rw [LieEquiv.map_lie,p,q,neg_lie,lie_neg,neg_neg]))

def realForm (hx : TauCeti.IsChevalleySystem ω x) (b : (rootSystem H).Base) :
    LieSubalgebra ℝ L where
  toSubmodule := Submodule.span ℝ (Set.range (family b x))
  lie_mem' := fun {z w} => closed hx b z w

omit hx in
omit [IsKilling ℂ L] [FiniteDimensional ℂ L] in
theorem restriction {ι : Type*} [Fintype ι] (d : Basis ι ℂ L) (A : LieSubalgebra ℝ L)
    (h : A.toSubmodule = Submodule.span ℝ (Set.range d)) (z w : A) :
    killingForm ℂ L z.val w.val = (killingForm ℝ A z w : ℂ) := by
  classical
  let e : Basis ι ℝ A := (d.restrictScalars ℝ).map (LinearEquiv.ofEq _ _ h.symm)
  change LinearMap.trace ℂ L (ad ℂ L z.val ∘ₗ ad ℂ L w.val) =
    (LinearMap.trace ℝ A (ad ℝ A z ∘ₗ ad ℝ A w) : ℂ)
  rw [LinearMap.trace_eq_matrix_trace ℂ d, LinearMap.trace_eq_matrix_trace ℝ e,
    Matrix.trace, Matrix.trace, ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,Matrix.diag_apply,LinearMap.toMatrix_apply,LinearMap.toMatrix_apply,
    Basis.map_repr]
  have ei : (e i).val = d i := by
    simp only [e, Basis.map_apply]
    exact d.restrictScalars_apply ℝ i
  have eq := d.restrictScalars_repr_apply ℝ
    ((LinearEquiv.ofEq _ _ h.symm).symm (⁅z,⁅w,e i⁆⁆ : A)) i
  change d.repr ⁅z.val,⁅w.val,d i⁆⁆ i = _
  rw [← ei]
  exact eq.symm

local notation "κ" => killingForm ℂ L
omit hx in
omit [LieAlgebra ℝ L] [IsScalarTower ℝ ℂ L] in
private theorem cartan (h k : H) :
    κ h.val k.val = ∑ i : H.root, i.val h * i.val k := by
  change (κ).restrict H.toSubmodule h k = _
  rw [restrict_killingForm_eq_sum, ← Finset.sum_coe_sort]
  simp [LinearMap.sum_apply,LinearMap.smulRight_apply]
  rfl

omit hx in
omit [LieAlgebra ℝ L] [IsScalarTower ℝ ℂ L] in
private theorem real_coroot (α β : Weight ℂ H L) : (α (coroot β)).im = 0 := by
  obtain ⟨r,hr⟩ := TauCeti.isIntegralWeight_of_weight α β
  change α (coroot β) = r at hr
  simp [hr]

omit [LieAlgebra ℝ L] [IsScalarTower ℝ ℂ L] in
private theorem opposite (i : H.root) :
    0 < (κ (x i) (x (-i.val))).re := by
  have hi := LieSubalgebra.isNonZero_coe_root i
  let h := (coroot i.val : L)
  have e : κ h h = 2 * κ (x i) (x (-i.val)) := by
    calc
      _ = κ h ⁅x i,x (-i.val)⁆ := by rw [hx.toIsSl2System.lie_neg _ hi]
      _ = κ ⁅h,x i⁆ (x (-i.val)) := (traceForm_apply_lie_apply ℂ L L _ _ _).symm
      _ = _ := by
        unfold h
        rw [hx.toIsSl2System.lie_coroot, root_apply_coroot hi, map_smul,
          LinearMap.smul_apply, smul_eq_mul]
  have p : 0 < (κ h h).re := by
    unfold h
    rw [cartan, re_sum]
    apply Finset.sum_pos'
    · intro j _
      rw [mul_re,real_coroot,zero_mul,sub_zero]
      exact mul_self_nonneg _
    · exact ⟨i,Finset.mem_univ _,by rw [root_apply_coroot hi]; norm_num⟩
  rw [e,mul_re] at p
  norm_num at p
  linarith

open scoped ComplexConjugate
omit hx in
private theorem coordinates (z : L) (hz : z ∈ C₀) :
    ∃ (h : H) (c : H.root → ℂ), (∀ i : H.root, (i.val h).re = 0) ∧
      (∀ i, c (-i) = -conj (c i)) ∧ z = h.val + ∑ i : H.root, c i • x i := by
  have pair (j : H.root) (t : ℂ) :
      ∃ c : H.root → ℂ, (∀ i, c (-i) = -conj (c i)) ∧
        t • x j - conj t • x (-j.val) = ∑ i : H.root, c i • x i := by
    refine ⟨fun i => (if i = j then t else 0) - (if i = -j then conj t else 0),?_,?_⟩
    · intro i
      simp only [show (-i = j) ↔ i = -j from neg_eq_iff_eq_neg, show (-i = -j) ↔ i = j from neg_inj]
      split_ifs <;> simp only [map_sub,map_zero,starRingEnd_self_apply] <;> abel
    · simp [sub_smul,Finset.sum_sub_distrib,ite_smul]
  induction hz using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    rcases i with i|⟨_|_,i⟩
    · refine ⟨I • coroot (i : Weight ℂ H L),0,fun j => ?_,by simp,by simp [family]⟩
      rw [← Weight.toLinear_apply, map_smul, Weight.toLinear_apply, smul_eq_mul,
        mul_re, I_re, I_im, real_coroot]
      ring
    · obtain ⟨c,hc,eq⟩ := pair i.val 1
      exact ⟨0,c,by intro j; rw [← Weight.toLinear_apply,map_zero,zero_re],hc,by simpa [family] using eq⟩
    · obtain ⟨c,hc,eq⟩ := pair i.val I
      exact ⟨0,c,by intro j; rw [← Weight.toLinear_apply,map_zero,zero_re],hc,by simpa [family,smul_add] using eq⟩
  | zero => exact ⟨0,0,by intro j; rw [← Weight.toLinear_apply,map_zero,zero_re],by simp,by simp⟩
  | add a d _ _ ha hd =>
    obtain ⟨h,c,hh,hc,rfl⟩ := ha
    obtain ⟨k,f,hk,hf,rfl⟩ := hd
    refine ⟨h+k,c+f,fun i => ?_,fun i => ?_,?_⟩
    · rw [← Weight.toLinear_apply, map_add, add_re, Weight.toLinear_apply,
        Weight.toLinear_apply, hh,hk,add_zero]
    · simp [hc,hf,add_comm]
    · simp only [Pi.add_apply, add_smul,Finset.sum_add_distrib,show (h+k : H).val = h.val + k.val from rfl]
      abel
  | smul r a _ ha =>
    obtain ⟨h,c,hh,hc,rfl⟩ := ha
    refine ⟨(r : ℂ) • h,fun i => (r : ℂ) * c i,fun i => ?_,fun i => ?_,?_⟩
    · rw [← Weight.toLinear_apply, map_smul, Weight.toLinear_apply, smul_eq_mul,
        mul_re, ofReal_im,hh]; ring
    · simp [hc]
    · rw [← algebraMap_smul ℂ r, smul_add, Finset.smul_sum]
      simp only [mul_smul]; rfl

omit [LieAlgebra ℝ L] [IsScalarTower ℝ ℂ L] in
private theorem diagonal (h : H) (c : H.root → ℂ) :
    let z := h.val + ∑ i : H.root, c i • x i
    κ z z = κ h.val h.val + ∑ i : H.root, c i * c (-i) * κ (x i) (x (-i.val)) := by
  have hz : h.val ∈ rootSpace H 0 := by rw [rootSpace_zero_eq]; exact h.property
  have orth (i : H.root) : κ (x i) h.val = 0 :=
    killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero ℂ L H
      (hx.toIsSl2System.mem_rootSpace _) hz (by rw [add_zero]; exact LieSubalgebra.isNonZero_coe_root i)
  have orth' (i : H.root) : κ h.val (x i) = 0 :=
    (traceForm_comm ℂ L L _ _).trans (orth i)
  dsimp only
  rw [map_add (κ),LinearMap.add_apply,map_add (κ h.val),map_sum (κ),LinearMap.sum_apply]
  simp only [map_sum,map_smul,LinearMap.smul_apply,orth',smul_zero,Finset.sum_const_zero,add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_add,orth,zero_add,map_sum,Finset.sum_eq_single (-i)]
  · simp [smul_eq_mul,mul_assoc]
  · intro j _ hj
    have ne : (i.val : H → ℂ) + (j.val : H → ℂ) ≠ 0 := by
      intro e
      apply hj
      apply Subtype.ext
      apply Weight.ext
      exact fun y => congrFun (eq_neg_of_add_eq_zero_right e) y
    rw [map_smul, killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero ℂ L H
      (hx.toIsSl2System.mem_rootSpace _) (hx.toIsSl2System.mem_rootSpace _) ne, smul_zero]
  · simp

theorem negative (z : L) (hz : z ∈ C₀) (hne : z ≠ 0) : (κ z z).re < 0 := by
  obtain ⟨h,c,hh,hc,rfl⟩ := coordinates b z hz
  rw [diagonal hx,cartan,add_re,re_sum,re_sum,← Finset.sum_add_distrib]
  let val (i : H.root) := (i.val h * i.val h).re +
    (c i * c (-i) * κ (x i) (x (-i.val))).re
  have eq (i : H.root) : val i = -((i.val h).im ^ 2) -
      ((c i).re^2 + (c i).im^2) * (κ (x i) (x (-i.val))).re := by
    unfold val
    rw [hc]
    simp only [mul_re,mul_im,hh,neg_re,neg_im,conj_re,conj_im]
    ring
  have nn (i : H.root) : val i ≤ 0 := by
    rw [eq]
    have := opposite hx i
    exact sub_nonpos.mpr (le_trans (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  change ∑ i, val i < 0
  apply lt_of_le_of_ne (Finset.sum_nonpos fun i _ => nn i)
  intro hsum
  have zero := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => nn i)).mp hsum
  have both (i : H.root) : i.val h = 0 ∧ c i = 0 := by
    have hi := zero i (Finset.mem_univ i)
    rw [eq,sub_eq_zero] at hi
    have hp := opposite hx i
    have sqs : (c i).re^2 + (c i).im^2 = 0 := by
      by_contra hn
      have hp' : 0 < (c i).re^2 + (c i).im^2 := lt_of_le_of_ne (by positivity) (Ne.symm hn)
      exact (not_lt_of_ge (neg_nonpos.mpr (sq_nonneg _))) (hi.symm ▸ mul_pos hp' hp)
    rw [sqs,zero_mul] at hi
    exact ⟨Complex.ext (hh i) (by simp; nlinarith),Complex.ext (by simp; nlinarith)
      (by simp; nlinarith)⟩
  have hzero : h = 0 := by
    change h ∈ (⊥ : Submodule ℂ H)
    rw [← ker_restrict_eq_bot_of_isCartanSubalgebra ℂ L H, LinearMap.mem_ker]
    ext1 k
    change κ h.val k.val = 0
    rw [cartan]
    exact Finset.sum_eq_zero fun i _ => by rw [(both i).1,zero_mul]
  apply hne
  simp [hzero,fun i => (both i).2]

theorem compact_form :
    LinearIndependent ℂ (family b x) ∧ Submodule.span ℂ (Set.range (family b x)) = ⊤ ∧
    (∀ z w : realForm hx b, κ z.val w.val = (killingForm ℝ (realForm hx b) z w : ℂ)) ∧
    ∀ z : realForm hx b, z ≠ 0 → killingForm ℝ (realForm hx b) z z < 0 := by
  obtain ⟨li,sp⟩ := basis hx b
  let d := Basis.mk li sp.ge
  have h := restriction d (realForm hx b) (by simp only [d,Basis.coe_mk]; rfl)
  refine ⟨li,sp,h,fun z hz => ?_⟩
  have q := negative hx b z.val z.property (fun e => hz (Subtype.ext e))
  rwa [h,ofReal_re] at q

end HumphreysCh7.Compact
