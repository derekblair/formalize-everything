import Humphreys.Ch6.Difference
/-! # Exercise 20.2(c). A simple module without weights -/
noncomputable section
namespace HumphreysCh6
open Module LieModule HumphreysCh1 HumphreysCh2 TauCeti
attribute [local instance 100] LieRing.ofAssociativeRing
variable (K : Type*) [Field K] [CharZero K]
local notation "S" => Sl2 K
local notation "U" => UniversalEnvelopingAlgebra K (Sl2 K)
local notation "ι₀" => UniversalEnvelopingAlgebra.ι K

/-- Translation on functions supplies a nonzero vector killed by 1 − x. -/
theorem no_left_inverse (u : U) : u * (1 - ι₀ (sl2X K)) ≠ 1 := by
  let E : End K (K → K) :=
    { toFun := fun f t => f (t-2)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let F : End K (K → K) :=
    { toFun := fun f t => -(t*(t+2)/4) * f (t+2)
      map_add' := by intros; ext; simp [mul_add]
      map_smul' := by intros; ext; simp; ring }
  let A : End K (K → K) :=
    { toFun := fun f t => t * f t
      map_add' := by intros; ext; simp [mul_add]
      map_smul' := by intros; ext; simp; ring }
  have h1 : ⁅E,F⁆ = A := by
    ext f t
    simp [Ring.lie_def,E,F,A, mul_apply_eq_comp]; ring
  have h2 : ⁅A,E⁆ = (2 : K) • E := by
    ext f t
    simp [Ring.lie_def,E,A, mul_apply_eq_comp]; ring
  have h3 : ⁅A,F⁆ = -((2 : K) • F) := by
    ext f t
    simp [Ring.lie_def,F,A, mul_apply_eq_comp]; ring
  let ρ := UniversalEnvelopingAlgebra.lift K (sl2RepOfOps E F A h1 h2 h3)
  have he : ρ (ι₀ (sl2X K)) = E := by
    unfold ρ; rw [UniversalEnvelopingAlgebra.lift_ι_apply,sl2RepOfOps_sl2X]
  intro h
  have hh := congrArg ρ h
  rw [map_mul,map_sub,he,map_one] at hh
  let v := fun _ : K => (1 : K)
  have hv := DFunLike.congr_fun hh v
  rw [mul_apply_eq_comp,LinearMap.sub_apply, one_apply_eq_self,show E v = v from rfl,sub_self,
    map_zero] at hv
  exact zero_ne_one (congrFun hv 0)

theorem exercise_20_2c_maximal :
    ¬ IsUnit (1 - ι₀ (sl2X K)) ∧ ∃ J : Ideal U, J.IsMaximal ∧ 1 - ι₀ (sl2X K) ∈ J := by
  have hp : U ∙ (1 - ι₀ (sl2X K)) ≠ (⊤ : Submodule U U) := by
    intro ht
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (ht.ge (show (1 : U) ∈ (⊤ : Submodule U U) from trivial))
    exact no_left_inverse K a ha
  obtain ⟨J,hm,hJ⟩ := Ideal.exists_le_maximal _ hp
  refine ⟨?_,J,hm,hJ (Submodule.mem_span_singleton_self _)⟩
  rintro ⟨u,hu⟩
  exact no_left_inverse K (↑u⁻¹) (by rw [← hu]; simp)

variable [IsAlgClosed K]
theorem exercise_20_2c (J : Ideal U) (hm : J.IsMaximal) (hj : 1 - ι₀ (sl2X K) ∈ J) :
    letI := TauCeti.UniversalEnvelopingAlgebra.asLieRingModule K S (U ⧸ J)
    letI := TauCeti.UniversalEnvelopingAlgebra.asLieModule K S (U ⧸ J)
    LieModule.IsIrreducible K S (U ⧸ J) ∧
      LinearIndependent K (fun n : ℕ => J.mkQ ((ι₀ (sl2H K))^n)) ∧
      ¬ FiniteDimensional K (U ⧸ J) ∧
      ∀ χ : slTwoDiagonalCartan K → K, weightSpace (U ⧸ J) χ = ⊥ := by
  let := TauCeti.UniversalEnvelopingAlgebra.asLieRingModule K S (U ⧸ J)
  have := TauCeti.UniversalEnvelopingAlgebra.asLieModule K S (U ⧸ J)
  have hi : LieModule.IsIrreducible K S (U ⧸ J) :=
    (TauCeti.UniversalEnvelopingAlgebra.isIrreducible_iff_isSimpleModule
      (R := K) (L := S) (M := U ⧸ J) (fun _ _ => rfl)).mpr
      (isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hm))
  let A := toEnd K S (U ⧸ J) (sl2H K)
  let D := toEnd K S (U ⧸ J) (sl2X K) - 1
  let v := J.mkQ 1
  have hv : v ≠ 0 := fun h => hm.ne_top ((Ideal.eq_top_iff_one J).mpr
    (Submodule.Quotient.mk_eq_zero J |>.mp h))
  have hd : D v = 0 := by
    have h : J.mkQ (1 - ι₀ (sl2X K)) = 0 := (Submodule.Quotient.mk_eq_zero J).mpr hj
    rw [map_sub,sub_eq_zero] at h
    change ι₀ (sl2X K) • J.mkQ 1 - J.mkQ 1 = 0
    rw [← map_smul,smul_eq_mul,mul_one,h,sub_self]
  have comm (z : U ⧸ J) : D (A z) = A (D z) - (2 : K) • (D z + z) := by
    change ⁅sl2X K,⁅sl2H K,z⁆⁆ - ⁅sl2H K,z⁆ =
      ⁅sl2H K,⁅sl2X K,z⁆ - z⁆ - (2 : K) • (⁅sl2X K,z⁆ - z + z)
    rw [lie_sub,leibniz_lie (sl2H K),lie_sl2H_sl2X,smul_lie,sub_add_cancel]
    abel
  have li := difference_independent D A comm hv hd
  have ha (n : ℕ) : (A^n) v = J.mkQ ((ι₀ (sl2H K))^n) := by
    induction n with
    | zero => simp [v]
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ']
      exact (map_smul J.mkQ (ι₀ (sl2H K)) _).symm
  have ho (W : Submodule K (U ⧸ J)) (hw : v ∈ W) (hs : ∀ z ∈ W, A z ∈ W)
      (hf : FiniteDimensional K W) : False := by
    have hw' (n : ℕ) : (A^n) v ∈ W := by
      induction n with
      | zero => simpa
      | succ n ih => rw [pow_succ',mul_apply_eq_comp]; exact hs _ ih
    have li' : LinearIndependent K (fun n : ℕ => (⟨_,hw' n⟩ : W)) :=
      LinearIndependent.of_comp W.subtype li
    exact @not_finite ℕ _ li'.finite
  refine ⟨hi,by simpa only [ha] using li,fun hf => ho ⊤ trivial (fun _ _ => trivial)
    inferInstance,fun χ => ?_⟩
  by_contra hn
  obtain ⟨W,hw,hf,hs⟩ := (exercise_20_2b (M := U ⧸ J) (H := slTwoDiagonalCartan K)).1.mp
    ⟨χ,hn⟩ v
  apply ho W hw _ hf
  have he : (slTwoCartanGenerator K : S) = sl2H K := by
    rw [← slFinTwoBasis_two_eq_sl2H, slFinTwoBasis_two, coe_slTwoCartanGenerator]
  unfold A
  rw [← he]
  exact hs (slTwoCartanGenerator K) trivial
end HumphreysCh6
