import Humphreys.Ch6.Lattices
import Humphreys.Ch7.StabilizerLattice27_2
import Mathlib.LinearAlgebra.Basis.Submodule

/-! Exercise 27.2. Use the adjoint stabilizer to bound the root coordinates
and the dual of the Cartan intersection to prescribe the representation. -/
namespace HumphreysCh7
open LieModule LieAlgebra LieAlgebra.IsKilling Module Humphreys27_1 Humphreys27_2
universe u v
variable {K : Type u} {L : Type v} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  {ω : L ≃ₗ⁅K⁆ L} {x : Weight K H L → L}

omit [CharZero K] [IsAlgClosed K] in
private theorem weight_eq (V : Type*) [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] :
    moduleWeightLattice H V = HumphreysCh6.weightsZ H V := by
  unfold moduleWeightLattice HumphreysCh6.weightsZ
  congr 1
  ext μ
  exact ⟨by rintro ⟨χ,rfl⟩; exact χ.2, fun h => ⟨⟨μ,h⟩,rfl⟩⟩

theorem realize_overlattice (hx : TauCeti.IsChevalleySystem ω x)
    (A : Submodule ℤ L) (ha : IsAdmissibleLattice H x A)
    (hZ : hx.chevalleyLieLattice.toSubmodule ≤ A)
    (hc : ∀ y ∈ A, ∀ z ∈ A, ⁅y,z⁆ ∈ A) :
    ∃ (V : Type (max u v)) (_ : AddCommGroup V) (_ : Module K V) (_ : LieRingModule L V)
      (_ : LieModule K L V) (_ : FiniteDimensional K V), IsFaithful K L V ∧
      ∃ M : Submodule ℤ V, IsAdmissibleLattice H x M ∧ A = stabilizerLattice L M := by
  classical
  let D : Submodule ℤ (Dual K H) :=
    ⨅ h : H, ⨅ _ : h.val ∈ A, (1 : Submodule ℤ K).comap ((Dual.eval K H h).restrictScalars ℤ)
  have hd (μ : Dual K H) : μ ∈ D ↔ ∀ h : H, h.val ∈ A → ∃ z : ℤ, (z : K) = μ h := by
    simp only [D, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_restrictScalars,
      Dual.eval_apply, Submodule.one_eq_span, Submodule.mem_span_singleton, zsmul_one]
  have hA : A ≤ stabilizerLattice L A := fun y hy => hc y hy
  have hr : rootLattice H ≤ D := by
    intro μ hμ
    apply (hd μ).mpr
    intro h hh
    have hh' : h.val ∈ stabilizerLattice L A ⊓ H.toSubmodule.restrictScalars ℤ :=
      ⟨hA hh,h.property⟩
    rw [(cartanStabilizer_eq_weightDual_and_isFullZLattice hx A ha).1] at hh'
    obtain ⟨k,hk,he⟩ := hh'
    have : k = h := Subtype.ext he
    subst k
    exact (mem_cartanWeightDualSubmodule_iff h).mp hk μ
      ((rootLattice_le_moduleWeightLattice_le_integralWeightLattice L).1 hμ)
  have hi : D ≤ TauCeti.integralWeightLattice H := by
    intro μ hμ α
    obtain ⟨z,hz⟩ := (hd μ).mp hμ (coroot α) (hZ (hx.coroot_mem_chevalleyLieLattice α))
    exact ⟨z,hz.symm⟩
  obtain ⟨b⟩ := (rootSystem H).nonempty_base
  have := RootPairing.finite_weylGroup (rootSystem H)
  obtain ⟨V,_,_,_,_,_,hV,hD⟩ := HumphreysCh6.exercise_21_5 b D hr hi
  rw [← weight_eq] at hD
  obtain ⟨M,hM⟩ := exists_isAdmissibleLattice (V := V) hx
  refine ⟨V,_,_,_,_,_,hV,M,hM,?_⟩
  have tor (h : H) : h ∈ cartanWeightDualSubmodule H V ↔ h.val ∈ A := by
    rw [mem_cartanWeightDualSubmodule_iff, hD]
    refine ⟨fun hh => ?_, fun hh μ hμ => (hd μ).mp hμ h hh⟩
    obtain ⟨a,rfl⟩ := ha.1
    apply (a.mem_span_iff_repr_mem ℤ _).mpr
    intro i
    let μ := (a.coord i).comp H.subtype
    have hμ : μ ∈ D := (hd μ).mpr fun k hk => by
      obtain ⟨z,hz⟩ := (a.mem_span_iff_repr_mem ℤ _).mp hk i
      exact ⟨z,by simpa [μ] using! hz⟩
    obtain ⟨z,hz⟩ := hh μ hμ
    exact ⟨z,by simpa [μ] using! hz⟩
  let R := ⨆ α : H.root, Submodule.span ℤ {x (α : Weight K H L)}
  have hR : R ≤ A := iSup_le fun α => Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    (hZ (hx.rootVector_mem_chevalleyLieLattice α)))
  have splitA := (isAdmissibleLattice_stabilizerLattice_and_decomposition hx A ha).2.2.2.1
  have splitM := (isAdmissibleLattice_stabilizerLattice_and_decomposition hx M hM).2.2.2.1
  rw [splitM, (cartanStabilizer_eq_weightDual_and_isFullZLattice hx M hM).1]
  apply le_antisymm
  · intro y hy
    have hy' := hA hy
    rw [splitA] at hy'
    obtain ⟨k,hk,r,hr',rfl⟩ := Submodule.mem_sup.mp hy'
    exact Submodule.add_mem _ (Submodule.mem_sup_left
      (Submodule.mem_map.mpr ⟨⟨k,hk.2⟩,(tor _).mpr (by simpa using A.sub_mem hy (hR hr')),rfl⟩))
      (Submodule.mem_sup_right hr')
  · refine sup_le ?_ hR
    rintro _ ⟨h,hh,rfl⟩
    exact (tor h).mp hh

end HumphreysCh7
