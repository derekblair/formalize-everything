import Humphreys.Ch6.Retraction

/-! # Exercise 20.11. One step of the tensor filtration -/
namespace HumphreysCh6
open LieAlgebra LieModule Module TauCeti LieSubmodule
open scoped TensorProduct
variable {K L V : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  (b : (IsKilling.rootSystem H).Base) (lam : Dual K H)
  [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
local notation "T" => (VermaModule b lam) ⊗[K] V
local notation "P" => IsKilling.rootSystem H
local notation "g₀" => vermaGenerator b lam
local notation "π₀" => LieSubmodule.Quotient.mk'

theorem next_weight [FiniteDimensional K V] (W : Submodule K V) (hne : W ≠ ⊤) :
    ∃ (v : V) (χ : Dual K H), v ∉ W ∧ v ∈ space V χ ∧
      ∀ x ∈ positiveNilradical H b, ⁅x,v⁆ ∈ W := by
  classical
  let S := {χ : Dual K H | ∃ v : V, v ∉ W ∧ v ∈ space V χ}
  have hs : S.Nonempty := by
    by_contra hn
    apply hne
    apply top_unique
    intro v _
    have hv : v ∈ ⨆ χ : Weight K H V, weightSpace V (χ : H → K) := by
      rw [lemma_20_1c]; trivial
    refine LieSubmodule.iSup_induction _ (motive := fun y => y ∈ W) hv ?_
      W.zero_mem (fun _ _ => W.add_mem)
    exact fun χ y hy => Classical.byContradiction fun h => hn ⟨(χ : Dual K H),y,h,hy⟩
  let t := Finset.univ.image (Weight.toLinear K H V)
  have hb : ∀ χ ∈ S, ∃ ν ∈ t, ν - χ ∈ posRootCone P b := by
    rintro χ ⟨v,hv,hχ⟩
    have hd : genWeightSpace V (χ : H → K) ≠ ⊥ := by
      rw [TauCeti.genWeightSpace_eq_weightSpace]
      exact fun he => hv (by rw [show v = 0 from he.le hχ]; exact W.zero_mem)
    exact ⟨χ,Finset.mem_image.mpr ⟨⟨χ,hd⟩,Finset.mem_univ _,rfl⟩,by simp⟩
  obtain ⟨χ,⟨v,hv,hχ⟩,hmax⟩ := maximal_of_bounded_support b S hs t hb
  refine ⟨v,χ,hv,hχ,fun x hx => ?_⟩
  rw [mem_positiveNilradical,rootSpaceSpan_eq_iSup] at hx
  refine LieSubmodule.iSup_induction _ (motive := fun y => ⁅y,v⁆ ∈ W) hx ?_ (by simp)
    (fun _ _ h1 h2 => by rw [add_lie]; exact W.add_mem h1 h2)
  intro i y hy
  by_contra hn
  apply hmax i i.property
  refine ⟨_,hn,?_⟩
  rw [space,LinearMap.coe_add,IsKilling.rootSystem_root_apply]
  exact lemma_20_1a hy hχ

structure Stage (W : Submodule K V) (N : LieSubmodule K L (T)) : Prop where
  topLine : ∀ v ∈ W, g₀ ⊗ₜ[K] v ∈ N
  vanishes : ∀ (ν : Dual K H) (l : Dual K V), W ≤ l.ker → ∀ t ∈ N, retract b lam ν l t = 0

variable {b lam} {W : Submodule K V} {N : LieSubmodule K L ((VermaModule b lam) ⊗[K] V)}

theorem Stage.step (st : Stage b lam W N) {v : V} {χ : Dual K H}
    (hv : v ∉ W) (hχ : v ∈ space V χ)
    (hp : ∀ x ∈ positiveNilradical H b, ⁅x,v⁆ ∈ W) :
    ∃ φ : VermaModule b (lam + χ) →ₗ⁅K,L⁆ ((T) ⧸ N),
      Function.Injective φ ∧ Stage b lam (W ⊔ K ∙ v) (φ.range.comap (π₀ N)) := by
  let t := g₀ ⊗ₜ[K] v
  have hg := isHighestWeightVector_vermaGenerator b lam
  have hcart (x : H) : ⁅(x : L),π₀ N t⁆ = (lam + χ) x • π₀ N t := by
    have hx := (mem_weightSpace _ _).mp hχ x
    rw [LieSubalgebra.coe_bracket_of_module] at hx
    unfold t
    rw [← LieModuleHom.map_lie,TensorProduct.LieModule.lie_tmul_right,hg.lie_eq_smul,hx,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul,map_smul,LinearMap.add_apply]
  have hneg (x : L) (hx : x ∈ positiveNilradical H b) : ⁅x,π₀ N t⁆ = 0 := by
    unfold t
    rw [← LieModuleHom.map_lie,TensorProduct.LieModule.lie_tmul_right,
      hg.lie_eq_zero_of_mem_positiveNilradical hx,TensorProduct.zero_tmul,zero_add]
    exact (LieSubmodule.Quotient.mk_eq_zero N).mpr (st.topLine _ (hp x hx))
  obtain ⟨φ,he,_⟩ := existsUnique_lieModuleHom_apply_vermaGenerator b (lam+χ)
    (π₀ N t) hcart hneg
  refine ⟨φ,?_,?_,?_⟩
  · obtain ⟨l,hl,hw⟩ := Submodule.exists_le_ker_of_notMem hv
    intro z w h
    have hc := retract_compare N v φ he (lam+χ) l (st.vanishes _ l hw)
      (l v • LinearMap.id) rfl (fun x _ u => by simp [lie_smul]) (z-w) 0
      (by rw [map_sub,h,sub_self,map_zero])
    rw [map_zero,LinearMap.smul_apply,LinearMap.id_apply] at hc
    exact sub_eq_zero.mp ((smul_eq_zero.mp hc.symm).resolve_left hl)
  · intro y hy
    obtain ⟨a,ha,w,hw,rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [mem_comap,TensorProduct.tmul_add,TensorProduct.tmul_smul,map_add,
      (LieSubmodule.Quotient.mk_eq_zero N).mpr (st.topLine a ha),zero_add,map_smul]
    exact φ.range.smul_mem c ⟨_,he⟩
  · intro ν l hl y hy
    obtain ⟨z,hz⟩ := (LieModuleHom.mem_range φ _).mp (mem_comap.mp hy)
    have hzero : l v = 0 := hl (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    exact retract_compare N v φ he ν l (st.vanishes ν l (le_sup_left.trans hl))
      0 (by simp [hzero]) (fun _ _ _ => by simp) z y hz
end HumphreysCh6
