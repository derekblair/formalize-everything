import Humphreys.Ch6.Tests

/-! # Exercise 20.11. Separating the stages of a Verma filtration

For each linear functional on V, extend the evaluation on the top
line to a map commuting with the negative nilradical. Freeness of
Z(λ) over U(N⁻) makes this possible. The action on Hom subtracts
the action on V, cancelling the second term of the tensor rule. -/
noncomputable section
namespace HumphreysCh6
open LieAlgebra LieModule Module TauCeti
open scoped TensorProduct
variable {K L V : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  (b : (IsKilling.rootSystem H).Base) (lam μ : Dual K H)
  [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
local notation "Z" => VermaModule b lam
local notation "Q" => VermaModule b μ
local notation "D" => negativeNilradical H b
local notation "T" => (VermaModule b lam) ⊗[K] V

def extendTop (l : Dual K V) : Z →ₗ[K] V →ₗ[K] Q :=
  let ρ := TauCeti.UniversalEnvelopingAlgebra.representation K D (V →ₗ[K] Q)
  ((LinearMap.applyₗ (R := K) (l.smulRight (vermaGenerator b μ))).comp ρ.toLinearMap).comp
    (universalEnvelopingEquivVermaModule b lam).symm.toLinearMap

def retract (l : Dual K V) : (T) →ₗ[K] Q := TensorProduct.lift (extendTop b lam μ l)

theorem retract_top (l : Dual K V) (v : V) :
    retract b lam μ l (vermaGenerator b lam ⊗ₜ[K] v) = l v • vermaGenerator b μ := by
  rw [retract,TensorProduct.lift.tmul,← universalEnvelopingEquivVermaModule_one]
  simp only [extendTop,LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply,AlgHom.toLinearMap_apply,map_one]
  rfl

theorem retract_lower (l : Dual K V) (x : L) (hx : x ∈ D) (t : T) :
    retract b lam μ l ⁅x,t⁆ = ⁅x,retract b lam μ l t⁆ := by
  induction t using TensorProduct.inductionOn with
  | add _ _ ha hb => rw [lie_add,map_add,ha,hb,map_add,lie_add]
  | tmul z v =>
    obtain ⟨u,rfl⟩ := (universalEnvelopingEquivVermaModule b lam).surjective z
    let a : D := ⟨x,hx⟩
    have he : ⁅x,universalEnvelopingEquivVermaModule b lam u⁆ =
        universalEnvelopingEquivVermaModule b lam (UniversalEnvelopingAlgebra.ι K a * u) := by
      rw [universalEnvelopingEquivVermaModule_mul,TauCeti.UniversalEnvelopingAlgebra.map_ι,
        vermaModule_ι_smul]
      rfl
    rw [TensorProduct.LieModule.lie_tmul_right,he,map_add]
    have ev (w : V →ₗ[K] Q) (f : End K (V →ₗ[K] Q)) : LinearMap.applyₗ w f = f w := rfl
    simp only [retract,TensorProduct.lift.tmul,extendTop,LinearMap.comp_apply,
      LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,AlgHom.toLinearMap_apply,
      ev,map_mul,mul_apply_eq_comp,
      TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply]
    rw [LieHom.lie_apply]
    exact sub_add_cancel _ _


variable {b lam μ}
local notation "π₀" => LieSubmodule.Quotient.mk'
/-- If the evaluation kills the preceding stage, it compares the
new Verma map with an arbitrary lower-equivariant map on that Verma module. -/
theorem retract_compare (N : LieSubmodule K L (T)) (v : V)
    (φ : Q →ₗ⁅K,L⁆ ((T) ⧸ N))
    (he : φ (vermaGenerator b μ) = π₀ N (vermaGenerator b lam ⊗ₜ[K] v))
    (ν : Dual K H) (l : Dual K V)
    (hn : ∀ t ∈ N, retract b lam ν l t = 0)
    (g : Q →ₗ[K] VermaModule b ν)
    (hg : g (vermaGenerator b μ) = l v • vermaGenerator b ν)
    (hl : ∀ x ∈ D, ∀ z : Q, g ⁅x,z⁆ = ⁅x,g z⁆)
    (z : Q) (t : T) (ht : φ z = π₀ N t) : retract b lam ν l t = g z := by
  let E := retract b lam ν l
  have hz : z ∈ LieSubmodule.lieSpan K (D) {vermaGenerator b μ} := by
    have hh := eq_top_of_isHighestWeightVector_of_lieSpan_eq_top
      (isHighestWeightVector_vermaGenerator b μ) (lieSpan_vermaGenerator_eq_top b μ)
      (N := (LieSubmodule.lieSpan K (D) {vermaGenerator b μ}).toSubmodule)
      (LieSubmodule.subset_lieSpan rfl)
      (fun x hx _ hm => LieSubmodule.lie_mem _ (x := (⟨x,hx⟩ : D)) hm)
    exact hh.ge trivial
  have hx : ∃ w : T, φ z = π₀ N w ∧ E w = g z := by
    clear ht
    induction hz using LieSubmodule.lieSpan_induction with
    | mem y hy =>
      obtain rfl := Set.mem_singleton_iff.mp hy
      exact ⟨_,he,(retract_top _ _ _ _ _).trans hg.symm⟩
    | zero => exact ⟨0,by simp⟩
    | add x y _ _ h1 h2 =>
      obtain ⟨p,hp,hp'⟩ := h1
      obtain ⟨q,hq,hq'⟩ := h2
      exact ⟨p+q, by rw [map_add,map_add,hp,hq],by rw [map_add,map_add,hp',hq']⟩
    | smul c y _ h =>
      obtain ⟨p,hp,hp'⟩ := h
      exact ⟨c • p,by rw [map_smul,map_smul,hp],by rw [map_smul,map_smul,hp']⟩
    | lie x y _ h =>
      obtain ⟨p,hp,hp'⟩ := h
      refine ⟨⁅(x : L),p⁆,?_,?_⟩
      · rw [LieSubalgebra.coe_bracket_of_module,φ.map_lie,hp,LieModuleHom.map_lie]
      · rw [LieSubalgebra.coe_bracket_of_module,hl x x.property,← hp']
        exact retract_lower _ _ _ _ _ x.property _
  obtain ⟨w,hw,hw'⟩ := hx
  have htw := hn (t-w) ((LieSubmodule.Quotient.mk_eq_zero N).mp
    (by rw [map_sub,← ht,← hw,sub_self]))
  rw [map_sub,sub_eq_zero] at htw
  exact htw.trans hw'
end HumphreysCh6
