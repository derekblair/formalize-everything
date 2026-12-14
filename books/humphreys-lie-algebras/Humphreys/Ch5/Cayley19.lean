import TauCeti.Algebra.Octonion.Derivation

/-! # Humphreys §19.3. The Cayley algebra in the printed coordinates -/
noncomputable section
namespace HumphreysCh5
open TauCeti TauCeti.Octonion Matrix
variable {F : Type*} [Field F]
local notation "C" => Octonion F

/-- Negate the upper vector to convert p. 105 to TauCeti's Zorn signs. -/
def cayley (a b : F) (v w : Fin 3 → F) : C := ⟨a,b,-v,w⟩

theorem cayley_mul (a b a' b' : F) (v w v' w' : Fin 3 → F) :
    cayley a b v w * cayley a' b' v' w' =
      cayley (a*a' - v ⬝ᵥ w') (b*b' - w ⬝ᵥ v')
        (a • v' + b' • v + w ⨯₃ w') (a' • w + b • w' + v ⨯₃ v') := by
  apply Octonion.ext <;> simp [cayley,sub_eq_add_neg]; abel

def commutators (F : Type*) [Field F] : Submodule F (Octonion F) :=
  Submodule.span F {z | ∃ x y : Octonion F, z = x*y - y*x}

theorem commutators_eq : commutators F = imaginary F := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨x,y,rfl⟩
    rw [SetLike.mem_coe,mem_imaginary,map_sub,Octonion.trace_mul_comm,sub_self]
  · rintro ⟨a,b,v,w⟩ h
    have hb : b = -a := (neg_eq_iff_add_eq_zero.mpr (show a+b=0 from mem_imaginary.mp h)).symm
    subst b
    have hc (x y : C) : x*y - y*x ∈ commutators F :=
      Submodule.subset_span ⟨x,y,rfl⟩
    have hd := (commutators F).smul_mem a (hc ⟨0,0,Pi.single 0 1,0⟩ ⟨0,0,0,Pi.single 0 1⟩)
    have hv := hc ⟨1,0,0,0⟩ ⟨0,0,v,-w⟩
    convert (commutators F).add_mem hd hv using 1
    ext <;> simp

theorem exercise_19_3 [CharZero F] :
    commutators F = imaginary F ∧ Module.finrank F (commutators F) = 7 ∧
    IsCompl (commutators F) (F ∙ (1 : C)) ∧
    (∀ D : derivationLieAlgebra F C, D.val 1 = 0 ∧
      ∀ x : C, D.val x ∈ commutators F) ∧
    LieModule.IsFaithful F (derivationLieAlgebra F C) (imaginaryLieSubmodule F) := by
  rw [commutators_eq]
  refine ⟨rfl,finrank_imaginary F,⟨Submodule.disjoint_def.mpr ?_, ?_⟩,
    fun D => ⟨derivationLieAlgebra.apply_one_eq_zero D,derivation_apply_mem_imaginary D⟩,
    isFaithful_imaginaryLieSubmodule⟩
  · intro x hx h
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp h
    have hr := mem_imaginary.mp hx
    simp at hr
    simp [hr]
  · rw [codisjoint_iff,eq_top_iff]
    intro x _
    let r := trace x / 2
    refine Submodule.mem_sup.mpr ⟨x - r • 1, ?_, r • 1,
      Submodule.mem_span_singleton.mpr ⟨r,rfl⟩, sub_add_cancel _ _⟩
    rw [mem_imaginary,map_sub,map_smul,Octonion.trace_one,smul_eq_mul,div_mul_cancel₀ _ two_ne_zero,sub_self]

theorem exercise_19_4 (M : LieAlgebra.SpecialLinear.sl (Fin 3) F) :
    ∃ D : derivationLieAlgebra F C, ∀ a b v w,
      D.val (cayley a b v w) = cayley 0 0 (M.val *ᵥ v) (-(M.valᵀ *ᵥ w)) := by
  refine ⟨slDerivation M, ?_⟩
  intro a b v w
  apply Octonion.ext <;> simp [cayley,Matrix.mulVec_neg]

end HumphreysCh5
