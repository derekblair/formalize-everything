import Humphreys.Ch6.Dihedral
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Exercise 23.2. Explicit generators in fundamental weights

Take u at the long node and v at the short node (either order in A₂).
Thus the simple roots are 2u − av and 2v − u. -/
namespace HumphreysCh6
open Algebra
variable {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
  {m : ℕ} {a ζ : K}

def RankTwoType (a : K) (m : ℕ) : Prop :=
  (a = 1 ∧ m = 3) ∨ (a = 2 ∧ m = 4) ∨ (a = 3 ∧ m = 6)

omit [CharZero K] in
private theorem rotation_eq (h : RankTwoType a m) (hz : IsPrimitiveRoot ζ m) :
    ζ + ζ⁻¹ = a - 2 := by
  have hm : 2 < m := by rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
  have hn := hz.ne_zero (by omega)
  apply mul_right_cancel₀ hn
  rw [add_mul,inv_mul_cancel₀ hn]
  have hd := (hz.pow_eq_one_iff_dvd 2).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hm)
  have he := hz.pow_eq_one
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · apply mul_right_cancel₀ (sub_ne_zero.mpr (show ζ ≠ 1 from fun e => hd (by simp [e])))
    linear_combination he
  · apply mul_right_cancel₀ (sub_ne_zero.mpr hd)
    linear_combination he
  · have h3 := (hz.pow_eq_one_iff_dvd 3).not.mpr (by decide)
    have hminus : ζ + 1 ≠ 0 := fun e => hd (by rw [eq_neg_of_add_eq_zero_left e]; ring)
    apply mul_right_cancel₀ (mul_ne_zero hminus (sub_ne_zero.mpr h3))
    linear_combination he

theorem exercise_23_2 [IsAlgClosed K] (h : RankTwoType a m)
    (s t : A →ₐ[K] A) (u v : A) (su : s u = -u + a • v) (sv : s v = v)
    (tu : t u = u) (tv : t v = u-v) :
    ∃ z : K, IsPrimitiveRoot z m ∧
      ∀ f ∈ Algebra.adjoin K ({u,v} : Set A), (s f = f ∧ t f = f) ↔
        f ∈ Algebra.adjoin K ({(u - (1+z) • v) * (-u + (1+z⁻¹) • v),
          (u - (1+z) • v)^m + (-u + (1+z⁻¹) • v)^m} : Set A) := by
  have hm : 2 < m := by rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
  have : NeZero m := ⟨by omega⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K m
  have hz0 := hz.ne_zero (NeZero.ne _)
  have ha : a = z + z⁻¹ + 2 := by rw [rotation_eq h hz]; ring
  let x := u - (1+z) • v
  let y := -u + (1+z⁻¹) • v
  have sx : s x = y := by
    unfold x y
    rw [map_sub,map_smul,su,sv,ha]; module
  have sy : s y = x := by
    unfold x y
    rw [map_add,map_neg,map_smul,su,sv,ha]; module
  have tx : t x = z • y := by
    unfold x y
    rw [map_sub,map_smul,tu,tv,smul_add z,smul_smul,mul_add,mul_inv_cancel₀ hz0]
    module
  have ty : t y = z⁻¹ • x := by
    unfold x y
    rw [map_add,map_neg,map_smul,tu,tv,smul_sub z⁻¹,smul_smul,mul_add,inv_mul_cancel₀ hz0]
    module
  have hne : z⁻¹ - z ≠ 0 := by
    intro he
    apply (hz.pow_eq_one_iff_dvd 2).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hm)
    rw [sq]
    exact (congrArg (fun w => w * z) (sub_eq_zero.mp he).symm).trans (inv_mul_cancel₀ hz0)
  let B := Algebra.adjoin K ({x,y} : Set A)
  have hx : x ∈ B := subset_adjoin (by simp)
  have hy : y ∈ B := subset_adjoin (by simp)
  have hv : v ∈ B := by
    have he : x+y = (z⁻¹-z) • v := by unfold x y; module
    have hg := B.add_mem hx hy
    rw [he] at hg
    simpa only [inv_smul_smul₀ hne] using B.smul_mem hg (z⁻¹-z)⁻¹
  have hu : u ∈ B := by simpa [x] using B.add_mem hx (B.smul_mem hv (1+z))
  have le : Algebra.adjoin K ({u,v} : Set A) ≤ B :=
    Algebra.adjoin_le (by
      rintro w (rfl | hw)
      · exact hu
      · obtain rfl := Set.mem_singleton_iff.mp hw; exact hv)
  refine ⟨z,hz,fun f hf => ?_⟩
  have hrot := rotation_generators s (t.comp s) (by omega : 0 < m) hz.inv sx sy
    (by rw [AlgHom.comp_apply,sx,ty]) (by rw [AlgHom.comp_apply,sy,tx,inv_inv]) f (le hf)
  refine Iff.trans ?_ hrot
  rw [AlgHom.comp_apply]
  exact and_congr_right fun he => by rw [he]

open TauCeti LieAlgebra TauCeti.Algebra
variable {K : Type} [Field K] [CharZero K] {L : Type*} [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  [IsAlgClosed K] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  (b : (IsKilling.rootSystem H).Base)
local notation "S" => _root_.SymmetricAlgebra K H
local notation "ι₀" => _root_.SymmetricAlgebra.ι K H
local notation "U" => UniversalEnvelopingAlgebra K L

/-- Use the filtered lifting algorithm of §23.3 on both generators.
The equality of subalgebras expresses the coordinate result above in
S(H), after the Killing identification of H* with H. -/
theorem exercise_23_2_lifts (x y : H)
    (hg : linearInvariants H = Algebra.adjoin K
      ({ι₀ x * ι₀ y, (ι₀ x)^m + (ι₀ y)^m} : Set S)) :
    ∃ p q : Subalgebra.center K U,
      p.val ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltration K L 2 ∧
      q.val ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltration K L m ∧
      hcProjectionLinear b p = ι₀ x * ι₀ y ∧
      hcProjectionLinear b q = (ι₀ x)^m + (ι₀ y)^m := by
  have hp : ι₀ x * ι₀ y ∈ linearInvariants H := by rw [hg]; exact subset_adjoin (by simp)
  have hq : (ι₀ x)^m + (ι₀ y)^m ∈ linearInvariants H := by rw [hg]; exact subset_adjoin (by simp)
  have hn (v : H) (n : ℕ) : (ι₀ v)^n ∈ wordFiltration ι₀ n := by
    induction n with
    | zero => rw [pow_zero]; exact one_mem_wordFiltration _ _
    | succ n ih =>
      rw [pow_succ]
      exact mul_mem_wordFiltration _ ih (apply_mem_wordFiltration_one _ _)
  obtain ⟨p,hp',he⟩ := exists_mem_pbwFiltration_hcProjectionLinear_eq b hp
    (mul_mem_wordFiltration ι₀ (apply_mem_wordFiltration_one _ x) (apply_mem_wordFiltration_one _ y))
  obtain ⟨q,hq',hf⟩ := exists_mem_pbwFiltration_hcProjectionLinear_eq b hq
    (add_mem (hn x m) (hn y m))
  exact ⟨p,q,hp',hq',he,hf⟩

end HumphreysCh6
