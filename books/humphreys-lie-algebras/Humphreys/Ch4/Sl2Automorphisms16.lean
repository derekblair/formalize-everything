/-
Copyright (c) 2026 Formalize Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Humphreys.Ch1.StandardBasisSl2
import Humphreys.Ch4.ElementaryAutomorphisms16

/-! # Elementary and diagonal automorphisms of sl₂ (Humphreys, Exercise 16.7) -/

open LieAlgebra LieAlgebra.SpecialLinear Matrix Module HumphreysCh1
open scoped Matrix

noncomputable section
namespace HumphreysCh4
namespace Sl2

variable {F : Type*} [Field F]
private abbrev L (F : Type*) [Field F] := sl (Fin 2) F

/-- The coordinates in the ordered basis `(x,h,y)`. -/
def vec (p t q : F) : L F :=
  ⟨!![t, p; q, -t], by change Matrix.trace (_ : Matrix (Fin 2) (Fin 2) F) = 0; simp [Matrix.trace]⟩

lemma vec_ext {p t q p' t' q' : F} :
    vec p t q = vec p' t' q' ↔ p = p' ∧ t = t' ∧ q = q' :=
  ⟨fun e => ⟨congrArg (fun v : L F => v.1 0 1) e,
      congrArg (fun v : L F => v.1 0 0) e, congrArg (fun v : L F => v.1 1 0) e⟩,
    by rintro ⟨rfl, rfl, rfl⟩; rfl⟩

lemma exists_vec (v : L F) : ∃ p t q, v = vec p t q := by
  refine ⟨v.1 0 1, v.1 0 0, v.1 1 0, (sl2CoordEquiv F).injective ?_⟩
  ext i; fin_cases i <;> rfl

lemma vec_zero : vec (0 : F) 0 0 = 0 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [vec]
lemma x_vec : sl2X F = vec 1 0 0 := by
  apply Subtype.ext; simp [sl2X, vec]
lemma h_vec : sl2H F = vec 0 1 0 := rfl
lemma y_vec : sl2Y F = vec 0 0 1 := by
  apply Subtype.ext; simp [sl2Y, vec]
lemma vec_add (p t q a b c : F) :
    vec p t q + vec a b c = vec (p+a) (t+b) (q+c) := by
  apply (sl2CoordEquiv F).injective; ext i; fin_cases i <;> rfl
lemma vec_smul (k p t q : F) :
    k • vec p t q = vec (k*p) (k*t) (k*q) := by
  apply (sl2CoordEquiv F).injective; ext i; fin_cases i <;> rfl
lemma vec_lie (p t q a b c : F) :
    ⁅vec p t q, vec a b c⁆ = vec (2*(t*a-p*b)) (p*c-q*a) (2*(q*b-t*c)) := by
  apply (sl2CoordEquiv F).injective; ext i; fin_cases i <;>
    simp [sl2CoordEquiv, vec, LieRing.of_associative_ring_bracket] <;> ring

variable [CharZero F] [IsAlgClosed F]

omit [IsAlgClosed F] in
private lemma strong_x (c : F) : IsStronglyAdNilpotent F (c • sl2X F) :=
  ⟨sl2H F, 2, two_ne_zero, Module.End.eigenspace_le_maxGenEigenspace
    (Module.End.mem_eigenspace_iff.mpr (by
      change ⁅sl2H F, c • sl2X F⁆ = _
      rw [lie_smul, lie_sl2H_sl2X, smul_comm]))⟩
omit [IsAlgClosed F] in
private lemma strong_y (c : F) : IsStronglyAdNilpotent F (c • sl2Y F) :=
  ⟨sl2H F, -2, neg_ne_zero.mpr two_ne_zero, Module.End.eigenspace_le_maxGenEigenspace
    (Module.End.mem_eigenspace_iff.mpr (by
      change ⁅sl2H F, c • sl2Y F⁆ = _
      rw [lie_smul, lie_sl2H_sl2Y, smul_comm]))⟩

/-- Humphreys's `x(c) = exp(ad(cx))`. -/
def xAut (c : F) : autGroup F (L F) :=
  letI := TauCeti.ratLieAlgebra F (L F)
  lieEquivToAutGroup (TauCeti.expAd (c • sl2X F)
    (isNilpotent_ad_of_isStronglyAdNilpotent (strong_x c)).exists_pow_apply_eq_zero)
/-- Humphreys's `y(c) = exp(ad(cy))`. -/
def yAut (c : F) : autGroup F (L F) :=
  letI := TauCeti.ratLieAlgebra F (L F)
  lieEquivToAutGroup (TauCeti.expAd (c • sl2Y F)
    (isNilpotent_ad_of_isStronglyAdNilpotent (strong_y c)).exists_pow_apply_eq_zero)
/-- Humphreys's `w(c)`. -/
def wAut (c : F) : autGroup F (L F) := xAut c * yAut (-c⁻¹) * xAut c
/-- Humphreys's `h(c)`. -/
def hAut (c : F) : autGroup F (L F) := wAut c * (wAut 1)⁻¹

lemma x_mem (c : F) : xAut c ∈ elementaryAutGroup F (L F) :=
  expAd_mem_elementaryAutGroup _ (strong_x c)
lemma y_mem (c : F) : yAut c ∈ elementaryAutGroup F (L F) :=
  expAd_mem_elementaryAutGroup _ (strong_y c)
lemma w_mem (c : F) : wAut c ∈ elementaryAutGroup F (L F) :=
  mul_mem (mul_mem (x_mem c) (y_mem _)) (x_mem c)
lemma h_mem (c : F) : hAut c ∈ elementaryAutGroup F (L F) :=
  mul_mem (w_mem c) (inv_mem (w_mem 1))

lemma x_act (c p t q : F) : autGroupToLieEquiv (xAut c) (vec p t q) =
    vec (p-2*c*t-c^2*q) (t+c*q) q := by
  let _ := TauCeti.ratLieAlgebra F (L F)
  have hn := (isNilpotent_ad_of_isStronglyAdNilpotent (strong_x c)).exists_pow_apply_eq_zero
  change TauCeti.expAd (c • sl2X F) hn (vec p t q) = _
  rw [TauCeti.expAd_apply_of_lie_lie_lie_eq_zero hn]
  · change vec p t q + _ + (algebraMap ℚ F ((2 : ℚ)⁻¹)) • _ = _
    rw [map_inv₀, map_ofNat]
    simp only [x_vec, vec_smul, vec_lie, vec_add, vec_ext]
    constructor
    · ring
    constructor <;> ring
  · simp only [x_vec, vec_smul, vec_lie]
    simp [← vec_zero]

lemma y_act (c p t q : F) : autGroupToLieEquiv (yAut c) (vec p t q) =
    vec p (t-c*p) (q+2*c*t-c^2*p) := by
  let _ := TauCeti.ratLieAlgebra F (L F)
  have hn := (isNilpotent_ad_of_isStronglyAdNilpotent (strong_y c)).exists_pow_apply_eq_zero
  change TauCeti.expAd (c • sl2Y F) hn (vec p t q) = _
  rw [TauCeti.expAd_apply_of_lie_lie_lie_eq_zero hn]
  · change vec p t q + _ + (algebraMap ℚ F ((2 : ℚ)⁻¹)) • _ = _
    rw [map_inv₀, map_ofNat]
    simp only [y_vec, vec_smul, vec_lie, vec_add, vec_ext]
    constructor
    · ring
    constructor <;> ring
  · simp only [y_vec, vec_smul, vec_lie]
    simp [← vec_zero]

lemma w_act (c : F) (hc : c ≠ 0) (p t q : F) :
    autGroupToLieEquiv (wAut c) (vec p t q) = vec (-c^2*q) (-t) (-(c⁻¹)^2*p) := by
  simp only [wAut, autGroupToLieEquiv_mul_apply, x_act, y_act, vec_ext]
  constructor
  · field_simp; ring
  constructor <;> field_simp <;> ring

omit [CharZero F] [IsAlgClosed F] in
private lemma aut_ext {g g' : autGroup F (L F)}
    (h : ∀ p t q, autGroupToLieEquiv g (vec p t q) = autGroupToLieEquiv g' (vec p t q)) :
    g = g' := by
  apply Subtype.ext; apply Units.ext; apply LinearMap.ext; intro v
  obtain ⟨p,t,q,rfl⟩ := exists_vec v
  exact h p t q

private lemma w_one_inv : (wAut (1 : F))⁻¹ = wAut (-1) := by
  apply inv_eq_of_mul_eq_one_right; apply aut_ext; intro p t q
  rw [autGroupToLieEquiv_mul_apply, w_act (-1 : F) (by norm_num), w_act (1 : F) one_ne_zero]
  simp [autGroupToLieEquiv_one]

lemma h_act (c : F) (hc : c ≠ 0) (p t q : F) :
    autGroupToLieEquiv (hAut c) (vec p t q) = vec (c^2*p) t ((c⁻¹)^2*q) := by
  simp [hAut, w_one_inv, autGroupToLieEquiv_mul_apply, w_act (-1 : F) (by norm_num), w_act c hc]

omit [CharZero F] [IsAlgClosed F] in
/-- The cubic adjoint identity recovers the quadratic invariant of a traceless matrix. -/
private lemma cubic (p t q a b c : F) :
    ⁅vec p t q, ⁅vec p t q, ⁅vec p t q, vec a b c⁆⁆⁆ =
      (4*(t^2+p*q)) • ⁅vec p t q, vec a b c⁆ := by
  simp only [vec_lie, vec_smul, vec_ext]
  constructor
  · ring
  constructor <;> ring

omit [IsAlgClosed F] in
private lemma invariant (g : autGroup F (L F)) {p t q : F}
    (hg : autGroupToLieEquiv g (sl2H F) = vec p t q) : t^2+p*q = 1 := by
  let e := autGroupToLieEquiv g
  have hx : sl2X F ≠ 0 := fun h => one_ne_zero (α := F)
    (congrArg (fun v : L F => v.1 0 1) h)
  have hne : e (sl2X F) ≠ 0 := fun h => hx (e.injective (h.trans e.map_zero.symm))
  have he : ⁅vec p t q, e (sl2X F)⁆ = (2 : F) • e (sl2X F) := by
    rw [← hg, ← e.map_lie, lie_sl2H_sl2X, map_smul]
  obtain ⟨a,b,c,hv⟩ := exists_vec (e (sl2X F))
  have eqn := cubic p t q a b c
  rw [← hv, he, lie_smul, he, lie_smul, lie_smul, he] at eqn
  simp only [smul_smul] at eqn
  have hsc := (smul_left_injective F hne) eqn
  linear_combination -hsc/8

private lemma reduce_to_h (g : autGroup F (L F)) :
    ∃ k ∈ elementaryAutGroup F (L F), autGroupToLieEquiv (k * g) (sl2H F) = sl2H F := by
  obtain ⟨p,t,q,hg⟩ := exists_vec (autGroupToLieEquiv g (sl2H F))
  have hi := invariant g hg
  by_cases hq : q = 0
  · subst q
    have ht : t = 1 ∨ t = -1 := sq_eq_one_iff.mp (by simpa using hi)
    rcases ht with rfl | rfl
    · refine ⟨xAut (p/2), x_mem _, ?_⟩
      rw [autGroupToLieEquiv_mul_apply, hg, x_act, h_vec, vec_ext]
      constructor
      · ring
      constructor <;> ring
    · refine ⟨wAut 1 * xAut (-p/2), mul_mem (w_mem _) (x_mem _), ?_⟩
      rw [autGroupToLieEquiv_mul_apply, autGroupToLieEquiv_mul_apply, hg, x_act, w_act 1 one_ne_zero, h_vec, vec_ext]
      constructor
      · ring
      constructor <;> ring
  · let c := (1-t)/q
    have ht : t+c*q = 1 := by dsimp [c]; field_simp; ring
    have hp : p-2*c*t-c^2*q = 0 := by
      dsimp [c]; field_simp
      linear_combination hi
    refine ⟨yAut (-q/2) * xAut c, mul_mem (y_mem _) (x_mem _), ?_⟩
    rw [autGroupToLieEquiv_mul_apply, autGroupToLieEquiv_mul_apply, hg, x_act, hp, ht, y_act, h_vec, vec_ext]
    constructor
    · ring
    constructor <;> ring

/-- An automorphism fixing the standard Cartan generator is one of the `h(s)`. -/
theorem eq_hAut_of_fixes_h (g : autGroup F (L F))
    (hg : autGroupToLieEquiv g (sl2H F) = sl2H F) :
    ∃ s : F, s ≠ 0 ∧ g = hAut s := by
  let e := autGroupToLieEquiv g
  obtain ⟨a,b,c,hx⟩ := exists_vec (e (sl2X F))
  obtain ⟨d,f,k,hy⟩ := exists_vec (e (sl2Y F))
  have ex := e.map_lie (sl2H F) (sl2X F)
  have ey := e.map_lie (sl2H F) (sl2Y F)
  have exy := e.map_lie (sl2X F) (sl2Y F)
  change e (sl2H F) = sl2H F at hg
  rw [lie_sl2H_sl2X, map_smul, hg, hx, h_vec, vec_lie, vec_smul, vec_ext] at ex
  rw [lie_sl2H_sl2Y, map_smul, hg, hy, h_vec, vec_lie, vec_smul, vec_ext] at ey
  obtain rfl : b = 0 := by linear_combination ex.2.1/2
  obtain rfl : c = 0 := by linear_combination ex.2.2/4
  obtain rfl : d = 0 := by linear_combination -ey.1/4
  obtain rfl : f = 0 := by linear_combination -ey.2.1/2
  rw [lie_sl2X_sl2Y, hg, h_vec, hx, hy, vec_lie, vec_ext] at exy
  have hak : a*k = 1 := by simpa using exy.2.1.symm
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq a zero_lt_two
  have hn : s ≠ 0 := fun h => by simp [← hs, h] at hak
  have hk : k = (s⁻¹)^2 := by rw [inv_pow, hs]; exact eq_inv_of_mul_eq_one_right hak
  refine ⟨s,hn,?_⟩
  apply Subtype.ext; apply Units.ext; apply (sl2OrderedBasis F).ext; intro i
  change e (sl2OrderedBasis F i) = autGroupToLieEquiv (hAut s) (sl2OrderedBasis F i)
  fin_cases i
  · change e (sl2OrderedBasis F 0) = autGroupToLieEquiv (hAut s) (sl2OrderedBasis F 0)
    rw [sl2OrderedBasis_zero, hx, x_vec, h_act s hn, hs]; simp
  · change e (sl2OrderedBasis F 1) = autGroupToLieEquiv (hAut s) (sl2OrderedBasis F 1)
    rw [sl2OrderedBasis_one, hg, h_vec, h_act s hn]; simp
  · change e (sl2OrderedBasis F 2) = autGroupToLieEquiv (hAut s) (sl2OrderedBasis F 2)
    rw [sl2OrderedBasis_two, hy, y_vec, h_act s hn, hk]; simp

private lemma elementary_eq_top : elementaryAutGroup F (L F) = ⊤ := by
  apply top_unique
  intro g _
  obtain ⟨k,hk,he⟩ := reduce_to_h g
  obtain ⟨s,_,hs⟩ := eq_hAut_of_fixes_h (k*g) he
  have hm : k*g ∈ elementaryAutGroup F (L F) := hs ▸ h_mem s
  simpa using mul_mem (inv_mem hk) hm

omit [CharZero F] [IsAlgClosed F] in
private lemma repr_vec (p t q : F) (i : Fin 3) :
    (sl2OrderedBasis F).repr (vec p t q) i = ![p,t,q] i := by
  fin_cases i <;> rfl

private lemma matrices (c : F) (hc : c ≠ 0) :
    LinearMap.toMatrix (sl2OrderedBasis F) (sl2OrderedBasis F)
      (autGroupToLieEquiv (wAut c)).toLinearMap =
        !![0,0,-c^2; 0,-1,0; -(c⁻¹)^2,0,0] ∧
    LinearMap.toMatrix (sl2OrderedBasis F) (sl2OrderedBasis F)
      (autGroupToLieEquiv (hAut c)).toLinearMap =
        !![c^2,0,0; 0,1,0; 0,0,(c⁻¹)^2] := by
  constructor <;> ext i j <;> rw [LinearMap.toMatrix_apply]
  · change (sl2OrderedBasis F).repr (autGroupToLieEquiv (wAut c) ((sl2OrderedBasis F) j)) i = _
    fin_cases j
    · change (sl2OrderedBasis F).repr (autGroupToLieEquiv (wAut c) ((sl2OrderedBasis F) 0)) i = _
      rw [sl2OrderedBasis_zero, x_vec, w_act c hc, repr_vec]; fin_cases i <;> simp
    · change (sl2OrderedBasis F).repr (autGroupToLieEquiv (wAut c) ((sl2OrderedBasis F) 1)) i = _
      rw [sl2OrderedBasis_one, h_vec, w_act c hc, repr_vec]; fin_cases i <;> simp
    · change (sl2OrderedBasis F).repr (autGroupToLieEquiv (wAut c) ((sl2OrderedBasis F) 2)) i = _
      rw [sl2OrderedBasis_two, y_vec, w_act c hc, repr_vec]; fin_cases i <;> simp
  · change (sl2OrderedBasis F).repr (autGroupToLieEquiv (hAut c) ((sl2OrderedBasis F) j)) i = _
    fin_cases j
    · change (sl2OrderedBasis F).repr (autGroupToLieEquiv (hAut c) ((sl2OrderedBasis F) 0)) i = _
      rw [sl2OrderedBasis_zero, x_vec, h_act c hc, repr_vec]; fin_cases i <;> simp
    · change (sl2OrderedBasis F).repr (autGroupToLieEquiv (hAut c) ((sl2OrderedBasis F) 1)) i = _
      rw [sl2OrderedBasis_one, h_vec, h_act c hc, repr_vec]; fin_cases i <;> simp
    · change (sl2OrderedBasis F).repr (autGroupToLieEquiv (hAut c) ((sl2OrderedBasis F) 2)) i = _
      rw [sl2OrderedBasis_two, y_vec, h_act c hc, repr_vec]; fin_cases i <;> simp

end Sl2

open Sl2 in
/-- **Exercise 16.7** (Humphreys p. 88). In the standard basis `(x,h,y)`, the two displayed
matrices represent `w(c)` and `h(c)`. Every automorphism fixing `h`, in particular every
diagonal automorphism relative to the standard Cartan, is `h(s)` and is inner. The full
automorphism group equals both the elementary group and the inner group. -/
theorem exercise_16_7 {F : Type*} [Field F] [CharZero F] [IsAlgClosed F] :
    (wAut (1 : F))⁻¹ = wAut (-1) ∧
    (∀ c : F, c ≠ 0 → hAut c = wAut c * wAut (-1) ∧
      LinearMap.toMatrix (sl2OrderedBasis F) (sl2OrderedBasis F)
        (autGroupToLieEquiv (wAut c)).toLinearMap =
          !![0,0,-c^2; 0,-1,0; -(c⁻¹)^2,0,0] ∧
      LinearMap.toMatrix (sl2OrderedBasis F) (sl2OrderedBasis F)
        (autGroupToLieEquiv (hAut c)).toLinearMap =
          !![c^2,0,0; 0,1,0; 0,0,(c⁻¹)^2] ∧
      wAut c ∈ elementaryAutGroup F (sl (Fin 2) F) ∧
      hAut c ∈ elementaryAutGroup F (sl (Fin 2) F)) ∧
    (∀ g : autGroup F (sl (Fin 2) F), autGroupToLieEquiv g (sl2H F) = sl2H F →
      ∃ s : F, s ≠ 0 ∧ g = hAut s ∧ g ∈ innerAutSubgroup F (sl (Fin 2) F)) ∧
    innerAutSubgroup F (sl (Fin 2) F) = ⊤ ∧ elementaryAutGroup F (sl (Fin 2) F) = ⊤ := by
  have htop := elementary_eq_top (F := F)
  have ht : innerAutSubgroup F (sl (Fin 2) F) = ⊤ := by
    apply top_unique
    exact htop ▸ elementaryAutGroup_le_innerAutSubgroup (F := F) (sl (Fin 2) F)
  refine ⟨w_one_inv, fun c hc => ⟨by rw [hAut,w_one_inv], (matrices c hc).1, (matrices c hc).2,
    w_mem c, h_mem c⟩, ?_, ht, htop⟩
  intro g hg
  obtain ⟨s,hs,rfl⟩ := eq_hAut_of_fixes_h g hg
  exact ⟨s,hs,rfl, elementaryAutGroup_le_innerAutSubgroup (F := F) (sl (Fin 2) F) (h_mem s)⟩

end HumphreysCh4
