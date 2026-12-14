import Humphreys.Ch7.RankOneLattices
import Mathlib.Algebra.Lie.BaseChange

open TauCeti TauCeti.Sl2Std
open scoped TensorProduct

namespace HumphreysCh7.RankOne
variable {K : Type*} [Field K]

/-- Dual of the weight lattice of the simple module of highest weight n.
The adjacent weights differ by two. Faithfulness excludes n = 0. -/
theorem cartan_parity (n : ℕ) (hn : 0 < n) (t : K) :
    (∀ i : Fin (n+1), ∃ z : ℤ, t * ((n : K) - 2 * i.val) = z) ↔
    if Even n then ∃ z : ℤ, 2 * t = z else ∃ z : ℤ, t = z := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := h 0
    obtain ⟨b,hb⟩ := h ⟨1, by omega⟩
    simp only [Fin.val_zero,Nat.cast_zero,Nat.cast_one,mul_zero,sub_zero,mul_one] at ha hb
    have hd : 2 * t = ((a-b : ℤ) : K) := by
      rw [Int.cast_sub, ← ha, ← hb]
      ring
    split
    · exact ⟨_,hd⟩
    · next he =>
        obtain ⟨m,hm⟩ := Nat.not_even_iff_odd.mp he
        refine ⟨a - m * (a-b), ?_⟩
        rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ← hd, ← ha, hm]
        push_cast
        ring
  · intro h i
    split at h
    · next he =>
        obtain ⟨m,hm⟩ := he
        obtain ⟨z,hz⟩ := h
        refine ⟨z * (m - (i.val : ℤ)), ?_⟩
        rw [Int.cast_mul, ← hz,congrArg (Nat.cast (R := K)) hm]
        push_cast
        ring
    · obtain ⟨z,hz⟩ := h
      exact ⟨z * ((n : ℤ) - 2 * i.val),by rw [hz]; push_cast; rfl⟩

/-- Exercise 27.4 in the Chevalley coordinates (e,f,h) on the monomial lattice. -/
theorem stabilizer_parity (n : ℕ) (hn : 0 < n) (a b t : K) :
    (∀ v : Sl2Std K n, (∀ i, ∃ z : ℤ, v i = z) →
      ∀ i, ∃ z : ℤ, (a • raise K n v + b • lower K n v + t • diag K n v) i = z) ↔
      (∃ z : ℤ, a = z) ∧ (∃ z : ℤ, b = z) ∧
      (if Even n then ∃ z : ℤ, 2*t = z else ∃ z : ℤ, t = z) := by
  rw [← cartan_parity n hn t]
  constructor
  · intro h
    have e (i : Fin (n+1)) := h (basis K n i) (fun j => by
      by_cases he : j = i
      · exact ⟨1,by simp [he]⟩
      · exact ⟨0,by simp [he]⟩)
    refine ⟨?_,?_,?_⟩
    · let i : Fin (n+1) := ⟨1,by omega⟩
      have hi : (0 : Fin (n+1)) ≠ i := by simp [i,Fin.ext_iff]
      simpa [hn,hi,i,Fin.ext_iff] using e i 0
    · let j : Fin (n+1) := ⟨n-1,by omega⟩
      have hj : Fin.last n ≠ j := by simp [j, Fin.ext_iff]; omega
      simpa [hn,hj,j,Fin.ext_iff,show n ≠ n-1 by omega] using e j (Fin.last n)
    · intro i
      have r : raise K n (basis K n i) i = 0 := by
        rw [raise_apply]
        split
        · rw [basis_apply,ite_eq_right (by simp [Fin.ext_iff]),mul_zero]
        · rfl
      have l : lower K n (basis K n i) i = 0 := by
        rw [lower_apply]
        split
        · rw [basis_apply,ite_eq_right (by simp [Fin.ext_iff]; omega),mul_zero]
        · rfl
      simpa only [Sl2Std.add_apply,Sl2Std.smul_apply,r,l,diag_apply,basis_apply,
        ite_true,mul_one,mul_zero,zero_add] using e i i
  · rintro ⟨⟨x,rfl⟩,⟨y,rfl⟩,h⟩ v hv i
    obtain ⟨z,hz⟩ := h i
    obtain ⟨w,hw⟩ := hv i
    have hr : ∃ r : ℤ, raise K n v i = r := by
      rw [raise_apply]
      split
      · next h =>
          obtain ⟨r,hr⟩ := hv ⟨i.val+1,by omega⟩
          exact ⟨(i.val+1 : ℤ)*r,by rw [hr]; push_cast; rfl⟩
      · exact ⟨0,by simp⟩
    have hl : ∃ s : ℤ, lower K n v i = s := by
      rw [lower_apply]
      split
      · next h =>
          obtain ⟨s,hs⟩ := hv ⟨i.val-1,by omega⟩
          exact ⟨((n : ℤ)-i.val+1)*s,by rw [hs]; push_cast; rfl⟩
      · exact ⟨0,by simp⟩
    obtain ⟨r,hr⟩ := hr
    obtain ⟨s,hs⟩ := hl
    refine ⟨x*r+y*s+z*w,?_⟩
    simp only [Sl2Std.add_apply,Sl2Std.smul_apply,diag_apply,hr,hs,hw,Int.cast_add,
      Int.cast_mul,← hz,mul_assoc]


/-- Exercise 27.5. For any intermediate integral form, doubling carries it
back into the smaller one. After scalar extension we can divide by two. -/
theorem inclusion_isomorphism {L : Type*} [LieRing L]
    (A B : LieSubalgebra ℤ L) (h : A ≤ B) (hd : ∀ v ∈ B, (2 : ℤ) • v ∈ A)
    (K : Type*) [Field K] (hk : (2 : K) ≠ 0) :
    ∃ e : (K ⊗[ℤ] A) ≃ₗ⁅K⁆ (K ⊗[ℤ] B),
      ∀ c : K, ∀ v : A, e (c ⊗ₜ[ℤ] v) = c ⊗ₜ[ℤ] LieSubalgebra.inclusion h v := by
  let f := LieSubalgebra.inclusion h
  let g : B →ₗ[ℤ] A :=
    ((2 : ℤ) • B.incl.toLinearMap).codRestrict A.toSubmodule (fun v => hd v v.property)
  have gf : g.comp f.toLinearMap = (2 : ℤ) • LinearMap.id := by
    apply LinearMap.ext
    intro v
    rfl
  have fg : f.toLinearMap.comp g = (2 : ℤ) • LinearMap.id := by
    apply LinearMap.ext
    intro v
    rfl
  let F : (K ⊗[ℤ] A) →ₗ⁅K⁆ (K ⊗[ℤ] B) :=
    { f.toLinearMap.baseChange K with
      map_lie' := fun {u v} =>
        (LieAlgebra.ExtendScalars.map (AlgHom.id ℤ K) f).map_lie u v }
  have left (u : K ⊗[ℤ] A) : g.baseChange K (F u) = (2 : K) • u := by
    change ((g.baseChange K).comp (f.toLinearMap.baseChange K)) u = _
    rw [← LinearMap.baseChange_comp, gf, LinearMap.baseChange_smul, LinearMap.baseChange_id,
      LinearMap.smul_apply, LinearMap.id_apply, ← Int.cast_smul_eq_zsmul K]
    norm_num
  have right (v : K ⊗[ℤ] B) : F (g.baseChange K v) = (2 : K) • v := by
    change ((f.toLinearMap.baseChange K).comp (g.baseChange K)) v = _
    rw [← LinearMap.baseChange_comp, fg, LinearMap.baseChange_smul, LinearMap.baseChange_id,
      LinearMap.smul_apply, LinearMap.id_apply, ← Int.cast_smul_eq_zsmul K]
    norm_num
  have bij : Function.Bijective F := by
    constructor
    · intro u v e
      apply smul_right_injective _ hk
      change (2 : K) • u = (2 : K) • v
      rw [← left, ← left, e]
    · intro v
      exact ⟨(2 : K)⁻¹ • g.baseChange K v, by rw [map_smul,right,inv_smul_smul₀ hk]⟩
  exact ⟨LieEquiv.ofBijective F bij,fun _ _ => rfl⟩


/-- In type A₁ the root lattice contains the weight 2. Proposition
27.2 thus forces twice the toral coordinate to be integral, even for
reducible faithful modules. -/
theorem rank_one_base_change {L : Type*} [LieRing L] {F : Type*} [Field F]
    [LieAlgebra F L] (A B : LieSubalgebra ℤ L) (h : A ≤ B) (H : L) (hh : H ∈ A)
    (decomp : ∀ v ∈ B, ∃ w ∈ A, ∃ t : F, v = w + t • H ∧ ∃ z : ℤ, 2*t = z)
    (K : Type*) [Field K] (hk : 2 < ringChar K) :
    ∃ e : (K ⊗[ℤ] A) ≃ₗ⁅K⁆ (K ⊗[ℤ] B),
      ∀ c : K, ∀ v : A, e (c ⊗ₜ[ℤ] v) = c ⊗ₜ[ℤ] LieSubalgebra.inclusion h v := by
  have h2 : (2 : K) ≠ 0 := by
    have hne : ((2 : ℕ) : K) ≠ 0 := fun e =>
      (Nat.not_dvd_of_pos_of_lt (by decide) hk) ((ringChar.spec K 2).mp e)
    simpa using hne
  apply inclusion_isomorphism A B h _ K h2
  intro v hv
  obtain ⟨w,hw,t,rfl,z,hz⟩ := decomp v hv
  rw [smul_add, ← Int.cast_smul_eq_zsmul F (2 : ℤ) (t • H),smul_smul,Int.cast_ofNat,hz,
    Int.cast_smul_eq_zsmul]
  exact A.add_mem (A.smul_mem _ hw) (A.smul_mem _ hh)

end HumphreysCh7.RankOne
