import Humphreys.Ch5.Rigidity18
import TauCeti.LinearAlgebra.Matrix.Cartan.Classical

/-! # §19.2. Simplicity along a chain of simple roots -/
noncomputable section
namespace HumphreysCh5
open LieAlgebra LieSubalgebra TauCeti Matrix
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} {n : ℕ}

theorem chain_simple (b : LieAlgebra.Basis (Fin n) H) (hn : 0 < n)
    (hd : ∀ i, b.A i i = 2)
    (edge : ∀ i j : Fin n, i.val + 1 = j.val ∨ j.val + 1 = i.val → b.A j i ≠ 0) :
    IsSimple K L where
  non_abelian := by
    intro ab
    let i : Fin n := ⟨0, hn⟩
    apply (b.sl2 i).h_ne_zero
    rw [← (b.sl2 i).lie_e_f]
    exact trivial_lie_zero L L _ _
  eq_bot_or_eq_top J := by
    by_cases h : ∀ i, b.h i ∉ J
    · left
      let s := isSerreSystem_lieBasis b
      have inj := presentation_injective (K := K) (A := b.Aᵀ)
        (by rw [nondegenerate_iff_det_ne_zero,det_transpose]; exact b.nondegen.det_ne_zero)
        hd (J.mkQ.comp (serreLift s)) (by
          intro i
          rw [LieHom.comp_apply,serreLift_serreH]
          exact fun hz => h i (J.mkQ_eq_zero.mp hz))
      apply eq_bot_iff.mpr
      intro x hx
      obtain ⟨y,rfl⟩ := serreLift_surjective s b.span_ef x
      have hy : y = 0 := inj (by rw [map_zero]; exact J.mkQ_eq_zero.mpr hx)
      rw [hy,map_zero]
      exact zero_mem _
    push Not at h
    obtain ⟨i,hi⟩ := h
    right
    have step (a c : Fin n) (ha : b.h a ∈ J) (hac : b.A c a ≠ 0) : b.e c ∈ J := by
      have t := lie_mem_left K L J _ (b.e c) ha
      rw [b.lie_h_e,← Int.cast_smul_eq_zsmul K] at t
      exact (J.toSubmodule.smul_mem_iff (Int.cast_ne_zero.mpr hac : (b.A c a : K) ≠ 0)).mp t
    have adjacent (a c : Fin n) (ha : b.h a ∈ J)
        (hac : a.val + 1 = c.val ∨ c.val + 1 = a.val) : b.h c ∈ J := by
      rw [← (b.sl2 c).lie_e_f]
      exact lie_mem_left K L J _ _ (step a c ha (edge a c hac))
    have down (k : ℕ) (hk : k < n) (ha : b.h ⟨k,hk⟩ ∈ J) : b.h ⟨0,hn⟩ ∈ J := by
      induction k with
      | zero => exact ha
      | succ k ih => exact ih (by omega) (adjacent _ _ ha (by simp))
    have allH (j : Fin n) : b.h j ∈ J := by
      obtain ⟨k,hk⟩ := j
      induction k with
      | zero => exact down i i.isLt hi
      | succ k ih => exact adjacent _ _ (ih (by omega)) (by simp)
    have sp : lieSpan K L (Set.range b.e ∪ Set.range b.f) ≤ J.toLieSubalgebra := by
      rw [lieSpan_le]
      rintro _ (⟨j,rfl⟩ | ⟨j,rfl⟩)
      · exact step j j (allH j) (by rw [hd]; decide)
      · have t := lie_mem_left K L J _ (b.f j) (allH j)
        rw [(b.sl2 j).lie_lie_smul_f K,neg_mem_iff] at t
        exact (J.toSubmodule.smul_mem_iff two_ne_zero).mp t
    rw [b.span_ef] at sp
    exact eq_top_iff.mpr fun x _ => sp (show x ∈ (⊤ : LieSubalgebra K L) from trivial)

end HumphreysCh5
