import Humphreys.Ch5.Linear19

/-! # §19.2. Type C, using the block basis of §1.2 -/
noncomputable section
namespace HumphreysCh5.Symplectic19
open LieAlgebra Symplectic Matrix HumphreysCh1 LieSubalgebra Sum
attribute [local instance 100] LieRing.ofAssociativeRing
variable (K : Type*) [Field K] {n : ℕ}

def D (i j : Fin n) := spStdBasis n K (.inl (i,j))
def U (i : Fin n) := spStdBasis n K (.inr (.inl ⟨(i,i),le_rfl⟩))
def V (i : Fin n) := spStdBasis n K (.inr (.inr ⟨(i,i),le_rfl⟩))

theorem dd (i j k l : Fin n) :
    ⁅D K i j,D K k l⁆ = (if j = k then D K i l else 0) -
      (if l = i then D K k j else 0) := by
  apply Subtype.ext
  by_cases h : j = k <;> by_cases g : l = i <;>
    simp [D,coe_spStdBasis_apply,spStdMat,sub_lie,lie_sub,h,g] <;>
    (try split_ifs) <;> grind

theorem du (i j : Fin n) (h : i ≠ j) :
    ⁅D K i j,⁅D K i j,U K j⁆⁆ = (2 : K) • U K i := by
  apply Subtype.ext
  simp [D,U,coe_spStdBasis_apply,spStdMat,sub_lie,lie_add,h,Ne.symm h,two_smul]

theorem vd (i j : Fin n) (h : i ≠ j) :
    ⁅⁅V K j,D K j i⁆,D K j i⁆ = (2 : K) • V K i := by
  apply Subtype.ext
  have eq : (⁅V K j,D K j i⁆).val =
      single (inr j) (inl i) (1 : K) + single (inr i) (inl j) 1 := by
    simp [D,V,coe_spStdBasis_apply,spStdMat,lie_sub]
  rw [coe_bracket,eq]
  simp [D,V,coe_spStdBasis_apply,spStdMat,add_lie,lie_sub,h,Ne.symm h,two_smul]

theorem uv (i : Fin n) : ⁅U K i,V K i⁆ = D K i i := by
  apply Subtype.ext
  simp [U,V,D,coe_spStdBasis_apply,spStdMat]

def E : Fin (n+1) → sp (Fin (n+1)) K :=
  Fin.lastCases (U K (Fin.last n)) (fun i => D K i.castSucc i.succ)
def F : Fin (n+1) → sp (Fin (n+1)) K :=
  Fin.lastCases (V K (Fin.last n)) (fun i => D K i.succ i.castSucc)
def H : Fin (n+1) → sp (Fin (n+1)) K :=
  Fin.lastCases (D K (Fin.last n) (Fin.last n))
    (fun i => D K i.castSucc i.castSucc - D K i.succ i.succ)

variable [CharZero K]

theorem generate (n : ℕ) :
    lieSpan K (sp (Fin (n+1)) K) (Set.range (E K) ∪ Set.range (F K)) = ⊤ := by
  let S := lieSpan K (sp (Fin (n+1)) K) (Set.range (E K) ∪ Set.range (F K))
  have he (i : Fin (n+1)) : E K i ∈ S := subset_lieSpan (Or.inl ⟨i,rfl⟩)
  have hf (i : Fin (n+1)) : F K i ∈ S := subset_lieSpan (Or.inr ⟨i,rfl⟩)
  have path (j : ℕ) (hj : j < n+1) (i : Fin (n+1)) (hi : i.val < j) :
      D K i ⟨j,hj⟩ ∈ S ∧ D K ⟨j,hj⟩ i ∈ S := by
    induction j with
    | zero => omega
    | succ j ih =>
      let k : Fin n := ⟨j,by omega⟩
      have a : D K k.castSucc k.succ ∈ S := by simpa [E] using he k.castSucc
      have b : D K k.succ k.castSucc ∈ S := by simpa [F] using hf k.castSucc
      by_cases h : i = k.castSucc
      · rw [h]; exact ⟨a,b⟩
      obtain ⟨c,d⟩ := ih (by omega) (by simp [k,Fin.ext_iff] at h; omega)
      have ne : i ≠ k.succ := by simp [k,Fin.ext_iff]; omega
      change D K i k.castSucc ∈ S at c
      change D K k.castSucc i ∈ S at d
      exact ⟨by simpa [dd,Ne.symm ne] using! S.lie_mem c a,
        by simpa [dd,ne] using! S.lie_mem b d⟩
  have off (i j : Fin (n+1)) (h : i ≠ j) : D K i j ∈ S := by
    rcases lt_or_gt_of_ne h with h|h
    · exact (path j j.isLt i h).1
    · exact (path i i.isLt j h).2
  have u := he (Fin.last n)
  have v := hf (Fin.last n)
  simp [E,F] at u v
  have upper (i : Fin (n+1)) : U K i ∈ S := by
    by_cases hi : i = Fin.last n
    · exact hi.symm ▸ u
    have a := off _ _ hi
    have t := S.lie_mem a (S.lie_mem a u)
    rw [du K _ _ hi] at t
    exact (S.toSubmodule.smul_mem_iff two_ne_zero).mp t
  have lower (i : Fin (n+1)) : V K i ∈ S := by
    by_cases hi : i = Fin.last n
    · exact hi.symm ▸ v
    have a := off _ _ (Ne.symm hi)
    have t := S.lie_mem (S.lie_mem v a) a
    rw [vd K _ _ hi] at t
    exact (S.toSubmodule.smul_mem_iff two_ne_zero).mp t
  suffices S.toSubmodule = ⊤ from toSubmodule_injective this
  rw [← top_le_iff,← (spStdBasis (n+1) K).span_eq,Submodule.span_le]
  rintro _ ⟨(⟨i,j⟩ | (⟨⟨i,j⟩,h⟩ | ⟨⟨i,j⟩,h⟩)),rfl⟩
  · by_cases hij : i = j
    · subst j; change D K i i ∈ S; rw [← uv]; exact S.lie_mem (upper i) (lower i)
    exact off i j hij
  · by_cases hij : i = j
    · subst j; exact upper i
    have eq : spStdBasis (n+1) K (.inr (.inl ⟨(i,j),h⟩)) = ⁅D K i j,U K j⁆ := by
      apply Subtype.ext
      simp [D,U,coe_spStdBasis_apply,spStdMat,sub_lie,hij]
    rw [eq]; exact S.lie_mem (off i j hij) (upper j)
  · by_cases hij : i = j
    · subst j; exact lower i
    have eq : spStdBasis (n+1) K (.inr (.inr ⟨(i,j),h⟩)) = ⁅V K j,D K j i⁆ := by
      apply Subtype.ext
      simp [D,V,coe_spStdBasis_apply,spStdMat,lie_sub,hij]; abel
    rw [eq]; exact S.lie_mem (lower j) (off j i (Ne.symm hij))

omit [CharZero K] in
theorem actU (i j : Fin n) :
    ⁅D K i i,U K j⁆ = if i = j then (2 : ℤ) • U K j else 0 := by
  apply Subtype.ext
  by_cases h : i = j
  · subst i; simp [D,U,coe_spStdBasis_apply,spStdMat,sub_lie,two_smul]
  · simp [D,U,coe_spStdBasis_apply,spStdMat,sub_lie,h,Ne.symm h]

omit [CharZero K] in
theorem actV (i j : Fin n) :
    ⁅D K i i,V K j⁆ = if i = j then -((2 : ℤ) • V K j) else 0 := by
  apply Subtype.ext
  by_cases h : i = j
  · subst i; simp [D,V,coe_spStdBasis_apply,spStdMat,sub_lie,two_smul]; abel
  · simp [D,V,coe_spStdBasis_apply,spStdMat,sub_lie,h,Ne.symm h]

set_option maxHeartbeats 1500000 in
omit [CharZero K] in
theorem rel (n : ℕ) : Initial (CartanMatrix.C (n+1))ᵀ (H K) (E K) (F K) where
  hh i j := by
    have comm (a b : Fin (n+1)) : ⁅D K a a,D K b b⁆ = 0 := by
      by_cases h : a = b
      · simp [h]
      · simp [dd,h,Ne.symm h]
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      simp [H,sub_lie,lie_sub,comm]
  ef i := by
    cases i using Fin.lastCases <;> simp [E,F,H,uv,dd]
  off i j hij := by
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · contradiction
    · apply Subtype.ext
      simp [E,F,U,D,coe_spStdBasis_apply,spStdMat,lie_sub,hij]
    · apply Subtype.ext
      simp [E,F,V,D,coe_spStdBasis_apply,spStdMat,sub_lie,Ne.symm hij]
    · simp at hij; simp [E,F,dd,hij,Ne.symm hij]
  he i j := by
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      simp [H,E,sub_lie,actU,dd,CartanMatrix.C]
    all_goals split_ifs <;> first | omega | grind
  hf i j := by
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      simp [H,F,sub_lie,actV,dd,CartanMatrix.C]
    all_goals split_ifs <;> first | omega | grind

def basisC (n : ℕ) := (rel K n).basis (K := K)
  (by rw [nondegenerate_iff_det_ne_zero,det_transpose,CartanMatrix.C_det (by omega)]; decide)
  (by simp [CartanMatrix.C])
  (by
    intro i hi
    have t := congrArg (fun x : sp (Fin (n+1)) K => x.val (inl i) (inl i)) hi
    cases i using Fin.lastCases with
    | last => simp [H,D,coe_spStdBasis_apply,spStdMat] at t
    | cast j => simp [H,D,coe_spStdBasis_apply,spStdMat,(Fin.castSucc_lt_succ (i := j)).ne'] at t)
  (generate K n)
end HumphreysCh5.Symplectic19
