import Humphreys.Ch5.Words18
import Mathlib.Algebra.Lie.Sl2

/-! # §18.3. The extra relations and finite quotients -/
noncomputable section
namespace HumphreysCh5
open LieAlgebra LieModule CartanMatrix
variable {K I L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  {A : Matrix I I ℤ} {h e f : I → L}

/-- The assumptions used before passing to the Serre quotient. -/
structure Initial (A : Matrix I I ℤ) (h e f : I → L) : Prop where
  hh : ∀ i j, ⁅h i,h j⁆ = 0
  ef : ∀ i, ⁅e i,f i⁆ = h i
  off : ∀ i j, i ≠ j → ⁅e i,f j⁆ = 0
  he : ∀ i j, ⁅h i,e j⁆ = A i j • e j
  hf : ∀ i j, ⁅h i,f j⁆ = -(A i j • f j)

namespace Initial
theorem flip (s : Initial A h e f) : Initial A (fun i => -h i) f e where
  hh i j := by simp [s.hh]
  ef i := by rw [← lie_skew,s.ef]
  off i j hij := by rw [← lie_skew,s.off j i hij.symm,neg_zero]
  he i j := by rw [neg_lie,s.hf,neg_neg]
  hf i j := by rw [neg_lie,s.he]

theorem map {M : Type*} [LieRing M] [LieAlgebra K M] (s : Initial A h e f)
    (p : L →ₗ⁅K⁆ M) : Initial A (p ∘ h) (p ∘ e) (p ∘ f) where
  hh i j := by simp [← p.map_lie,s.hh]
  ef i := by simp [← p.map_lie,s.ef]
  off i j hij := by simp [← p.map_lie,s.off i j hij]
  he i j := by simp [← p.map_lie,s.he]
  hf i j := by simp [← p.map_lie,s.hf]

theorem triple (s : Initial A h e f) {i : I} (hi : A i i = 2) (hn : h i ≠ 0) :
    IsSl2Triple (h i) (e i) (f i) :=
  ⟨hn,s.ef i,by simp [s.he,hi,two_smul],by simp [s.hf,hi,two_smul]⟩

variable (K) [CharZero K]
include K in
private theorem f_zero (s : Initial A h e f) {i : I} (hi : A i i = 2)
    (hz : h i = 0) : f i = 0 := by
  have hf := s.hf i i
  rw [hi,hz,zero_lie,← Int.cast_smul_eq_zsmul K] at hf
  simpa using hf

omit [CharZero K] in
private theorem primitive (s : Initial A h e f) {i j : I} (hij : i ≠ j)
    (t : IsSl2Triple (h i) (e i) (f i)) (hn : f j ≠ 0) {n : ℕ} (ha : A i j = -(n:ℤ)) :
    t.HasPrimitiveVectorWith (f j) (n : K) := by
  refine ⟨hn,?_,s.off i j hij⟩
  rw [s.hf,ha,← Int.cast_smul_eq_zsmul K]
  simp

theorem finite_relation [FiniteDimensional K L] (s : Initial A h e f) {i j : I}
    (hi : A i i = 2) (hij : i ≠ j) (ha : A i j ≤ 0) :
    (ad K L (f i) ^ ((-A i j).toNat + 1)) (f j) = 0 := by
  by_cases hz : h i = 0
  · simp [s.f_zero K hi hz]
  by_cases hj : f j = 0
  · simp [hj]
  exact (s.primitive K hij (s.triple hi hz) hj (n := (-A i j).toNat) (by omega)).pow_toEnd_f_eq_zero_of_eq_nat rfl

end Initial

variable (K) [CharZero K]
theorem lemma_18_3 (s : Initial A h e f) {i j : I} (hi : A i i = 2) (hij : i ≠ j)
    (ha : A i j ≤ 0) (hz : A i j = 0 → A j i = 0) (k : I) :
    ⁅e k,(ad K L (f i) ^ ((-A i j).toNat + 1)) (f j)⁆ = 0 := by
  by_cases hk : k = i
  · subst k
    by_cases h0 : h i = 0
    · simp [s.f_zero K hi h0]
    by_cases hj : f j = 0
    · simp [hj]
    have hp := s.primitive K hij (s.triple hi h0) hj (n := (-A i j).toNat) (by omega)
    exact (hp.lie_e_pow_succ_toEnd_f _).trans (by simp)
  have comm (n : ℕ) : ⁅e k,(ad K L (f i) ^ n) (f j)⁆ =
      (ad K L (f i) ^ n) ⁅e k,f j⁆ := by
    induction n with
    | zero => simp
    | succ n ih => simp [pow_succ',leibniz_lie,s.off k i hk,ih]
  rw [comm]
  by_cases hkj : k = j
  · subst k
    rw [s.ef,pow_succ,mul_apply_eq_comp,ad_apply,← lie_skew,s.hf,neg_neg]
    by_cases h0 : A i j = 0
    · simp [hz h0]
    obtain ⟨r,hr⟩ : ∃ r, (-A i j).toNat = r+1 := ⟨(-A i j).toNat-1,by omega⟩
    rw [hr,pow_succ,mul_apply_eq_comp]
    simp
  · rw [s.off k j hkj,map_zero]

def serreIdeal (e f : I → L) (A : Matrix I I ℤ) : LieIdeal K L :=
  LieSubmodule.lieSpan K _ {z | ∃ i j, i ≠ j ∧
    (z = (ad K L (e i) ^ ((-A i j).toNat+1)) (e j) ∨
     z = (ad K L (f i) ^ ((-A i j).toNat+1)) (f j))}

theorem exercise_18_3 (s : Initial A h e f) (hd : ∀ i, A i i = 2)
    (ha : ∀ i j, i ≠ j → A i j ≤ 0) (J : LieIdeal K L) [FiniteDimensional K (L ⧸ J)] :
    serreIdeal K e f A ≤ J := by
  apply LieSubmodule.lieSpan_le.mpr
  rintro _ ⟨i,j,hij,rfl|rfl⟩ <;> rw [SetLike.mem_coe,← J.mkQ_eq_zero,LieHom.map_ad_pow]
  · exact (s.flip.map J.mkQ).finite_relation K (hd i) hij (ha i j hij)
  · exact (s.map J.mkQ).finite_relation K (hd i) hij (ha i j hij)

namespace PreSerre
variable [DecidableEq I] (A : Matrix I I ℤ)
def gen (g : Generators I) : PreSerre K A := (firstRelations K A).mkQ (FreeLieAlgebra.of K g)
abbrev H (i : I) := gen K A (.H i)
abbrev X (i : I) := gen K A (.E i)
abbrev Y (i : I) := gen K A (.F i)

omit [CharZero K] in
theorem initial : Initial A (H K A) (X K A) (Y K A) := by
  have rel (t) (ht : t ∈ Set.range (Relations.HH K) ∪ Set.range (Relations.EF K) ∪
      Set.range (Relations.HE K A) ∪ Set.range (Relations.HF K A)) :
      (firstRelations K A).mkQ t = 0 :=
    (firstRelations K A).mkQ_eq_zero.mpr (LieSubmodule.subset_lieSpan ht)
  constructor
  · intro i j
    simpa [Relations.HH,H,gen] using rel _ (.inl (.inl (.inl ⟨(i,j),rfl⟩)))
  · intro i
    simpa [Relations.EF,H,X,Y,gen,sub_eq_zero] using rel _ (.inl (.inl (.inr ⟨(i,i),rfl⟩)))
  · intro i j hij
    simpa [Relations.EF,hij,X,Y,gen] using rel _ (.inl (.inl (.inr ⟨(i,j),rfl⟩)))
  · intro i j
    simpa [Relations.HE,H,X,gen,sub_eq_zero] using rel _ (.inl (.inr ⟨(i,j),rfl⟩))
  · intro i j
    apply add_eq_zero_iff_eq_neg.mp
    simpa [Relations.HF,H,Y,gen] using rel _ (.inr ⟨(i,j),rfl⟩)
end PreSerre
end HumphreysCh5
