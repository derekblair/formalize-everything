import Humphreys.Ch1.SolvableNilpotent3
import Humphreys.Ch1.IdealsAndHomomorphisms2

open LieAlgebra LieAlgebra.SpecialLinear HumphreysCh1
namespace HumphreysCh7.TypeA
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {K : Type*} [Field K]
local notation "S" => SpecialLinear.sl (Fin n) K
private abbrev E (K : Type*) [Field K] {i j : Fin n} (h : i ≠ j) := single i j h (1 : K)

private theorem third (hn : 3 ≤ n) (i j : Fin n) : ∃ k, k ≠ i ∧ k ≠ j := by
  have h : ({i,j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt (Finset.card_le_two) hn
  simpa using Finset.exists_mem_notMem_of_card_lt_card h

private theorem chain {i j k : Fin n} (h : i ≠ j) (g : j ≠ k) (e : i ≠ k) :
    ⁅E K h,E K g⁆ = E K e := by
  apply Subtype.ext
  simp [E,Matrix.lie_single_single,e.symm]

private theorem all_units (hn : 3 ≤ n) (I : LieIdeal K S)
    {i j : Fin n} (h : i ≠ j) (hE : E K h ∈ I) : I = ⊤ := by
  have row (k : Fin n) (e : i ≠ k) : E K e ∈ I := by
    by_cases g : j = k
    · subst k; exact hE
    rw [← chain h g e,← lie_skew]
    exact I.neg_mem (I.lie_mem hE)
  have off (p q : Fin n) (hpq : p ≠ q) : E K hpq ∈ I := by
    by_cases pi : p = i
    · subst p; exact row _ hpq
    by_cases iq : i = q
    · subst q
      obtain ⟨k,kp,ki⟩ := third hn p i
      rw [← chain kp.symm ki hpq, ← lie_skew]
      apply I.neg_mem
      apply I.lie_mem
      rw [← chain pi ki.symm kp.symm]
      exact I.lie_mem (row _ ki.symm)
    rw [← chain pi iq hpq]
    exact I.lie_mem (row _ iq)
  have diag (p q : Fin n) : singleSubSingle p q (1 : K) ∈ I := by
    by_cases e : p = q
    · subst q
      have he : singleSubSingle p p (1 : K) = 0 := by apply Subtype.ext; simp
      rw [he]; exact I.zero_mem
    rw [← TauCeti.lie_single_single_eq_singleSubSingle e 1]
    exact I.lie_mem (off q p (Ne.symm e))
  apply eq_top_iff.mpr
  intro A _
  have mem : A.val ∈ I.toSubmodule.map (S).toSubmodule.subtype := by
    refine TauCeti.mem_of_trace_eq_zero_of_single_mem ?_ ?_ A.2
    · intro p q e c
      exact ⟨c • E K e, I.smul_mem c (off p q e), by simp [E,Matrix.smul_single]⟩
    · intro p q c
      exact ⟨c • singleSubSingle p q 1, I.smul_mem c (diag p q),
        by simp [Matrix.smul_single,smul_sub]⟩
  obtain ⟨B,hB,e⟩ := mem
  exact (show B = A from Subtype.ext e) ▸ hB

/-- Three brackets extract one entry in every characteristic, including two. -/
private theorem extract_entry {i j k : Fin n} (h : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) (X : S) :
    ⁅E K kj,⁅E K h,⁅E K ki.symm,X⁆⁆⁆ = X.val j i • E K h := by
  have aux : ⁅E K h,⁅E K ki.symm,X⁆⁆ =
      -(X.val j i • E K ki.symm) - X.val k i • E K h := by
    apply Subtype.ext
    simp only [LieSubalgebra.coe_bracket,E,val_single,LieRing.of_associative_ring_bracket,
      mul_sub,sub_mul,]
    rw [← Matrix.mul_assoc, Matrix.single_mul_single_of_ne _ _ _ _ h.symm,
      Matrix.zero_mul,Matrix.mul_assoc X.val, Matrix.single_mul_single_of_ne _ _ _ _ ki,
      Matrix.mul_zero, ← Matrix.mul_assoc, Matrix.single_mul_mul_single,
      Matrix.single_mul_mul_single]
    simp [Matrix.smul_single]
  have z : ⁅E K kj,E K h⁆ = 0 := by
    apply Subtype.ext
    simp [E,Matrix.lie_single_single,h.symm,kj.symm]
  rw [aux,lie_sub,lie_neg,lie_smul,lie_smul,z,smul_zero,sub_zero,
    ← lie_skew,chain ki.symm kj h,smul_neg,neg_neg]

theorem proper_central (hn : 3 ≤ n) (I : LieIdeal K S) (hi : I ≠ ⊤) :
    I ≤ center K S := by
  have off (X : S) (hx : X ∈ I) (j i : Fin n) (e : i ≠ j) : X.val j i = 0 := by
    by_contra h
    obtain ⟨k,ki,kj⟩ := third hn i j
    apply hi
    apply all_units hn I e
    have mem := I.smul_mem (X.val j i)⁻¹ ((extract_entry e ki kj X) ▸
      I.lie_mem (I.lie_mem (I.lie_mem hx)) : X.val j i • E K e ∈ I)
    rwa [smul_smul,inv_mul_cancel₀ h,one_smul] at mem
  intro X hx
  have diag (i j : Fin n) : X.val j j = X.val i i := by
    by_cases e : i = j
    · rw [e]
    have eq := off ⁅E K e,X⁆ (I.lie_mem hx) i j (Ne.symm e)
    apply sub_eq_zero.mp
    simpa [E,LieRing.of_associative_ring_bracket] using eq
  rw [LieModule.mem_maxTrivSubmodule]
  intro Y
  let o : Fin n := ⟨0,by omega⟩
  have eq : X.val = X.val o o • (1 : Matrix (Fin n) (Fin n) K) := by
    ext i j
    by_cases e : i = j
    · subst j; simp [diag o i]
    · simp [e,off X hx i j (Ne.symm e)]
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket,LieRing.of_associative_ring_bracket,eq,mul_smul_comm,
    smul_mul_assoc,mul_one,one_mul,sub_self]
  rfl


private theorem distinct (hn : 3 ≤ n) : ∃ i j : Fin n, i ≠ j :=
  ⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩

theorem simple (hn : 2 ≤ n) (h : ¬ ringChar K ∣ n) : LieAlgebra.IsSimple K S := by
  by_cases hn' : n = 2
  · subst n
    apply exercise_2_5_sl2_simple
    intro he
    exact h ((ringChar.spec K 2).mp (by simpa using he))
  have hn3 : 3 ≤ n := by omega
  refine ⟨fun I => ?_,?_⟩
  · by_cases ht : I = ⊤
    · exact Or.inr ht
    left
    have e := proper_central hn3 I ht
    rwa [(exercise_2_3_sl n).1 h, le_bot_iff] at e
  · obtain ⟨i,j,e⟩ := distinct hn3
    intro ab
    have he := ab.trivial (E K e) (E K e.symm)
    rw [TauCeti.lie_single_single_eq_singleSubSingle e 1] at he
    exact TauCeti.singleSubSingle_ne_zero e one_ne_zero he

theorem radical_eq_center (hn : 3 ≤ n) :
    radical K S = center K S := by
  refine le_antisymm (proper_central hn _ ?_) (center_le_radical K S)
  intro ht
  obtain ⟨i,j,e⟩ := distinct hn
  obtain ⟨k,ki,kj⟩ := third hn i j
  have perfect : derivedSeries K S 1 = ⊤ := by
    apply all_units hn _ e
    rw [← chain ki.symm kj e,derivedSeries_def,derivedSeriesOfIdeal_succ,
      derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  obtain ⟨r,hr⟩ := (LieAlgebra.isSolvable_iff K _).mp (radicalIsSolvable K S)
  rw [LieIdeal.derivedSeries_eq_bot_iff,ht,← derivedSeries_def,
    LieIdeal.derivedSeries_eq_top r perfect] at hr
  have mem : E K e ∈ (⊥ : LieIdeal K S) := hr ▸ LieSubmodule.mem_top _
  rw [LieSubmodule.mem_bot] at mem
  have he := congrArg (fun X : S => X.val i j) mem
  simp [E] at he

theorem two_solvable (h : (2 : K) = 0) :
    LieAlgebra.IsSolvable (SpecialLinear.sl (Fin 2) K) := by
  have := exercise_3_3 h
  infer_instance

end HumphreysCh7.TypeA
