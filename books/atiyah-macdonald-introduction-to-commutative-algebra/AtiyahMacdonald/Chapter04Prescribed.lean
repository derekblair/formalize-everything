module

public import AtiyahMacdonald.Chapter04Annihilators

public section

namespace AtiyahMacdonald.Chapter04.Exercises

open Ideal
open scoped Classical

variable {A : Type*} [CommRing A] {P Q : Ideal A}

theorem exercise19kernel [P.IsPrime] (hq : Q.IsPrimary) (e : Q.radical = P) :
    primeKernel P ≤ Q := by
  intro x hx
  obtain ⟨s, hs, he⟩ := (mem_primeKernel P).mp hx
  exact ((Ideal.isPrimary_iff.mp hq).2 (show x * s ∈ Q by rw [mul_comm, he]; exact Q.zero_mem)).resolve_right
    fun h ↦ hs (e ▸ h)

private theorem addComponent {t : Finset (Ideal A)}
    (ht : (t.inf id).IsMinimalPrimaryDecomposition t)
    (hq : Q.IsPrimary) (hn : ¬ t.inf id ≤ Q)
    (avoid : ∀ J ∈ t, ¬ Q.radical ≤ J.radical) :
    ((insert Q t).inf id).IsMinimalPrimaryDecomposition (insert Q t) := by
  have ne : Q ∉ t := fun h ↦ hn (Finset.inf_le h)
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro J hj
    rcases Finset.mem_insert.mp hj with rfl|h
    · exact hq
    · exact ht.primary h
  · intro J hj K hk hne
    rcases Finset.mem_insert.mp hj with rfl|hj1 <;> rcases Finset.mem_insert.mp hk with rfl|hk
    · exact (hne rfl).elim
    · simp only [Function.onFun, Submodule.colon_univ]
      exact fun e ↦ avoid K hk e.le
    · simp only [Function.onFun, Submodule.colon_univ]
      exact fun e ↦ avoid J hj1 e.ge
    · exact ht.distinct hj1 hk hne
  · intro J hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · simpa [ne] using hn
    have n : Q ≠ J := fun e ↦ ne (e.symm ▸ hj)
    rw [Finset.erase_insert_of_ne n, Finset.inf_insert, id_eq]
    intro le
    apply ht.minimal hj
    have hp := Ideal.isPrime_radical (ht.primary hj)
    have h : ¬ Q ≤ Ideal.radical J := fun h ↦ avoid J hj (hp.radical_le_iff.mpr h)
    obtain ⟨x, hx, nx⟩ := IsConcreteLE.not_le_iff_exists.mp h
    intro y hy
    exact ((Ideal.isPrimary_iff.mp (ht.primary hj)).2
      (le ⟨Q.mul_mem_left y hx, ((t.erase J).inf id).mul_mem_right x hy⟩)).resolve_right nx

/-- 19. Choose a maximal prime of the prescribed finite set last. -/
theorem exercise19
    (h : ∀ (P : Ideal A) [P.IsPrime],
      sInf {Q : Ideal A | Q.IsPrimary ∧ Q.radical = P} = primeKernel P)
    (s : Finset (Ideal A)) (hs : ∀ P ∈ s, P.IsPrime ∧ P ∉ _root_.minimalPrimes A) :
    ∃ I : Ideal A, I.associatedPrimes = (s : Set (Ideal A)) := by
  suffices ∃ t : Finset (Ideal A), (t.inf id).IsMinimalPrimaryDecomposition t ∧
      Ideal.radical '' (t : Set (Ideal A)) = ↑s by
    obtain ⟨t, ht, e⟩ := this
    exact ⟨_, (firstUniqueness ht).symm.trans e⟩
  induction s using Finset.strongInductionOn
  rename_i s ih
  by_cases he : s.Nonempty
  · obtain ⟨P, hP, maxP⟩ := s.finite_toSet.exists_maximal he
    have hp := (hs P hP).1
    obtain ⟨t, ht, et⟩ := ih (s.erase P) (Finset.erase_ssubset hP)
      (fun J hj ↦ hs J (Finset.mem_of_mem_erase hj))
    have old (J) (hj : J ∈ t) : J.radical ≠ P ∧ J.radical ∈ s := by
      apply Finset.mem_erase.mp
      exact (show J.radical ∈ (↑(s.erase P) : Set (Ideal A)) by
        rw [← et]; exact Set.mem_image_of_mem _ hj)
    have hn : ¬ t.inf id ≤ primeKernel P := by
      obtain ⟨R, hr, le⟩ := Ideal.exists_minimalPrimes_le (show (⊥ : Ideal A) ≤ P from bot_le)
      have := hr.1.1
      intro sub
      obtain ⟨J, hj, jle⟩ := this.inf_le'.mp
        (sub.trans ((exercise10iii P R le).trans (exercise10i R)))
      have jr := this.radical_le_iff.mpr jle
      have eq := le_antisymm jr (hr.2 ⟨Ideal.isPrime_radical (ht.primary hj), bot_le⟩ jr)
      exact (hs _ (old J hj).2).2 (eq.symm ▸ hr)
    rw [← h P, le_sInf_iff] at hn
    push Not at hn
    obtain ⟨Q, ⟨hq, eq⟩, nq⟩ := hn
    refine ⟨insert Q t, addComponent ht hq nq ?_, ?_⟩
    · intro J hj le
      rw [eq] at le
      exact (old J hj).1 (le_antisymm (maxP (old J hj).2 le) le)
    · rw [Finset.coe_insert, Set.image_insert_eq, eq, et, ← Finset.coe_insert,
        Finset.insert_erase hP]
  · rw [Finset.not_nonempty_iff_eq_empty.mp he]
    exact ⟨∅, ⟨rfl, by simp, by simp, by simp⟩, by simp⟩

end AtiyahMacdonald.Chapter04.Exercises
