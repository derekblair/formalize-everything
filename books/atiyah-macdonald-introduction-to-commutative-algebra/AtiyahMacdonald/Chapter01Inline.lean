module

public import AtiyahMacdonald.Chapter01

/-! # Exercises embedded in the text of Chapter 1 -/

public section

namespace AtiyahMacdonald.Chapter01.Inline

open Ideal

variable {R S : Type*} [CommRing R] [CommRing S] (I J K : Ideal R)

/-- Residuation expresses all the ideal quotient identities in terms of multiplication. -/
theorem leColon : K ≤ I.colon J ↔ K * J ≤ I := by
  rw [Ideal.mul_le]
  exact ⟨fun h x hx => Submodule.mem_colon.mp (h hx),
    fun h x hx => Submodule.mem_colon.mpr (h x hx)⟩

theorem colonMul : I.colon J * J ≤ I := (leColon ..).mp le_rfl

theorem colonAssoc : (I.colon J).colon K = I.colon ↑(J * K) := by
  apply eq_of_forall_le_iff
  intro L
  rw [leColon, leColon, leColon, mul_assoc, mul_comm K J]

theorem colonLaws {ι : Type*} (A : ι → Ideal R) :
    I ≤ I.colon J ∧ I.colon J * J ≤ I ∧
    (I.colon J).colon K = I.colon ↑(J * K) ∧ I.colon ↑(J * K) = (I.colon K).colon J ∧
    (⨅ i, A i).colon J = ⨅ i, (A i).colon J ∧
    I.colon ↑(⨆ i, A i) = ⨅ i, I.colon (A i) := by
  refine ⟨Ideal.le_colon, colonMul I J, colonAssoc I J K, ?_, Submodule.iInf_colon .., ?_⟩
  · rw [colonAssoc, mul_comm]
  · apply eq_of_forall_le_iff
    intro L
    simp only [leColon, Ideal.mul_iSup, iSup_le_iff, le_iInf_iff]

theorem radicalLaws :
    I ≤ I.radical ∧ I.radical.radical = I.radical ∧
    (I * J).radical = (I ⊓ J).radical ∧ (I ⊓ J).radical = I.radical ⊓ J.radical ∧
    (I.radical = ⊤ ↔ I = ⊤) ∧ (I ⊔ J).radical = (I.radical ⊔ J.radical).radical ∧
    (I.IsPrime → ∀ n : ℕ, 0 < n → (I ^ n).radical = I) := by
  refine ⟨le_radical, radical_idem _, ?_, radical_inf .., radical_eq_top, radical_sup .., ?_⟩
  · rw [radical_mul, radical_inf]
  · intro hp n hn
    rw [radical_pow _ hn.ne', hp.radical]

variable (f : R →+* S) (A B : Ideal S)

theorem comapColon : (A.colon (I.map f)).comap f = (A.comap f).colon I := by
  apply eq_of_forall_le_iff
  intro L
  rw [← map_le_iff_le_comap, leColon, ← Ideal.map_mul, map_le_iff_le_comap, leColon]

theorem mapLaws :
    (I ⊔ J).map f = I.map f ⊔ J.map f ∧ (I ⊓ J).map f ≤ I.map f ⊓ J.map f ∧
    (I * J).map f = I.map f * J.map f ∧
    (I.colon J).map f ≤ (I.map f).colon (J.map f) ∧
    I.radical.map f ≤ (I.map f).radical := by
  refine ⟨map_sup .., map_inf_le .., Ideal.map_mul .., ?_, map_radical_le ..⟩
  rw [leColon, ← Ideal.map_mul]
  exact map_mono (colonMul ..)

theorem comapLaws :
    A.comap f ⊔ B.comap f ≤ (A ⊔ B).comap f ∧ (A ⊓ B).comap f = A.comap f ⊓ B.comap f ∧
    A.comap f * B.comap f ≤ (A * B).comap f ∧
    (A.colon B).comap f ≤ (A.comap f).colon (B.comap f) ∧
    A.radical.comap f = (A.comap f).radical := by
  refine ⟨le_comap_sup .., comap_inf .., le_comap_mul .., ?_, comap_radical ..⟩
  rw [leColon]
  exact (le_comap_mul ..).trans (comap_mono (colonMul ..))

theorem closureLaws :
    (I.map f ⊔ J.map f) ∈ Set.range (Ideal.map f) ∧
    (I.map f * J.map f) ∈ Set.range (Ideal.map f) ∧
    (A.comap f ⊓ B.comap f) ∈ Set.range (Ideal.comap f) ∧
    (A.comap f).colon (B.comap f) ∈ Set.range (Ideal.comap f) ∧
    (A.comap f).radical ∈ Set.range (Ideal.comap f) :=
  ⟨⟨_, map_sup ..⟩, ⟨_, Ideal.map_mul ..⟩, ⟨_, comap_inf ..⟩,
    ⟨_, comapColon _ f A⟩, ⟨_, comap_radical ..⟩⟩

end AtiyahMacdonald.Chapter01.Inline
