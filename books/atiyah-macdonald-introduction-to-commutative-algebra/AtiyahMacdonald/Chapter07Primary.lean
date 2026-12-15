module

public import AtiyahMacdonald.Chapter04
public import Mathlib.RingTheory.Noetherian.Nilpotent

public section

namespace AtiyahMacdonald.Chapter07

variable {A : Type*} [CommRing A]

/-- The displayed binary intersection criterion on p. 82. -/
@[expose] def IrreducibleIdeal (I : Ideal A) : Prop :=
  ∀ J K : Ideal A, I = J ⊓ K → I = J ∨ I = K

variable [IsNoetherianRing A]

/-- 7.11. The empty intersection represents the unit ideal. -/
theorem irreducibleDecomposition (I : Ideal A) :
    ∃ t : Finset (Ideal A), t.inf id = I ∧ ∀ J ∈ t, IrreducibleIdeal J := by
  obtain ⟨t, ht, h⟩ := exists_infIrred_decomposition I
  exact ⟨t, ht, fun _ hj _ _ he ↦ ((h hj).2 he.symm).imp Eq.symm Eq.symm⟩

/-- 7.12 fails at the unit ideal under the displayed definition, even over ℤ. -/
theorem unitIdealException :
    IrreducibleIdeal (⊤ : Ideal ℤ) ∧ ¬ (⊤ : Ideal ℤ).IsPrimary :=
  ⟨fun _ _ he ↦ Or.inl (top_unique (he.le.trans inf_le_left)).symm,
    fun h ↦ h.1 rfl⟩

/-- 7.12 for proper ideals, making the necessary restriction explicit. -/
theorem primaryOfIrreducible (I : Ideal A) (hI : I ≠ ⊤) (h : IrreducibleIdeal I) :
    I.IsPrimary :=
  InfIrred.isPrimary ⟨fun ht ↦ hI (isMax_iff_eq_top.mp ht),
    fun _ _ he ↦ (h _ _ he.symm).imp Eq.symm Eq.symm⟩

/-- 7.13. Use the minimal decomposition supplied by Chapter 4. -/
theorem primaryDecomposition (I : Ideal A) :
    ∃ t : Finset (Ideal A), I.IsMinimalPrimaryDecomposition t :=
  Chapter04.noetherianDecomposition I

/-- 7.14. We may take a positive exponent. -/
theorem radicalPower (I : Ideal A) : ∃ n : ℕ, 0 < n ∧ I.radical ^ n ≤ I := by
  obtain ⟨n, hn⟩ := I.exists_radical_pow_le_of_fg (IsNoetherian.noetherian _)
  exact ⟨n + 1, Nat.succ_pos _, (Ideal.pow_le_pow_right n.le_succ).trans hn⟩

variable (A) in
/-- 7.15. Nilpotence of the nilradical. -/
theorem nilradicalNilpotent : IsNilpotent (nilradical A) :=
  IsNoetherianRing.isNilpotent_nilradical A

/-- 7.16. The three tests for primary ideals at a maximal ideal. -/
theorem maximalPrimary (m q : Ideal A) (hm : m.IsMaximal) :
    ((q.IsPrimary ∧ q.radical = m) ↔ q.radical = m) ∧
    (q.radical = m ↔ ∃ n : ℕ, 0 < n ∧ m ^ n ≤ q ∧ q ≤ m) := by
  refine ⟨⟨And.right, fun h ↦ ⟨Chapter04.maximalRadical (h.symm ▸ hm), h⟩⟩, ?_⟩
  constructor
  · rintro rfl
    obtain ⟨n, hn, hp⟩ := radicalPower q
    exact ⟨n, hn, hp, Ideal.le_radical⟩
  · rintro ⟨n, hn, hp, hq⟩
    exact le_antisymm (hm.isPrime.radical_le_iff.mpr hq)
      ((Chapter04.maximalPower hm hn.ne').2.ge.trans (Ideal.radical_mono hp))

/-- 7.17. No radical is needed on the colon in the Noetherian case. -/
theorem primeColons (I : Ideal A) (_ : I ≠ ⊤) (p : Ideal A) :
    p ∈ I.associatedPrimes ↔ p.IsPrime ∧ ∃ x : A, p = I.colon {x} :=
  I.isAssociatedPrime_iff

end AtiyahMacdonald.Chapter07
