module

public import AtiyahMacdonald.Chapter07Primary
public import AtiyahMacdonald.Chapter04Localization

public section

namespace AtiyahMacdonald.Chapter07

open Submodule

variable {A : Type*} [CommRing A]

@[expose] def SingleColon (I : Ideal A) : Prop :=
  ∀ S : Submonoid A, ∃ s : S, (I.map (algebraMap A (Localization S))).comap
    (algebraMap A (Localization S)) = I.colon {s.val}

@[expose] def StationaryColons (I : Ideal A) : Prop :=
  ∀ x : A, ∃ n : ℕ, ∀ m ≥ n, I.colon {x ^ n} = I.colon {x ^ m}

theorem exercise03Exception :
    IrreducibleIdeal (⊤ : Ideal ℤ) ∧ ¬ (⊤ : Ideal ℤ).IsPrimary ∧
      SingleColon (⊤ : Ideal ℤ) ∧ StationaryColons (⊤ : Ideal ℤ) := by
  refine ⟨unitIdealException.1, unitIdealException.2, fun S ↦ ⟨1, ?_⟩,
    fun x ↦ ⟨0, fun m _ ↦ ?_⟩⟩
  · rw [Ideal.map_top, Ideal.comap_top]
    ext
    simp
  · ext
    simp

private theorem singleColonOfPrimary {I : Ideal A} (h : I.IsPrimary) : SingleColon I := by
  intro S
  by_cases hd : Disjoint (S : Set A) (I.radical : Set A)
  · refine ⟨1, ?_⟩
    rw [(Chapter04.avoidsRadical S h hd).2.2]
    ext
    simp [mem_colon_singleton]
  · have he := Chapter04.meetsRadical S hd
    obtain ⟨s, hs⟩ := (Chapter03.saturation S I 0).2.mp he
    exact ⟨s, by rw [he, Ideal.comap_top, (Chapter04.primaryColon h s.val).1 hs]⟩

private theorem stationaryOfSingleColon {I : Ideal A} (h : SingleColon I) :
    StationaryColons I := by
  intro x
  obtain ⟨⟨_, n, rfl⟩, he⟩ := h (Submonoid.powers x)
  refine ⟨n, fun m hm ↦ le_antisymm ?_ ?_⟩
  · intro a ha
    rw [mem_colon_singleton, smul_eq_mul, ← Nat.add_sub_of_le hm, pow_add, ← mul_assoc]
    exact I.mul_mem_right _ (mem_colon_singleton.mp ha)
  · intro a ha
    exact he ▸ (Chapter03.saturation (Submonoid.powers x) I a).1.mpr
      ⟨⟨x ^ m, ⟨m, rfl⟩⟩, ha⟩

theorem exercise03 (I : Ideal A) (hi : IrreducibleIdeal I) (hp : I ≠ ⊤) :
    (I.IsPrimary ↔ SingleColon I) ∧ (SingleColon I ↔ StationaryColons I) := by
  have back (h : StationaryColons I) : I.IsPrimary := by
    refine Ideal.isPrimary_iff.mpr ⟨hp, fun {a b} hab ↦ ?_⟩
    obtain ⟨n, hn⟩ := h b
    have e : I = I.colon {b ^ n} ⊓ (I ⊔ Ideal.span {b ^ n}) := by
      refine le_antisymm (le_inf (fun r hr ↦ mem_colon_singleton.mpr
        (I.mul_mem_right _ hr)) le_sup_left) ?_
      rintro r ⟨hc, hs⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hs
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hv
      refine I.add_mem hu (mem_colon_singleton.mp ?_)
      rw [hn (n + n) le_add_self, mem_colon_singleton, smul_eq_mul, pow_add, ← mul_assoc]
      have H : (u + c * b ^ n) * b ^ n ∈ I := mem_colon_singleton.mp hc
      rw [add_mul] at H
      exact (I.add_mem_iff_right (I.mul_mem_right _ hu)).mp H
    rcases hi _ _ e with he | he
    · left
      have ham : a ∈ I.colon {b ^ (n + 1)} := by
        rw [mem_colon_singleton, smul_eq_mul, pow_succ', ← mul_assoc]
        exact I.mul_mem_right _ hab
      rwa [← hn _ n.le_succ, ← he] at ham
    · exact Or.inr ⟨n, he.ge (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))⟩
  exact ⟨⟨singleColonOfPrimary, back ∘ stationaryOfSingleColon⟩,
    ⟨stationaryOfSingleColon, singleColonOfPrimary ∘ back⟩⟩

end AtiyahMacdonald.Chapter07
