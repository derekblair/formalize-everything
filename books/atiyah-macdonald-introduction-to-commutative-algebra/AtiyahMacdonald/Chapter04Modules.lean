module

public import AtiyahMacdonald.Chapter04Exercises

public section

namespace AtiyahMacdonald.Chapter04.Exercises

open Ideal Submodule
open scoped Pointwise

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  (N L : Submodule A M)

noncomputable abbrev moduleRad := (N.colon Set.univ).radical

/-- 20. The positive exponent convention gives the same ideal. -/
theorem exercise20 :
    (∀ a : A, a ∈ moduleRad N ↔ ∃ n : ℕ, 0 < n ∧ ∀ x : M, a ^ n • x ∈ N) ∧
    moduleRad N = (Module.annihilator A (M ⧸ N)).radical := by
  refine ⟨fun a ↦ ⟨?_, ?_⟩, by rw [Submodule.annihilator_quotient]⟩
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, Nat.succ_pos _, fun x ↦ by
      rw [pow_succ, mul_smul]; exact mem_colon.mp hn _ trivial⟩
  · rintro ⟨n, _, hn⟩
    exact ⟨n, mem_colon.mpr fun x _ ↦ hn x⟩

/-- 20(i–vi). Products act by the scalar ideal (N : M). Sums and
powers of scalar ideals live in A, where the radicals take values. -/
theorem exercise20laws :
    N.colon Set.univ ≤ moduleRad N ∧
    (moduleRad N).radical = moduleRad N ∧
    moduleRad (N.colon Set.univ • L) = moduleRad (N ⊓ L) ∧
    moduleRad (N ⊓ L) = moduleRad N ⊓ moduleRad L ∧
    (moduleRad N = ⊤ ↔ N = ⊤) ∧
    (N.colon Set.univ ⊔ L.colon Set.univ).radical =
      (moduleRad N ⊔ moduleRad L).radical ∧
    (moduleRad N ⊔ moduleRad L).radical ≤ moduleRad (N ⊔ L) ∧
    ((N.colon Set.univ).IsPrime → ∀ n : ℕ, 0 < n →
      (N.colon Set.univ ^ n).radical = N.colon Set.univ) := by
  have e : (N ⊓ L).colon Set.univ = N.colon Set.univ ⊓ L.colon Set.univ := by
    ext x
    simp [mem_colon]
  refine ⟨le_radical, radical_idem _, ?_, by unfold moduleRad; rw [e, radical_inf],
    by simp [moduleRad, colon_eq_top_iff_subset], radical_sup .., ?_, ?_⟩
  · apply le_antisymm
    · exact radical_mono (colon_mono (le_inf (Submodule.smul_le.mpr
        fun a ha x _ ↦ mem_colon.mp ha x trivial) Submodule.smul_le_right) le_rfl)
    · unfold moduleRad
      rw [e, radical_inf, ← radical_mul]
      apply radical_mono
      exact Ideal.mul_le.mpr fun a ha b hb ↦ mem_colon.mpr fun x _ ↦ by
        rw [mul_smul]
        exact smul_mem_smul ha (mem_colon.mp hb x trivial)
  · rw [← radical_sup]
    exact radical_mono (sup_le (colon_mono le_sup_left le_rfl) (colon_mono le_sup_right le_rfl))
  · exact fun hp n hn ↦ (radical_pow _ hn.ne').trans hp.radical

variable {N L}

/-- 21. The quotient formulation of the zero-divisor test, written on
nonzero kernel vectors of scalar multiplication. -/
theorem exercise21criterion :
    N.IsPrimary ↔ N ≠ ⊤ ∧ ∀ (a : A) (x : M ⧸ N), x ≠ 0 → a • x = 0 →
      ∃ n : ℕ, a ^ n • (⊤ : Submodule A (M ⧸ N)) = ⊥ :=
  isPrimary_iff_zero_divisor_quotient_imp_nilpotent_smul

theorem exercise21ideal (h : N.IsPrimary) :
    (N.colon Set.univ).IsPrimary ∧ (moduleRad N).IsPrime := by
  refine ⟨Ideal.isPrimary_iff.mpr ⟨by simpa using h.ne_top, ?_⟩, h.isPrime_radical_colon⟩
  intro a b hab
  refine or_iff_not_imp_right.mpr fun hb ↦ mem_colon.mpr fun x _ ↦ ?_
  exact (h.mem_or_mem (show b • a • x ∈ N by
    rw [← mul_smul, mul_comm]; exact mem_colon.mp hab x trivial)).resolve_right hb

theorem exercise21intersection {t : Finset (Submodule A M)} {P : Ideal A} (ht : t.Nonempty)
    (h : ∀ J ∈ t, J.IsPrimary ∧ moduleRad J = P) :
    (t.inf id).IsPrimary ∧ moduleRad (t.inf id) = P := by
  obtain ⟨J, hj⟩ := ht
  refine ⟨Submodule.isPrimary_finsetInf hj (fun K hk ↦ (h K hk).1)
    (fun K hk ↦ (h K hk).2.trans (h J hj).2.symm), ?_⟩
  unfold moduleRad
  rw [colon_finsetInf, ← radicalInfTopHom_apply, map_finset_inf]
  exact (Finset.inf_congr rfl (fun K hk ↦ (h K hk).2)).trans (Finset.inf_const ⟨J, hj⟩ P)

theorem exercise21colon (h : N.IsPrimary) (x : M) :
    (x ∈ N → N.colon {x} = ⊤) ∧
    (x ∉ N → (N.colon {x}).IsPrimary ∧ (N.colon {x}).radical = moduleRad N) ∧
    ∀ a ∉ moduleRad N, N.comap (LinearMap.lsmul A M a) = N := by
  refine ⟨fun hx ↦ colon_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr hx), ?_, ?_⟩
  · intro hx
    have e := h.radical_colon_singleton_of_notMem hx
    refine ⟨Ideal.isPrimary_iff.mpr ⟨by simp [colon_eq_top_iff_subset, hx], ?_⟩, e⟩
    intro a b hab
    rw [mem_colon_singleton, e]
    exact h.mem_or_mem (by rw [← mul_smul, mul_comm]; exact mem_colon_singleton.mp hab)
  · exact fun a ha ↦ le_antisymm (fun _ hx ↦ (h.mem_or_mem
      (show a • _ ∈ N from hx)).resolve_right ha) (fun _ hx ↦ N.smul_mem a hx)

end AtiyahMacdonald.Chapter04.Exercises
