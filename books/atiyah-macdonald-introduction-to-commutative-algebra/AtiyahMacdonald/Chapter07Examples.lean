module

public import AtiyahMacdonald.Chapter07Primary
public import Mathlib.RingTheory.PowerSeries.CoeffMulMem
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.PrincipalIdealDomain

public section

namespace AtiyahMacdonald.Chapter07

open PowerSeries in
theorem exercise02 {A : Type*} [CommRing A] [IsNoetherianRing A] (f : PowerSeries A) :
    IsNilpotent f ↔ ∀ i, IsNilpotent (coeff i f) := by
  constructor
  · intro h i
    rw [nilpotent_iff_mem_prime]
    intro p hp
    have he := isNilpotent_iff_eq_zero.mp (h.map (PowerSeries.map (Ideal.Quotient.mk p)))
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, he, map_zero]
  · intro h
    have hm (n : ℕ) : ∀ i, coeff i (f ^ n) ∈ nilradical A ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, pow_succ]
        exact coeff_mul_mem_ideal_mul_ideal_of_coeff_mem_ideal' ih
          (fun i ↦ mem_nilradical.mpr (h i))
    obtain ⟨n, hn⟩ := nilradicalNilpotent A
    refine ⟨n, PowerSeries.ext fun i ↦ ?_⟩
    simpa [hn] using hm n i

/-- Only finitely many local chains require a stabilization bound once
a nonzero element has appeared in the chain. -/
theorem exercise09 (A : Type*) [CommRing A]
    (hl : ∀ (m : Ideal A) [m.IsMaximal], IsNoetherianRing (Localization.AtPrime m))
    (hf : ∀ x : A, x ≠ 0 → {m : Ideal A | m.IsMaximal ∧ x ∈ m}.Finite) :
    IsNoetherianRing A := by
  rw [isNoetherianRing_iff, ← monotone_stabilizes_iff_noetherian]
  intro f
  by_cases h : ∀ n, f n = ⊥
  · exact ⟨0, fun m _ ↦ (h 0).trans (h m).symm⟩
  obtain ⟨i, hi⟩ := not_forall.mp h
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
  let T := {m : Ideal A | m.IsMaximal ∧ x ∈ m}
  have stab (m : T) : letI := m.property.1
      ∃ n, ∀ j, n ≤ j → Ideal.map (algebraMap A (Localization.AtPrime m.val)) (f n) =
        Ideal.map (algebraMap A (Localization.AtPrime m.val)) (f j) := by
    let := m.property.1
    exact monotone_stabilizes_iff_noetherian.mpr (hl m.val)
      ⟨_, fun _ _ h ↦ Ideal.map_mono (f.monotone h)⟩
  choose n hn using stab
  have : Finite T := (hf x hx0).to_subtype
  obtain ⟨b, hb⟩ := (Set.finite_range n).bddAbove
  refine ⟨max i b, fun j hj ↦ Ideal.eq_of_localization_maximal fun m hm ↦ ?_⟩
  by_cases hxm : x ∈ m
  · let t : T := ⟨m, hm, hxm⟩
    have ht : n t ≤ max i b := (hb (Set.mem_range_self t)).trans (le_max_right _ _)
    exact (hn t _ ht).symm.trans (hn t _ (ht.trans hj))
  · have top (k : ℕ) (hk : i ≤ k) :
        Ideal.map (algebraMap A (Localization.AtPrime m)) (f k) = ⊤ :=
      IsLocalization.AtPrime.map_eq_top_of_not_le (Localization.AtPrime m) (p := m)
        (fun hle ↦ hxm (hle (f.monotone hk hx)))
    exact (top _ (le_max_left _ _)).trans (top _ ((le_max_left _ _).trans hj)).symm

/-- A product of fields. Every prime is minimal, yet the coordinate
ideals give a strictly increasing chain. -/
theorem exercise11 :
    (∀ (p : Ideal (ℕ → ℚ)) [p.IsPrime], IsNoetherianRing (Localization.AtPrime p)) ∧
    ¬ IsNoetherianRing (ℕ → ℚ) := by
  constructor
  · intro p hp
    have hmin : p ∈ minimalPrimes (ℕ → ℚ) := by
      refine ⟨⟨hp, bot_le⟩, fun q hq hle x hx ↦ ?_⟩
      have he : x * (1 - x * x⁻¹) = 0 := by
        funext i
        simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, Pi.inv_apply, Pi.zero_apply]
        by_cases h : x i = 0 <;> simp [h]
      refine (hq.1.mem_or_mem (he ▸ q.zero_mem : x * (1 - x * x⁻¹) ∈ q)).resolve_right ?_
      intro h
      exact hp.one_notMem (by simpa using p.add_mem (hle h) (p.mul_mem_right x⁻¹ hx))
    have : Ring.KrullDimLE 0 (Localization.AtPrime p) := .of_isLocalization p hmin _
    let := (Ring.KrullDimLE.isField_of_isReduced (R := Localization.AtPrime p)).toField
    infer_instance
  · intro h
    let I (n : ℕ) : Ideal (ℕ → ℚ) := ⨅ i ≥ n, RingHom.ker (Pi.evalRingHom (fun _ : ℕ ↦ ℚ) i)
    have mono : Monotone I := fun _ _ h ↦ iInf₂_mono' fun i hi ↦ ⟨i, h.trans hi, le_rfl⟩
    obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr h ⟨I, mono⟩
    let x : ℕ → ℚ := fun i ↦ if i = n then 1 else 0
    have hx : x ∈ I (n + 1) := by
      simp only [I, Submodule.mem_iInf, RingHom.mem_ker]
      exact fun i hi ↦ by simp [x, Nat.ne_of_gt hi]
    have e : I n = I (n + 1) := hn _ n.le_succ
    rw [← e] at hx
    simp only [I, Submodule.mem_iInf, RingHom.mem_ker] at hx
    exact one_ne_zero (by simpa [x] using hx n le_rfl : (1 : ℚ) = 0)

end AtiyahMacdonald.Chapter07
