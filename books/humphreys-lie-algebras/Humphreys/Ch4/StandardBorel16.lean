/-
Copyright (c) 2026 Formalize Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Humphreys.Ch4.BorelSubalgebras16
import TauCeti.Algebra.Lie.Weights.Borel
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.Tactic

/-!
# Standard Borel subalgebras

The height filtration of the root spaces gives nilpotence of the positive
nilradical. This module identifies it with the derived algebra of the
standard Borel and with its set of ad-nilpotent elements. It proves the
maximal solvability assertion of Humphreys, Lemma 16.3C.
-/

open scoped BigOperators
open LieAlgebra LieSubalgebra LieModule Module Submodule

noncomputable section

namespace HumphreysCh4
variable {F : Type*} [Field F] [CharZero F]

/-! ### Nilpotence from a positive height function -/

/-- If `S` is a special closed set of roots of a semisimple Lie algebra
`L` relative to a CSA `H`, and `hgt : Weight F H L → ℚ` is additive on weights with
`hgt α > 0` for every `α ∈ S`, then `N = rootSpaceSubalgebra H S hS` acts nilpotently on `L`
(hence every `x ∈ N` is `ad_L`-nilpotent and `N` is nilpotent). -/
lemma isNilpotent_rootSpaceSubalgebra_of_pos_weight
    {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    [LieAlgebra.IsKilling F L]
    (H : LieSubalgebra F L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L]
    (S : Set H.root) (hS : TauCeti.IsSpecialClosedRootSet H S)
    (hgt : Weight F H L → ℚ)
    (hadd : ∀ (χ₁ χ₂ χ₃ : Weight F H L),
      (χ₃ : H → F) = (χ₁ : H → F) + (χ₂ : H → F) → hgt χ₃ = hgt χ₁ + hgt χ₂)
    (hpos : ∀ α ∈ S, 0 < hgt α.1) :
    LieModule.IsNilpotent (TauCeti.rootSpaceSubalgebra H S hS) L ∧
    LieRing.IsNilpotent (TauCeti.rootSpaceSubalgebra H S hS) := by
  classical
  let N := TauCeti.rootSpaceSubalgebra H S hS
  have hmod : LieModule.IsNilpotent N L := by
    by_cases hSempty : S = ∅
    · rw [LieModule.isNilpotent_iff F N L]
      refine ⟨1, ?_⟩
      rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero, _root_.eq_bot_iff]
      rw [LieSubmodule.lie_le_iff]
      intro x _ y _
      have hx0 : (x : L) = 0 := by
        have hx := x.2
        rw [TauCeti.mem_rootSpaceSubalgebra, TauCeti.rootSpaceSpan_eq_iSup, hSempty] at hx
        simpa using hx
      change ⁅(x : L), y⁆ ∈ (⊥ : LieSubmodule F N L)
      rw [hx0, zero_lie]; exact zero_mem _
    · obtain ⟨α₀, hα₀⟩ := Set.nonempty_iff_ne_empty.mpr hSempty
      let Sfin : Finset H.root := Finset.univ.filter (· ∈ S)
      have hSfin_ne : Sfin.Nonempty := ⟨α₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα₀⟩⟩
      let δ : ℚ := Sfin.inf' hSfin_ne (fun α => hgt α.1)
      have hδ_pos : 0 < δ := by
        rw [Finset.lt_inf'_iff]
        intro α hα
        exact hpos α (Finset.mem_filter.mp hα).2
      have hδ_le : ∀ α ∈ S, δ ≤ hgt α.1 := fun α hα =>
        Finset.inf'_le (fun β : H.root => hgt β.1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩)
      have hW_ne : (Finset.univ : Finset (Weight F H L)).Nonempty :=
        ⟨α₀.1, Finset.mem_univ _⟩
      let m : ℚ := Finset.univ.inf' hW_ne hgt
      let M : ℚ := Finset.univ.sup' hW_ne hgt
      have hm_le : ∀ χ : Weight F H L, m ≤ hgt χ := fun χ =>
        Finset.inf'_le hgt (Finset.mem_univ χ)
      have hle_M : ∀ χ : Weight F H L, hgt χ ≤ M := fun χ =>
        Finset.le_sup' hgt (Finset.mem_univ χ)
      -- Filtration `filt k := ⨆ (χ : Weight F H L) (_ : m + k * δ ≤ hgt χ), genWeightSpace L χ`
      let filt : ℕ → Submodule F L := fun k =>
        ⨆ (χ : Weight F H L) (_ : m + (k : ℚ) * δ ≤ hgt χ), (genWeightSpace L (χ : H → F)).toSubmodule
      have hfilt0 : filt 0 = ⊤ := by
        refine le_antisymm le_top ?_
        have htop : (⨆ χ : Weight F H L, (genWeightSpace L (χ : H → F)).toSubmodule) = ⊤ := by
          rw [← LieSubmodule.iSup_toSubmodule, LieModule.iSup_genWeightSpace_eq_top' F H L]; rfl
        rw [← htop]
        refine iSup_le fun χ => ?_
        have h0 : m + ((0 : ℕ) : ℚ) * δ ≤ hgt χ := by simpa using hm_le χ
        exact le_iSup₂ (f := fun (χ : Weight F H L) (_ : m + ((0 : ℕ) : ℚ) * δ ≤ hgt χ) =>
          (genWeightSpace L (χ : H → F)).toSubmodule) χ h0
      have hstep : ∀ k (x : N) (y : L), y ∈ filt k → ⁅(x : L), y⁆ ∈ filt (k + 1) := by
        intro k x y hy
        have hx : (x : L) ∈ ⨆ α : S, (rootSpace H ((α : H.root) : H → F)).toSubmodule := by
          have := (TauCeti.mem_rootSpaceSubalgebra hS x.1).mp x.2
          rw [TauCeti.rootSpaceSpan_eq_iSup, ← LieSubmodule.mem_toSubmodule,
            LieSubmodule.iSup_toSubmodule] at this
          exact this
        refine Submodule.iSup_induction (p := fun α : S => (rootSpace H ((α : H.root) : H → F)).toSubmodule)
          (motive := fun u => ⁅u, y⁆ ∈ filt (k + 1)) (x := x.1) hx
          (fun α u hu => ?_) (by simp)
          (fun u₁ u₂ h1 h2 => by rw [add_lie]; exact add_mem h1 h2)
        refine Submodule.iSup_induction
          (p := fun χ : Weight F H L => ⨆ (_ : m + (k : ℚ) * δ ≤ hgt χ), (genWeightSpace L (χ : H → F)).toSubmodule)
          (motive := fun v => ⁅u, v⁆ ∈ filt (k + 1)) (x := y) hy
          (fun χ v hv => ?_) (by simp)
          (fun v₁ v₂ h1 h2 => by rw [lie_add]; exact add_mem h1 h2)
        refine Submodule.iSup_induction
          (p := fun (_ : m + (k : ℚ) * δ ≤ hgt χ) => (genWeightSpace L (χ : H → F)).toSubmodule)
          (motive := fun v => ⁅u, v⁆ ∈ filt (k + 1)) (x := v) hv
          (fun hχ v' hv' => ?_) (by simp)
          (fun v₁ v₂ h1 h2 => by rw [lie_add]; exact add_mem h1 h2)
        have hbr := LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace hu hv'
        by_cases hbot : genWeightSpace L (((α : H.root) : H → F) + (χ : H → F)) = ⊥
        · rw [hbot] at hbr
          have h0 : ⁅u, v'⁆ = 0 := hbr
          rw [h0]; exact zero_mem _
        · let ψ : Weight F H L := ⟨((α : H.root) : H → F) + (χ : H → F), hbot⟩
          have hψ_gt : m + ((k + 1 : ℕ) : ℚ) * δ ≤ hgt ψ := by
            have h1 := hadd α.1.1 χ ψ rfl
            have h2 := hδ_le α.1 α.2
            push_cast
            linarith
          exact le_iSup₂ (f := fun (w : Weight F H L) (_ : m + ((k + 1 : ℕ) : ℚ) * δ ≤ hgt w) =>
            (genWeightSpace L (w : H → F)).toSubmodule) ψ hψ_gt hbr
      have hle_filt : ∀ k, (LieModule.lowerCentralSeries F N L k).toSubmodule ≤ filt k := by
        intro k
        induction k with
        | zero => rw [LieModule.lowerCentralSeries_zero, hfilt0]; exact le_top
        | succ k ihk =>
          rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span']
          intro v hv
          induction hv using Submodule.span_induction with
          | zero => exact zero_mem _
          | add _ _ _ _ ha hb => exact add_mem ha hb
          | smul c _ _ ha => exact Submodule.smul_mem _ c ha
          | mem z hz =>
          obtain ⟨x, -, y, hy, rfl⟩ := hz
          exact hstep k x y (ihk hy)
      obtain ⟨K, hK⟩ := exists_nat_gt ((M - m) / δ)
      have hfiltK : filt K = ⊥ := by
        rw [_root_.eq_bot_iff]
        refine iSup₂_le fun χ hχ => ?_
        exfalso
        have h1 : M - m < (K : ℚ) * δ := (div_lt_iff₀ hδ_pos).mp hK
        have h2 := hle_M χ
        linarith
      rw [LieModule.isNilpotent_iff F N L]
      refine ⟨K, ?_⟩
      rw [_root_.eq_bot_iff]
      intro v hv
      have := hle_filt K hv
      rw [hfiltK, Submodule.mem_bot] at this
      exact this
  refine ⟨hmod, ?_⟩
  -- Deduce `LieRing.IsNilpotent N` from `LieModule.IsNilpotent N L`.
  have hfg : ∀ (x m : N), ⁅(LieHom.id : N →ₗ⁅F⁆ N) x, N.incl.toLinearMap m⁆ =
      N.incl.toLinearMap ⁅x, m⁆ := fun _ _ => rfl
  have hinj : Function.Injective N.incl.toLinearMap := Subtype.val_injective
  exact hinj.lieModuleIsNilpotent hfg

section WeightHeight

variable {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [LieAlgebra.IsKilling F L]
variable {H : LieSubalgebra F L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L]
variable (b : (IsKilling.rootSystem H).Base)

private def weightHeight (χ : Weight F H L) : ℤ := by
  classical
  exact if h : χ.IsNonZero then b.height ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩ else 0

private lemma weightHeight_root (α : H.root) : weightHeight b α.1 = b.height α := by
  simp only [weightHeight, dite_eq_left (H.isNonZero_coe_root α)]

private lemma weightHeight_add (χ₁ χ₂ χ₃ : Weight F H L)
    (hsum : (χ₃ : H → F) = (χ₁ : H → F) + (χ₂ : H → F)) :
    weightHeight b χ₃ = weightHeight b χ₁ + weightHeight b χ₂ := by
  classical
  by_cases h1 : χ₁.IsNonZero
  · by_cases h2 : χ₂.IsNonZero
    · by_cases h3 : χ₃.IsNonZero
      · simp only [weightHeight, dite_eq_left h1, dite_eq_left h2, dite_eq_left h3]
        have hreq : (IsKilling.rootSystem H).root ⟨χ₃, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩⟩ =
            (IsKilling.rootSystem H).root ⟨χ₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩ +
            (IsKilling.rootSystem H).root ⟨χ₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩ := by
          ext h; exact congrFun hsum h
        exact b.height_add hreq
      · simp only [weightHeight, dite_eq_left h1, dite_eq_left h2, dite_eq_right h3]
        have h3z : (χ₃ : H → F) = 0 := not_not.mp h3
        let r₁ : H.root := ⟨χ₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
        let r₂ : H.root := ⟨χ₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
        have hr₂ : r₂ = -r₁ := Subtype.ext (by
          rw [IsKilling.val_neg_root]
          exact LieModule.Weight.ext fun h =>
            eq_neg_of_add_eq_zero_right ((congrFun hsum h).symm.trans (congrFun h3z h)))
        have hneg : b.height (-r₁) = -b.height r₁ := by
          rw [← IsKilling.rootSystem_reflectionPerm_self_eq_neg r₁]
          exact b.height_reflectionPerm_self r₁
        change 0 = b.height r₁ + b.height r₂
        rw [hr₂, hneg, add_neg_cancel]
    · have h2z : (χ₂ : H → F) = 0 := not_not.mp h2
      have h31 : χ₃ = χ₁ := LieModule.Weight.ext fun h => by
        simpa [h2z] using congrFun hsum h
      subst h31; simp [weightHeight, h2]
  · have h1z : (χ₁ : H → F) = 0 := not_not.mp h1
    have h32 : χ₃ = χ₂ := LieModule.Weight.ext fun h => by
      simpa [h1z] using congrFun hsum h
    subst h32; simp [weightHeight, h1]

end WeightHeight

/-- The positive nilradical `N(Δ)` acts nilpotently on `L` and is a nilpotent Lie algebra. -/
theorem isNilpotent_positiveNilradical {L : Type*} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] [LieAlgebra.IsKilling F L]
    (H : LieSubalgebra F L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L]
    (b : (IsKilling.rootSystem H).Base) :
    LieModule.IsNilpotent (TauCeti.positiveNilradical H b) L ∧
    LieRing.IsNilpotent (TauCeti.positiveNilradical H b) := by
  apply isNilpotent_rootSpaceSubalgebra_of_pos_weight H
    (TauCeti.posRoots (IsKilling.rootSystem H) b) (TauCeti.isSpecialClosedRootSet_posRoots b)
    (fun χ => (weightHeight b χ : ℚ))
  · intro χ₁ χ₂ χ₃ hsum
    exact_mod_cast weightHeight_add b χ₁ χ₂ χ₃ hsum
  · intro α hα
    rw [weightHeight_root]
    exact_mod_cast lt_of_lt_of_le Int.zero_lt_one (TauCeti.one_le_height_of_mem_posRoots _ b hα)

/-- In a standard Borel `B = B(Δ)`, the derived algebra `[B, B]` equals `N(Δ)`
(Humphreys §16.3, p. 84). -/
theorem derivedSeries_borelSubalgebra_eq_positiveNilradical {L : Type*} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] [LieAlgebra.IsKilling F L]
    (H : LieSubalgebra F L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L]
    (b : (IsKilling.rootSystem H).Base) :
    (LieAlgebra.derivedSeries F (TauCeti.borelSubalgebra H b) 1).toSubmodule.map
        (TauCeti.borelSubalgebra H b).incl.toLinearMap =
      (TauCeti.positiveNilradical H b).toSubmodule := by
  let B := TauCeti.borelSubalgebra H b
  let N := TauCeti.positiveNilradical H b
  refine le_antisymm ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩
    change u ∈ LieAlgebra.derivedSeries F B 1 at hu
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu
    change (u : L) ∈ N
    induction hu using Submodule.span_induction with
    | zero => exact N.zero_mem
    | add _ _ _ _ ha hb => exact N.add_mem ha hb
    | smul c _ _ ha => exact N.smul_mem c ha
    | mem _ hz =>
      obtain ⟨x, -, y, -, rfl⟩ := hz
      exact TauCeti.lie_mem_positiveNilradical_of_mem_borelSubalgebra_of_mem_borelSubalgebra H b x.2 y.2
  · intro x hx
    change x ∈ TauCeti.positiveNilradical H b at hx
    rw [TauCeti.mem_positiveNilradical,
      TauCeti.rootSpaceSpan_eq_iSup, ← LieSubmodule.mem_toSubmodule,
      LieSubmodule.iSup_toSubmodule] at hx
    refine Submodule.iSup_induction
      (p := fun α : TauCeti.posRoots (IsKilling.rootSystem H) b =>
        (rootSpace H ((α : H.root) : H → F)).toSubmodule)
      (motive := fun u => u ∈ (LieAlgebra.derivedSeries F B 1).toSubmodule.map B.incl.toLinearMap)
      hx (fun α u hu => ?_) (zero_mem _) (fun _ _ h1 h2 => add_mem h1 h2)
    have hα_nz : (α.1 : Weight F H L).IsNonZero := H.isNonZero_coe_root α.1
    obtain ⟨h, hh⟩ : ∃ h : H, (α.1 : Weight F H L) h ≠ 0 := by
      by_contra h0; push Not at h0
      exact hα_nz (funext h0)
    have hlie : ⁅(h : L), u⁆ = (α.1 : Weight F H L) h • u :=
      IsKilling.lie_eq_smul_of_mem_rootSpace hu h
    have huB : u ∈ B := TauCeti.positiveNilradical_le_borelSubalgebra H b
      (TauCeti.mem_positiveNilradical_of_mem_rootSpace H b α.2 hu)
    have hhB : (h : L) ∈ B := TauCeti.le_borelSubalgebra H b h.2
    refine ⟨((α.1 : Weight F H L) h)⁻¹ • ⁅(⟨h.1, hhB⟩ : B), (⟨u, huB⟩ : B)⁆, ?_, ?_⟩
    · refine Submodule.smul_mem _ _ ?_
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
      exact LieSubmodule.lie_mem_lie (by trivial) (by trivial)
    · change ((α.1 : Weight F H L) h)⁻¹ • ⁅(h : L), u⁆ = u
      rw [hlie, smul_smul, inv_mul_cancel₀ hh, one_smul]

/-- For a standard Borel `B = H + N(Δ)`, an element `x ∈ B` is `ad_L`-nilpotent if and only if
`x ∈ N(Δ)` (Humphreys §16.4, p. 85). -/
theorem isNilpotent_ad_iff_mem_positiveNilradical {L : Type*} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] [LieAlgebra.IsKilling F L]
    (H : LieSubalgebra F L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L]
    (b : (IsKilling.rootSystem H).Base) {x : L} (hxB : x ∈ TauCeti.borelSubalgebra H b) :
    IsNilpotent (ad F L x) ↔ x ∈ TauCeti.positiveNilradical H b := by
  classical
  constructor
  · intro hnil
    rw [← LieSubalgebra.mem_toSubmodule, TauCeti.borelSubalgebra_toSubmodule, Submodule.mem_sup] at hxB
    rcases hxB with ⟨h, hh, n, hn, rfl⟩
    suffices hh0 : h = 0 by simpa [hh0] using hn
    -- Filter `L` by root height `F_k := ⨆_{hgt(χ) ≥ k} L_χ`; on `F_k / F_{k+1}`, `ad n = 0`, so `ad h` is nilpotent.
    let hgt := weightHeight b
    let filt : ℤ → Submodule F L := fun k =>
      ⨆ (χ : Weight F H L) (_ : k ≤ hgt χ), (genWeightSpace L (χ : H → F)).toSubmodule
    have hn_raise : ∀ (k : ℤ) (v : L), v ∈ filt k → ⁅n, v⁆ ∈ filt (k + 1) := by
      intro k v hv
      have hn' : n ∈ ⨆ α : TauCeti.posRoots (IsKilling.rootSystem H) b,
          (rootSpace H ((α : H.root) : H → F)).toSubmodule := by
        have := (TauCeti.mem_positiveNilradical H b n).mp hn
        rw [TauCeti.rootSpaceSpan_eq_iSup, ← LieSubmodule.mem_toSubmodule,
          LieSubmodule.iSup_toSubmodule] at this
        exact this
      refine Submodule.iSup_induction
        (p := fun α : TauCeti.posRoots (IsKilling.rootSystem H) b =>
          (rootSpace H ((α : H.root) : H → F)).toSubmodule)
        (motive := fun u => ⁅u, v⁆ ∈ filt (k + 1)) hn'
        (fun α u hu => ?_) (by simp) (fun _ _ h1 h2 => by rw [add_lie]; exact add_mem h1 h2)
      refine Submodule.iSup_induction
        (p := fun χ : Weight F H L => ⨆ (_ : k ≤ hgt χ), (genWeightSpace L (χ : H → F)).toSubmodule)
        (motive := fun w => ⁅u, w⁆ ∈ filt (k + 1)) hv
        (fun χ w hw => ?_) (by simp) (fun _ _ h1 h2 => by rw [lie_add]; exact add_mem h1 h2)
      refine Submodule.iSup_induction
        (p := fun (_ : k ≤ hgt χ) => (genWeightSpace L (χ : H → F)).toSubmodule)
        (motive := fun w => ⁅u, w⁆ ∈ filt (k + 1)) hw
        (fun hχ w' hw' => ?_) (by simp) (fun _ _ h1 h2 => by rw [lie_add]; exact add_mem h1 h2)
      have hbr := LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace hu hw'
      by_cases hbot : genWeightSpace L (((α : H.root) : H → F) + (χ : H → F)) = ⊥
      · rw [hbot] at hbr; have : ⁅u, w'⁆ = 0 := hbr; rw [this]; exact zero_mem _
      · let ψ : Weight F H L := ⟨((α : H.root) : H → F) + (χ : H → F), hbot⟩
        have h1 : 1 ≤ b.height α.1 := TauCeti.one_le_height_of_mem_posRoots _ b α.2
        have hψ : k + 1 ≤ hgt ψ := by
          have heq := weightHeight_add b α.1.1 χ ψ rfl
          rw [weightHeight_root] at heq
          change k ≤ weightHeight b χ at hχ
          change k + 1 ≤ weightHeight b ψ
          omega
        exact le_iSup₂ (f := fun (w : Weight F H L) (_ : k + 1 ≤ hgt w) =>
          (genWeightSpace L (w : H → F)).toSubmodule) ψ hψ hbr
    -- Show `α(h) = 0` for every root `α : H.root`.
    have hα0 : ∀ α : H.root, (α : Weight F H L) ⟨h, hh⟩ = 0 := by
      intro α
      let k := b.height α
      obtain ⟨v, hv_mem, hv_ne0⟩ := Weight.exists_ne_zero (R := F) (L := H) (M := L) α.1
      have hvk : v ∈ filt k := by
        have hnz := H.isNonZero_coe_root α
        have hk : k ≤ hgt α.1 := by simp [hgt, weightHeight_root, k]
        exact le_iSup₂ (f := fun (w : Weight F H L) (_ : k ≤ hgt w) =>
          (genWeightSpace L (w : H → F)).toSubmodule) α.1 hk hv_mem
      have hpow_mod : ∀ m : ℕ, ((ad F L (h + n)) ^ m) v - ((α : Weight F H L) ⟨h, hh⟩) ^ m • v ∈
          filt (k + 1) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ', pow_succ', mul_apply_eq_comp]
          have h1 : ⁅h + n, ((ad F L (h + n)) ^ m) v⁆ - ((α : Weight F H L) ⟨h, hh⟩ *
              ((α : Weight F H L) ⟨h, hh⟩) ^ m) • v =
            ⁅h, ((ad F L (h + n)) ^ m) v - ((α : Weight F H L) ⟨h, hh⟩) ^ m • v⁆ +
            ⁅n, ((ad F L (h + n)) ^ m) v⁆ := by
            have hhv : ⁅h, v⁆ = (α : Weight F H L) ⟨h, hh⟩ • v :=
              IsKilling.lie_eq_smul_of_mem_rootSpace hv_mem ⟨h, hh⟩
            rw [add_lie, lie_sub, lie_smul, hhv, smul_smul, mul_comm ((α : Weight F H L) ⟨h, hh⟩)]
            abel
          simp only [ad_apply]
          rw [h1]
          refine add_mem ?_ ?_
          · -- `ad h` preserves `filt (k + 1)`!
            have hst : ∀ w ∈ filt (k + 1), ⁅h, w⁆ ∈ filt (k + 1) := by
              intro w hw
              refine Submodule.iSup_induction
                (p := fun χ : Weight F H L => ⨆ (_ : k + 1 ≤ hgt χ), (genWeightSpace L (χ : H → F)).toSubmodule)
                (motive := fun w => ⁅h, w⁆ ∈ filt (k + 1)) hw
                (fun χ u hu => ?_) (by simp) (fun _ _ ha hb => by rw [lie_add]; exact add_mem ha hb)
              refine Submodule.iSup_induction
                (p := fun (_ : k + 1 ≤ hgt χ) => (genWeightSpace L (χ : H → F)).toSubmodule)
                (motive := fun w => ⁅h, w⁆ ∈ filt (k + 1)) hu
                (fun hχ u' hu' => ?_) (by simp) (fun _ _ ha hb => by rw [lie_add]; exact add_mem ha hb)
              exact le_iSup₂ (f := fun (w : Weight F H L) (_ : k + 1 ≤ hgt w) =>
                (genWeightSpace L (w : H → F)).toSubmodule) χ hχ
                (LieSubmodule.lie_mem (genWeightSpace L (χ : H → F)) (x := (⟨h, hh⟩ : H)) hu')
            exact hst _ ihm
          · -- `((ad (h + n)) ^ m) v ∈ filt k`, hence `⁅n, _⁆ ∈ filt (k + 1)`!
            have hfk_le : filt (k + 1) ≤ filt k :=
              iSup₂_le fun χ hχ => le_iSup₂ (f := fun (w : Weight F H L) (_ : k ≤ hgt w) =>
                (genWeightSpace L (w : H → F)).toSubmodule) χ (by omega)
            have hvm : ((ad F L (h + n)) ^ m) v ∈ filt k := by
              have hadd := add_mem (hfk_le ihm) ((filt k).smul_mem (((α : Weight F H L) ⟨h, hh⟩) ^ m) hvk)
              simpa using hadd
            exact hn_raise k _ hvm
      rcases hnil with ⟨N, hN⟩
      have hmem := hpow_mod N
      rw [hN, LinearMap.zero_apply, zero_sub] at hmem
      have hmem' : ((α : Weight F H L) ⟨h, hh⟩) ^ N • v ∈ filt (k + 1) := by
        simpa using neg_mem hmem
      -- `v ∈ genWeightSpace L α` is disjoint from `filt (k + 1)` (since `hgt α = k < k + 1`).
      have hdisj : Disjoint (genWeightSpace L ((α : Weight F H L) : H → F)).toSubmodule (filt (k + 1)) := by
        have hnot : ((α : Weight F H L) : H → F) ∉
            {f : H → F | ∃ (χ : Weight F H L), k + 1 ≤ hgt χ ∧ (χ : H → F) = f} := by
          rintro ⟨χ, hχ, heq⟩
          have hχα : χ = α.1 := LieModule.Weight.ext fun z => congrFun heq z
          have hnz := H.isNonZero_coe_root α
          have : hgt χ = k := by rw [hχα]; simp [hgt, weightHeight_root, k]
          omega
        have hd := ((LieModule.iSupIndep_genWeightSpace F H L).disjoint_biSup hnot)
        rw [← LieSubmodule.disjoint_toSubmodule] at hd
        refine hd.mono_right ?_
        simp only [LieSubmodule.iSup_toSubmodule]
        refine iSup₂_le fun χ hχ => ?_
        exact le_iSup₂ (f := fun (f : H → F) (_ : f ∈ {f : H → F | ∃ (w : Weight F H L), k + 1 ≤ hgt w ∧ (w : H → F) = f}) =>
          (genWeightSpace L f).toSubmodule) (χ : H → F) ⟨χ, hχ, rfl⟩
      have hv0 : ((α : Weight F H L) ⟨h, hh⟩) ^ N • v = 0 := by
        have hboth : ((α : Weight F H L) ⟨h, hh⟩) ^ N • v ∈
            (genWeightSpace L ((α : Weight F H L) : H → F)).toSubmodule ⊓ filt (k + 1) :=
          ⟨Submodule.smul_mem _ _ hv_mem, hmem'⟩
        rwa [hdisj.eq_bot, Submodule.mem_bot] at hboth
      exact eq_zero_of_pow_eq_zero ((smul_eq_zero.mp hv0).resolve_right hv_ne0)
    -- `α(h) = 0` for all roots `α` implies `h ∈ Z(L) = 0`.
    have hZ : h ∈ LieAlgebra.center F L := by
      change ∀ z : L, ⁅z, h⁆ = 0
      intro z
      have htop : (⨆ χ : Weight F H L, (genWeightSpace L (χ : H → F)).toSubmodule) = ⊤ := by
        rw [← LieSubmodule.iSup_toSubmodule, LieModule.iSup_genWeightSpace_eq_top' F H L]; rfl
      have hz : z ∈ ⨆ χ : Weight F H L, (genWeightSpace L (χ : H → F)).toSubmodule := by
        rw [htop]; trivial
      refine Submodule.iSup_induction (p := fun χ : Weight F H L => (genWeightSpace L (χ : H → F)).toSubmodule)
        (motive := fun u => ⁅u, h⁆ = 0) hz (fun χ u hu => ?_) (zero_lie h)
        (fun _ _ h1 h2 => by rw [add_lie, h1, h2, add_zero])
      rw [← lie_skew, neg_eq_zero]
      by_cases hχ0 : χ.IsNonZero
      · let α : H.root := ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ0⟩⟩
        change ⁅(⟨h, hh⟩ : H), u⁆ = 0
        rw [IsKilling.lie_eq_smul_of_mem_rootSpace hu ⟨h, hh⟩]
        change (α : Weight F H L) ⟨h, hh⟩ • u = 0
        rw [hα0 α, zero_smul]
      · have hχz : (χ : H → F) = 0 := not_not.mp hχ0
        have huH : u ∈ H := by
          have : u ∈ rootSpace H (0 : H → F) := hχz ▸ hu
          rwa [LieAlgebra.rootSpace_zero_eq F L H] at this
        exact LieSubalgebra.lie_eq_zero_of_mem hh huH
    have hZ0 := LieAlgebra.center_eq_bot F L
    rwa [hZ0, LieSubmodule.mem_bot] at hZ
  · intro hxN
    have hmod := (isNilpotent_positiveNilradical H b).1
    exact (LieModule.isNilpotent_iff_forall' (R := F)).mp hmod ⟨x, hxN⟩

/-- A Lie subalgebra containing both root vectors of an `sl₂` triple is not solvable. -/
theorem not_isSolvable_of_isSl2Triple_mem {L : Type*} [LieRing L] [LieAlgebra F L]
    (K : LieSubalgebra F L) {h e f : L} (t : IsSl2Triple h e f) (heK : e ∈ K) (hfK : f ∈ K) :
    ¬ LieAlgebra.IsSolvable K := by
  intro hKsol
  have hhK : h ∈ K := t.lie_e_f ▸ K.lie_mem heK hfK
  let tK : IsSl2Triple (⟨h, hhK⟩ : K) ⟨e, heK⟩ ⟨f, hfK⟩ :=
    { h_ne_zero := fun h0 => t.h_ne_zero (congrArg Subtype.val h0)
      lie_e_f := Subtype.ext t.lie_e_f
      lie_h_e_nsmul := Subtype.ext t.lie_h_e_nsmul
      lie_h_f_nsmul := Subtype.ext t.lie_h_f_nsmul }
  -- The three triple generators belong to every term of the derived series of K.
  have hmem (k : ℕ) :
      (⟨h, hhK⟩ : K) ∈ LieAlgebra.derivedSeries F K k ∧
      (⟨e, heK⟩ : K) ∈ LieAlgebra.derivedSeries F K k ∧
      (⟨f, hfK⟩ : K) ∈ LieAlgebra.derivedSeries F K k := by
    induction k with
    | zero => exact ⟨trivial, trivial, trivial⟩
    | succ k ih =>
      obtain ⟨hh', he', hf'⟩ := ih
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
      exact ⟨tK.lie_e_f ▸ LieSubmodule.lie_mem_lie he' hf', by
        have hbr := LieSubmodule.lie_mem_lie hh' he'
        rw [tK.lie_h_e_smul F] at hbr
        simpa [smul_smul] using SMulMemClass.smul_mem (2 : F)⁻¹ hbr, by
        have hbr := LieSubmodule.lie_mem_lie hh' hf'
        rw [tK.lie_lie_smul_f F, neg_mem_iff] at hbr
        simpa [smul_smul] using SMulMemClass.smul_mem (2 : F)⁻¹ hbr⟩
  obtain ⟨k, hk⟩ := hKsol.solvable F
  exact tK.h_ne_zero (by simpa [hk] using (hmem k).1)

/-- The standard subalgebra of a positive system is maximal solvable (Lemma 16.3C). -/
theorem isBorelSubalgebra_standard {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    [LieAlgebra.IsKilling F L] (H : LieSubalgebra F L) [H.IsCartanSubalgebra]
    [LieModule.IsTriangularizable F H L] (b : (IsKilling.rootSystem H).Base) :
    IsBorelSubalgebra (TauCeti.borelSubalgebra H b) := by
  classical
  let B := TauCeti.borelSubalgebra H b
  let N := TauCeti.positiveNilradical H b
  have hBsol : LieAlgebra.IsSolvable B := by
    have : LieRing.IsNilpotent N := (isNilpotent_positiveNilradical H b).2
    have : LieAlgebra.IsSolvable N := LieAlgebra.isSolvable_of_isNilpotent N
    apply isSolvable_of_derived_le B N
    intro u hu
    have hmem : (u : L) ∈ (LieAlgebra.derivedSeries F B 1).toSubmodule.map B.incl.toLinearMap :=
      ⟨u, hu, rfl⟩
    rwa [derivedSeries_borelSubalgebra_eq_positiveNilradical H b] at hmem
  refine ⟨hBsol, fun K hKsol hBK => ?_⟩
  by_contra hne
  have hlt : B < K := lt_of_le_of_ne hBK hne
  obtain ⟨z, hzK, hznotB⟩ := IsConcreteLE.exists_of_lt hlt
  -- Since `H ≤ B ≤ K`, `K` is `H`-stable, hence decomposes into weight spaces; thus `K` contains
  -- a nonzero root vector `v ∈ L_α` for some negative root `α < 0`.
  let KH : LieSubmodule F H L :=
    { K.toSubmodule with lie_mem := fun {h u} hu => K.lie_mem (hBK (TauCeti.le_borelSubalgebra H b h.2)) hu }
  have htop := LieModule.iSup_genWeightSpace_eq_top' F H KH
  have hneg_ex : ∃ (α : H.root) (v : L), α ∈ TauCeti.negRoots (IsKilling.rootSystem H) b ∧
      v ∈ rootSpace H ((α : Weight F H L) : H → F) ∧ v ∈ K ∧ v ≠ 0 := by
    by_contra hall
    push Not at hall
    have hK_le_B : K ≤ B := by
      intro u hu
      have hu' : (⟨u, hu⟩ : KH) ∈ ⨆ χ : Weight F H KH, (genWeightSpace KH (χ : H → F)).toSubmodule := by
        rw [← LieSubmodule.iSup_toSubmodule, htop]; trivial
      refine Submodule.iSup_induction
        (p := fun χ : Weight F H KH => (genWeightSpace KH (χ : H → F)).toSubmodule)
        (motive := fun w => (w : L) ∈ B) hu' (fun χ w hw => ?_) B.zero_mem
        (fun _ _ h1 h2 => B.add_mem h1 h2)
      have hwL : (w : L) ∈ genWeightSpace L (χ : H → F) := by
        exact LieModule.map_genWeightSpace_le KH.incl ⟨w, hw, rfl⟩
      by_cases hw0 : (w : L) = 0
      · rw [hw0]; exact B.zero_mem
      · have hne_L : genWeightSpace L (χ : H → F) ≠ ⊥ := fun hbot =>
          hw0 (by rw [hbot] at hwL; exact hwL)
        let χL : Weight F H L := ⟨χ, hne_L⟩
        by_cases hnz : χL.IsNonZero
        · let α : H.root := ⟨χL, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩⟩
          rcases TauCeti.mem_posRoots_or_mem_negRoots (IsKilling.rootSystem H) b α with hpos | hneg
          · exact TauCeti.positiveNilradical_le_borelSubalgebra H b
              (TauCeti.mem_positiveNilradical_of_mem_rootSpace H b hpos hwL)
          · exact (hw0 (hall α w.1 hneg hwL w.2)).elim
        · have h0 : (χL : H → F) = 0 := not_not.mp hnz
          have hwH : (w : L) ∈ H := by
            have : (w : L) ∈ rootSpace H (0 : H → F) := h0 ▸ hwL
            rwa [LieAlgebra.rootSpace_zero_eq F L H] at this
          exact TauCeti.le_borelSubalgebra H b hwH
    exact hznotB (hK_le_B hzK)
  obtain ⟨α, v, hαneg, hv_rt, hvK, hv0⟩ := hneg_ex
  -- Since `L_α ≤ K` (1-dimensional root space) AND `L_{-α} ≤ B ≤ K` (since `-α > 0`), `K` contains
  -- an `sl₂` triple `(h_α, e, f)` isomorphic to simple `sl(2, F)`, contradicting `IsSolvable K`.
  have hneg_pos : -α ∈ TauCeti.posRoots (IsKilling.rootSystem H) b :=
    TauCeti.neg_mem_posRoots_of_mem_negRoots b hαneg
  obtain ⟨h, e, f, t, heα, hfα⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero
    (H.isNonZero_coe_root (-α))
  have heK : e ∈ K := hBK (TauCeti.positiveNilradical_le_borelSubalgebra H b
    (TauCeti.mem_positiveNilradical_of_mem_rootSpace H b hneg_pos heα))
  have hf_rt : f ∈ rootSpace H ((α : Weight F H L) : H → F) := by
    have : -((-α : H.root) : Weight F H L) = (α : Weight F H L) := by
      rw [IsKilling.val_neg_root, neg_neg]
    rwa [← this]
  have hdim1 : Module.finrank F (rootSpace H ((α : Weight F H L) : H → F)) = 1 :=
    IsKilling.finrank_rootSpace_eq_one α.1 (H.isNonZero_coe_root α)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero'
    (⟨v, hv_rt⟩ : rootSpace H ((α : Weight F H L) : H → F)) (by simpa using hv0)).mp hdim1 ⟨f, hf_rt⟩
  have hfK : f ∈ K := by
    have hfeq : f = c • v := (congrArg Subtype.val hc).symm
    rw [hfeq]; exact K.smul_mem c hvK
  exact not_isSolvable_of_isSl2Triple_mem K t heK hfK hKsol

/-- Opposite nilradicals have the same dimension, the number of positive roots. -/
lemma finrank_negativeNilradical_eq_positiveNilradical {L : Type*} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] [LieAlgebra.IsKilling F L]
    (H : LieSubalgebra F L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L]
    (b : (IsKilling.rootSystem H).Base) :
    Module.finrank F (TauCeti.negativeNilradical H b) =
      Module.finrank F (TauCeti.positiveNilradical H b) := by
  classical
  -- `finrank N⁻ = |Φ⁺| = finrank N⁺` (both are direct sums of 1-dim root spaces of equal cardinality!)
  have hN_neg : Module.finrank F (TauCeti.negativeNilradical H b) =
      Fintype.card (TauCeti.posRoots (IsKilling.rootSystem H) b) := by
    rw [Module.finrank_eq_card_basis (TauCeti.negativeNilradicalBasis H b)]
  have hN_pos : Module.finrank F (TauCeti.positiveNilradical H b) =
      Fintype.card (TauCeti.posRoots (IsKilling.rootSystem H) b) := by
    have hind : iSupIndep (fun α : TauCeti.posRoots (IsKilling.rootSystem H) b =>
        (rootSpace H ((α : H.root) : H → F)).toSubmodule) :=
      (LieSubmodule.iSupIndep_toSubmodule.mpr (LieModule.iSupIndep_genWeightSpace F H L)).comp
        (fun i j hij => Subtype.ext (Subtype.ext (LieModule.Weight.ext fun h => congrFun hij h)))
    have htop : (TauCeti.positiveNilradical H b : Submodule F L) =
        ⨆ α : TauCeti.posRoots (IsKilling.rootSystem H) b,
          (rootSpace H ((α : H.root) : H → F)).toSubmodule := by
      rw [TauCeti.positiveNilradical, TauCeti.rootSpaceSubalgebra_toSubmodule,
        TauCeti.rootSpaceSpan_eq_iSup, LieSubmodule.iSup_toSubmodule]
    rw [show Module.finrank F (TauCeti.positiveNilradical H b) =
        Module.finrank F (TauCeti.positiveNilradical H b : Submodule F L) from rfl, htop,
      Submodule.iSup_eq_range_dfinsupp_lsum,
      LinearMap.finrank_range_of_inj hind.dfinsupp_lsum_injective,
      DFinsupp.linearEquivFunOnFintype.finrank_eq, Module.finrank_pi_fintype]
    have h1 : ∀ α : TauCeti.posRoots (IsKilling.rootSystem H) b,
        Module.finrank F (rootSpace H ((α : H.root) : H → F)).toSubmodule = 1 := fun α =>
      IsKilling.finrank_rootSpace_eq_one α.1.1 (H.isNonZero_coe_root α.1)
    rw [Finset.sum_congr rfl fun α _ => h1 α]
    simp
  exact hN_neg.trans hN_pos.symm

/-- For a standard Borel `B = B(H, b)` of a nonzero semisimple Lie algebra `L`,
`2 * finrank F B > finrank F L` (Humphreys §16.4, p. 86). -/
lemma finrank_lt_two_mul_borelSubalgebra {L : Type*} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] [LieAlgebra.IsKilling F L]
    (H : LieSubalgebra F L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L]
    (b : (IsKilling.rootSystem H).Base) (hpos : 0 < Module.finrank F L) :
    Module.finrank F L < 2 * Module.finrank F (TauCeti.borelSubalgebra H b) := by
  classical
  have hcompl := TauCeti.isCompl_negativeNilradical_borelSubalgebra H b
  have hL : Module.finrank F (TauCeti.negativeNilradical H b) +
      Module.finrank F (TauCeti.borelSubalgebra H b) = Module.finrank F L := by
    exact Submodule.finrank_add_eq_of_isCompl hcompl
  have hB : Module.finrank F H + Module.finrank F (TauCeti.positiveNilradical H b) =
      Module.finrank F (TauCeti.borelSubalgebra H b) := by
    have hdisj := TauCeti.disjoint_cartan_positiveNilradical H b
    have hsup := TauCeti.borelSubalgebra_toSubmodule H b
    have h := Submodule.finrank_sup_add_finrank_inf_eq (H : Submodule F L)
      (TauCeti.positiveNilradical H b : Submodule F L)
    rw [← hsup, hdisj.eq_bot, finrank_bot, add_zero] at h
    exact h.symm
  have hN := finrank_negativeNilradical_eq_positiveNilradical H b
  have hH_pos : 0 < Module.finrank F H := by
    by_contra h0
    have hH0 : Module.finrank F H = 0 := by omega
    have hHbot : H = ⊥ := LieSubalgebra.toSubmodule_injective
      (Submodule.finrank_eq_zero.mp hH0)
    have hHnorm : H.normalizer = ⊤ := by
      rw [hHbot]; ext x; simp [LieSubalgebra.mem_normalizer_iff]
    rw [(inferInstance : H.IsCartanSubalgebra).self_normalizing] at hHnorm
    have hL0 : Module.finrank F L = 0 := by
      have : (⊤ : Submodule F L) = ⊥ := congrArg LieSubalgebra.toSubmodule (hHnorm.symm.trans hHbot)
      rw [← finrank_top F L, this, finrank_bot]
    omega
  omega

end HumphreysCh4
