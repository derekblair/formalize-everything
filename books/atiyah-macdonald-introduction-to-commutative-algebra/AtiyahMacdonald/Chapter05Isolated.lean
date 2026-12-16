module

public import AtiyahMacdonald.Chapter05Exercises
public import Mathlib.GroupTheory.QuotientGroup.Basic

public section

namespace AtiyahMacdonald.Chapter05.ValueGroups

open ValuationSubring

variable {K : Type*} [Field K] (V : ValuationSubring K)

abbrev Γ := Kˣ ⧸ V.unitGroup
noncomputable abbrev value := QuotientGroup.mk' V.unitGroup

/-- In the multiplicative notation of Exercise 30, the nonnegative cone
is the image of the nonzero elements of the valuation ring. -/
def Nonnegative (g : Γ V) : Prop := ∃ x : Kˣ, (x : K) ∈ V ∧ value V x = g

def Isolated (H : Subgroup (Γ V)) : Prop :=
  ∀ a b, Nonnegative V a → Nonnegative V b → a * b ∈ H → a ∈ H

/-- The factor condition is exactly the printed interval condition. -/
theorem interval [LinearOrder (Γ V)]
    (ord : ∀ x y : Kˣ, value V y ≤ value V x ↔ (x : K) * (y : K)⁻¹ ∈ V)
    (H : Subgroup (Γ V)) :
    Isolated V H ↔ ∀ a b : Γ V, 1 ≤ a → a ≤ b → b ∈ H → a ∈ H := by
  have pos (x : Kˣ) : 1 ≤ value V x ↔ (x : K) ∈ V := by simpa using ord x 1
  constructor
  · intro h a b ha hab hb
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    apply h _ (value V (y * x⁻¹)) ⟨x, (pos x).mp ha, rfl⟩
      ⟨_, by simpa using (ord y x).mp hab, rfl⟩
    change value V x * _ ∈ H
    rwa [← map_mul, mul_comm y, mul_inv_cancel_left]
  · rintro h _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ he
    refine h _ _ ((pos x).mpr hx) ?_ he
    rw [← map_mul, ord, Units.val_mul, mul_comm, ← mul_assoc, inv_mul_cancel₀ x.ne_zero, one_mul]
    exact hy

noncomputable abbrev delta (p : PrimeSpectrum V) : Subgroup (Γ V) :=
  (V.ofPrime p.asIdeal).unitGroup.map (value V)

theorem mem_delta (p : PrimeSpectrum V) (x : Kˣ) :
    value V x ∈ delta V p ↔ x ∈ (V.ofPrime p.asIdeal).unitGroup := by
  have le := unitGroup_le_unitGroup.mpr (V.le_ofPrime p.asIdeal)
  constructor
  · rintro ⟨y, hy, he⟩
    have h := le (QuotientGroup.eq.mp (show (y : Γ V) = x from he))
    simpa using (V.ofPrime p.asIdeal).unitGroup.mul_mem hy h
  · exact fun h ↦ ⟨x, h, rfl⟩

theorem outside (p : PrimeSpectrum V) (x : Kˣ) (hx : (x : K) ∈ V) :
    value V x ∈ delta V p ↔ (⟨_, hx⟩ : V) ∉ p.asIdeal := by
  rw [mem_delta, mem_unitGroup_iff]
  exact V.ofPrime_valuation_eq_one_iff_mem_primeCompl p.asIdeal ⟨_, hx⟩

theorem cone (p : PrimeSpectrum V) (g : Γ V) :
    Nonnegative V g ∧ g ∈ delta V p ↔
      ∃ (x : Kˣ) (hx : (x : K) ∈ V), (⟨_, hx⟩ : V) ∉ p.asIdeal ∧ value V x = g := by
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h⟩
    exact ⟨x, hx, (outside V p x hx).mp h, rfl⟩
  · rintro ⟨x, hx, h, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, (outside V p x hx).mpr h⟩

theorem isolated_delta (p : PrimeSpectrum V) : Isolated V (delta V p) := by
  rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ h
  rw [← map_mul, outside V p _ (V.mul_mem _ _ hx hy)] at h
  rw [outside V p x hx]
  exact fun e ↦ h (p.asIdeal.mul_mem_right (⟨_, hy⟩ : V) e)

private def good (H : Subgroup (Γ V)) (a : V) :=
  ∃ x : Kˣ, (x : K) = a ∧ value V x ∈ H

private theorem primeOf (H : Subgroup (Γ V)) (h : Isolated V H) :
    ∃ p : PrimeSpectrum V, ∀ a : V, a ∉ p.asIdeal ↔ good V H a := by
  have down {a b : V} (hd : a ∣ b) (hb : good V H b) : good V H a := by
    obtain ⟨c, rfl⟩ := hd
    obtain ⟨x, hx, hm⟩ := hb
    change (x : K) = (a : K) * c at hx
    obtain ⟨ha, hc⟩ := mul_ne_zero_iff.mp (hx ▸ x.ne_zero : (a : K) * c ≠ 0)
    let y := Units.mk0 (a : K) ha
    let z := Units.mk0 (c : K) hc
    refine ⟨y, rfl, h _ (value V z) ⟨y, a.property, rfl⟩ ⟨z, c.property, rfl⟩ ?_⟩
    rwa [← map_mul, show y * z = x from Units.ext hx.symm]
  let I : Ideal V :=
    { carrier := {a | ¬good V H a}
      zero_mem' := by rintro ⟨x, hx, _⟩; exact x.ne_zero hx
      add_mem' := by
        intro a b ha hb hab
        rcases (ValuationRing.iff_dvd_total.mp (inferInstance : ValuationRing V)).total a b with e|e
        · exact ha (down (dvd_add (dvd_refl _) e) hab)
        · exact hb (down (dvd_add e (dvd_refl _)) hab)
      smul_mem' := fun c a ha he ↦ ha (down (dvd_mul_left a c) he) }
  have hp : I.IsPrime := by
    refine ⟨fun e ↦ ?_, ?_⟩
    · have h1 : (1 : V) ∈ I := e.symm ▸ Submodule.mem_top
      exact h1 ⟨1, rfl, by simp⟩
    · intro a b hab
      by_contra! hn
      obtain ⟨x, hx, hmx⟩ := not_not.mp (show ¬¬good V H a from hn.1)
      obtain ⟨y, hy, hmy⟩ := not_not.mp (show ¬¬good V H b from hn.2)
      exact hab ⟨x*y, by rw [Units.val_mul, hx, hy]; rfl, by rw [map_mul]; exact H.mul_mem hmx hmy⟩
  exact ⟨⟨I, hp⟩, fun _ ↦ not_not⟩

private theorem unique_cone {H J : Subgroup (Γ V)}
    (h : ∀ (x : Kˣ), (x : K) ∈ V → (value V x ∈ H ↔ value V x ∈ J)) : H = J := by
  ext g
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
  rcases V.mem_or_inv_mem (x : K) with hx | hx
  · exact h x hx
  · have e := h x⁻¹ (by simpa using hx)
    rw [map_inv, H.inv_mem_iff, J.inv_mem_iff] at e
    exact e

theorem exercise32 :
    Function.Bijective (fun p : PrimeSpectrum V ↦
      (⟨delta V p, isolated_delta V p⟩ : {H : Subgroup (Γ V) // Isolated V H})) := by
  constructor
  · intro p q e
    have eq : delta V p = delta V q := congrArg Subtype.val e
    apply PrimeSpectrum.ext
    ext a
    by_cases ha : (a : K) = 0
    · simp [show a = 0 from Subtype.ext ha]
    let x := Units.mk0 _ ha
    exact not_iff_not.mp ((outside V p x a.property).symm.trans
      (eq ▸ outside V q x a.property))
  · rintro ⟨H, hH⟩
    obtain ⟨p, hp⟩ := primeOf V H hH
    refine ⟨p, Subtype.ext (unique_cone V (H := delta V p) (J := H) ?_)⟩
    intro x hx
    rw [outside V p x hx, hp]
    constructor
    · rintro ⟨y, hy, hm⟩
      rwa [← show y = x from Units.ext hy]
    · exact fun h ↦ ⟨x, rfl, h⟩

/-- The localization has value group Γ/Δ. On representatives the map
is the natural quotient, with the image of the nonnegative cone. -/
noncomputable def localGroup (p : PrimeSpectrum V) :
    (Γ V ⧸ delta V p) ≃* Γ (V.ofPrime p.asIdeal) :=
  QuotientGroup.quotientQuotientEquivQuotient _ _
    (unitGroup_le_unitGroup.mpr (V.le_ofPrime p.asIdeal))

theorem localCone (p : PrimeSpectrum V) (g : Γ V ⧸ delta V p) :
    Nonnegative (V.ofPrime p.asIdeal) (localGroup V p g) ↔
      ∃ a : Γ V, Nonnegative V a ∧ QuotientGroup.mk a = g := by
  constructor
  · rintro ⟨x, hx, he⟩
    rcases V.mem_or_inv_mem (x : K) with h | h
    · exact ⟨_, ⟨x, h, rfl⟩, (localGroup V p).injective he⟩
    have hu : x ∈ (V.ofPrime p.asIdeal).unitGroup := by
      rw [mem_unitGroup_iff]
      apply le_antisymm (((V.ofPrime p.asIdeal).valuation_le_one_iff _).mpr hx)
      exact ((V.ofPrime p.asIdeal).valuation.one_le_val_iff x.ne_zero).mpr
        (((V.ofPrime p.asIdeal).valuation_le_one_iff _).mpr (V.le_ofPrime p.asIdeal h))
    refine ⟨_, ⟨1, V.one_mem, rfl⟩, (localGroup V p).injective ?_⟩
    rw [← he, map_one, QuotientGroup.mk_one, map_one]
    exact ((QuotientGroup.eq_one_iff _).mpr hu).symm
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, V.le_ofPrime _ hx, rfl⟩

private theorem positive_value (x : Kˣ) : Nonnegative V (value V x) ↔ (x : K) ∈ V := by
  constructor
  · rintro ⟨y, hy, he⟩
    have h : y⁻¹ * x ∈ V.unitGroup :=
      QuotientGroup.eq.mp (show (y : Γ V) = x from he)
    have hm : ((y⁻¹ * x : Kˣ) : K) ∈ V :=
      (V.unitGroupMulEquiv ⟨_, h⟩ : V).property
    simpa [← Units.val_mul] using V.mul_mem _ _ hy hm
  · exact fun h ↦ ⟨x, h, rfl⟩

private theorem units_iff (x : Kˣ) :
    x ∈ V.unitGroup ↔ (x : K) ∈ V ∧ ((x⁻¹ : Kˣ) : K) ∈ V := by
  constructor
  · exact fun h ↦ ⟨(V.unitGroupMulEquiv ⟨_, h⟩ : V).property,
      (V.unitGroupMulEquiv ⟨_, V.unitGroup.inv_mem h⟩ : V).property⟩
  · rintro ⟨hx, hy⟩
    rw [mem_unitGroup_iff]
    apply le_antisymm ((V.valuation_le_one_iff _).mpr hx)
    apply (V.valuation.one_le_val_iff x.ne_zero).mpr
    rw [V.valuation_le_one_iff]
    simpa using hy

open IsLocalRing

/-- Reduction of V inside the residue field of an overring W. The kernel
of reduction on W is already contained in V. -/
private theorem reduction (W : ValuationSubring K) (le : V ≤ W) :
    ∃ U : ValuationSubring (ResidueField W),
      Nonempty ((V ⧸ V.idealOfLE W le) ≃+* U) ∧
      ∀ x : W.unitGroup, (W.unitGroupToResidueFieldUnits x : ResidueField W) ∈ U ↔
        ((x : Kˣ) : K) ∈ V := by
  let f := (residue W).comp (V.inclusion W le)
  have hk : RingHom.ker f = V.idealOfLE W le := by
    ext x
    exact residue_eq_zero_iff _
  have mem (x : W) : residue W x ∈ f.range ↔ (x : K) ∈ V := by
    constructor
    · rintro ⟨a, ha⟩
      have hm : x - V.inclusion W le a ∈ maximalIdeal W := by
        rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
        exact ha.symm
      have hs : (x : K) - a ∈ V :=
        nonunits_subset (nonunits_le_nonunits.mpr le (coe_mem_nonunits_iff.mpr hm))
      simpa using V.add_mem _ _ hs a.property
    · exact fun h ↦ ⟨⟨_, h⟩, rfl⟩
  have total (z : ResidueField W) : z ∈ f.range ∨ z⁻¹ ∈ f.range := by
    by_cases hz : z = 0
    · exact Or.inl (hz.symm ▸ f.range.zero_mem)
    obtain ⟨x, hx⟩ := W.surjective_unitGroupToResidueFieldUnits (Units.mk0 z hz)
    have eq (a : W.unitGroup) :
        (W.unitGroupToResidueFieldUnits a : ResidueField W) ∈ f.range ↔
          ((a : Kˣ) : K) ∈ V := mem (W.unitGroupMulEquiv a)
    rcases V.mem_or_inv_mem ((x : Kˣ) : K) with h | h
    · left
      simpa [hx] using (eq x).mpr h
    · right
      have he := (eq x⁻¹).mpr (by simpa using h)
      simpa [hx] using he
  let U : ValuationSubring (ResidueField W) := { f.range with mem_or_inv_mem' := total }
  exact ⟨U, ⟨(Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivRange f)⟩,
    fun x ↦ mem (W.unitGroupMulEquiv x)⟩

/-- The quotient has value group Δ with the induced order. Both value
groups are measured on units of the localization, before and after reduction. -/
theorem residueGroup (p : PrimeSpectrum V) :
    ∃ U : ValuationSubring (ResidueField (V.ofPrime p.asIdeal)),
      Nonempty ((V ⧸ p.asIdeal) ≃+* U) ∧
      ∃ e : delta V p ≃* Γ U, ∀ a, Nonnegative V a.val ↔ Nonnegative U (e a) := by
  let W := V.ofPrime p.asIdeal
  obtain ⟨U, hU, mem⟩ := reduction V W (V.le_ofPrime p.asIdeal)
  rw [show V.idealOfLE W _ = p.asIdeal from V.idealOfLE_ofPrime _] at hU
  let f : W.unitGroup →* Γ V := (value V).comp W.unitGroup.subtype
  let g := (value U).comp W.unitGroupToResidueFieldUnits
  have hg : Function.Surjective g :=
    (QuotientGroup.mk'_surjective U.unitGroup).comp W.surjective_unitGroupToResidueFieldUnits
  have hk : f.ker = g.ker := by
    ext x
    change value V x.val = 1 ↔ value U (W.unitGroupToResidueFieldUnits x) = 1
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, QuotientGroup.eq_one_iff, units_iff, units_iff, mem,
      ← map_inv, mem]
    rfl
  let e := ((QuotientGroup.quotientKerEquivRange f).symm.trans
    (QuotientGroup.quotientMulEquivOfEq hk)).trans
      (QuotientGroup.quotientKerEquivOfSurjective g hg)
  have hr : f.range = delta V p := by
    ext a
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨_, x.property, hx⟩, fun ⟨x, hx, he⟩ ↦ ⟨⟨x, hx⟩, he⟩⟩
  refine ⟨U, hU, ?_⟩
  rw [← hr]
  refine ⟨e, ?_⟩
  intro a
  obtain ⟨x, rfl⟩ := f.rangeRestrict_surjective a
  have he : e (f.rangeRestrict x) = g x := by
    change e ((QuotientGroup.quotientKerEquivRange f) (QuotientGroup.mk x)) = g x
    simp only [e, MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
      QuotientGroup.quotientMulEquivOfEq_mk]
    rfl
  rw [he]
  exact (positive_value V x.val).trans ((mem x).symm.trans
    (positive_value U (W.unitGroupToResidueFieldUnits x)).symm)

end AtiyahMacdonald.Chapter05.ValueGroups
