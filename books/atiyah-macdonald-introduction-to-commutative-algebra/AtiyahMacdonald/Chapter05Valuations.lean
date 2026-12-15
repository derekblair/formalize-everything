module

public import AtiyahMacdonald.Chapter05
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Polynomial.Ideal
public import Mathlib.RingTheory.Nullstellensatz

public section

namespace AtiyahMacdonald.Chapter05

open Algebra Ideal IsLocalRing Polynomial

variable {K Ω : Type*} [Field K] [Field Ω] {B : Subring K}

/-- 5.18 -/
theorem valuationProperties (V : ValuationSubring K) :
    IsLocalRing V ∧ (∀ W : Subring K, V.toSubring ≤ W →
      ∃ U : ValuationSubring K, U.toSubring = W) ∧ IsIntegrallyClosedIn V K := by
  refine ⟨inferInstance, fun W h ↦ ⟨⟨W, fun x ↦ ?_⟩, rfl⟩, inferInstance⟩
  exact (V.mem_or_inv_mem x).imp (@h _) (@h _)

/-- Maximality in the extension order on pairs. -/
def MaximalPair (g : B →+* Ω) : Prop :=
  ∀ (C : Subring K) (h : B ≤ C) (f : C →+* Ω), (∀ x : B, f ⟨x, h x.property⟩ = g x) → C ≤ B

/-- 5.19. Extend both maps to the localization at the kernel. -/
theorem localPair {g : B →+* Ω} (h : MaximalPair g) :
    ∃ _ : IsLocalRing B, RingHom.ker g = maximalIdeal B := by
  let p := RingHom.ker g
  have : p.IsPrime := RingHom.ker_isPrime g
  let S := Localization.AtPrime p
  have hg : ∀ s : p.primeCompl, IsUnit (g s) := fun s ↦ isUnit_iff_ne_zero.mpr s.property
  have hi : ∀ s : p.primeCompl, IsUnit (B.subtype s) := fun s ↦
    isUnit_iff_ne_zero.mpr (fun e ↦ s.property (show g s = 0 by
      rw [show s.val = 0 from Subtype.ext e, map_zero]))
  let i : S →+* K := IsLocalization.lift hi
  have hinj : Function.Injective i := by
    apply (IsLocalization.lift_injective_iff hi).mpr
    intro x y
    rw [(IsLocalization.injective S p.primeCompl_le_nonZeroDivisors).eq_iff]
    exact Subtype.val_injective.eq_iff.symm
  let e : S ≃+* i.range := RingEquiv.ofBijective i.rangeRestrict
    ⟨fun _ _ a ↦ hinj (congrArg Subtype.val a), i.rangeRestrict_surjective⟩
  have le : B ≤ i.range := fun x hx ↦ ⟨algebraMap B S ⟨x, hx⟩, IsLocalization.lift_eq hi _⟩
  have back := h i.range le ((IsLocalization.lift hg : S →+* Ω).comp e.symm.toRingHom)
    (fun x ↦ by
      have he : (⟨x, le x.property⟩ : i.range) = e (algebraMap B S x) :=
        Subtype.ext (IsLocalization.lift_eq hi x).symm
      rw [he, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        RingEquiv.symm_apply_apply, IsLocalization.lift_eq])
  have unit : ∀ x : B, IsUnit x ↔ g x ≠ 0 := by
    intro x
    refine ⟨fun hx ↦ (hx.map g).ne_zero, fun hx ↦ ?_⟩
    obtain ⟨u, hu⟩ := IsLocalization.map_units S (⟨x, hx⟩ : p.primeCompl)
    refine isUnit_iff_exists_inv.mpr ⟨⟨i ↑u⁻¹, back ⟨_, rfl⟩⟩, Subtype.ext ?_⟩
    change B.subtype x * i ↑u⁻¹ = 1
    rw [← IsLocalization.lift_eq (S := S) hi x, ← hu]
    change i ↑u * i ↑u⁻¹ = 1
    rw [← map_mul, Units.mul_inv, map_one]
  have hn : ∀ x : B, x ∈ nonunits B ↔ g x = 0 := fun x ↦ by
    change ¬IsUnit x ↔ _
    simp [unit]
  have hl := of_nonunits_add fun a b ha hb ↦
    (hn (a+b)).mpr (by rw [map_add, (hn a).mp ha, (hn b).mp hb, zero_add])
  exact ⟨hl, Ideal.ext fun x ↦ (hn x).symm⟩

/-- 5.20. A unit ideal on one side forces integrality on the other. -/
theorem properSide [IsLocalRing B] {x : K} (hx : x ≠ 0) :
    (maximalIdeal B).map (algebraMap B B[x]) ≠ ⊤ ∨
    (maximalIdeal B).map (algebraMap B B[x⁻¹]) ≠ ⊤ := by
  by_cases e : (maximalIdeal B).map (algebraMap B B[x]) = ⊤
  · right
    let := invertibleOfNonzero hx
    obtain ⟨p, hp, he⟩ := exists_aeval_invOf_eq_zero_of_idealMap_adjoin_sup_span_eq_top x _
      (maximalIdeal.isMaximal B).ne_top (top_unique (e.ge.trans le_sup_left))
    have hu : IsUnit p.leadingCoeff := by
      by_contra h
      have := (maximalIdeal B).sub_mem (show p.leadingCoeff ∈ maximalIdeal B from h) hp
      simp at this
    have hi : IsIntegral B x⁻¹ :=
      ⟨C hu.unit⁻¹.val * p, by simp [Monic], by simpa [← aeval_def] using Or.inr he⟩
    have : Algebra.IsIntegral B B[x⁻¹] := Algebra.IsIntegral.adjoin (by simpa)
    exact fun h ↦ (maximalIdeal.isMaximal B).ne_top
      ((Ideal.map_eq_top_iff _ (FaithfulSMul.algebraMap_injective B B[x⁻¹])
        (algebraMap_isIntegral_iff.mpr inferInstance)).mp h)
  · exact .inl e

variable [IsAlgClosed Ω]

section Lift
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Lift via an algebraic extension of the quotient by the kernel. -/
theorem liftQuotient (f : R →+* Ω) (Q : Ideal S) [Q.IsPrime]
    (he : Q.under R = RingHom.ker f)
    [Algebra.IsIntegral (R ⧸ Q.comap (algebraMap R S)) (S ⧸ Q)] :
    ∃ g : S →+* Ω, ∀ r, g (algebraMap R S r) = f r := by
  let p := Q.comap (algebraMap R S)
  let j : R ⧸ p →+* Ω := Ideal.Quotient.lift p f (fun x hx ↦
    show x ∈ RingHom.ker f from he ▸ (show x ∈ Q.under R from hx))
  have hj : Function.Injective j := by
    apply (injective_iff_map_eq_zero j).mpr
    intro x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact fun hr ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (show r ∈ Q.under R by rw [he]; exact hr)
  let := j.toAlgebra
  have : Module.IsTorsionFree (R ⧸ p) Ω := Module.isTorsionFree_iff_algebraMap_injective.mpr hj
  have : Module.IsTorsionFree (R ⧸ p) (S ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr Ideal.algebraMap_quotient_injective
  let g : S ⧸ Q →ₐ[R ⧸ p] Ω := IsAlgClosed.lift
  exact ⟨g.toRingHom.comp (Ideal.Quotient.mk Q), fun r ↦ g.commutes (Ideal.Quotient.mk p r)⟩

/-- Exercise 2 -/
theorem exercise02 (S : Type*) [CommRing S] [Algebra R S] [FaithfulSMul R S]
    [Algebra.IsIntegral R S] (f : R →+* Ω) :
    ∃ g : S →+* Ω, ∀ r, g (algebraMap R S r) = f r := by
  have := RingHom.ker_isPrime f
  obtain ⟨Q, _, he⟩ := lyingOver S (RingHom.ker f)
  exact liftQuotient f Q he

theorem liftFiniteType [Algebra.FiniteType R S] (f : R →+* Ω)
    (hm : (RingHom.ker f).IsMaximal) (h : (RingHom.ker f).map (algebraMap R S) ≠ ⊤) :
    ∃ g : S →+* Ω, ∀ r, g (algebraMap R S r) = f r := by
  obtain ⟨Q, hQ, le⟩ := Ideal.exists_le_maximal _ h
  have e : Q.comap (algebraMap R S) = RingHom.ker f :=
    (hm.eq_of_le (Ideal.comap_isPrime _ _).ne_top (Ideal.map_le_iff_le_comap.mp le)).symm
  let p := Q.comap (algebraMap R S)
  have : p.IsMaximal := by unfold p; rwa [e]
  let := Ideal.Quotient.field p
  let := Ideal.Quotient.field Q
  have : IsScalarTower R (R ⧸ p) (S ⧸ Q) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := Algebra.FiniteType.of_restrictScalars_finiteType R (R ⧸ p) (S ⧸ Q)
  have := finite_of_finite_type_of_isJacobsonRing (R ⧸ p) (S ⧸ Q)
  exact liftQuotient f Q e

end Lift

/-- 5.21 -/
theorem maximalValuation {g : B →+* Ω} (h : MaximalPair g) :
    ∃ V : ValuationSubring K, V.toSubring = B := by
  obtain ⟨hl, e⟩ := localPair h
  have mem (x : K) (hx : (maximalIdeal B).map (algebraMap B B[x]) ≠ ⊤) : x ∈ B := by
    obtain ⟨f, hf⟩ := liftFiniteType (S := B[x]) g (by rw [e]; infer_instance) (by rwa [e])
    exact h B[x].toSubring (fun r hr ↦ B[x].algebraMap_mem ⟨r, hr⟩) f hf
      (self_mem_adjoin_singleton B x)
  refine ⟨⟨B, fun x ↦ ?_⟩, rfl⟩
  by_cases hx : x = 0
  · exact .inl (hx ▸ B.zero_mem)
  exact (properSide (B := B) hx).imp (mem _) (mem _)

/-- 5.22 -/
theorem valuationIntersection (A : Subring K) :
    (integralClosure A K).toSubring =
      ⨅ V : {V : ValuationSubring K // A ≤ V.toSubring}, V.1.toSubring := by
  have h := (iInf_valuationSubring_superset (s := (A : Set K))).symm
  rw [Subring.closure_eq A] at h
  exact h

end AtiyahMacdonald.Chapter05
