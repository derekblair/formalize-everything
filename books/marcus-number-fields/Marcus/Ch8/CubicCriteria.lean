import Mathlib
import Marcus.Ch8.DihedralCbrt2
import Marcus.Ch8.HilbertCubic31
import Marcus.Ch8.PrimesXsqNYsq
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.Field
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.Splitting
import TauCeti.NumberTheory.NumberField.Global.Orders.IntAddMulOrder
import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.OrderOfConductor
import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.NumberTheory.NumberField.Quadratic.Splitting
import TauCeti.NumberTheory.RamificationInertia.DoubleCoset.IntegralClosure
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.NumberTheory.RamificationInertia.Unramified

/-!
# Cubic criteria for `p = x² + 27 y²` and `p = x² + 31 y²` (Marcus, Ch. 8, Ex. 8.22–8.26)

This file closes canonical node **`X59`** by proving both classical cubic reciprocity / class-field
criteria for primes of the form `x² + 27 y²` and `x² + 31 y²`:

1. **General splitting-field criterion (`ncard_primesOver_splittingField_eq_finrank_iff`)**:
   For a monic polynomial `f ∈ ℤ[X]` with separable splitting field `L/ℚ` and any rational prime
   `p` where `f mod p` is separable, `p` splits completely in `L` (`#(primesOver (𝓞 L)) = [L : ℚ]`)
   if and only if `f mod p` splits into linear factors over `ZMod p`.
2. **`p = x² + 27 y²` (`Marcus.X59.twenty_seven`, `Marcus.X59.twenty_seven_splitting`)**:
   Using `Marcus.X61.dihedral_cbrt2`, the splitting field `L = ℚ(∛2, ω)` of `X³ - 2` is the
   ring class field `ringClassField (intAddMulOrder K 6)` of the order `ℤ[√-27] = ℤ + 6 𝓞_K` in
   `K = ℚ(ω)`. Combining TauCeti's ring-class-field splitting criterion
   (`ncard_primesOver_ringClassField_eq_finrank_iff`) with the splitting-field criterion for
   `X³ - 2` proves that for **every** prime `p`:
   `(∃ x y : ℤ, (p : ℤ) = x ^ 2 + 27 * y ^ 2) ↔ p % 3 = 1 ∧ ∃ c : ZMod p, c ^ 3 = 2`,
   and both are equivalent to complete splitting of `p` in `L = ℚ(∛2, ω)`.
3. **`p = x² + 31 y²` (`Marcus.X59.thirty_one`, `Marcus.X59.thirty_one_splitting`)**:
   Using `Marcus.X59.hilbert_cubic31`, the splitting field `L` of `X³ + X + 1` is the Hilbert
   class field `hilbertClassField K` of `K = ℚ(√-31)` (`h_K = 3`). Every odd prime norm
   `a² + ab + 8b²` from `𝓞_K = ℤ[(1 + √-31)/2]` has `b` even, hence equals `x² + 31 y²`.
   Combining TauCeti's Hilbert-class-field splitting criterion
   (`ncard_primesOver_hilbertClassField_eq_finrank_iff`) with the splitting-field criterion for
   `X³ + X + 1` proves that for **every** prime `p ≠ 31`:
   `(∃ x y : ℤ, (p : ℤ) = x ^ 2 + 31 * y ^ 2) ↔ IsSquare (-31 : ZMod p) ∧ ∃ c : ZMod p, c ^ 3 + c + 1 = 0`
   (and for odd `p ≠ 31`, equivalently `legendreSym p (-31) = 1 ∧ ∃ c : ZMod p, c ^ 3 + c + 1 = 0`),
   and all are equivalent to complete splitting of `p` in `L = hilbertClassField (ℚ(√-31))`.
-/

open IsDedekindDomain NumberField Polynomial TauCeti TauCeti.ClassFieldTheory
  TauCeti.GlobalNumberFields
open scoped NumberField nonZeroDivisors Pointwise

namespace Marcus

namespace Aux.ch8_x59_criteria

/-! ### General complete-splitting criterion for splitting fields of monic polynomials over `ℤ` -/

/-- The number of primes above `(p)` is invariant under ring isomorphisms of number fields. -/
theorem ncard_primesOver_eq_of_ringEquiv {L₁ L₂ : Type*} [Field L₁] [NumberField L₁]
    [Field L₂] [NumberField L₂] (e : L₁ ≃+* L₂) (p : ℕ) :
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 L₁)).ncard =
      ((Ideal.span {(p : ℤ)}).primesOver (𝓞 L₂)).ncard := by
  let eO : 𝓞 L₁ ≃+* 𝓞 L₂ := NumberField.RingOfIntegers.mapRingEquiv e
  have hmap_over : ∀ Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L₁),
      Q.map eO.toRingHom ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L₂) := by
    rintro Q ⟨hQp, hQl⟩
    refine ⟨Ideal.map_isPrime_of_equiv eO, ⟨?_⟩⟩
    rw [hQl.over]
    ext z
    simp only [Ideal.under_def, Ideal.mem_comap, eq_intCast]
    constructor
    · intro hz
      rw [← map_intCast eO]
      exact Ideal.mem_map_of_mem _ hz
    · intro hz
      have : eO (z : 𝓞 L₁) ∈ Q.map eO.toRingHom := by simpa [map_intCast] using hz
      exact (Ideal.mem_map_iff_of_surjective eO eO.surjective).mp this |>.elim fun y ⟨hyQ, hyz⟩ ↦
        (eO.injective hyz) ▸ hyQ
  have hsymm_over : ∀ Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L₂),
      Q.map eO.symm.toRingHom ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L₁) := by
    rintro Q ⟨hQp, hQl⟩
    refine ⟨Ideal.map_isPrime_of_equiv eO.symm, ⟨?_⟩⟩
    rw [hQl.over]
    ext z
    simp only [Ideal.under_def, Ideal.mem_comap, eq_intCast]
    constructor
    · intro hz
      rw [← map_intCast eO.symm]
      exact Ideal.mem_map_of_mem _ hz
    · intro hz
      have : eO.symm (z : 𝓞 L₂) ∈ Q.map eO.symm.toRingHom := by simpa [map_intCast] using hz
      exact (Ideal.mem_map_iff_of_surjective eO.symm eO.symm.surjective).mp this |>.elim
        fun y ⟨hyQ, hyz⟩ ↦ (eO.symm.injective hyz) ▸ hyQ
  let eqv : (Ideal.span {(p : ℤ)}).primesOver (𝓞 L₁) ≃
      (Ideal.span {(p : ℤ)}).primesOver (𝓞 L₂) :=
    { toFun := fun Q ↦ ⟨Q.1.map eO.toRingHom, hmap_over Q.1 Q.2⟩
      invFun := fun Q ↦ ⟨Q.1.map eO.symm.toRingHom, hsymm_over Q.1 Q.2⟩
      left_inv := fun Q ↦ Subtype.ext <| by
        dsimp only
        rw [Ideal.map_map]
        have hcomp : eO.symm.toRingHom.comp eO.toRingHom = RingHom.id _ := by ext x; simp
        rw [hcomp, Ideal.map_id]
      right_inv := fun Q ↦ Subtype.ext <| by
        dsimp only
        rw [Ideal.map_map]
        have hcomp : eO.toRingHom.comp eO.symm.toRingHom = RingHom.id _ := by ext x; simp
        rw [hcomp, Ideal.map_id] }
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr eqv

/-- **Complete splitting in a splitting field**: if `f ∈ ℤ[X]` is monic, `f` is separable over `ℚ`
with splitting field `L/ℚ`, and `p` is a prime such that `f mod p` is separable, then `p` splits
completely in `L` (`#(primesOver (𝓞 L)) = [L : ℚ]`) iff `f mod p` splits into linear factors over
`ZMod p`. -/
theorem ncard_primesOver_splittingField_eq_finrank_iff
    {f : ℤ[X]} (hf : f.Monic) (hsepQ : (f.map (algebraMap ℤ ℚ)).Separable)
    (L : Type) [Field L] [NumberField L]
    [Polynomial.IsSplittingField ℚ L (f.map (algebraMap ℤ ℚ))]
    (p : ℕ) [hp : Fact p.Prime]
    (hsepP : (f.map (Int.castRingHom (ZMod p))).Separable) :
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 L)).ncard = Module.finrank ℚ L ↔
      (f.map (Int.castRingHom (ZMod p))).Splits := by
  classical
  let fQ : ℚ[X] := f.map (algebraMap ℤ ℚ)
  let fP : (ZMod p)[X] := f.map (Int.castRingHom (ZMod p))
  have : IsGalois ℚ L := IsGalois.of_separable_splitting_field (p := fQ) hsepQ
  have : IsGaloisGroup Gal(L/ℚ) ℤ (𝓞 L) := IsGaloisGroup.of_isIntegralClosure Gal(L/ℚ) ℤ (𝓞 L) ℚ L
  have hp_prime : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.out.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp.out)
  have hp_ne_bot : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    simp [hp.out.ne_zero]
  have hp_max : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal := hp_prime.isMaximal hp_ne_bot
  obtain ⟨Q, -, hQprime, hQunder⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 L) (Ideal.span {(p : ℤ)}) ⊥ (by simp)
  have : Q.IsPrime := hQprime
  have hQover : Q.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hQunder.symm⟩
  have hQbot : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp_ne_bot Q
  have hQmax : Q.IsMaximal := hQprime.isMaximal hQbot
  let _ : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
  -- Canonical ring isomorphism `ℤ ⧸ (p) ≃+* ZMod p` and field embedding `ι : ZMod p →+* 𝓞 L ⧸ Q`.
  have hcast_surj : Function.Surjective (Int.castRingHom (ZMod p)) := fun z ↦
    ⟨(z.val : ℤ), by simp⟩
  have hker_cast : RingHom.ker (Int.castRingHom (ZMod p)) = Ideal.span {(p : ℤ)} := by
    ext z
    simp only [RingHom.mem_ker, eq_intCast, Ideal.mem_span_singleton,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
  let eZp : ℤ ⧸ Ideal.span {(p : ℤ)} ≃+* ZMod p :=
    (Ideal.quotientEquivAlgOfEq ℤ hker_cast.symm).toRingEquiv.trans
      (RingHom.quotientKerEquivOfSurjective hcast_surj)
  have heZp_mk : ∀ z : ℤ, eZp (Ideal.Quotient.mk (Ideal.span {(p : ℤ)}) z) = (z : ZMod p) :=
    fun z ↦ rfl
  have hpQ : ((p : ℤ) : 𝓞 L) ∈ Q := by
    have hmem : (p : ℤ) ∈ Q.under ℤ := hQover.over ▸ Ideal.mem_span_singleton_self (p : ℤ)
    simpa [Ideal.mem_comap] using hmem
  let liftQ : ℤ ⧸ Ideal.span {(p : ℤ)} →+* 𝓞 L ⧸ Q :=
    Ideal.Quotient.lift (Ideal.span {(p : ℤ)}) ((Ideal.Quotient.mk Q).comp (algebraMap ℤ (𝓞 L)))
      fun z hz ↦ by
        obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hz
        change Ideal.Quotient.mk Q (((p : ℤ) * k : ℤ) : 𝓞 L) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Int.cast_mul]
        exact Ideal.mul_mem_right _ _ hpQ
  let ι : ZMod p →+* 𝓞 L ⧸ Q := liftQ.comp eZp.symm.toRingHom
  have hι_comp : ι.comp (Int.castRingHom (ZMod p)) =
      (Ideal.Quotient.mk Q).comp (algebraMap ℤ (𝓞 L)) := by
    ext z
    change liftQ (eZp.symm (eZp (Ideal.Quotient.mk (Ideal.span {(p : ℤ)}) z))) = _
    rw [eZp.symm_apply_apply]
    rfl
  -- Lift all roots of `f` in `L` to a multiset `rO : Multiset (𝓞 L)` factoring `f` over `𝓞 L`.
  have hsplitsL : (fQ.map (algebraMap ℚ L)).Splits := Polynomial.IsSplittingField.splits L fQ
  have hfL_monic : (f.map (algebraMap ℤ L)).Monic := hf.map _
  have hfL_eq : f.map (algebraMap ℤ L) = fQ.map (algebraMap ℚ L) := by
    rw [Polynomial.map_map]
    congr 1
    exact IsScalarTower.algebraMap_eq ℤ ℚ L
  have hroots_int : ∀ x ∈ (f.map (algebraMap ℤ L)).roots, x ∈ integralClosure ℤ L := by
    intro x hx
    have hne : f.map (algebraMap ℤ L) ≠ 0 := hfL_monic.ne_zero
    have h0 : Polynomial.eval x (f.map (algebraMap ℤ L)) = 0 := (Polynomial.mem_roots hne).mp hx
    exact ⟨f, hf, by simpa [Polynomial.eval_map] using h0⟩
  let rO : Multiset (𝓞 L) :=
    (f.map (algebraMap ℤ L)).roots.pmap (fun x hx ↦ (⟨x, hx⟩ : 𝓞 L)) hroots_int
  have hrO_map : rO.map (algebraMap (𝓞 L) L) = (f.map (algebraMap ℤ L)).roots := by
    change ((f.map (algebraMap ℤ L)).roots.pmap (fun x hx ↦ (⟨x, hx⟩ : 𝓞 L)) hroots_int).map
      Subtype.val = _
    rw [Multiset.map_pmap]
    exact (Multiset.pmap_eq_map _ id _ hroots_int).trans (Multiset.map_id _)
  have hfO_eq : f.map (algebraMap ℤ (𝓞 L)) = (rO.map fun a ↦ X - C a).prod := by
    apply Polynomial.map_injective (algebraMap (𝓞 L) L) RingOfIntegers.coe_injective
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ (𝓞 L) L,
      Polynomial.map_multiset_prod, Multiset.map_map]
    have h1 : (rO.map ((Polynomial.map (algebraMap (𝓞 L) L)) ∘ fun a ↦ X - C a)) =
        (f.map (algebraMap ℤ L)).roots.map fun a ↦ X - C a := by
      rw [← hrO_map, Multiset.map_map]
      congr 1
      funext a
      simp
    rw [h1]
    exact (hfL_eq ▸ hsplitsL).eq_prod_roots_of_monic hfL_monic
  -- Common polynomial in `(𝓞 L ⧸ Q)[X]`: `fP.map ι = (f.map (algebraMap ℤ (𝓞 L))).map (mk Q)`.
  have hfQ_eq_map : fP.map ι = (rO.map fun a ↦ X - C (Ideal.Quotient.mk Q a)).prod := by
    change (f.map (Int.castRingHom (ZMod p))).map ι = _
    rw [Polynomial.map_map, hι_comp, ← Polynomial.map_map, hfO_eq, Polynomial.map_multiset_prod,
      Multiset.map_map]
    congr 1
    congr 1
    funext a
    simp
  -- Connect complete splitting with trivial decomposition group `stabilizer Gal(L/ℚ) Q = ⊥`.
  have hfin_eq : Module.finrank ℚ L = Nat.card Gal(L/ℚ) := (IsGalois.card_aut_eq_finrank ℚ L).symm
  rw [hfin_eq, Ideal.ncard_primesOver_eq_natCard_iff_stabilizer_eq_bot Gal(L/ℚ) (Ideal.span {(p : ℤ)}) Q]
  constructor
  · -- Forward: `stabilizer = ⊥` implies `Q.inertiaDeg ℤ = 1`, so `ι : ZMod p ≃+* 𝓞 L ⧸ Q`,
    -- and pulling back `hfQ_eq_map` along `ι⁻¹` splits `fP`.
    intro hbot
    have hcard_stab : Nat.card (MulAction.stabilizer Gal(L/ℚ) Q) = 1 := by
      rw [hbot]; exact Nat.card_unique
    have hef := Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := ℤ) (G := Gal(L/ℚ)) Q
    rw [hcard_stab] at hef
    have hf1 : Q.inertiaDeg ℤ = 1 := (mul_eq_one.mp hef.symm).2
    have hcard_res : Nat.card (𝓞 L ⧸ Q) = p := by
      have h := Ideal.pow_inertiaDeg p Q
      rw [hf1, pow_one, Ideal.absNorm_apply] at h
      exact h.symm
    have hι_bij : Function.Bijective ι := by
      have _ : Finite (𝓞 L ⧸ Q) := Nat.finite_of_card_ne_zero (by rw [hcard_res]; exact hp.out.ne_zero)
      let _ : Fintype (𝓞 L ⧸ Q) := Fintype.ofFinite _
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨ι.injective, by rw [ZMod.card, ← Nat.card_eq_fintype_card, hcard_res]⟩
    let eι : ZMod p ≃+* 𝓞 L ⧸ Q := RingEquiv.ofBijective ι hι_bij
    have hfP_eq : fP = (rO.map fun a ↦ X - C (eι.symm (Ideal.Quotient.mk Q a))).prod := by
      apply Polynomial.map_injective ι ι.injective
      rw [hfQ_eq_map, Polynomial.map_multiset_prod, Multiset.map_map]
      congr 1
      congr 1
      funext a
      simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      exact congrArg (fun x ↦ X - C x) (eι.apply_symm_apply _).symm
    change fP.Splits
    rw [hfP_eq]
    exact Multiset.induction_on rO (by simp [Polynomial.Splits.one]) fun a s ih ↦ by
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact (Polynomial.Splits.X_sub_C _).mul ih
  · -- Backward: `fP` splits and is separable, so the roots `rO` reduce injectively into `range ι`,
    -- forcing every `σ ∈ stabilizer Gal(L/ℚ) Q` to fix every root of `f`, hence `σ = 1`.
    intro hsplitsP
    have hfP_monic : fP.Monic := hf.map _
    have hfP_prod : fP = (fP.roots.map fun c ↦ X - C c).prod :=
      hsplitsP.eq_prod_roots_of_monic hfP_monic
    have hroots_eq : rO.map (Ideal.Quotient.mk Q) = fP.roots.map ι := by
      have h1 : ((rO.map (Ideal.Quotient.mk Q)).map fun x ↦ X - C x).prod =
          ((fP.roots.map ι).map fun x ↦ X - C x).prod := by
        rw [Multiset.map_map, Multiset.map_map]
        have hLHS : (rO.map ((fun x ↦ X - C x) ∘ Ideal.Quotient.mk Q)).prod = fP.map ι := by
          rw [hfQ_eq_map]; rfl
        have hRHS : (fP.roots.map ((fun x ↦ X - C x) ∘ ι)).prod = fP.map ι := by
          conv_rhs => rw [hfP_prod]
          rw [Polynomial.map_multiset_prod, Multiset.map_map]
          congr 1; congr 1; funext c; simp
        rw [hLHS, hRHS]
      have h2 := congrArg Polynomial.roots h1
      rw [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at h2
      exact h2
    have hnodup_map : (rO.map (Ideal.Quotient.mk Q)).Nodup := by
      rw [hroots_eq]
      exact (Polynomial.nodup_roots hsepP).map ι.injective
    have hinj_rO : ∀ a ∈ rO, ∀ b ∈ rO, Ideal.Quotient.mk Q a = Ideal.Quotient.mk Q b → a = b := by
      intro a ha b hb hab
      by_contra hne
      have hle : ({a, b} : Multiset (𝓞 L)) ≤ rO := by
        rw [Multiset.le_iff_count]
        intro x
        by_cases hxa : x = a
        · subst hxa
          have hpos : 0 < Multiset.count x rO := Multiset.count_pos.mpr ha
          simp [hne]
          omega
        · by_cases hxb : x = b
          · subst hxb
            have hpos : 0 < Multiset.count x rO := Multiset.count_pos.mpr hb
            simp [hxa]
            omega
          · simp [hxa, hxb]
      have hmap_le := Multiset.map_le_map (f := Ideal.Quotient.mk Q) hle
      have hnodup2 : (({a, b} : Multiset (𝓞 L)).map (Ideal.Quotient.mk Q)).Nodup :=
        Multiset.nodup_of_le hmap_le hnodup_map
      simp [hab] at hnodup2
    rw [Subgroup.eq_bot_iff_forall]
    intro σ hσ
    have hσQ : σ • Q = Q := hσ
    -- Show `σ` fixes every root `a ∈ rO`.
    have hfix_rO : ∀ a ∈ rO, σ (a : L) = (a : L) := by
      intro a ha
      have hmem_range : Ideal.Quotient.mk Q a ∈ fP.roots.map ι := by
        rw [← hroots_eq]
        exact Multiset.mem_map_of_mem _ ha
      obtain ⟨c, -, hc⟩ := Multiset.mem_map.mp hmem_range
      have h1 : Ideal.Quotient.mk Q (algebraMap ℤ (𝓞 L) (c.val : ℤ)) = ι c := by
        have hfun := RingHom.congr_fun hι_comp (c.val : ℤ)
        change ι ((c.val : ℤ) : ZMod p) = Ideal.Quotient.mk Q (algebraMap ℤ (𝓞 L) (c.val : ℤ)) at hfun
        rw [Int.cast_natCast, ZMod.natCast_zmod_val] at hfun
        exact hfun.symm
      have ha_sub : a - algebraMap ℤ (𝓞 L) (c.val : ℤ) ∈ Q := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, h1, hc]
      have hσz : σ • algebraMap ℤ (𝓞 L) (c.val : ℤ) = algebraMap ℤ (𝓞 L) (c.val : ℤ) := by
        apply RingOfIntegers.coe_injective
        change σ ((c.val : ℤ) : L) = ((c.val : ℤ) : L)
        exact map_intCast σ _
      have hσa_sub : σ • a - algebraMap ℤ (𝓞 L) (c.val : ℤ) ∈ Q := by
        have h2 : σ • (a - algebraMap ℤ (𝓞 L) (c.val : ℤ)) ∈ σ • Q :=
          Ideal.smul_mem_pointwise_smul σ _ Q ha_sub
        rw [hσQ, smul_sub, hσz] at h2
        exact h2
      have hmk_eq : Ideal.Quotient.mk Q (σ • a) = Ideal.Quotient.mk Q a := by
        rw [Ideal.Quotient.eq]
        have hsub : σ • a - a =
            (σ • a - algebraMap ℤ (𝓞 L) (c.val : ℤ)) - (a - algebraMap ℤ (𝓞 L) (c.val : ℤ)) := by
          ring
        rw [hsub]
        exact Q.sub_mem hσa_sub ha_sub
      have hσa_mem : σ • a ∈ rO := by
        have ha_root : (a : L) ∈ (f.map (algebraMap ℤ L)).roots := by
          rw [← hrO_map]
          exact Multiset.mem_map_of_mem _ ha
        have hσa_root : ((σ • a : 𝓞 L) : L) ∈ (f.map (algebraMap ℤ L)).roots := by
          rw [Polynomial.mem_roots hfL_monic.ne_zero, Polynomial.IsRoot.def] at ha_root ⊢
          have hcoe : ((σ • a : 𝓞 L) : L) = σ (a : L) := rfl
          rw [hcoe]
          have hhom : σ.toRingHom.comp (algebraMap ℤ L) = algebraMap ℤ L := RingHom.ext_int _ _
          have hev := Polynomial.hom_eval₂ f (algebraMap ℤ L) σ.toRingHom (a : L)
          change σ (eval₂ (algebraMap ℤ L) (a : L) f) =
            eval₂ (σ.toRingHom.comp (algebraMap ℤ L)) (σ (a : L)) f at hev
          rw [Polynomial.eval_map, ← hhom, ← hev, ← Polynomial.eval_map, ha_root, map_zero]
        rw [← hrO_map, Multiset.mem_map] at hσa_root
        obtain ⟨b, hb, hba⟩ := hσa_root
        exact (RingOfIntegers.coe_injective hba) ▸ hb
      have hEq : σ • a = a := hinj_rO (σ • a) hσa_mem a ha hmk_eq
      exact congrArg Subtype.val hEq
    -- Since `L` is generated over `ℚ` by `fQ.rootSet L`, `σ = 1`.
    have hadj : Algebra.adjoin ℚ (fQ.rootSet L) = ⊤ :=
      Polynomial.IsSplittingField.adjoin_rootSet L fQ
    ext x
    have hx : x ∈ Algebra.adjoin ℚ (fQ.rootSet L) := by rw [hadj]; trivial
    refine Algebra.adjoin_induction
      (p := fun y _ ↦ σ y = (1 : Gal(L/ℚ)) y)
      (fun y hy ↦ ?_) (fun q ↦ by simp) (fun y z _ _ hy hz ↦ by simp [hy, hz])
      (fun y z _ _ hy hz ↦ by simp [hy, hz]) hx
    have hy_root : y ∈ (f.map (algebraMap ℤ L)).roots := by
      rw [Polynomial.mem_rootSet_of_ne (hsepQ.ne_zero)] at hy
      rw [Polynomial.mem_roots hfL_monic.ne_zero, Polynomial.IsRoot.def, hfL_eq, Polynomial.eval_map]
      simpa [aeval_def, fQ] using hy
    rw [← hrO_map, Multiset.mem_map] at hy_root
    obtain ⟨a, ha, rfl⟩ := hy_root
    exact hfix_rO a ha

/-! ### Explicit mod-`p` splitting equivalences for `X³ - 2` and `X³ + X + 1` -/

/-- For any prime `p ≠ 2, 3`, `X³ - 2` is separable over `ZMod p`. -/
theorem separable_X_pow_three_sub_two_zmod (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom (ZMod p))).Separable := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hdvd)
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp hdvd)
  have h6ne : (6 : ZMod p) ≠ 0 := by
    rw [show (6 : ZMod p) = 2 * 3 by norm_num]
    exact mul_ne_zero h2ne h3ne
  have hmap : ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom (ZMod p))) = (X ^ 3 - 2 : (ZMod p)[X]) := by
    simp
  rw [hmap, Polynomial.Separable]
  have hd : derivative (X ^ 3 - 2 : (ZMod p)[X]) = 3 * X ^ 2 := by
    rw [derivative_sub, derivative_X_pow, derivative_ofNat, sub_zero]
    simp [map_ofNat]
  rw [hd]
  refine ⟨C (-(2 : ZMod p)⁻¹), C (6 : ZMod p)⁻¹ * X, ?_⟩
  have h2inv : C (2 : ZMod p)⁻¹ * (2 : (ZMod p)[X]) = 1 := by
    rw [← map_ofNat C 2, ← map_mul, inv_mul_cancel₀ h2ne, map_one]
  have h6inv : C (6 : ZMod p)⁻¹ * (6 : (ZMod p)[X]) = 1 := by
    rw [← map_ofNat C 6, ← map_mul, inv_mul_cancel₀ h6ne, map_one]
  have hC6 : (3 : (ZMod p)[X]) * C (6 : ZMod p)⁻¹ = C (2 : ZMod p)⁻¹ := by
    rw [← map_ofNat C 3, ← map_mul]
    congr 1
    apply mul_left_cancel₀ h6ne
    rw [← mul_assoc, mul_comm (6 : ZMod p) 3, mul_assoc, mul_inv_cancel₀ h6ne, mul_one,
      show (6 : ZMod p) = 3 * 2 by norm_num, mul_assoc, mul_inv_cancel₀ h2ne, mul_one]
  simp only [map_neg]
  linear_combination (X ^ 3) * hC6 + h2inv

/-- For any prime `p ≠ 2, 3`, `X³ - 2` splits over `ZMod p` iff `p ≡ 1 (mod 3)` and `2` is a cube
in `ZMod p`. -/
theorem splits_X_pow_three_sub_two_iff (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom (ZMod p))).Splits ↔
      p % 3 = 1 ∧ ∃ c : ZMod p, c ^ 3 = 2 := by
  have hmap : ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom (ZMod p))) = (X ^ 3 - 2 : (ZMod p)[X]) := by
    simp
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hdvd)
  have hdeg3 : (X ^ 3 - 2 : (ZMod p)[X]).natDegree = 3 := by compute_degree; norm_num
  have hmonic : (X ^ 3 - 2 : (ZMod p)[X]).Monic := by monicity!
  have hsep : (X ^ 3 - 2 : (ZMod p)[X]).Separable := by
    rw [← hmap]; exact separable_X_pow_three_sub_two_zmod p hp2 hp3
  rw [hmap]
  constructor
  · intro hsplits
    have hcard : (X ^ 3 - 2 : (ZMod p)[X]).roots.card = 3 := by
      rw [hsplits.natDegree_eq_card_roots.symm, hdeg3]
    have hnodup : (X ^ 3 - 2 : (ZMod p)[X]).roots.Nodup := Polynomial.nodup_roots hsep
    have hne0 : (X ^ 3 - 2 : (ZMod p)[X]).roots ≠ 0 := Multiset.card_pos.mp (by omega)
    obtain ⟨c₁, hc₁_mem⟩ := Multiset.exists_mem_of_ne_zero hne0
    let s := (X ^ 3 - 2 : (ZMod p)[X]).roots.erase c₁
    have hs : (X ^ 3 - 2 : (ZMod p)[X]).roots = c₁ ::ₘ s := (Multiset.cons_erase hc₁_mem).symm
    have hscard : s.card = 2 := by rw [hs, Multiset.card_cons] at hcard; omega
    have hsne0 : s ≠ 0 := Multiset.card_pos.mp (by omega)
    obtain ⟨c₂, hc₂_s⟩ := Multiset.exists_mem_of_ne_zero hsne0
    let t := s.erase c₂
    have ht : s = c₂ ::ₘ t := (Multiset.cons_erase hc₂_s).symm
    have hc₂_mem : c₂ ∈ (X ^ 3 - 2 : (ZMod p)[X]).roots := by rw [hs, ht]; simp
    have hc_ne : c₁ ≠ c₂ := by
      rw [hs, ht, Multiset.nodup_cons] at hnodup
      intro heq
      exact hnodup.1 (by simp [heq])
    have hc₁ : c₁ ^ 3 = 2 := by
      have h := (Polynomial.mem_roots hmonic.ne_zero).mp hc₁_mem
      exact sub_eq_zero.mp (by simpa using h)
    have hc₂ : c₂ ^ 3 = 2 := by
      have h := (Polynomial.mem_roots hmonic.ne_zero).mp hc₂_mem
      exact sub_eq_zero.mp (by simpa using h)
    have hc₁_ne0 : c₁ ≠ 0 := fun h0 ↦ h2ne (by rw [← hc₁, h0]; norm_num)
    have hc₂_ne0 : c₂ ≠ 0 := fun h0 ↦ h2ne (by rw [← hc₂, h0]; norm_num)
    let u : (ZMod p)ˣ := Units.mk0 (c₂ * c₁⁻¹) (mul_ne_zero hc₂_ne0 (inv_ne_zero hc₁_ne0))
    have hu3 : u ^ 3 = 1 := by
      apply Units.ext
      change (c₂ * c₁⁻¹) ^ 3 = 1
      rw [mul_pow, inv_pow, hc₂, hc₁, mul_inv_cancel₀ h2ne]
    have hu_ne1 : u ≠ 1 := by
      intro h1
      have hval : c₂ * c₁⁻¹ = 1 := congrArg Units.val h1
      have : c₂ = c₁ := by
        calc c₂ = c₂ * c₁⁻¹ * c₁ := by rw [mul_assoc, inv_mul_cancel₀ hc₁_ne0, mul_one]
          _ = c₁ := by rw [hval, one_mul]
      exact hc_ne this.symm
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hord3 : orderOf u = 3 := orderOf_eq_prime hu3 hu_ne1
    have h3dvd : 3 ∣ p - 1 := by
      rw [← hord3, ← ZMod.card_units p]
      exact orderOf_dvd_card
    have hp_ge2 : 2 ≤ p := hp.out.two_le
    exact ⟨by omega, c₁, hc₁⟩
  · rintro ⟨hmod, c, hc⟩
    have hp_ge2 : 2 ≤ p := hp.out.two_le
    have h3dvd : 3 ∣ Fintype.card (ZMod p)ˣ := by
      rw [ZMod.card_units p]
      omega
    obtain ⟨u, hu_ord⟩ := exists_prime_orderOf_dvd_card 3 h3dvd
    have hu3 : (u : ZMod p) ^ 3 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← hu_ord, pow_orderOf_eq_one, Units.val_one]
    have hu_ne1 : (u : ZMod p) ≠ 1 := by
      intro h1
      have : u = 1 := Units.ext h1
      rw [this, orderOf_one] at hu_ord
      norm_num at hu_ord
    have hu_quad : (u : ZMod p) ^ 2 + (u : ZMod p) + 1 = 0 := by
      have hfac : ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + (u : ZMod p) + 1) = 0 := by
        linear_combination hu3
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hu_ne1)
    have hfac : (X ^ 3 - 2 : (ZMod p)[X]) =
        (X - C c) * (X - C (c * (u : ZMod p))) * (X - C (c * (u : ZMod p) ^ 2)) := by
      have hCc : C c ^ 3 = (2 : (ZMod p)[X]) := by rw [← map_pow, hc, map_ofNat]
      have hCu : C (u : ZMod p) ^ 2 + C (u : ZMod p) + 1 = 0 := by
        rw [← map_pow, ← map_add, ← map_one C, ← map_add, hu_quad, map_zero]
      have hCu3 : C (u : ZMod p) ^ 3 = 1 := by rw [← map_pow, hu3, map_one]
      simp only [map_mul, map_pow]
      linear_combination (X ^ 2 * C c - X * C c ^ 2 * C (u : ZMod p)) * hCu
        + C c ^ 3 * hCu3 + hCc
    rw [hfac]
    exact ((Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)).mul
      (Polynomial.Splits.X_sub_C _)

/-- For any prime `p ≠ 31`, `X³ + X + 1` is separable over `ZMod p`. -/
theorem separable_X_pow_three_add_X_add_one_zmod (p : ℕ) [hp : Fact p.Prime] (hp31 : p ≠ 31) :
    ((X ^ 3 + X + 1 : ℤ[X]).map (Int.castRingHom (ZMod p))).Separable := by
  have h31ne : (31 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 31 := (ZMod.natCast_eq_zero_iff 31 p).mp (by simpa using h)
    exact hp31 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide : Nat.Prime 31)).mp hdvd)
  have hmap : ((X ^ 3 + X + 1 : ℤ[X]).map (Int.castRingHom (ZMod p))) =
      (X ^ 3 + X + 1 : (ZMod p)[X]) := by simp
  rw [hmap, Polynomial.Separable]
  have hd : derivative (X ^ 3 + X + 1 : (ZMod p)[X]) = 3 * X ^ 2 + 1 := by
    rw [derivative_add, derivative_add, derivative_X_pow, derivative_X, derivative_one]
    simp [map_ofNat]
  rw [hd]
  refine ⟨C (31 : ZMod p)⁻¹ * (-18 * X + 27), C (31 : ZMod p)⁻¹ * (6 * X ^ 2 - 9 * X + 4), ?_⟩
  have h31inv : C (31 : ZMod p)⁻¹ * (31 : (ZMod p)[X]) = 1 := by
    rw [← map_ofNat C 31, ← map_mul, inv_mul_cancel₀ h31ne, map_one]
  linear_combination h31inv

private theorem zmod2_no_root_f31 (c : ZMod 2) : c ^ 3 + c + 1 ≠ 0 := by
  revert c; decide

/-- For any prime `p ≠ 31`, `X³ + X + 1` splits over `ZMod p` iff `-31` is a square in `ZMod p`
and `X³ + X + 1` has a root in `ZMod p`. -/
theorem splits_X_pow_three_add_X_add_one_iff (p : ℕ) [hp : Fact p.Prime] (hp31 : p ≠ 31) :
    ((X ^ 3 + X + 1 : ℤ[X]).map (Int.castRingHom (ZMod p))).Splits ↔
      IsSquare (-31 : ZMod p) ∧ ∃ c : ZMod p, c ^ 3 + c + 1 = 0 := by
  have hmap : ((X ^ 3 + X + 1 : ℤ[X]).map (Int.castRingHom (ZMod p))) =
      (X ^ 3 + X + 1 : (ZMod p)[X]) := by simp
  rw [hmap]
  by_cases hp2 : p = 2
  · subst hp2
    constructor
    · intro hs
      obtain ⟨c, hc⟩ := Polynomial.Splits.exists_eval_eq_zero hs (by
        have hdeg : (X ^ 3 + X + 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree; norm_num
        rw [Polynomial.degree_eq_natDegree (by rintro h; simp [h] at hdeg), hdeg]
        decide)
      exact absurd (by simpa using hc) (zmod2_no_root_f31 c)
    · rintro ⟨-, c, hc⟩
      exact absurd hc (zmod2_no_root_f31 c)
  · have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hdvd)
    have h31ne : (31 : ZMod p) ≠ 0 := by
      intro h
      have hdvd : p ∣ 31 := (ZMod.natCast_eq_zero_iff 31 p).mp (by simpa using h)
      exact hp31 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide : Nat.Prime 31)).mp hdvd)
    have hdeg3 : (X ^ 3 + X + 1 : (ZMod p)[X]).natDegree = 3 := by compute_degree; norm_num
    have hmonic : (X ^ 3 + X + 1 : (ZMod p)[X]).Monic := by monicity!
    constructor
    · intro hs
      have hcard : (X ^ 3 + X + 1 : (ZMod p)[X]).roots.card = 3 := by
        rw [hs.natDegree_eq_card_roots.symm, hdeg3]
      have hne0 : (X ^ 3 + X + 1 : (ZMod p)[X]).roots ≠ 0 := Multiset.card_pos.mp (by omega)
      obtain ⟨c₁, hc₁m⟩ := Multiset.exists_mem_of_ne_zero hne0
      let s₁ := (X ^ 3 + X + 1 : (ZMod p)[X]).roots.erase c₁
      have hs₁ : (X ^ 3 + X + 1 : (ZMod p)[X]).roots = c₁ ::ₘ s₁ := (Multiset.cons_erase hc₁m).symm
      have hs₁c : s₁.card = 2 := by rw [hs₁, Multiset.card_cons] at hcard; omega
      have hs₁ne : s₁ ≠ 0 := Multiset.card_pos.mp (by omega)
      obtain ⟨c₂, hc₂m⟩ := Multiset.exists_mem_of_ne_zero hs₁ne
      let s₂ := s₁.erase c₂
      have hs₂ : s₁ = c₂ ::ₘ s₂ := (Multiset.cons_erase hc₂m).symm
      have hs₂c : s₂.card = 1 := by rw [hs₂, Multiset.card_cons] at hs₁c; omega
      have hs₂ne : s₂ ≠ 0 := Multiset.card_pos.mp (by omega)
      obtain ⟨c₃, hc₃m⟩ := Multiset.exists_mem_of_ne_zero hs₂ne
      let s₃ := s₂.erase c₃
      have hs₃ : s₂ = c₃ ::ₘ s₃ := (Multiset.cons_erase hc₃m).symm
      have hs₃0 : s₃ = 0 := Multiset.card_eq_zero.mp (by rw [hs₃, Multiset.card_cons] at hs₂c; omega)
      have hprod := hs.eq_prod_roots_of_monic hmonic
      rw [hs₁, hs₂, hs₃, hs₃0] at hprod
      simp only [Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons, Multiset.prod_zero,
        mul_one] at hprod
      have heval1 := congrArg (Polynomial.eval c₁) hprod
      have hc₁ : c₁ ^ 3 + c₁ + 1 = 0 := by simpa using heval1
      have hcoeff2 := congrArg (fun q ↦ q.coeff 2) hprod
      have hcoeff1 := congrArg (fun q ↦ q.coeff 1) hprod
      have hcoeff0 := congrArg (fun q ↦ q.coeff 0) hprod
      have hpoly_exp : (X - C c₁) * ((X - C c₂) * (X - C c₃)) =
          X ^ 3 + C (-(c₁ + c₂ + c₃)) * X ^ 2 +
            C (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) * X + C (-(c₁ * c₂ * c₃)) := by
        simp only [map_neg, map_add, map_mul]
        ring
      rw [hpoly_exp] at hcoeff2 hcoeff1 hcoeff0
      have hs1 : c₁ + c₂ + c₃ = 0 := by
        simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, coeff_one] at hcoeff2
        norm_num at hcoeff2
        linear_combination hcoeff2
      have hs2 : c₁ * c₂ + c₁ * c₃ + c₂ * c₃ = 1 := by
        simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, coeff_one] at hcoeff1
        norm_num at hcoeff1
        linear_combination -hcoeff1
      have hs3 : c₁ * c₂ * c₃ = -1 := by
        simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, coeff_one] at hcoeff0
        norm_num at hcoeff0
        linear_combination hcoeff0
      refine ⟨⟨(c₁ - c₂) * (c₁ - c₃) * (c₂ - c₃), ?_⟩, c₁, hc₁⟩
      linear_combination (-(c₁ + c₂ + c₃) * (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) ^ 2 +
          4 * (c₁ + c₂ + c₃) ^ 2 * (c₁ * c₂ * c₃) - 18 * (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) * (c₁ * c₂ * c₃)) * hs1
        + (4 * (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) ^ 2 + 4 * (c₁ * c₂ + c₁ * c₃ + c₂ * c₃) + 4) * hs2
        + (27 * (c₁ * c₂ * c₃) - 27) * hs3
    · rintro ⟨⟨s, hs⟩, c, hc⟩
      have hdisc_id : (3 * c ^ 2 + 1) ^ 2 * (-3 * c ^ 2 - 4) = -31 := by
        linear_combination -27 * (c ^ 3 + c - 1) * hc
      have hderiv_ne : 3 * c ^ 2 + 1 ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow (by decide), zero_mul] at hdisc_id
        exact h31ne (neg_eq_zero.mp hdisc_id.symm)
      let t : ZMod p := s * (3 * c ^ 2 + 1)⁻¹
      have ht2 : t ^ 2 = -3 * c ^ 2 - 4 := by
        dsimp [t]
        rw [mul_pow, inv_pow, sq, ← hs, ← hdisc_id]
        field_simp [hderiv_ne]
      let c₂ : ZMod p := (-c + t) * (2 : ZMod p)⁻¹
      let c₃ : ZMod p := (-c - t) * (2 : ZMod p)⁻¹
      have hsum : c₂ + c₃ = -c := by
        dsimp [c₂, c₃]
        have : (-c + t) * (2 : ZMod p)⁻¹ + (-c - t) * (2 : ZMod p)⁻¹ = -c * (2 * (2 : ZMod p)⁻¹) := by
          ring
        rw [this, mul_inv_cancel₀ h2ne, mul_one]
      have hmul : c₂ * c₃ = c ^ 2 + 1 := by
        dsimp [c₂, c₃]
        have h4 : (4 : ZMod p) ≠ 0 := by
          rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2ne h2ne
        have h1 : ((-c + t) * (2 : ZMod p)⁻¹) * ((-c - t) * (2 : ZMod p)⁻¹) =
            (c ^ 2 - t ^ 2) * (4 : ZMod p)⁻¹ := by
          rw [show (4 : ZMod p) = 2 * 2 by norm_num, mul_inv]
          ring
        rw [h1, ht2]
        have h2 : c ^ 2 - (-3 * c ^ 2 - 4) = (c ^ 2 + 1) * 4 := by ring
        rw [h2, mul_assoc, mul_inv_cancel₀ h4, mul_one]
      have hfac : (X ^ 3 + X + 1 : (ZMod p)[X]) = (X - C c) * (X - C c₂) * (X - C c₃) := by
        have hCc : C c ^ 3 + C c + 1 = 0 := by
          rw [← map_pow, ← map_add, ← map_one C, ← map_add, hc, map_zero]
        have hCs : C c₂ + C c₃ = -C c := by rw [← map_add, hsum, map_neg]
        have hCm : C c₂ * C c₃ = C c ^ 2 + 1 := by
          rw [← map_mul, hmul, map_add, map_pow, map_one]
        linear_combination hCc + (X ^ 2 - X * C c) * hCs - (X - C c) * hCm
      rw [hfac]
      exact ((Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)).mul
        (Polynomial.Splits.X_sub_C _)

/-! ### Prime-splitting to quadratic-form bridges for `x² + 27 y²` and `x² + 31 y²` -/

/-- Coordinate basis `𝓞 K = ℤ[ω]` and norm formula `N(u + v ω) = u² - uv + v²` for any quadratic
field `K = ℚ(ω)` with `minpoly ℤ ω = X² + X + 1`. -/
private theorem eisenstein_coords_and_norm
    (K : Type) [Field K] [NumberField K]
    (ω : 𝓞 K) (hminK : minpoly ℤ ω = X ^ 2 + X + 1) (hgenK : Algebra.adjoin ℚ {(ω : K)} = ⊤)
    (hKdeg : Module.finrank ℚ K = 2) :
    (ω ^ 2 + ω + 1 = 0) ∧
    (∀ z : 𝓞 K, ∃ u v : ℤ, z = algebraMap ℤ (𝓞 K) u + algebraMap ℤ (𝓞 K) v * ω) ∧
    (∀ u v : ℤ,
      Algebra.norm ℤ (algebraMap ℤ (𝓞 K) u + algebraMap ℤ (𝓞 K) v * ω) =
        u ^ 2 - u * v + v ^ 2) := by
  classical
  have hω2 : ω ^ 2 + ω + 1 = 0 := by
    have h0 := minpoly.aeval ℤ ω
    rw [hminK] at h0
    simpa only [map_add, map_pow, aeval_X, map_one] using h0
  have hadj_top : Algebra.adjoin ℤ {ω} = ⊤ := by
    let t : TauCeti.NumberField.IntegralPrimitiveElement K := ⟨ω, hgenK⟩
    have hdiscr_min : (minpoly ℤ t.1).discr = -3 := by
      change (minpoly ℤ ω).discr = -3
      rw [hminK, Polynomial.discr_of_degree_eq_two (by compute_degree <;> norm_num [coeff_one])]
      simp only [coeff_add, coeff_X_pow, coeff_X, coeff_one]
      norm_num
    have hsf3 : Squarefree (-3 : ℤ) :=
      Int.squarefree_natAbs.mp (by norm_num : Nat.Prime 3).squarefree
    have hidx : t.index = 1 :=
      t.index_eq_one_of_squarefree_discr (hdiscr_min.symm ▸ hsf3)
    exact (TauCeti.NumberField.IntegralPrimitiveElement.index_eq_one_iff t).mp hidx
  have hcoords : ∀ z : 𝓞 K, ∃ u v : ℤ,
      z = algebraMap ℤ (𝓞 K) u + algebraMap ℤ (𝓞 K) v * ω := by
    intro z
    have hz : z ∈ Algebra.adjoin ℤ {ω} := by rw [hadj_top]; trivial
    refine Algebra.adjoin_induction
      (p := fun w _ ↦ ∃ u v : ℤ, w = algebraMap ℤ (𝓞 K) u + algebraMap ℤ (𝓞 K) v * ω)
      (fun w hw ↦ by rw [Set.mem_singleton_iff.mp hw]; exact ⟨0, 1, by simp⟩)
      (fun u ↦ ⟨u, 0, by simp⟩)
      (fun _ _ _ _ ⟨u, v, hu⟩ ⟨u', v', hv⟩ ↦ ⟨u + u', v + v', by rw [hu, hv]; simp; ring⟩)
      (fun _ _ _ _ ⟨u, v, hu⟩ ⟨u', v', hv⟩ ↦
        ⟨u * u' - v * v', u * v' + v * u' - v * v', by
          rw [hu, hv]; simp only [map_sub, map_add, map_mul]
          linear_combination algebraMap ℤ (𝓞 K) v * algebraMap ℤ (𝓞 K) v' * hω2⟩) hz
  have hnorm_uv : ∀ u v : ℤ,
      Algebra.norm ℤ (algebraMap ℤ (𝓞 K) u + algebraMap ℤ (𝓞 K) v * ω) =
        u ^ 2 - u * v + v ^ 2 := by
    intro u v
    have hKgal : IsGalois ℚ K := by
      have : Algebra.IsQuadraticExtension ℚ K := ⟨hKdeg⟩
      exact Algebra.IsQuadraticExtension.isGalois ℚ K
    let pbK : PowerBasis ℚ K := PowerBasis.ofAdjoinEqTop' ω.isIntegral_coe.tower_top hgenK
    have hpbK_gen : pbK.gen = (ω : K) := PowerBasis.ofAdjoinEqTop'_gen _ _
    have hminQ : minpoly ℚ (ω : K) = X ^ 2 + X + 1 := by
      have h1 := minpoly.isIntegrallyClosed_eq_field_fractions (R := ℤ) ℚ K ω.isIntegral
      rw [hminK] at h1
      simpa using h1
    have hωK2 : (ω : K) ^ 2 + (ω : K) + 1 = 0 := by
      have h := congrArg (algebraMap (𝓞 K) K) hω2
      simpa using h
    have hconj_root : aeval (-1 - (ω : K)) (minpoly ℚ pbK.gen) = 0 := by
      rw [hpbK_gen, hminQ]
      simp only [map_add, map_pow, aeval_X, map_one]
      linear_combination hωK2
    let σHom : K →ₐ[ℚ] K := pbK.lift (-1 - (ω : K)) hconj_root
    let σ : Gal(K/ℚ) := AlgEquiv.ofBijective σHom ⟨σHom.injective,
      LinearMap.surjective_of_injective (f := σHom.toLinearMap) σHom.injective⟩
    have hσω : σ (ω : K) = -1 - (ω : K) := by
      change σHom (ω : K) = -1 - (ω : K)
      conv_lhs => rw [← hpbK_gen]
      exact pbK.lift_gen (-1 - (ω : K)) hconj_root
    have hσ_ne1 : σ ≠ 1 := by
      intro h1
      have hval : (ω : K) = -1 - (ω : K) := by
        have := congrArg (fun τ : Gal(K/ℚ) ↦ τ (ω : K)) h1
        simpa [hσω] using this.symm
      have h2ω : 2 * (ω : K) = -1 := by linear_combination hval
      have hcontra : (3 : K) = 0 := by linear_combination 4 * hωK2 - (2 * (ω : K) + 1) * h2ω
      norm_num at hcontra
    have hcardG : Fintype.card Gal(K/ℚ) = 2 := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ K, hKdeg]
    have huniv : (Finset.univ : Finset Gal(K/ℚ)) = {1, σ} := by
      apply Finset.eq_of_subset_of_card_le
      · intro τ _
        have : τ ∈ ({1, σ} : Finset Gal(K/ℚ)) := by
          by_contra hnot
          have h3 : ({1, σ, τ} : Finset Gal(K/ℚ)).card = 3 := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            rw [Finset.card_insert_of_notMem, Finset.card_pair]
            · exact fun h ↦ hnot.2 h.symm
            · simp [hσ_ne1.symm, Ne.symm hnot.1]
          have hle : ({1, σ, τ} : Finset Gal(K/ℚ)).card ≤ Fintype.card Gal(K/ℚ) :=
            Finset.card_le_univ _
          omega
        exact this
      · rw [Finset.card_univ, hcardG, Finset.card_pair hσ_ne1.symm]
    apply Int.cast_injective (α := ℚ)
    rw [Algebra.coe_norm_int]
    have hprod := Algebra.norm_eq_prod_automorphisms ℚ ((algebraMap ℤ (𝓞 K) u +
      algebraMap ℤ (𝓞 K) v * ω : 𝓞 K) : K)
    apply (algebraMap ℚ K).injective
    rw [hprod, huniv, Finset.prod_pair hσ_ne1.symm]
    simp only [AlgEquiv.one_apply, map_add, map_mul, RingOfIntegers.coe_eq_algebraMap,
      eq_intCast, map_intCast, hσω]
    push_cast
    linear_combination -((v : ℤ) : K) ^ 2 * hωK2
  exact ⟨hω2, hcoords, hnorm_uv⟩

/-- In `K = ℚ(ω)` with `minpoly ℤ ω = X² + X + 1`, for every prime `p ≠ 2, 3`, `p = x² + 27 y²`
iff `p` splits completely in `ringClassField (intAddMulOrder K 6)`. -/
theorem rep_twenty_seven_iff_ncard_primesOver_ringClassField
    (K : Type) [Field K] [NumberField K]
    (ω : 𝓞 K) (hminK : minpoly ℤ ω = X ^ 2 + X + 1) (hgenK : Algebra.adjoin ℚ {(ω : K)} = ⊤)
    (hKdeg : Module.finrank ℚ K = 2)
    (hpic3 : Nat.card (Pic (intAddMulOrder K 6)) = 3)
    (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    (∃ x y : ℤ, (p : ℤ) = x ^ 2 + 27 * y ^ 2) ↔
      ((Ideal.span {(p : ℤ)}).primesOver
        (𝓞 (ringClassField (intAddMulOrder K 6)))).ncard = 6 := by
  classical
  let O₆ : NumberFieldOrder K := intAddMulOrder K 6
  let H := ringClassField O₆
  obtain ⟨hω2, hcoords, hnorm_uv⟩ := eisenstein_coords_and_norm K ω hminK hgenK hKdeg
  -- Membership in `O₆.toRingOfIntegers`: `β ∈ O₆ ↔ ∃ a b : ℤ, β = a + 6 * b * ω`.
  have hmem_O₆ : ∀ β : 𝓞 K, β ∈ O₆.toRingOfIntegers ↔
      ∃ a b : ℤ, β = algebraMap ℤ (𝓞 K) a + algebraMap ℤ (𝓞 K) (6 * b) * ω := by
    intro β
    change β ∈ (intAddMulOrder K 6).toRingOfIntegers ↔ _
    rw [NumberFieldOrder.mem_toRingOfIntegers_intAddMulOrder]
    constructor
    · rintro ⟨a, y, rfl⟩
      obtain ⟨u, b, rfl⟩ := hcoords y
      refine ⟨a + 6 * u, b, ?_⟩
      simp only [map_add, map_mul, map_ofNat, eq_intCast]
      ring
    · rintro ⟨a, b, rfl⟩
      refine ⟨a, algebraMap ℤ (𝓞 K) b * ω, ?_⟩
      simp only [map_mul, map_ofNat, eq_intCast]
      ring
  -- Fibrewise prime count over `K`: `H/K` has degree `3`.
  have hHKdeg : Module.finrank K H = 3 := by
    rw [finrank_ringClassField, hpic3]
  have hS : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).Finite :=
    Algebra.QuasiFinite.finite_primesOver _
  have hT : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 H)).Finite :=
    Algebra.QuasiFinite.finite_primesOver _
  have hcardK : hS.toFinset.card ≤ 2 := by
    rw [← Set.ncard_eq_toFinset_card _ hS]
    rcases NumberField.ncard_primesOver_eq_one_or_eq_two (K := K) hKdeg p with h | h <;> omega
  have hleH : ∀ P ∈ hS.toFinset, (P.primesOver (𝓞 H)).ncard ≤ Module.finrank K H := fun P _ ↦ by
    simpa only [IsFractionRing.finrank_eq (𝓞 K) K (𝓞 H) H] using
      TauCeti.RamificationInertia.ncard_primesOver_le_finrank (S := 𝓞 H) P
  rw [Marcus.Aux.ch8_x58.ncard_primesOver_eq_sum _ hS hT, show (6 : ℕ) = 2 * Module.finrank K H by
      omega,
    Marcus.Aux.ch8_x58.sum_eq_two_mul_iff _ _ _ (by omega) hcardK hleH,
    ← Set.ncard_eq_toFinset_card _ hS]
  have hmem_p : ∀ Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      ((p : ℕ) : 𝓞 K) ∈ Q ∧ Q ≠ ⊥ ∧ Q.IsMaximal := by
    intro Q ⟨hQp, hQl⟩
    have hpQ : ((p : ℕ) : 𝓞 K) ∈ Q := by
      have h : (p : ℤ) ∈ Q.under ℤ := hQl.over ▸ Ideal.mem_span_singleton_self (p : ℤ)
      simpa [Ideal.mem_comap] using h
    have hbot : Q ≠ ⊥ := fun h0 ↦ hp.out.ne_zero (by
      have hp0 : ((p : ℕ) : 𝓞 K) = 0 := by rw [h0] at hpQ; exact hpQ
      exact_mod_cast hp0)
    exact ⟨hpQ, hbot, hQp.isMaximal hbot⟩
  -- Every prime `P` of `𝓞 K` above `p` is coprime to `O₆.conductor = (6)`.
  have hP_coprime : ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
      P ∈ integralIdealsPrimeTo O₆.conductorModulus := by
    intro P hP
    obtain ⟨hpP, hPbot, hPmax⟩ := hmem_p P hP
    rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff]
    refine ⟨hPbot, fun v hv hvp ↦ ?_⟩
    rw [Modulus.mem_support_iff, NumberFieldOrder.conductorModulus_finitePart] at hv
    have hcond : O₆.conductor = Ideal.span {((6 : ℕ) : 𝓞 K)} :=
      NumberFieldOrder.conductor_intAddMulOrder hKdeg 6
    have hv6 : v.asIdeal ∣ Ideal.span {((6 : ℕ) : 𝓞 K)} := hcond ▸ hv
    have hv_eq : v.asIdeal = P := hPmax.eq_of_le v.isPrime.ne_top (Ideal.le_of_dvd hvp) |>.symm
    have h6P : ((6 : ℕ) : 𝓞 K) ∈ P := by
      rw [← hv_eq]
      exact Ideal.le_of_dvd hv6 (Ideal.mem_span_singleton_self _)
    have hcop : IsCoprime (p : ℤ) 6 := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have h1 : Nat.Coprime p 2 := (hp.out.coprime_iff_not_dvd).mpr fun h ↦
        hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h)
      have h2 : Nat.Coprime p 3 := (hp.out.coprime_iff_not_dvd).mpr fun h ↦
        hp3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp h)
      have h6 : Nat.Coprime p 6 := h1.mul_right h2
      rw [show (6 : ℤ) = ((6 : ℕ) : ℤ) by rfl, Int.gcd_natCast_natCast]
      exact h6
    obtain ⟨a, b, hab⟩ := hcop
    have h1P : (1 : 𝓞 K) ∈ P := by
      have h := congrArg (algebraMap ℤ (𝓞 K)) hab
      simp only [map_add, map_mul, map_one, eq_intCast, Int.cast_natCast, Int.cast_ofNat] at h
      rw [← h]
      exact P.add_mem (P.mul_mem_left _ hpP) (P.mul_mem_left _ h6P)
    exact hP.1.ne_top (Ideal.eq_top_of_isUnit_mem P h1P isUnit_one)
  -- Translate the fibre condition via `ncard_primesOver_ringClassField_eq_finrank_iff`.
  have hiff : (∀ P ∈ hS.toFinset, (P.primesOver (𝓞 H)).ncard = Module.finrank K H) ↔
      ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K),
        ∃ β ∈ O₆.toRingOfIntegers, P = Ideal.span {β} := by
    refine forall_congr' fun P ↦ ?_
    rw [Set.Finite.mem_toFinset]
    refine ⟨fun h hP ↦ ?_, fun h hP ↦ ?_⟩
    · have : P.IsMaximal := (hmem_p P hP).2.2
      let J : integralIdealsPrimeTo O₆.conductorModulus := ⟨P, hP_coprime P hP⟩
      exact (ncard_primesOver_ringClassField_eq_finrank_iff O₆ J).mp (h hP)
    · have : P.IsMaximal := (hmem_p P hP).2.2
      let J : integralIdealsPrimeTo O₆.conductorModulus := ⟨P, hP_coprime P hP⟩
      exact (ncard_primesOver_ringClassField_eq_finrank_iff O₆ J).mpr (h hP)
  rw [hiff]
  constructor
  · -- `p = x² + 27 y²` → two distinct primes `(α), (β)` generated in `O₆`.
    rintro ⟨x, y, hxy⟩
    let α : 𝓞 K := algebraMap ℤ (𝓞 K) (x + 3 * y) + algebraMap ℤ (𝓞 K) (6 * y) * ω
    let β : 𝓞 K := algebraMap ℤ (𝓞 K) (x - 3 * y) + algebraMap ℤ (𝓞 K) (-6 * y) * ω
    have hαO : α ∈ O₆.toRingOfIntegers := (hmem_O₆ α).mpr ⟨x + 3 * y, y, rfl⟩
    have hβO : β ∈ O₆.toRingOfIntegers := (hmem_O₆ β).mpr ⟨x - 3 * y, -y, by
      dsimp only [β]
      have h6y : (6 : ℤ) * -y = -6 * y := by ring
      rw [h6y]⟩
    have hNα : Algebra.norm ℤ α = p := by
      rw [hnorm_uv]; linear_combination -hxy
    have hNβ : Algebra.norm ℤ β = p := by
      rw [hnorm_uv]; linear_combination -hxy
    have hαβ : α * β = ((p : ℕ) : 𝓞 K) := by
      have hp_eq : ((p : ℕ) : 𝓞 K) = algebraMap ℤ (𝓞 K) (x ^ 2 + 27 * y ^ 2) := by
        rw [← hxy]; simp
      rw [hp_eq]
      dsimp only [α, β]
      simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
      linear_combination (-36 * (algebraMap ℤ (𝓞 K) y) ^ 2) * hω2
    have hspan_mem : ∀ γ : 𝓞 K, Algebra.norm ℤ γ = p → ((p : ℕ) : 𝓞 K) ∈ Ideal.span {γ} →
        Ideal.span {γ} ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := by
      intro γ hN hpγ
      have habs : (Ideal.span {γ}).absNorm = p := by
        rw [Ideal.absNorm_span_singleton, hN, Int.natAbs_natCast]
      have hprime : (Ideal.span {γ}).IsPrime := Ideal.isPrime_of_irreducible_absNorm (habs ▸ hp.out)
      refine ⟨hprime, ⟨?_⟩⟩
      have hmax : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp.out).irreducible
      refine hmax.eq_of_le (Ideal.IsPrime.under ℤ (Ideal.span {γ})).ne_top ?_
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
      simpa using hpγ
    have hPα := hspan_mem α hNα (by rw [← hαβ]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
    have hPβ := hspan_mem β hNβ (by rw [← hαβ]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
    have hne : Ideal.span {α} ≠ Ideal.span {β} := by
      intro heq
      have hdβ : α ∣ β := Ideal.mem_span_singleton.mp (heq ▸ Ideal.mem_span_singleton_self β)
      have hsum : α + β = algebraMap ℤ (𝓞 K) (2 * x) + algebraMap ℤ (𝓞 K) 0 * ω := by
        dsimp only [α, β]; simp only [map_add, map_sub, map_mul, map_neg, map_zero, map_ofNat]; ring
      have hdif : α - β = algebraMap ℤ (𝓞 K) (6 * y) + algebraMap ℤ (𝓞 K) (12 * y) * ω := by
        dsimp only [α, β]; simp only [map_add, map_sub, map_mul, map_neg, map_ofNat]; ring
      have h1 := map_dvd (Algebra.norm ℤ) (dvd_add (dvd_refl α) hdβ)
      have h2 := map_dvd (Algebra.norm ℤ) (dvd_sub (dvd_refl α) hdβ)
      rw [hNα, hsum, hnorm_uv] at h1
      rw [hNα, hdif, hnorm_uv] at h2
      have hp4 : ¬ (p : ℤ) ∣ 4 := fun h ↦ hp2 <| by
        have h2d : (p : ℤ) ∣ 2 := hpZ.dvd_of_dvd_pow (n := 2) (by norm_num [h])
        exact (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (Int.natCast_dvd_natCast.mp h2d)
      have hp3Z : ¬ (p : ℤ) ∣ 3 := fun h ↦ hp3 <|
        (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp (Int.natCast_dvd_natCast.mp h)
      have hx : (p : ℤ) ∣ x := by
        have : (p : ℤ) ∣ 4 * x ^ 2 := by convert h1 using 1; ring
        exact (hpZ.dvd_or_dvd this).elim (fun h ↦ absurd h hp4) hpZ.dvd_of_dvd_pow
      have hy : (p : ℤ) ∣ y := by
        have : (p : ℤ) ∣ 4 * 27 * y ^ 2 := by convert h2 using 1; ring
        rcases hpZ.dvd_or_dvd this with h | h
        · rcases hpZ.dvd_or_dvd h with h | h
          · exact absurd h hp4
          · exact absurd (hpZ.dvd_of_dvd_pow (n := 3) (by convert h using 1; norm_num)) hp3Z
        · exact hpZ.dvd_of_dvd_pow h
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      have hp1 : (p : ℤ) * 1 = (p : ℤ) * ((p : ℤ) * (u ^ 2 + 27 * v ^ 2)) := by
        rw [mul_one]; nth_rw 1 [hxy]; ring
      exact hpZ.not_isUnit (isUnit_of_dvd_one ⟨_, mul_left_cancel₀ hpZ.ne_zero hp1⟩)
    have hsub : ({Ideal.span {α}, Ideal.span {β}} : Set (Ideal (𝓞 K))) ⊆
        (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := by
      rintro Q (rfl | rfl); exacts [hPα, hPβ]
    have hle2 : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard ≤ 2 := by
      rcases NumberField.ncard_primesOver_eq_one_or_eq_two (K := K) hKdeg p with h | h <;> omega
    have heq := Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_pair hne]; exact hle2) hS
    refine ⟨by rw [← heq, Set.ncard_pair hne], fun P hP ↦ ?_⟩
    rw [← heq] at hP
    rcases hP with rfl | rfl
    exacts [⟨α, hαO, rfl⟩, ⟨β, hβO, rfl⟩]
  · -- Two primes over `p` in `K`, each generated by some `β ∈ O₆` → `p = x² + 27 y²`.
    rintro ⟨hT2, hgenO⟩
    obtain ⟨P, P', hne, hPP⟩ := Set.ncard_eq_two.mp hT2
    have hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := hPP ▸ Set.mem_insert _ _
    have hP' : P' ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := by
      rw [hPP]; exact Set.mem_insert_of_mem _ rfl
    obtain ⟨hpP, -, hPm⟩ := hmem_p P hP
    obtain ⟨hpP', -, hPm'⟩ := hmem_p P' hP'
    have hcop : IsCoprime P P' :=
      Ideal.isCoprime_iff_sup_eq.mpr (Ideal.IsMaximal.coprime_of_ne hPm hPm' hne)
    have hdvd : P * P' ∣ Ideal.span {((p : ℕ) : 𝓞 K)} :=
      hcop.mul_dvd (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hpP))
        (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hpP'))
    have hnp : (Ideal.span {((p : ℕ) : 𝓞 K)}).absNorm = p ^ 2 := by
      rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank K, hKdeg]
    have habs := map_dvd Ideal.absNorm hdvd
    rw [map_mul, hnp] at habs
    have h1 : P.absNorm ≠ 1 := fun h ↦ hPm.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    have h1' : P'.absNorm ≠ 1 := fun h ↦ hPm'.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp.out).mp (dvd_of_mul_right_dvd habs)
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp.out).mp (dvd_of_mul_left_dvd habs)
    rw [hi, hj, ← pow_add, Nat.pow_dvd_pow_iff_le_right hp.out.one_lt] at habs
    have hi0 : i ≠ 0 := by rintro rfl; exact h1 (by rw [hi, pow_zero])
    have hj0 : j ≠ 0 := by rintro rfl; exact h1' (by rw [hj, pow_zero])
    have hNP : P.absNorm = p := by rw [hi, show i = 1 by omega, pow_one]
    obtain ⟨β, hβO, rfl⟩ := hgenO P hP
    obtain ⟨a, b, rfl⟩ := (hmem_O₆ β).mp hβO
    rw [Ideal.absNorm_span_singleton, hnorm_uv] at hNP
    refine ⟨a - 3 * b, b, ?_⟩
    have hid : a ^ 2 - a * (6 * b) + (6 * b) ^ 2 = (a - 3 * b) ^ 2 + 27 * b ^ 2 := by ring
    have hnn : 0 ≤ (a - 3 * b) ^ 2 + 27 * b ^ 2 := by positivity
    rw [hid] at hNP
    rw [← hNP, Int.natCast_natAbs, abs_of_nonneg hnn]

/-- In `K₀ = ℚ(√-31)` (with `classNumber K₀ = 3`), for every odd prime `p ≠ 31`,
`p = x² + 31 y²` iff `p` splits completely in `hilbertClassField K₀`. -/
theorem rep_thirty_one_iff_ncard_primesOver_hilbertClassField
    (d : ℤ) (hd : d = -31) [Fact (¬ IsSquare (d : ℚ))]
    (hKh : NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 3)
    (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp31 : p ≠ 31) :
    (∃ x y : ℤ, (p : ℤ) = x ^ 2 + 31 * y ^ 2) ↔
      ((Ideal.span {(p : ℤ)}).primesOver
        (𝓞 (hilbertClassField (QuadraticAlgebra ℚ (d : ℚ) 0)))).ncard = 6 := by
  classical
  subst hd
  have _ : Fact (¬ IsSquare (-31 : ℤ)) := ⟨Aux.ch8_x59_cubic31.neg31_not_isSquare⟩
  let K₀ := QuadraticAlgebra ℚ ((-31 : ℤ) : ℚ) 0
  let H := hilbertClassField K₀
  have hKdeg : Module.finrank ℚ K₀ = 2 := QuadraticAlgebra.finrank_eq_two ((-31 : ℤ) : ℚ) 0
  have hHKdeg : Module.finrank K₀ H = 3 := by
    rw [finrank_hilbertClassField]
    exact hKh
  let eH := QuadraticAlgebra.ringOfIntegersEquivHalf (d := -31)
    Aux.ch8_x59_cubic31.neg31_squarefree (by norm_num)
  have hnorm_half : ∀ z : QuadraticAlgebra ℤ (((-31 : ℤ) - 1) / 4) 1,
      Algebra.norm ℤ (eH.symm z) = z.re ^ 2 + z.re * z.im + 8 * z.im ^ 2 := by
    intro z
    have h := QuadraticAlgebra.norm_ringOfIntegersEquivHalf_symm (d := -31)
      Aux.ch8_x59_cubic31.neg31_squarefree (by norm_num) z
    rw [h]
    norm_num
  -- Fibrewise prime count over `K₀`.
  have hS : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K₀)).Finite :=
    Algebra.QuasiFinite.finite_primesOver _
  have hT : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 H)).Finite :=
    Algebra.QuasiFinite.finite_primesOver _
  have hcardK : hS.toFinset.card ≤ 2 := by
    rw [← Set.ncard_eq_toFinset_card _ hS]
    rcases NumberField.ncard_primesOver_eq_one_or_eq_two (K := K₀) hKdeg p with h | h <;> omega
  have hleH : ∀ P ∈ hS.toFinset, (P.primesOver (𝓞 H)).ncard ≤ Module.finrank K₀ H := fun P _ ↦ by
    simpa only [IsFractionRing.finrank_eq (𝓞 K₀) K₀ (𝓞 H) H] using
      TauCeti.RamificationInertia.ncard_primesOver_le_finrank (S := 𝓞 H) P
  rw [Marcus.Aux.ch8_x58.ncard_primesOver_eq_sum _ hS hT,
    show (6 : ℕ) = 2 * Module.finrank K₀ H by omega,
    Marcus.Aux.ch8_x58.sum_eq_two_mul_iff _ _ _ (by omega) hcardK hleH,
    ← Set.ncard_eq_toFinset_card _ hS]
  have hmem_p : ∀ Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K₀),
      ((p : ℕ) : 𝓞 K₀) ∈ Q ∧ Q ≠ ⊥ ∧ Q.IsMaximal := by
    intro Q ⟨hQp, hQl⟩
    have hpQ : ((p : ℕ) : 𝓞 K₀) ∈ Q := by
      have h : (p : ℤ) ∈ Q.under ℤ := hQl.over ▸ Ideal.mem_span_singleton_self (p : ℤ)
      simpa [Ideal.mem_comap] using h
    have hbot : Q ≠ ⊥ := fun h0 ↦ hp.out.ne_zero (by
      have hp0 : ((p : ℕ) : 𝓞 K₀) = 0 := by rw [h0] at hpQ; exact hpQ
      exact_mod_cast hp0)
    exact ⟨hpQ, hbot, hQp.isMaximal hbot⟩
  have hiff : (∀ P ∈ hS.toFinset, (P.primesOver (𝓞 H)).ncard = Module.finrank K₀ H) ↔
      ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K₀), ∃ α : 𝓞 K₀, P = Ideal.span {α} := by
    refine forall_congr' fun P ↦ ?_
    rw [Set.Finite.mem_toFinset]
    refine ⟨fun h hP ↦ ?_, fun h hP ↦ ?_⟩
    · have : P.IsPrime := hP.1
      exact (ncard_primesOver_hilbertClassField_eq_finrank_iff K₀ P (hmem_p P hP).2.1).mp (h hP)
    · have : P.IsPrime := hP.1
      exact (ncard_primesOver_hilbertClassField_eq_finrank_iff K₀ P (hmem_p P hP).2.1).mpr (h hP)
  rw [hiff]
  constructor
  · -- `p = x² + 31 y²` → two distinct principal primes `((x - y) + 2y ω₃₁)` and `((x + y) - 2y ω₃₁)`.
    rintro ⟨x, y, hxy⟩
    let α : 𝓞 K₀ := eH.symm ⟨x - y, 2 * y⟩
    let β : 𝓞 K₀ := eH.symm ⟨x + y, -2 * y⟩
    have hNα : Algebra.norm ℤ α = p := by
      rw [hnorm_half]; linear_combination -hxy
    have hNβ : Algebra.norm ℤ β = p := by
      rw [hnorm_half]; linear_combination -hxy
    have hαβ : α * β = ((p : ℕ) : 𝓞 K₀) := by
      apply eH.injective
      rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, map_natCast]
      ext
      · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_natCast]
        norm_num
        linear_combination -hxy
      · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_natCast]
        ring
    have hspan_mem : ∀ γ : 𝓞 K₀, Algebra.norm ℤ γ = p → ((p : ℕ) : 𝓞 K₀) ∈ Ideal.span {γ} →
        Ideal.span {γ} ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K₀) := by
      intro γ hN hpγ
      have habs : (Ideal.span {γ}).absNorm = p := by
        rw [Ideal.absNorm_span_singleton, hN, Int.natAbs_natCast]
      have hprime : (Ideal.span {γ}).IsPrime := Ideal.isPrime_of_irreducible_absNorm (habs ▸ hp.out)
      refine ⟨hprime, ⟨?_⟩⟩
      have hmax : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp.out).irreducible
      refine hmax.eq_of_le (Ideal.IsPrime.under ℤ (Ideal.span {γ})).ne_top ?_
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
      simpa using hpγ
    have hPα := hspan_mem α hNα (by rw [← hαβ]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
    have hPβ := hspan_mem β hNβ (by rw [← hαβ]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
    have hne : Ideal.span {α} ≠ Ideal.span {β} := by
      intro heq
      have hdβ : α ∣ β := Ideal.mem_span_singleton.mp (heq ▸ Ideal.mem_span_singleton_self β)
      have hsum : α + β = eH.symm ⟨2 * x, 0⟩ := by
        apply eH.injective; rw [map_add]; simp only [α, β, AlgEquiv.apply_symm_apply]
        ext <;> simp
        ring
      have hdif : α - β = eH.symm ⟨-2 * y, 4 * y⟩ := by
        apply eH.injective; rw [map_sub]; simp only [α, β, AlgEquiv.apply_symm_apply]
        ext <;> simp <;> ring
      have h1 := map_dvd (Algebra.norm ℤ) (dvd_add (dvd_refl α) hdβ)
      have h2 := map_dvd (Algebra.norm ℤ) (dvd_sub (dvd_refl α) hdβ)
      rw [hNα, hsum, hnorm_half] at h1
      rw [hNα, hdif, hnorm_half] at h2
      have hp4 : ¬ (p : ℤ) ∣ 4 := fun h ↦ hp2 <| by
        have h2d : (p : ℤ) ∣ 2 := hpZ.dvd_of_dvd_pow (n := 2) (by norm_num [h])
        exact (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (Int.natCast_dvd_natCast.mp h2d)
      have hp31Z : ¬ (p : ℤ) ∣ 31 := fun h ↦ hp31 <|
        (Nat.prime_dvd_prime_iff_eq hp.out (by decide : Nat.Prime 31)).mp
          (Int.natCast_dvd_natCast.mp h)
      have hx : (p : ℤ) ∣ x := by
        have : (p : ℤ) ∣ 4 * x ^ 2 := by convert h1 using 1; ring
        exact (hpZ.dvd_or_dvd this).elim (fun h ↦ absurd h hp4) hpZ.dvd_of_dvd_pow
      have hy : (p : ℤ) ∣ y := by
        have : (p : ℤ) ∣ 4 * 31 * y ^ 2 := by convert h2 using 1; ring
        rcases hpZ.dvd_or_dvd this with h | h
        · rcases hpZ.dvd_or_dvd h with h | h
          · exact absurd h hp4
          · exact absurd h hp31Z
        · exact hpZ.dvd_of_dvd_pow h
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      have hp1 : (p : ℤ) * 1 = (p : ℤ) * ((p : ℤ) * (u ^ 2 + 31 * v ^ 2)) := by
        rw [mul_one]; nth_rw 1 [hxy]; ring
      exact hpZ.not_isUnit (isUnit_of_dvd_one ⟨_, mul_left_cancel₀ hpZ.ne_zero hp1⟩)
    have hsub : ({Ideal.span {α}, Ideal.span {β}} : Set (Ideal (𝓞 K₀))) ⊆
        (Ideal.span {(p : ℤ)}).primesOver (𝓞 K₀) := by
      rintro Q (rfl | rfl); exacts [hPα, hPβ]
    have hle2 : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K₀)).ncard ≤ 2 := by
      rcases NumberField.ncard_primesOver_eq_one_or_eq_two (K := K₀) hKdeg p with h | h <;> omega
    have heq := Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_pair hne]; exact hle2) hS
    refine ⟨by rw [← heq, Set.ncard_pair hne], fun P hP ↦ ?_⟩
    rw [← heq] at hP
    rcases hP with rfl | rfl
    exacts [⟨α, rfl⟩, ⟨β, rfl⟩]
  · -- Two principal primes over `p` in `K₀` → `p = a² + ab + 8b²`, with `p` odd forcing `b` even,
    -- hence `p = (a + b/2)² + 31 (b/2)²`.
    rintro ⟨hT2, hprin⟩
    obtain ⟨P, P', hne, hPP⟩ := Set.ncard_eq_two.mp hT2
    have hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K₀) := hPP ▸ Set.mem_insert _ _
    have hP' : P' ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K₀) := by
      rw [hPP]; exact Set.mem_insert_of_mem _ rfl
    obtain ⟨hpP, -, hPm⟩ := hmem_p P hP
    obtain ⟨hpP', -, hPm'⟩ := hmem_p P' hP'
    have hcop : IsCoprime P P' :=
      Ideal.isCoprime_iff_sup_eq.mpr (Ideal.IsMaximal.coprime_of_ne hPm hPm' hne)
    have hdvd : P * P' ∣ Ideal.span {((p : ℕ) : 𝓞 K₀)} :=
      hcop.mul_dvd (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hpP))
        (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hpP'))
    have hnp : (Ideal.span {((p : ℕ) : 𝓞 K₀)}).absNorm = p ^ 2 := by
      rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank K₀, hKdeg]
    have habs := map_dvd Ideal.absNorm hdvd
    rw [map_mul, hnp] at habs
    have h1 : P.absNorm ≠ 1 := fun h ↦ hPm.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    have h1' : P'.absNorm ≠ 1 := fun h ↦ hPm'.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp.out).mp (dvd_of_mul_right_dvd habs)
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp.out).mp (dvd_of_mul_left_dvd habs)
    rw [hi, hj, ← pow_add, Nat.pow_dvd_pow_iff_le_right hp.out.one_lt] at habs
    have hi0 : i ≠ 0 := by rintro rfl; exact h1 (by rw [hi, pow_zero])
    have hj0 : j ≠ 0 := by rintro rfl; exact h1' (by rw [hj, pow_zero])
    have hNP : P.absNorm = p := by rw [hi, show i = 1 by omega, pow_one]
    obtain ⟨α, rfl⟩ := hprin P hP
    set z := eH α with hz
    have hα : α = eH.symm z := by rw [hz, AlgEquiv.symm_apply_apply]
    rw [Ideal.absNorm_span_singleton, hα, hnorm_half] at hNP
    have hpos : 0 ≤ z.re ^ 2 + z.re * z.im + 8 * z.im ^ 2 := by
      have h4 : 4 * (z.re ^ 2 + z.re * z.im + 8 * z.im ^ 2) = (2 * z.re + z.im) ^ 2 + 31 * z.im ^ 2 := by
        ring
      nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]
    have hp_eq : (p : ℤ) = z.re ^ 2 + z.re * z.im + 8 * z.im ^ 2 := by
      rw [← hNP, Int.natCast_natAbs, abs_of_nonneg hpos]
    -- Since `p` is an odd prime, `z.im` must be even (`z.re * (z.re + z.im)` is even if `z.im` is odd).
    have hp_odd : (p : ℤ) % 2 = 1 := by
      have h2 := hp.out.eq_two_or_odd
      omega
    have h_even : 2 ∣ z.im := by
      by_contra hodd
      have him1 : z.im % 2 = 1 := by omega
      obtain ⟨s, hs⟩ : ∃ s : ℤ, z.im = 2 * s + 1 := ⟨z.im / 2, by omega⟩
      have hmod2 : (z.re ^ 2 + z.re * z.im + 8 * z.im ^ 2) % 2 = 0 := by
        rcases Int.even_or_odd z.re with ⟨r, hr⟩ | ⟨r, hr⟩
        · have hev : z.re ^ 2 + z.re * z.im + 8 * z.im ^ 2 =
              2 * (2 * r ^ 2 + r * (2 * s + 1) + 4 * (2 * s + 1) ^ 2) := by
            rw [hr, hs]; ring
          omega
        · have hev : z.re ^ 2 + z.re * z.im + 8 * z.im ^ 2 =
              2 * (2 * r ^ 2 + 3 * r + 1 + (2 * r + 1) * s + 4 * (2 * s + 1) ^ 2) := by
            rw [hr, hs]; ring
          omega
      omega
    obtain ⟨y, hy⟩ := h_even
    refine ⟨z.re + y, y, ?_⟩
    rw [hp_eq, hy]
    ring

/-- If a prime `p` ramifies in a subextension `F ⊆ L` of a Galois number field `L/ℚ`, then `p`
cannot split completely in `L`. -/
theorem not_ncard_primesOver_eq_finrank_of_ramified
    (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsScalarTower ℚ F L] [IsGalois ℚ L]
    (p : ℕ) [hp : Fact p.Prime] (hram : p ∈ NumberField.ramifiedPrimes F) :
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 L)).ncard ≠ Module.finrank ℚ L := by
  intro hcard
  have : IsGaloisGroup Gal(L/ℚ) ℤ (𝓞 L) := IsGaloisGroup.of_isIntegralClosure Gal(L/ℚ) ℤ (𝓞 L) ℚ L
  have hp_prime : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.out.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp.out)
  have hp_max : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal :=
    hp_prime.isMaximal (by simp [hp.out.ne_zero])
  have hbot : ∀ Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L), MulAction.stabilizer Gal(L/ℚ) Q = ⊥ :=
    (Ideal.ncard_primesOver_eq_natCard_iff_forall_stabilizer_eq_bot Gal(L/ℚ)
      (Ideal.span {(p : ℤ)})).mp (by rw [hcard, IsGalois.card_aut_eq_finrank ℚ L])
  have hunrL : Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(p : ℤ)}) := by
    rw [Ideal.isUnramifiedIn_iff_forall_inertia_eq_bot (G := Gal(L/ℚ))]
    intro Q hQ
    exact le_bot_iff.mp ((Ideal.inertia_le_stabilizer (M := Gal(L/ℚ)) Q).trans (hbot Q hQ).le)
  apply hram.2
  intro P hPp hPl
  exact TauCeti.RamificationInertia.isUnramifiedAt_of_isUnramifiedIn (R := 𝓞 F) (S := 𝓞 L) hunrL P

end Aux.ch8_x59_criteria

/-! ### Headline `X59` theorems -/

open Aux.ch8_x61_dihedral Aux.ch8_x61_cbrt2 Aux.ch8_x59_cubic31 Aux.ch8_x59_criteria

/-- **`X59` (class-field splitting form for `p = x² + 27 y²`)** — Marcus, Ex. 8.22–8.26 (pp. 174–175).

For any `K = ℚ(ω)` (`minpoly ℤ ω = X² + X + 1`) and splitting field `L` of `X³ - 2` over `ℚ`
containing `K` (which is `ringClassField (ℤ + 6 𝓞_K)` by `Marcus.X61.dihedral_cbrt2`), for every
prime `p` the following are equivalent:
1. `p = x² + 27 y²` for some integers `x, y`;
2. `p` splits completely in `L` (`#(primesOver (𝓞 L)) = 6`);
3. `p ≡ 1 (mod 3)` and `2` is a cube in `ZMod p`. -/
theorem X59.twenty_seven_splitting
    (K E L : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Field L] [NumberField L]
    [Algebra K L] [IsScalarTower ℚ K L]
    [Polynomial.IsSplittingField ℚ L (X ^ 3 - 2 : ℚ[X])]
    (ω : 𝓞 K) (hminK : minpoly ℤ ω = X ^ 2 + X + 1) (hgenK : Algebra.adjoin ℚ {(ω : K)} = ⊤)
    (θ : 𝓞 E) (hminE : minpoly ℤ θ = X ^ 3 - 2) (hgenE : Algebra.adjoin ℚ {(θ : E)} = ⊤)
    (p : ℕ) [hp : Fact p.Prime] :
    ((∃ x y : ℤ, (p : ℤ) = x ^ 2 + 27 * y ^ 2) ↔
      ((Ideal.span {(p : ℤ)}).primesOver (𝓞 L)).ncard = 6) ∧
    (((Ideal.span {(p : ℤ)}).primesOver (𝓞 L)).ncard = 6 ↔
      p % 3 = 1 ∧ ∃ c : ZMod p, c ^ 3 = 2) ∧
    ((∃ x y : ℤ, (p : ℤ) = x ^ 2 + 27 * y ^ 2) ↔
      p % 3 = 1 ∧ ∃ c : ZMod p, c ^ 3 = 2) := by
  classical
  have hKdeg : Module.finrank ℚ K = 2 := by
    let t : TauCeti.NumberField.IntegralPrimitiveElement K := ⟨ω, hgenK⟩
    rw [← NumberField.RingOfIntegers.rank K, ← t.finrank_adjoin,
      TauCeti.NumberField.IntegralPrimitiveElement.adjoin_def,
      (Algebra.adjoin.powerBasis' ω.isIntegral).finrank, Algebra.adjoin.powerBasis'_dim, hminK]
    compute_degree; norm_num [coeff_one]
  have hX61 := X61.dihedral_cbrt2 K E L hKdeg θ hminE hgenE
  rcases hX61 with ⟨-, hEdiscr, ⟨eGal⟩, -, -, -, hKdiscr, -, hLKdeg, -, -, -, hL_eq⟩
  have hLdeg : Module.finrank ℚ L = 6 := by
    rw [← Module.finrank_mul_finrank ℚ K L, hKdeg, hLKdeg]
  have hLgal : IsGalois ℚ L := IsGalois.of_separable_splitting_field (p := (X ^ 3 - 2 : ℚ[X]))
    TauCeti.irreducible_X_pow_three_sub_two.separable
  let ι : L →ₐ[K] SeparableClosure K := IsAlgClosed.lift
  have hL_ring : ι.fieldRange = ringClassField (intAddMulOrder K 6) :=
    (hL_eq ι).2
  let eL : L ≃ₐ[K] ringClassField (intAddMulOrder K 6) :=
    ι.equivFieldRange.trans (IntermediateField.equivOfEq hL_ring)
  have hpic3 : Nat.card (Pic (intAddMulOrder K 6)) = 3 := by
    rw [← finrank_ringClassField, ← eL.toLinearEquiv.finrank_eq, hLKdeg]
  have hL_split_iff : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 L)).ncard = 6 ↔
      ((Ideal.span {(p : ℤ)}).primesOver
        (𝓞 (ringClassField (intAddMulOrder K 6)))).ncard = 6 := by
    rw [ncard_primesOver_eq_of_ringEquiv eL.toRingEquiv p]
  by_cases hp2 : p = 2
  · subst hp2
    have h1 : ¬ ∃ x y : ℤ, ((2 : ℕ) : ℤ) = x ^ 2 + 27 * y ^ 2 := by
      rintro ⟨x, y, hxy⟩
      norm_num at hxy
      have hy0 : y = 0 := by nlinarith [sq_nonneg x]
      subst hy0
      have hx1 : -1 ≤ x := by nlinarith
      have hx2 : x ≤ 1 := by nlinarith
      interval_cases x <;> norm_num at hxy
    have h2 : ¬ ((2 : ℕ) % 3 = 1 ∧ ∃ c : ZMod 2, c ^ 3 = 2) := by rintro ⟨h, -⟩; norm_num at h
    have h3 : ((Ideal.span {((2 : ℕ) : ℤ)}).primesOver (𝓞 L)).ncard ≠ 6 := by
      have hsplitsL : ((X ^ 3 - 2 : ℚ[X]).map (algebraMap ℚ L)).Splits :=
        Polynomial.IsSplittingField.splits L (X ^ 3 - 2 : ℚ[X])
      obtain ⟨αL, hαL⟩ := Polynomial.Splits.exists_eval_eq_zero hsplitsL (by
        rw [Polynomial.degree_map_eq_of_injective (algebraMap ℚ L).injective]
        have hdeg : (X ^ 3 - 2 : ℚ[X]).natDegree = 3 := by compute_degree; norm_num
        rw [Polynomial.degree_eq_natDegree (by rintro h; simp [h] at hdeg), hdeg]; decide)
      have hminQ : minpoly ℚ (θ : E) = X ^ 3 - 2 := by
        have h1 := minpoly.isIntegrallyClosed_eq_field_fractions (R := ℤ) ℚ E θ.isIntegral
        rw [hminE] at h1; simpa using h1
      let pbE : PowerBasis ℚ E := PowerBasis.ofAdjoinEqTop' θ.isIntegral_coe.tower_top hgenE
      let fE : E →ₐ[ℚ] L := pbE.lift αL (by
        rw [PowerBasis.ofAdjoinEqTop'_gen, hminQ]
        simpa [aeval_def, Polynomial.eval_map] using hαL)
      let _ : Algebra E L := fE.toAlgebra
      have : IsScalarTower ℚ E L := IsScalarTower.of_algebraMap_eq fun q ↦ (fE.commutes q).symm
      have h2ramE : 2 ∈ NumberField.ramifiedPrimes E := by
        rw [NumberField.mem_ramifiedPrimes_iff_dvd_discr (K := E) Nat.prime_two, hEdiscr]
        norm_num
      rw [← hLdeg]
      exact not_ncard_primesOver_eq_finrank_of_ramified E L 2 h2ramE
    exact ⟨iff_of_false h1 h3, iff_of_false h3 h2, iff_of_false h1 h2⟩
  · by_cases hp3 : p = 3
    · subst hp3
      have h1 : ¬ ∃ x y : ℤ, ((3 : ℕ) : ℤ) = x ^ 2 + 27 * y ^ 2 := by
        rintro ⟨x, y, hxy⟩
        norm_num at hxy
        have hy0 : y = 0 := by nlinarith [sq_nonneg x]
        subst hy0
        have hx1 : -2 ≤ x := by nlinarith
        have hx2 : x ≤ 2 := by nlinarith
        interval_cases x <;> norm_num at hxy
      have h2 : ¬ ((3 : ℕ) % 3 = 1 ∧ ∃ c : ZMod 3, c ^ 3 = 2) := by rintro ⟨h, -⟩; norm_num at h
      have h3 : ((Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 L)).ncard ≠ 6 := by
        have h3ramK : 3 ∈ NumberField.ramifiedPrimes K := by
          rw [NumberField.mem_ramifiedPrimes_iff_dvd_discr (K := K) Nat.prime_three, hKdiscr]
          norm_num
        rw [← hLdeg]
        exact not_ncard_primesOver_eq_finrank_of_ramified K L 3 h3ramK
      exact ⟨iff_of_false h1 h3, iff_of_false h3 h2, iff_of_false h1 h2⟩
    · -- General case: `p ≠ 2, 3`.
      have h12 : (∃ x y : ℤ, (p : ℤ) = x ^ 2 + 27 * y ^ 2) ↔
          ((Ideal.span {(p : ℤ)}).primesOver (𝓞 L)).ncard = 6 := by
        rw [hL_split_iff]
        exact rep_twenty_seven_iff_ncard_primesOver_ringClassField K ω hminK hgenK hKdeg
          hpic3 p hp2 hp3
      have h23 : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 L)).ncard = 6 ↔
          p % 3 = 1 ∧ ∃ c : ZMod p, c ^ 3 = 2 := by
        have hmapQ : (X ^ 3 - 2 : ℤ[X]).map (algebraMap ℤ ℚ) = (X ^ 3 - 2 : ℚ[X]) := by simp
        have hsepQ : ((X ^ 3 - 2 : ℤ[X]).map (algebraMap ℤ ℚ)).Separable := by
          rw [hmapQ]; exact TauCeti.irreducible_X_pow_three_sub_two.separable
        have hmonic : (X ^ 3 - 2 : ℤ[X]).Monic := by monicity!
        have : Polynomial.IsSplittingField ℚ L ((X ^ 3 - 2 : ℤ[X]).map (algebraMap ℤ ℚ)) := by
          rwa [hmapQ]
        rw [← hLdeg, ncard_primesOver_splittingField_eq_finrank_iff hmonic hsepQ L p
          (separable_X_pow_three_sub_two_zmod p hp2 hp3)]
        exact splits_X_pow_three_sub_two_iff p hp2 hp3
      exact ⟨h12, h23, h12.trans h23⟩

/-- **`X59` (cubic criterion for `p = x² + 27 y²`)** — Marcus, Ex. 8.22–8.26 (pp. 174–175).

For every prime `p`, `p = x² + 27 y²` for some integers `x, y` if and only if `p ≡ 1 (mod 3)` and
`2` is a cube modulo `p`. -/
theorem X59.twenty_seven (p : ℕ) [hp : Fact p.Prime] :
    (∃ x y : ℤ, (p : ℤ) = x ^ 2 + 27 * y ^ 2) ↔
      p % 3 = 1 ∧ ∃ c : ZMod p, c ^ 3 = 2 := by
  classical
  have hneg3_rat : ¬ IsSquare ((-3 : ℤ) : ℚ) := by
    rintro ⟨r, hr⟩; norm_num at hr; nlinarith [mul_self_nonneg r]
  have hneg3_int : ¬ IsSquare (-3 : ℤ) := by
    rintro ⟨r, hr⟩; nlinarith [mul_self_nonneg r]
  have _ : Fact (¬ IsSquare ((-3 : ℤ) : ℚ)) := ⟨hneg3_rat⟩
  have _ : Fact (¬ IsSquare (-3 : ℤ)) := ⟨hneg3_int⟩
  let K := QuadraticAlgebra ℚ ((-3 : ℤ) : ℚ) 0
  let L := (X ^ 3 - 2 : ℚ[X]).SplittingField
  let _ : NumberField L := ⟨⟩
  have _ : Fact (Irreducible (X ^ 3 - 2 : ℚ[X])) := ⟨TauCeti.irreducible_X_pow_three_sub_two⟩
  let E := AdjoinRoot (X ^ 3 - 2 : ℚ[X])
  have hEfin : FiniteDimensional ℚ E :=
    (AdjoinRoot.powerBasis (TauCeti.irreducible_X_pow_three_sub_two.ne_zero)).finite
  let _ : NumberField E := ⟨⟩
  -- Embed `K →ₐ[ℚ] L` using `discrSqrt` of `X³ - 2` (whose discriminant is `-108 = 36 * (-3)`).
  have hsplitsL : ((X ^ 3 - 2 : ℚ[X]).map (algebraMap ℚ L)).Splits :=
    Polynomial.IsSplittingField.splits L (X ^ 3 - 2 : ℚ[X])
  have hsep : (X ^ 3 - 2 : ℚ[X]).Separable := TauCeti.irreducible_X_pow_three_sub_two.separable
  have hmonic : (X ^ 3 - 2 : ℚ[X]).Monic := by monicity!
  obtain ⟨eRoots⟩ := Polynomial.nonempty_rootSet_equiv_fin hsep hsplitsL
  let δ : L := TauCeti.discrSqrt eRoots.symm
  have hdiscr3 : (X ^ 3 - 2 : ℚ[X]).discr = -108 := by
    rw [Polynomial.discr_of_degree_eq_three (by compute_degree <;> norm_num [coeff_one])]
    have h2C : (2 : ℚ[X]) = C 2 := rfl
    rw [h2C]
    simp only [coeff_sub, coeff_X_pow, coeff_C]
    norm_num
  have hδsq : δ ^ 2 = -108 := by
    have h := hmonic.discrSqrt_sq eRoots.symm
    rw [hdiscr3] at h
    simpa using h
  let sL : L := δ / 6
  have hsL_sq : sL ^ 2 = algebraMap ℚ L ((-3 : ℤ) : ℚ) := by
    dsimp [sL]
    rw [div_pow, hδsq]
    norm_num
  let fK : K →ₐ[ℚ] L := QuadraticAlgebra.lift ⟨sL, by rw [← sq, hsL_sq]; simp⟩
  let _ : Algebra K L := fK.toAlgebra
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun q ↦ (fK.commutes q).symm
  -- Construct `ω : 𝓞 K` with `minpoly ℤ ω = X² + X + 1` and `ℚ[ω] = ⊤`.
  have hsf3 : Squarefree (-3 : ℤ) :=
    Int.squarefree_natAbs.mp (by norm_num : Nat.Prime 3).squarefree
  let eH := QuadraticAlgebra.ringOfIntegersEquivHalf (d := -3) hsf3 (by norm_num)
  let ω : 𝓞 K := eH.symm ⟨-1, 1⟩
  have hω_root : ω ^ 2 + ω + 1 = 0 := by
    apply eH.injective
    simp only [ω, map_add, map_pow, map_one, map_zero, AlgEquiv.apply_symm_apply]
    ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, sq]
  have hω_gen : Algebra.adjoin ℚ {(ω : K)} = ⊤ := by
    have hω_notQ : (ω : K) ∉ Set.range (algebraMap ℚ K) := by
      rintro ⟨q, hq⟩
      have hωcoe := QuadraticAlgebra.ringOfIntegersEquivHalf_symm_apply_coe
        (d := -3) hsf3 (by norm_num) ⟨-1, 1⟩
      have him := congrArg QuadraticAlgebra.im (hq.trans hωcoe)
      have hqim : ((algebraMap ℚ K) q).im = 0 := rfl
      rw [hqim] at him
      norm_num at him
    have hI : IntermediateField.adjoin ℚ {(ω : K)} = ⊤ := by
      have := IntermediateField.isSimpleOrder_of_finrank_prime ℚ K
        (show Nat.Prime (Module.finrank ℚ K) by
          rw [QuadraticAlgebra.finrank_eq_two]; exact Nat.prime_two)
      rcases eq_bot_or_eq_top (IntermediateField.adjoin ℚ {(ω : K)}) with hbot | htop
      · exfalso
        have hmem : (ω : K) ∈ (⊥ : IntermediateField ℚ K) := by
          rw [← hbot]; exact IntermediateField.mem_adjoin_simple_self ℚ (ω : K)
        obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hmem
        exact hω_notQ ⟨q, hq⟩
      · exact htop
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic _)]
    exact congrArg IntermediateField.toSubalgebra hI
  have hminK : minpoly ℤ ω = X ^ 2 + X + 1 := by
    have hminQ : minpoly ℚ (ω : K) = X ^ 2 + X + 1 := by
      have hdeg2 : (minpoly ℚ (ω : K)).natDegree = 2 := by
        have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ℚ) (ω : K))
        have htop : IntermediateField.adjoin ℚ {(ω : K)} = ⊤ := by
          apply IntermediateField.toSubalgebra_injective
          rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
            (Algebra.IsAlgebraic.isAlgebraic _), hω_gen, IntermediateField.top_toSubalgebra]
        rw [htop, IntermediateField.finrank_top', QuadraticAlgebra.finrank_eq_two] at h1
        exact h1.symm
      have hdvd : minpoly ℚ (ω : K) ∣ (X ^ 2 + X + 1 : ℚ[X]) := by
        refine minpoly.dvd ℚ (ω : K) ?_
        have h := congrArg (algebraMap (𝓞 K) K) hω_root
        simpa using h
      have hm : (X ^ 2 + X + 1 : ℚ[X]).Monic := by monicity!
      have hd : (X ^ 2 + X + 1 : ℚ[X]).natDegree = 2 := by compute_degree; norm_num [coeff_one]
      exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
        (minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ) (ω : K))) hm hdvd (by omega)).symm
    apply Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions (R := ℤ) ℚ K ω.isIntegral, hminQ]
    simp
  -- Construct `θ : 𝓞 E` with `minpoly ℤ θ = X³ - 2` and `ℚ[θ] = ⊤`.
  let θ_val : E := AdjoinRoot.root (X ^ 3 - 2 : ℚ[X])
  have hθ_int : IsIntegral ℤ θ_val := by
    refine ⟨X ^ 3 - 2, by monicity!, ?_⟩
    have h := AdjoinRoot.eval₂_root (X ^ 3 - 2 : ℚ[X])
    simpa [θ_val, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow] using h
  let θ : 𝓞 E := ⟨θ_val, hθ_int⟩
  have hgenE : Algebra.adjoin ℚ {(θ : E)} = ⊤ := by
    change Algebra.adjoin ℚ {AdjoinRoot.root (X ^ 3 - 2 : ℚ[X])} = ⊤
    exact AdjoinRoot.adjoinRoot_eq_top
  have hminE : minpoly ℤ θ = X ^ 3 - 2 := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions (R := ℤ) ℚ E θ.isIntegral]
    have hroot : aeval (θ : E) (X ^ 3 - 2 : ℚ[X]) = 0 := AdjoinRoot.eval₂_root (X ^ 3 - 2 : ℚ[X])
    have hminQ : minpoly ℚ (θ : E) = (X ^ 3 - 2 : ℚ[X]) :=
      (minpoly.eq_of_irreducible_of_monic TauCeti.irreducible_X_pow_three_sub_two hroot hmonic).symm
    rw [hminQ]
    simp
  exact (X59.twenty_seven_splitting K E L ω hminK hω_gen θ hminE hgenE p).2.2

/-- **`X59` (class-field splitting form for `p = x² + 31 y²`)** — Marcus, Ex. 8.22–8.26 (pp. 174–175).

For any splitting field `L` of `X³ + X + 1` over `ℚ` containing its unique quadratic subfield
`K ≃ ℚ(√-31)` (so `L = hilbertClassField K` by `Marcus.X59.hilbert_cubic31`), for every prime
`p ≠ 31` the following are equivalent:
1. `p = x² + 31 y²` for some integers `x, y`;
2. `p` splits completely in `L` (`#(primesOver (𝓞 L)) = 6`);
3. `-31` is a square in `ZMod p` and `X³ + X + 1` has a root in `ZMod p`. -/
theorem X59.thirty_one_splitting
    (K E L : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Field L] [NumberField L]
    [Algebra K L] [IsScalarTower ℚ K L]
    [Polynomial.IsSplittingField ℚ L (X ^ 3 + X + 1 : ℚ[X])]
    (hKdeg : Module.finrank ℚ K = 2)
    (θ : 𝓞 E) (hminE : minpoly ℤ θ = X ^ 3 + X + 1) (hgenE : Algebra.adjoin ℚ {(θ : E)} = ⊤)
    (p : ℕ) [hp : Fact p.Prime] (hp31 : p ≠ 31) :
    ((∃ x y : ℤ, (p : ℤ) = x ^ 2 + 31 * y ^ 2) ↔
      ((Ideal.span {(p : ℤ)}).primesOver (𝓞 L)).ncard = 6) ∧
    (((Ideal.span {(p : ℤ)}).primesOver (𝓞 L)).ncard = 6 ↔
      IsSquare (-31 : ZMod p) ∧ ∃ c : ZMod p, c ^ 3 + c + 1 = 0) ∧
    ((∃ x y : ℤ, (p : ℤ) = x ^ 2 + 31 * y ^ 2) ↔
      IsSquare (-31 : ZMod p) ∧ ∃ c : ZMod p, c ^ 3 + c + 1 = 0) := by
  classical
  have hH31 := X59.hilbert_cubic31 K E L hKdeg θ hminE hgenE
  rcases hH31 with ⟨-, -, ⟨eGal⟩, hKdiscr, hKh3, hLKdeg, -, -, hL_eq⟩
  have hLdeg : Module.finrank ℚ L = 6 := by
    rw [← Module.finrank_mul_finrank ℚ K L, hKdeg, hLKdeg]
  -- Splitting-field equivalence `(2) ↔ (3)` holds for every prime `p ≠ 31` (including `p = 2`).
  have h23 : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 L)).ncard = 6 ↔
      IsSquare (-31 : ZMod p) ∧ ∃ c : ZMod p, c ^ 3 + c + 1 = 0 := by
    have hmapQ : f31Int.map (algebraMap ℤ ℚ) = f31 := by simp [f31, f31Int]
    have hsepQ : (f31Int.map (algebraMap ℤ ℚ)).Separable := by rw [hmapQ]; exact f31_separable
    have : Polynomial.IsSplittingField ℚ L (f31Int.map (algebraMap ℤ ℚ)) := by rwa [hmapQ]
    rw [← hLdeg, ncard_primesOver_splittingField_eq_finrank_iff f31Int_monic hsepQ L p
      (separable_X_pow_three_add_X_add_one_zmod p hp31)]
    exact splits_X_pow_three_add_X_add_one_iff p hp31
  by_cases hp2 : p = 2
  · subst hp2
    have h1 : ¬ ∃ x y : ℤ, (2 : ℤ) = x ^ 2 + 31 * y ^ 2 := by
      rintro ⟨x, y, hxy⟩
      have hy0 : y = 0 := by nlinarith [sq_nonneg x]
      subst hy0
      have hx1 : -1 ≤ x := by nlinarith
      have hx2 : x ≤ 1 := by nlinarith
      interval_cases x <;> norm_num at hxy
    have h3 : ¬ (IsSquare (-31 : ZMod 2) ∧ ∃ c : ZMod 2, c ^ 3 + c + 1 = 0) := by
      rintro ⟨-, c, hc⟩
      exact zmod2_no_root_f31 c hc
    have h2 : ((Ideal.span {((2 : ℕ) : ℤ)}).primesOver (𝓞 L)).ncard ≠ 6 := fun h ↦ h3 (h23.mp h)
    exact ⟨iff_of_false h1 h2, h23, iff_of_false h1 h3⟩
  · -- Odd prime `p ≠ 31`: transfer `L ≃ hilbertClassField K₀` for `K₀ = ℚ(√-31)`.
    have _ : Fact (¬ IsSquare (-31 : ℤ)) := ⟨neg31_not_isSquare⟩
    have _ : Fact (¬ IsSquare ((-31 : ℤ) : ℚ)) := ⟨neg31_rat_not_isSquare⟩
    let K₀ := QuadraticAlgebra ℚ ((-31 : ℤ) : ℚ) 0
    have hsplitsL : (f31.map (algebraMap ℚ L)).Splits := Polynomial.IsSplittingField.splits L f31
    obtain ⟨eRoots⟩ := Polynomial.nonempty_rootSet_equiv_fin f31_separable hsplitsL
    let δ : L := TauCeti.discrSqrt eRoots.symm
    have hδsq : δ ^ 2 = algebraMap ℚ L ((-31 : ℤ) : ℚ) := by
      have h := f31_monic.discrSqrt_sq eRoots.symm
      rw [f31_discr] at h; simpa using h
    let fK₀ : K₀ →ₐ[ℚ] L := QuadraticAlgebra.lift ⟨δ, by rw [← sq, hδsq]; simp⟩
    let _ : Algebra K₀ L := fK₀.toAlgebra
    have : IsScalarTower ℚ K₀ L := IsScalarTower.of_algebraMap_eq fun q ↦ (fK₀.commutes q).symm
    have hK₀deg : Module.finrank ℚ K₀ = 2 := QuadraticAlgebra.finrank_eq_two ((-31 : ℤ) : ℚ) 0
    have hH31₀ := X59.hilbert_cubic31 K₀ E L hK₀deg θ hminE hgenE
    rcases hH31₀ with ⟨-, -, -, -, hKh₀, -, -, -, hL₀_eq⟩
    let ι₀ : L →ₐ[K₀] SeparableClosure K₀ := IsAlgClosed.lift
    let eL₀ : L ≃ₐ[K₀] hilbertClassField K₀ :=
      ι₀.equivFieldRange.trans (IntermediateField.equivOfEq (hL₀_eq ι₀))
    have h12 : (∃ x y : ℤ, (p : ℤ) = x ^ 2 + 31 * y ^ 2) ↔
        ((Ideal.span {(p : ℤ)}).primesOver (𝓞 L)).ncard = 6 := by
      rw [ncard_primesOver_eq_of_ringEquiv eL₀.toRingEquiv p]
      exact rep_thirty_one_iff_ncard_primesOver_hilbertClassField (-31) rfl hKh₀ p hp2 hp31
    exact ⟨h12, h23, h12.trans h23⟩

/-- **`X59` (cubic criterion for `p = x² + 31 y²`)** — Marcus, Ex. 8.22–8.26 (pp. 174–175).

For every prime `p ≠ 31`, `p = x² + 31 y²` for some integers `x, y` if and only if `-31` is a
square in `ZMod p` and `X³ + X + 1` has a root in `ZMod p`. -/
theorem X59.thirty_one (p : ℕ) [hp : Fact p.Prime] (hp31 : p ≠ 31) :
    (∃ x y : ℤ, (p : ℤ) = x ^ 2 + 31 * y ^ 2) ↔
      IsSquare (-31 : ZMod p) ∧ ∃ c : ZMod p, c ^ 3 + c + 1 = 0 := by
  classical
  have _ : Fact (¬ IsSquare (-31 : ℤ)) := ⟨neg31_not_isSquare⟩
  have _ : Fact (¬ IsSquare ((-31 : ℤ) : ℚ)) := ⟨neg31_rat_not_isSquare⟩
  let K := QuadraticAlgebra ℚ ((-31 : ℤ) : ℚ) 0
  let L := f31.SplittingField
  let _ : NumberField L := ⟨⟩
  have _ : Fact (Irreducible f31) := ⟨f31_irreducible⟩
  let E := AdjoinRoot f31
  have hEfin : FiniteDimensional ℚ E := (AdjoinRoot.powerBasis f31_irreducible.ne_zero).finite
  let _ : NumberField E := ⟨⟩
  have hsplitsL : (f31.map (algebraMap ℚ L)).Splits := Polynomial.IsSplittingField.splits L f31
  obtain ⟨eRoots⟩ := Polynomial.nonempty_rootSet_equiv_fin f31_separable hsplitsL
  let δ : L := TauCeti.discrSqrt eRoots.symm
  have hδsq : δ ^ 2 = algebraMap ℚ L ((-31 : ℤ) : ℚ) := by
    have h := f31_monic.discrSqrt_sq eRoots.symm
    rw [f31_discr] at h; simpa using h
  let fK : K →ₐ[ℚ] L := QuadraticAlgebra.lift ⟨δ, by rw [← sq, hδsq]; simp⟩
  let _ : Algebra K L := fK.toAlgebra
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun q ↦ (fK.commutes q).symm
  have hKdeg : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two ((-31 : ℤ) : ℚ) 0
  let θ_val : E := AdjoinRoot.root f31
  have hθ_int : IsIntegral ℤ θ_val := by
    refine ⟨f31Int, f31Int_monic, ?_⟩
    have h := AdjoinRoot.eval₂_root f31
    simpa [θ_val, f31, f31Int, Polynomial.eval₂_add, Polynomial.eval₂_X_pow] using h
  let θ : 𝓞 E := ⟨θ_val, hθ_int⟩
  have hgenE : Algebra.adjoin ℚ {(θ : E)} = ⊤ := AdjoinRoot.adjoinRoot_eq_top
  have hminE : minpoly ℤ θ = X ^ 3 + X + 1 := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions (R := ℤ) ℚ E θ.isIntegral]
    have hroot : aeval (θ : E) f31 = 0 := AdjoinRoot.eval₂_root f31
    have hminQ : minpoly ℚ (θ : E) = f31 :=
      (minpoly.eq_of_irreducible_of_monic f31_irreducible hroot f31_monic).symm
    rw [hminQ]
    simp [f31]
  exact (X59.thirty_one_splitting K E L hKdeg θ hminE hgenE p hp31).2.2

/-- **`X59`** — Marcus, Exercises 8.22–8.26 (pp. 174–175): cubic criteria for `p = x² + 27 y²` and
`p = x² + 31 y²`.

1. For every prime `p`: `p = x² + 27 y²` iff `p ≡ 1 (mod 3)` and `2` is a cube in `ZMod p`.
2. For every prime `p ≠ 31`: `p = x² + 31 y²` iff `-31` is a square in `ZMod p` and
   `X³ + X + 1` has a root in `ZMod p`.
3. Equivalently, for every odd prime `p ≠ 31`: `p = x² + 31 y²` iff `legendreSym p (-31) = 1`
   and `X³ + X + 1` has a root in `ZMod p`. -/
theorem X59 :
    (∀ (p : ℕ) [Fact p.Prime],
      ((∃ x y : ℤ, (p : ℤ) = x ^ 2 + 27 * y ^ 2) ↔
        p % 3 = 1 ∧ ∃ c : ZMod p, c ^ 3 = 2)) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 31 →
      ((∃ x y : ℤ, (p : ℤ) = x ^ 2 + 31 * y ^ 2) ↔
        IsSquare (-31 : ZMod p) ∧ ∃ c : ZMod p, c ^ 3 + c + 1 = 0)) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → p ≠ 31 →
      ((∃ x y : ℤ, (p : ℤ) = x ^ 2 + 31 * y ^ 2) ↔
        legendreSym p (-31) = 1 ∧ ∃ c : ZMod p, c ^ 3 + c + 1 = 0)) := by
  refine ⟨fun p _ ↦ X59.twenty_seven p, fun p _ hp31 ↦ X59.thirty_one p hp31,
    fun p hp hp2 hp31 ↦ ?_⟩
  rw [X59.thirty_one p hp31]
  have h31ne : ((-31 : ℤ) : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 31 := by
      have h1 : (p : ℤ) ∣ -31 := (ZMod.intCast_zmod_eq_zero_iff_dvd (-31) p).mp h
      have h2 : (p : ℤ) ∣ 31 := dvd_neg.mp h1
      exact Int.natCast_dvd_natCast.mp h2
    exact hp31 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide : Nat.Prime 31)).mp hdvd)
  rw [legendreSym.eq_one_iff p h31ne]
  simp

end Marcus
