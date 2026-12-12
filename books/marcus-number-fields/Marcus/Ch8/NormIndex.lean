import Mathlib
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Reciprocity
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compatibility
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Relative
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.OpenSubgroup
import TauCeti.NumberTheory.NumberField.Ideal.ArtinMap
import TauCeti.RingTheory.ClassGroup.RelNorm
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Norm

/-!
# Marcus, Chapter 8, Exercises 8.13–8.14: the norm-index equality `[I(𝔪) : P_𝔪 N_{L/K}(I_L(𝔪))] = [L : K]`

Let `L/K` be a finite abelian extension of number fields and `𝔪` an admissible modulus of `K`.
This file defines the relative norm on invertible fractional ideals
`fractionalRelNorm K L : (FractionalIdeal (𝓞 L)⁰ L)ˣ →* (FractionalIdeal (𝓞 K)⁰ K)ˣ`
(extending `Ideal.relNorm (𝓞 K)` on nonzero integral ideals and sending each prime `Q` to
`P ^ f(Q | P)`), proves its compatibility with `ideleNormMap K L` via
`norm_ideleFiniteCoord_ideleNormMap`, and deduces Artin reciprocity on ideals:

* `Marcus.Aux.ch8_x55.ker_artinHomAway_eq`:
  `ker Φ_𝔪 = P_𝔪 ⊔ N_{L/K}(I_L(𝔪))` in `I(𝔪)`.
* `Marcus.X55.normIndex`:
  `ker Φ_𝔪 = P_𝔪 · N_{L/K}(I_L(𝔪))`, `[I(𝔪) : P_𝔪 · N_{L/K}(I_L(𝔪))] = [L : K]`, and
  `I(𝔪) / (P_𝔪 · N_{L/K}(I_L(𝔪))) ≃* Gal(L/K)`, together with compatibility of `N_{L/K}` with
  `Ideal.relNorm` on nonzero integral ideals.
-/

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsDedekindDomain.FiniteAdeleRing
  NumberField TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField Classical AdicCompletionExtension

namespace Marcus

namespace Aux.ch8_x55

section FractionalRelNorm

/-- Two invertible fractional ideals with the same multiplicity at every height-one prime are
equal. -/
theorem units_fractionalIdeal_ext_of_count {R F : Type*} [CommRing R] [IsDedekindDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] {I J : (FractionalIdeal R⁰ F)ˣ}
    (h : ∀ v : HeightOneSpectrum R,
      FractionalIdeal.count F v (I : FractionalIdeal R⁰ F) =
        FractionalIdeal.count F v (J : FractionalIdeal R⁰ F)) : I = J := by
  obtain ⟨x, rfl⟩ := toFractionalIdeal_surjective (R := R) (K := F) I
  obtain ⟨y, rfl⟩ := toFractionalIdeal_surjective (R := R) (K := F) J
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, toFractionalIdeal_eq_one_iff]
  intro v
  rw [adicOrd_mul, adicOrd_inv, ← count_coe_toFractionalIdeal x v, ← count_coe_toFractionalIdeal y v,
    h v, add_neg_cancel]

/-- Multiplicity of a prime `w'` in a prime ideal `w` is `1` if `w' = w` and `0` otherwise. -/
theorem count_coeIdeal_heightOneSpectrum {R F : Type*} [CommRing R] [IsDedekindDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] (w w' : HeightOneSpectrum R) :
    FractionalIdeal.count F w' (w.asIdeal : FractionalIdeal R⁰ F) = if w' = w then 1 else 0 := by
  have hev : ∀ᶠ u : HeightOneSpectrum R in Filter.cofinite, (if u = w then (1 : ℤ) else 0) = 0 := by
    rw [Filter.eventually_cofinite]
    exact (Set.finite_singleton w).subset fun u hu ↦ by
      simp only [Set.mem_ofPred_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hu
      exact hu
  have hsingle : (w.asIdeal : FractionalIdeal R⁰ F) =
      ∏ᶠ u : HeightOneSpectrum R, (u.asIdeal : FractionalIdeal R⁰ F) ^ (if u = w then (1 : ℤ) else 0) := by
    rw [finprod_eq_single _ w]
    · simp
    · intro u hu; simp [hu]
  rw [hsingle]
  exact FractionalIdeal.count_finprod F w' _ hev

/-- Finiteness of the set of primes where `count L w I ≠ 0`. -/
theorem eventually_count_eq_zero (L : Type*) [Field L] [NumberField L]
    (I : (FractionalIdeal (𝓞 L)⁰ L)ˣ) :
    ∀ᶠ w : HeightOneSpectrum (𝓞 L) in Filter.cofinite,
      FractionalIdeal.count L w (I : FractionalIdeal (𝓞 L)⁰ L) = 0 := by
  obtain ⟨x, rfl⟩ := toFractionalIdeal_surjective (R := 𝓞 L) (K := L) I
  filter_upwards [eventually_adicOrd_eq_zero x] with w hw
  rwa [count_coe_toFractionalIdeal]

/-- Product of integer powers of a fixed element equals the sum-power. -/
theorem prod_zpow_eq_zpow_sum {G ι : Type*} [CommGroup G] (s : Finset ι) (a : G) (e : ι → ℤ) :
    ∏ i ∈ s, a ^ e i = a ^ (∑ i ∈ s, e i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]

/-- Product of integer powers of a nonzero real equals the sum-power. -/
theorem prod_zpow_eq_zpow_sum_real {ι : Type*} (s : Finset ι) {a : ℝ} (ha : a ≠ 0) (e : ι → ℤ) :
    ∏ i ∈ s, a ^ e i = a ^ (∑ i ∈ s, e i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ ha]

/-- Normalized absolute value of a finite idele coordinate in terms of its `v`-adic order. -/
theorem norm_ideleFiniteCoord_eq_absNorm_zpow {F : Type*} [Field F] [NumberField F]
    (u : HeightOneSpectrum (𝓞 F)) (x : IdeleGroup (𝓞 F) F) :
    ‖(u.ideleFiniteCoord x : u.adicCompletion F)‖ =
      (u.asIdeal.absNorm : ℝ) ^ (-adicOrd (IdeleGroup.toFiniteIdele (𝓞 F) F x) u) := by
  have hne : (u.ideleFiniteCoord x : u.adicCompletion F) ≠ 0 := (u.ideleFiniteCoord x).ne_zero
  rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _ (by simpa using hne)]
  simp only [adicOrd_def, IdeleGroup.coe_toFiniteIdele, ← HeightOneSpectrum.coe_ideleFiniteCoord,
    neg_neg, NNReal.coe_zpow, NNReal.coe_natCast]

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- Finite multiplicative support for the definition of `fractionalRelNorm`. -/
theorem hasFiniteMulSupport_fractionalRelNorm (I : (FractionalIdeal (𝓞 L)⁰ L)ˣ) :
    (Function.mulSupport fun w : HeightOneSpectrum (𝓞 L) ↦
      (w.under (𝓞 K)).unitOfPrime K ^ ((w.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
        FractionalIdeal.count L w (I : FractionalIdeal (𝓞 L)⁰ L))).Finite :=
  (Filter.eventually_cofinite.mp (eventually_count_eq_zero L I)).subset fun _ hw hc ↦
    hw (by simp [hc])

/-- The **relative norm on invertible fractional ideals**
`N_{L/K} : (FractionalIdeal (𝓞 L)⁰ L)ˣ →* (FractionalIdeal (𝓞 K)⁰ K)ˣ`,
sending `I = ∏_w w^{n_w}` to `∏_w (w ∩ 𝓞 K)^{f(w | w ∩ 𝓞 K) · n_w}`. -/
noncomputable def fractionalRelNorm :
    (FractionalIdeal (𝓞 L)⁰ L)ˣ →* (FractionalIdeal (𝓞 K)⁰ K)ˣ where
  toFun I := ∏ᶠ w : HeightOneSpectrum (𝓞 L),
    (w.under (𝓞 K)).unitOfPrime K ^ ((w.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
      FractionalIdeal.count L w (I : FractionalIdeal (𝓞 L)⁰ L))
  map_one' := by
    simp only [Units.val_one, FractionalIdeal.count_one, mul_zero, zpow_zero, finprod_one]
  map_mul' I J := by
    have hmul : ∀ w : HeightOneSpectrum (𝓞 L),
        FractionalIdeal.count L w ((I * J : (FractionalIdeal (𝓞 L)⁰ L)ˣ) : FractionalIdeal (𝓞 L)⁰ L) =
          FractionalIdeal.count L w (I : FractionalIdeal (𝓞 L)⁰ L) +
            FractionalIdeal.count L w (J : FractionalIdeal (𝓞 L)⁰ L) := fun w ↦ by
      rw [Units.val_mul]
      exact FractionalIdeal.count_mul L w I.ne_zero J.ne_zero
    simp_rw [hmul, mul_add, zpow_add]
    exact finprod_mul_distrib (hasFiniteMulSupport_fractionalRelNorm K L I)
      (hasFiniteMulSupport_fractionalRelNorm K L J)

/-- The set of primes of `𝓞 L` lying over a given prime `v` of `𝓞 K` is finite. -/
theorem finite_under_eq (v : HeightOneSpectrum (𝓞 K)) :
    Set.Finite {w : HeightOneSpectrum (𝓞 L) | w.under (𝓞 K) = v} := by
  have hsub : {w : HeightOneSpectrum (𝓞 L) | w.under (𝓞 K) = v} ⊆
      (fun w : HeightOneSpectrum (𝓞 L) ↦ w.asIdeal) ⁻¹' (v.asIdeal.primesOver (𝓞 L)) := by
    intro w hw
    refine ⟨w.isPrime, ⟨?_⟩⟩
    exact (congrArg HeightOneSpectrum.asIdeal hw).symm
  exact ((Algebra.QuasiFinite.finite_primesOver (S := 𝓞 L) v.asIdeal).preimage
    (fun a _ b _ hab ↦ HeightOneSpectrum.ext hab)).subset hsub

/-- The multiplicity of `v` in `fractionalRelNorm K L I` is `∑_{w | v} f(w | v) · ord_w(I)`. -/
theorem count_fractionalRelNorm (I : (FractionalIdeal (𝓞 L)⁰ L)ˣ)
    (v : HeightOneSpectrum (𝓞 K)) :
    FractionalIdeal.count K v (fractionalRelNorm K L I : FractionalIdeal (𝓞 K)⁰ K) =
      ∑ᶠ w : {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) = v},
        (w.1.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
          FractionalIdeal.count L w.1 (I : FractionalIdeal (𝓞 L)⁰ L) := by
  have hfib := TauCeti.finprod_fiberwise (HeightOneSpectrum.under (𝓞 K))
    (fun w : HeightOneSpectrum (𝓞 L) ↦
      (w.under (𝓞 K)).unitOfPrime K ^ ((w.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
        FractionalIdeal.count L w (I : FractionalIdeal (𝓞 L)⁰ L)))
    (hasFiniteMulSupport_fractionalRelNorm K L I)
  have hpow (v' : HeightOneSpectrum (𝓞 K)) :
      (∏ᶠ w : {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) = v'},
        (w.1.under (𝓞 K)).unitOfPrime K ^ ((w.1.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
          FractionalIdeal.count L w.1 (I : FractionalIdeal (𝓞 L)⁰ L))) =
      v'.unitOfPrime K ^ (∑ᶠ w : {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) = v'},
        (w.1.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
          FractionalIdeal.count L w.1 (I : FractionalIdeal (𝓞 L)⁰ L)) := by
    let _ : Fintype {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) = v'} :=
      (finite_under_eq K L v').fintype
    rw [finprod_eq_prod_of_fintype, finsum_eq_sum_of_fintype, ← prod_zpow_eq_zpow_sum]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [w.2]
  have hfact : fractionalRelNorm K L I =
      ∏ᶠ v' : HeightOneSpectrum (𝓞 K),
        v'.unitOfPrime K ^ (∑ᶠ w : {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) = v'},
          (w.1.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
            FractionalIdeal.count L w.1 (I : FractionalIdeal (𝓞 L)⁰ L)) := by
    change ∏ᶠ w : HeightOneSpectrum (𝓞 L), _ = _
    rw [← hfib]
    exact finprod_congr fun v' ↦ hpow v'
  have hev : ∀ᶠ v' : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      (∑ᶠ w : {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) = v'},
        (w.1.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
          FractionalIdeal.count L w.1 (I : FractionalIdeal (𝓞 L)⁰ L)) = 0 := by
    have hfinS : {w : HeightOneSpectrum (𝓞 L) |
        FractionalIdeal.count L w (I : FractionalIdeal (𝓞 L)⁰ L) ≠ 0}.Finite :=
      Filter.eventually_cofinite.mp (eventually_count_eq_zero L I)
    refine Filter.eventually_cofinite.mpr ((hfinS.image (HeightOneSpectrum.under (𝓞 K))).subset ?_)
    intro v' hv'
    simp only [Set.mem_ofPred_eq] at hv'
    have hne : ∃ w : {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) = v'},
        (w.1.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
          FractionalIdeal.count L w.1 (I : FractionalIdeal (𝓞 L)⁰ L) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv' (by simp [hall])
    obtain ⟨⟨w, hwv⟩, hwnz⟩ := hne
    exact ⟨w, fun h0 ↦ hwnz (by simp [h0]), hwv⟩
  have hms : (Function.mulSupport fun v' : HeightOneSpectrum (𝓞 K) ↦
      v'.unitOfPrime K ^ (∑ᶠ w : {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) = v'},
        (w.1.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
          FractionalIdeal.count L w.1 (I : FractionalIdeal (𝓞 L)⁰ L))).Finite :=
    (Filter.eventually_cofinite.mp hev).subset fun _ hv' hc ↦ hv' (by simp [hc])
  have hcoe : ((∏ᶠ v' : HeightOneSpectrum (𝓞 K),
        v'.unitOfPrime K ^ (∑ᶠ w : {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) = v'},
          (w.1.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
            FractionalIdeal.count L w.1 (I : FractionalIdeal (𝓞 L)⁰ L)) :
        (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      ∏ᶠ v' : HeightOneSpectrum (𝓞 K),
        ((v'.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^
          (∑ᶠ w : {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) = v'},
            (w.1.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
              FractionalIdeal.count L w.1 (I : FractionalIdeal (𝓞 L)⁰ L))) := by
    change (Units.coeHom (FractionalIdeal (𝓞 K)⁰ K)) (∏ᶠ v' : HeightOneSpectrum (𝓞 K), _) = _
    rw [MonoidHom.map_finprod (Units.coeHom (FractionalIdeal (𝓞 K)⁰ K)) hms]
    exact finprod_congr fun v' ↦ by
      simp only [Units.coeHom_apply, Units.val_zpow_eq_zpow_val, HeightOneSpectrum.coe_unitOfPrime]
  rw [hfact, hcoe]
  exact FractionalIdeal.count_finprod K v _ hev

/-- On a prime `w` of `𝓞 L`, `fractionalRelNorm` sends `w` to `(w ∩ 𝓞 K) ^ f(w | w ∩ 𝓞 K)`. -/
@[simp]
theorem fractionalRelNorm_unitOfPrime (w : HeightOneSpectrum (𝓞 L)) :
    fractionalRelNorm K L (w.unitOfPrime L) =
      (w.under (𝓞 K)).unitOfPrime K ^ w.asIdeal.inertiaDeg (𝓞 K) := by
  change ∏ᶠ w' : HeightOneSpectrum (𝓞 L),
    (w'.under (𝓞 K)).unitOfPrime K ^ ((w'.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
      FractionalIdeal.count L w' ((w.unitOfPrime L : (FractionalIdeal (𝓞 L)⁰ L)ˣ) :
        FractionalIdeal (𝓞 L)⁰ L)) = _
  rw [finprod_eq_single _ w]
  · rw [HeightOneSpectrum.coe_unitOfPrime, count_coeIdeal_heightOneSpectrum, ite_eq_left rfl,
      mul_one, zpow_natCast]
  · intro w' hw'
    rw [HeightOneSpectrum.coe_unitOfPrime, count_coeIdeal_heightOneSpectrum, ite_eq_right hw',
      mul_zero, zpow_zero]

/-- `fractionalRelNorm` agrees with `Ideal.relNorm (𝓞 K)` on every nonzero integral ideal. -/
theorem fractionalRelNorm_coeIdeal (I : (Ideal (𝓞 L))⁰) :
    (fractionalRelNorm K L (Units.mk0 (I.1 : FractionalIdeal (𝓞 L)⁰ L)
        (FractionalIdeal.coeIdeal_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp I.2))) :
      FractionalIdeal (𝓞 K)⁰ K) =
      ((Ideal.relNorm (𝓞 K) I.1 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
  have hI0 : I.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp I.2
  have : Module.Finite (𝓞 K) (𝓞 L) := Module.Finite.of_restrictScalars_finite ℤ _ _
  let ιL : (Ideal (𝓞 L))⁰ →* (FractionalIdeal (𝓞 L)⁰ L)ˣ :=
    { toFun := fun J ↦ Units.mk0 (J.1 : FractionalIdeal (𝓞 L)⁰ L)
        (FractionalIdeal.coeIdeal_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp J.2))
      map_one' := Units.ext (by simp)
      map_mul' := fun J₁ J₂ ↦ Units.ext (by simp [FractionalIdeal.coeIdeal_mul]) }
  let ιK : (Ideal (𝓞 K))⁰ →* (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    { toFun := fun J ↦ Units.mk0 (J.1 : FractionalIdeal (𝓞 K)⁰ K)
        (FractionalIdeal.coeIdeal_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp J.2))
      map_one' := Units.ext (by simp)
      map_mul' := fun J₁ J₂ ↦ Units.ext (by simp [FractionalIdeal.coeIdeal_mul]) }
  suffices hU : fractionalRelNorm K L (ιL I) = ιK (Ideal.relNorm0 (𝓞 K) I) by
    exact congrArg Units.val hU
  have hprime : ∀ w : HeightOneSpectrum (𝓞 L),
      fractionalRelNorm K L (ιL ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩) =
        ιK (Ideal.relNorm0 (𝓞 K) ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩) := by
    intro w
    have hw_eq : ιL ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩ = w.unitOfPrime L :=
      Units.ext (by simp [ιL, HeightOneSpectrum.coe_unitOfPrime])
    rw [hw_eq, fractionalRelNorm_unitOfPrime]
    apply Units.ext
    have : w.asIdeal.IsMaximal := w.isMaximal
    have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
    have hrel : Ideal.relNorm (𝓞 K) w.asIdeal =
        (w.under (𝓞 K)).asIdeal ^ w.asIdeal.inertiaDeg (𝓞 K) :=
      Ideal.relNorm_eq_pow_of_isMaximal (R := 𝓞 K) (S := 𝓞 L) (p := (w.under (𝓞 K)).asIdeal)
        (P := w.asIdeal)
    simp only [ιK, Ideal.coe_relNorm0, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, hrel,
      Units.val_pow_eq_pow_val, HeightOneSpectrum.coe_unitOfPrime, FractionalIdeal.coeIdeal_pow]
  -- Factor `I.1 = ∏ᶠ w, w ^ count(w, I)` via `Ideal.finprod_heightOneSpectrum_factorization`.
  have hfac := (Ideal.finprod_heightOneSpectrum_factorization hI0).symm
  let e : HeightOneSpectrum (𝓞 L) → ℕ :=
    fun w ↦ (Associates.mk w.asIdeal).count (Associates.mk I.1).factors
  have hsupp : Function.HasFiniteMulSupport fun w : HeightOneSpectrum (𝓞 L) ↦ w.asIdeal ^ e w :=
    Ideal.hasFiniteMulSupport_asIdeal_pow_of_le_count hI0 e (fun _ ↦ le_rfl)
  have hms0 : Function.HasFiniteMulSupport fun w : HeightOneSpectrum (𝓞 L) ↦
      (⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩ : (Ideal (𝓞 L))⁰) ^ e w := by
    refine hsupp.subset fun w hw h1 ↦ hw ?_
    exact Subtype.ext (by simpa using h1)
  have hI_prod : I = ∏ᶠ w : HeightOneSpectrum (𝓞 L),
      (⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩ : (Ideal (𝓞 L))⁰) ^ e w := by
    apply Subtype.ext
    have hmap := (MonoidHom.map_finprod (Submonoid.subtype (Ideal (𝓞 L))⁰) hms0).symm
    change I.1 = (Submonoid.subtype (Ideal (𝓞 L))⁰) _
    rw [← hmap]
    simpa [HeightOneSpectrum.maxPowDividing, e] using hfac
  conv_lhs => rw [hI_prod]
  conv_rhs => rw [hI_prod]
  change ((fractionalRelNorm K L).comp ιL) (∏ᶠ w, _) = (ιK.comp (Ideal.relNorm0 (𝓞 K))) (∏ᶠ w, _)
  rw [MonoidHom.map_finprod ((fractionalRelNorm K L).comp ιL) hms0,
    MonoidHom.map_finprod (ιK.comp (Ideal.relNorm0 (𝓞 K))) hms0]
  refine finprod_congr fun w ↦ ?_
  simp only [MonoidHom.comp_apply, map_pow, hprime w]

/-- **Compatibility with the idele norm**:
`toFractionalIdeal (toFiniteIdele (ideleNormMap K L y)) = fractionalRelNorm (toFractionalIdeal (toFiniteIdele y))`. -/
theorem toFractionalIdeal_ideleNormMap (y : IdeleGroup (𝓞 L) L) :
    toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 K) K (ideleNormMap K L y)) =
      fractionalRelNorm K L (toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 L) L y)) := by
  refine units_fractionalIdeal_ext_of_count fun v ↦ ?_
  rw [count_coe_toFractionalIdeal, count_fractionalRelNorm]
  simp_rw [count_coe_toFractionalIdeal]
  -- Use `norm_ideleFiniteCoord_ideleNormMap`: both sides are powers of `v.asIdeal.absNorm > 1`.
  have hnorm := norm_ideleFiniteCoord_ideleNormMap (K := K) (L := L) v y
  have hfin : Set.Finite {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.LiesOver v.asIdeal} := by
    have hsub : {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.LiesOver v.asIdeal} ⊆
        (fun w : HeightOneSpectrum (𝓞 L) ↦ w.asIdeal) ⁻¹' (v.asIdeal.primesOver (𝓞 L)) :=
      fun w hw ↦ ⟨w.isPrime, hw⟩
    exact ((Algebra.QuasiFinite.finite_primesOver (S := 𝓞 L) v.asIdeal).preimage
      (fun a _ b _ hab ↦ HeightOneSpectrum.ext hab)).subset hsub
  let _ : Fintype {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal} := hfin.fintype
  have h1lt : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
    have hpos : 0 < v.asIdeal.absNorm := by
      have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
      exact Nat.card_pos
    have hne1 : v.asIdeal.absNorm ≠ 1 := fun h1 ↦ v.isMaximal.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
    exact_mod_cast (show 1 < v.asIdeal.absNorm by omega)
  rw [norm_ideleFiniteCoord_eq_absNorm_zpow v (ideleNormMap K L y), finprod_eq_prod_of_fintype] at hnorm
  have hrhs : (∏ w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal},
      ‖(w.1.ideleFiniteCoord y : w.1.adicCompletion L)‖) =
      (v.asIdeal.absNorm : ℝ) ^
        (-∑ w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal},
          (w.1.asIdeal.inertiaDeg (𝓞 K) : ℤ) *
            adicOrd (IdeleGroup.toFiniteIdele (𝓞 L) L y) w.1) := by
    rw [← Finset.sum_neg_distrib, ← prod_zpow_eq_zpow_sum_real _ (by linarith)]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    have : w.1.asIdeal.LiesOver v.asIdeal := w.2
    have : Finite (𝓞 L ⧸ w.1.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.1.ne_bot
    have hcard : w.1.asIdeal.absNorm = v.asIdeal.absNorm ^ w.1.asIdeal.inertiaDeg (𝓞 K) := by
      simpa only [natCard_residueField_adicCompletion_eq_absNorm] using
        natCard_residueField_adicCompletion_eq_pow_inertiaDeg (K := K) (L := L) v w.1
    rw [norm_ideleFiniteCoord_eq_absNorm_zpow w.1 y, hcard, Nat.cast_pow, ← zpow_natCast,
      ← zpow_mul]
    congr 1; ring
  rw [hrhs] at hnorm
  have hexp := neg_inj.mp (zpow_right_injective₀ (by linarith) (by linarith) hnorm)
  let e : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal} ≃
      {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) = v} :=
    Equiv.subtypeEquivRight fun w ↦
      ⟨fun hw ↦ HeightOneSpectrum.ext hw.over.symm, fun hw ↦ ⟨congrArg HeightOneSpectrum.asIdeal hw.symm⟩⟩
  let _ : Fintype {w : HeightOneSpectrum (𝓞 L) // w.under (𝓞 K) = v} := Fintype.ofEquiv _ e
  rw [finsum_eq_sum_of_fintype, hexp]
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

end FractionalRelNorm

/-! ### Ideals of `L` prime to `𝔪` and the norm subgroup `N_{L/K}(I_L(𝔪))` -/

section NormSubgroup

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- The finite set of primes of `𝓞 L` lying over a finite set `S` of primes of `𝓞 K`. -/
noncomputable def primesAbove (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Finset (HeightOneSpectrum (𝓞 L)) :=
  (S.finite_toSet.biUnion fun v _ ↦ finite_under_eq K L v).toFinset

theorem mem_primesAbove_iff (S : Finset (HeightOneSpectrum (𝓞 K)))
    (w : HeightOneSpectrum (𝓞 L)) :
    w ∈ primesAbove K L S ↔ w.under (𝓞 K) ∈ S := by
  simp only [primesAbove, Set.Finite.mem_toFinset, Set.mem_iUnion, Finset.mem_coe,
    Set.mem_ofPred_eq, exists_prop, exists_eq_right']

/-- Marcus's `I_L(𝔪)`: invertible fractional ideals of `L` prime to every prime above `𝔪₀`. -/
noncomputable abbrev idealsPrimeToOver (𝔪 : Modulus K) :
    Subgroup (FractionalIdeal (𝓞 L)⁰ L)ˣ :=
  TauCeti.NumberFieldArithmetic.idealsAway L (primesAbove K L 𝔪.support)

/-- The relative norm maps `I_L(𝔪)` into `I(𝔪)`. -/
theorem fractionalRelNorm_mem_idealsPrimeTo (𝔪 : Modulus K) {I : (FractionalIdeal (𝓞 L)⁰ L)ˣ}
    (hI : I ∈ idealsPrimeToOver K L 𝔪) :
    fractionalRelNorm K L I ∈ idealsPrimeTo 𝔪 := by
  rw [idealsPrimeTo, TauCeti.NumberFieldArithmetic.mem_idealsAway_iff]
  intro v hv
  rw [count_fractionalRelNorm]
  refine finsum_eq_zero_of_forall_eq_zero fun w ↦ ?_
  have hw : w.1 ∈ primesAbove K L 𝔪.support :=
    (mem_primesAbove_iff K L 𝔪.support w.1).mpr (by rw [w.2]; exact hv)
  have h0 := TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mp hI w.1 hw
  rw [h0, mul_zero]

/-- The relative norm restricted to `I_L(𝔪) →* I(𝔪)`. -/
noncomputable def fractionalRelNormPrimeTo (𝔪 : Modulus K) :
    idealsPrimeToOver K L 𝔪 →* idealsPrimeTo 𝔪 :=
  ((fractionalRelNorm K L).comp (idealsPrimeToOver K L 𝔪).subtype).codRestrict
    (idealsPrimeTo 𝔪) fun I ↦ fractionalRelNorm_mem_idealsPrimeTo K L 𝔪 I.2

/-- Marcus's `N_{L/K}(I_L(𝔪))` as a subgroup of `I(𝔪)`. -/
noncomputable def normImagePrimeTo (𝔪 : Modulus K) : Subgroup (idealsPrimeTo 𝔪) :=
  (fractionalRelNormPrimeTo K L 𝔪).range

/-- **Existence of an upper modulus `𝔫'` of `L`** whose support contains all primes above `𝔪₀` and
such that `ideleNormMap K L` sends `ideleCongrOneSubgroup 𝔫'` into `ideleCongrOneSubgroup 𝔪`. -/
theorem exists_modulus_ideleNormMap_mem_ideleCongrOneSubgroup (𝔪 : Modulus K) :
    ∃ 𝔫' : Modulus L,
      primesAbove K L 𝔪.support ⊆ 𝔫'.support ∧
      ∀ y ∈ ideleCongrOneSubgroup 𝔫', ideleNormMap K L y ∈ ideleCongrOneSubgroup 𝔪 := by
  have hopenK : IsOpen (ideleCongrOneSubgroup 𝔪 : Set (IdeleGroup (𝓞 K) K)) :=
    Subgroup.isOpen_mono (ideleCongruenceSubgroup_le_ideleCongrOneSubgroup 𝔪)
      (isOpen_ideleCongruenceSubgroup 𝔪)
  let V : Subgroup (IdeleGroup (𝓞 L) L) :=
    (ideleCongrOneSubgroup 𝔪).comap (ideleNormMap K L).toMonoidHom
  have hopenL : IsOpen (V : Set (IdeleGroup (𝓞 L) L)) :=
    hopenK.preimage (continuous_ideleNormMap (K := K) (L := L))
  obtain ⟨𝔫, h𝔫⟩ := exists_ideleCongruenceSubgroup_le_of_isOpen V hopenL
  let extra : Ideal (𝓞 L) := ∏ w ∈ primesAbove K L 𝔪.support, w.asIdeal
  have hextra0 : extra ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w _ ↦ by rw [Ideal.zero_eq_bot]; exact w.ne_bot
  have hprod0 : 𝔫.finitePart * extra ≠ ⊥ := by
    rw [ne_eq, ← Ideal.zero_eq_bot]
    exact mul_ne_zero 𝔫.finitePart_ne_zero hextra0
  let 𝔫' : Modulus L := ⟨𝔫.finitePart * extra, hprod0, 𝔫.infinitePart⟩
  have h𝔫_dvd : 𝔫 ∣ 𝔫' := ⟨dvd_mul_right _ _, Finset.Subset.refl _⟩
  have hsub_supp : primesAbove K L 𝔪.support ⊆ 𝔫'.support := by
    intro w hw
    rw [Modulus.mem_support_iff]
    exact (Finset.dvd_prod_of_mem _ hw).trans (dvd_mul_left _ _)
  refine ⟨𝔫', hsub_supp, fun y hy ↦ ?_⟩
  let y_fin : IdeleGroup (𝓞 L) L :=
    ∏ w ∈ 𝔫'.support, IdeleGroup.ofAdicCompletion (𝓞 L) L w (w.ideleFiniteCoord y)
  let y_inf : IdeleGroup (𝓞 L) L :=
    ∏ w : InfinitePlace L, IdeleGroup.ofCompletion (𝓞 L) L w (w.ideleInfiniteCoord y)
  let y_cut : IdeleGroup (𝓞 L) L := y_fin * y_inf
  have hycut_fin (w : HeightOneSpectrum (𝓞 L)) :
      w.ideleFiniteCoord y_cut = if w ∈ 𝔫'.support then w.ideleFiniteCoord y else 1 := by
    rw [map_mul, w.ideleFiniteCoord_prod_ofAdicCompletion 𝔫'.support _,
      show w.ideleFiniteCoord y_inf = 1 by simp [y_inf, map_prod], mul_one]
  have hycut_inf (w : InfinitePlace L) : w.ideleInfiniteCoord y_cut = w.ideleInfiniteCoord y := by
    rw [map_mul, show w.ideleInfiniteCoord y_fin = 1 by simp [y_fin, map_prod], one_mul,
      w.ideleInfiniteCoord_prod_ofCompletion Finset.univ _, ite_eq_left (Finset.mem_univ w)]
  have hycut_mem : y_cut ∈ ideleCongruenceSubgroup 𝔫' := by
    rw [mem_ideleCongruenceSubgroup_iff]
    obtain ⟨hyf, hyi⟩ := mem_ideleCongrOneSubgroup_iff.mp hy
    refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · rw [hycut_fin, ite_eq_right (fun hm ↦ hw ((Modulus.mem_support_iff 𝔫' w).mp hm))]
      simp
    · rw [hycut_fin, ite_eq_left ((Modulus.mem_support_iff 𝔫' w).mpr hw)]
      exact hyf w hw
    · rw [hycut_inf]
      exact hyi w hw
  have hnorm_cut : ideleNormMap K L y_cut ∈ ideleCongrOneSubgroup 𝔪 :=
    h𝔫 (ideleCongruenceSubgroup_antitone h𝔫_dvd hycut_mem)
  obtain ⟨hcf, hci⟩ := mem_ideleCongrOneSubgroup_iff.mp hnorm_cut
  refine mem_ideleCongrOneSubgroup_iff.mpr ⟨fun v hv ↦ ?_, fun w hw ↦ ?_⟩
  · have hcoord : v.ideleFiniteCoord (ideleNormMap K L y) =
        v.ideleFiniteCoord (ideleNormMap K L y_cut) := by
      rw [ideleFiniteCoord_ideleNormMap, ideleFiniteCoord_ideleNormMap]
      refine finprod_congr fun w ↦ ?_
      have hwu : w.1.under (𝓞 K) = v := HeightOneSpectrum.ext w.2.over.symm
      have hw_supp : w.1 ∈ 𝔫'.support :=
        hsub_supp ((mem_primesAbove_iff K L 𝔪.support w.1).mpr
          (by rw [hwu]; exact (Modulus.mem_support_iff 𝔪 v).mpr hv))
      rw [hycut_fin, ite_eq_left hw_supp]
    rw [hcoord]
    exact hcf v hv
  · have hcoord : w.1.ideleInfiniteCoord (ideleNormMap K L y) =
        w.1.ideleInfiniteCoord (ideleNormMap K L y_cut) := by
      rw [ideleInfiniteCoord_ideleNormMap, ideleInfiniteCoord_ideleNormMap]
      refine finprod_congr fun w' ↦ ?_
      rw [hycut_inf]
    rw [hcoord]
    exact hci w hw

end NormSubgroup

/-! ### Artin reciprocity kernel and norm-index equality -/

section Reciprocity

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsAbelianGalois K L]

/-- Every norm of a prime of `L` outside `𝔪` lies in the kernel of the Artin map `Φ_𝔪`. -/
theorem artinHomAway_fractionalRelNorm_unitOfPrime {𝔪 : Modulus K} (h : IsAdmissibleModulus K L 𝔪)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w ∉ primesAbove K L 𝔪.support) :
    TauCeti.NumberFieldArithmetic.artinHomAway TauCeti.algEquiv_commute_of_isAbelianGalois
      𝔪.support h.isUnramifiedAway
      ⟨fractionalRelNorm K L (w.unitOfPrime L),
        fractionalRelNorm_mem_idealsPrimeTo K L 𝔪
          (TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mpr fun w' hw' ↦ by
            rw [HeightOneSpectrum.coe_unitOfPrime, count_coeIdeal_heightOneSpectrum,
              ite_eq_right (fun (heq : w' = w) ↦ hw (heq ▸ hw'))])⟩ = 1 := by
  set v := w.under (𝓞 K)
  have hv : v ∉ 𝔪.support := fun hv' ↦ hw ((mem_primesAbove_iff K L 𝔪.support w).mpr hv')
  have hv_mem : v.asIdeal ∈ integralIdealsPrimeTo 𝔪 := by
    rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff]
    refine ⟨v.ne_bot, fun v' hv' hdvd ↦ ?_⟩
    have heq : v' = v := HeightOneSpectrum.ext
      (v.isMaximal.eq_of_le v'.isPrime.ne_top (Ideal.le_of_dvd hdvd)).symm
    exact hv (heq ▸ hv')
  let I_v : integralIdealsPrimeTo 𝔪 := ⟨v.asIdeal, hv_mem⟩
  let J_v : idealsPrimeTo 𝔪 := TauCeti.NumberFieldArithmetic.integralIdealsAwayHom K 𝔪.support I_v
  have hJv : (J_v : (FractionalIdeal (𝓞 K)⁰ K)ˣ) = v.unitOfPrime K :=
    Units.ext (by
      rw [HeightOneSpectrum.coe_unitOfPrime]
      exact TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom 𝔪.support I_v)
  have hpow : ∀ hmem, (⟨fractionalRelNorm K L (w.unitOfPrime L), hmem⟩ : idealsPrimeTo 𝔪) =
      J_v ^ w.asIdeal.inertiaDeg (𝓞 K) := fun _ ↦ by
    apply Subtype.ext
    simp only [Subgroup.coe_pow, hJv, fractionalRelNorm_unitOfPrime]
    rfl
  rw [hpow, map_pow, ← rayClassArtinMap_rayClassMk h J_v]
  have : (I_v : Ideal (𝓞 K)).IsMaximal := v.isMaximal
  have : w.asIdeal.LiesOver (I_v : Ideal (𝓞 K)) := ⟨rfl⟩
  have hord := orderOf_rayClassArtinMap_idealClass h I_v w.asIdeal
  rw [idealClass_apply] at hord
  rw [← hord]
  exact pow_orderOf_eq_one _

/-- **Kernel of the ideal-theoretic Artin map**: for an admissible modulus `𝔪` of `L/K`,
`ker Φ_𝔪 = P_𝔪 · N_{L/K}(I_L(𝔪))` inside `I(𝔪)`. -/
theorem ker_artinHomAway_eq {𝔪 : Modulus K} (h : IsAdmissibleModulus K L 𝔪) :
    (TauCeti.NumberFieldArithmetic.artinHomAway TauCeti.algEquiv_commute_of_isAbelianGalois
        𝔪.support h.isUnramifiedAway).ker =
      ray 𝔪 ⊔ normImagePrimeTo K L 𝔪 := by
  apply le_antisymm
  · intro I hI
    rw [MonoidHom.mem_ker] at hI
    have hker : rayClassMk 𝔪 I ∈ (rayClassArtinMap 𝔪 h).ker := by
      rw [MonoidHom.mem_ker, rayClassArtinMap_rayClassMk]
      exact hI
    rw [ker_rayClassArtinMap h] at hker
    obtain ⟨c, ⟨cL, rfl⟩, hc⟩ := Subgroup.mem_map.mp hker
    obtain ⟨𝔫', hsupp, hnorm_mem⟩ := exists_modulus_ideleNormMap_mem_ideleCongrOneSubgroup K L 𝔪
    obtain ⟨y₀, rfl⟩ := QuotientGroup.mk_surjective cL
    obtain ⟨α, hα⟩ := exists_unitEmbedding_mul_mem_ideleCongrOneSubgroup 𝔫' y₀
    let y : IdeleGroup (𝓞 L) L := IdeleGroup.unitEmbedding (𝓞 L) L α * y₀
    have hy_mk : (y : IdeleClassGroup (𝓞 L) L) = (y₀ : IdeleClassGroup (𝓞 L) L) := by
      change QuotientGroup.mk (IdeleGroup.unitEmbedding (𝓞 L) L α * y₀) = QuotientGroup.mk y₀
      rw [mul_comm, QuotientGroup.mk_mul_of_mem y₀ (MonoidHom.mem_range.mpr ⟨α, rfl⟩)]
    have hy_prime : toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 L) L y) ∈
        idealsPrimeToOver K L 𝔪 := by
      have h1 := toFractionalIdeal_toFiniteIdele_mem_idealsPrimeTo hα
      rw [TauCeti.NumberFieldArithmetic.mem_idealsAway_iff]
      intro w hw
      exact TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mp h1 w (hsupp hw)
    let J : idealsPrimeToOver K L 𝔪 := ⟨toFractionalIdeal (IdeleGroup.toFiniteIdele (𝓞 L) L y), hy_prime⟩
    let N : idealsPrimeTo 𝔪 := fractionalRelNormPrimeTo K L 𝔪 J
    have hNy : ideleNormMap K L y ∈ ideleCongrOneSubgroup 𝔪 := hnorm_mem y hα
    have hN_eq : rayClassMk 𝔪 N = rayClassMk 𝔪 I := by
      rw [← hc, ← hy_mk]
      change rayClassMk 𝔪 N = rayClassQuotient 𝔪 (ideleClassNormMap K L (y : IdeleClassGroup (𝓞 L) L))
      rw [ideleClassNormMap_mk, rayClassQuotient_mk_of_mem hNy]
      congr 1
      apply Subtype.ext
      exact (toFractionalIdeal_ideleNormMap K L y).symm
    have hray : I * N⁻¹ ∈ ray 𝔪 := by
      rw [← rayClassMk_eq_one_iff, map_mul, map_inv, hN_eq, mul_inv_cancel]
    have hsplit : I = (I * N⁻¹) * N := by simp
    rw [hsplit]
    exact Subgroup.mul_mem_sup hray ⟨J, rfl⟩
  · refine sup_le ?_ ?_
    · intro I hI
      rw [MonoidHom.mem_ker, ← rayClassArtinMap_rayClassMk h I, rayClassMk_eq_one_iff.mpr hI,
        map_one]
    · rintro _ ⟨J, rfl⟩
      rw [MonoidHom.mem_ker]
      have hfinS : (Function.mulSupport fun w : HeightOneSpectrum (𝓞 L) ↦
          w.unitOfPrime L ^ FractionalIdeal.count L w (J.1 : FractionalIdeal (𝓞 L)⁰ L)).Finite :=
        (Filter.eventually_cofinite.mp (eventually_count_eq_zero L J.1)).subset fun _ hw hc ↦
          hw (by simp [hc])
      have hJ_fac : J.1 = ∏ᶠ w : HeightOneSpectrum (𝓞 L),
          w.unitOfPrime L ^ FractionalIdeal.count L w (J.1 : FractionalIdeal (𝓞 L)⁰ L) := by
        obtain ⟨x, hx⟩ := toFractionalIdeal_surjective (R := 𝓞 L) (K := L) J.1
        rw [← hx]
        conv_lhs => rw [toFractionalIdeal_apply]
        exact finprod_congr fun w ↦ by rw [count_coe_toFractionalIdeal]
      let S : Finset (HeightOneSpectrum (𝓞 L)) := hfinS.toFinset
      have hw_not_mem : ∀ w ∈ S, w ∉ primesAbove K L 𝔪.support := by
        intro w hwS hwP
        have h0 := TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mp J.2 w hwP
        have hne : w.unitOfPrime L ^ FractionalIdeal.count L w (J.1 : FractionalIdeal (𝓞 L)⁰ L) ≠ 1 :=
          hfinS.mem_toFinset.mp hwS
        exact hne (by simp [h0])
      have hJ_prod : fractionalRelNormPrimeTo K L 𝔪 J =
          ∏ w ∈ S.attach,
            (⟨fractionalRelNorm K L (w.1.unitOfPrime L),
              fractionalRelNorm_mem_idealsPrimeTo K L 𝔪
                (TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mpr fun w' hw' ↦ by
                  rw [HeightOneSpectrum.coe_unitOfPrime, count_coeIdeal_heightOneSpectrum,
                    ite_eq_right (fun (heq : w' = w.1) ↦ hw_not_mem w.1 w.2 (heq ▸ hw'))])⟩ :
              idealsPrimeTo 𝔪) ^
              FractionalIdeal.count L w.1 (J.1 : FractionalIdeal (𝓞 L)⁰ L) := by
        apply Subtype.ext
        change fractionalRelNorm K L J.1 = _
        conv_lhs =>
          rw [hJ_fac, MonoidHom.map_finprod (fractionalRelNorm K L) hfinS,
            finprod_eq_prod_of_mulSupport_subset _ (s := S) (fun w hw ↦ by
              rw [Function.mem_mulSupport] at hw
              simp only [S, Finset.mem_coe, Set.Finite.mem_toFinset]
              intro h1
              dsimp only at h1
              exact hw (by rw [h1, map_one])),
            ← Finset.prod_attach S]
        change ∏ x ∈ S.attach, _ = (idealsPrimeTo 𝔪).subtype (∏ w ∈ S.attach, _)
        rw [map_prod]
        refine Finset.prod_congr rfl fun w _ ↦ ?_
        simp only [Subgroup.coe_subtype, map_zpow]
      let _ : CommGroup Gal(L/K) := ⟨fun x y ↦ IsMulCommutative.is_comm.comm x y⟩
      rw [hJ_prod, map_prod]
      refine Finset.prod_eq_one fun w _ ↦ ?_
      rw [map_zpow, artinHomAway_fractionalRelNorm_unitOfPrime h w.1 (hw_not_mem w.1 w.2),
        one_zpow]

end Reciprocity

end Aux.ch8_x55

open Aux.ch8_x55 in
/-- **`X55`** (norm-index equality and Artin reciprocity on ideals) — Marcus, Exercises 8.13–8.14
(p. 172). For a finite abelian extension `L/K` of number fields and an admissible modulus `𝔪` of `K`:
(1) `fractionalRelNorm K L` extends `Ideal.relNorm (𝓞 K)` on nonzero integral ideals and sends
each prime `Q` of `𝓞 L` to `(Q ∩ 𝓞 K) ^ f(Q | Q ∩ 𝓞 K)`;
(2) the kernel of the ideal-theoretic Artin map `Φ_𝔪 : I(𝔪) → Gal(L/K)` is
`P_𝔪 · N_{L/K}(I_L(𝔪))`;
(3) `[I(𝔪) : P_𝔪 · N_{L/K}(I_L(𝔪))] = [L : K]`;
(4) `I(𝔪) / (P_𝔪 · N_{L/K}(I_L(𝔪))) ≃* Gal(L/K)`. -/
theorem X55.normIndex {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L] (𝔪 : Modulus K) (h : IsAdmissibleModulus K L 𝔪) :
    (∀ I : (Ideal (𝓞 L))⁰,
      (fractionalRelNorm K L (Units.mk0 (I.1 : FractionalIdeal (𝓞 L)⁰ L)
          (FractionalIdeal.coeIdeal_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp I.2))) :
        FractionalIdeal (𝓞 K)⁰ K) =
        ((Ideal.relNorm (𝓞 K) I.1 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)) ∧
    (∀ w : HeightOneSpectrum (𝓞 L),
      fractionalRelNorm K L (w.unitOfPrime L) =
        (w.under (𝓞 K)).unitOfPrime K ^ w.asIdeal.inertiaDeg (𝓞 K)) ∧
    (TauCeti.NumberFieldArithmetic.artinHomAway TauCeti.algEquiv_commute_of_isAbelianGalois
        𝔪.support h.isUnramifiedAway).ker = ray 𝔪 ⊔ normImagePrimeTo K L 𝔪 ∧
    (ray 𝔪 ⊔ normImagePrimeTo K L 𝔪).index = Module.finrank K L ∧
    Nonempty ((idealsPrimeTo 𝔪 ⧸ (ray 𝔪 ⊔ normImagePrimeTo K L 𝔪)) ≃* (L ≃ₐ[K] L)) := by
  have hker := ker_artinHomAway_eq h
  have hsurj : Function.Surjective (TauCeti.NumberFieldArithmetic.artinHomAway
      TauCeti.algEquiv_commute_of_isAbelianGalois 𝔪.support h.isUnramifiedAway) := by
    rw [← rayClassArtinMap_comp_rayClassMk h]
    exact (rayClassArtinMap_surjective h).comp (rayClassMk_surjective 𝔪)
  refine ⟨fractionalRelNorm_coeIdeal K L, fractionalRelNorm_unitOfPrime K L, hker, ?_, ?_⟩
  · rw [← hker, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top,
      IsGalois.card_aut_eq_finrank]
  · exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ hsurj)⟩

end Marcus
