import Marcus.Ch6.Defs
import TauCeti.RingTheory.DedekindDomain.Totient
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Finite
import TauCeti.NumberTheory.NumberField.Global.RayClass.Narrow.Basic
import TauCeti.NumberTheory.NumberField.Global.RayClass.ClassNumber
import TauCeti.NumberTheory.NumberField.Global.RayClass.Rat
import TauCeti.NumberTheory.NumberField.Global.RayClass.Count.Asymptotic
import TauCeti.NumberTheory.NumberField.Global.RayClass.MainTerm

/-!
# Marcus, Chapter 6 — exercises (`X40`, `X41`, `X43`, `X44`)

* `X40`: narrow ideal classes: the narrow relation, `h⁺ = h 2^r / [U : U⁺]`, the forgetful map
  to the class group, and `i_C(t) = κ⁺ t + O(t^{1-1/n})` with `h⁺ κ⁺ = h κ`;
* `X41`: ray classes for every modulus (in particular `M · ∞`): finiteness, the identity class,
  and `i_C(t) = κ_𝔪 t + O(t^{1-1/n})` with `κ_𝔪` independent of the class;
* `X43`: counting integers in a residue class (the dossier's count is false and is corrected),
  and the ray class group of `ℚ` modulo `(m)·∞` is `(ℤ/m)ˣ`;
* `X44`: the totient `Φ(I) = |(R/I)ˣ|`: multiplicativity, prime powers, `Σ_{D ∣ I} Φ(D) = ‖I‖`
  and the product formula.
-/

open NumberField NumberField.InfinitePlace
open TauCeti.GlobalNumberFields
open IsDedekindDomain
open Filter Topology Asymptotics Module
open scoped nonZeroDivisors Real

namespace Marcus

namespace Aux.ch6

/-- Positivity under every real embedding `K →+* ℝ` is total positivity at the real places. -/
theorem forall_ringHom_pos_iff {K : Type*} [Field K] (x : K) :
    (∀ σ : K →+* ℝ, 0 < σ x) ↔ IsTotallyPositive x := by
  refine ⟨fun h w hw ↦ h _, fun h σ ↦ ?_⟩
  set φ : K →+* ℂ := Complex.ofRealHom.comp σ with hφdef
  have hφ : ComplexEmbedding.IsReal φ := by
    rw [ComplexEmbedding.isReal_iff]
    ext y
    simp [φ, ComplexEmbedding.conjugate_coe_eq]
  have hw : (InfinitePlace.mk φ).IsReal := ⟨φ, hφ, rfl⟩
  have key : embedding_of_isReal hw x = σ x := by
    apply Complex.ofReal_injective
    rw [embedding_of_isReal_apply, embedding_mk_eq_of_isReal hφ]
    rfl
  exact key ▸ h _ hw

variable (K : Type*) [Field K] [NumberField K]

/-! ### Narrow classes -/

/-- The count `i_C(t)` for a narrow class `C` (`X40`): nonzero integral ideals of norm `≤ t`
in `C`. -/
noncomputable def narrowClassIdealCount (c : NarrowClassGroup K) (t : ℝ) : ℕ :=
  Nat.card {I : (Ideal (𝓞 K))⁰ //
    (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ t ∧ NarrowClassGroup.mk0 I = c}

/-- Integral ideals prime to the narrow modulus are exactly the nonzero ideals. -/
noncomputable def narrowIdealsEquiv : integralIdealsPrimeTo (narrowModulus K) ≃ (Ideal (𝓞 K))⁰ :=
  Equiv.subtypeEquiv (Equiv.refl _) fun I ↦ by
    rw [Equiv.refl_apply, Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff,
      narrowModulus_support, mem_nonZeroDivisors_iff_ne_zero]
    simp

theorem narrowEquiv_idealClass (I : integralIdealsPrimeTo (narrowModulus K)) :
    narrowEquivNarrowClassGroup (idealClass (narrowModulus K) I) =
      NarrowClassGroup.mk0 (narrowIdealsEquiv K I) := by
  rw [idealClass_apply, narrowEquivNarrowClassGroup_rayClassMk, ← NarrowClassGroup.mk_mk0]
  congr 1

theorem narrowClassIdealCount_eq (c : NarrowClassGroup K) (t : ℝ) :
    narrowClassIdealCount K c t =
      rayClassIdealCountingFunction (narrowModulus K) (narrowEquivNarrowClassGroup.symm c) t := by
  rw [narrowClassIdealCount, rayClassIdealCountingFunction]
  symm
  refine Nat.card_congr (Equiv.subtypeEquiv (narrowIdealsEquiv K) fun I ↦ ?_)
  rw [MulEquiv.eq_symm_apply, narrowEquiv_idealClass, and_comm]
  rfl

theorem card_narrow_mul_index :
    Nat.card (NarrowClassGroup K) * (totallyPositiveIntegerUnits (K := K)).index =
      Nat.card (ClassGroup (𝓞 K)) * 2 ^ nrRealPlaces K := by
  rw [← Nat.card_congr (narrowEquivNarrowClassGroup (K := K)).toEquiv,
    card_rayClassGroup_narrowModulus_mul_index]

theorem index_totallyPositiveIntegerUnits_ne_zero :
    (totallyPositiveIntegerUnits (K := K)).index ≠ 0 := by
  intro h
  have h' := card_narrow_mul_index K
  rw [h, mul_zero] at h'
  exact mul_ne_zero Nat.card_pos.ne' (pow_ne_zero _ two_ne_zero) h'.symm

theorem narrow_isBigO (c : NarrowClassGroup K) :
    (fun t : ℝ ↦ (narrowClassIdealCount K c t : ℝ) - rayClassIdealMainTerm (narrowModulus K) * t)
      =O[atTop] fun t ↦ t ^ (1 - (finrank ℚ K : ℝ)⁻¹) := by
  have h := isBigO_rayClassIdealCountingFunction_sub (narrowModulus K)
    (narrowEquivNarrowClassGroup.symm c)
  convert h using 3 with t
  rw [narrowClassIdealCount_eq]

theorem card_narrow_mul_mainTerm :
    (Nat.card (NarrowClassGroup K) : ℝ) * rayClassIdealMainTerm (narrowModulus K) =
      classNumber K * kappa K := by
  have hc : (Nat.card (RayClassGroup (narrowModulus K)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [(C6.D3 K).2.2, rayClassIdealMainTerm_eq, narrowModulus_support, Finset.prod_empty, mul_one,
    ← Nat.card_congr (narrowEquivNarrowClassGroup (K := K)).toEquiv]
  field_simp

/-! ### Ray classes -/

/-- The modulus `M · ∞`: finite part `M` and every real place (the real places of TauCeti's
`narrowModulus`). -/
noncomputable def allRealPlacesModulus (M : Ideal (𝓞 K)) (hM : M ≠ ⊥) : Modulus K :=
  { narrowModulus K with finitePart := M, finitePart_ne_bot := hM }

/-! ### Counting integers in a residue class -/

theorem abs_card_Ioc_modEq_sub_le (m : ℕ) (hm : 0 < m) (a b : ℕ) :
    |((Finset.Ioc 0 b).filter (· ≡ a [MOD m])).card - (b : ℚ) / m| ≤ 1 := by
  have h := Nat.Ioc_filter_modEq_card 0 b hm a
  set C := ((Finset.Ioc 0 b).filter (· ≡ a [MOD m])).card with hCdef
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  set x : ℚ := ((b : ℚ) - a) / m with hx
  set y : ℚ := (((0 : ℕ) : ℚ) - a) / m with hy
  have hxy : x - y = b / m := by rw [hx, hy]; field_simp; push_cast; ring
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  have h3 := Int.floor_le y
  have h4 := Int.lt_floor_add_one y
  have hC : (C : ℚ) = ((max (⌊x⌋ - ⌊y⌋) 0 : ℤ) : ℚ) := by
    have := congrArg (fun z : ℤ ↦ (z : ℚ)) h
    simpa using this
  have hb : (0 : ℚ) ≤ b / m := by positivity
  rcases le_total (⌊x⌋ - ⌊y⌋) 0 with hle | hle
  · rw [max_eq_right hle] at hC
    have hle' : ((⌊x⌋ - ⌊y⌋ : ℤ) : ℚ) ≤ 0 := by exact_mod_cast hle
    push_cast at hle'
    rw [hC, abs_le]
    push_cast
    constructor <;> linarith
  · rw [max_eq_left hle] at hC
    rw [hC, abs_le]
    push_cast
    constructor <;> linarith

theorem card_eq_card_Ioc (m a : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Nat.card {k : ℕ // 1 ≤ k ∧ (k : ℝ) ≤ t ∧ k ≡ a [MOD m]} =
      ((Finset.Ioc 0 ⌊t⌋₊).filter (· ≡ a [MOD m])).card := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun k ↦ ?_)
  rw [Finset.mem_filter, Finset.mem_Ioc, Nat.le_floor_iff ht, Nat.one_le_iff_ne_zero,
    Nat.pos_iff_ne_zero, and_assoc]

/-! ### The totient of an ideal -/

variable {K}

/-- The generalized Euler totient `Φ(I) = |(R/I)ˣ|` of `X44`. -/
noncomputable def idealTotient (I : Ideal (𝓞 K)) : ℕ := Nat.card (𝓞 K ⧸ I)ˣ

omit [NumberField K] in
theorem idealTotient_mul {I J : Ideal (𝓞 K)} (h : I ⊔ J = ⊤) :
    idealTotient (I * J) = idealTotient I * idealTotient J := by
  rw [idealTotient, idealTotient, idealTotient, ← Nat.card_prod]
  exact Nat.card_congr ((Units.mapEquiv (Ideal.quotientMulEquivQuotientProd I J
    (Ideal.isCoprime_iff_sup_eq.mpr h)).toMulEquiv).trans MulEquiv.prodUnits).toEquiv

omit [NumberField K] in
theorem idealTotient_top : idealTotient (⊤ : Ideal (𝓞 K)) = 1 := by
  rw [idealTotient, Nat.card_eq_one_iff_unique]
  have : Subsingleton (𝓞 K ⧸ (⊤ : Ideal (𝓞 K))) := Ideal.Quotient.subsingleton_iff.mpr rfl
  exact ⟨⟨fun a b ↦ Units.ext (Subsingleton.elim _ _)⟩, ⟨1⟩⟩

theorem idealTotient_prime_pow {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥) {k : ℕ}
    (hk : 1 ≤ k) : idealTotient (P ^ k) = Ideal.absNorm P ^ (k - 1) * (Ideal.absNorm P - 1) := by
  have : P.IsMaximal := hP.isMaximal hP0
  have h := Ideal.card_units_quotient_pow_mul_card_quotient P (e := k) (by omega)
  rw [← Ideal.absNorm_eq_natCard, ← Ideal.absNorm_eq_natCard, map_pow] at h
  have hN : 0 < Ideal.absNorm P := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hP0)
  apply Nat.eq_of_mul_eq_mul_right hN
  rw [idealTotient, h]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  ring

theorem sum_range_idealTotient_pow {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥) (i : ℕ) :
    ∑ j ∈ Finset.range (i + 1), idealTotient (P ^ j) = Ideal.absNorm P ^ i := by
  induction i with
  | zero => simp [idealTotient_top]
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, idealTotient_prime_pow hP hP0 (by omega), Nat.add_sub_cancel]
    have hN : 1 ≤ Ideal.absNorm P := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hP0)
    rw [pow_succ]
    zify [hN]
    ring

theorem exists_finset_dvd {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    ∃ s : Finset (Ideal (𝓞 K)), ∀ D, D ∈ s ↔ D ∣ I := by
  classical
  have := UniqueFactorizationMonoid.fintypeSubtypeDvd I hI
  refine ⟨(Finset.univ : Finset {x // x ∣ I}).map (Function.Embedding.subtype _), fun D ↦ ?_⟩
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coe_subtype]
  exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.2, fun h ↦ ⟨⟨D, h⟩, rfl⟩⟩

omit [NumberField K] in
theorem mul_sup_eq_left {x y D₁ D₂ : Ideal (𝓞 K)} (hxy : x ⊔ y = ⊤) (h₁ : x ≤ D₁)
    (h₂ : y ≤ D₂) : D₁ * D₂ ⊔ x = D₁ := by
  apply le_antisymm (sup_le Ideal.mul_le_left h₁)
  have htop : D₂ ⊔ x = ⊤ := by
    rw [eq_top_iff, ← hxy]
    exact sup_le le_sup_right (le_sup_of_le_left h₂)
  calc D₁ = D₁ * (D₂ ⊔ x) := by rw [htop, Ideal.mul_top]
    _ = D₁ * D₂ ⊔ D₁ * x := Ideal.mul_sup _ _ _
    _ ≤ D₁ * D₂ ⊔ x := sup_le_sup_left Ideal.mul_le_right _

omit [NumberField K] in
theorem sup_mul_sup_eq {x y D : Ideal (𝓞 K)} (hxy : x ⊔ y = ⊤) (hD : x * y ≤ D) :
    (D ⊔ x) * (D ⊔ y) = D := by
  apply le_antisymm
  · rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
    exact sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_left) (sup_le Ideal.mul_le_right hD)
  · calc D = D * (x ⊔ y) := by rw [hxy, Ideal.mul_top]
      _ = D * x ⊔ D * y := Ideal.mul_sup _ _ _
      _ ≤ (D ⊔ x) * (D ⊔ y) := by
        refine sup_le ?_ (Ideal.mul_mono le_sup_left le_sup_right)
        rw [mul_comm]
        exact Ideal.mul_mono le_sup_right le_sup_left

theorem sum_idealTotient_dvd (I : Ideal (𝓞 K)) :
    I ≠ ⊥ → ∀ s : Finset (Ideal (𝓞 K)), (∀ D, D ∈ s ↔ D ∣ I) →
      ∑ D ∈ s, idealTotient D = Ideal.absNorm I := by
  refine UniqueFactorizationMonoid.induction_on_coprime
    (P := fun I : Ideal (𝓞 K) ↦ I ≠ ⊥ → ∀ s : Finset (Ideal (𝓞 K)), (∀ D, D ∈ s ↔ D ∣ I) →
      ∑ D ∈ s, idealTotient D = Ideal.absNorm I) I ?_ ?_ ?_ ?_
  · intro h
    exact (h Ideal.zero_eq_bot).elim
  · intro x hx _ s hs
    rw [Ideal.isUnit_iff] at hx
    subst hx
    have hs' : s = {⊤} := by
      ext D
      rw [hs, Finset.mem_singleton, Ideal.dvd_iff_le, top_le_iff]
    rw [hs', Finset.sum_singleton, idealTotient_top, Ideal.absNorm_top]
  · intro p i hp _ s hs
    have hsimg : s = (Finset.range (i + 1)).image (fun j ↦ p ^ j) := by
      ext D
      rw [hs, dvd_prime_pow hp, Finset.mem_image]
      simp only [associated_iff_eq, Finset.mem_range, Nat.lt_succ_iff]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, hj, rfl⟩
    rw [hsimg, Finset.sum_image fun a _ b _ h ↦ pow_injective_of_not_isUnit hp.not_isUnit
      hp.ne_zero h, map_pow]
    exact sum_range_idealTotient_pow (Ideal.isPrime_of_prime hp) hp.ne_zero i
  · intro x y hxy hx hy hxy0 s hs
    have hx0 : x ≠ ⊥ := fun h ↦ hxy0 (by rw [h, Ideal.bot_mul])
    have hy0 : y ≠ ⊥ := fun h ↦ hxy0 (by rw [h, Ideal.mul_bot])
    have hsup : x ⊔ y = ⊤ := by
      rw [← Ideal.isUnit_iff]
      exact hxy (Ideal.dvd_iff_le.mpr le_sup_left) (Ideal.dvd_iff_le.mpr le_sup_right)
    obtain ⟨sx, hsx⟩ := exists_finset_dvd hx0
    obtain ⟨sy, hsy⟩ := exists_finset_dvd hy0
    rw [map_mul, ← hx hx0 sx hsx, ← hy hy0 sy hsy, Finset.sum_mul_sum, ← Finset.sum_product']
    symm
    refine Finset.sum_nbij' (fun p ↦ p.1 * p.2) (fun D ↦ (D ⊔ x, D ⊔ y)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨D₁, D₂⟩ hp
      rw [Finset.mem_product, hsx, hsy] at hp
      rw [hs]
      exact mul_dvd_mul hp.1 hp.2
    · intro D hD
      rw [hs] at hD
      rw [Finset.mem_product, hsx, hsy]
      exact ⟨Ideal.dvd_iff_le.mpr le_sup_right, Ideal.dvd_iff_le.mpr le_sup_right⟩
    · rintro ⟨D₁, D₂⟩ hp
      rw [Finset.mem_product, hsx, hsy, Ideal.dvd_iff_le, Ideal.dvd_iff_le] at hp
      refine Prod.ext (mul_sup_eq_left hsup hp.1 hp.2) ?_
      show D₁ * D₂ ⊔ y = D₂
      rw [mul_comm]
      exact mul_sup_eq_left (by rwa [sup_comm]) hp.2 hp.1
    · intro D hD
      rw [hs, Ideal.dvd_iff_le] at hD
      exact sup_mul_sup_eq hsup hD
    · rintro ⟨D₁, D₂⟩ hp
      rw [Finset.mem_product, hsx, hsy, Ideal.dvd_iff_le, Ideal.dvd_iff_le] at hp
      refine (idealTotient_mul ?_).symm
      rw [eq_top_iff, ← hsup]
      exact sup_le_sup hp.1 hp.2

end Aux.ch6

open Aux.ch6

variable (K : Type*) [Field K] [NumberField K]

/-- **`X40`** — Marcus, Ex. 6.4–6.5 (pp. 123–124).
Narrow classes: `mk0 I = mk0 J` iff `α I = β J` for nonzero `α, β` positive under every real
embedding; `U⁺` is the group of such units; `h⁺ = h 2^r / [U : U⁺]`; and there is one `κ⁺` with
`h⁺ κ⁺ = h κ` and `i_C(t) = κ⁺ t + O(t^{1-1/n})` for every narrow class `C`. -/
theorem X40 :
    (∀ I J : (Ideal (𝓞 K))⁰, NarrowClassGroup.mk0 I = NarrowClassGroup.mk0 J ↔
      ∃ α β : 𝓞 K, α ≠ 0 ∧ β ≠ 0 ∧ (∀ σ : K →+* ℝ, 0 < σ (α : K)) ∧
        (∀ σ : K →+* ℝ, 0 < σ (β : K)) ∧
        Ideal.span {α} * (I : Ideal (𝓞 K)) = Ideal.span {β} * (J : Ideal (𝓞 K))) ∧
    (∀ u : (𝓞 K)ˣ, u ∈ totallyPositiveIntegerUnits (K := K) ↔
      ∀ σ : K →+* ℝ, 0 < σ ((u : 𝓞 K) : K)) ∧
    (totallyPositiveIntegerUnits (K := K)).index ≠ 0 ∧
    (Nat.card (NarrowClassGroup K) : ℝ) =
      classNumber K * 2 ^ numRealEmbeddings K / (totallyPositiveIntegerUnits (K := K)).index ∧
    ∃ κplus : ℝ, 0 < κplus ∧
      (Nat.card (NarrowClassGroup K) : ℝ) * κplus = classNumber K *
        (2 ^ numRealEmbeddings K * (2 * π) ^ numComplexPairs K * NumberField.Units.regulator K /
          (numRootsOfUnity K * Real.sqrt |(discr K : ℝ)|)) ∧
      ∀ c : NarrowClassGroup K,
        (fun t : ℝ ↦ (narrowClassIdealCount K c t : ℝ) - κplus * t) =O[atTop]
          fun t ↦ t ^ (1 - (finrank ℚ K : ℝ)⁻¹) := by
  have hidx := index_totallyPositiveIntegerUnits_ne_zero K
  refine ⟨fun I J ↦ ?_, fun u ↦ ?_, hidx, ?_, rayClassIdealMainTerm (narrowModulus K),
    rayClassIdealMainTerm_pos _, card_narrow_mul_mainTerm K, fun c ↦ narrow_isBigO K c⟩
  · simp only [forall_ringHom_pos_iff]
    rw [NarrowClassGroup.mk0_eq_mk0_iff]
    constructor
    · rintro ⟨x, y, hx, hy, hpos, h⟩
      have hy' : (y : K) ≠ 0 := by exact_mod_cast hy
      refine ⟨x * y, y * y, mul_ne_zero hx hy, mul_ne_zero hy hy, ?_, ?_, ?_⟩
      · simpa using hpos
      · simpa [sq] using isTotallyPositive_sq hy'
      · rw [← Ideal.span_singleton_mul_span_singleton x y,
          ← Ideal.span_singleton_mul_span_singleton y y, mul_comm (Ideal.span {x}), mul_assoc, h,
          ← mul_assoc]
    · rintro ⟨α, β, hα, hβ, hαpos, hβpos, h⟩
      exact ⟨α, β, hα, hβ, hαpos.mul hβpos, h⟩
  · rw [mem_totallyPositiveIntegerUnits, forall_ringHom_pos_iff]
  · rw [numRealEmbeddings_eq, eq_div_iff (Nat.cast_ne_zero.mpr hidx), classNumber,
      ← Nat.card_eq_fintype_card]
    exact_mod_cast card_narrow_mul_index K

/-- **`X40.a`** — Marcus, Ex. 6.4–6.5 (pp. 123–124); extra results on `Cl⁺ → Cl`.
The narrow class group is finite; the forgetful map `Cl⁺ → Cl` is a surjective homomorphism
sending the narrow class of `I` to its ideal class, with kernel of order at most `2^r`. -/
theorem X40.a :
    Finite (NarrowClassGroup K) ∧
      Function.Surjective (NarrowClassGroup.toClassGroup (K := K)) ∧
      (∀ I : (Ideal (𝓞 K))⁰,
        NarrowClassGroup.toClassGroup (NarrowClassGroup.mk0 I) = ClassGroup.mk0 I) ∧
      Nat.card (NarrowClassGroup.toClassGroup (K := K)).ker ≤ 2 ^ numRealEmbeddings K := by
  refine ⟨inferInstance, NarrowClassGroup.toClassGroup_surjective,
    NarrowClassGroup.toClassGroup_mk0, ?_⟩
  have h1 := NarrowClassGroup.card_eq_card_classGroup_mul_card_ker (K := K)
  have h2 := card_narrow_mul_index K
  have hidx := index_totallyPositiveIntegerUnits_ne_zero K
  rw [h1, mul_assoc] at h2
  have h3 := Nat.eq_of_mul_eq_mul_left Nat.card_pos h2
  rw [numRealEmbeddings_eq, ← h3]
  exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hidx)

/-- **`X41`** — Marcus, Ex. 6.6–6.10 (pp. 124–125); the modulus `M` times all real places.
For a nonzero ideal `M`, the ray class group modulo `M · ∞` is finite, its identity class consists
of the `(α)` with `α ≡ 1 (mod M)` positive under every real embedding, and there is one `κ > 0`
with `i_C(t) = κ t + O(t^{1-1/n})` for every ray class `C`. -/
theorem X41 (M : Ideal (𝓞 K)) (hM : M ≠ ⊥) :
    Finite (RayClassGroup (allRealPlacesModulus K M hM)) ∧
      (∀ J : integralIdealsPrimeTo (allRealPlacesModulus K M hM),
        idealClass (allRealPlacesModulus K M hM) J = 1 ↔
          ∃ α : 𝓞 K, α - 1 ∈ M ∧ (∀ σ : K →+* ℝ, 0 < σ (α : K)) ∧
            (J : Ideal (𝓞 K)) = Ideal.span {α}) ∧
      ∃ κ : ℝ, 0 < κ ∧ ∀ c : RayClassGroup (allRealPlacesModulus K M hM),
        (fun t : ℝ ↦ (rayClassIdealCountingFunction (allRealPlacesModulus K M hM) c t : ℝ) - κ * t)
          =O[atTop] fun t ↦ t ^ (1 - (finrank ℚ K : ℝ)⁻¹) := by
  refine ⟨inferInstance, fun J ↦ ?_, rayClassIdealMainTerm _, rayClassIdealMainTerm_pos _,
    fun c ↦ isBigO_rayClassIdealCountingFunction_sub _ c⟩
  rw [idealClass_eq_one_iff_exists_generator]
  simp only [forall_ringHom_pos_iff, isTotallyPositive_iff]
  constructor
  · rintro ⟨α, h1, h2, h3⟩
    exact ⟨α, h1, fun w hw ↦ h2 ⟨w, hw⟩ (mem_narrowModulus_infinitePart _), h3⟩
  · rintro ⟨α, h1, h2, h3⟩
    exact ⟨α, h1, fun w _ ↦ h2 w.1 w.2, h3⟩

/-- **`X41.a`** — Marcus, Ex. 6.6–6.10 (pp. 124–125); every modulus.
For any modulus `𝔪` (a nonzero ideal and any set of real places, possibly empty), the ray class
group is finite and every ray class `C` has `i_C(t) = κ_𝔪 t + O(t^{1-1/n})` with the same
`κ_𝔪 > 0`. -/
theorem X41.a (𝔪 : Modulus K) :
    Finite (RayClassGroup 𝔪) ∧ 0 < rayClassIdealMainTerm 𝔪 ∧
      ∀ c : RayClassGroup 𝔪,
        (fun t : ℝ ↦ (rayClassIdealCountingFunction 𝔪 c t : ℝ) - rayClassIdealMainTerm 𝔪 * t)
          =O[atTop] fun t ↦ t ^ (1 - (finrank ℚ K : ℝ)⁻¹) :=
  ⟨inferInstance, rayClassIdealMainTerm_pos 𝔪,
    fun c ↦ isBigO_rayClassIdealCountingFunction_sub 𝔪 c⟩

/-- **`X43`** — Marcus, Ex. 6.13 (p. 126); the corrected count (see the transcription issue).
For `m ≥ 1` and any residue `a`, the number of integers `1 ≤ k ≤ t` with `k ≡ a (mod m)` is
`t/m + O(1)`. -/
theorem X43 (m : ℕ) (hm : 0 < m) (a : ℕ) :
    (fun t : ℝ ↦ (Nat.card {k : ℕ // 1 ≤ k ∧ (k : ℝ) ≤ t ∧ k ≡ a [MOD m]} : ℝ) - t / m)
      =O[atTop] fun _ ↦ (1 : ℝ) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [card_eq_card_Ioc m a ht]
  have hb : |((((Finset.Ioc 0 ⌊t⌋₊).filter (· ≡ a [MOD m])).card : ℕ) : ℝ) -
      (⌊t⌋₊ : ℝ) / m| ≤ 1 := by
    have h' := (Rat.cast_le (K := ℝ)).mpr (abs_card_Ioc_modEq_sub_le m hm a ⌊t⌋₊)
    push_cast at h'
    exact h'
  generalize ((Finset.Ioc 0 ⌊t⌋₊).filter (· ≡ a [MOD m])).card = C at hb ⊢
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hfl := Nat.floor_le ht
  have hfl2 := Nat.lt_floor_add_one t
  have hd : |(⌊t⌋₊ : ℝ) / m - t / m| ≤ 1 := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < m), div_le_one (by positivity),
      abs_le]
    constructor <;> linarith
  rw [norm_one, mul_one, Real.norm_eq_abs]
  calc |(C : ℝ) - t / m| = |((C : ℝ) - ⌊t⌋₊ / m) + (⌊t⌋₊ / m - t / m)| := by ring_nf
    _ ≤ |(C : ℝ) - ⌊t⌋₊ / m| + |(⌊t⌋₊ : ℝ) / m - t / m| := abs_add_le _ _
    _ ≤ 2 := by linarith

/-- **`X43.a`** — Marcus, Ex. 6.13 (p. 126); the transcribed count fails for every `m ≥ 2`.
The count of `X43` is **not** `t/φ(m) + O(1)`, for any residue `a`. -/
theorem X43.a (m : ℕ) (hm : 2 ≤ m) (a : ℕ) :
    ¬ (fun t : ℝ ↦ (Nat.card {k : ℕ // 1 ≤ k ∧ (k : ℝ) ≤ t ∧ k ≡ a [MOD m]} : ℝ) -
        t / m.totient) =O[atTop] fun _ ↦ (1 : ℝ) := by
  intro h
  have h2 := X43 m (by omega) a
  have hφ : 0 < m.totient := Nat.totient_pos.mpr (by omega)
  have hφm : m.totient < m := Nat.totient_lt m (by omega)
  set c : ℝ := 1 / (m.totient : ℝ) - 1 / m with hc
  have hc0 : 0 < c := by
    rw [hc, sub_pos]
    exact one_div_lt_one_div_of_lt (by exact_mod_cast hφ) (by exact_mod_cast hφm)
  have h3 : (fun t : ℝ ↦ c * t) =O[atTop] fun _ ↦ (1 : ℝ) := by
    refine (h2.sub h).congr_left fun t ↦ ?_
    rw [hc]
    ring
  obtain ⟨B, hB⟩ := h3.bound
  have htend : Tendsto (fun t : ℝ ↦ c * t) atTop atTop := tendsto_id.const_mul_atTop hc0
  obtain ⟨t, h1, h4⟩ := (hB.and (htend.eventually (eventually_gt_atTop (|B|)))).exists
  rw [norm_one, mul_one, Real.norm_eq_abs] at h1
  have := le_abs_self (c * t)
  linarith [le_abs_self B]

/-- **`X43.b`** — Marcus, Ex. 6.13 (p. 126); extra result: the ray class groups of `ℚ`.
For `R = ℤ` and `m ≠ 0`, the ray class group modulo `(m)·∞` is isomorphic to `(ℤ/m)ˣ`, the class
of `I` going to `‖I‖ mod m`. -/
theorem X43.b (m : ℕ) (hm : m ≠ 0) :
    Nonempty (RayClassGroup (ratModulus m hm) ≃* (ZMod m)ˣ) ∧
      ∀ I : integralIdealsPrimeTo (ratModulus m hm),
        ((ratModulusEquivZMod m hm (idealClass (ratModulus m hm) I) : (ZMod m)ˣ) : ZMod m) =
          Ideal.absNorm (I : Ideal (𝓞 ℚ)) :=
  ⟨⟨ratModulusEquivZMod m hm⟩, fun I ↦ coe_ratModulusEquivZMod_idealClass m hm I⟩

/-- **`X43.c`** — Marcus, Ex. 6.13 (p. 126); Dirichlet's theorem, named in the node's title.
For `a` prime to `m ≠ 0` there are infinitely many primes `p ≡ a (mod m)` (Mathlib's proof). -/
theorem X43.c {m a : ℕ} (hm : m ≠ 0) (ha : a.Coprime m) :
    Set.Infinite {p : ℕ | p.Prime ∧ p ≡ a [MOD m]} :=
  Nat.infinite_setOfPred_prime_and_modEq hm ha

variable {K} in
/-- **`X44`** — Marcus, Ex. 6.14–6.15 (pp. 126–127); the totient of an ideal.
With `Φ(I) = |(R/I)ˣ|`: `Φ(IJ) = Φ(I) Φ(J)` when `I + J = R`; `Φ(P^k) = ‖P‖^{k-1} (‖P‖ - 1)`
for a nonzero prime `P` and `k ≥ 1`; and for `I ≠ 0` the divisors of `I` form a finite set with
`Σ_{D ∣ I} Φ(D) = ‖I‖`. -/
theorem X44 :
    (∀ I J : Ideal (𝓞 K), I ⊔ J = ⊤ → idealTotient (I * J) = idealTotient I * idealTotient J) ∧
      (∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → ∀ k : ℕ, 1 ≤ k →
        idealTotient (P ^ k) = Ideal.absNorm P ^ (k - 1) * (Ideal.absNorm P - 1)) ∧
      (∀ I : Ideal (𝓞 K), I ≠ ⊥ →
        (∃ s : Finset (Ideal (𝓞 K)), ∀ D, D ∈ s ↔ D ∣ I) ∧
        ∀ s : Finset (Ideal (𝓞 K)), (∀ D, D ∈ s ↔ D ∣ I) →
          ∑ D ∈ s, idealTotient D = Ideal.absNorm I) :=
  ⟨fun _ _ h ↦ idealTotient_mul h, fun _ hP hP0 _ hk ↦ idealTotient_prime_pow hP hP0 hk,
    fun I hI ↦ ⟨exists_finset_dvd hI, sum_idealTotient_dvd I hI⟩⟩

/-- **`X44.a`** — Marcus, Ex. 6.14–6.15 (pp. 126–127); extra result: the product formula.
`Φ(I) = ‖I‖ ∏_{P ∣ I} (1 - 1/‖P‖)` for `I ≠ 0`, over the nonzero primes dividing `I`. -/
theorem X44.a {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    (∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ v, v ∈ S ↔ v.asIdeal ∣ I) ∧
      ∀ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ v, v ∈ S ↔ v.asIdeal ∣ I) →
        (idealTotient I : ℝ) =
          Ideal.absNorm I * ∏ v ∈ S, (1 - (Ideal.absNorm v.asIdeal : ℝ)⁻¹) := by
  have : Finite (𝓞 K ⧸ I) :=
    (Ideal.absNorm_ne_zero_iff I).mp (mt Ideal.absNorm_eq_zero_iff.mp hI)
  refine ⟨⟨(Ideal.finite_factors hI).toFinset, fun v ↦ by simp⟩, fun S hS ↦ ?_⟩
  exact Ideal.card_units_quotient_eq_absNorm_mul_prod I hS

end Marcus
