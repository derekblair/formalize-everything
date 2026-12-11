import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.Splitting
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.KroneckerWeber
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.CyclotomicLevel
import TauCeti.NumberTheory.NumberField.Ideal.ArtinMap
import TauCeti.NumberTheory.NumberField.Global.RayClass.Residue
import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral
import TauCeti.NumberTheory.NumberField.Global.RayClass.Finite
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev

/-!
# Introduction to class field theory (Marcus, Chapter 8, pp. 165–169, Ex. 8.13–8.14, 8.28–8.31)

The survey facts of Marcus's Chapter 8 are read off from the TauCeti class field theory at the
pin. Ideals prime to a modulus `𝔪` form `idealsPrimeTo 𝔪` (Marcus's `I(𝔪)`), the ray is
`ray 𝔪` (Marcus's `P_𝔪`), and the Artin map is `TauCeti.NumberFieldArithmetic.artinHomAway`. The
Frobenius congruence `σ x ≡ x ^ ‖P‖ (mod Q)` is written out explicitly.

* `Marcus.C8.D3`: the Hilbert class field and the narrow Hilbert class field as the largest
  abelian extensions unramified everywhere, respectively at every finite prime.
* `Marcus.C8.D4`: moduli, `I(𝔪)` and `P_𝔪`, and finiteness of the ray class group.
* `Marcus.C8.D5`: the Artin map, characterized by its values on primes.
* `Marcus.C8.F1`, `Marcus.C8.F2`, `Marcus.C8.F3`: the survey facts on Hilbert, narrow Hilbert
  and ray class fields.
* `Marcus.X55`: surjectivity of the Artin map from the Chebotarev density theorem.
* `Marcus.X61`: the ray class fields of `ℚ` of modulus `(n)·∞` are the cyclotomic fields.
-/

open IsDedekindDomain NumberField TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Marcus

section Frobenius

variable {K L : Type*} [Field K] [NumberField K] [Field L] [Algebra K L]

/-- The Frobenius congruence, unfolded (the same statement as `Marcus.C8.D2.isArithFrobAt_iff`,
repeated so that this file does not depend on `Marcus.Ch8.Defs`). -/
private theorem isArithFrobAt_iff (P : Ideal (𝓞 K)) [P.IsMaximal] (Q : Ideal (𝓞 L))
    [Q.LiesOver P] (σ : L ≃ₐ[K] L) :
    IsArithFrobAt (𝓞 K) σ Q ↔ ∀ x : 𝓞 L, σ • x - x ^ Ideal.absNorm P ∈ Q := by
  have hP : Q.under (𝓞 K) = P := (Ideal.LiesOver.over (P := Q) (p := P)).symm
  have hcard : Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) = Ideal.absNorm P := by
    rw [hP, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  unfold IsArithFrobAt AlgHom.IsArithFrobAt
  rw [hcard]
  rfl

end Frobenius

/-! ### Moduli and ray class groups -/

section Ray

variable {K : Type*} [Field K] [NumberField K]

/-- **`C8.D4`** — Marcus, Definition [8.D4] (pp. 167–168): the ray `P_𝔪`.
For a modulus `𝔪` (a nonzero ideal `𝔪₀` of `𝓞 K` and a set `𝔪∞` of real places) and a
fractional ideal `I` prime to `𝔪`, `I` lies in the ray `P_𝔪` exactly when `I = (α/β)` with
nonzero `α, β ∈ 𝓞 K`, `α ≡ β ≡ 1 (mod 𝔪₀)` and `α/β` positive at every real place of `𝔪∞`. -/
theorem C8.D4 (𝔪 : Modulus K) (I : idealsPrimeTo 𝔪) :
    I ∈ ray 𝔪 ↔ ∃ α β : 𝓞 K, α ≠ 0 ∧ β ≠ 0 ∧ α - 1 ∈ 𝔪.finitePart ∧
      β - 1 ∈ 𝔪.finitePart ∧
      (∀ w ∈ 𝔪.infinitePart, 0 < InfinitePlace.embedding_of_isReal w.2
        (algebraMap (𝓞 K) K α / algebraMap (𝓞 K) K β)) ∧
      ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
        FractionalIdeal.spanSingleton (𝓞 K)⁰
          (algebraMap (𝓞 K) K α / algebraMap (𝓞 K) K β) := by
  rw [mem_ray_iff]
  constructor
  · rintro ⟨x, hx, hxI⟩
    obtain ⟨a, b, ha, hb, hb0, -, hab⟩ :=
      hx.exists_sub_one_mem_and_ne_zero_and_isTotallyPositive_and_algebraMap_eq_mul
    have hbK : algebraMap (𝓞 K) K b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 hb0
    have hxab : (x : K) = algebraMap (𝓞 K) K a / algebraMap (𝓞 K) K b := by
      rw [eq_div_iff hbK, hab, mul_comm]
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero, eq_comm, mul_eq_zero] at hab
      exact hab.elim hbK x.ne_zero
    refine ⟨a, b, ha0, hb0, ha, hb, fun w hw ↦ hxab ▸ hx.pos hw, ?_⟩
    rw [← hxI, coe_toPrincipalIdeal, hxab]
  · rintro ⟨α, β, hα0, hβ0, hα, hβ, hpos, hI⟩
    have hαK : algebraMap (𝓞 K) K α ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 hα0
    have hβK : algebraMap (𝓞 K) K β ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 hβ0
    have hmemα : Units.mk0 _ hαK ∈
        Ideal.congruenceSubgroup 𝔪.finitePart K 𝔪.finitePart_ne_bot :=
      (Ideal.mem_congruenceSubgroup_iff_sub_one_mem rfl).2 hα
    have hmemβ : Units.mk0 _ hβK ∈
        Ideal.congruenceSubgroup 𝔪.finitePart K 𝔪.finitePart_ne_bot :=
      (Ideal.mem_congruenceSubgroup_iff_sub_one_mem rfl).2 hβ
    have hval : ((Units.mk0 _ hαK * (Units.mk0 _ hβK)⁻¹ : Kˣ) : K) =
        algebraMap (𝓞 K) K α / algebraMap (𝓞 K) K β := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_mk0, div_eq_mul_inv]
    refine ⟨Units.mk0 _ hαK * (Units.mk0 _ hβK)⁻¹, ?_, ?_⟩
    · refine isCongrOne_iff_mem_congruenceSubgroup_and_pos.2
        ⟨Subgroup.mul_mem _ hmemα (Subgroup.inv_mem _ hmemβ), fun w hw ↦ ?_⟩
      rw [hval]
      exact hpos w hw
    · refine Units.ext ?_
      rw [coe_toPrincipalIdeal, hI, hval]

/-- **`C8.D4`** — Marcus, Definition [8.D4] (pp. 167–168): the group `I(𝔪)`.
A fractional ideal lies in `I(𝔪)` exactly when no prime dividing `𝔪₀` occurs in its
factorization. -/
theorem C8.D4.primeTo (𝔪 : Modulus K) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    I ∈ idealsPrimeTo 𝔪 ↔ ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ 𝔪.finitePart →
      FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K) = 0 := by
  rw [idealsPrimeTo, TauCeti.NumberFieldArithmetic.mem_idealsAway_iff]
  exact forall_congr' fun v ↦ by rw [Modulus.mem_support_iff]

/-- **`C8.D4`** — Marcus, Definition [8.D4] (pp. 167–168): the ray class group
`I(𝔪) / P_𝔪` is finite. -/
theorem C8.D4.finite (𝔪 : Modulus K) : Finite (RayClassGroup 𝔪) :=
  inferInstance

end Ray

/-! ### The Artin map -/

section ArtinMap

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

/-- **`C8.D5`** — Marcus, Definition [8.D5] (p. 165): the Artin map.
Let `L/K` be abelian and `𝔪` a modulus such that every prime of `K` not dividing `𝔪₀` is
unramified in `L`. A homomorphism `φ : I(𝔪) → Gal(L/K)` is the Artin map `Φ_𝔪` (TauCeti's
`artinHomAway`) exactly when it sends every prime `P` not dividing `𝔪₀` to the Frobenius
automorphism of `P`: `φ(P) x ≡ x ^ ‖P‖ (mod Q)` for every prime `Q` of `L` above `P`. -/
theorem C8.D5 (hab : ∀ σ τ : L ≃ₐ[K] L, Commute σ τ) (𝔪 : Modulus K)
    (hur : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ 𝔪.support →
      ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal], Algebra.IsUnramifiedAt (𝓞 K) Q)
    (φ : idealsPrimeTo 𝔪 →* (L ≃ₐ[K] L)) :
    φ = TauCeti.NumberFieldArithmetic.artinHomAway hab 𝔪.support hur ↔
      ∀ (I : idealsPrimeTo 𝔪) (v : HeightOneSpectrum (𝓞 K)),
        ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
          (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) →
        ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal],
          ∀ x : 𝓞 L, φ I • x - x ^ Ideal.absNorm v.asIdeal ∈ Q := by
  constructor
  · rintro rfl I v hI Q _ _
    have hv := TauCeti.NumberFieldArithmetic.notMem_of_coe_eq_asIdeal I.2 hI
    rw [TauCeti.NumberFieldArithmetic.artinHomAway_apply_eq_artinElementAway hab _ hur I v hI]
    exact (isArithFrobAt_iff v.asIdeal Q _).1
      (TauCeti.NumberFieldArithmetic.isArithFrobAt_artinElementAway hab _ hur hv Q)
  · intro h
    refine TauCeti.NumberFieldArithmetic.artinHomAway_eq_of_apply_prime hab _ hur φ
      fun I v hv hI Q _ _ σ hσ ↦ ?_
    have : Algebra.IsUnramifiedAt (𝓞 K) Q := hur v hv Q
    exact NumberField.isArithFrobAt_eq_of_isUnramifiedAt
      ((isArithFrobAt_iff v.asIdeal Q _).2 (h I v hI Q)) hσ

/-- **`X55`** — Marcus, Exercises 8.13–8.14 (p. 172), the part available at the pin.
For `L/K` abelian and `𝔪` such that every prime not dividing `𝔪₀` is unramified in `L`, the
Chebotarev density theorem makes the Artin map `Φ_𝔪 : I(𝔪) → Gal(L/K)` surjective: every
automorphism is the Frobenius of infinitely many primes. Hence its kernel has index `[L : K]`. -/
theorem X55 (hab : ∀ σ τ : L ≃ₐ[K] L, Commute σ τ) (𝔪 : Modulus K)
    (hur : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ 𝔪.support →
      ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal], Algebra.IsUnramifiedAt (𝓞 K) Q) :
    Function.Surjective (TauCeti.NumberFieldArithmetic.artinHomAway hab 𝔪.support hur) ∧
      (TauCeti.NumberFieldArithmetic.artinHomAway hab 𝔪.support hur).ker.index =
        Module.finrank K L := by
  have hsurj :
      Function.Surjective (TauCeti.NumberFieldArithmetic.artinHomAway hab 𝔪.support hur) := by
    intro σ
    -- a prime outside the support whose Frobenius class is that of `σ`
    obtain ⟨v, hvC, hvS⟩ :=
      ((NumberField.Chebotarev.infinite_frobeniusPrimeSet K L (ConjClasses.mk σ)).sdiff
        (Finset.finite_toSet 𝔪.support)).nonempty
    have hmem :
        v.asIdeal ∈ TauCeti.NumberFieldArithmetic.integralIdealsAway (R := 𝓞 K) 𝔪.support := by
      refine TauCeti.NumberFieldArithmetic.mem_integralIdealsAway_iff.2
        ⟨v.ne_bot, fun w hw hdvd ↦ ?_⟩
      have hwv : w = v := (HeightOneSpectrum.ext
        ((Ideal.IsPrime.isMaximal v.isPrime v.ne_bot).eq_of_le w.isPrime.ne_top
          (Ideal.le_of_dvd hdvd))).symm
      exact hvS (hwv ▸ hw)
    obtain ⟨⟨Q, hQp, hQl⟩, hσQ⟩ :=
      NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hvC
    exact ⟨_, TauCeti.NumberFieldArithmetic.artinHomAway_apply_prime hab _ hur _ v
      (TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom _ ⟨v.asIdeal, hmem⟩) Q σ hσQ⟩
  refine ⟨hsurj, ?_⟩
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 hsurj, Subgroup.card_top,
    IsGalois.card_aut_eq_finrank]

end ArtinMap

/-! ### Hilbert and narrow Hilbert class fields -/

section Hilbert

variable (K : Type) [Field K] [NumberField K]

/-- The Hilbert class field is the largest abelian extension unramified everywhere. -/
private theorem isGreatest_hilbertClassField :
    IsGreatest {E : IntermediateField K (SeparableClosure K) | FiniteDimensional K E ∧
        IsAbelianGalois K E ∧
        (∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) ∧
        IsUnramifiedAtInfinitePlaces K E}
      (hilbertClassField K) := by
  refine ⟨⟨inferInstance, inferInstance, isUnramifiedAt_hilbertClassField K, inferInstance⟩, ?_⟩
  rintro E ⟨hfin, hab, hur, hinf⟩
  have : NumberField E := NumberField.of_module_finite K E
  have h := (fieldRange_le_hilbertClassField_iff (L := E) E.val).2 ⟨hur, hinf⟩
  rwa [IntermediateField.fieldRange_val] at h

/-- The narrow Hilbert class field is the largest abelian extension unramified at every finite
prime. -/
private theorem isGreatest_narrowHilbertClassField :
    IsGreatest {E : IntermediateField K (SeparableClosure K) | FiniteDimensional K E ∧
        IsAbelianGalois K E ∧
        ∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal}
      (narrowHilbertClassField K) := by
  refine ⟨⟨inferInstance, inferInstance, isUnramifiedAt_narrowHilbertClassField K⟩, ?_⟩
  rintro E ⟨hfin, hab, hur⟩
  have : NumberField E := NumberField.of_module_finite K E
  have h := (fieldRange_le_narrowHilbertClassField_iff (L := E) E.val).2 hur
  rwa [IntermediateField.fieldRange_val] at h

/-- **`C8.D3`** — Marcus, Definition [8.D3] (pp. 165–166).
Inside a separable closure of `K`, the Hilbert class field `H(K)` is the largest finite abelian
extension of `K` unramified at every prime and every infinite place, and the narrow Hilbert class
field `H⁺(K)` is the largest finite abelian extension of `K` unramified at every prime. -/
theorem C8.D3 :
    IsGreatest {E : IntermediateField K (SeparableClosure K) | FiniteDimensional K E ∧
        IsAbelianGalois K E ∧
        (∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) ∧
        IsUnramifiedAtInfinitePlaces K E}
      (hilbertClassField K) ∧
    IsGreatest {E : IntermediateField K (SeparableClosure K) | FiniteDimensional K E ∧
        IsAbelianGalois K E ∧
        ∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal}
      (narrowHilbertClassField K) :=
  ⟨isGreatest_hilbertClassField K, isGreatest_narrowHilbertClassField K⟩

variable {K}

/-- The Artin isomorphism of the Hilbert class field sends the class of a prime to its
Frobenius automorphism. -/
private theorem isArithFrobAt_hilbertClassArtinEquiv (P : Ideal (𝓞 K)) [P.IsMaximal]
    (hP : P ≠ ⊥) (Q : Ideal (𝓞 (hilbertClassField K))) [Q.IsPrime] [Q.LiesOver P] :
    IsArithFrobAt (𝓞 K)
      (hilbertClassArtinEquiv K (ClassGroup.mk0 ⟨P, mem_nonZeroDivisors_of_ne_zero hP⟩)) Q := by
  let J : integralIdealsPrimeTo (Modulus.one K) := ⟨P, by
    rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff]
    exact ⟨hP, by simp⟩⟩
  have : (J : Ideal (𝓞 K)).IsMaximal := ‹P.IsMaximal›
  have : Q.LiesOver (J : Ideal (𝓞 K)) := ‹Q.LiesOver P›
  have hJ : ClassGroup.mk0 ⟨P, mem_nonZeroDivisors_of_ne_zero hP⟩ =
      ClassGroup.mk K
        ((TauCeti.NumberFieldArithmetic.integralIdealsAwayHom K (Modulus.one K).support J :
          idealsPrimeTo (Modulus.one K)) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) := by
    rw [← ClassGroup.mk_mk0 K]
    rfl
  rw [hJ, hilbertClassArtinEquiv_mk, rayClassArtinEquiv_apply]
  exact isArithFrobAt_rayClassArtinMap_idealClass (isAdmissibleModulus_rayClassField _) J Q

/-- The Artin isomorphism of the narrow Hilbert class field sends the narrow class of a prime to
its Frobenius automorphism. -/
private theorem isArithFrobAt_narrowHilbertClassArtinEquiv (P : Ideal (𝓞 K)) [P.IsMaximal]
    (hP : P ≠ ⊥) (Q : Ideal (𝓞 (narrowHilbertClassField K))) [Q.IsPrime] [Q.LiesOver P] :
    IsArithFrobAt (𝓞 K) (narrowHilbertClassArtinEquiv K
      (NarrowClassGroup.mk0 ⟨P, mem_nonZeroDivisors_of_ne_zero hP⟩)) Q := by
  let J : integralIdealsPrimeTo (narrowModulus K) := ⟨P, by
    rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff, narrowModulus_support]
    exact ⟨hP, by simp⟩⟩
  have : (J : Ideal (𝓞 K)).IsMaximal := ‹P.IsMaximal›
  have : Q.LiesOver (J : Ideal (𝓞 K)) := ‹Q.LiesOver P›
  have hJ : NarrowClassGroup.mk0 ⟨P, mem_nonZeroDivisors_of_ne_zero hP⟩ =
      NarrowClassGroup.mk
        ((TauCeti.NumberFieldArithmetic.integralIdealsAwayHom K (narrowModulus K).support J :
          idealsPrimeTo (narrowModulus K)) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :=
    rfl
  rw [hJ, narrowHilbertClassArtinEquiv_mk, rayClassArtinEquiv_apply]
  exact isArithFrobAt_rayClassArtinMap_idealClass (isAdmissibleModulus_rayClassField _) J Q

variable (K)

/-- **`C8.F1`** — Marcus, Chapter 8, † Fact 1 (p. 165), without the principal ideal theorem.
(1) Inside a separable closure, `H(K)` is the unique largest finite abelian extension of `K`
unramified at all primes and all infinite places. (2) The Artin isomorphism
`Cl(𝓞 K) ≃ Gal(H(K)/K)` sends the class of each nonzero prime `P` to the Frobenius automorphism
of `P`. (3) `[H(K) : K] = h_K`. (4) A nonzero prime of `K` splits completely in `H(K)` exactly
when it is principal. -/
theorem C8.F1 :
    IsGreatest {E : IntermediateField K (SeparableClosure K) | FiniteDimensional K E ∧
        IsAbelianGalois K E ∧
        (∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) ∧
        IsUnramifiedAtInfinitePlaces K E}
      (hilbertClassField K) ∧
    (∀ (P : Ideal (𝓞 K)) [P.IsMaximal] (hP : P ≠ ⊥) (Q : Ideal (𝓞 (hilbertClassField K)))
        [Q.IsPrime] [Q.LiesOver P], ∀ x : 𝓞 (hilbertClassField K),
        hilbertClassArtinEquiv K (ClassGroup.mk0 ⟨P, mem_nonZeroDivisors_of_ne_zero hP⟩) • x -
          x ^ Ideal.absNorm P ∈ Q) ∧
    Module.finrank K (hilbertClassField K) = classNumber K ∧
    (∀ (P : Ideal (𝓞 K)) [P.IsPrime], P ≠ ⊥ →
      ((P.primesOver (𝓞 (hilbertClassField K))).ncard =
          Module.finrank K (hilbertClassField K) ↔ ∃ α : 𝓞 K, P = Ideal.span {α})) := by
  refine ⟨isGreatest_hilbertClassField K, fun P _ hP Q _ _ ↦ ?_, finrank_hilbertClassField K,
    fun P _ hP ↦ ncard_primesOver_hilbertClassField_eq_finrank_iff K P hP⟩
  exact (isArithFrobAt_iff P Q _).1 (isArithFrobAt_hilbertClassArtinEquiv P hP Q)

/-- **`C8.F2`** — Marcus, Chapter 8, † Fact 2 (p. 166).
(1) Inside a separable closure, `H⁺(K)` is the unique largest finite abelian extension of `K`
unramified at all primes. (2) The Artin isomorphism `Cl⁺(𝓞 K) ≃ Gal(H⁺(K)/K)` sends the narrow
class of each nonzero prime `P` to the Frobenius automorphism of `P`. (3) `[H⁺(K) : K]` is the
order of the narrow class group. (4) A nonzero prime splits completely in `H⁺(K)` exactly when it
has a generator positive at every real place. -/
theorem C8.F2 :
    IsGreatest {E : IntermediateField K (SeparableClosure K) | FiniteDimensional K E ∧
        IsAbelianGalois K E ∧
        ∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal}
      (narrowHilbertClassField K) ∧
    (∀ (P : Ideal (𝓞 K)) [P.IsMaximal] (hP : P ≠ ⊥)
        (Q : Ideal (𝓞 (narrowHilbertClassField K))) [Q.IsPrime] [Q.LiesOver P],
        ∀ x : 𝓞 (narrowHilbertClassField K),
        narrowHilbertClassArtinEquiv K
            (NarrowClassGroup.mk0 ⟨P, mem_nonZeroDivisors_of_ne_zero hP⟩) • x -
          x ^ Ideal.absNorm P ∈ Q) ∧
    Module.finrank K (narrowHilbertClassField K) = Nat.card (NarrowClassGroup K) ∧
    (∀ (P : Ideal (𝓞 K)) [P.IsPrime], P ≠ ⊥ →
      ((P.primesOver (𝓞 (narrowHilbertClassField K))).ncard =
          Module.finrank K (narrowHilbertClassField K) ↔
        ∃ α : 𝓞 K, (∀ w : {w : InfinitePlace K // w.IsReal},
          0 < InfinitePlace.embedding_of_isReal w.2 (algebraMap (𝓞 K) K α)) ∧
          P = Ideal.span {α})) := by
  refine ⟨isGreatest_narrowHilbertClassField K, fun P _ hP Q _ _ ↦ ?_,
    finrank_narrowHilbertClassField K,
    fun P _ hP ↦ ncard_primesOver_narrowHilbertClassField_eq_finrank_iff K P hP⟩
  exact (isArithFrobAt_iff P Q _).1 (isArithFrobAt_narrowHilbertClassArtinEquiv P hP Q)

end Hilbert

/-! ### Ray class fields -/

section RayClassField

variable {K : Type} [Field K] [NumberField K]

/-- **`C8.F3`** — Marcus, Chapter 8, † Fact 3 (pp. 168–169), the ray class field.
For every modulus `𝔪` the ray class field `K_𝔪` is unramified at every prime not dividing `𝔪₀`,
and the Artin map `I(𝔪) → Gal(K_𝔪/K)` (the ray class map followed by the Artin isomorphism
`I(𝔪)/P_𝔪 ≃ Gal(K_𝔪/K)`) is surjective with kernel `P_𝔪` and sends each prime `P ∤ 𝔪₀` to its
Frobenius automorphism. -/
theorem C8.F3 (𝔪 : Modulus K) :
    (∀ v : HeightOneSpectrum (𝓞 K), v ∉ 𝔪.support →
      ∀ (Q : Ideal (𝓞 (rayClassField 𝔪))) [Q.IsPrime] [Q.LiesOver v.asIdeal],
        Algebra.IsUnramifiedAt (𝓞 K) Q) ∧
    Function.Surjective ((rayClassArtinEquiv 𝔪).toMonoidHom.comp (rayClassMk 𝔪)) ∧
    ((rayClassArtinEquiv 𝔪).toMonoidHom.comp (rayClassMk 𝔪)).ker = ray 𝔪 ∧
    (∀ (I : idealsPrimeTo 𝔪) (v : HeightOneSpectrum (𝓞 K)),
      ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
        (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) →
      ∀ (Q : Ideal (𝓞 (rayClassField 𝔪))) [Q.IsPrime] [Q.LiesOver v.asIdeal],
        ∀ x : 𝓞 (rayClassField 𝔪),
          rayClassArtinEquiv 𝔪 (rayClassMk 𝔪 I) • x - x ^ Ideal.absNorm v.asIdeal ∈ Q) := by
  have h := isAdmissibleModulus_rayClassField 𝔪
  refine ⟨h.isUnramifiedAway, (rayClassArtinEquiv 𝔪).surjective.comp (rayClassMk_surjective 𝔪),
    ?_, ?_⟩
  · ext I
    rw [MonoidHom.mem_ker, ← rayClassMk_eq_one_iff]
    exact (rayClassArtinEquiv 𝔪).map_eq_one_iff
  · have hφ : (rayClassArtinEquiv 𝔪).toMonoidHom.comp (rayClassMk 𝔪) =
        TauCeti.NumberFieldArithmetic.artinHomAway TauCeti.algEquiv_commute_of_isAbelianGalois
          𝔪.support h.isUnramifiedAway := by
      rw [← rayClassArtinMap_comp_rayClassMk h]
      ext I
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, rayClassArtinEquiv_apply]
    have hD := (C8.D5 _ 𝔪 h.isUnramifiedAway _).1 hφ
    intro I v hI Q _ _ x
    have hx := hD I v hI Q x
    rwa [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hx

/-- **`C8.F3`** — Marcus, Chapter 8, † Fact 3 (pp. 168–169), the classification.
Every finite abelian extension `L/K` (embedded in a separable closure by `ι`) lies in some ray
class field `K_𝔪`. For every such `𝔪` there is a surjective homomorphism `φ : I(𝔪) → Gal(L/K)`
sending each prime `P ∤ 𝔪₀` to its Frobenius automorphism, whose kernel `H_L` contains `P_𝔪`,
and `I(𝔪) / H_L ≃ Gal(L/K)`. -/
theorem C8.F3.abelian {L : Type} [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]
    (ι : L →ₐ[K] SeparableClosure K) :
    (∃ 𝔪 : Modulus K, ι.fieldRange ≤ rayClassField 𝔪) ∧
    ∀ 𝔪 : Modulus K, ι.fieldRange ≤ rayClassField 𝔪 →
      ∃ φ : idealsPrimeTo 𝔪 →* (L ≃ₐ[K] L), Function.Surjective φ ∧ ray 𝔪 ≤ φ.ker ∧
        (∀ (I : idealsPrimeTo 𝔪) (v : HeightOneSpectrum (𝓞 K)),
          ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
            (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) →
          ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal],
            ∀ x : 𝓞 L, φ I • x - x ^ Ideal.absNorm v.asIdeal ∈ Q) ∧
        Nonempty ((idealsPrimeTo 𝔪 ⧸ φ.ker) ≃* (L ≃ₐ[K] L)) := by
  refine ⟨⟨abelianConductor K L,
    (isAdmissibleModulus_iff_le_rayClassField _ ι).1 (isAdmissibleModulus_abelianConductor K L)⟩,
    fun 𝔪 hle ↦ ?_⟩
  have h : IsAdmissibleModulus K L 𝔪 := (isAdmissibleModulus_iff_le_rayClassField 𝔪 ι).2 hle
  have hsurj : Function.Surjective ((rayClassArtinMap 𝔪 h).comp (rayClassMk 𝔪)) :=
    (rayClassArtinMap_surjective h).comp (rayClassMk_surjective 𝔪)
  refine ⟨(rayClassArtinMap 𝔪 h).comp (rayClassMk 𝔪), hsurj, fun I hI ↦ ?_,
    (C8.D5 _ 𝔪 h.isUnramifiedAway _).1 (rayClassArtinMap_comp_rayClassMk h),
    ⟨QuotientGroup.quotientKerEquivOfSurjective _ hsurj⟩⟩
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, rayClassMk_eq_one_iff.2 hI, map_one]

end RayClassField

/-! ### Exercises 8.28–8.31 -/

section Cyclotomic

/-- **`X61`** — Marcus, Exercises 8.28–8.31 (pp. 175–176), the cyclotomic case.
For `n ≥ 1` and the modulus `(n)·∞` of `ℚ`, the ray class group is `(ℤ/n)ˣ` and the ray class
field is the `n`-th cyclotomic field; for `n > 2` with `n ≢ 2 (mod 4)` the conductor of
`ℚ(ζ_n)/ℚ` is `(n)·∞`. -/
theorem X61 (n : ℕ) [NeZero n] (F : Type) [Field F] [NumberField F]
    [IsCyclotomicExtension {n} ℚ F] (ι : F →ₐ[ℚ] SeparableClosure ℚ) :
    Nonempty (RayClassGroup (ratModulus n (NeZero.ne n)) ≃* (ZMod n)ˣ) ∧
      ι.fieldRange = rayClassField (ratModulus n (NeZero.ne n)) ∧
      (2 < n → n % 4 ≠ 2 → abelianConductor ℚ F = ratModulus n (NeZero.ne n)) := by
  have := IsCyclotomicExtension.isAbelianGalois {n} ℚ F
  exact ⟨⟨ratModulusEquivZMod n (NeZero.ne n)⟩,
    (fieldRange_eq_rayClassField_iff _ ι).2 (range_ideleClassNormMap_eq_raySubgroup_ratModulus n F),
    abelianConductor_cyclotomic_eq_ratModulus n F⟩

end Cyclotomic

end Marcus
