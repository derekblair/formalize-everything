import Mathlib
import TauCeti.NumberTheory.Chebotarev.Density.SplitsCompletely
import TauCeti.NumberTheory.Chebotarev.SplitsCompletely
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.IdealZetaSum
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.NumberField.Frobenius.CycleType
import TauCeti.NumberTheory.NumberField.SplittingField

/-!
# Marcus, Chapter 7: Dirichlet density of completely split primes

Marcus's Dirichlet density of a set `A` of primes is
`lim_{s → 1⁺} (∑_{P ∈ A} ‖P‖^{-s}) / log (1/(s-1))`; every statement below is written with this
normalization (Mathlib's `HasDirichletDensity` divides by the full prime sum instead, and TauCeti
proves the two agree). "`p` splits completely in `F`" is Marcus's condition `e = f = 1` for every
prime of `𝓞 F` above `p` (`Marcus.Aux.ch7.SplitsCompletely`).

* `Marcus.T43.C1`: for `K/ℚ` normal of degree `n`, the rational primes splitting completely in
  `K` have density `1/n`.
* `Marcus.T43.C2.a`, `Marcus.T43.C2.b` (Bauer): for normal subfields `K, L` of a field `Ω ⊇ ℚ`
  (e.g. `ℂ`), if all but finitely many (or all but a density-zero set of) primes splitting
  completely in `K` split completely in `L`, then `L ⊆ K`.
* `Marcus.X46`: for `K ⊆ L` with normal closure `M`, the primes of `K` splitting completely in
  `L` have density `1/[M : K]`.
* `Marcus.X47`: for monic irreducible `f ∈ ℤ[x]`, the primes modulo which `f` factors with
  degrees `μ` have density the proportion of the Galois group of `f` with cycle type `μ`.
-/

open Filter IsDedekindDomain NumberField
open scoped Topology symmDiff

namespace Marcus

namespace Aux.ch7

/-- `p` splits completely in `F` (Marcus, Chapter 3): every prime of `𝓞 F` above `p` has
ramification index `1` and residue degree `1`. Only the ring structure of `F` is used. -/
def SplitsCompletely (F : Type*) [Field F] (p : ℕ) : Prop :=
  ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 F), P.ramificationIdx ℤ = 1 ∧ P.inertiaDeg ℤ = 1

/-- A set of rational primes, as a set of primes of `𝓞 ℚ`. -/
noncomputable def ratPrimeSet (A : Set Nat.Primes) : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  Rat.HeightOneSpectrum.primesEquiv ⁻¹' A

theorem coe_primesEquiv (v : HeightOneSpectrum (𝓞 ℚ)) :
    ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) = Ideal.absNorm v.asIdeal :=
  (Rat.HeightOneSpectrum.absNorm_asIdeal v).symm

theorem primeIdealZetaSum_ratPrimeSet (P : Nat.Primes → Prop) (s : ℝ) :
    (ratPrimeSet {p | P p}).primeIdealZetaSum s =
      ∑' p : {p : Nat.Primes // P p}, ((p : ℕ) : ℝ) ^ (-s) := by
  rw [NumberField.Set.primeIdealZetaSum_def]
  let e : ratPrimeSet {p | P p} ≃ {p : Nat.Primes // P p} :=
    Rat.HeightOneSpectrum.primesEquiv.subtypeEquiv fun _ ↦ Iff.rfl
  rw [← e.tsum_eq]
  refine tsum_congr fun v ↦ ?_
  show _ = (((Rat.HeightOneSpectrum.primesEquiv v.1 : Nat.Primes) : ℕ) : ℝ) ^ (-s)
  rw [coe_primesEquiv]

/-- Mathlib's Dirichlet density of `ratPrimeSet {p | P p}` is Marcus's density of the rational
primes satisfying `P`. -/
theorem hasDirichletDensity_ratPrimeSet_iff (P : Nat.Primes → Prop) (δ : ℝ) :
    (ratPrimeSet {p | P p}).HasDirichletDensity δ ↔
      Tendsto (fun s : ℝ ↦ (∑' p : {p : Nat.Primes // P p}, ((p : ℕ) : ℝ) ^ (-s)) /
        Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 δ) := by
  rw [NumberField.Set.hasDirichletDensity_iff_tendsto_div_log_one_div_sub_one]
  simp_rw [primeIdealZetaSum_ratPrimeSet]

theorem liesOver_self (v : HeightOneSpectrum (𝓞 ℚ)) : v.asIdeal.LiesOver v.asIdeal :=
  ⟨(Ideal.comap_id v.asIdeal).symm⟩

theorem primesOver_eq_span (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal.primesOver (𝓞 F) =
      (Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)}).primesOver (𝓞 F) := by
  have := liesOver_self v
  have := Rat.HeightOneSpectrum.liesOver_span_absNorm v v.asIdeal
  have h := Ideal.primesOver_under_ringOfIntegers_rat_eq (S := 𝓞 F)
    (p := Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)}) v.asIdeal
  rwa [← (liesOver_self v).over] at h

/-- `p` splits completely in `F` iff there are `[F : ℚ]` primes of `𝓞 F` above `p`. -/
theorem splitsCompletely_iff_ncard (F : Type*) [Field F] [NumberField F] (p : Nat.Primes) :
    SplitsCompletely F p ↔
      ((Ideal.span {((p : ℕ) : ℤ)}).primesOver (𝓞 F)).ncard = Module.finrank ℤ (𝓞 F) := by
  have : (Ideal.span {((p : ℕ) : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast p.2.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp p.2)
  exact (Ideal.ncard_primesOver_eq_finrank_iff_forall_ramificationIdx_eq_one_and_inertiaDeg_eq_one
    _).symm

theorem ncard_primesOver_eq_finrank_iff_splitsCompletely (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    (v.asIdeal.primesOver (𝓞 F)).ncard = Module.finrank ℚ F ↔
      SplitsCompletely F (Rat.HeightOneSpectrum.primesEquiv v) := by
  rw [primesOver_eq_span, splitsCompletely_iff_ncard, coe_primesEquiv,
    NumberField.RingOfIntegers.rank F]

/-- The same, for an arbitrary (necessarily equal) choice of `ℚ`-structure on `F`. -/
theorem ncard_primesOver_eq_finrank_iff_splitsCompletely' {F : Type*} [Field F] [NumberField F]
    {inst : Algebra ℚ F} {m : Module ℚ F} (v : HeightOneSpectrum (𝓞 ℚ)) :
    (v.asIdeal.primesOver (𝓞 F)).ncard = Module.finrank ℚ F ↔
      SplitsCompletely F (Rat.HeightOneSpectrum.primesEquiv v) := by
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  obtain rfl : m = Algebra.toModule := Subsingleton.elim _ _
  exact ncard_primesOver_eq_finrank_iff_splitsCompletely F v

/-- The rational primes splitting completely in a Galois number field `F` have Dirichlet
density `1 / [F : ℚ]`. -/
theorem hasDirichletDensity_ratPrimeSet_splitsCompletely (F : Type*) [Field F] [NumberField F]
    [IsGalois ℚ F] :
    (ratPrimeSet {p | SplitsCompletely F p}).HasDirichletDensity
      (1 / (Module.finrank ℚ F : ℝ)) := by
  have h := NumberField.Chebotarev.hasDirichletDensity_frobeniusPrimeSet_one ℚ F
  rw [NumberField.Chebotarev.frobeniusPrimeSet_one_eq_setOf_ncard_primesOver_eq_finrank] at h
  convert h using 2
  ext v
  exact (ncard_primesOver_eq_finrank_iff_splitsCompletely F v).symm

/-- Isomorphic fields have the same number of primes above an ideal of `ℤ`. -/
theorem ncard_primesOver_congr {F F' : Type*} [Field F] [Field F'] (e : F ≃+* F')
    (p : Ideal ℤ) : (p.primesOver (𝓞 F)).ncard = (p.primesOver (𝓞 F')).ncard := by
  set ε := NumberField.RingOfIntegers.mapRingEquiv e
  refine Set.ncard_congr (fun Q _ ↦ Q.comap (ε.symm : 𝓞 F' →+* 𝓞 F)) ?_ ?_ ?_
  · rintro Q ⟨hQ, hQp⟩
    refine ⟨Ideal.comap_isPrime _ Q, ⟨?_⟩⟩
    rw [hQp.over, Ideal.under, Ideal.under, Ideal.comap_comap]
    congr 1
    exact RingHom.ext_int _ _
  · intro Q₁ Q₂ _ _ h
    exact Ideal.comap_injective_of_surjective _ ε.symm.surjective h
  · rintro Q' ⟨hQ', hQ'p⟩
    refine ⟨Q'.comap (ε : 𝓞 F →+* 𝓞 F'), ⟨Ideal.comap_isPrime _ Q', ⟨?_⟩⟩, ?_⟩
    · rw [hQ'p.over, Ideal.under, Ideal.under, Ideal.comap_comap]
      congr 1
      exact RingHom.ext_int _ _
    · rw [Ideal.comap_comap]
      convert Ideal.comap_id Q'
      ext x
      simp

/-- Complete splitting is invariant under field isomorphisms. -/
theorem splitsCompletely_congr {F F' : Type*} [Field F] [NumberField F] [Field F']
    [NumberField F'] (e : F ≃+* F') (p : Nat.Primes) :
    SplitsCompletely F p ↔ SplitsCompletely F' p := by
  rw [splitsCompletely_iff_ncard, splitsCompletely_iff_ncard, ncard_primesOver_congr e,
    (NumberField.RingOfIntegers.mapRingEquiv e).toAddEquiv.toIntLinearEquiv.finrank_eq]

end Aux.ch7

open Aux.ch7

/-- **`T43.C1`** — Marcus, Corollary 1 to Theorem 43 (p. 133).
For a normal extension `K/ℚ` of degree `n`, the rational primes splitting completely in `K` have
Dirichlet density `1/n`: `(∑_{p split} p^{-s}) / log (1/(s-1)) → 1/n` as `s → 1⁺`. -/
theorem T43.C1 (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] :
    Tendsto (fun s : ℝ ↦ (∑' p : {p : Nat.Primes // SplitsCompletely K p}, ((p : ℕ) : ℝ) ^ (-s)) /
        Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 (1 / (Module.finrank ℚ K : ℝ))) :=
  (hasDirichletDensity_ratPrimeSet_iff (fun p ↦ SplitsCompletely K p) _).mp
    (hasDirichletDensity_ratPrimeSet_splitsCompletely K)

/-- **`X46`** — Marcus, Exercises 7.6–7.8 (p. 151).
For number fields `K ⊆ L` inside a finite Galois extension `M/K`, the primes `P` of `K` that
split completely in `L` (`e = f = 1` for all primes of `𝓞 L` over `P`) have Dirichlet density
`1/[N : K]`, `N` the normal closure of `L/K` (inside `M`). -/
theorem X46 {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
    [IsGalois K M] (L : IntermediateField K M) :
    Tendsto (fun s : ℝ ↦ (∑' P : {P : HeightOneSpectrum (𝓞 K) //
        ∀ Q ∈ P.asIdeal.primesOver (𝓞 L), Q.ramificationIdx (𝓞 K) = 1 ∧ Q.inertiaDeg (𝓞 K) = 1},
        (Ideal.absNorm P.1.asIdeal : ℝ) ^ (-s)) / Real.log (1 / (s - 1))) (𝓝[>] 1)
      (𝓝 (1 / (Module.finrank K (IntermediateField.normalClosure K L M) : ℝ))) := by
  have h := NumberField.Chebotarev.hasDirichletDensity_setOf_ncard_primesOver_eq_finrank L
  have hset : {P : HeightOneSpectrum (𝓞 K) |
      (P.asIdeal.primesOver (𝓞 L)).ncard = Module.finrank K L} =
      {P | ∀ Q ∈ P.asIdeal.primesOver (𝓞 L),
        Q.ramificationIdx (𝓞 K) = 1 ∧ Q.inertiaDeg (𝓞 K) = 1} := by
    ext P
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]
    exact Ideal.ncard_primesOver_eq_finrank_iff_forall_ramificationIdx_eq_one_and_inertiaDeg_eq_one
      P.asIdeal
  rw [hset, NumberField.Set.hasDirichletDensity_iff_tendsto_div_log_one_div_sub_one] at h
  simp only [NumberField.Set.primeIdealZetaSum_def] at h
  exact h

section Bauer

/- For subfields of a field `Ω`, use only the `ℚ`-structure inherited from `Ω`, so that all
statements below refer to the same (`IntermediateField`) instances. -/
attribute [-instance] DivisionRing.toRatAlgebra

/-- The core of Bauer's theorem, with the exceptional set measured by Mathlib's density. -/
theorem Aux.ch7.le_of_hasDirichletDensity_zero {Ω : Type*} [Field Ω] [Algebra ℚ Ω]
    (K L : IntermediateField ℚ Ω) [FiniteDimensional ℚ K] [FiniteDimensional ℚ L]
    [IsGalois ℚ K] [IsGalois ℚ L]
    (h : (ratPrimeSet {p | SplitsCompletely K p ∧ ¬ SplitsCompletely L p}).HasDirichletDensity 0) :
    L ≤ K := by
  have : CharZero Ω := algebraRat.charZero Ω
  have : NumberField K := NumberField.of_module_finite ℚ _
  have : NumberField L := NumberField.of_module_finite ℚ _
  have : NumberField ↥(K ⊔ L) := NumberField.of_module_finite ℚ _
  set K' := IntermediateField.restrict (le_sup_left : K ≤ K ⊔ L)
  set L' := IntermediateField.restrict (le_sup_right : L ≤ K ⊔ L)
  have : IsGalois ℚ K' :=
    (AlgEquiv.transfer_galois (IntermediateField.restrictAlgEquiv le_sup_left)).mp inferInstance
  have hK := NumberField.Chebotarev.hasDirichletDensity_setOf_ncard_primesOver_eq_finrank K'
  have hS := NumberField.Chebotarev.hasDirichletDensity_setOf_ncard_primesOver_eq_finrank (K' ⊔ L')
  rw [IntermediateField.normalClosure_of_normal K'] at hK
  have hsd : {v : HeightOneSpectrum (𝓞 ℚ) |
      (v.asIdeal.primesOver (𝓞 ↥(K' ⊔ L'))).ncard = Module.finrank ℚ ↥(K' ⊔ L')} ∆
      {v : HeightOneSpectrum (𝓞 ℚ) |
        (v.asIdeal.primesOver (𝓞 K')).ncard = Module.finrank ℚ K'} =
      ratPrimeSet {p | SplitsCompletely K p ∧ ¬ SplitsCompletely L p} := by
    ext v
    have hKK := splitsCompletely_congr
      (IntermediateField.restrictAlgEquiv (le_sup_left : K ≤ K ⊔ L)).toRingEquiv
      (Rat.HeightOneSpectrum.primesEquiv v)
    have hLL := splitsCompletely_congr
      (IntermediateField.restrictAlgEquiv (le_sup_right : L ≤ K ⊔ L)).toRingEquiv
      (Rat.HeightOneSpectrum.primesEquiv v)
    have h1 := Ideal.ncard_primesOver_sup_eq_finrank_iff v.asIdeal K' L'
    rw [ncard_primesOver_eq_finrank_iff_splitsCompletely',
      ncard_primesOver_eq_finrank_iff_splitsCompletely',
      ncard_primesOver_eq_finrank_iff_splitsCompletely', ← hKK, ← hLL] at h1
    simp only [Set.mem_symmDiff, Set.mem_ofPred_eq,
      ncard_primesOver_eq_finrank_iff_splitsCompletely', h1]
    simp only [ratPrimeSet, Set.mem_preimage, Set.mem_ofPred_eq]
    tauto
  have hdeg := hS.unique (hK.of_symmDiff (hsd ▸ h))
  rw [one_div, one_div, inv_inj, Nat.cast_inj] at hdeg
  have hle : K' ≤ IntermediateField.normalClosure ℚ ↥(K' ⊔ L') ↥(K ⊔ L) :=
    le_sup_left.trans (IntermediateField.le_normalClosure _)
  have heq := IntermediateField.eq_of_le_of_finrank_eq hle hdeg.symm
  have hLK : L' ≤ K' := le_sup_right.trans ((IntermediateField.le_normalClosure _).trans heq.symm.le)
  intro x hx
  exact (IntermediateField.mem_restrict _ _).mp
    (hLK ((IntermediateField.mem_restrict le_sup_right ⟨x, le_sup_right (a := K) hx⟩).mpr hx))

/-- **`T43.C2`** (finite exceptional set) — Marcus, Corollary 2 to Theorem 43 (p. 134), Bauer.
Let `K, L` be subfields of a field `Ω` (e.g. `ℂ`), finite and normal over `ℚ`. If all but
finitely many primes splitting completely in `K` also split completely in `L`, then `L ⊆ K`. -/
theorem T43.C2.a {Ω : Type*} [Field Ω] [Algebra ℚ Ω] (K L : IntermediateField ℚ Ω)
    [FiniteDimensional ℚ K] [FiniteDimensional ℚ L] [IsGalois ℚ K] [IsGalois ℚ L]
    (h : {p : Nat.Primes | SplitsCompletely K p ∧ ¬ SplitsCompletely L p}.Finite) :
    L ≤ K :=
  le_of_hasDirichletDensity_zero K L (NumberField.Set.hasDirichletDensity_of_finite
    (h.preimage Rat.HeightOneSpectrum.primesEquiv.injective.injOn))

/-- **`T43.C2`** (density-zero exceptional set) — Marcus, Corollary 2 to Theorem 43 (p. 134).
The same conclusion when the primes splitting completely in `K` but not in `L` merely have
Dirichlet density `0`. -/
theorem T43.C2.b {Ω : Type*} [Field Ω] [Algebra ℚ Ω] (K L : IntermediateField ℚ Ω)
    [FiniteDimensional ℚ K] [FiniteDimensional ℚ L] [IsGalois ℚ K] [IsGalois ℚ L]
    (h : Tendsto (fun s : ℝ ↦
      (∑' p : {p : Nat.Primes // SplitsCompletely K p ∧ ¬ SplitsCompletely L p},
        ((p : ℕ) : ℝ) ^ (-s)) / Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 0)) :
    L ≤ K :=
  le_of_hasDirichletDensity_zero K L
    ((hasDirichletDensity_ratPrimeSet_iff (fun p ↦ SplitsCompletely K p ∧ ¬ SplitsCompletely L p)
      0).mpr h)

end Bauer

section FactorizationType

open Polynomial

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

namespace Aux.ch7

/-- For a function `t` on a finite group that is constant on conjugacy classes, the number of
elements with `t σ = μ` is the sum of the sizes of the classes on which `t` takes the value `μ`. -/
theorem natCard_eq_sum_natCard_carrier {G β : Type*} [Group G] [Fintype G]
    [Fintype (ConjClasses G)] (t : G → β) (ht : ∀ τ σ : G, t (τ * σ * τ⁻¹) = t σ) (μ : β)
    [DecidablePred (fun C : ConjClasses G ↦ t C.out = μ)] :
    Nat.card {σ : G // t σ = μ} =
      ∑ C ∈ Finset.univ.filter (fun C : ConjClasses G ↦ t C.out = μ), Nat.card C.carrier := by
  classical
  have hconj : ∀ σ : G, t (ConjClasses.mk σ).out = t σ := by
    intro σ
    obtain ⟨c, hc⟩ := isConj_iff.mp
      (ConjClasses.mk_eq_mk_iff_isConj.mp (Quotient.out_eq (ConjClasses.mk σ)))
    exact (ht c _).symm.trans (congrArg t hc)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_eq_sum_card_fiberwise (f := ConjClasses.mk)
      (t := Finset.univ.filter (fun C : ConjClasses G ↦ t C.out = μ))]
  · refine Finset.sum_congr rfl fun C hC ↦ ?_
    rw [Finset.mem_filter] at hC
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun σ ↦ ConjClasses.mem_carrier_iff_mk_eq),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h ↦ h.2
    · intro h
      refine ⟨?_, h⟩
      rw [← hconj, h]
      exact hC.2
  · intro σ hσ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
    rw [hconj]
    exact hσ

/-- `f.factorDegrees p` depends only on the natural number `p`. -/
theorem factorDegrees_congr (f : ℤ[X]) (p : Nat.Primes) (n : ℕ) (h : (p : ℕ) = n)
    [Fact n.Prime] :
    (letI : Fact (p : ℕ).Prime := ⟨p.2⟩; f.factorDegrees p) = f.factorDegrees n := by
  subst h
  rfl

open NumberField.Chebotarev in
open scoped Classical in
/-- Chebotarev for factorization types: the rational primes modulo which a monic `f` with
nonzero discriminant has factor degrees `μ` have density the proportion of the Galois group of
`f` acting on the complex roots with full cycle type `μ`. -/
theorem hasDirichletDensity_factorDegrees (f : ℤ[X]) (hf : f.Monic) (hdisc : f.discr ≠ 0)
    (μ : Multiset ℕ) :
    (ratPrimeSet {p : Nat.Primes |
        letI : Fact (p : ℕ).Prime := ⟨p.2⟩; f.factorDegrees p = μ}).HasDirichletDensity
      ((Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
          (Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ σ).fullCycleType = μ} : ℝ) /
        Nat.card (f.map (Int.castRingHom ℚ)).Gal) := by
  set g := f.map (Int.castRingHom ℚ) with hg
  set M := g.SplittingField
  have hsep : g.Separable := (hf.discr_ne_zero_iff_separable_map ℚ).mp hdisc
  have : IsGalois ℚ M := IsGalois.of_separable_splitting_field hsep
  have : Fact ((g.map (algebraMap ℚ M)).Splits) := ⟨SplittingField.splits g⟩
  let t : (M ≃ₐ[ℚ] M) → Multiset ℕ := fun σ ↦ (Gal.galActionHom g ℂ (Gal.restrict g M σ)).fullCycleType
  have ht : ∀ τ σ, t (τ * σ * τ⁻¹) = t σ := fun τ σ ↦ by
    simp only [t, map_mul, map_inv, Equiv.Perm.fullCycleType_conj]
  -- At a prime not dividing the discriminant, the Frobenius class fixes the factorization type.
  have key : ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (σ : M ≃ₐ[ℚ] M),
      ¬ ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ f.discr →
      v ∈ frobeniusPrimeSet ℚ M (ConjClasses.mk σ) →
      (letI : Fact ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ).Prime :=
          ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩;
        f.factorDegrees (Rat.HeightOneSpectrum.primesEquiv v)) = t σ := by
    intro v σ hdvd hv
    have : Fact (Ideal.absNorm v.asIdeal).Prime := ⟨by
      rw [← coe_primesEquiv]; exact (Rat.HeightOneSpectrum.primesEquiv v).2⟩
    rw [factorDegrees_congr f _ _ (coe_primesEquiv v)]
    obtain ⟨⟨Q, hQ1, hQ2⟩, hQ⟩ := exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv
    have := Rat.HeightOneSpectrum.liesOver_span_absNorm v Q
    have hσ : IsArithFrobAt ℤ σ Q := (Ideal.isArithFrobAt_ringOfIntegers_rat_iff σ Q).mp hQ
    have hsq : Squarefree (f.map (Int.castRingHom (ZMod (Ideal.absNorm v.asIdeal)))) :=
      ((hf.separable_map_zmod_iff_not_dvd_discr _).mpr hdvd).squarefree
    rw [← TauCeti.NumberField.fullCycleType_galActionHom_restrict_eq_factorDegrees hf hsq Q hσ]
    simp only [t, Gal.galActionHom_eq_permCongr g M ℂ, Equiv.Perm.fullCycleType_permCongr]
    rfl
  set s := Finset.univ.filter (fun C : ConjClasses (M ≃ₐ[ℚ] M) ↦ t C.out = μ) with hs
  have hU := NumberField.Set.hasDirichletDensity_biUnion_finset (s := s)
    (fun C _ ↦ hasDirichletDensity_frobeniusPrimeSet ℚ M C)
    ((pairwise_disjoint_frobeniusPrimeSet ℚ M).set_pairwise _)
  have hB : ((ramifiedPrimes ℚ M : Set (HeightOneSpectrum (𝓞 ℚ))) ∪
      {v | ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ f.discr}).Finite := by
    refine (ramifiedPrimes ℚ M).finite_toSet.union ?_
    have hfin : {n : ℕ | (n : ℤ) ∣ f.discr}.Finite :=
      (Nat.divisors f.discr.natAbs).finite_toSet.subset fun n hn ↦
        Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp hn, Int.natAbs_ne_zero.mpr hdisc⟩
    refine Set.Finite.preimage (f := fun v : HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm v.asIdeal)
      (fun v _ w _ h ↦ ?_) hfin
    apply Rat.HeightOneSpectrum.primesEquiv.injective
    apply Subtype.ext
    simpa only [coe_primesEquiv] using h
  have hsd : (ratPrimeSet {p : Nat.Primes |
        letI : Fact (p : ℕ).Prime := ⟨p.2⟩; f.factorDegrees p = μ}) ∆
      (⋃ C ∈ s, frobeniusPrimeSet ℚ M C) ⊆ (ramifiedPrimes ℚ M : Set (HeightOneSpectrum (𝓞 ℚ))) ∪
        {v | ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ f.discr} := by
    intro v hv
    by_contra hvB
    rw [Set.mem_union, not_or, Finset.mem_coe] at hvB
    obtain ⟨hram, hdvd⟩ := hvB
    obtain ⟨C, hC, huniq⟩ := existsUnique_mem_frobeniusPrimeSet (K := ℚ) (L := M) hram
    have hout : ConjClasses.mk C.out = C := Quotient.out_eq C
    have hk := key v C.out hdvd (hout.symm ▸ hC)
    have hiff : v ∈ ratPrimeSet {p : Nat.Primes |
          letI : Fact (p : ℕ).Prime := ⟨p.2⟩; f.factorDegrees p = μ} ↔
        v ∈ ⋃ C ∈ s, frobeniusPrimeSet ℚ M C := by
      simp only [ratPrimeSet, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion, hs,
        Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
      rw [hk]
      exact ⟨fun h ↦ ⟨C, h, hC⟩, fun ⟨C', hC', hvC'⟩ ↦ huniq C' hvC' ▸ hC'⟩
    rcases Set.mem_symmDiff.mp hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (hiff.mp h1)
    · exact h2 (hiff.mpr h1)
  have hbij : Function.Bijective (Gal.restrict g M) :=
    (Gal.restrict_surjective g M).bijective_of_nat_card_le le_rfl
  have hcard : Nat.card {τ : g.Gal // (Gal.galActionHom g ℂ τ).fullCycleType = μ} =
      Nat.card {σ : M ≃ₐ[ℚ] M // t σ = μ} :=
    Nat.card_congr ((Equiv.ofBijective _ hbij).subtypeEquiv fun σ ↦ Iff.rfl).symm
  have hval : (Nat.card {τ : g.Gal // (Gal.galActionHom g ℂ τ).fullCycleType = μ} : ℝ) /
      Nat.card g.Gal = ∑ C ∈ s, (Nat.card C.carrier : ℝ) / Nat.card (M ≃ₐ[ℚ] M) := by
    rw [hcard, natCard_eq_sum_natCard_carrier t ht μ, ← Finset.sum_div]
    push_cast
    rfl
  rw [hval]
  exact hU.of_finite_symmDiff (hB.subset hsd)

end Aux.ch7

/-- **`X47`** — Marcus, Exercise 7.12 (pp. 151–152).
Let `f ∈ ℤ[x]` be monic and irreducible, with Galois group `G` over `ℚ` acting on the complex
roots of `f`. For a multiset `μ` of degrees, the rational primes `p` modulo which `f` factors into
irreducibles of degrees `μ` (with multiplicity) have Dirichlet density
`#{σ ∈ G : σ has cycle lengths μ, fixed points counted as 1-cycles} / #G`. -/
theorem X47 (f : ℤ[X]) (hf : f.Monic) (hirr : Irreducible f) (μ : Multiset ℕ) :
    Tendsto (fun s : ℝ ↦ (∑' p : {p : Nat.Primes //
        letI : Fact (p : ℕ).Prime := ⟨p.2⟩; f.factorDegrees p = μ}, ((p : ℕ) : ℝ) ^ (-s)) /
          Real.log (1 / (s - 1))) (𝓝[>] 1)
      (𝓝 ((Nat.card {σ : (f.map (Int.castRingHom ℚ)).Gal //
          (Gal.galActionHom (f.map (Int.castRingHom ℚ)) ℂ σ).fullCycleType = μ} : ℝ) /
        Nat.card (f.map (Int.castRingHom ℚ)).Gal)) := by
  have hirrQ : Irreducible (f.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf.isPrimitive).mp hirr
  have hdisc : f.discr ≠ 0 := (hf.discr_ne_zero_iff_separable_map ℚ).mpr hirrQ.separable
  exact (hasDirichletDensity_ratPrimeSet_iff (fun p : Nat.Primes ↦
    letI : Fact (p : ℕ).Prime := ⟨p.2⟩; f.factorDegrees p = μ) _).mp
    (hasDirichletDensity_factorDegrees f hf hdisc μ)

end FactorizationType

end Marcus
