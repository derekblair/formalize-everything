module

public import AtiyahMacdonald.Chapter05Extension
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.RingTheory.IntegralClosure.GoingDown
public import Mathlib.RingTheory.Invariant.Galois
public import Mathlib.RingTheory.PolynomialAlgebra

public section

namespace AtiyahMacdonald.Chapter05

open Algebra Ideal Polynomial TensorProduct
variable {A B : Type*} [CommRing A] [CommRing B]

theorem exercise01 (f : A →+* B) (hf : f.IsIntegral) :
    IsClosedMap (PrimeSpectrum.comap f) :=
  PrimeSpectrum.isClosedMap_comap_of_isIntegral f hf

theorem exercise03 {D C : Type*} [CommRing D] [CommRing C] [Algebra A B] [Algebra A D]
    [Algebra A C] (f : B →ₐ[A] D) (hf : f.toRingHom.IsIntegral) :
    (Algebra.TensorProduct.map f (AlgHom.id A C)).toRingHom.IsIntegral := by
  let F := (Algebra.TensorProduct.map f (AlgHom.id A C)).toRingHom
  let := F.toAlgebra
  change ∀ x : D ⊗[A] C, IsIntegral (B ⊗[A] C) x
  intro x
  induction x using TensorProduct.inductionOn with
  | add _ _ h k => exact h.add k
  | tmul d c =>
    let := f.toAlgebra
    have hd : IsIntegral B d := hf d
    have hi := hd.map_of_comp_eq (Algebra.TensorProduct.includeLeft
      (R := A) (A := B) (B := C) (S := A)).toRingHom
      (Algebra.TensorProduct.includeLeft (R := A) (A := D) (B := C) (S := A)).toRingHom
      (T := B ⊗[A] C) (by ext b; change F (b ⊗ₜ[A] 1) = f b ⊗ₜ[A] 1; simp [F])
    have hc : IsIntegral (B ⊗[A] C) ((1 : D) ⊗ₜ[A] c) := by
      have he : F (1 ⊗ₜ[A] c) = 1 ⊗ₜ[A] c := by simp [F]
      rw [← he]
      exact isIntegral_algebraMap
    simpa using hi.mul hc

theorem exercise05 [Algebra A B] [FaithfulSMul A B] [Algebra.IsIntegral A B] :
    (∀ x : A, IsUnit (algebraMap A B x) → IsUnit x) ∧
      (⊥ : Ideal A).jacobson = (⊥ : Ideal B).jacobson.under A := by
  refine ⟨fun x hx ↦ isUnit_of_map_unit (algebraMap A B) x hx, ?_⟩
  ext x
  change x ∈ (⊥ : Ideal A).jacobson ↔ algebraMap A B x ∈ (⊥ : Ideal B).jacobson
  rw [jacobson, jacobson, Ideal.mem_sInf, Ideal.mem_sInf]
  constructor
  · intro h Q hQ
    have := hQ.2
    exact h (I := Q.under A) ⟨bot_le, (maximalCriterion A Q).mp this⟩
  · intro h p hp
    have := hp.2
    obtain ⟨Q, _, he⟩ := lyingOver B p
    rw [← he]
    exact h (I := Q) ⟨bot_le, (maximalCriterion A Q).mpr (he.symm ▸ this)⟩

theorem exercise06 (A : Type*) [CommRing A] {ι : Type*} [Finite ι]
    (D : ι → Type*) [∀ i, CommRing (D i)] [∀ i, Algebra A (D i)]
    [∀ i, Algebra.IsIntegral A (D i)] : Algebra.IsIntegral A (∀ i, D i) := by
  classical
  let := Fintype.ofFinite ι
  constructor
  intro x
  choose p hp he using fun i ↦ (show IsIntegral A (x i) from Algebra.IsIntegral.isIntegral _)
  refine ⟨∏ i, p i, monic_prod_of_monic _ _ (fun i _ ↦ hp i), ?_⟩
  change aeval x _ = 0
  ext i
  rw [aeval_pi_apply₂, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (he i)

/-- Strip the constant term until the monic polynomial has degree zero. -/
theorem exercise07 (R : Subring B) (h : ∀ x y : B, x ∉ R → y ∉ R → x * y ∉ R)
    {x : B} (hx : IsIntegral R x) : x ∈ R := by
  by_contra hn
  obtain ⟨p, hp, he⟩ := hx
  have step (n : ℕ) (p : R[X]) (hp : p.Monic) (hd : p.natDegree = n)
      (he : aeval x p ∈ R) (z : aeval x p = 0 ∨ n ≠ 0) : False := by
    induction n generalizing p with
    | zero =>
      have hz := z.resolve_right (not_not.mpr rfl)
      have ep : p = 1 := hp.degree_le_zero_iff_eq_one.mp (degree_le_of_natDegree_le hd.le)
      have : Nontrivial B := ⟨x, 0, fun e ↦ hn (e ▸ R.zero_mem)⟩
      simp [ep] at hz
    | succ n ih =>
      have hm : aeval x p.divX * x ∈ R := by
        have heq := congrArg (aeval x) (divX_mul_X_add p)
        rw [map_add, map_mul, aeval_X, aeval_C] at heq
        rw [eq_sub_of_add_eq heq]
        exact R.sub_mem he (p.coeff 0).property
      have hd' : p.divX.natDegree = n := by rw [natDegree_divX_eq_natDegree_tsub_one, hd]; simp
      have hp' : p.divX.Monic := by
        rw [Monic, Polynomial.leadingCoeff, hd', coeff_divX, ← hd]
        exact hp
      have he' : aeval x p.divX ∈ R := Classical.byContradiction fun h' ↦ h _ _ h' hn hm
      by_cases hn' : n = 0
      · have ep : p.divX = 1 := hp'.degree_le_zero_iff_eq_one.mp
          (degree_le_of_natDegree_le (hd'.trans hn').le)
        simp [ep, hn] at hm
      exact ih _ hp' hd' he' (.inr hn')
  exact step _ p hp rfl (by rw [show aeval x p = 0 from he]; exact R.zero_mem) (.inl he)

theorem exercise08 [Algebra A B] (p q : B[X]) (hp : p.Monic) (hq : q.Monic)
    (h : ∀ i, (p*q).coeff i ∈ integralClosure A B) :
    (∀ i, p.coeff i ∈ integralClosure A B) ∧ (∀ i, q.coeff i ∈ integralClosure A B) := by
  let C := integralClosure A B
  have hl : p*q ∈ lifts (algebraMap C B) := (lifts_iff_coeff_lifts _).mpr
    fun i ↦ ⟨⟨_, h i⟩, rfl⟩
  obtain ⟨r, e, _, hr⟩ := lifts_and_natDegree_eq_and_monic hl (hp.mul hq)
  exact ⟨fun i ↦ closureClosed (isIntegral_coeff_of_dvd r p hr hp (by rw [e]; exact dvd_mul_right ..) i),
    fun i ↦ closureClosed (isIntegral_coeff_of_dvd r q hr hq (by rw [e]; exact dvd_mul_left ..) i)⟩

attribute [local instance] Polynomial.algebra in
theorem exercise09 [Algebra A B] (p : B[X]) :
    IsIntegral A[X] p ↔ ∀ i, p.coeff i ∈ integralClosure A B :=
  Polynomial.isIntegral_iff_isIntegral_coeff

theorem exercise11 [Algebra A B] [Module.Flat A B] : Algebra.HasGoingDown A B :=
  inferInstance

open scoped Pointwise in
theorem exercise13 (A B G : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsInvariant A B G] (p : Ideal A) [p.IsPrime] :
    (∀ Q ∈ p.primesOver B, MulAction.orbit G Q = p.primesOver B) ∧
    (p.primesOver B).Finite := by
  have orbit : ∀ Q ∈ p.primesOver B, MulAction.orbit G Q = p.primesOver B := by
    rintro Q ⟨_, _⟩
    exact Algebra.IsInvariant.orbit_eq_primesOver A B G p Q
  refine ⟨orbit, ?_⟩
  rcases (p.primesOver B).eq_empty_or_nonempty with e | ⟨Q, hQ⟩
  · simp [e]
  · rw [← orbit Q hQ]
    exact Set.finite_range _

theorem exercise24 [Algebra A B] [IsJacobsonRing A]
    (h : Algebra.IsIntegral A B ∨ Algebra.FiniteType A B) : IsJacobsonRing B := by
  rcases h with h | h
  · exact isJacobsonRing_of_isIntegral (R := A)
  · exact isJacobsonRing_of_finiteType (A := A)

variable {K : Type*} [Field K]

theorem exercise27 (R : LocalSubring K) :
    (∃ S ≥ R, IsMax S) ∧ (IsMax R ↔ ∃ V : ValuationSubring K, V.toLocalSubring = R) := by
  obtain ⟨V, h⟩ := R.exists_le_valuationSubring
  exact ⟨⟨_, h, V.isMax_toLocalSubring⟩, LocalSubring.isMax_iff⟩

theorem exercise28 [IsDomain A] :
    (ValuationRing A ↔ ∀ I J : Ideal A, I ≤ J ∨ J ≤ I) ∧
    (ValuationRing A → ∀ p : Ideal A, [p.IsPrime] →
      ValuationRing (Localization.AtPrime p) ∧ ValuationRing (A ⧸ p)) := by
  refine ⟨ValuationRing.iff_ideal_total.trans ⟨fun h ↦ h.total, fun h ↦ ⟨h⟩⟩, ?_⟩
  intro h p _
  constructor
  · apply ValuationRing.iff_ideal_total.mpr
    constructor
    intro I J
    rcases (ValuationRing.iff_ideal_total.mp h).total (I.under A) (J.under A) with e | e
    · left; simpa [Ideal.under, IsLocalization.map_under p.primeCompl] using
        Ideal.map_mono (f := algebraMap A (Localization.AtPrime p)) e
    · right; simpa [Ideal.under, IsLocalization.map_under p.primeCompl] using
        Ideal.map_mono (f := algebraMap A (Localization.AtPrime p)) e
  · apply ValuationRing.iff_dvd_total.mpr
    constructor
    intro x y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ((ValuationRing.iff_dvd_total.mp h).total a b).imp
      (map_dvd (Ideal.Quotient.mk p)) (map_dvd (Ideal.Quotient.mk p))

theorem exercise29 (V : ValuationSubring K) (S : Subring K) (h : V.toSubring ≤ S) :
    ∃ (p : Ideal V) (_ : p.IsPrime), (V.ofPrime p).toSubring = S := by
  obtain ⟨W, rfl⟩ := (valuationProperties V).2.1 S h
  exact ⟨V.idealOfLE W h, inferInstance, congrArg ValuationSubring.toSubring
    (V.ofPrime_idealOfLE W h)⟩

theorem exercise14 (A K L : Type*) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [FiniteDimensional K L] [IsGalois K L] :
    (∀ σ : L ≃ₐ[K] L, ∀ x, σ x ∈ integralClosure A L ↔ x ∈ integralClosure A L) ∧
    ∀ x ∈ integralClosure A L, (∀ σ : L ≃ₐ[K] L, σ x = x) ↔ x ∈ Set.range (algebraMap A L) := by
  refine ⟨fun σ x ↦ isIntegral_algHom_iff (σ.toAlgHom.restrictScalars A) σ.injective (x := x), ?_⟩
  intro x hx
  rw [← IsGalois.mem_bot_iff_fixed, IntermediateField.mem_bot]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      (show IsIntegral A y from IsIntegral.tower_bot (algebraMap K L).injective hx)
    exact ⟨a, by rw [IsScalarTower.algebraMap_apply A K L, ha]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, (IsScalarTower.algebraMap_apply A K L a).symm⟩

section Points

open MvPolynomial
variable {σ : Type*}

/-- The point ideal has the coordinate differences as generators. -/
theorem pointIdeal (x : σ → K) :
    vanishingIdeal K {x} = Ideal.span (Set.range fun i ↦
      MvPolynomial.X i - MvPolynomial.C (x i)) := by
  let I := Ideal.span (Set.range fun i ↦ MvPolynomial.X i - MvPolynomial.C (x i))
  apply le_antisymm
  · have e : Ideal.Quotient.mkₐ K I =
        (Algebra.ofId K _).comp (MvPolynomial.aeval x) := by
      ext i
      exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨i, by simp⟩)
    intro p hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Ideal.Quotient.mkₐ K I p = 0
    rw [e, AlgHom.comp_apply, (mem_vanishingIdeal_singleton_iff x p).mp hp, map_zero]
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    simp

/-- Exercises 17 and 19. Apply the field-algebra lemma to the residue field. -/
theorem exercise17and19 [Finite σ] [IsAlgClosed K] (V : Set (σ → K)) :
    (vanishingIdeal K V ≠ ⊤ → V.Nonempty) ∧
    ∀ I : Ideal (MvPolynomial σ K), I.IsMaximal → ∃ x : σ → K,
      I = Ideal.span (Set.range fun i ↦ MvPolynomial.X i - MvPolynomial.C (x i)) := by
  constructor
  · intro h
    exact Set.nonempty_iff_ne_empty.mpr (fun e ↦ h (by rw [e, vanishingIdeal_empty]))
  intro I h
  let := Ideal.Quotient.field I
  have := (finiteFieldExtension K (MvPolynomial σ K ⧸ I)).2
  let φ : (MvPolynomial σ K ⧸ I) →ₐ[K] K := IsAlgClosed.lift
  let x : σ → K := fun i ↦ φ (Ideal.Quotient.mk I (MvPolynomial.X i))
  have e : MvPolynomial.aeval x = φ.comp (Ideal.Quotient.mkₐ K I) := by ext; simp [x]
  refine ⟨x, ?_⟩
  rw [← pointIdeal]
  ext p
  rw [mem_vanishingIdeal_singleton_iff, e, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    map_eq_zero_iff φ φ.injective, Ideal.Quotient.eq_zero_iff_mem]

end Points

universe u
/-- Exercise 35. It suffices to test the polynomial algebra. -/
theorem exercise35 {R : Type u} [CommRing R] [Algebra R B] :
    Algebra.IsIntegral R B ↔ ∀ (C : Type u) [CommRing C] [Algebra R C],
      IsClosedMap (PrimeSpectrum.comap (algebraMap C (C ⊗[R] B))) := by
  constructor
  · intro h C _ _
    exact exercise01 _ (algebraMap_isIntegral_iff.mpr inferInstance)
  · intro h
    apply algebraMap_isIntegral_iff.mp
    apply PrimeSpectrum.isIntegral_of_isClosedMap_comap_mapRingHom
    let e := (Algebra.TensorProduct.comm R R[X] B).trans (polyEquivTensor R B).symm
    have eq : mapRingHom (algebraMap R B) =
        e.toRingHom.comp (algebraMap R[X] (R[X] ⊗[R] B)) := by
      apply RingHom.ext
      intro p
      change p.map (algebraMap R B) = (polyEquivTensor R B).symm
        (Algebra.TensorProduct.comm R R[X] B (algebraMap R[X] (R[X] ⊗[R] B) p))
      simp [Algebra.TensorProduct.algebraMap_apply]
    rw [eq, PrimeSpectrum.comap_comp]
    exact (h R[X]).comp (exercise01 _ (RingHom.isIntegral_of_surjective _ e.surjective))

/-- A closed point over the kernel contracts to the closed point of A. -/
theorem exercise34 [IsDomain A] [ValuationRing A] [Algebra A K] [IsFractionRing A K]
    [Algebra A B] (h : IsClosedMap (PrimeSpectrum.comap (algebraMap A B))) (g : B →ₐ[A] K) :
    g.range = ⊥ := by
  obtain ⟨q, hq, le⟩ := Ideal.exists_le_maximal (RingHom.ker g.toRingHom)
    (RingHom.ker_isPrime g.toRingHom).ne_top
  let Q : PrimeSpectrum B := ⟨q, hq.isPrime⟩
  have hc := h {Q} ((PrimeSpectrum.isClosed_singleton_iff_isMaximal Q).mpr hq)
  rw [Set.image_singleton, PrimeSpectrum.isClosed_singleton_iff_isMaximal] at hc
  have e : q.under A = IsLocalRing.maximalIdeal A := IsLocalRing.eq_maximalIdeal hc
  apply eq_bot_iff.mpr
  rintro _ ⟨b, rfl⟩
  change g b ∈ (⊥ : Subalgebra A K)
  rcases ValuationRing.isInteger_or_isInteger A (g b) with hgb | ⟨a, ha⟩
  · exact hgb
  by_cases hz : g b = 0
  · rw [hz]; exact zero_mem _
  have hu : IsUnit a := by
    by_contra hn
    have hm : a ∈ q.under A := e.symm ▸ (show a ∈ IsLocalRing.maximalIdeal A from hn)
    have hs : algebraMap A B a * b - 1 ∈ q := le (by
      change g (algebraMap A B a * b - 1) = 0
      rw [map_sub, map_mul, map_one, g.commutes, ha, inv_mul_cancel₀ hz, sub_self])
    have := q.sub_mem (q.mul_mem_right b hm) hs
    exact hq.ne_top ((Ideal.eq_top_iff_one q).mpr (by simpa using this))
  obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.mp hu
  exact Algebra.mem_bot.mpr ⟨c, by
    apply mul_left_cancel₀ (inv_ne_zero hz)
    rw [inv_mul_cancel₀ hz, ← ha, ← map_mul, hc, map_one]⟩

end AtiyahMacdonald.Chapter05
