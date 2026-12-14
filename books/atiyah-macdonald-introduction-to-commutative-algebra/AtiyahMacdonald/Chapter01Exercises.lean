module

public import AtiyahMacdonald.Chapter01
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Polynomial.Nilpotent
public import Mathlib.RingTheory.Polynomial.ContentIdeal
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! # Chapter 1. End-of-chapter exercises -/

public section

namespace AtiyahMacdonald.Chapter01.Exercises

open Ideal

universe u
variable {R : Type*} [CommRing R]

theorem exercise01 {x : R} (hx : IsNilpotent x) :
    IsUnit (1 + x) ∧ ∀ u : R, IsUnit u → IsUnit (x + u) :=
  ⟨hx.isUnit_one_add, fun _ hu => hx.isUnit_add_right_of_commute hu (Commute.all ..)⟩

open Polynomial in
theorem exercise02 (p q : R[X]) :
    (IsUnit p ↔ IsUnit (p.coeff 0) ∧ ∀ i ≠ 0, IsNilpotent (p.coeff i)) ∧
    (IsNilpotent p ↔ ∀ i, IsNilpotent (p.coeff i)) ∧
    (p ∉ nonZeroDivisors R[X] ↔ ∃ a : R, a ≠ 0 ∧ a • p = 0) ∧
    ((p * q).contentIdeal = ⊤ ↔ p.contentIdeal = ⊤ ∧ q.contentIdeal = ⊤) := by
  refine ⟨isUnit_iff_coeff_isUnit_isNilpotent, Polynomial.isNilpotent_iff,
    Polynomial.notMem_nonZeroDivisors_iff, ?_⟩
  constructor
  · intro h
    exact ⟨contentIdeal_eq_top_of_contentIdeal_mul_eq_top h,
      contentIdeal_eq_top_of_contentIdeal_mul_eq_top (by rwa [mul_comm])⟩
  · exact fun h => contentIdeal_mul_eq_top_of_contentIdeal_eq_top h.1 h.2

theorem nilLeJacobson (R : Type*) [CommRing R] : nilradical R ≤ Ring.jacobson R := by
  rw [← jacobson_bot]
  exact radical_le_jacobson

open Polynomial in
theorem exercise04 (R : Type*) [CommRing R] : Ring.jacobson R[X] = nilradical R[X] := by
  refine le_antisymm (fun p hp => mem_nilradical.mpr ?_) (nilLeJacobson _)
  have h := Ring.mem_jacobson_iff.mp hp X
  exact (isUnit_C_add_X_mul_iff.mp (show IsUnit (C (1 : R) + X * p) by
    simpa only [map_one, mul_comm X, add_comm] using h)).2

theorem exercise06 (h : ∀ I : Ideal R, ¬ I ≤ nilradical R →
    ∃ e ∈ I, e * e = e ∧ e ≠ 0) : nilradical R = Ring.jacobson R := by
  refine le_antisymm (nilLeJacobson R) ?_
  by_contra hn
  obtain ⟨e, he, heq, hne⟩ := h _ hn
  have hu := (jacobsonTest e).mp he 1
  rw [mul_one] at hu
  exact hne (hu.mul_right_inj.mp (by rw [sub_mul, one_mul, heq, sub_self, mul_zero]))

theorem exercise07 (h : ∀ x : R, ∃ n : ℕ, 1 < n ∧ x ^ n = x)
    (P : Ideal R) (hp : P.IsPrime) : P.IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨hp.one_notMem, ?_⟩
  intro J x hle hx hxJ
  obtain ⟨n, hn, he⟩ := h x
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hm : x * (x ^ (m + 1) - 1) ∈ P := by
    rw [mul_sub, ← pow_succ', mul_one, show m + 1 + 1 = 1 + 1 + m by omega, he, sub_self]
    exact P.zero_mem
  have hJ := J.pow_mem_of_mem hxJ (m + 1) (Nat.succ_pos m)
  simpa using J.sub_mem hJ (hle ((hp.mem_or_mem hm).resolve_left hx))

theorem exercise08 (R : Type*) [CommRing R] [Nontrivial R] :
    Nonempty (⊥ : Ideal R).minimalPrimes := Ideal.nonempty_minimalPrimes bot_ne_top

theorem exercise09 (I : Ideal R) (hi : I ≠ ⊤) :
    I = I.radical ↔ ∃ s : Set (Ideal R), s.Nonempty ∧ (∀ P ∈ s, P.IsPrime) ∧ I = sInf s := by
  constructor
  · obtain ⟨M, hm, hle⟩ := maximalAbove I hi
    exact fun h => ⟨{P | I ≤ P ∧ P.IsPrime}, ⟨M, hle, hm.isPrime⟩,
      fun _ hp => hp.2, h.trans (radicalPrimes I)⟩
  · rintro ⟨s, _, hp, rfl⟩
    exact le_antisymm le_radical (le_sInf fun P hP =>
      (hp P hP).radical_le_iff.mpr (sInf_le hP))

/-- In the zero ring condition (ii) holds but (i) and (iii) fail. -/
theorem exercise10Obstruction (R : Type*) [CommRing R] [Subsingleton R] :
    (∀ x : R, IsUnit x ∨ IsNilpotent x) ∧
    (¬ ∃! P : Ideal R, P.IsPrime) ∧ ¬ IsField (R ⧸ nilradical R) := by
  refine ⟨fun x => Or.inr ⟨1, Subsingleton.elim ..⟩, ?_, ?_⟩
  · rintro ⟨P, hp, _⟩
    exact hp.ne_top (Subsingleton.elim ..)
  · rw [← Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    exact fun h => h.ne_top (Subsingleton.elim ..)

theorem exercise10 [Nontrivial R] :
    ((∃! P : Ideal R, P.IsPrime) ↔ ∀ x : R, IsUnit x ∨ IsNilpotent x) ∧
    ((∀ x : R, IsUnit x ∨ IsNilpotent x) ↔ IsField (R ⧸ nilradical R)) := by
  rw [← Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  have a : (∃! P : Ideal R, P.IsPrime) → ∀ x : R, IsUnit x ∨ IsNilpotent x := by
    rintro ⟨P, _, hu⟩ x
    by_cases hx : IsUnit x
    · exact Or.inl hx
    obtain ⟨M, hm, hxm⟩ := maximalContaining hx
    right
    rw [← mem_nilradical, nilradicalPrimes, Ideal.mem_sInf]
    intro Q hq
    rwa [hu Q hq, ← hu M hm.isPrime]
  have b : (∀ x : R, IsUnit x ∨ IsNilpotent x) → (nilradical R).IsMaximal := by
    intro h
    obtain ⟨M, hm⟩ := existsMaximal R
    have hle : nilradical R ≤ M := hm.isPrime.radical_le_iff.mpr bot_le
    exact (localOfOutside _ (ne_top_of_le_ne_top hm.ne_top hle)
      (fun x hx => (h x).resolve_right (mt mem_nilradical.mpr hx))).2
  have c : (nilradical R).IsMaximal → ∃! P : Ideal R, P.IsPrime := fun hm =>
    ⟨_, hm.isPrime, fun _ hp => (hm.eq_of_le hp.ne_top
      (hp.radical_le_iff.mpr bot_le)).symm⟩
  exact ⟨⟨a, c ∘ b⟩, ⟨b, a ∘ c⟩⟩

theorem exercise11 (h : ∀ x : R, x * x = x) :
    (∀ x : R, 2 * x = 0) ∧
    (∀ P : Ideal R, P.IsPrime → P.IsMaximal ∧ IsField (R ⧸ P) ∧
      ∀ z : R ⧸ P, z = 0 ∨ z = 1) ∧
    ∀ I : Ideal R, I.FG → I.IsPrincipal := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have hx := h (-x)
    rw [neg_mul_neg, h] at hx
    rw [two_mul, add_eq_zero_iff_eq_neg]
    exact hx
  · intro P hp
    have hm := exercise07 (fun x => ⟨2, by decide, by rw [pow_two, h]⟩) P hp
    refine ⟨hm, (Ideal.Quotient.maximal_ideal_iff_isField_quotient P).mp hm, ?_⟩
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    apply IsIdempotentElem.iff_eq_zero_or_one.mp
    rw [IsIdempotentElem, ← map_mul, h]
  · apply Submodule.fg_induction
    · exact fun x => ⟨⟨x, rfl⟩⟩
    rintro _ _ _ _ ⟨⟨x, rfl⟩⟩ ⟨⟨y, rfl⟩⟩
    refine ⟨⟨x + y - x * y, ?_⟩⟩
    change Ideal.span {x} ⊔ Ideal.span {y} = Ideal.span {x + y - x * y}
    rw [le_antisymm_iff, sup_le_iff, span_singleton_le_iff_mem, span_singleton_le_iff_mem,
      span_singleton_le_iff_mem]
    refine ⟨⟨mem_span_singleton'.mpr ⟨x, ?_⟩, mem_span_singleton'.mpr ⟨y, ?_⟩⟩, ?_⟩
    · rw [mul_sub, mul_add, ← mul_assoc, h, add_sub_cancel_right]
    · rw [mul_sub, mul_add, mul_left_comm y x y, h, mul_comm y x, add_comm, add_sub_cancel_right]
    · exact Submodule.mem_sup.mpr ⟨x - x * y,
        sub_mem (mem_span_singleton_self x) (mem_span_singleton.mpr (dvd_mul_right ..)),
        y, mem_span_singleton_self y, sub_add_eq_add_sub ..⟩

theorem exercise12 [IsLocalRing R] (e : R) (he : e * e = e) : e = 0 ∨ e = 1 := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self e with hu | hu
  · exact Or.inr (hu.mul_right_inj.mp (by rw [he, mul_one]))
  · exact Or.inl (hu.mul_right_inj.mp (by rw [sub_mul, one_mul, he, sub_self, mul_zero]))

/-- Disjointness from regular elements expresses containment in the zero-divisors. -/
def allZeroDivisors (I : Ideal R) : Prop :=
  Disjoint (I : Set R) (nonZeroDivisors R : Set R)

theorem exercise14Obstruction (R : Type*) [CommRing R] [Subsingleton R] :
    ¬ ∃ I : Ideal R, allZeroDivisors I := by
  rintro ⟨I, hi⟩
  exact Set.disjoint_left.mp hi (show (1 : R) ∈ I by rw [Subsingleton.elim (1 : R) 0]; exact I.zero_mem)
    (nonZeroDivisors R).one_mem

theorem maximalZeroDivisorsAbove (I : Ideal R) (hi : allZeroDivisors I) :
    ∃ J : Ideal R, I ≤ J ∧ Maximal allZeroDivisors J := by
  refine zorn_le_nonempty₀ {J : Ideal R | allZeroDivisors J} ?_ I hi
  intro c hc chain J hj
  have : Nonempty c := ⟨J, hj⟩
  refine ⟨sSup c, Set.disjoint_left.mpr fun x hx => ?_, fun _ => le_sSup⟩
  obtain ⟨K, hk⟩ := (Submodule.mem_iSup_of_directed _ chain.directed).mp
    (sSup_eq_iSup' c ▸ hx)
  exact Set.disjoint_left.mp (hc K.property) hk

theorem exercise14 (R : Type*) [CommRing R] [Nontrivial R] :
    (∃ I : Ideal R, Maximal allZeroDivisors I) ∧
    (∀ I : Ideal R, Maximal allZeroDivisors I → I.IsPrime) ∧
    {x : R | x ∉ nonZeroDivisors R} =
      ⋃ I : Ideal R, ⋃ (_ : I.IsPrime ∧ allZeroDivisors I), (I : Set R) := by
  have prime : ∀ I : Ideal R, Maximal allZeroDivisors I → I.IsPrime :=
    fun I h => isPrime_of_maximally_disjoint I _ h.1 (fun _ => h.not_prop_of_gt)
  obtain ⟨J, _, hj⟩ := maximalZeroDivisorsAbove (⊥ : Ideal R)
    (Set.disjoint_left.mpr fun x hx => notMem_nonZeroDivisors_iff_right.mpr
      ⟨1, by rw [show x = 0 from hx, mul_zero], one_ne_zero⟩)
  refine ⟨⟨J, hj⟩, prime, Set.ext fun x => ?_⟩
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, SetLike.mem_coe]
  constructor
  · intro hx
    have hd : allZeroDivisors (Ideal.span {x}) := by
      apply Set.disjoint_left.mpr
      intro y hy hy'
      obtain ⟨z, rfl⟩ := mem_span_singleton.mp hy
      exact hx (mul_mem_nonZeroDivisors.mp hy').1
    obtain ⟨P, hle, hp⟩ := maximalZeroDivisorsAbove _ hd
    exact ⟨P, ⟨prime P hp, hp.1⟩, hle (mem_span_singleton_self _)⟩
  · rintro ⟨I, hi, hx⟩
    exact Set.disjoint_left.mp hi.2 hx

open PrimeSpectrum

theorem exercise15 {ι : Type*} (E : Set R) (A : ι → Set R) (I J : Ideal R) :
    zeroLocus E = zeroLocus (Ideal.span E : Set R) ∧
    zeroLocus E = zeroLocus ((Ideal.span E).radical : Set R) ∧
    zeroLocus ((⊥ : Ideal R) : Set R) = Set.univ ∧
    zeroLocus ((⊤ : Ideal R) : Set R) = ∅ ∧
    zeroLocus (⋃ i, A i) = ⋂ i, zeroLocus (A i) ∧
    zeroLocus ((I ⊓ J : Ideal R) : Set R) = zeroLocus I ∪ zeroLocus J ∧
    zeroLocus ((I * J : Ideal R) : Set R) = zeroLocus I ∪ zeroLocus J :=
  ⟨(zeroLocus_span E).symm, ((zeroLocus_radical _).trans (zeroLocus_span E)).symm,
    zeroLocus_bot, zeroLocus_empty_iff_eq_top.mpr rfl, zeroLocus_iUnion A,
    zeroLocus_inf I J, zeroLocus_mul I J⟩

theorem exercise17 (f g : R) (U : Set (PrimeSpectrum R)) :
    TopologicalSpace.Opens.IsBasis (Set.range (@basicOpen R _)) ∧
    basicOpen f ⊓ basicOpen g = basicOpen (f * g) ∧
    (basicOpen f = ⊥ ↔ IsNilpotent f) ∧ (basicOpen f = ⊤ ↔ IsUnit f) ∧
    (basicOpen f = basicOpen g ↔
      (Ideal.span {f}).radical = (Ideal.span {g}).radical) ∧
    CompactSpace (PrimeSpectrum R) ∧ IsCompact (basicOpen f : Set (PrimeSpectrum R)) ∧
    (IsCompact U ∧ IsOpen U ↔
      ∃ s : Set R, s.Finite ∧ U = ⋃ i ∈ s, (basicOpen i : Set (PrimeSpectrum R))) := by
  refine ⟨isBasis_basic_opens, (basicOpen_mul ..).symm, basicOpen_eq_bot_iff f, ?_, ?_,
    inferInstance, isCompact_basicOpen f,
    TopologicalSpace.Opens.IsBasis.isCompact_open_iff_eq_finite_iUnion
      basicOpen isBasis_basic_opens isCompact_basicOpen U⟩
  · rw [← top_le_iff, ← basicOpen_one, basicOpen_le_basicOpen_iff,
      ← Ideal.eq_top_iff_one, radical_eq_top, span_singleton_eq_top]
  · rw [le_antisymm_iff, le_antisymm_iff (a := (Ideal.span {f}).radical)]
    simp only [basicOpen_le_basicOpen_iff, radical_le_radical_iff, span_singleton_le_iff_mem]

theorem exercise18 (x y : PrimeSpectrum R) :
    (IsClosed ({x} : Set (PrimeSpectrum R)) ↔ x.asIdeal.IsMaximal) ∧
    closure {x} = zeroLocus x.asIdeal ∧ (y ∈ closure {x} ↔ x.asIdeal ≤ y.asIdeal) ∧
    T0Space (PrimeSpectrum R) := by
  refine ⟨isClosed_singleton_iff_isMaximal x, PrimeSpectrum.closure_singleton x, ?_, inferInstance⟩
  rw [PrimeSpectrum.closure_singleton]
  rfl

theorem exercise19 (R : Type*) [CommRing R] :
    IrreducibleSpace (PrimeSpectrum R) ↔ (nilradical R).IsPrime :=
  irreducibleSpace_iff_isPrime_nilradical

theorem exercise20 (X : Type*) [TopologicalSpace X] (s : Set X) :
    (IsIrreducible s → IsIrreducible (closure s)) ∧
    (IsIrreducible s → ∃ t ∈ irreducibleComponents X, s ⊆ t) ∧
    (s ∈ irreducibleComponents X → IsClosed s) ∧ ⋃₀ irreducibleComponents X = Set.univ ∧
    (T2Space X → (s ∈ irreducibleComponents X ↔ ∃ x, s = {x})) := by
  refine ⟨fun h => h.closure, exists_mem_irreducibleComponents_subset_of_isIrreducible s,
    isClosed_of_mem_irreducibleComponents s, sUnion_irreducibleComponents, ?_⟩
  intro ht
  refine ⟨fun h => isIrreducible_iff_singleton.mp h.1, ?_⟩
  rintro ⟨x, rfl⟩
  refine ⟨isIrreducible_singleton, ?_⟩
  intro t ht h
  obtain ⟨y, rfl⟩ := isIrreducible_iff_singleton.mp ht
  simpa using (show x = y from h rfl).symm

theorem exercise20Spectrum (R : Type*) [CommRing R] :
    (fun P : Ideal R => zeroLocus (P : Set R)) '' minimalPrimes R =
      irreducibleComponents (PrimeSpectrum R) := zeroLocus_minimalPrimes R

noncomputable def exercise22Product {ι : Type*} [Finite ι] (A : ι → Type*) [∀ i, CommRing (A i)] :
    (Σ i, PrimeSpectrum (A i)) ≃ₜ PrimeSpectrum (∀ i, A i) := sigmaToPiHomeo A

theorem connectedCriterion (R : Type*) [CommRing R] :
    PreconnectedSpace (PrimeSpectrum R) ↔ ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  rw [preconnectedSpace_iff_clopen]
  constructor
  · intro h e he
    rcases h _ (PrimeSpectrum.isClopen_iff.mpr ⟨e, he, rfl⟩) with h0 | h1
    · left
      apply basicOpen_injOn_isIdempotentElem he (show IsIdempotentElem (0 : R) by simp [IsIdempotentElem])
      exact SetLike.ext' (by rw [basicOpen_zero]; exact h0)
    · right
      apply basicOpen_injOn_isIdempotentElem he (show IsIdempotentElem (1 : R) by simp [IsIdempotentElem])
      exact SetLike.ext' (by rw [basicOpen_one]; exact h1)
  · intro h s hs
    obtain ⟨e, he, rfl⟩ := exists_idempotent_basicOpen_eq_of_isClopen hs
    rcases h e he with rfl | rfl <;> simp

theorem exercise22 (R : Type u) [CommRing R] :
    (¬ PreconnectedSpace (PrimeSpectrum R) ↔
      ∃ e : R, IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1) ∧
    ((∃ e : R, IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1) ↔
      ∃ (A B : Type u) (_ : CommRing A) (_ : CommRing B),
        Nontrivial A ∧ Nontrivial B ∧ Nonempty (R ≃+* A × B)) := by
  constructor
  · rw [connectedCriterion]
    push Not
    rfl
  constructor
  · rintro ⟨e, he, h0, h1⟩
    have proper : ∀ x : R, IsIdempotentElem x → x ≠ 1 → Ideal.span {x} ≠ ⊤ :=
      fun _ hx hn ht => hn ((IsIdempotentElem.iff_eq_one_of_isUnit
        (span_singleton_eq_top.mp ht)).mp hx)
    exact ⟨R ⧸ Ideal.span {e}, R ⧸ Ideal.span {1 - e}, inferInstance, inferInstance,
      Ideal.Quotient.nontrivial_iff.mpr (proper e he h1),
      Ideal.Quotient.nontrivial_iff.mpr (proper _ he.one_sub (by simpa using h0)),
      ⟨(AlgEquiv.prodQuotientOfIsIdempotentElem R he he.one_sub
        (by simp) he.mul_one_sub_self).toRingEquiv⟩⟩
  · rintro ⟨A, B, _, _, _, _, ⟨f⟩⟩
    refine ⟨f.symm (0, 1), ?_, ?_, ?_⟩
    · rw [IsIdempotentElem, ← map_mul]
      simp
    · intro h
      simpa using congrArg f h
    · intro h
      simpa using congrArg f h

theorem exercise22Local [IsLocalRing R] : ConnectedSpace (PrimeSpectrum R) :=
  { (connectedCriterion R).mpr (fun e he => exercise12 e he) with
    toNonempty := inferInstance }

theorem exercise23 (h : ∀ x : R, x * x = x) :
    (∀ x : R, IsClopen (basicOpen x : Set (PrimeSpectrum R))) ∧
    (∀ s : Finset R, ∃ x : R, (⋃ i ∈ s, (basicOpen i : Set (PrimeSpectrum R))) = basicOpen x) ∧
    (∀ U : Set (PrimeSpectrum R), IsClopen U ↔ ∃ x : R, U = basicOpen x) ∧
    CompactSpace (PrimeSpectrum R) ∧ T2Space (PrimeSpectrum R) := by
  have cl : ∀ x : R, IsClopen (basicOpen x : Set (PrimeSpectrum R)) :=
    fun x => PrimeSpectrum.isClopen_iff.mpr ⟨x, h x, rfl⟩
  have allCl : ∀ U : Set (PrimeSpectrum R), IsClopen U ↔ ∃ x : R, U = basicOpen x := by
    intro U
    simp only [PrimeSpectrum.isClopen_iff, show ∀ e : R, IsIdempotentElem e from h, true_and]
  refine ⟨cl, fun s => (allCl _).mp (isClopen_biUnion_finset fun i _ => cl i),
    allCl, inferInstance, ⟨?_⟩⟩
  intro p q hpq
  by_contra hn
  apply hpq
  apply PrimeSpectrum.ext
  ext x
  have ho := (cl x).isOpen
  have hc := (cl x).isClosed.isOpen_compl
  constructor
  · intro hx
    by_contra hq
    exact hn ⟨_, _, hc, ho, not_not_intro hx, hq, disjoint_compl_left⟩
  · intro hx
    by_contra hp
    exact hn ⟨_, _, ho, hc, hp, not_not_intro hx, disjoint_compl_right⟩

end AtiyahMacdonald.Chapter01.Exercises
