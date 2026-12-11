import Mathlib

/-!
# Marcus, *Number Fields*, Chapter 3 — factorization of ideals and primes lying over

Theorem 16 (unique factorization of ideals) and its corollary (quotients `R ⧸ I`, `I ≠ 0`, are
principal ideal rings), Theorem 17 (two generators), Definition 3.D4 (lying over), Theorem 19
(equivalent forms of "`Q` lies over `P`") and Theorem 20 (existence, uniqueness and finiteness of
primes lying over / under).

Statements are paraphrased; no proofs or exposition from the book are reproduced.
-/

open NumberField

namespace Marcus

/-- **`T16`** — Marcus, Theorem 16 (p. 43).
In a Dedekind domain, every nonzero ideal `I` is the product of a finite multiset of nonzero prime
ideals, and this multiset is unique (factorization unique up to order). -/
theorem T16 {R : Type*} [CommRing R] [IsDedekindDomain R] {I : Ideal R} (hI : I ≠ ⊥) :
    (∃ s : Multiset (Ideal R), (∀ P ∈ s, P.IsPrime ∧ P ≠ ⊥) ∧ s.prod = I) ∧
      ∀ s t : Multiset (Ideal R), (∀ P ∈ s, P.IsPrime ∧ P ≠ ⊥) → (∀ P ∈ t, P.IsPrime ∧ P ≠ ⊥) →
        s.prod = I → t.prod = I → s = t := by
  refine ⟨⟨UniqueFactorizationMonoid.normalizedFactors I, fun P hP => ?_,
    Ideal.prod_normalizedFactors_eq_self hI⟩, fun s t hs ht hsI htI => ?_⟩
  · have hPp : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
    exact ⟨Ideal.isPrime_of_prime hPp, hPp.ne_zero⟩
  · have hirr : ∀ u : Multiset (Ideal R), (∀ P ∈ u, P.IsPrime ∧ P ≠ ⊥) → ∀ P ∈ u, Irreducible P :=
      fun u hu P hP => (Ideal.prime_of_isPrime (hu P hP).2 (hu P hP).1).irreducible
    have hrel := UniqueFactorizationMonoid.factors_unique (hirr s hs) (hirr t ht)
      (associated_iff_eq.mpr (hsI.trans htI.symm))
    exact Multiset.rel_eq.mp (hrel.mono fun _ _ _ _ h => associated_iff_eq.mp h)

/-- **`T16.C`** — Marcus, Corollary to Theorem 16 (pp. 43–44).
Let `I ≠ 0` be an ideal of a Dedekind domain `R`. Every ideal `J ⊇ I` has the form `I + (β)`;
equivalently every ideal of `R ⧸ I` is principal. The Chinese remainder decomposition
`R ⧸ I ≅ ∏ R ⧸ P ^ v_P(I)` over the prime factors `P` of `I` is recorded alongside. -/
theorem T16.C {R : Type*} [CommRing R] [IsDedekindDomain R] {I : Ideal R} (hI : I ≠ ⊥) :
    (∀ J : Ideal R, I ≤ J → ∃ β : R, J = I ⊔ Ideal.span {β}) ∧
      IsPrincipalIdealRing (R ⧸ I) ∧
      Nonempty (R ⧸ I ≃+* ((P : (UniqueFactorizationMonoid.factors I).toFinset) →
        R ⧸ (P : Ideal R) ^ (UniqueFactorizationMonoid.factors I).count (P : Ideal R))) := by
  have key : ∀ J : Ideal R, I ≤ J → ∃ β : R, I ⊔ Ideal.span {β} = J :=
    fun J hJ => IsDedekindDomain.exists_sup_span_eq hJ hI
  refine ⟨fun J hJ => (key J hJ).imp fun _ h => h.symm, ⟨fun 𝔞 => ?_⟩,
    ⟨IsDedekindDomain.quotientEquivPiFactors hI⟩⟩
  have hle : I ≤ 𝔞.comap (Ideal.Quotient.mk I) := fun x hx => by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact 𝔞.zero_mem
  obtain ⟨β, hβ⟩ := key _ hle
  refine ⟨⟨Ideal.Quotient.mk I β, ?_⟩⟩
  calc 𝔞 = (𝔞.comap (Ideal.Quotient.mk I)).map (Ideal.Quotient.mk I) :=
        (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective 𝔞).symm
    _ = (I ⊔ Ideal.span {β}).map (Ideal.Quotient.mk I) := by rw [hβ]
    _ = Ideal.span {Ideal.Quotient.mk I β} := by
        rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span,
          Set.image_singleton]

/-- **`T17`** — Marcus, Theorem 17 (p. 44).
In a Dedekind domain, for any ideal `I` and any nonzero `α ∈ I` there is `β ∈ I` with
`I = (α, β)`. -/
theorem T17 {R : Type*} [CommRing R] [IsDedekindDomain R] {I : Ideal R} {α : R} (hαI : α ∈ I)
    (hα : α ≠ 0) : ∃ β ∈ I, I = Ideal.span {α, β} := by
  obtain ⟨β, hβ⟩ := IsDedekindDomain.exists_eq_span_pair hαI hα
  refine ⟨β, ?_, hβ⟩
  rw [hβ]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

section LyingOver

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

/-- **`T19`** — Marcus, Theorem 19 (p. 45).
For number fields `K ⊆ L`, a nonzero prime `P` of `𝓞 K` and a prime `Q` of `𝓞 L`, the following
are equivalent: `Q ∣ P·𝓞 L`; `P·𝓞 L ⊆ Q`; `P ⊆ Q`; `Q ∩ 𝓞 K = P`; and `Q ∩ K = P`, where `K` is
viewed inside `L` and both rings of integers inside their fields. -/
theorem T19 (P : Ideal (𝓞 K)) [P.IsPrime] (hP : P ≠ ⊥) (Q : Ideal (𝓞 L)) [Q.IsPrime] :
    List.TFAE
      [Q ∣ P.map (algebraMap (𝓞 K) (𝓞 L)),
        P.map (algebraMap (𝓞 K) (𝓞 L)) ≤ Q,
        algebraMap (𝓞 K) (𝓞 L) '' (P : Set (𝓞 K)) ⊆ Q,
        Q.comap (algebraMap (𝓞 K) (𝓞 L)) = P,
        algebraMap K L ⁻¹' (algebraMap (𝓞 L) L '' (Q : Set (𝓞 L))) =
          algebraMap (𝓞 K) K '' (P : Set (𝓞 K))] := by
  have hPmax : P.IsMaximal := Ideal.IsPrime.isMaximal ‹_› hP
  -- the two embeddings of `𝓞 K` into `L` agree
  have hcomm : ∀ r : 𝓞 K,
      algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) r) = algebraMap K L (algebraMap (𝓞 K) K r) :=
    fun r => by rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hinjK : Function.Injective (algebraMap (𝓞 K) K) := RingOfIntegers.coe_injective
  have hinjL : Function.Injective (algebraMap (𝓞 L) L) := RingOfIntegers.coe_injective
  tfae_have 1 ↔ 2 := Ideal.dvd_iff_le
  tfae_have 2 ↔ 3 := by
    rw [Ideal.map_le_iff_le_comap, Set.image_subset_iff]
    rfl
  tfae_have 3 → 4 := fun h =>
    (hPmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) fun x hx => h ⟨x, hx, rfl⟩).symm
  tfae_have 4 → 3 := fun h => by
    rw [← h]
    exact Set.image_preimage_subset _ _
  tfae_have 4 → 5 := fun h => by
    ext x
    constructor
    · rintro ⟨q, hq, hqx⟩
      have hint : IsIntegral ℤ x := by
        have hq' : IsIntegral ℤ (algebraMap (𝓞 L) L q) := RingOfIntegers.isIntegral_coe q
        rw [hqx] at hq'
        exact isIntegral_algebraMap_iff.mp hq'
      obtain ⟨r, rfl⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).mp hint
      refine ⟨r, ?_, rfl⟩
      rw [← h, SetLike.mem_coe, Ideal.mem_comap]
      have : algebraMap (𝓞 K) (𝓞 L) r = q := hinjL (by rw [hcomm, hqx])
      rw [this]
      exact hq
    · rintro ⟨r, hr, rfl⟩
      rw [← h, SetLike.mem_coe, Ideal.mem_comap] at hr
      exact ⟨_, hr, hcomm r⟩
  tfae_have 5 → 4 := fun h => by
    ext r
    rw [Ideal.mem_comap]
    have key : algebraMap (𝓞 K) K r ∈ algebraMap K L ⁻¹' (algebraMap (𝓞 L) L '' (Q : Set (𝓞 L))) ↔
        algebraMap (𝓞 K) (𝓞 L) r ∈ Q := by
      rw [Set.mem_preimage, ← hcomm, hinjL.mem_set_image, SetLike.mem_coe]
    rw [← key, h, hinjK.mem_set_image, SetLike.mem_coe]
  tfae_finish

/-- **`C3.D4`** — Marcus, Definition 3.D4 (p. 45).
Mathlib's `Q.LiesOver P` is Marcus's "`Q` lies over `P`", namely `Q ∩ 𝓞 K = P`; for a nonzero prime
`P` of `𝓞 K` and a prime `Q` of `𝓞 L` it is equivalent to `P ⊆ Q`, to `P·𝓞 L ⊆ Q` and to
`Q ∣ P·𝓞 L`. -/
theorem C3.D4 (P : Ideal (𝓞 K)) (Q : Ideal (𝓞 L)) :
    (Q.LiesOver P ↔ Q.comap (algebraMap (𝓞 K) (𝓞 L)) = P) ∧
      (P.IsPrime → P ≠ ⊥ → Q.IsPrime →
        (Q.LiesOver P ↔ algebraMap (𝓞 K) (𝓞 L) '' (P : Set (𝓞 K)) ⊆ Q) ∧
        (Q.LiesOver P ↔ P.map (algebraMap (𝓞 K) (𝓞 L)) ≤ Q) ∧
        (Q.LiesOver P ↔ Q ∣ P.map (algebraMap (𝓞 K) (𝓞 L)))) := by
  have h0 : Q.LiesOver P ↔ Q.comap (algebraMap (𝓞 K) (𝓞 L)) = P := by
    rw [Ideal.liesOver_iff, Ideal.under_def, eq_comm]
  refine ⟨h0, fun hPp hP hQ => ?_⟩
  have h := T19 K L P hP Q
  rw [h0]
  exact ⟨h.out 4 3, h.out 4 2, h.out 4 1⟩

/-- **`T20`** — Marcus, Theorem 20 (p. 45).
For number fields `K ⊆ L`: every nonzero prime `Q` of `𝓞 L` contains exactly one nonzero prime of
`𝓞 K`, namely `Q ∩ 𝓞 K` (a nonzero prime); and every nonzero prime `P` of `𝓞 K` has at least
one and only finitely many primes of `𝓞 L` lying over it, all of them nonzero. -/
theorem T20 :
    (∀ Q : Ideal (𝓞 L), Q.IsPrime → Q ≠ ⊥ →
        (Q.comap (algebraMap (𝓞 K) (𝓞 L))).IsPrime ∧ Q.comap (algebraMap (𝓞 K) (𝓞 L)) ≠ ⊥ ∧
          ∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → algebraMap (𝓞 K) (𝓞 L) '' (P : Set (𝓞 K)) ⊆ Q →
            P = Q.comap (algebraMap (𝓞 K) (𝓞 L))) ∧
      ∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ →
        (P.primesOver (𝓞 L)).Nonempty ∧ (P.primesOver (𝓞 L)).Finite ∧
          ∀ Q ∈ P.primesOver (𝓞 L), Q ≠ ⊥ := by
  refine ⟨fun Q hQ hQ0 => ⟨Ideal.IsPrime.comap _, fun h => hQ0 (Ideal.eq_bot_of_under_eq_bot h),
    fun P hP hP0 hPQ => Eq.symm (((T19 K L P hP0 Q).out 3 4).mp hPQ)⟩, fun P hP hP0 => ?_⟩
  have hPmax : P.IsMaximal := Ideal.IsPrime.isMaximal hP hP0
  obtain ⟨Q, hQmax, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  exact ⟨⟨Q, hQmax.isPrime, hQP⟩, IsDedekindDomain.primesOver_finite P (𝓞 L),
    fun Q hQ => Ideal.ne_bot_of_mem_primesOver hP0 hQ⟩

end LyingOver

end Marcus
