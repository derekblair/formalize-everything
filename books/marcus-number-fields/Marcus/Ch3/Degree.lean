import Mathlib

/-!
# Marcus, *Number Fields*, Chapter 3 — ramification index, inertial degree, Galois action

Definition 3.D5 (`e(Q|P)` and `f(Q|P)`), Theorem 21 (`∑ eᵢ fᵢ = [L:K]`), Theorem 23 and its
corollary (transitive Galois action on the primes over `P`; `r e f = [L:K]`), and
Definition 3.D7 (ramified, unramified, split completely, inert, totally ramified primes).

Statements are paraphrased; no proofs or exposition from the book are reproduced.
-/

open NumberField
open scoped Pointwise

namespace Marcus

section Degree

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

omit [NumberField K] in
/-- A prime of `𝓞 L` over a nonzero prime `P` of `𝓞 K` has positive ramification index. -/
private theorem ramificationIdx_pos_aux {P : Ideal (𝓞 K)} (hP : P ≠ ⊥) (Q : Ideal (𝓞 L))
    [Q.IsPrime] [Q.LiesOver P] : 0 < Q.ramificationIdx (𝓞 K) := by
  classical
  have hmap : P.map (algebraMap (𝓞 K) (𝓞 L)) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hP
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count P Q hmap,
    Multiset.count_pos, Ideal.mem_normalizedFactors_iff hmap]
  exact ⟨‹_›, Ideal.map_le_iff_le_comap.mpr (Q.over_def P).le⟩

/-- **`C3.D5`** — Marcus, Definition 3.D5 (pp. 45–46).
For number fields `K ⊆ L`, a nonzero prime `P` of `𝓞 K` and a prime `Q` of `𝓞 L` over it,
Mathlib's `Q.ramificationIdx (𝓞 K)` is the exact exponent of `Q` in `P·𝓞 L`, and
`Q.inertiaDeg (𝓞 K)` is the degree `[𝓞 L ⧸ Q : 𝓞 K ⧸ P]`. -/
theorem C3.D5 (P : Ideal (𝓞 K)) [P.IsPrime] (hP : P ≠ ⊥) (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Q.LiesOver P] :
    (Q ^ Q.ramificationIdx (𝓞 K) ∣ P.map (algebraMap (𝓞 K) (𝓞 L)) ∧
        ¬Q ^ (Q.ramificationIdx (𝓞 K) + 1) ∣ P.map (algebraMap (𝓞 K) (𝓞 L))) ∧
      Q.inertiaDeg (𝓞 K) = Module.finrank (𝓞 K ⧸ P) (𝓞 L ⧸ Q) := by
  have : P.IsMaximal := Ideal.IsPrime.isMaximal ‹_› hP
  have hQ0 : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hP Q
  have : Q.IsMaximal := Ideal.IsPrime.isMaximal ‹_› hQ0
  have hmap : P.map (algebraMap (𝓞 K) (𝓞 L)) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hP
  have hQprime : Prime Q := Ideal.prime_of_isPrime hQ0 ‹_›
  refine ⟨?_, Ideal.inertiaDeg_eq_of_isMaximal P Q⟩
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity P Q hmap]
  exact ⟨pow_multiplicity_dvd _ _, (FiniteMultiplicity.of_prime_left hQprime hmap)
    |>.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)⟩

/-- **`T21`** — Marcus, Theorem 21 (p. 47).
Let `P` be a nonzero prime of `𝓞 K` and `P·𝓞 L = Q₁^{e₁} ⋯ Q_r^{e_r}` with distinct nonzero
primes `Qᵢ` of `𝓞 L`. Then `∑ eᵢ fᵢ = [L:K]`, where `fᵢ = f(Qᵢ|P)` is Mathlib's inertia degree
(identified with `[𝓞 L ⧸ Qᵢ : 𝓞 K ⧸ P]` in `C3.D5`). -/
theorem T21 (P : Ideal (𝓞 K)) [P.IsPrime] (hP : P ≠ ⊥) {ι : Type*} [Fintype ι]
    (Q : ι → Ideal (𝓞 L)) (hQinj : Function.Injective Q) (hQ : ∀ i, (Q i).IsPrime ∧ Q i ≠ ⊥)
    (e : ι → ℕ) (hfac : P.map (algebraMap (𝓞 K) (𝓞 L)) = ∏ i, Q i ^ e i) :
    ∑ i, e i * (Q i).inertiaDeg (𝓞 K) = Module.finrank K L := by
  classical
  have hPmax : P.IsMaximal := Ideal.IsPrime.isMaximal ‹_› hP
  have hmap : P.map (algebraMap (𝓞 K) (𝓞 L)) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hP
  have hprime : ∀ i, Prime (Q i) := fun i => Ideal.prime_of_isPrime (hQ i).2 (hQ i).1
  -- the normalized factors of `P·𝓞 L`, read off from the given factorization
  have hNF : UniqueFactorizationMonoid.normalizedFactors (P.map (algebraMap (𝓞 K) (𝓞 L))) =
      ∑ i, Multiset.replicate (e i) (Q i) := by
    have hprod : (∑ i, Multiset.replicate (e i) (Q i)).prod = P.map (algebraMap (𝓞 K) (𝓞 L)) := by
      rw [hfac, Multiset.prod_sum]
      simp only [Multiset.prod_replicate]
    rw [← hprod]
    refine UniqueFactorizationMonoid.normalizedFactors_prod_of_prime fun p hp => ?_
    obtain ⟨i, -, hi⟩ := Multiset.mem_sum.mp hp
    rw [Multiset.eq_of_mem_replicate hi]
    exact hprime i
  -- every `Qᵢ` with `eᵢ ≠ 0` lies over `P`
  have hlies : ∀ i, e i ≠ 0 → (Q i).LiesOver P := by
    intro i hi
    have := (hQ i).1
    have hmem : Q i ∈ UniqueFactorizationMonoid.normalizedFactors
        (P.map (algebraMap (𝓞 K) (𝓞 L))) := by
      rw [hNF, Multiset.mem_sum]
      exact ⟨i, Finset.mem_univ _, Multiset.mem_replicate.mpr ⟨hi, rfl⟩⟩
    have hle := ((Ideal.mem_normalizedFactors_iff hmap).mp hmem).2
    exact ⟨hPmax.eq_of_le (Ideal.IsPrime.comap _).ne_top (Ideal.map_le_iff_le_comap.mp hle)⟩
  rw [IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L,
    ← Ideal.sum_ramification_inertia_eq_finrank P (𝓞 L)]
  refine Finset.sum_bij_ne_zero
    (fun i _ hi => ⟨Q i, (hQ i).1, hlies i (left_ne_zero_of_mul hi)⟩)
    (fun _ _ _ => Finset.mem_univ _)
    (fun i₁ _ _ i₂ _ _ h => hQinj (congrArg Subtype.val h)) ?_ ?_
  · rintro ⟨q, hqp, hql⟩ - -
    have hmem : q ∈ UniqueFactorizationMonoid.normalizedFactors
        (P.map (algebraMap (𝓞 K) (𝓞 L))) :=
      (Ideal.mem_normalizedFactors_iff hmap).mpr
        ⟨hqp, Ideal.map_le_iff_le_comap.mpr (q.over_def P).le⟩
    rw [hNF, Multiset.mem_sum] at hmem
    obtain ⟨i, -, hi⟩ := hmem
    obtain ⟨hei, rfl⟩ := Multiset.mem_replicate.mp hi
    have := (hQ i).1
    exact ⟨i, Finset.mem_univ _, mul_ne_zero hei (Ideal.inertiaDeg_pos (Q i) (𝓞 K)).ne', rfl⟩
  · intro i _ hi
    have := (hQ i).1
    have := hlies i (left_ne_zero_of_mul hi)
    show e i * _ = (Q i).ramificationIdx (𝓞 K) * (Q i).inertiaDeg (𝓞 K)
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count P (Q i) hmap, hNF,
      Multiset.count_sum', Finset.sum_eq_single i]
    · rw [Multiset.count_replicate_self]
    · intro j _ hji
      exact Multiset.count_eq_zero.mpr fun h => hji (hQinj (Multiset.eq_of_mem_replicate h)).symm
    · exact fun h => absurd (Finset.mem_univ i) h

/-- **`T23`** — Marcus, Theorem 23 (p. 49).
For a Galois extension `L/K` of number fields and a prime `P` of `𝓞 K`, every `σ ∈ Gal(L/K)` maps
primes of `𝓞 L` over `P` to primes over `P`, and any two primes over `P` are conjugate under
`Gal(L/K)`. -/
theorem T23 [IsGalois K L] (P : Ideal (𝓞 K)) [P.IsPrime] :
    (∀ σ : L ≃ₐ[K] L, ∀ Q ∈ P.primesOver (𝓞 L), σ • Q ∈ P.primesOver (𝓞 L)) ∧
      ∀ Q ∈ P.primesOver (𝓞 L), ∀ Q' ∈ P.primesOver (𝓞 L), ∃ σ : L ≃ₐ[K] L, σ • Q = Q' := by
  refine ⟨fun σ Q hQ => ?_, fun Q hQ Q' hQ' => ?_⟩
  · obtain ⟨_, _⟩ := hQ
    exact ⟨inferInstance, inferInstance⟩
  · obtain ⟨_, _⟩ := hQ
    obtain ⟨_, _⟩ := hQ'
    exact Ideal.exists_smul_eq_of_isGaloisGroup P Q Q' (L ≃ₐ[K] L)

/-- **`T23.C`** — Marcus, Corollary to Theorem 23 (p. 50).
For a Galois extension `L/K` of number fields and a prime `P` of `𝓞 K`, all primes of `𝓞 L`
over `P` have the same ramification index `e` and inertial degree `f`, and `r e f = [L:K]`
where `r` is the number of primes over `P`. -/
theorem T23.C [IsGalois K L] (P : Ideal (𝓞 K)) [P.IsPrime] :
    (∀ Q ∈ P.primesOver (𝓞 L), ∀ Q' ∈ P.primesOver (𝓞 L),
        Q.ramificationIdx (𝓞 K) = Q'.ramificationIdx (𝓞 K) ∧
          Q.inertiaDeg (𝓞 K) = Q'.inertiaDeg (𝓞 K)) ∧
      ∀ Q ∈ P.primesOver (𝓞 L),
        (P.primesOver (𝓞 L)).ncard * (Q.ramificationIdx (𝓞 K) * Q.inertiaDeg (𝓞 K)) =
          Module.finrank K L := by
  refine ⟨fun Q hQ Q' hQ' => ?_, fun Q hQ => ?_⟩
  · obtain ⟨_, _⟩ := hQ
    obtain ⟨_, _⟩ := hQ'
    exact ⟨Ideal.ramificationIdx_eq_of_isGaloisGroup P Q Q' (L ≃ₐ[K] L),
      Ideal.inertiaDeg_eq_of_isGaloisGroup P Q Q' (L ≃ₐ[K] L)⟩
  · obtain ⟨_, _⟩ := hQ
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx P Q (L ≃ₐ[K] L),
      ← Ideal.inertiaDegIn_eq_inertiaDeg P Q (L ≃ₐ[K] L),
      Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn P (𝓞 L) (L ≃ₐ[K] L),
      IsGaloisGroup.card_eq_finrank (L ≃ₐ[K] L) K L]

/-- Marcus 3.D7: `P` *ramifies* in `L` when some prime of `𝓞 L` over `P` has ramification
index `> 1`. -/
def C3.D7.Ramifies (P : Ideal (𝓞 K)) : Prop :=
  ∃ Q ∈ P.primesOver (𝓞 L), 1 < Q.ramificationIdx (𝓞 K)

/-- Marcus 3.D7: `P` is *unramified* in `L` when it does not ramify. -/
def C3.D7.Unramified (P : Ideal (𝓞 K)) : Prop :=
  ¬C3.D7.Ramifies K L P

/-- Marcus 3.D7: `P` *splits completely* in `L` when there are `[L:K]` distinct primes of `𝓞 L`
over `P`. -/
def C3.D7.SplitsCompletely (P : Ideal (𝓞 K)) : Prop :=
  (P.primesOver (𝓞 L)).ncard = Module.finrank K L

/-- Marcus 3.D7: `P` is *inert* in `L` when `P·𝓞 L` is prime. -/
def C3.D7.Inert (P : Ideal (𝓞 K)) : Prop :=
  (P.map (algebraMap (𝓞 K) (𝓞 L))).IsPrime

/-- Marcus 3.D7: `P` is *totally ramified* in `L` when `r = f = 1` and `e = [L:K]`. -/
def C3.D7.TotallyRamified (P : Ideal (𝓞 K)) : Prop :=
  (P.primesOver (𝓞 L)).ncard = 1 ∧
    ∀ Q ∈ P.primesOver (𝓞 L),
      Q.inertiaDeg (𝓞 K) = 1 ∧ Q.ramificationIdx (𝓞 K) = Module.finrank K L

/-- **`C3.D7`** — Marcus, Definition 3.D7 (pp. 50–51).
For a nonzero prime `P` of `𝓞 K`, with the notions defined above: `P` is unramified iff every
prime over it has `e = 1`; `P` splits completely iff every prime over it has `e = f = 1`; `P` is
inert iff `r = 1` and `e = 1`, and then `f = [L:K]`; `P` is totally ramified iff some prime over
it has `e = [L:K]`. -/
theorem C3.D7 (P : Ideal (𝓞 K)) [P.IsPrime] (hP : P ≠ ⊥) :
    (C3.D7.Unramified K L P ↔ ∀ Q ∈ P.primesOver (𝓞 L), Q.ramificationIdx (𝓞 K) = 1) ∧
      (C3.D7.SplitsCompletely K L P ↔
        ∀ Q ∈ P.primesOver (𝓞 L), Q.ramificationIdx (𝓞 K) = 1 ∧ Q.inertiaDeg (𝓞 K) = 1) ∧
      (C3.D7.Inert K L P ↔
        (P.primesOver (𝓞 L)).ncard = 1 ∧ ∀ Q ∈ P.primesOver (𝓞 L), Q.ramificationIdx (𝓞 K) = 1) ∧
      (C3.D7.Inert K L P →
        ∀ Q ∈ P.primesOver (𝓞 L), Q.inertiaDeg (𝓞 K) = Module.finrank K L) ∧
      (C3.D7.TotallyRamified K L P ↔
        ∃ Q ∈ P.primesOver (𝓞 L), Q.ramificationIdx (𝓞 K) = Module.finrank K L) := by
  classical
  have hPmax : P.IsMaximal := Ideal.IsPrime.isMaximal ‹_› hP
  have hmap : P.map (algebraMap (𝓞 K) (𝓞 L)) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hP
  -- the fundamental identity, summed over the primes above `P`
  have hfund : ∑ q : P.primesOver (𝓞 L), q.1.ramificationIdx (𝓞 K) * q.1.inertiaDeg (𝓞 K) =
      Module.finrank K L := by
    rw [IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]
    exact Ideal.sum_ramification_inertia_eq_finrank P (𝓞 L)
  have he : ∀ q : P.primesOver (𝓞 L), 1 ≤ q.1.ramificationIdx (𝓞 K) :=
    fun q => ramificationIdx_pos_aux K L hP q.1
  have hf : ∀ q : P.primesOver (𝓞 L), 1 ≤ q.1.inertiaDeg (𝓞 K) :=
    fun q => Ideal.inertiaDeg_pos q.1 (𝓞 K)
  have hcard : (P.primesOver (𝓞 L)).ncard = Fintype.card (P.primesOver (𝓞 L)) :=
    (Set.fintypeCard_eq_ncard _).symm
  -- if there is exactly one prime above `P`, the fundamental identity has one term
  have hsingle : (P.primesOver (𝓞 L)).ncard = 1 → ∀ Q (hQ : Q ∈ P.primesOver (𝓞 L)),
      Q.ramificationIdx (𝓞 K) * Q.inertiaDeg (𝓞 K) = Module.finrank K L := by
    intro h1 Q hQ
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h1
    rw [← hfund, Finset.sum_eq_single ⟨Q, hQ⟩]
    · intro q _ hq
      refine absurd (Subtype.ext ?_) hq
      have hq' : q.1 ∈ ({a} : Set (Ideal (𝓞 L))) := ha ▸ q.2
      have hQ' : Q ∈ ({a} : Set (Ideal (𝓞 L))) := ha ▸ hQ
      exact (Set.mem_singleton_iff.mp hq').trans (Set.mem_singleton_iff.mp hQ').symm
    · exact fun h => absurd (Finset.mem_univ _) h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- unramified
    simp only [C3.D7.Unramified, C3.D7.Ramifies, not_exists, not_and, not_lt]
    refine forall₂_congr fun Q hQ => ?_
    have : 1 ≤ Q.ramificationIdx (𝓞 K) := he ⟨Q, hQ⟩
    constructor <;> intro h <;> omega
  · -- splits completely
    have hle1 : ∀ q ∈ (Finset.univ : Finset (P.primesOver (𝓞 L))),
        (fun _ => 1) q ≤ q.1.ramificationIdx (𝓞 K) * q.1.inertiaDeg (𝓞 K) :=
      fun q _ => Nat.mul_le_mul (he q) (hf q)
    have hcard' : (P.primesOver (𝓞 L)).ncard = ∑ _q : P.primesOver (𝓞 L), 1 := by
      rw [hcard, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    rw [C3.D7.SplitsCompletely, hcard', ← hfund, Finset.sum_eq_sum_iff_of_le hle1]
    constructor
    · intro h Q hQ
      exact mul_eq_one.mp (h ⟨Q, hQ⟩ (Finset.mem_univ _)).symm
    · intro h q _
      obtain ⟨h1, h2⟩ := h q.1 q.2
      rw [h1, h2]
  · -- inert
    constructor
    · intro hI
      have hImax : (P.map (algebraMap (𝓞 K) (𝓞 L))).IsMaximal := Ideal.IsPrime.isMaximal hI hmap
      have hImem : P.map (algebraMap (𝓞 K) (𝓞 L)) ∈ P.primesOver (𝓞 L) :=
        ⟨hI, ⟨hPmax.eq_of_le (Ideal.IsPrime.comap _).ne_top Ideal.le_comap_map⟩⟩
      have huniq : ∀ Q ∈ P.primesOver (𝓞 L), Q = P.map (algebraMap (𝓞 K) (𝓞 L)) := by
        rintro Q ⟨hQp, hQl⟩
        exact (hImax.eq_of_le hQp.ne_top
          (Ideal.map_le_iff_le_comap.mpr (Q.over_def P).le)).symm
      refine ⟨Set.ncard_eq_one.mpr ⟨_, Set.eq_singleton_iff_unique_mem.mpr ⟨hImem, huniq⟩⟩,
        fun Q hQ => ?_⟩
      obtain ⟨_, _⟩ := hQ
      have hprime : Prime (P.map (algebraMap (𝓞 K) (𝓞 L))) := Ideal.prime_of_isPrime hmap hI
      rw [Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count P Q hmap,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hprime.irreducible, normalize_eq,
        huniq Q ⟨‹_›, ‹_›⟩, Multiset.count_singleton_self]
    · rintro ⟨h1, he1⟩
      obtain ⟨Q, hQ⟩ := Set.ncard_eq_one.mp h1
      have hQmem : Q ∈ P.primesOver (𝓞 L) := hQ ▸ Set.mem_singleton Q
      obtain ⟨hQp, hQl⟩ := hQmem
      have hprod := Ideal.map_algebraMap_eq_finsetProd_pow (R := 𝓞 L) hP
      rw [Finset.prod_eq_single Q, he1 Q ⟨hQp, hQl⟩, pow_one] at hprod
      · rw [C3.D7.Inert, hprod]
        exact hQp
      · intro b hb hbQ
        rw [Set.mem_toFinset, hQ] at hb
        exact absurd (Set.mem_singleton_iff.mp hb) hbQ
      · intro hQ'
        exact (hQ' (Set.mem_toFinset.mpr ⟨hQp, hQl⟩)).elim
  · -- inert: `f = [L:K]`
    intro hI Q hQ
    have hr : (P.primesOver (𝓞 L)).ncard = 1 := by
      have hImax : (P.map (algebraMap (𝓞 K) (𝓞 L))).IsMaximal := Ideal.IsPrime.isMaximal hI hmap
      have hImem : P.map (algebraMap (𝓞 K) (𝓞 L)) ∈ P.primesOver (𝓞 L) :=
        ⟨hI, ⟨hPmax.eq_of_le (Ideal.IsPrime.comap _).ne_top Ideal.le_comap_map⟩⟩
      refine Set.ncard_eq_one.mpr ⟨_, Set.eq_singleton_iff_unique_mem.mpr ⟨hImem, ?_⟩⟩
      rintro Q' ⟨hQp, hQl⟩
      exact (hImax.eq_of_le hQp.ne_top
        (Ideal.map_le_iff_le_comap.mpr (Q'.over_def P).le)).symm
    have hfn := hsingle hr Q hQ
    obtain ⟨_, _⟩ := hQ
    have hQI : Q = P.map (algebraMap (𝓞 K) (𝓞 L)) :=
      (Ideal.IsPrime.isMaximal hI hmap).eq_of_le (Ideal.IsPrime.ne_top ‹_›)
        (Ideal.map_le_iff_le_comap.mpr (Q.over_def P).le) |>.symm
    have he1 : Q.ramificationIdx (𝓞 K) = 1 := by
      have hprime : Prime (P.map (algebraMap (𝓞 K) (𝓞 L))) := Ideal.prime_of_isPrime hmap hI
      rw [Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count P Q hmap,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hprime.irreducible, normalize_eq,
        hQI, Multiset.count_singleton_self]
    rwa [he1, one_mul] at hfn
  · -- totally ramified
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨Q, hQ⟩ := Set.ncard_eq_one.mp h1
      have hQmem : Q ∈ P.primesOver (𝓞 L) := hQ ▸ Set.mem_singleton Q
      exact ⟨Q, hQmem, (h2 Q hQmem).2⟩
    · rintro ⟨Q, hQ, heQ⟩
      have hn : 0 < Module.finrank K L := Module.finrank_pos
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (P.primesOver (𝓞 L)))
        (fun q : P.primesOver (𝓞 L) => q.1.ramificationIdx (𝓞 K) * q.1.inertiaDeg (𝓞 K))
        (Finset.mem_univ ⟨Q, hQ⟩)
      have hrest := Finset.card_nsmul_le_sum
        ((Finset.univ : Finset (P.primesOver (𝓞 L))).erase ⟨Q, hQ⟩)
        (fun q : P.primesOver (𝓞 L) => q.1.ramificationIdx (𝓞 K) * q.1.inertiaDeg (𝓞 K)) 1
        (fun q _ => Nat.mul_le_mul (he q) (hf q))
      rw [smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ] at hrest
      rw [hfund] at hsplit
      change Q.ramificationIdx (𝓞 K) * Q.inertiaDeg (𝓞 K) + _ = _ at hsplit
      rw [heQ] at hsplit
      have hfQ : 1 ≤ Q.inertiaDeg (𝓞 K) := hf ⟨Q, hQ⟩
      have hcard1 : 1 ≤ Fintype.card (P.primesOver (𝓞 L)) :=
        Fintype.card_pos_iff.mpr ⟨⟨Q, hQ⟩⟩
      have hle : Module.finrank K L ≤ Module.finrank K L * Q.inertiaDeg (𝓞 K) :=
        Nat.le_mul_of_pos_right _ hfQ
      have hfeq : Module.finrank K L * Q.inertiaDeg (𝓞 K) = Module.finrank K L * 1 := by omega
      have hf1 : Q.inertiaDeg (𝓞 K) = 1 := Nat.eq_of_mul_eq_mul_left hn hfeq
      have hr1 : Fintype.card (P.primesOver (𝓞 L)) = 1 := by omega
      have huniq : ∀ Q' ∈ P.primesOver (𝓞 L), Q' = Q := fun Q' hQ' =>
        congrArg Subtype.val (Fintype.card_le_one_iff.mp hr1.le ⟨Q', hQ'⟩ ⟨Q, hQ⟩)
      refine ⟨hcard.trans hr1, fun Q' hQ' => ?_⟩
      rw [huniq Q' hQ']
      exact ⟨hf1, heQ⟩

end Degree

end Marcus
