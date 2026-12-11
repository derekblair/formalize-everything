import Marcus.Ch1.CyclotomicSeventeenCertificates

/-!
# The seventeenth cyclotomic ring is a PID

The Minkowski bound of `ℚ(ζ₁₇)` is below `13255`. Apart from the ramified prime `17`, the
primes needing a principal representative are `2` (inertia degree `8`), `67` and `101`
(inertia degree `2`) and the hundred primes `q ≡ 1 (mod 17)` below the bound; their
certificates are in `Marcus.Ch1.CyclotomicSeventeenCertificates`, produced by
`tools/cyclotomic_pid.py` and re-proved in Lean by `Aux.ch1.exists_primesOver_isPrincipal_of_factor`.
Every other prime `q` below the bound has `q ^ f` above it.
-/

namespace Marcus

open NumberField Polynomial

namespace Aux.ch1

open InfinitePlace Nat Real cyclotomic IsCyclotomicExtension IsCyclotomicExtension.Rat
open RingOfIntegers NumberField.Ideal

universe u

/-- The Minkowski bound of the seventeenth cyclotomic field has floor `13254`. -/
theorem floor_minkowskiNormBound_seventeen (K : Type u) [Field K] [NumberField K]
    [IsCyclotomicExtension {17} ℚ K] : ⌊minkowskiNormBound K⌋₊ = 13254 := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  rw [minkowskiNormBound, floor_eq_iff (by positivity), discr_prime 17 K, finrank 17 K,
    nrComplexPlaces_eq_totient_div_two 17, totient_prime (by norm_num)]
  norm_num
  have hslo : (1691869691 : ℝ) ≤ √2862423051509815793 :=
    (Real.le_sqrt' (by norm_num)).2 (by norm_num)
  have hshi : √2862423051509815793 < 1691869692 :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  constructor
  · calc 13254 ≤ (4 / 3.141593) ^ 8 * (638512875 / 562949953421312 * 1691869691) := by
          norm_num
      _ ≤ (4 / Real.pi) ^ 8 * (638512875 / 562949953421312 * √2862423051509815793) := by
        have := Real.pi_lt_d6
        gcongr
  · have hdiv : 4 / Real.pi < 4 / 3.141592 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) Real.pi_gt_d6
    have hpow : (4 / Real.pi) ^ 8 < (4 / 3.141592) ^ 8 :=
      pow_lt_pow_left₀ hdiv (by positivity) (by norm_num)
    have hcoef : 638512875 / 562949953421312 * √2862423051509815793 <
        638512875 / 562949953421312 * 1691869692 :=
      mul_lt_mul_of_pos_left hshi (by norm_num)
    have hupper : (4 / Real.pi) ^ 8 * (638512875 / 562949953421312 * √2862423051509815793) <
        (4 / 3.141592) ^ 8 * (638512875 / 562949953421312 * 1691869692) :=
      (mul_le_mul_of_nonneg_right hpow.le (by positivity)).trans_lt
        (mul_lt_mul_of_pos_left hcoef (by positivity))
    refine hupper.trans ?_
    norm_num

/-- A prime `q ≤ 13254` with `q ≡ 1 (mod 17)` is in the list `seventeen_split_primes`: a
kernel computation over `q = 17k + 1`, `k < 780`. Kernel `decide` cannot evaluate
`Nat.Prime` for numbers this size (its well-founded recursion exhausts the recursion-depth
budget), so the computation checks list membership or exhibits a divisor in `Icc 2 115`
(a composite `n ≤ 13254` has a divisor at most `√13254 < 116`). -/
theorem seventeen_split_primes_complete {q : ℕ} (hq : q.Prime)
    (h1 : orderOf (q : ZMod 17) = 1) (hle : q ≤ 13254) : q ∈ seventeen_split_primes := by
  have key : ∀ k ∈ Finset.range 780, k = 0 ∨ (17 * k + 1) ∈ seventeen_split_primes ∨
      ∃ d ∈ Finset.Icc 2 115, d ∣ (17 * k + 1) := by
    set_option maxRecDepth 8000 in decide
  replace key : ∀ k ∈ Finset.range 780,
      (17 * k + 1).Prime → 17 * k + 1 ∈ seventeen_split_primes := by
    intro k hk hpr
    rcases key k hk with rfl | h | ⟨d, hd, hdvd⟩
    · exact absurd hpr (by norm_num)
    · exact h
    · obtain ⟨h2, h115⟩ := Finset.mem_Icc.mp hd
      rcases hpr.eq_one_or_self_of_dvd d hdvd with rfl | hdn
      · omega
      · have hk6 : k ≤ 6 := by omega
        interval_cases k <;> first
          | exact absurd hpr (by decide)
          | (exact Finset.mem_insert_self _ _)
  have hq1 : q % 17 = 1 := by
    have h : (q : ZMod 17) = 1 := orderOf_eq_one_iff.mp h1
    have h' := (ZMod.natCast_eq_natCast_iff q 1 17).mp h
    have h'' : q % 17 = 1 % 17 := h'
    rwa [show (1 : ℕ) % 17 = 1 by norm_num] at h''
  rw [← Nat.div_add_mod q 17, hq1] at hq ⊢
  exact key (q / 17) (Finset.mem_range.mpr (by omega)) hq

/-- Away from `2, 67, 101` and the split primes, a prime `q ≠ 17` below the bound has
`q ^ f > 13254`, where `f` is its order modulo `17`. -/
theorem lt_pow_orderOf_seventeen {q : ℕ} (hq : q.Prime) (h17 : q ≠ 17) (hle : q ≤ 13254)
    (hs : q ∉ ({2, 67, 101} : Finset ℕ) ∪ seventeen_split_primes) :
    13254 < q ^ orderOf (q : ZMod 17) := by
  by_cases h1 : orderOf (q : ZMod 17) = 1
  · exact absurd (seventeen_split_primes_complete hq h1 hle)
      (fun h => hs (Finset.mem_union_right _ h))
  have hpos : 0 < orderOf (q : ZMod 17) :=
    orderOf_pos_iff.mpr <| isOfFinOrder_iff_isUnit.mpr <|
      (ZMod.isUnit_iff_coprime q 17).mpr <| (Nat.coprime_primes hq (by norm_num)).mpr h17
  have hf2 : 2 ≤ orderOf (q : ZMod 17) := by omega
  by_cases hq116 : 116 ≤ q
  · calc 13254 < q ^ 2 := by nlinarith
      _ ≤ q ^ orderOf (q : ZMod 17) := Nat.pow_le_pow_right hq.pos hf2
  · interval_cases q <;> first
      | exact absurd hq (by decide)
      | exact absurd (by decide) h17
      | rw [(orderOf_eq_iff (n := 2) (by norm_num)).mpr (by decide)]; decide
      | rw [(orderOf_eq_iff (n := 4) (by norm_num)).mpr (by decide)]; decide
      | rw [(orderOf_eq_iff (n := 8) (by norm_num)).mpr (by decide)]; decide
      | rw [(orderOf_eq_iff (n := 16) (by norm_num)).mpr (by decide)]; decide
      | exact absurd hs (by set_option maxRecDepth 8000 in decide)

variable (K : Type u) [Field K] [NumberField K] [IsCyclotomicExtension {17} ℚ K]

/-- Away from `2, 67, 101` and the split primes, a prime `q ≠ 17` below the bound has a prime
over it of sufficiently large norm. -/
theorem exists_primesOver_lt_seventeen {q : ℕ} (hq : q.Prime) (h17 : q ≠ 17) (hle : q ≤ 13254)
    (hs : q ∉ ({2, 67, 101} : Finset ℕ) ∪ seventeen_split_primes) :
    ∃ P ∈ Ideal.primesOver (Ideal.span {(q : ℤ)}) (𝓞 K),
      13254 < q ^ P.inertiaDeg ℤ := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨P⟩ := (Ideal.span {(q : ℤ)}).nonempty_primesOver (S := 𝓞 K)
  refine ⟨P, P.prop, ?_⟩
  rw [inertiaDeg_eq_of_not_dvd (m := 17) q K P (by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h
    subst this
    exact h17 rfl)]
  exact lt_pow_orderOf_seventeen hq h17 hle hs

/-- The prime `17` is ramified and principal. -/
theorem exists_primesOver_isPrincipal_seventeen :
    ∃ P ∈ Ideal.primesOver (Ideal.span {(17 : ℤ)}) (𝓞 K), Submodule.IsPrincipal P := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have : (Ideal.span {(17 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).mpr (Nat.prime_iff_prime_int.mp (by norm_num))
  obtain ⟨P⟩ := (Ideal.span {(17 : ℤ)}).nonempty_primesOver (S := 𝓞 K)
  exact ⟨P, P.prop, (eq_span_zeta_sub_one_of_liesOver' 17 K (zeta_spec 17 ℚ K) P).symm ▸
    inferInstance⟩

/-- The ring of integers of the seventeenth cyclotomic field is a principal ideal domain. -/
theorem seventeen_pid : IsPrincipalIdealRing (𝓞 K) := by
  have : IsGalois ℚ K := isGalois {17} ℚ K
  refine isPrincipalIdealRing_of_isPrincipal_of_lt_or_isPrincipal_of_mem_primesOver_of_mem_Icc
    fun q hq hprime ↦ ?_
  rw [floor_minkowskiNormBound_seventeen K] at hq ⊢
  have hle : q ≤ 13254 := (Finset.mem_Icc.mp hq).2
  by_cases h17 : q = 17
  · subst h17
    exact (exists_primesOver_isPrincipal_seventeen K).imp fun P hP ↦ ⟨hP.1, .inr hP.2⟩
  by_cases hqc : q ∈ seventeen_exceptional
  · exact (seventeen_certificate K hqc).imp fun P hP ↦ ⟨hP.1, .inr hP.2⟩
  · have hs : q ∉ ({2, 67, 101} : Finset ℕ) ∪ seventeen_split_primes := by
      simpa only [seventeen_exceptional, seventeen_nonsplit_primes] using hqc
    exact (exists_primesOver_lt_seventeen K hprime h17 hle hs).imp fun P hP ↦ ⟨hP.1, .inl hP.2⟩

end Aux.ch1

end Marcus
