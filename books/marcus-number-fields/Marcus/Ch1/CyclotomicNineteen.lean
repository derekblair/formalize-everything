import Marcus.Ch1.CyclotomicNineteenCertificates

/-!
# The nineteenth cyclotomic ring is a PID

The Minkowski bound of `ℚ(ζ₁₉)` is below `105934`. Apart from the ramified prime `19`, the
primes needing a principal representative are `7` and `11` (inertia degree `3`), `37`, `113`,
`151` and `227` (inertia degree `2`) and the 552 primes `q ≡ 1 (mod 19)` below the bound;
their certificates are in `Marcus.Ch1.CyclotomicNineteenCertificates`, produced by
`tools/cyclotomic_pid.py` and re-proved in Lean by
`Aux.ch1.exists_primesOver_isPrincipal_of_factor`. Every other prime `q` below the bound has
`q ^ f` above it.
-/

namespace Marcus

open NumberField Polynomial

namespace Aux.ch1

open InfinitePlace Nat Real cyclotomic IsCyclotomicExtension IsCyclotomicExtension.Rat
open RingOfIntegers NumberField.Ideal

universe u

/-- The Minkowski bound of the nineteenth cyclotomic field has floor `105933`. -/
theorem floor_minkowskiNormBound_nineteen (K : Type u) [Field K] [NumberField K]
    [IsCyclotomicExtension {19} ℚ K] : ⌊minkowskiNormBound K⌋₊ = 105933 := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  rw [minkowskiNormBound, floor_eq_iff (by positivity), discr_prime 19 K, finrank 19 K,
    nrComplexPlaces_eq_totient_div_two 19, totient_prime (by norm_num)]
  norm_num
  have hslo : (74029634996 : ℝ) ≤ √5480386857784802185939 :=
    (Real.le_sqrt' (by norm_num)).2 (by norm_num)
  have hshi : √5480386857784802185939 < 74029634997 :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  constructor
  · calc 105933 ≤ (4 / 3.141593) ^ 9 * (14889875 / 91507169819844 * 74029634996) := by
          norm_num
      _ ≤ (4 / Real.pi) ^ 9 * (14889875 / 91507169819844 * √5480386857784802185939) := by
        have := Real.pi_lt_d6
        gcongr
  · have hdiv : 4 / Real.pi < 4 / 3.141592 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) Real.pi_gt_d6
    have hpow : (4 / Real.pi) ^ 9 < (4 / 3.141592) ^ 9 :=
      pow_lt_pow_left₀ hdiv (by positivity) (by norm_num)
    have hcoef : 14889875 / 91507169819844 * √5480386857784802185939 <
        14889875 / 91507169819844 * 74029634997 :=
      mul_lt_mul_of_pos_left hshi (by norm_num)
    have hupper : (4 / Real.pi) ^ 9 * (14889875 / 91507169819844 * √5480386857784802185939) <
        (4 / 3.141592) ^ 9 * (14889875 / 91507169819844 * 74029634997) :=
      (mul_le_mul_of_nonneg_right hpow.le (by positivity)).trans_lt
        (mul_lt_mul_of_pos_left hcoef (by positivity))
    exact hupper.trans (by norm_num)

-- The subset decision and the case split below exceed the default recursion depth.
set_option maxRecDepth 8000 in
/-- A prime `q ≤ 105933` with `q ≡ 1 (mod 19)` is in the list `nineteen_split_primes`: a
kernel computation over `q = 19k + 1`, `k < 5576` (`nineteen_split_primes_table`). Kernel `decide`
cannot evaluate `Nat.Prime` for numbers this size (its well-founded recursion exhausts the
recursion-depth budget), so the computation exhibits a divisor instead: a composite
`n ≤ 105933` has one at most `√105933 ≤ 325`. -/
theorem nineteen_split_primes_complete {q : ℕ} (hq : q.Prime)
    (h1 : orderOf (q : ZMod 19) = 1) (hle : q ≤ 105933) : q ∈ nineteen_split_primes := by
  have hsub : nineteen_small_primes ⊆ Finset.Icc 2 325 := by decide
  have key : ∀ k ∈ Finset.range 5576,
      (19 * k + 1).Prime → 19 * k + 1 ∈ nineteen_split_primes := by
    intro k hk hpr
    rcases nineteen_split_primes_table k hk with rfl | ⟨d, hd, hdvd⟩ | h
    · exact absurd hpr (by norm_num)
    · obtain ⟨h2, h325⟩ := Finset.mem_Icc.mp (hsub hd)
      rcases hpr.eq_one_or_self_of_dvd d hdvd with rfl | hdn
      · omega
      · have hk17 : k ≤ 17 := by omega
        interval_cases k <;> first
          | exact absurd hpr (by decide)
          | set_option maxRecDepth 8000 in decide
    · exact h
  have hq1 : q % 19 = 1 := by
    have h : (q : ZMod 19) = 1 := orderOf_eq_one_iff.mp h1
    have h' := (ZMod.natCast_eq_natCast_iff q 1 19).mp h
    have h'' : q % 19 = 1 % 19 := h'
    rwa [show (1 : ℕ) % 19 = 1 by norm_num] at h''
  rw [← Nat.div_add_mod q 19, hq1] at hq ⊢
  exact key (q / 19) (Finset.mem_range.mpr (by omega)) hq

-- `interval_cases` over the 324 primes below `326` exceeds the default recursion depth.
set_option maxRecDepth 8000 in
/-- Away from `7, 11, 37, 113, 151, 227` and the split primes, a prime `q ≠ 19` below the
bound has `q ^ f > 105933`, where `f` is its order modulo `19`. -/
theorem lt_pow_orderOf_nineteen {q : ℕ} (hq : q.Prime) (h19 : q ≠ 19) (hle : q ≤ 105933)
    (hs : q ∉ ({7, 11, 37, 113, 151, 227} : Finset ℕ) ∪ nineteen_split_primes) :
    105933 < q ^ orderOf (q : ZMod 19) := by
  by_cases h1 : orderOf (q : ZMod 19) = 1
  · exact absurd (nineteen_split_primes_complete hq h1 hle)
      (fun h => hs (Finset.mem_union_right _ h))
  have hpos : 0 < orderOf (q : ZMod 19) :=
    orderOf_pos_iff.mpr <| isOfFinOrder_iff_isUnit.mpr <|
      (ZMod.isUnit_iff_coprime q 19).mpr <| (Nat.coprime_primes hq (by norm_num)).mpr h19
  have hf2 : 2 ≤ orderOf (q : ZMod 19) := by omega
  by_cases hq326 : 326 ≤ q
  · calc 105933 < q ^ 2 := by nlinarith
      _ ≤ q ^ orderOf (q : ZMod 19) := Nat.pow_le_pow_right hq.pos hf2
  · interval_cases q <;> first
      | exact absurd hq (by decide)
      | exact absurd h19 (by decide)
      | exact absurd ((orderOf_eq_iff (n := 1) (by norm_num)).mpr (by decide)) h1
      | rw [(orderOf_eq_iff (n := 3) (by norm_num)).mpr (by decide)]; decide
      | rw [(orderOf_eq_iff (n := 6) (by norm_num)).mpr (by decide)]; decide
      | rw [(orderOf_eq_iff (n := 9) (by norm_num)).mpr (by decide)]; decide
      | rw [(orderOf_eq_iff (n := 18) (by norm_num)).mpr (by decide)]; decide
      | exact absurd hs (by simp)

variable (K : Type u) [Field K] [NumberField K] [IsCyclotomicExtension {19} ℚ K]

/-- Away from `7, 11, 37, 113, 151, 227` and the split primes, a prime `q ≠ 19` below the
bound has a prime over it of sufficiently large norm. -/
theorem exists_primesOver_lt_nineteen {q : ℕ} (hq : q.Prime) (h19 : q ≠ 19)
    (hle : q ≤ 105933)
    (hs : q ∉ ({7, 11, 37, 113, 151, 227} : Finset ℕ) ∪ nineteen_split_primes) :
    ∃ P ∈ Ideal.primesOver (Ideal.span {(q : ℤ)}) (𝓞 K),
      105933 < q ^ P.inertiaDeg ℤ := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨P⟩ := (Ideal.span {(q : ℤ)}).nonempty_primesOver (S := 𝓞 K)
  refine ⟨P, P.prop, ?_⟩
  rw [inertiaDeg_eq_of_not_dvd (m := 19) q K P (by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h
    subst this
    exact h19 rfl)]
  exact lt_pow_orderOf_nineteen hq h19 hle hs

/-- The prime `19` is ramified and principal. -/
theorem exists_primesOver_isPrincipal_nineteen :
    ∃ P ∈ Ideal.primesOver (Ideal.span {(19 : ℤ)}) (𝓞 K), Submodule.IsPrincipal P := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have : (Ideal.span {(19 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).mpr (Nat.prime_iff_prime_int.mp (by norm_num))
  obtain ⟨P⟩ := (Ideal.span {(19 : ℤ)}).nonempty_primesOver (S := 𝓞 K)
  exact ⟨P, P.prop, (eq_span_zeta_sub_one_of_liesOver' 19 K (zeta_spec 19 ℚ K) P).symm ▸
    inferInstance⟩

/-- The ring of integers of the nineteenth cyclotomic field is a principal ideal domain. -/
theorem nineteen_pid : IsPrincipalIdealRing (𝓞 K) := by
  have : IsGalois ℚ K := isGalois {19} ℚ K
  refine isPrincipalIdealRing_of_isPrincipal_of_lt_or_isPrincipal_of_mem_primesOver_of_mem_Icc
    fun q hq hprime ↦ ?_
  rw [floor_minkowskiNormBound_nineteen K] at hq ⊢
  have hle : q ≤ 105933 := (Finset.mem_Icc.mp hq).2
  by_cases h19 : q = 19
  · subst h19
    exact (exists_primesOver_isPrincipal_nineteen K).imp fun P hP ↦ ⟨hP.1, .inr hP.2⟩
  by_cases hqc : q ∈ nineteen_exceptional
  · exact (nineteen_certificate K hqc).imp fun P hP ↦ ⟨hP.1, .inr hP.2⟩
  · have hs : q ∉ ({7, 11, 37, 113, 151, 227} : Finset ℕ) ∪ nineteen_split_primes := by
      simpa only [nineteen_exceptional, nineteen_nonsplit_primes] using hqc
    exact (exists_primesOver_lt_nineteen K hprime h19 hle hs).imp fun P hP ↦ ⟨hP.1, .inl hP.2⟩

end Aux.ch1

end Marcus
