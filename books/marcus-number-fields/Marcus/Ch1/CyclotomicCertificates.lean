import Marcus.Ch1.CyclotomicThirteen

/-!
# Principal-prime certificates for the Minkowski criterion in `ℤ[ζ_p]`

Mathlib's criterion `RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_lt_or_isPrincipal_
of_mem_primesOver_of_mem_Icc` reduces "the ring of integers of `ℚ(ζ_p)` is a PID" to a
statement about the rational primes `q` below the Minkowski bound: either every prime over `q`
has norm `q ^ f` above the bound (`f` the order of `q` mod `p`), or one prime over `q` is
principal. This module supplies the shared machinery for exhibiting such a principal prime;
the basic lemmas `minkowskiNormBound`, `mem_span_pair_sub_of_dvd_eval`, `minpoly_toInteger`
and `span_pair_eq_span_singleton_of_mem` come from `Marcus.Ch1.CyclotomicThirteen`.

A prime over `q` of inertia degree `f` is `P = (q, G(θ))` for a monic irreducible factor `G` of
degree `f` of `Φ_p` modulo `q`. A *certificate* that `P` is principal is polynomials `a, c, d`
in `ℤ[X]` with `q = a(θ) c(θ)` and `G(θ) = a(θ) d(θ)`, plus the information that `a(θ) ∈ P`.
The certificate is checked by `exists_primesOver_isPrincipal_of_factor`. It is produced by
`tools/cyclotomic_pid.py`, which finds the generator and writes the Lean source; the identities
are re-proved in Lean, so the tool itself need not be trusted.

Irreducibility of `G` modulo `q` is not checked by root-finding but by degree: an irreducible
factor of `Φ_p` modulo `q` has degree at least the order of `q` mod `p`
(`natDegree_le_of_irreducible_cyclotomic_factor`), because a root of `Φ_p` in a field of
`q ^ d` elements is an element of order `p`. So a monic factor of that exact degree is
irreducible (`irreducible_of_natDegree_eq_orderOf_cyclotomic_factor`).
-/

namespace Marcus

open NumberField Polynomial

namespace Aux.ch1

open InfinitePlace Nat Real cyclotomic IsCyclotomicExtension IsCyclotomicExtension.Rat
open RingOfIntegers NumberField.Ideal

universe u

variable {p : ℕ} [Fact p.Prime]

section IrreducibleFactor

variable {q : ℕ} [Fact q.Prime]

/-- An irreducible monic factor `G` of `Φ_p` over `ℤ/q` (`q ≠ p`) has degree at least the order
of `q` modulo `p`: a root of `Φ_p` in the field `ℤ/q[X]/(G)` of `q ^ (deg G)` elements is an
element of order `p`, so `p` divides `q ^ (deg G) - 1`. -/
theorem natDegree_le_of_irreducible_cyclotomic_factor (hq : q ≠ p)
    {G : (ZMod q)[X]} (hG : G.Monic) (hirr : Irreducible G)
    (hdvd : G ∣ cyclotomic p (ZMod q)) :
    orderOf (q : ZMod p) ≤ G.natDegree := by
  have h0 : G ≠ 0 := hG.ne_zero
  have hd : 0 < G.natDegree := by
    refine Nat.pos_of_ne_zero (fun h => hirr.not_isUnit ?_)
    refine Polynomial.isUnit_iff_degree_eq_zero.mpr ?_
    rw [Polynomial.degree_eq_natDegree h0, h]
    rfl
  have : Fact (Irreducible G) := ⟨hirr⟩
  have : Module.Finite (ZMod q) (AdjoinRoot G) := Polynomial.Monic.finite_adjoinRoot hG
  set x := AdjoinRoot.root G with hx
  have hΦ : aeval x (cyclotomic p (ZMod q)) = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact hdvd
  have hxp : x ^ p = 1 := by
    have h := congrArg (aeval x) (cyclotomic_prime_mul_X_sub_one (ZMod q) p)
    simp only [map_sub, map_mul, map_pow, aeval_X, aeval_one] at h
    rw [hΦ] at h
    simp only [zero_mul] at h
    exact sub_eq_zero.mp h.symm
  have hx1 : x ≠ 1 := by
    intro h
    have hd1 : G ∣ X - C (1 : ZMod q) :=
      AdjoinRoot.mk_eq_mk.mp (h : AdjoinRoot.mk G X = AdjoinRoot.mk G (C 1))
    have hG1 : G = X - C (1 : ZMod q) :=
      Polynomial.eq_of_monic_of_associated hG (monic_X_sub_C _)
        ((hirr.dvd_irreducible_iff_associated (irreducible_X_sub_C _)).mp hd1)
    have hp0 : (p : ZMod q) = 0 := by
      have h1 : X - C (1 : ZMod q) ∣ cyclotomic p (ZMod q) := hG1 ▸ hdvd
      have h1' : Polynomial.eval 1 (cyclotomic p (ZMod q)) = 0 :=
        Polynomial.IsRoot.def.mp (dvd_iff_isRoot.mp h1)
      rw [eval_one_cyclotomic_prime] at h1'
      exact h1'
    exact hq (((Nat.dvd_prime (Fact.out : p.Prime)).mp ((ZMod.natCast_eq_zero_iff p q).mp hp0)).resolve_left
      (Fact.out : q.Prime).ne_one)
  have hord : orderOf x = p := orderOf_eq_prime hxp hx1
  have : Finite (AdjoinRoot G) := Module.finite_of_finite (ZMod q) (M := AdjoinRoot G)
  have : Fintype (AdjoinRoot G) := Fintype.ofFinite _
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, zero_pow (Nat.Prime.ne_zero (Fact.out : p.Prime))] at hxp
    exact zero_ne_one hxp
  have hdvd' : p ∣ q ^ G.natDegree - 1 := by
    have h1 := orderOf_dvd_of_pow_eq_one
      (FiniteField.pow_card_sub_one_eq_one x (by simpa using hx0))
    rw [hord] at h1
    rw [Module.card_eq_pow_finrank (K := ZMod q) (V := AdjoinRoot G),
      PowerBasis.finrank (AdjoinRoot.powerBasis h0), AdjoinRoot.powerBasis_dim h0, ZMod.card] at h1
    exact h1
  have hq' : (q : ZMod p) ^ G.natDegree = 1 := by
    have h2 : q ^ G.natDegree ≡ 1 [MOD p] :=
      ((Nat.modEq_iff_dvd' (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Fact.out : q.Prime).ne_zero))).mpr
        hdvd').symm
    have h3 := (ZMod.natCast_eq_natCast_iff (q ^ G.natDegree) 1 p).mpr h2
    simpa only [Nat.cast_one, Nat.cast_pow] using h3
  exact Nat.le_of_dvd hd (orderOf_dvd_of_pow_eq_one hq')

/-- A monic factor `G` of `Φ_p` over `ℤ/q` (`q ≠ p`) whose degree is the order of `q` modulo `p`
is irreducible, because every irreducible factor of `Φ_p` has at least that degree. -/
theorem irreducible_of_natDegree_eq_orderOf_cyclotomic_factor (hq : q ≠ p)
    {G : (ZMod q)[X]} (hG : G.Monic) (hdvd : G ∣ cyclotomic p (ZMod q))
    (hdeg : G.natDegree = orderOf (q : ZMod p)) : Irreducible G := by
  have horder : 0 < orderOf (q : ZMod p) := orderOf_pos_iff.mpr (isOfFinOrder_iff_isUnit.mpr
    ((ZMod.isUnit_iff_coprime q p).mpr ((Nat.coprime_primes (Fact.out : q.Prime)
      (Fact.out : p.Prime)).mpr hq)))
  have hGnu : ¬IsUnit G := fun hu => by
    rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hG.ne_zero, hdeg] at hu
    exact horder.ne' (by simpa using hu)
  refine ⟨hGnu, fun A B hAB => ?_⟩
  by_contra h
  obtain ⟨h1, h2⟩ := not_or.mp h
  have hG0 : G ≠ 0 := hG.ne_zero
  have hA0 : A ≠ 0 := fun hA => by rw [hA, zero_mul] at hAB; exact hG0 hAB
  have hB0 : B ≠ 0 := fun hB => by rw [hB, mul_zero] at hAB; exact hG0 hAB
  obtain ⟨Q, hQ, hQA⟩ := WfDvdMonoid.exists_irreducible_factor h1 hA0
  have hQ0 : Q ≠ 0 := hQ.ne_zero
  have h1' : A.natDegree < G.natDegree := by
    rw [hAB, Polynomial.natDegree_mul hA0 hB0]
    have hB1 : 0 < B.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr
      (Polynomial.degree_pos_of_ne_zero_of_nonunit hB0 h2)
    omega
  have hdegQ : Q.natDegree < orderOf (q : ZMod p) :=
    hdeg ▸ lt_of_le_of_lt (Polynomial.natDegree_le_of_dvd hQA hA0) h1'
  have hQp : Q ∣ cyclotomic p (ZMod q) := (hQA.trans (hAB ▸ dvd_mul_right A B)).trans hdvd
  obtain ⟨Q', hQ'monic, hQ'irr, hQ'dvd, hQ'deg⟩ :
      ∃ Q' : (ZMod q)[X], Q'.Monic ∧ Irreducible Q' ∧ Q' ∣ cyclotomic p (ZMod q) ∧
        Q'.natDegree = Q.natDegree := by
    have hu : IsUnit (C (leadingCoeff Q)⁻¹) := by
      rw [Polynomial.isUnit_C]
      exact isUnit_iff_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ0))
    refine ⟨Q * C (leadingCoeff Q)⁻¹, Polynomial.monic_mul_leadingCoeff_inv hQ0,
      (associated_mul_unit_right Q _ hu).irreducible hQ, ?_, ?_⟩
    · exact (mul_dvd_mul_right hQp _).trans (associated_mul_unit_right _ _ hu).symm.dvd
    · rw [Polynomial.natDegree_mul hQ0 (by simp [Polynomial.leadingCoeff_ne_zero.mpr hQ0]),
        Polynomial.natDegree_C, add_zero]
  have hle := natDegree_le_of_irreducible_cyclotomic_factor hq hQ'monic hQ'irr hQ'dvd
  rw [hQ'deg] at hle
  omega

end IrreducibleFactor

/-- The cyclotomic relation in the power basis of the ring of integers. -/
theorem pow_sum_cyclotomic (K : Type u) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (θ : 𝓞 K) (hθ : θ = (zeta_spec p ℚ K).toInteger) :
    ∑ i ∈ Finset.range p, θ ^ i = 0 := by
  subst θ
  simpa [Finset.sum_range_succ] using
    (zeta_spec p ℚ K).toInteger_isPrimitiveRoot.geom_sum_eq_zero (Fact.out : p.Prime).one_lt

section Certificate

variable {q : ℕ} [Fact q.Prime]

/-- **Principal-prime certificate.** Let `θ` be the image of `ζ_p` in `𝓞 K`, let `q ≠ p` be a
rational prime, and let `G` be a monic factor of `Φ_p` over `ℤ` whose reduction modulo `q` is
irreducible — certified by `G * H + q * R = Φ_p` and by `deg G` being the order of `q` mod `p`.
If `a ∈ ℤ[X]` reduces to `0` modulo `(q, G)` and `a` divides both `q` and `G` in `ℤ[θ]`, then
some prime over `q` is principal: `P = (q, G(θ)) = (a(θ))`. -/
theorem exists_primesOver_isPrincipal_of_factor (hq : q ≠ p)
    (K : Type u) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (θ : 𝓞 K) (hθ : θ = (zeta_spec p ℚ K).toInteger)
    (G H R : ℤ[X]) (hG : G.Monic)
    (hGH : G * H + ((q : ℕ) : ℤ[X]) * R = ∑ i ∈ Finset.range p, X ^ i)
    (hdeg : G.natDegree = orderOf (q : ZMod p))
    (a c₁ c₂ c d : ℤ[X]) (ha : a = c₁ * ((q : ℕ) : ℤ[X]) + c₂ * G)
    (hc : aeval θ (a * c) = algebraMap ℤ (𝓞 K) q)
    (hd : aeval θ (a * d) = aeval θ G) :
    ∃ P ∈ Ideal.primesOver (Ideal.span {(q : ℤ)}) (𝓞 K), Submodule.IsPrincipal P := by
  have hq0 : ((q : ℕ) : ℤ[X]).map (Int.castRingHom (ZMod q)) = 0 := by simp
  have hmin : (minpoly ℤ θ).map (Int.castRingHom (ZMod q)) = cyclotomic p (ZMod q) := by
    rw [hθ, minpoly_toInteger (zeta_spec p ℚ K), map_cyclotomic_int]
  have hdiv : G.map (Int.castRingHom (ZMod q)) ∣ cyclotomic p (ZMod q) := by
    refine ⟨H.map (Int.castRingHom (ZMod q)), ?_⟩
    rw [← Polynomial.map_mul, eq_sub_of_add_eq hGH, ← map_cyclotomic_int,
      Polynomial.cyclotomic_prime ℤ p, Polynomial.map_sub, Polynomial.map_mul, hq0, zero_mul,
      sub_zero]
  have hirr : Irreducible (G.map (Int.castRingHom (ZMod q))) :=
    irreducible_of_natDegree_eq_orderOf_cyclotomic_factor hq (hG.map _)
      (hmin ▸ hdiv) ((hG.natDegree_map _).trans hdeg)
  have hQ : G.map (Int.castRingHom (ZMod q)) ∈ RingOfIntegers.monicFactorsMod θ q :=
    RingOfIntegers.mem_monicFactorsMod_iff.mpr ⟨hirr, hG.map _, hmin ▸ hdiv⟩
  have hindex : ¬ (q : ℕ) ∣ RingOfIntegers.exponent θ := by
    rw [hθ, RingOfIntegers.exponent_eq_one_iff.mpr
      (IsCyclotomicExtension.Rat.adjoin_singleton_eq_top (zeta_spec p ℚ K))]
    exact (Fact.out : q.Prime).not_dvd_one
  have hPmem := ((NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hindex).symm
    ⟨G.map (Int.castRingHom (ZMod q)), hQ⟩).prop
  rw [NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span] at hPmem
  have hPne : Ideal.span {(q : 𝓞 K), aeval θ G} ≠ ⊥ := by
    intro hbot
    have hpmem : (q : 𝓞 K) ∈ Ideal.span {(q : 𝓞 K), aeval θ G} :=
      Ideal.mem_span_pair.mpr ⟨1, 0, by simp⟩
    rw [hbot] at hpmem
    have hp0 : (q : 𝓞 K) = 0 := Ideal.mem_bot.mp hpmem
    exact (Fact.out : q.Prime).ne_zero (by exact_mod_cast hp0)
  have hPmax : (Ideal.span {(q : 𝓞 K), aeval θ G}).IsMaximal := hPmem.1.isMaximal hPne
  have hqcast : aeval θ ((q : ℕ) : ℤ[X]) = (q : 𝓞 K) := by simp
  have hmem : aeval θ a ∈ Ideal.span {(q : 𝓞 K), aeval θ G} := by
    refine Ideal.mem_span_pair.mpr ⟨aeval θ c₁, aeval θ c₂, ?_⟩
    rw [ha]
    simp only [map_add, map_mul, hqcast]
  refine ⟨_, hPmem, ⟨aeval θ a, ?_⟩⟩
  refine span_pair_eq_span_singleton_of_mem hPmax hmem ?_ ?_
  · exact Ideal.mem_span_singleton.mpr ⟨aeval θ c, by rw [← aeval_mul]; simpa using hc.symm⟩
  · exact Ideal.mem_span_singleton.mpr ⟨aeval θ d, by rw [← aeval_mul]; exact hd.symm⟩

end Certificate

end Aux.ch1

end Marcus
