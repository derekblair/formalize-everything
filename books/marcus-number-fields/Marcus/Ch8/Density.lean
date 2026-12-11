import TauCeti.NumberTheory.Chebotarev.Density.PrimesCongruent
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.IdealZetaSum
import TauCeti.NumberTheory.ArithmeticDirichletSeries.NaturalDensity
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Dirichlet density: Theorem 48 and Exercises 8.1–8.5 (Marcus, Chapter 8)

* `Marcus.T48`: for coprime `m, k` the primes `p ≡ k (mod m)` have Dirichlet density `1/φ(m)`
  (stated for the primes of `𝓞 ℚ`, whose norm is the rational prime they contain), and there are
  infinitely many rational primes `p ≡ k (mod m)`. `Marcus.T48.rat` restates the density with the
  sum running over the rational primes `p ≡ k (mod m)` themselves, in Marcus's normalization
  `∑ p^{-s} / log (1 / (s - 1))`.
* `Marcus.X51` and its parts: elementary properties of Dirichlet density, and the fact that a set
  of primes with a natural density has the same Dirichlet density (Exercise 8.4).

Dirichlet density is Mathlib's `NumberField.Set.HasDirichletDensity`; `Marcus.C8.D1` (in
`Marcus.Ch8.Defs`) identifies it with Marcus's `log (1 / (s - 1))` normalization.
-/

open Filter IsDedekindDomain NumberField
open scoped Topology NumberField

namespace Marcus

/-! ### Theorem 48 -/

/-- The absolute norm of a prime of `𝓞 ℚ` is the rational prime it contains. -/
private theorem absNorm_eq_primesEquiv (P : HeightOneSpectrum (𝓞 ℚ)) :
    Ideal.absNorm P.asIdeal = (Rat.HeightOneSpectrum.primesEquiv P : ℕ) :=
  Rat.HeightOneSpectrum.absNorm_asIdeal P

/-- **`T48`** — Marcus, Theorem 48 (p. 160).
For coprime `m > 0` and `k`, the primes `P` of `ℚ` (height-one primes of `𝓞 ℚ`) with
`‖P‖ ≡ k (mod m)` have Dirichlet density `1 / φ(m)`; in particular there are infinitely many
rational primes `p ≡ k (mod m)`. -/
theorem T48 {m k : ℕ} (hm : 0 < m) (hmk : Nat.Coprime m k) :
    NumberField.Set.HasDirichletDensity
        {P : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm P.asIdeal ≡ k [MOD m]}
        (1 / (Nat.totient m : ℝ)) ∧
      {p : ℕ | p.Prime ∧ p ≡ k [MOD m]}.Infinite := by
  have : NeZero m := ⟨hm.ne'⟩
  have hu : IsUnit (k : ZMod m) := (ZMod.isUnit_iff_coprime k m).2 hmk.symm
  have hd : NumberField.Set.HasDirichletDensity
      {P : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm P.asIdeal ≡ k [MOD m]}
      (1 / (Nat.totient m : ℝ)) :=
    NumberField.Chebotarev.hasDirichletDensity_primesCongruent m k hu
  refine ⟨hd, ?_⟩
  have htot : (1 / (Nat.totient m : ℝ)) ≠ 0 := by
    have : 0 < Nat.totient m := Nat.totient_pos.2 hm
    positivity
  refine Set.infinite_of_injOn_mapsTo (f := fun P : HeightOneSpectrum (𝓞 ℚ) ↦
    Ideal.absNorm P.asIdeal) ?_ ?_ (hd.infinite htot)
  · intro P _ Q _ h
    apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
    apply Subtype.ext
    simpa only [absNorm_eq_primesEquiv] using h
  · intro P hP
    refine ⟨?_, hP⟩
    simp only [absNorm_eq_primesEquiv]
    exact (Rat.HeightOneSpectrum.primesEquiv P).2

/-- The rational primes `p ≡ k (mod m)` correspond to the primes of `𝓞 ℚ` of norm `≡ k`. -/
private noncomputable def congrPrimesEquiv (m k : ℕ) :
    {P : HeightOneSpectrum (𝓞 ℚ) // Ideal.absNorm P.asIdeal ≡ k [MOD m]} ≃
      {p : ℕ // p.Prime ∧ p ≡ k [MOD m]} :=
  ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).subtypeEquiv
      (p := fun P ↦ Ideal.absNorm P.asIdeal ≡ k [MOD m])
      (q := fun q : Nat.Primes ↦ (q : ℕ) ≡ k [MOD m])
      (fun P ↦ by rw [absNorm_eq_primesEquiv])).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun p : ℕ ↦ p.Prime) (fun p ↦ p ≡ k [MOD m]))

private theorem congrPrimesEquiv_apply (m k : ℕ)
    (P : {P : HeightOneSpectrum (𝓞 ℚ) // Ideal.absNorm P.asIdeal ≡ k [MOD m]}) :
    ((congrPrimesEquiv m k P : {p : ℕ // p.Prime ∧ p ≡ k [MOD m]}) : ℕ) =
      Ideal.absNorm P.1.asIdeal :=
  (absNorm_eq_primesEquiv P.1).symm

/-- **`T48`** — Marcus, Theorem 48 (p. 160), over the rational primes.
For coprime `m > 0` and `k`, `(∑_{p ≡ k (mod m)} p^{-s}) / log (1 / (s - 1)) → 1 / φ(m)` as the
real variable `s` tends to `1` from above, the sum running over the rational primes
`p ≡ k (mod m)`. -/
theorem T48.rat {m k : ℕ} (hm : 0 < m) (hmk : Nat.Coprime m k) :
    Tendsto (fun s : ℝ ↦
        (∑' p : {p : ℕ // p.Prime ∧ p ≡ k [MOD m]}, ((p : ℕ) : ℝ) ^ (-s)) /
          Real.log (1 / (s - 1)))
      (𝓝[>] 1) (𝓝 (1 / (Nat.totient m : ℝ))) := by
  have h := (NumberField.Set.hasDirichletDensity_iff_tendsto_div_log_one_div_sub_one _ _).1
    (T48 hm hmk).1
  refine h.congr fun s ↦ ?_
  congr 1
  rw [NumberField.Set.primeIdealZetaSum_def]
  refine Eq.trans ?_ ((congrPrimesEquiv m k).tsum_eq fun p ↦ ((p : ℕ) : ℝ) ^ (-s))
  refine tsum_congr fun P ↦ ?_
  rw [congrPrimesEquiv_apply]

/-! ### Exercises 8.1–8.5 -/

section X51

variable {K : Type*} [Field K] [NumberField K] {S T : Set (HeightOneSpectrum (𝓞 K))} {δ ε : ℝ}

/-- **`X51`** — Marcus, Exercise 8.4 (p. 171).
If a set `S` of primes of `K` has natural density `δ` (TauCeti's `HasNaturalDensity`, see
`Marcus.C8.D1.natural`), then it has Dirichlet density `δ`. -/
theorem X51 (h : S.HasNaturalDensity δ) : S.HasDirichletDensity δ :=
  NumberField.Set.hasDirichletDensity_of_hasNaturalDensity h

/-- **`X51`** — Marcus, Exercises 8.1–8.5 (pp. 170–171), bounds and uniqueness.
A Dirichlet density, when it exists, is unique and lies in `[0, 1]`. -/
theorem X51.bounds (hS : S.HasDirichletDensity δ) :
    0 ≤ δ ∧ δ ≤ 1 ∧ ∀ ε, S.HasDirichletDensity ε → ε = δ :=
  ⟨hS.nonneg, hS.le_one, fun _ hε ↦ hε.unique hS⟩

/-- **`X51`** — Marcus, Exercises 8.1–8.5 (pp. 170–171), finite and cofinite sets.
A finite set of primes has Dirichlet density `0`, and the set of all primes has density `1`. -/
theorem X51.finite (hS : S.Finite) :
    S.HasDirichletDensity 0 ∧
      (Set.univ : Set (HeightOneSpectrum (𝓞 K))).HasDirichletDensity 1 :=
  ⟨NumberField.Set.hasDirichletDensity_of_finite hS, NumberField.Set.hasDirichletDensity_univ⟩

/-- **`X51`** — Marcus, Exercises 8.1–8.5 (pp. 170–171), monotonicity.
If `S ⊆ T` have Dirichlet densities `δ` and `ε`, then `δ ≤ ε`. -/
theorem X51.mono (hST : S ⊆ T) (hS : S.HasDirichletDensity δ) (hT : T.HasDirichletDensity ε) :
    δ ≤ ε :=
  hS.mono hST hT

/-- **`X51`** — Marcus, Exercises 8.1–8.5 (pp. 170–171), additivity.
For disjoint `S`, `T` with Dirichlet densities `δ`, `ε`, the union has density `δ + ε`, and the
complement of `S` has density `1 - δ`. -/
theorem X51.add (hS : S.HasDirichletDensity δ) (hT : T.HasDirichletDensity ε)
    (hST : Disjoint S T) :
    (S ∪ T).HasDirichletDensity (δ + ε) ∧ Sᶜ.HasDirichletDensity (1 - δ) :=
  ⟨hS.union hT hST, hS.compl⟩

/-- **`X51`** — Marcus, Exercises 8.1–8.5 (pp. 170–171), finite modifications.
Changing a set of primes in finitely many primes does not change its Dirichlet density. -/
theorem X51.finite_symmDiff (hST : (symmDiff S T).Finite) :
    S.HasDirichletDensity δ ↔ T.HasDirichletDensity δ :=
  NumberField.Set.hasDirichletDensity_iff_of_finite_symmDiff hST

/-- **`X51`** — Marcus, Exercises 8.1–8.5 (pp. 170–171), primes of degree one.
The primes `P` of `K` with residue degree `f(P|p) > 1` over the rational prime `p` below them
have Dirichlet density `0`; equivalently the primes of degree one have density `1`. -/
theorem X51.degree_one :
    NumberField.Set.HasDirichletDensity
        {P : HeightOneSpectrum (𝓞 K) | 1 < Ideal.inertiaDeg P.asIdeal ℤ} 0 ∧
      NumberField.Set.HasDirichletDensity
        {P : HeightOneSpectrum (𝓞 K) | Ideal.inertiaDeg P.asIdeal ℤ ≤ 1} 1 := by
  refine ⟨TauCeti.hasDirichletDensity_higherDegreePrimes, ?_⟩
  have h := TauCeti.hasDirichletDensity_compl_higherDegreePrimes (K := K)
  convert h using 2
  ext P
  simp [TauCeti.mem_higherDegreePrimes]

end X51

end Marcus
