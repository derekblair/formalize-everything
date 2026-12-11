import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.IdealZetaSum
import TauCeti.NumberTheory.ArithmeticDirichletSeries.NaturalDensity
import TauCeti.NumberTheory.NumberField.ArtinSymbol

/-!
# Densities of sets of primes and the Frobenius class (Marcus, Definitions [8.D1], [8.D2])

Following the global conventions, a "prime of `K`" is a height-one prime of `𝓞 K`
(`IsDedekindDomain.HeightOneSpectrum (𝓞 K)`) and `‖P‖` is `Ideal.absNorm P.asIdeal`.

* `Marcus.C8.D1`: Mathlib's `NumberField.Set.HasDirichletDensity`, which is normalized by the
  sum over *all* primes, is equivalent to Marcus's normalization by `log (1 / (s - 1))`.
* `Marcus.C8.D1.natural`: TauCeti's `NumberField.Set.HasNaturalDensity` is the limit of the
  proportion of primes of norm at most `x` lying in `S`.
* `Marcus.C8.D2`: for a prime `P` of `K` unramified in a Galois extension `L/K`, the
  conjugacy class `NumberField.artinSymbol P` (TauCeti) consists exactly of the Frobenius
  automorphisms `φ(Q|P)` of the primes `Q` of `L` above `P`, i.e. of the automorphisms with
  `σ x ≡ x ^ ‖P‖ (mod Q)` for all integers `x` of `L`; `Marcus.C8.D2.existsUnique` says that
  `φ(Q|P)` is well defined.
-/

open Filter IsDedekindDomain NumberField
open scoped Topology NumberField

namespace Marcus

section Density

variable {K : Type*} [Field K] [NumberField K]

/-- **`C8.D1`** — Marcus, Definition [8.D1] (pp. 159–162), Dirichlet density.
A set `S` of primes of `K` has Dirichlet density `δ` (Mathlib's `HasDirichletDensity`) iff
`(∑_{P ∈ S} ‖P‖^{-s}) / log (1 / (s - 1)) → δ` as the real variable `s` tends to `1` from above. -/
theorem C8.D1 (S : Set (HeightOneSpectrum (𝓞 K))) (δ : ℝ) :
    S.HasDirichletDensity δ ↔
      Tendsto (fun s : ℝ ↦
          (∑' P : S, (Ideal.absNorm P.1.asIdeal : ℝ) ^ (-s)) / Real.log (1 / (s - 1)))
        (𝓝[>] 1) (𝓝 δ) :=
  NumberField.Set.hasDirichletDensity_iff_tendsto_div_log_one_div_sub_one S δ

private theorem primeCount_eq_ncard (S : Set (HeightOneSpectrum (𝓞 K))) (x : ℝ) :
    TauCeti.primeCount K S x =
      (({P ∈ S | (Ideal.absNorm P.asIdeal : ℝ) ≤ x} :
        Set (HeightOneSpectrum (𝓞 K))).ncard : ℝ) := by
  classical
  rw [TauCeti.primeCount_eq_card, ← Set.ncard_coe_finset]
  congr 2
  ext P
  simp [and_comm]

/-- **`C8.D1`** — Marcus, Definition [8.D1] (pp. 159–162), natural density.
A set `S` of primes of `K` has natural density `δ` (TauCeti's `HasNaturalDensity`) iff the
number of primes of `S` of norm at most `x`, divided by the number of all primes of norm at most
`x`, tends to `δ` as `x → ∞`. -/
theorem C8.D1.natural (S : Set (HeightOneSpectrum (𝓞 K))) (δ : ℝ) :
    S.HasNaturalDensity δ ↔
      Tendsto (fun x : ℝ ↦
          (({P ∈ S | (Ideal.absNorm P.asIdeal : ℝ) ≤ x} :
              Set (HeightOneSpectrum (𝓞 K))).ncard : ℝ) /
            (({P | (Ideal.absNorm P.asIdeal : ℝ) ≤ x} :
              Set (HeightOneSpectrum (𝓞 K))).ncard : ℝ))
        atTop (𝓝 δ) := by
  rw [NumberField.Set.hasNaturalDensity_def]
  have h : ∀ x : ℝ, TauCeti.primeCount K Set.univ x =
      (({P | (Ideal.absNorm P.asIdeal : ℝ) ≤ x} : Set (HeightOneSpectrum (𝓞 K))).ncard : ℝ) := by
    intro x
    rw [primeCount_eq_ncard]
    simp
  simp only [primeCount_eq_ncard S, h]

end Density

section Frobenius

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

omit [NumberField L] [IsGalois K L] in
/-- **`C8.D2`** — Marcus, Definition [8.D2] (p. 162), the Frobenius congruence.
For a prime `Q` of `L` over the maximal ideal `P` of `𝓞 K`, Mathlib's `IsArithFrobAt (𝓞 K) σ Q`
says exactly that `σ x ≡ x ^ ‖P‖ (mod Q)` for every integer `x` of `L`. -/
theorem C8.D2.isArithFrobAt_iff (P : Ideal (𝓞 K)) [P.IsMaximal] (Q : Ideal (𝓞 L))
    [Q.LiesOver P] (σ : L ≃ₐ[K] L) :
    IsArithFrobAt (𝓞 K) σ Q ↔ ∀ x : 𝓞 L, σ • x - x ^ Ideal.absNorm P ∈ Q := by
  have hP : Q.under (𝓞 K) = P := (Ideal.LiesOver.over (P := Q) (p := P)).symm
  have hcard : Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) = Ideal.absNorm P := by
    rw [hP, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  unfold IsArithFrobAt AlgHom.IsArithFrobAt
  rw [hcard]
  rfl

/-- **`C8.D2`** — Marcus, Definition [8.D2] (p. 162), well-definedness of `φ(Q|P)`.
For a nonzero prime `Q` of `L` unramified over `K`, exactly one `σ ∈ Gal(L/K)` satisfies
`σ x ≡ x ^ ‖P‖ (mod Q)` for all integers `x` of `L`, where `P` is the prime of `K` under `Q`. -/
theorem C8.D2.existsUnique (P : Ideal (𝓞 K)) [P.IsMaximal] (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Q.LiesOver P] [Algebra.IsUnramifiedAt (𝓞 K) Q] :
    ∃! σ : L ≃ₐ[K] L, ∀ x : 𝓞 L, σ • x - x ^ Ideal.absNorm P ∈ Q := by
  have hP0 : P ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField ‹_› (RingOfIntegers.not_isField K)
  have hQ : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hP0 Q
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K Q hQ
  refine ⟨σ, (C8.D2.isArithFrobAt_iff P Q σ).1 hσ, fun τ hτ ↦ ?_⟩
  exact NumberField.isArithFrobAt_eq_of_isUnramifiedAt ((C8.D2.isArithFrobAt_iff P Q τ).2 hτ) hσ

/-- **`C8.D2`** — Marcus, Definition [8.D2] (p. 162).
For a maximal ideal `P` of `𝓞 K` unramified in the Galois extension `L/K`, the conjugacy class
`artinSymbol P` (TauCeti) is Marcus's `φ(P)`: its members are exactly the automorphisms `σ` with
`σ x ≡ x ^ ‖P‖ (mod Q)` for all integers `x` of `L`, for some prime `Q` of `L` above `P`. -/
theorem C8.D2 (P : Ideal (𝓞 K)) [P.IsMaximal]
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver P], Algebra.IsUnramifiedAt (𝓞 K) Q)
    (σ : L ≃ₐ[K] L) :
    σ ∈ (artinSymbol P hur).carrier ↔
      ∃ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver P),
        ∀ x : 𝓞 L, σ • x - x ^ Ideal.absNorm P ∈ Q := by
  rw [ConjClasses.mem_carrier_iff_mk_eq]
  constructor
  · intro h
    obtain ⟨⟨Q, hQp, hQl⟩, hQ⟩ := exists_isArithFrobAt_of_artinSymbol_eq_mk P hur h.symm
    exact ⟨Q, hQp, hQl, (C8.D2.isArithFrobAt_iff P Q σ).1 hQ⟩
  · rintro ⟨Q, hQp, hQl, hQ⟩
    exact (artinSymbol_eq_mk_of_isArithFrobAt P hur Q σ
      ((C8.D2.isArithFrobAt_iff P Q σ).2 hQ)).symm

end Frobenius

end Marcus
