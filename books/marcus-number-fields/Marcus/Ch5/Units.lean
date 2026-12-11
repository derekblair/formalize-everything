import Mathlib
import Marcus.Ch5.Defs

/-!
# Marcus, Chapter 5 — the unit group (`C5.L3`, `C5.L4`, `T38`)

`Log` (node `C5.D6`) restricted to `U = (𝓞 K)ˣ` is a homomorphism into the hyperplane `H` whose
kernel is the finite cyclic group `W_K` of roots of unity (`C5.L3`); its image is a full lattice of
rank `r + s - 1` in `H` (`C5.L4`); and Dirichlet's unit theorem `U ≅ W_K × ℤ^{r+s-1}` (`T38`).
The lattice structure is transported from Mathlib's `NumberField.Units.unitLattice`, which drops
one coordinate `w₀` of `Log`.
-/

open NumberField NumberField.InfinitePlace Module
open NumberField.Units NumberField.Units.dirichletUnitTheorem

namespace Marcus

variable (K : Type*) [Field K] [NumberField K]

namespace Aux.ch5

/-- `Log` restricted to the units of `𝓞 K`. -/
noncomputable abbrev logUnits : Additive (𝓞 K)ˣ →+ (InfinitePlace K → ℝ) :=
  (C5.D6.Log K).comp (MonoidHom.toAdditive (unitsToK K))

theorem logUnits_apply (u : (𝓞 K)ˣ) (w : InfinitePlace K) :
    logUnits K (Additive.ofMul u) w = (w.mult : ℝ) * Real.log (w ((u : 𝓞 K) : K)) := rfl

/-- Forgetting the coordinate at `w₀`: `ℝ^{places} → logSpace K`. -/
noncomputable def restrictLM : (InfinitePlace K → ℝ) →ₗ[ℝ] logSpace K :=
  LinearMap.funLeft ℝ ℝ Subtype.val

theorem restrict_logUnits (u : (𝓞 K)ˣ) :
    restrictLM K (logUnits K (Additive.ofMul u)) = logEmbedding K (Additive.ofMul u) := by
  ext w
  rfl

theorem logUnits_eq_zero_iff (u : (𝓞 K)ˣ) :
    logUnits K (Additive.ofMul u) = 0 ↔ u ∈ torsion K := by
  constructor
  · intro h
    rw [← logEmbedding_eq_zero_iff, ← restrict_logUnits, h, map_zero]
  · intro h
    rw [mem_torsion] at h
    ext w
    simp [logUnits_apply, h w]

omit [NumberField K] in
theorem mem_torsion_iff_pow (u : (𝓞 K)ˣ) : u ∈ torsion K ↔ ∃ n : ℕ, 0 < n ∧ u ^ n = 1 := by
  rw [torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]

/-- `Log` of Mathlib's fundamental system of units. -/
noncomputable def logFund : Fin (rank K) → (InfinitePlace K → ℝ) :=
  fun i => logUnits K (Additive.ofMul (fundSystem K i))

theorem linearIndependent_logFund : LinearIndependent ℝ (logFund K) := by
  classical
  apply LinearIndependent.of_comp (restrictLM K)
  have h : restrictLM K ∘ logFund K =
      fun i => ((basisUnitLattice K i : unitLattice K) : logSpace K) := by
    funext i
    simp only [Function.comp_apply, logFund, restrict_logUnits, logEmbedding_fundSystem]
  rw [h]
  have := ((basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)).linearIndependent
  convert this using 1
  funext i
  simp [Module.Basis.ofZLatticeBasis_apply]

theorem logUnits_eq_sum (u : (𝓞 K)ˣ) :
    ∃ m : Fin (rank K) → ℤ, logUnits K (Additive.ofMul u) = ∑ i, m i • logFund K i := by
  obtain ⟨⟨ζ, m⟩, hx, -⟩ := exist_unique_eq_mul_prod K u
  refine ⟨m, ?_⟩
  dsimp only at hx
  rw [hx, ofMul_mul, map_add, (logUnits_eq_zero_iff K ζ).mpr ζ.2, zero_add, ofMul_prod,
    map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ofMul_zpow, map_zsmul]
  rfl

theorem range_logUnits_eq_span :
    (logUnits K).range.toIntSubmodule = Submodule.span ℤ (Set.range (logFund K)) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨m, hm⟩ := logUnits_eq_sum K (Additive.toMul x)
    rw [ofMul_toMul] at hm
    change logUnits K x ∈ _
    rw [hm]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨Additive.ofMul (fundSystem K i), rfl⟩

theorem rank_eq : rank K = nrRealPlaces K + nrComplexPlaces K - 1 := by
  rw [rank, card_eq_nrRealPlaces_add_nrComplexPlaces]

theorem isLattice_range :
    C5.D3.IsLattice (logUnits K).range.toIntSubmodule (nrRealPlaces K + nrComplexPlaces K - 1) := by
  rw [← rank_eq]
  exact ⟨logFund K, linearIndependent_logFund K, range_logUnits_eq_span K⟩

theorem span_range_logUnits :
    Submodule.span ℝ ((logUnits K).range : Set (InfinitePlace K → ℝ)) = C5.D6.H K := by
  have hsub : ((logUnits K).range : Set (InfinitePlace K → ℝ)) ⊆ C5.D6.H K := by
    rintro _ ⟨x, rfl⟩
    exact (C5.D6 K).2.2.2.1 (Additive.toMul x)
  have h1 : Submodule.span ℝ (Set.range (logFund K)) ≤
      Submodule.span ℝ ((logUnits K).range : Set (InfinitePlace K → ℝ)) := by
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨Additive.ofMul (fundSystem K i), rfl⟩
  have h2 : Submodule.span ℝ ((logUnits K).range : Set (InfinitePlace K → ℝ)) ≤ C5.D6.H K :=
    Submodule.span_le.mpr hsub
  have h3 : Submodule.span ℝ (Set.range (logFund K)) = C5.D6.H K := by
    apply Submodule.eq_of_le_of_finrank_eq (h1.trans h2)
    rw [finrank_span_eq_card (linearIndependent_logFund K), Fintype.card_fin, rank_eq,
      (C5.D6 K).2.2.2.2]
  exact le_antisymm h2 (h3 ▸ h1)

end Aux.ch5

/-- **`C5.L3`** — Marcus, Chapter 5, Lemma 3 (p. 100).
`Log : U → ℝ^{r+s}` is a homomorphism with values in `H`; its image is a lattice of dimension at
most `r + s - 1`; and `Log u = 0` iff `u` is a root of unity, the roots of unity in `U` forming the
finite cyclic group `W_K = torsion K`. -/
theorem C5.L3 :
    (∀ u v : (𝓞 K)ˣ, C5.D6.Log K (Additive.ofMul (Aux.ch5.unitsToK K (u * v))) =
      C5.D6.Log K (Additive.ofMul (Aux.ch5.unitsToK K u)) +
        C5.D6.Log K (Additive.ofMul (Aux.ch5.unitsToK K v))) ∧
    (∀ u : (𝓞 K)ˣ, C5.D6.Log K (Additive.ofMul (Aux.ch5.unitsToK K u)) ∈ C5.D6.H K) ∧
    (∃ m ≤ nrRealPlaces K + nrComplexPlaces K - 1, C5.D3.IsLattice
      ((C5.D6.Log K).comp (MonoidHom.toAdditive (Aux.ch5.unitsToK K))).range.toIntSubmodule m) ∧
    (∀ u : (𝓞 K)ˣ, C5.D6.Log K (Additive.ofMul (Aux.ch5.unitsToK K u)) = 0 ↔
      ∃ n : ℕ, 0 < n ∧ u ^ n = 1) ∧
    (∀ u : (𝓞 K)ˣ, u ∈ torsion K ↔ ∃ n : ℕ, 0 < n ∧ u ^ n = 1) ∧
    Finite (torsion K) ∧ IsCyclic (torsion K) := by
  refine ⟨fun u v => ?_, (C5.D6 K).2.2.2.1, ⟨_, le_rfl, Aux.ch5.isLattice_range K⟩,
    fun u => ?_, Aux.ch5.mem_torsion_iff_pow K, inferInstance, inferInstance⟩
  · rw [map_mul, ofMul_mul, map_add]
  · rw [← Aux.ch5.mem_torsion_iff_pow]
    exact Aux.ch5.logUnits_eq_zero_iff K u

/-- **`C5.L4`** — Marcus, Chapter 5, Lemma 4 (p. 101).
No proper subspace of `H` contains `Log(U)`: the real span of `Log(U)` is `H`, and `Log(U)` is a
lattice of the full dimension `r + s - 1 = dim H`. -/
theorem C5.L4 :
    (∀ W : Submodule ℝ (InfinitePlace K → ℝ), W ≤ C5.D6.H K →
      (∀ u : (𝓞 K)ˣ, C5.D6.Log K (Additive.ofMul (Aux.ch5.unitsToK K u)) ∈ W) →
        W = C5.D6.H K) ∧
    Submodule.span ℝ (((C5.D6.Log K).comp (MonoidHom.toAdditive (Aux.ch5.unitsToK K))).range :
      Set (InfinitePlace K → ℝ)) = C5.D6.H K ∧
    C5.D3.IsLattice
      ((C5.D6.Log K).comp (MonoidHom.toAdditive (Aux.ch5.unitsToK K))).range.toIntSubmodule
      (nrRealPlaces K + nrComplexPlaces K - 1) := by
  refine ⟨fun W hW hU => le_antisymm hW ?_, Aux.ch5.span_range_logUnits K,
    Aux.ch5.isLattice_range K⟩
  rw [← Aux.ch5.span_range_logUnits K, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  exact hU (Additive.toMul x)

namespace Aux.ch5

theorem exists_unique_repr_of_rank_eq (n : ℕ) (h : rank K = n) :
    ∃ u : Fin n → (𝓞 K)ˣ, ∀ x : (𝓞 K)ˣ, ∃! p : torsion K × (Fin n → ℤ),
      x = p.1 * ∏ i, u i ^ p.2 i := by
  subst h
  exact ⟨fundSystem K, exist_unique_eq_mul_prod K⟩

end Aux.ch5

/-- **`T38`** — Marcus, Theorem 38 (Dirichlet's unit theorem), p. 100.
`U ≅ W_K × ℤ^{r+s-1}`; explicitly, there are units `u₁, …, u_{r+s-1}` such that every unit is
uniquely `ζ u₁^{m₁} ⋯ u_{r+s-1}^{m_{r+s-1}}` with `ζ ∈ W_K` and `mᵢ ∈ ℤ`. -/
theorem T38 :
    Nonempty ((𝓞 K)ˣ ≃* torsion K ×
      Multiplicative (Fin (nrRealPlaces K + nrComplexPlaces K - 1) → ℤ)) ∧
    ∃ u : Fin (nrRealPlaces K + nrComplexPlaces K - 1) → (𝓞 K)ˣ, ∀ x : (𝓞 K)ˣ,
      ∃! p : torsion K × (Fin (nrRealPlaces K + nrComplexPlaces K - 1) → ℤ),
        x = p.1 * ∏ i, u i ^ p.2 i := by
  obtain ⟨u, hu⟩ := Aux.ch5.exists_unique_repr_of_rank_eq K _ (Aux.ch5.rank_eq K)
  refine ⟨?_, u, hu⟩
  let φ : torsion K × Multiplicative (Fin (nrRealPlaces K + nrComplexPlaces K - 1) → ℤ) →*
      (𝓞 K)ˣ :=
    { toFun := fun p => (p.1 : (𝓞 K)ˣ) * ∏ i, u i ^ (Multiplicative.toAdd p.2) i
      map_one' := by simp
      map_mul' := fun p q => by
        simp only [Prod.fst_mul, Subgroup.coe_mul, Prod.snd_mul, toAdd_mul, Pi.add_apply,
          zpow_add, Finset.prod_mul_distrib]
        exact mul_mul_mul_comm _ _ _ _ }
  have hφ : Function.Bijective φ := by
    constructor
    · intro p q hpq
      have := (hu (φ p)).unique (y₁ := (p.1, Multiplicative.toAdd p.2))
        (y₂ := (q.1, Multiplicative.toAdd q.2)) rfl hpq
      simp only [Prod.mk.injEq] at this
      exact Prod.ext this.1 this.2
    · intro x
      obtain ⟨⟨ζ, m⟩, hx, -⟩ := hu x
      exact ⟨(ζ, Multiplicative.ofAdd m), hx.symm⟩
  exact ⟨(MulEquiv.ofBijective φ hφ).symm⟩

end Marcus
