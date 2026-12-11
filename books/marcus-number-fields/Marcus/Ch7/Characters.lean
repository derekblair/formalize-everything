import Mathlib
import TauCeti.NumberTheory.LSeries.BoundaryConvergence.DirichletEulerProduct

/-!
# Marcus, Chapter 7: characters of finite abelian groups, conductors, `L(1, χ) ≠ 0`

* `Marcus.C7.L3`: `|Ĝ| = |G|`, the orthogonality relation `∑_χ χ(g) = |G| δ_{g,1}`, and the number
  of characters trivial on a subgroup `H` is `[G : H]`.
* `Marcus.C7.L4`: a character defined mod `m₁` and mod `m₂` is defined mod `gcd (m₁, m₂)`; hence
  the conductor is the least modulus and divides every modulus of definition.
* `Marcus.T44.C1`: for a nontrivial Dirichlet character the series `∑ χ(n)/n` converges to
  `L(1, χ) ≠ 0`.
-/

open Filter
open scoped Topology

namespace Marcus

/-- **`C7.L3`** — Marcus, Chapter 7, Lemma 3 (p. 135).
For a finite abelian group `G` with character group `Ĝ = G →* ℂˣ`: `|Ĝ| = |G|`;
`∑_{χ ∈ Ĝ} χ(g)` is `|G|` for `g = 1` and `0` for `g ≠ 1`; and for a subgroup `H` the number of
characters trivial on `H` is the index `[G : H]`. -/
theorem C7.L3 {G : Type*} [CommGroup G] [Finite G] :
    Nat.card (G →* ℂˣ) = Nat.card G ∧
    ∑ᶠ χ : G →* ℂˣ, (χ 1 : ℂ) = Nat.card G ∧
    (∀ g : G, g ≠ 1 → ∑ᶠ χ : G →* ℂˣ, (χ g : ℂ) = 0) ∧
    ∀ H : Subgroup G, Nat.card {χ : G →* ℂˣ // ∀ h ∈ H, χ h = 1} = H.index := by
  classical
  have : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have hcard := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ
  have : Fintype (G →* ℂˣ) := Fintype.ofFinite _
  refine ⟨hcard, ?_, fun g hg ↦ ?_, fun H ↦ ?_⟩
  · rw [finsum_eq_sum_of_fintype]
    simp only [map_one, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
    rw [← Nat.card_eq_fintype_card, hcard]
  · rw [finsum_eq_sum_of_fintype]
    · obtain ⟨ψ, hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ hg
      have hsum : ∑ χ : G →* ℂˣ, (χ g : ℂ) = (ψ g : ℂ) * ∑ χ : G →* ℂˣ, (χ g : ℂ) := by
        rw [Finset.mul_sum]
        refine (Fintype.sum_equiv (Equiv.mulLeft ψ) _ _ fun χ ↦ ?_).symm
        simp
      have hne : (ψ g : ℂ) - 1 ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ hψ (Units.ext (by rw [h, Units.val_one]))
      have h0 : ((ψ g : ℂ) - 1) * ∑ χ : G →* ℂˣ, (χ g : ℂ) = 0 := by
        rw [sub_mul, one_mul, ← hsum, sub_self]
      exact (mul_eq_zero.mp h0).resolve_left hne
  · have hmem : ∀ χ : G →* ℂˣ,
        χ ∈ (MonoidHom.domRestrictHom H ℂˣ).ker ↔ ∀ h ∈ H, χ h = 1 := by
      intro χ
      simp only [MonoidHom.mem_ker, MonoidHom.ext_iff, MonoidHom.domRestrictHom_apply,
        MonoidHom.domRestrict_apply, MonoidHom.one_apply, Subtype.forall]
    rw [Subgroup.index, ← CommGroup.card_domRestrictHom_ker ℂ H]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun χ ↦ (hmem χ).symm)

/-- **`C7.L4`** — Marcus, Chapter 7, Lemma 4 (p. 135).
If a Dirichlet character mod `m` is defined mod `m₁` and mod `m₂`, it is defined mod
`gcd (m₁, m₂)`. Consequently its conductor `f_χ` is a modulus of definition, divides every
modulus of definition, and divides `m`. -/
theorem C7.L4 {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) :
    (∀ m₁ m₂ : ℕ, χ.FactorsThrough m₁ → χ.FactorsThrough m₂ →
      χ.FactorsThrough (Nat.gcd m₁ m₂)) ∧
    χ.FactorsThrough χ.conductor ∧ (∀ d : ℕ, χ.FactorsThrough d → χ.conductor ∣ d) ∧
    χ.conductor ∣ m := by
  have hmin : ∀ d : ℕ, χ.FactorsThrough d → χ.conductor ∣ d := fun d hd ↦
    DirichletCharacter.conductor_dvd_of_mem_conductorSet χ hd
  refine ⟨fun m₁ m₂ h₁ h₂ ↦ ?_, χ.factorsThrough_conductor, hmin, χ.conductor_dvd_level⟩
  exact χ.factorsThrough_conductor.mono χ (Nat.dvd_gcd (hmin m₁ h₁) (hmin m₂ h₂))
    ((Nat.gcd_dvd_left m₁ m₂).trans h₁.1)

/-- **`T44.C1`** — Marcus, Corollary 1 to Theorem 44 (p. 139).
For a nontrivial Dirichlet character `χ`, the series `∑_{n ≥ 1} χ(n)/n` converges (as the limit of
its partial sums) to `L(1, χ)`, and `L(1, χ) ≠ 0`. -/
theorem T44.C1 {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.Icc 1 K, χ n / (n : ℂ)) atTop
        (𝓝 (DirichletCharacter.LFunction χ 1)) ∧
      DirichletCharacter.LFunction χ 1 ≠ 0 :=
  ⟨DirichletCharacter.tendsto_sum_Icc_div_LFunction_one χ hχ,
    DirichletCharacter.LFunction_apply_one_ne_zero hχ⟩

end Marcus
