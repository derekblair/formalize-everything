import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.Chebotarev.Density.Abelian
import TauCeti.NumberTheory.Chebotarev.Density.FixedField
import TauCeti.NumberTheory.Chebotarev.Density.ResidueDegree
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.NumberField.Frobenius.CycleType
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Chebotarev's density theorem (Marcus, Theorem 49, its Corollary, Exercises 8.6–8.11)

Primes of a number field `K` are the height-one primes of `𝓞 K`, `‖P‖ = Ideal.absNorm P`, and
densities are Dirichlet densities (`NumberField.Set.HasDirichletDensity`; see `Marcus.C8.D1` for
Marcus's normalization). The Frobenius congruence `σ x ≡ x ^ ‖P‖ (mod Q)` is written out
explicitly; `Marcus.C8.D2` identifies the TauCeti Artin symbol with Marcus's class `φ(P)`.

* `Marcus.T49`: abelian Chebotarev.
* `Marcus.T49.C`: Chebotarev for a conjugacy class `C` of a Galois group.
* `Marcus.X52`: the reduction of the Corollary to the cyclic case of Theorem 49 (Exercise 8.6).
* `Marcus.X53`: the density of rational primes with a given factorization pattern of a
  polynomial modulo `p` (Exercises 8.7–8.8).
* `Marcus.X54`: Kronecker's density of primes with a residue-degree-one factor in a
  non-normal extension (Exercises 8.9–8.11).
-/

open Filter IsDedekindDomain NumberField IntermediateField
open scoped Topology NumberField

namespace Marcus

universe u v

section Frobenius

variable {K : Type u} {L : Type v} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L]

omit [NumberField L] in
/-- The Frobenius congruence, unfolded (the same statement as `Marcus.C8.D2.isArithFrobAt_iff`,
repeated so that this file does not depend on `Marcus.Ch8.Defs`). -/
private theorem isArithFrobAt_iff (P : Ideal (𝓞 K)) [P.IsMaximal] (Q : Ideal (𝓞 L))
    [Q.LiesOver P] (σ : L ≃ₐ[K] L) :
    IsArithFrobAt (𝓞 K) σ Q ↔ ∀ x : 𝓞 L, σ • x - x ^ Ideal.absNorm P ∈ Q := by
  have hP : Q.under (𝓞 K) = P := (Ideal.LiesOver.over (P := Q) (p := P)).symm
  have hcard : Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) = Ideal.absNorm P := by
    rw [hP, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  unfold IsArithFrobAt AlgHom.IsArithFrobAt
  rw [hcard]
  rfl

variable [IsGalois K L]

/-- **`T49`** — Marcus, Theorem 49 (p. 163).
Let `L/K` be an abelian extension and `σ ∈ Gal(L/K)`. The primes `P` of `K` that are unramified
in `L` and whose Artin symbol is `σ` (that is, `σ x ≡ x ^ ‖P‖ (mod Q)` for every prime `Q` of `L`
above `P` and every integer `x` of `L`) have Dirichlet density `1 / |Gal(L/K)|`. -/
theorem T49 (hab : ∀ σ τ : L ≃ₐ[K] L, σ * τ = τ * σ) (σ : L ≃ₐ[K] L) :
    NumberField.Set.HasDirichletDensity
      {P : HeightOneSpectrum (𝓞 K) |
        (∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver P.asIdeal],
            Algebra.IsUnramifiedAt (𝓞 K) Q) ∧
          ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver P.asIdeal],
            ∀ x : 𝓞 L, σ • x - x ^ Ideal.absNorm P.asIdeal ∈ Q}
      (1 / (Nat.card (L ≃ₐ[K] L) : ℝ)) := by
  convert NumberField.Chebotarev.hasDirichletDensity_abelianFrobenius K L hab σ using 1
  ext P
  rw [Set.mem_ofPred_eq, NumberField.Chebotarev.mem_frobeniusPrimeSet_iff]
  constructor
  · rintro ⟨hur, hfrob⟩
    obtain ⟨Q, hQp, hQl⟩ := (inferInstance : Nonempty (P.asIdeal.primesOver (𝓞 L)))
    exact ⟨hur, artinSymbol_eq_mk_of_isArithFrobAt P.asIdeal hur Q σ
      ((isArithFrobAt_iff P.asIdeal Q σ).2 (hfrob Q))⟩
  · rintro ⟨hur, hart⟩
    refine ⟨hur, fun Q _ _ ↦ ?_⟩
    have hQ : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot P.ne_bot Q
    obtain ⟨τ, hτ⟩ := NumberField.exists_isArithFrobAt K Q hQ
    have h1 := artinSymbol_eq_mk_of_isArithFrobAt P.asIdeal hur Q τ hτ
    rw [hart, ConjClasses.mk_eq_mk_iff_isConj] at h1
    obtain ⟨c, hc⟩ := isConj_iff.1 h1
    have hστ : τ = σ := by rw [← hc, hab c σ, mul_inv_cancel_right]
    rw [← hστ]
    exact (isArithFrobAt_iff P.asIdeal Q τ).1 hτ

/-- Membership in a Frobenius fibre, with the Frobenius class written out as the set of
Frobenius elements of the primes above. -/
private theorem mem_frobeniusPrimeSet_iff_frobenius (C : ConjClasses (L ≃ₐ[K] L))
    (P : HeightOneSpectrum (𝓞 K)) :
    P ∈ NumberField.Chebotarev.frobeniusPrimeSet K L C ↔
      (∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver P.asIdeal],
          Algebra.IsUnramifiedAt (𝓞 K) Q) ∧
        ∀ σ : L ≃ₐ[K] L, σ ∈ C.carrier ↔
          ∃ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver P.asIdeal),
            ∀ x : 𝓞 L, σ • x - x ^ Ideal.absNorm P.asIdeal ∈ Q := by
  have key : ∀ (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver P.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q) (σ : L ≃ₐ[K] L),
      σ ∈ (artinSymbol P.asIdeal hur).carrier ↔
        ∃ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver P.asIdeal),
          ∀ x : 𝓞 L, σ • x - x ^ Ideal.absNorm P.asIdeal ∈ Q := by
    intro hur σ
    rw [ConjClasses.mem_carrier_iff_mk_eq]
    constructor
    · intro h
      obtain ⟨⟨Q, hQp, hQl⟩, hQ⟩ := exists_isArithFrobAt_of_artinSymbol_eq_mk P.asIdeal hur h.symm
      exact ⟨Q, hQp, hQl, (isArithFrobAt_iff P.asIdeal Q σ).1 hQ⟩
    · rintro ⟨Q, hQp, hQl, hQ⟩
      exact (artinSymbol_eq_mk_of_isArithFrobAt P.asIdeal hur Q σ
        ((isArithFrobAt_iff P.asIdeal Q σ).2 hQ)).symm
  rw [NumberField.Chebotarev.mem_frobeniusPrimeSet_iff]
  constructor
  · rintro ⟨hur, rfl⟩
    exact ⟨hur, key hur⟩
  · rintro ⟨hur, hC⟩
    refine ⟨hur, ?_⟩
    obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective C
    have hσ : σ ∈ (artinSymbol P.asIdeal hur).carrier :=
      (key hur σ).2 ((hC σ).1 ConjClasses.mem_carrier_mk)
    exact (ConjClasses.mem_carrier_iff_mk_eq.1 hσ).symm

/-- **`T49.C`** — Marcus, Corollary to Theorem 49 (p. 164).
Let `L/K` be a Galois extension with group `G` and `C ⊆ G` a conjugacy class. The primes `P` of
`K` unramified in `L` whose Frobenius class `φ(P)` (the set of `σ` with `σ x ≡ x ^ ‖P‖ (mod Q)`
for all integers `x` of `L`, for some prime `Q` of `L` above `P`) equals `C` have Dirichlet
density `|C| / |G|`. -/
theorem T49.C (C : ConjClasses (L ≃ₐ[K] L)) :
    NumberField.Set.HasDirichletDensity
      {P : HeightOneSpectrum (𝓞 K) |
        (∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver P.asIdeal],
            Algebra.IsUnramifiedAt (𝓞 K) Q) ∧
          ∀ σ : L ≃ₐ[K] L, σ ∈ C.carrier ↔
            ∃ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver P.asIdeal),
              ∀ x : 𝓞 L, σ • x - x ^ Ideal.absNorm P.asIdeal ∈ Q}
      ((Nat.card C.carrier : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ)) := by
  convert NumberField.Chebotarev.hasDirichletDensity_frobeniusPrimeSet K L C using 1
  ext P
  exact (mem_frobeniusPrimeSet_iff_frobenius C P).symm

/-- **`X52`** — Marcus, Exercise 8.6 (p. 171): the Corollary follows from the cyclic case.
Assume the density statement of Theorem 49 for every cyclic Galois extension `M/E` of number
fields (`h49`). Then for every Galois extension `L/K` and every conjugacy class `C` of
`Gal(L/K)`, the primes whose Frobenius class is `C` have density `|C| / |Gal(L/K)|`. The proof
applies `h49` to `L` over the fixed field of `⟨σ⟩`, `σ ∈ C`. -/
theorem X52
    (h49 : ∀ (E M : Type v) [Field E] [NumberField E] [Field M] [NumberField M] [Algebra E M]
      [IsGalois E M] [IsCyclic (M ≃ₐ[E] M)] (τ : M ≃ₐ[E] M),
      NumberField.Set.HasDirichletDensity
        (NumberField.Chebotarev.frobeniusPrimeSet E M (ConjClasses.mk τ))
        (1 / (Nat.card (M ≃ₐ[E] M) : ℝ)))
    (C : ConjClasses (L ≃ₐ[K] L)) :
    NumberField.Set.HasDirichletDensity (NumberField.Chebotarev.frobeniusPrimeSet K L C)
      ((Nat.card C.carrier : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ)) := by
  obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective C
  refine NumberField.Chebotarev.hasDirichletDensity_frobeniusPrimeSet_of_fixedField _ σ
    ConjClasses.mem_carrier_mk ?_
  have : IsCyclic (L ≃ₐ[fixedField (Subgroup.zpowers σ)] L) :=
    isCyclic_iff_exists_zpowers_eq_top.mpr ⟨_, AlgEquiv.zpowers_toFixedFieldAlgEquiv_eq_top σ⟩
  have h := h49 (fixedField (Subgroup.zpowers σ)) L σ.toFixedFieldAlgEquiv
  rwa [AlgEquiv.card_algEquiv_fixedField_zpowers σ] at h

omit [IsGalois K L] in
/-- **`X52`** — Marcus, Exercise 8.6 (p. 171): the hypothesis of `Marcus.X52` holds, being the
cyclic case of Theorem 49 (`Marcus.T49`). -/
theorem X52.cyclic (E M : Type v) [Field E] [NumberField E] [Field M] [NumberField M]
    [Algebra E M] [IsGalois E M] [IsCyclic (M ≃ₐ[E] M)] (τ : M ≃ₐ[E] M) :
    NumberField.Set.HasDirichletDensity
      (NumberField.Chebotarev.frobeniusPrimeSet E M (ConjClasses.mk τ))
      (1 / (Nat.card (M ≃ₐ[E] M) : ℝ)) :=
  NumberField.Chebotarev.hasDirichletDensity_abelianFrobenius E M IsCyclic.commGroup.mul_comm τ

end Frobenius

/-! ### Exercises 8.9–8.11 -/

section Kronecker

/-- Summing the sizes of the conjugacy classes that meet a conjugation-invariant set gives the
size of the set. -/
private theorem sum_card_carrier_filter {G : Type*} [Group G] [Fintype G]
    [Fintype (ConjClasses G)] (p : G → Prop) [DecidablePred p] (q : ConjClasses G → Prop)
    [DecidablePred q] (hq : ∀ C, q C ↔ ∃ σ ∈ C.carrier, p σ)
    (hp : ∀ g x, p x → p (g * x * g⁻¹)) :
    ∑ C ∈ Finset.univ.filter q, Nat.card C.carrier = Nat.card {σ : G // p σ} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.card_eq_sum_card_fiberwise (f := ConjClasses.mk) (t := Finset.univ.filter q)]
  · refine Finset.sum_congr rfl fun C hC ↦ ?_
    obtain ⟨σ₀, hσ₀C, hσ₀⟩ := (hq C).1 (Finset.mem_filter.1 hC).2
    have key : ∀ σ, ConjClasses.mk σ = C → p σ := by
      intro σ h
      rw [ConjClasses.mem_carrier_iff_mk_eq, ← h, ConjClasses.mk_eq_mk_iff_isConj] at hσ₀C
      obtain ⟨c, hc⟩ := isConj_iff.1 hσ₀C
      exact hc ▸ hp c σ₀ hσ₀
    rw [Nat.card_eq_card_toFinset]
    congr 1
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
      ConjClasses.mem_carrier_iff_mk_eq]
    exact ⟨fun h ↦ ⟨key _ h, h⟩, fun h ↦ h.2⟩
  · intro σ hσ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact (hq _).2 ⟨σ, ConjClasses.mem_carrier_mk, hσ⟩

variable {K : Type u} {L : Type v} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

/-- The union of the conjugates of `H`. -/
private theorem mem_iUnion_conj {G : Type*} [Group G] (H : Subgroup G) (x : G) :
    x ∈ ⋃ g : G, (fun h ↦ g * h * g⁻¹) '' (H : Set G) ↔ ∃ g : G, g⁻¹ * x * g ∈ H := by
  simp only [Set.mem_iUnion, Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨g, h, hh, rfl⟩
    exact ⟨g, by simpa [mul_assoc] using hh⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, _, hg, by simp [mul_assoc]⟩

/-- **`X54`** — Marcus, Exercises 8.9–8.11 (pp. 171–172).
Let `L/K` be Galois with group `G`, `H ≤ G` and `E = L^H` (so `[E : K] = [G : H]`; `E/K` need
not be normal). The primes `P` of `K` having a prime `𝔓` of `E` above them with residue degree
`f(𝔓|P) = 1` have Dirichlet density `|⋃_{g ∈ G} gHg⁻¹| / |G|`; this density is at least
`1 / [E : K]`, with equality if and only if `E/K` is normal. -/
theorem X54 (H : Subgroup (L ≃ₐ[K] L)) :
    NumberField.Set.HasDirichletDensity
        {P : HeightOneSpectrum (𝓞 K) | ∃ 𝔓 : HeightOneSpectrum (𝓞 (fixedField H)),
          𝔓.under (𝓞 K) = P ∧ 𝔓.asIdeal.inertiaDeg (𝓞 K) = 1}
        ((Nat.card (⋃ g : L ≃ₐ[K] L, (fun h ↦ g * h * g⁻¹) '' (H : Set (L ≃ₐ[K] L))) : ℝ) /
          (Nat.card (L ≃ₐ[K] L) : ℝ)) ∧
      1 / (Module.finrank K (fixedField H) : ℝ) ≤
        (Nat.card (⋃ g : L ≃ₐ[K] L, (fun h ↦ g * h * g⁻¹) '' (H : Set (L ≃ₐ[K] L))) : ℝ) /
          (Nat.card (L ≃ₐ[K] L) : ℝ) ∧
      ((Nat.card (⋃ g : L ≃ₐ[K] L, (fun h ↦ g * h * g⁻¹) '' (H : Set (L ≃ₐ[K] L))) : ℝ) /
          (Nat.card (L ≃ₐ[K] L) : ℝ) = 1 / (Module.finrank K (fixedField H) : ℝ) ↔
        Normal K (fixedField H)) := by
  classical
  set G := L ≃ₐ[K] L
  set U : Set G := ⋃ g : G, (fun h ↦ g * h * g⁻¹) '' (H : Set G) with hU
  have hUmem : ∀ x, x ∈ U ↔ ∃ g : G, g⁻¹ * x * g ∈ H := mem_iUnion_conj H
  have hHU : (H : Set G) ⊆ U := fun x hx ↦ (hUmem x).2 ⟨1, by simpa using hx⟩
  have hGpos : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
  -- `|G| = [E : K] * |H|`
  have hdeg : Module.finrank K (fixedField H) * Nat.card H = Nat.card G := by
    rw [← IntermediateField.finrank_fixedField_eq_card H, Module.finrank_mul_finrank,
      IsGalois.card_aut_eq_finrank]
  have hdegR : (1 : ℝ) / (Module.finrank K (fixedField H) : ℝ) =
      (Nat.card H : ℝ) / (Nat.card G : ℝ) := by
    have hfpos : (0 : ℝ) < Module.finrank K (fixedField H) := by
      exact_mod_cast Module.finrank_pos
    rw [div_eq_div_iff hfpos.ne' hGpos.ne', one_mul, ← hdeg]
    push_cast
    ring
  have hHcard : Nat.card H = Nat.card (H : Set G) := rfl
  refine ⟨?_, ?_, ?_⟩
  · -- the density, from the residue-degree Chebotarev theorem
    have h := NumberField.Chebotarev.hasDirichletDensity_setOf_exists_inertiaDeg_eq K L H 1
    convert h using 1
    rw [← Finset.sum_div]
    congr 1
    have hfilter : Finset.univ.filter (fun C : ConjClasses G ↦ ∃ σ ∈ C.carrier,
        H.relIndex (Subgroup.zpowers σ) = 1) =
        Finset.univ.filter (fun C : ConjClasses G ↦ ∃ σ ∈ C.carrier, σ ∈ U) := by
      refine Finset.filter_congr fun C _ ↦ ?_
      simp only [Subgroup.relIndex_eq_one, Subgroup.zpowers_le]
      constructor
      · rintro ⟨σ, hσC, hσH⟩
        exact ⟨σ, hσC, hHU hσH⟩
      · rintro ⟨σ, hσC, hσU⟩
        obtain ⟨g, hg⟩ := (hUmem σ).1 hσU
        refine ⟨g⁻¹ * σ * g, ?_, hg⟩
        rw [ConjClasses.mem_carrier_iff_mk_eq] at hσC ⊢
        rw [← hσC, ConjClasses.mk_eq_mk_iff_isConj]
        exact isConj_iff.2 ⟨g, by group⟩
    rw [hfilter]
    have hsum := sum_card_carrier_filter (G := G) (fun σ ↦ σ ∈ U)
      (fun C : ConjClasses G ↦ ∃ σ ∈ C.carrier, σ ∈ U) (fun _ ↦ Iff.rfl) fun g x hx ↦ by
        obtain ⟨k, hk⟩ := (hUmem x).1 hx
        exact (hUmem _).2 ⟨g * k, by simpa [mul_assoc] using hk⟩
    rw [← Nat.cast_sum, hsum]
  · rw [hdegR]
    gcongr
    exact Nat.card_mono (Set.toFinite U) hHU
  · rw [hdegR, div_left_inj' hGpos.ne', Nat.cast_inj, hHcard]
    constructor
    · intro hcard
      have hUH : U = (H : Set G) :=
        (Set.eq_of_subset_of_ncard_le hHU (by
          rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, hcard]) (Set.toFinite U)).symm
      have hnormal : H.Normal := by
        refine ⟨fun n hn g ↦ ?_⟩
        have : g * n * g⁻¹ ∈ U := (hUmem _).2 ⟨g, by simpa [mul_assoc] using hn⟩
        rw [hUH] at this
        exact this
      have : IsGalois K (fixedField H) := IsGalois.of_fixedField_normal_subgroup H
      infer_instance
    · intro hnorm
      have hgal : IsGalois K (fixedField H) := isGalois_iff.2 ⟨inferInstance, hnorm⟩
      have hN : H.Normal := by
        have := IsGalois.fixingSubgroup_normal_of_isGalois (K := K) (L := L) (fixedField H)
        rwa [IntermediateField.fixingSubgroup_fixedField] at this
      have hUH : U = (H : Set G) := by
        refine Set.Subset.antisymm (fun x hx ↦ ?_) hHU
        obtain ⟨g, hg⟩ := (hUmem x).1 hx
        have := hN.conj_mem _ hg g
        simpa [mul_assoc] using this
      rw [hUH]

end Kronecker

/-! ### Exercises 8.7–8.8 -/

section FactorizationPattern

open Polynomial

open scoped Classical in
/-- **`X53`** — Marcus, Exercises 8.7–8.8 (p. 171).
Let `f ∈ ℤ[X]` be monic with nonzero discriminant (for instance monic irreducible), and let `M`
be a Galois number field in which `f` splits (for instance its splitting field), with group
`G = Gal(M/ℚ)` permuting the roots of `f` in `M`. For each multiset `μ`, the rational primes
`p = ‖P‖` not dividing `disc f` for which the irreducible factors of `f` modulo `p` have degrees
`μ` have Dirichlet density `#{σ ∈ G | the cycle lengths of σ on the roots are μ} / |G|`, cycle
lengths being counted together with fixed points. -/
theorem X53 (f : ℤ[X]) (hf : f.Monic) (hd : f.discr ≠ 0) (M : Type*) [Field M]
    [NumberField M] [IsGalois ℚ M]
    [Fact (((f.map (Int.castRingHom ℚ)).map (algebraMap ℚ M)).Splits)]
    (μ : Multiset ℕ) :
    NumberField.Set.HasDirichletDensity
      {P : HeightOneSpectrum (𝓞 ℚ) | ¬ ((Ideal.absNorm P.asIdeal : ℕ) : ℤ) ∣ f.discr ∧
        ∃ hp : (Ideal.absNorm P.asIdeal).Prime,
          haveI := Fact.mk hp; f.factorDegrees (Ideal.absNorm P.asIdeal) = μ}
      ((Nat.card {σ : M ≃ₐ[ℚ] M // (Gal.galActionHom (f.map (Int.castRingHom ℚ)) M
          (Gal.restrict (f.map (Int.castRingHom ℚ)) M σ)).fullCycleType = μ} : ℝ) /
        (Nat.card (M ≃ₐ[ℚ] M) : ℝ)) := by
  set g := f.map (Int.castRingHom ℚ) with hg
  set q : (M ≃ₐ[ℚ] M) → Prop :=
    fun σ ↦ (Gal.galActionHom g M (Gal.restrict g M σ)).fullCycleType = μ with hq
  have hqconj : ∀ c x : M ≃ₐ[ℚ] M, q x → q (c * x * c⁻¹) := by
    intro c x hx
    simp only [hq, map_mul, map_inv, Equiv.Perm.fullCycleType_conj] at hx ⊢
    exact hx
  set T := Finset.univ.filter (fun C : ConjClasses (M ≃ₐ[ℚ] M) ↦ ∃ σ ∈ C.carrier, q σ) with hT
  set U := ⋃ C ∈ T, NumberField.Chebotarev.frobeniusPrimeSet ℚ M C with hU
  have hUd : U.HasDirichletDensity
      (∑ C ∈ T, (Nat.card C.carrier : ℝ) / (Nat.card (M ≃ₐ[ℚ] M) : ℝ)) :=
    NumberField.Set.hasDirichletDensity_biUnion_finset
      (fun C _ ↦ NumberField.Chebotarev.hasDirichletDensity_frobeniusPrimeSet ℚ M C)
      ((NumberField.Chebotarev.pairwise_disjoint_frobeniusPrimeSet (K := ℚ) (L := M)).set_pairwise
        _)
  rw [← Finset.sum_div, ← Nat.cast_sum,
    sum_card_carrier_filter q _ (fun _ ↦ Iff.rfl) hqconj] at hUd
  refine (NumberField.Set.hasDirichletDensity_iff_of_finite_symmDiff ?_).2 hUd
  -- the exceptional primes: those ramified in `M` and those dividing the discriminant
  have hinj : Function.Injective
      (fun P : HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm P.asIdeal) := by
    intro P P' h
    apply Rat.HeightOneSpectrum.primesEquiv.injective
    apply Subtype.ext
    have h' : Rat.HeightOneSpectrum.natGenerator P = Rat.HeightOneSpectrum.natGenerator P' := by
      simpa only [Rat.HeightOneSpectrum.absNorm_asIdeal] using h
    exact h'
  have hfin : ((NumberField.Chebotarev.ramifiedPrimes ℚ M : Set (HeightOneSpectrum (𝓞 ℚ))) ∪
      {P | ((Ideal.absNorm P.asIdeal : ℕ) : ℤ) ∣ f.discr}).Finite := by
    refine (Finset.finite_toSet _).union ?_
    have hdvd : {n : ℕ | (n : ℤ) ∣ f.discr}.Finite :=
      (Set.finite_le_nat f.discr.natAbs).subset fun n hn ↦
        Nat.le_of_dvd (Int.natAbs_pos.2 hd) (Int.natCast_dvd.1 hn)
    exact hdvd.preimage hinj.injOn
  refine hfin.subset fun P hP ↦ ?_
  by_contra hPex
  simp only [Set.mem_union, Finset.mem_coe, Set.mem_ofPred_eq, not_or] at hPex
  obtain ⟨hram, hdisc⟩ := hPex
  have hp : (Ideal.absNorm P.asIdeal).Prime := by
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
    exact Rat.HeightOneSpectrum.prime_natGenerator P
  have : Fact (Ideal.absNorm P.asIdeal).Prime := ⟨hp⟩
  obtain ⟨C, hC, -⟩ := NumberField.Chebotarev.existsUnique_mem_frobeniusPrimeSet hram
  obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective C
  obtain ⟨⟨Q, hQp, hQl⟩, hσQ⟩ :=
    NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hC
  have := hQp
  have := hQl
  have : Q.LiesOver (Ideal.span {((Ideal.absNorm P.asIdeal : ℕ) : ℤ)}) :=
    Rat.HeightOneSpectrum.liesOver_span_absNorm P Q
  have hσZ : IsArithFrobAt ℤ σ Q := (Ideal.isArithFrobAt_ringOfIntegers_rat_iff σ Q).1 hσQ
  have hsq : Squarefree (f.map (Int.castRingHom (ZMod (Ideal.absNorm P.asIdeal)))) :=
    ((hf.separable_map_zmod_iff_not_dvd_discr _).mpr hdisc).squarefree
  have hD := TauCeti.NumberField.fullCycleType_galActionHom_restrict_eq_factorDegrees hf hsq Q hσZ
  -- membership in the union of Frobenius fibres is decided by the class of `σ`
  have hUmem : P ∈ U ↔ q σ := by
    simp only [hU, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨C', hC'T, hPC'⟩
      have hCC' : C' = ConjClasses.mk σ := by
        by_contra hne
        exact Set.disjoint_left.1 (NumberField.Chebotarev.disjoint_frobeniusPrimeSet hne)
          hPC' hC
      subst hCC'
      obtain ⟨σ', hσ'C, hσ'⟩ := (Finset.mem_filter.1 hC'T).2
      rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hσ'C
      obtain ⟨c, hc⟩ := isConj_iff.1 hσ'C
      exact hc ▸ hqconj c σ' hσ'
    · intro hσ
      exact ⟨ConjClasses.mk σ, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        σ, ConjClasses.mem_carrier_mk, hσ⟩, hC⟩
  have hSmem : P ∈ {P : HeightOneSpectrum (𝓞 ℚ) | ¬ ((Ideal.absNorm P.asIdeal : ℕ) : ℤ) ∣ f.discr ∧
        ∃ hp : (Ideal.absNorm P.asIdeal).Prime,
          haveI := Fact.mk hp; f.factorDegrees (Ideal.absNorm P.asIdeal) = μ} ↔ q σ := by
    simp only [Set.mem_ofPred_eq, hq]
    rw [hD]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hdisc, hp, h⟩⟩
  rw [Set.mem_symmDiff, hUmem, hSmem] at hP
  tauto

/-- Only finitely many primes of `ℚ` have norm dividing a given nonzero integer. -/
private theorem finite_absNorm_dvd {D : ℤ} (hD : D ≠ 0) :
    {P : HeightOneSpectrum (𝓞 ℚ) | ((Ideal.absNorm P.asIdeal : ℕ) : ℤ) ∣ D}.Finite := by
  have hinj : Function.Injective
      (fun P : HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm P.asIdeal) := by
    intro P P' h
    apply Rat.HeightOneSpectrum.primesEquiv.injective
    apply Subtype.ext
    have h' : Rat.HeightOneSpectrum.natGenerator P = Rat.HeightOneSpectrum.natGenerator P' := by
      simpa only [Rat.HeightOneSpectrum.absNorm_asIdeal] using h
    exact h'
  have hdvd : {n : ℕ | (n : ℤ) ∣ D}.Finite :=
    (Set.finite_le_nat D.natAbs).subset fun n hn ↦
      Nat.le_of_dvd (Int.natAbs_pos.2 hD) (Int.natCast_dvd.1 hn)
  exact hdvd.preimage hinj.injOn

open scoped Classical in
/-- **`X53`** — Marcus, Exercises 8.7–8.8 (p. 171), over all rational primes.
The density of `Marcus.X53` also holds for the set of all rational primes `p = ‖P‖` for which the
irreducible factors of `f` modulo `p` have degrees `μ`: the finitely many `p ∣ disc f` do not
change it. -/
theorem X53.all (f : ℤ[X]) (hf : f.Monic) (hd : f.discr ≠ 0) (M : Type*) [Field M]
    [NumberField M] [IsGalois ℚ M]
    [Fact (((f.map (Int.castRingHom ℚ)).map (algebraMap ℚ M)).Splits)]
    (μ : Multiset ℕ) :
    NumberField.Set.HasDirichletDensity
      {P : HeightOneSpectrum (𝓞 ℚ) | ∃ hp : (Ideal.absNorm P.asIdeal).Prime,
          haveI := Fact.mk hp; f.factorDegrees (Ideal.absNorm P.asIdeal) = μ}
      ((Nat.card {σ : M ≃ₐ[ℚ] M // (Gal.galActionHom (f.map (Int.castRingHom ℚ)) M
          (Gal.restrict (f.map (Int.castRingHom ℚ)) M σ)).fullCycleType = μ} : ℝ) /
        (Nat.card (M ≃ₐ[ℚ] M) : ℝ)) := by
  refine (NumberField.Set.hasDirichletDensity_iff_of_finite_symmDiff ?_).2 (X53 f hf hd M μ)
  refine (finite_absNorm_dvd hd).subset fun P hP ↦ ?_
  simp only [Set.mem_symmDiff, Set.mem_ofPred_eq] at hP ⊢
  by_contra hdvd
  rcases hP with ⟨hE, hn⟩ | ⟨⟨-, hE⟩, hn⟩
  · exact hn ⟨hdvd, hE⟩
  · exact hn hE

end FactorizationPattern

end Marcus
