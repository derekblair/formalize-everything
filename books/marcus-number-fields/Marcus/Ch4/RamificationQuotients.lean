import Mathlib
import TauCeti.NumberTheory.NumberField.LocalGlobal.RamificationGroup
import TauCeti.NumberTheory.LocalField.UnitFiltration.RamificationGroup
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Marcus, Chapter 4 — the quotients of the ramification filtration

For a nonzero prime `Q` of `𝓞 L` in an extension of number fields `L/K`, the ramification groups
`V_m = V_m(Q|P)` (`C4.D5`, TauCeti's `Ideal.ramificationGroup`) give quotients `V_m / V_{m+1}`.
Marcus embeds `V_0 / V_1` in `(𝓞 L / Q)ˣ` and `V_m / V_{m+1}` (`m ≥ 1`) in `(𝓞 L / Q, +)`
(`C4.D6`), and deduces the structure of the inertia group (`X31`).

TauCeti proves both embeddings for a local field (`TauCeti.tameCharacterGraded_injective`,
`TauCeti.ramificationGroupGradedToResidueField_injective`). They are transported here to the
global groups along `decompositionHom v w`, the action of the decomposition group of `Q` on the
completion `L_w`, which matches the global and local ramification groups index by index
(`IsDedekindDomain.HeightOneSpectrum.mem_ramificationGroup_iff_decompositionHom_mem`), and along
TauCeti's residue-field identification `𝓞 L / Q ≃ 𝓀[L_w]`
(`IsDedekindDomain.HeightOneSpectrum.residueFieldEquivAdicCompletion`).
-/

open NumberField IsDedekindDomain ValuativeRel
open scoped AdicCompletionExtension Pointwise

namespace Marcus.Aux.ch4_ramquot

section General

variable {G : Type*} [Group G] {B : Type*} [CommRing B] [MulSemiringAction G B]

/-- `V_{m+1}` is normal in `V_m`: elements of `V_m` fix `Q`, so conjugating by them preserves the
congruences modulo `Q ^ (m + 2)`. -/
instance normal_ramificationGroup_succ_subgroupOf (Q : Ideal B) (m : ℕ) :
    ((Q.ramificationGroup G (m + 1)).subgroupOf (Q.ramificationGroup G m)).Normal where
  conj_mem τ hτ σ := by
    rw [Subgroup.mem_subgroupOf, Ideal.mem_ramificationGroup_iff] at hτ ⊢
    intro x
    have hσQ : (σ : G) • Q = Q :=
      MulAction.mem_stabilizer_iff.mp (Ideal.ramificationGroup_le_stabilizer Q m σ.2)
    have h2 : (σ : G) • ((τ : G) • ((σ : G)⁻¹ • x) - (σ : G)⁻¹ • x) ∈
        (σ : G) • Q ^ (m + 1 + 1) :=
      Ideal.smul_mem_pointwise_smul _ _ _ (hτ ((σ : G)⁻¹ • x))
    rw [smul_pow', hσQ, smul_sub, smul_inv_smul] at h2
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul] using h2

end General

/-- The kernel of `g ∘ mk` for an injective `g` on a quotient is the subgroup quotiented out. -/
theorem ker_comp_mk_of_injective {H T : Type*} [Group H] [Group T] (N : Subgroup H) [N.Normal]
    (g : H ⧸ N →* T) (hg : Function.Injective g) : (g.comp (QuotientGroup.mk' N)).ker = N := by
  rw [MonoidHom.ker_comp_of_injective _ _ hg, QuotientGroup.ker_mk']

/-- A homomorphism with kernel `N` descends to an injective homomorphism on `H ⧸ N`. -/
theorem exists_injective_of_ker_eq {H T : Type*} [Group H] [Group T] (N : Subgroup H) [N.Normal]
    (ψ : H →* T) (h : ψ.ker = N) :
    ∃ f : H ⧸ N →* T, Function.Injective f ∧ ∀ x : H, f x = ψ x := by
  subst h
  exact ⟨QuotientGroup.kerLift ψ, QuotientGroup.kerLift_injective ψ, fun _ ↦ rfl⟩

section Transport

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]

/-- The global ramification group `V_m` of `w` mapped into the local ramification group of
`L_w/K_v` of index `i = m` by `decompositionHom v w`. -/
noncomputable def toLocal (m : ℕ) (i : ℤ) (hi : i = m) :
    w.asIdeal.ramificationGroup (L ≃ₐ[K] L) m →*
      TauCeti.IsLocalRing.ramificationGroup
        (w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L) 𝒪[w.adicCompletion L] i :=
  ((HeightOneSpectrum.decompositionHom v w).comp
      (Subgroup.inclusion (w.asIdeal.ramificationGroup_le_stabilizer m))).codRestrict _
    fun σ ↦ by
      subst hi
      rw [← TauCeti.LocalFieldsRamification.lowerRamificationGroup_def]
      exact (HeightOneSpectrum.mem_ramificationGroup_iff_decompositionHom_mem v m _).1 σ.2

/-- An element of `V_m` lies in `V_n` exactly when its local image lies in the local `n`-th
ramification group. -/
theorem mem_toLocal_iff (m : ℕ) (i : ℤ) (hi : i = m) (σ : w.asIdeal.ramificationGroup (L ≃ₐ[K] L) m)
    (n : ℕ) (j : ℤ) (hj : j = n) :
    (toLocal v w m i hi σ : w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L) ∈
        TauCeti.IsLocalRing.ramificationGroup
          (w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L)
          𝒪[w.adicCompletion L] j ↔
      (σ : L ≃ₐ[K] L) ∈ w.asIdeal.ramificationGroup (L ≃ₐ[K] L) n := by
  subst hj
  rw [← TauCeti.LocalFieldsRamification.lowerRamificationGroup_def]
  exact (HeightOneSpectrum.mem_ramificationGroup_iff_decompositionHom_mem v n
    (Subgroup.inclusion (w.asIdeal.ramificationGroup_le_stabilizer m) σ)).symm

/-- A local homomorphism with kernel the next local ramification group pulls back to a global
homomorphism with kernel `V_{m+1}`. -/
theorem ker_comp_toLocal (m : ℕ) (i : ℤ) (hi : i = m) {T : Type*} [Group T]
    (g : TauCeti.IsLocalRing.ramificationGroup
        (w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L)
        𝒪[w.adicCompletion L] i →* T)
    (hg : g.ker = (TauCeti.IsLocalRing.ramificationGroup
        (w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L)
        𝒪[w.adicCompletion L] (i + 1)).subgroupOf
          (TauCeti.IsLocalRing.ramificationGroup
            (w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L)
            𝒪[w.adicCompletion L] i)) :
    (g.comp (toLocal v w m i hi)).ker =
      (w.asIdeal.ramificationGroup (L ≃ₐ[K] L) (m + 1)).subgroupOf
        (w.asIdeal.ramificationGroup (L ≃ₐ[K] L) m) := by
  ext σ
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker, hg, Subgroup.mem_subgroupOf,
    Subgroup.mem_subgroupOf, mem_toLocal_iff v w m i hi σ (m + 1) (i + 1) (by rw [hi]; push_cast; rfl)]

end Transport

/-- The data attached to a maximal ideal `Q` of `𝓞 L`: the places `v = Q ∩ 𝓞 K` and `w = Q`. -/
theorem exists_places {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (Q : Ideal (𝓞 L)) [Q.IsMaximal] :
    ∃ (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)),
      w.asIdeal = Q ∧ w.asIdeal.LiesOver v.asIdeal := by
  have hQ : Q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField ‹_› (RingOfIntegers.not_isField L)
  have hP : Q.under (𝓞 K) ≠ ⊥ := fun h ↦ hQ (Ideal.eq_bot_of_under_eq_bot h)
  exact ⟨⟨Q.under (𝓞 K), inferInstance, hP⟩, ⟨Q, inferInstance, hQ⟩, rfl, ⟨rfl⟩⟩

end Marcus.Aux.ch4_ramquot

namespace Marcus

open Marcus.Aux.ch4_ramquot

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- **`C4.D6`** (tame quotient) — Marcus, Definition [4.D6], Exercises 4.21–4.25 (pp. 84–85).
For a nonzero prime `Q` of `𝓞 L`, there is an injective homomorphism
`V_0 / V_1 → (𝓞 L / Q)ˣ`. -/
theorem C4.D6.tame (Q : Ideal (𝓞 L)) [Q.IsMaximal] :
    ∃ f : Q.ramificationGroup (L ≃ₐ[K] L) 0 ⧸
        (Q.ramificationGroup (L ≃ₐ[K] L) 1).subgroupOf (Q.ramificationGroup (L ≃ₐ[K] L) 0) →*
          (𝓞 L ⧸ Q)ˣ,
      Function.Injective f := by
  obtain ⟨v, w, rfl, _⟩ := exists_places (K := K) Q
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[w.adicCompletion L]
  let e := w.residueFieldEquivAdicCompletion (K := L)
  let G' := w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L
  have hg : (TauCeti.tameCharacter (G := G') hϖ).ker =
      (TauCeti.IsLocalRing.ramificationGroup G' 𝒪[w.adicCompletion L] ((0 : ℤ) + 1)).subgroupOf
        (TauCeti.IsLocalRing.ramificationGroup G' 𝒪[w.adicCompletion L] 0) := by
    have h : TauCeti.tameCharacter
        (G := w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L) hϖ =
        (TauCeti.tameCharacterGraded hϖ).comp (QuotientGroup.mk' _) :=
      MonoidHom.ext fun σ ↦ (TauCeti.tameCharacterGraded_mk hϖ σ).symm
    rw [h]
    exact ker_comp_mk_of_injective _ _ (TauCeti.tameCharacterGraded_injective hϖ)
  have hker := ker_comp_toLocal v w 0 0 rfl _ hg
  let ψ := (Units.mapEquiv e.symm.toMulEquiv).toMonoidHom.comp
    ((TauCeti.tameCharacter hϖ).comp (toLocal v w 0 0 rfl))
  obtain ⟨f, hf, -⟩ := exists_injective_of_ker_eq
      ((w.asIdeal.ramificationGroup (L ≃ₐ[K] L) (0 + 1)).subgroupOf
        (w.asIdeal.ramificationGroup (L ≃ₐ[K] L) 0)) ψ (by
    rw [MonoidHom.ker_comp_of_injective _ _ (MulEquiv.injective _)]
    exact hker)
  exact ⟨f, hf⟩

/-- **`C4.D6`** (wild quotients) — Marcus, Definition [4.D6], Exercises 4.21–4.25 (pp. 84–85).
For a nonzero prime `Q` of `𝓞 L` and `m ≥ 1`, there is an injective homomorphism
`V_m / V_{m+1} → (𝓞 L / Q, +)`. -/
theorem C4.D6.wild (Q : Ideal (𝓞 L)) [Q.IsMaximal] (m : ℕ) (hm : 1 ≤ m) :
    ∃ f : Additive (Q.ramificationGroup (L ≃ₐ[K] L) m ⧸
        (Q.ramificationGroup (L ≃ₐ[K] L) (m + 1)).subgroupOf
          (Q.ramificationGroup (L ≃ₐ[K] L) m)) →+ 𝓞 L ⧸ Q,
      Function.Injective f := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨v, w, rfl, _⟩ := exists_places (K := K) Q
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[w.adicCompletion L]
  let e := w.residueFieldEquivAdicCompletion (K := L)
  let G' := w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L
  let g := (AddMonoidHom.toMultiplicativeRight
    (TauCeti.ramificationGroupGradedToResidueField (w.adicCompletion L) G' n ϖ hϖ)).comp
      (QuotientGroup.mk' _)
  have hg : g.ker =
      (TauCeti.IsLocalRing.ramificationGroup G' 𝒪[w.adicCompletion L] ((n : ℤ) + 1 + 1)).subgroupOf
        (TauCeti.IsLocalRing.ramificationGroup G' 𝒪[w.adicCompletion L] ((n : ℤ) + 1)) :=
    ker_comp_mk_of_injective _ _
    (TauCeti.ramificationGroupGradedToResidueField_injective (G := G') n ϖ hϖ)
  have hker := ker_comp_toLocal v w (n + 1) ((n : ℤ) + 1) (by push_cast; rfl) g hg
  let ψ := (AddMonoidHom.toMultiplicative e.symm.toRingHom.toAddMonoidHom).comp
    (g.comp (toLocal v w (n + 1) ((n : ℤ) + 1) (by push_cast; rfl)))
  obtain ⟨f, hf, -⟩ := exists_injective_of_ker_eq
      ((w.asIdeal.ramificationGroup (L ≃ₐ[K] L) (n + 1 + 1)).subgroupOf
        (w.asIdeal.ramificationGroup (L ≃ₐ[K] L) (n + 1))) ψ (by
    rw [MonoidHom.ker_comp_of_injective _ _ e.symm.injective]
    exact hker)
  exact ⟨MonoidHom.toAdditiveLeft f, hf⟩

/-- **`X31`** (wild quotients) — Marcus, Exercises 4.23–4.25 (pp. 84–85).
Let `Q` be a nonzero prime of `𝓞 L` over the rational prime `p`. For `m ≥ 1`, the quotient
`V_m / V_{m+1}` is an elementary abelian `p`-group: it is commutative and every element has
order dividing `p`. -/
theorem X31.wild (Q : Ideal (𝓞 L)) [Q.IsMaximal] (p : ℕ) (hpQ : (p : 𝓞 L) ∈ Q) (m : ℕ)
    (hm : 1 ≤ m) :
    (∀ a b : Q.ramificationGroup (L ≃ₐ[K] L) m ⧸
        (Q.ramificationGroup (L ≃ₐ[K] L) (m + 1)).subgroupOf (Q.ramificationGroup (L ≃ₐ[K] L) m),
        a * b = b * a) ∧
      (∀ a : Q.ramificationGroup (L ≃ₐ[K] L) m ⧸
        (Q.ramificationGroup (L ≃ₐ[K] L) (m + 1)).subgroupOf (Q.ramificationGroup (L ≃ₐ[K] L) m),
        a ^ p = 1) ∧
      IsPGroup p (Q.ramificationGroup (L ≃ₐ[K] L) m ⧸
        (Q.ramificationGroup (L ≃ₐ[K] L) (m + 1)).subgroupOf (Q.ramificationGroup (L ≃ₐ[K] L) m))
      := by
  obtain ⟨f, hf⟩ := C4.D6.wild (K := K) Q m hm
  have hp0 : (p : 𝓞 L ⧸ Q) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk Q), Ideal.Quotient.eq_zero_iff_mem]
    exact hpQ
  have hpow : ∀ a : Q.ramificationGroup (L ≃ₐ[K] L) m ⧸
      (Q.ramificationGroup (L ≃ₐ[K] L) (m + 1)).subgroupOf (Q.ramificationGroup (L ≃ₐ[K] L) m),
      a ^ p = 1 := fun a ↦
    Additive.ofMul.injective (hf (by
      rw [ofMul_pow, map_nsmul, nsmul_eq_mul, hp0, zero_mul, ofMul_one, map_zero]))
  refine ⟨fun a b ↦ Additive.ofMul.injective (hf ?_), hpow, fun a ↦ ⟨1, by rw [pow_one, hpow]⟩⟩
  rw [ofMul_mul, ofMul_mul, map_add, map_add, add_comm]

/-- **`X31`** (structure of the inertia group) — Marcus, Exercises 4.23–4.25 (pp. 84–85).
Let `L/K` be Galois and `Q` a nonzero prime of `𝓞 L` over the rational prime `p`, with inertia
group `E = V_0` (`C4.D5`). Then `V_1` is a `p`-group, `E / V_1` is cyclic of order prime to `p`,
and `V_1` is the unique Sylow `p`-subgroup of `E`. -/
theorem X31.inertia [IsGalois K L] (Q : Ideal (𝓞 L)) [Q.IsMaximal] (p : ℕ) [hp : Fact p.Prime]
    (hpQ : (p : 𝓞 L) ∈ Q) :
    IsPGroup p (Q.ramificationGroup (L ≃ₐ[K] L) 1) ∧
      IsCyclic (Q.ramificationGroup (L ≃ₐ[K] L) 0 ⧸
        (Q.ramificationGroup (L ≃ₐ[K] L) 1).subgroupOf (Q.ramificationGroup (L ≃ₐ[K] L) 0)) ∧
      ¬ p ∣ Nat.card (Q.ramificationGroup (L ≃ₐ[K] L) 0 ⧸
        (Q.ramificationGroup (L ≃ₐ[K] L) 1).subgroupOf (Q.ramificationGroup (L ≃ₐ[K] L) 0)) ∧
      ∀ P : Sylow p (Q.ramificationGroup (L ≃ₐ[K] L) 0),
        (P : Subgroup (Q.ramificationGroup (L ≃ₐ[K] L) 0)) =
          (Q.ramificationGroup (L ≃ₐ[K] L) 1).subgroupOf (Q.ramificationGroup (L ≃ₐ[K] L) 0) := by
  have hp0 : (p : 𝓞 L ⧸ Q) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk Q), Ideal.Quotient.eq_zero_iff_mem]
    exact hpQ
  have hchar : CharP (𝓞 L ⧸ Q) p := (CharP.charP_iff_prime_eq_zero hp.out).2 hp0
  -- `V_1` is a `p`-group: it has as many elements as the local wild inertia group.
  have hV1 : IsPGroup p (Q.ramificationGroup (L ≃ₐ[K] L) 1) := by
    obtain ⟨v, w, rfl, _⟩ := exists_places (K := K) Q
    let e := w.residueFieldEquivAdicCompletion (K := L)
    have : CharP 𝓀[w.adicCompletion L] p := charP_of_injective_ringHom (f := e.toRingHom) e.injective p
    have hloc := TauCeti.isPGroup_ramificationGroup (L := w.adicCompletion L)
      (G := w.adicCompletion L ≃ₐ[v.adicCompletion K] w.adicCompletion L) p (i := 1) one_pos
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hloc
    refine IsPGroup.of_card (n := k) ?_
    rw [HeightOneSpectrum.card_ramificationGroup_eq_card_lowerRamificationGroup v w 1,
      TauCeti.LocalFieldsRamification.lowerRamificationGroup_def, Nat.cast_one, hk]
  -- `E / V_1` embeds in the units of the finite field `𝓞 L / Q`.
  obtain ⟨f, hf⟩ := C4.D6.tame (K := K) Q
  have hcyc := isCyclic_of_injective f hf
  have hdvd := Subgroup.card_dvd_of_injective f hf
  have hcoprime : ¬ p ∣ Nat.card (Q.ramificationGroup (L ≃ₐ[K] L) 0 ⧸
      (Q.ramificationGroup (L ≃ₐ[K] L) 1).subgroupOf (Q.ramificationGroup (L ≃ₐ[K] L) 0)) := by
    intro h
    let := Ideal.Quotient.field Q
    let : Fintype (𝓞 L ⧸ Q) := Fintype.ofFinite _
    obtain ⟨n, -, hn⟩ := FiniteField.card (𝓞 L ⧸ Q) p
    have hcard : Nat.card (𝓞 L ⧸ Q)ˣ = p ^ (n : ℕ) - 1 := by
      rw [Nat.card_units, Nat.card_eq_fintype_card, hn]
    have h1 : p ∣ p ^ (n : ℕ) - 1 := hcard ▸ h.trans hdvd
    have h2 : p ∣ p ^ (n : ℕ) := dvd_pow_self p n.ne_zero
    have h3 : 1 ≤ p ^ (n : ℕ) := Nat.one_le_pow _ _ hp.out.pos
    have : p ∣ 1 := by
      have := Nat.dvd_sub h2 h1
      rwa [Nat.sub_sub_self h3] at this
    exact hp.out.one_lt.ne' (Nat.dvd_one.1 this)
  refine ⟨hV1, hcyc, hcoprime, fun P ↦ ?_⟩
  -- `V_1` is a normal `p`-subgroup of `E` of index prime to `p`, hence its unique Sylow subgroup.
  have hN : IsPGroup p ((Q.ramificationGroup (L ≃ₐ[K] L) 1).subgroupOf
      (Q.ramificationGroup (L ≃ₐ[K] L) 0)) :=
    hV1.of_equiv (Subgroup.subgroupOfEquivOfLe
      (Ideal.ramificationGroup_antitone _ Q zero_le_one)).symm
  let S := hN.toSylow (by rwa [Subgroup.index])
  have : (S : Subgroup (Q.ramificationGroup (L ≃ₐ[K] L) 0)).Normal := by
    rw [IsPGroup.toSylow_coe]
    infer_instance
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Q.ramificationGroup (L ≃ₐ[K] L) 0) S P
  rw [← hg, Sylow.smul_eq_of_normal, IsPGroup.toSylow_coe]

end Marcus
