import Marcus.Hard.AbelianZeta.ZetaFactor
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.NumberTheory.RamificationInertia.DoubleCoset.Invariant.Basic
import TauCeti.NumberTheory.RamificationInertia.HilbertTheory.IntermediateRing

/-!
# Marcus, Theorem 44 for every subfield of a cyclotomic field

Let `K` be a subfield of `L = ℚ(ω_n)`; it is abelian over `ℚ`. Through the cyclotomic character
`IsCyclotomicExtension.Rat.galEquivZMod : Gal(L/ℚ) ≃* (ℤ/n)ˣ`, the character group `X_K` of
Marcus is indexed by the Dirichlet characters `χ` mod `n` that are trivial on `Gal(L/K)` (the
subgroup `IsCyclotomicExtension.Rat.intermediateFieldEquivSubgroupChar n L ℂ K`), each sent to its
primitive character `χ̃`. This file proves, for every such `K`,

* the Euler factor identity at every rational prime `p` (`Marcus.T44.e`),
* `ζ_K(s) = ∏_χ L(s, χ̃)` for `Re s > 1` (`Marcus.T44.f`) and
  `ζ_K(s) = ζ(s) ∏_{χ ≠ 1} L(s, χ̃)` (`Marcus.T44.g`), and
* the residue formula `Marcus.T44.C2.c`.

## Method

Write `n = p ^ a * m'` with `p ∤ m'` and let `J` be the kernel of reduction `(ℤ/n)ˣ → (ℤ/m')ˣ`.
For every prime `Q` of `𝓞 L` above `p`, the cyclotomic character maps the inertia group of `Q`
onto `J` and the decomposition group onto the preimage `D` of `⟨p mod m'⟩`. The inclusions hold
because a primitive `m'`-th root of unity stays primitive modulo `Q`; the orders agree by
Mathlib's `e` and `f` for cyclotomic fields. TauCeti's invariant-ring formulas then give
`e(P) = [J H : H]` and `e(P) f(P) = [D H : H]` for every prime `P` of `K` above `p`, `H` being the
image of `Gal(L/K)`, and the fundamental identity counts these primes. On the character side,
`χ̃(p)` vanishes unless `χ` is trivial on `J`, and then equals `χ(π)` for a unit `π ≡ p mod m'`;
the product over the annihilator of `H J` is evaluated by duality.
-/

open Finset

namespace Marcus.Aux.hard_zeta

section Annihilator

variable {m : ℕ}

/-- A character is trivial on a subgroup of units iff the subgroup lies in its kernel. -/
theorem forall_apply_eq_one_iff_le_ker (χ : DirichletCharacter ℂ m) (S : Subgroup (ZMod m)ˣ) :
    (∀ s ∈ S, χ s = 1) ↔ S ≤ χ.toUnitHom.ker := by
  refine forall₂_congr fun s _ ↦ ?_
  rw [MonoidHom.mem_ker, ← Units.val_eq_one, MulChar.coe_toUnitHom]

/-- The characters trivial on `S ⊔ T` are those trivial on `S` and on `T`. -/
theorem forall_mem_sup_iff (χ : DirichletCharacter ℂ m) (S T : Subgroup (ZMod m)ˣ) :
    (∀ s ∈ S ⊔ T, χ s = 1) ↔ (∀ s ∈ S, χ s = 1) ∧ ∀ t ∈ T, χ t = 1 := by
  simp only [forall_apply_eq_one_iff_le_ker, sup_le_iff]

variable [NeZero m]

/-- **Character identity over an annihilator.** For a subgroup `S` of `(ℤ/m)ˣ` and a unit `g`,
`∏_{χ ∈ S^⊥} (1 - χ(g) x) = (1 - x ^ d) ^ [G : S⟨g⟩]` with `d = [S⟨g⟩ : S]`, the order of `g`
modulo `S`. -/
theorem prod_annihilator_one_sub_mul (S : Subgroup (ZMod m)ˣ) (g : (ZMod m)ˣ)
    [DecidablePred fun χ : DirichletCharacter ℂ m ↦ ∀ s ∈ S, χ s = 1] (x : ℂ) :
    ∏ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ m ↦ ∀ s ∈ S, χ s = 1), (1 - χ g * x) =
      (1 - x ^ S.relIndex (S ⊔ Subgroup.zpowers g)) ^ (S ⊔ Subgroup.zpowers g).index := by
  classical
  obtain ⟨T, hT⟩ : ∃ T, T = S ⊔ Subgroup.zpowers g := ⟨_, rfl⟩
  rw [← hT]
  have hST : S ≤ T := hT ▸ le_sup_left
  have hgT : g ∈ T := hT ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers g)
  have hTmem : ∀ χ : DirichletCharacter ℂ m,
      (∀ t ∈ T, χ t = 1) ↔ (∀ s ∈ S, χ s = 1) ∧ χ g = 1 := by
    intro χ
    rw [hT, forall_mem_sup_iff, forall_apply_eq_one_iff_le_ker χ (Subgroup.zpowers g),
      Subgroup.zpowers_le, MonoidHom.mem_ker, ← Units.val_eq_one, MulChar.coe_toUnitHom]
  set Y := (MulChar.subgroupOrderIsoSubgroupMulChar (ZMod m) ℂ S).ofDual
  have hY : ∀ χ : DirichletCharacter ℂ m, χ ∈ Y ↔ ∀ s ∈ S, χ s = 1 := fun χ ↦
    MulChar.mem_subgroupOrderIsoSubgroupMulChar_iff
  rw [prod_subtype (p := (· ∈ Y)) _ (fun χ ↦ by rw [mem_filter, hY]; simp)]
  set ψ : Y →* ℂ := (evalUnit g).comp Y.subtype
  have hψ : ∀ χ : Y, ψ χ = (χ : DirichletCharacter ℂ m) g := fun _ ↦ rfl
  simp only [← hψ]
  refine (prod_comp (s := univ) (fun z : ℂ ↦ 1 - z * x) ψ).trans ?_
  have hfib : ∀ z ∈ univ.image ψ, #{a : Y | ψ a = z} = #{a : Y | ψ a = 1} := by
    intro z hz
    obtain ⟨χ, -, rfl⟩ := mem_image.mp hz
    exact MonoidHom.card_fiber_eq_of_mem_range ψ ⟨χ, rfl⟩ ⟨1, map_one _⟩
  have hc : #{a : Y | ψ a = 1} = T.index := by
    have hYT : Nat.card (MulChar.subgroupOrderIsoSubgroupMulChar (ZMod m) ℂ T).ofDual =
        T.index :=
      MulChar.card_subgroupOrderIsoSubgroupMulChar
    rw [← hYT, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun χ ↦ ⟨χ.1.1, MulChar.mem_subgroupOrderIsoSubgroupMulChar_iff.mpr
          ((hTmem _).mpr ⟨(hY _).mp χ.1.2, χ.2⟩)⟩
        invFun := fun χ ↦ ⟨⟨χ.1, (hY _).mpr ((hTmem _).mp
          (MulChar.mem_subgroupOrderIsoSubgroupMulChar_iff.mp χ.2)).1⟩,
          ((hTmem _).mp (MulChar.mem_subgroupOrderIsoSubgroupMulChar_iff.mp χ.2)).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hYcard : Fintype.card Y = S.index := by
    rw [← Nat.card_eq_fintype_card]
    exact MulChar.card_subgroupOrderIsoSubgroupMulChar
  have htot : Fintype.card Y = #(univ.image ψ) * T.index := by
    rw [← hc, ← card_univ, card_eq_sum_card_image ψ univ, sum_congr rfl hfib, sum_const,
      smul_eq_mul]
  have h1 := Subgroup.relIndex_mul_index hST
  have hTpos : 0 < T.index := Subgroup.index_pos
  have himage_card : #(univ.image ψ) = S.relIndex T := by
    rw [← hYcard, htot] at h1
    exact (Nat.eq_of_mul_eq_mul_right hTpos h1).symm
  have hdpos : 0 < S.relIndex T := by
    rw [← himage_card]
    exact card_pos.mpr ⟨_, mem_image_of_mem ψ (mem_univ 1)⟩
  have hsub : univ.image ψ ⊆ Polynomial.nthRootsFinset (S.relIndex T) (1 : ℂ) := by
    intro z hz
    obtain ⟨χ, -, rfl⟩ := mem_image.mp hz
    have hgd : g ^ S.relIndex T ∈ S := Subgroup.pow_relIndex_mem S hgT
    rw [Polynomial.mem_nthRootsFinset hdpos, hψ, ← map_pow, ← Units.val_pow_eq_pow_val]
    exact (hY _).mp χ.2 _ hgd
  have himage : univ.image ψ = Polynomial.nthRootsFinset (S.relIndex T) (1 : ℂ) := by
    refine eq_of_subset_of_card_le hsub ?_
    rw [(Complex.isPrimitiveRoot_exp _ hdpos.ne').card_nthRootsFinset, himage_card]
  have hfib' : ∀ z ∈ univ.image ψ,
      (fun z : ℂ ↦ 1 - z * x) z ^ #{a : Y | ψ a = z} = (1 - z * x) ^ T.index := by
    intro z hz
    rw [hfib z hz, hc]
  rw [prod_congr rfl hfib', prod_pow, himage, prod_nthRootsFinset_one_sub_mul hdpos]

end Annihilator

section PrimitiveValue

variable {n p : ℕ} [NeZero n]

open Classical in
/-- The value at `p` of the primitive character attached to `χ` mod `n = p ^ a * m'`
(`p ∤ m'`): it is `χ(π)` for a unit `π ≡ p mod m'` when `χ` is trivial on the kernel of reduction
mod `m'`, and `0` otherwise. -/
theorem primitiveCharacter_apply_eq_ite (hp : p.Prime) (χ : DirichletCharacter ℂ n)
    {π : (ZMod n)ˣ} (hπ : (ZMod.unitsMap (Nat.ordCompl_dvd n p) π : ZMod (ordCompl[p] n)) = p) :
    χ.primitiveCharacter p =
      if (ZMod.unitsMap (Nat.ordCompl_dvd n p)).ker ≤ χ.toUnitHom.ker then χ π else 0 := by
  have hm' := Nat.ordCompl_dvd n p
  have hcop : p.Coprime (ordCompl[p] n) := Nat.coprime_ordCompl hp (NeZero.ne n)
  have : NeZero (ordCompl[p] n) := ⟨(Nat.ordCompl_pos p (NeZero.ne n)).ne'⟩
  split_ifs with hJ
  · have hft : χ.FactorsThrough (ordCompl[p] n) :=
      (χ.factorsThrough_iff_ker_unitsMap hm').mpr hJ
    rw [hft.eq_changeLevel]
    have h1 := DirichletCharacter.primitiveCharacter_changeLevel_apply hm' hft.χ₀ (p : ℤ)
    have h2 := hft.χ₀.primitiveCharacter_apply_of_isCoprime (a := (p : ℤ))
      (Nat.isCoprime_iff_coprime.mpr hcop)
    simp only [Int.cast_natCast] at h1 h2
    rw [h1, h2, DirichletCharacter.changeLevel_eq_cast_of_dvd, ← hπ, ZMod.unitsMap_val]
  · have hdvd : p ∣ χ.conductor := by
      by_contra hnd
      apply hJ
      have hc : χ.conductor ∣ ordCompl[p] n := dvd_ordCompl_of_dvd hp χ.conductor_dvd_level hnd
      exact (χ.factorsThrough_iff_ker_unitsMap hm').mp
        ((χ.mem_conductorSet_iff_conductor_dvd hm').mpr hc)
    have hnu : ¬ IsUnit (p : ZMod χ.conductor) := by
      rw [ZMod.isUnit_iff_coprime]
      exact fun h ↦ hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd h hdvd)
    exact MulChar.map_nonunit _ hnu

/-- Over the characters trivial on a subgroup `S`, the Euler factors of the primitive characters
at `p` are those of the characters trivial on `S ⊔ J` at a unit `π ≡ p mod m'`, where `J` is the
kernel of reduction mod `m'`. -/
theorem prod_filter_primitiveCharacter (hp : p.Prime) {π : (ZMod n)ˣ}
    (hπ : (ZMod.unitsMap (Nat.ordCompl_dvd n p) π : ZMod (ordCompl[p] n)) = p)
    (S : Subgroup (ZMod n)ˣ) [DecidablePred fun χ : DirichletCharacter ℂ n ↦ ∀ s ∈ S, χ s = 1]
    [DecidablePred fun χ : DirichletCharacter ℂ n ↦
      ∀ s ∈ S ⊔ (ZMod.unitsMap (Nat.ordCompl_dvd n p)).ker, χ s = 1]
    (x : ℂ) :
    ∏ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ n ↦ ∀ s ∈ S, χ s = 1),
        (1 - χ.primitiveCharacter p * x) =
      ∏ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ n ↦
          ∀ s ∈ S ⊔ (ZMod.unitsMap (Nat.ordCompl_dvd n p)).ker, χ s = 1), (1 - χ π * x) := by
  classical
  have hterm : ∀ χ : DirichletCharacter ℂ n, (1 - χ.primitiveCharacter p * x) =
      if (ZMod.unitsMap (Nat.ordCompl_dvd n p)).ker ≤ χ.toUnitHom.ker then 1 - χ π * x
        else 1 := by
    intro χ
    rw [primitiveCharacter_apply_eq_ite hp χ hπ]
    split_ifs <;> simp
  rw [prod_congr rfl fun χ _ ↦ hterm χ, ← prod_filter, filter_filter]
  refine prod_congr (filter_congr fun χ _ ↦ ?_) fun _ _ ↦ rfl
  rw [forall_mem_sup_iff, forall_apply_eq_one_iff_le_ker χ (ZMod.unitsMap _).ker]

end PrimitiveValue

section GroupLemmas

/-- In a finite group every relative index is positive. -/
theorem relIndex_pos_of_finite {G : Type*} [Group G] [Finite G] (H K : Subgroup G) :
    0 < H.relIndex K :=
  Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := H.subgroupOf K))

/-- For a surjective homomorphism, `|f⁻¹(S)| |G'| = |G| |S|`. -/
theorem card_comap_mul_card {G G' : Type*} [Group G] [Group G'] {f : G →* G'}
    (hf : Function.Surjective f) (S : Subgroup G') :
    Nat.card (S.comap f) * Nat.card G' = Nat.card G * Nat.card S := by
  rw [← S.index_mul_card, ← (S.comap f).card_mul_index, S.index_comap_of_surjective hf]
  ring

/-- The preimage of `⟨f π⟩` is `ker f ⊔ ⟨π⟩`. -/
theorem comap_zpowers_eq_ker_sup {G G' : Type*} [Group G] [Group G'] (f : G →* G') (π : G) :
    (Subgroup.zpowers (f π)).comap f = f.ker ⊔ Subgroup.zpowers π := by
  apply le_antisymm
  · intro x hx
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (Subgroup.mem_comap.mp hx)
    have hker : x * π ^ (-k) ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_zpow, ← hk, zpow_neg, mul_inv_cancel]
    have hx' : x = x * π ^ (-k) * π ^ k := by
      rw [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
    rw [hx']
    exact mul_mem (Subgroup.mem_sup_left hker)
      (Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers π k))
  · refine sup_le (fun x hx ↦ ?_) (Subgroup.zpowers_le.mpr ?_)
    · rw [Subgroup.mem_comap, MonoidHom.mem_ker.mp hx]
      exact one_mem _
    · exact Subgroup.mem_comap.mpr (Subgroup.mem_zpowers _)

end GroupLemmas

section Decomposition

open NumberField Ideal IsCyclotomicExtension.Rat MulAction
open scoped Pointwise

/-- `|(ℤ/k)ˣ| = φ(k)`. -/
theorem card_units_zmod (k : ℕ) [NeZero k] : Nat.card (ZMod k)ˣ = k.totient := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

variable (n : ℕ) [NeZero n] (L : Type*) [Field L] [NumberField L] [IsCyclotomicExtension {n} ℚ L]
  (p : ℕ)

/-- A primitive `m'`-th root of unity in `𝓞 ℚ(ω_n)`, `m'` the prime-to-`p` part of `n`. -/
noncomputable def zetaPrimeTo : 𝓞 L :=
  (IsCyclotomicExtension.zeta_spec n ℚ L).toInteger ^ (ordProj[p] n)

theorem zetaPrimeTo_isPrimitiveRoot : IsPrimitiveRoot (zetaPrimeTo n L p) (ordCompl[p] n) :=
  (IsCyclotomicExtension.zeta_spec n ℚ L).toInteger_isPrimitiveRoot.pow (NeZero.pos n)
    (Nat.ordProj_mul_ordCompl_eq_self n p).symm

variable {n L} [hp : Fact p.Prime]

attribute [local instance] Ideal.Quotient.field

/-- If `σ` acts on `η = zetaPrimeTo n L p` modulo a prime `Q` above `p` as `η ↦ η ^ j`, then the
cyclotomic character of `σ` reduces to `j` modulo `m'`: an `m'`-th root of unity stays primitive
modulo `Q` because `p ∤ m'`. -/
theorem unitsMap_galEquivZMod_eq (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver (span {(p : ℤ)})] (σ : L ≃ₐ[ℚ] L) (j : ℕ)
    (h : Ideal.Quotient.mk Q (σ • zetaPrimeTo n L p) =
      Ideal.Quotient.mk Q (zetaPrimeTo n L p) ^ j) :
    ((ZMod.unitsMap (Nat.ordCompl_dvd n p) (galEquivZMod n L σ) : (ZMod (ordCompl[p] n))ˣ) :
      ZMod (ordCompl[p] n)) = j := by
  have : NeZero (ordCompl[p] n) := ⟨(Nat.ordCompl_pos p (NeZero.ne n)).ne'⟩
  have hcop : p.Coprime (ordCompl[p] n) := Nat.coprime_ordCompl hp.out (NeZero.ne n)
  have hη := zetaPrimeTo_isPrimitiveRoot n L p
  have hηQ : IsPrimitiveRoot (Ideal.Quotient.mk Q (zetaPrimeTo n L p)) (ordCompl[p] n) := by
    refine hη.idealQuotient_mk (by simpa using IsMaximal.ne_top inferInstance) ?_
    rw [← pow_inertiaDeg p Q]
    exact Nat.Coprime.pow_left _ hcop
  have hpow : zetaPrimeTo n L p ^ n = 1 := (hη.pow_eq_one_iff_dvd n).mpr (Nat.ordCompl_dvd n p)
  rw [galEquivZMod_smul_of_pow_eq n L σ hpow, map_pow,
    (hηQ.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq, ← hηQ.eq_orderOf] at h
  rw [ZMod.unitsMap_val, ← ZMod.natCast_val, ZMod.natCast_eq_natCast_iff]
  exact h

/-- The cyclotomic character maps the inertia group of a prime above `p` onto the kernel of
reduction `(ℤ/n)ˣ → (ℤ/m')ˣ`. -/
theorem map_inertia_galEquivZMod (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver (span {(p : ℤ)})] :
    (Q.inertia (L ≃ₐ[ℚ] L)).map (galEquivZMod n L : (L ≃ₐ[ℚ] L) →* (ZMod n)ˣ) =
      (ZMod.unitsMap (Nat.ordCompl_dvd n p)).ker := by
  have : NeZero (ordCompl[p] n) := ⟨(Nat.ordCompl_pos p (NeZero.ne n)).ne'⟩
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {n} ℚ L
  have hle : (Q.inertia (L ≃ₐ[ℚ] L)).map (galEquivZMod n L : (L ≃ₐ[ℚ] L) →* (ZMod n)ˣ) ≤
      (ZMod.unitsMap (Nat.ordCompl_dvd n p)).ker := by
    rintro _ ⟨σ, hσ, rfl⟩
    have h1 : Ideal.Quotient.mk Q (σ • zetaPrimeTo n L p) =
        Ideal.Quotient.mk Q (zetaPrimeTo n L p) ^ 1 := by
      rw [pow_one, Ideal.Quotient.eq]
      exact hσ _
    have h2 := unitsMap_galEquivZMod_eq (n := n) p Q σ 1 h1
    rw [MonoidHom.mem_ker]
    exact Units.ext ((h2.trans Nat.cast_one).trans Units.val_one.symm)
  refine Subgroup.eq_of_le_of_card_ge hle ?_
  have hJ := card_comap_mul_card (ZMod.unitsMap_surjective (Nat.ordCompl_dvd n p))
    (⊥ : Subgroup (ZMod (ordCompl[p] n))ˣ)
  rw [MonoidHom.comap_bot, Subgroup.card_bot, mul_one, card_units_zmod, card_units_zmod,
    totient_eq_totient_ordProj_mul p (NeZero.ne n)] at hJ
  have hJ' := Nat.eq_of_mul_eq_mul_right (Nat.totient_pos.mpr (Nat.ordCompl_pos p (NeZero.ne n)))
    hJ
  rw [hJ', Subgroup.card_map_of_injective
      (f := (galEquivZMod n L : (L ≃ₐ[ℚ] L) →* (ZMod n)ˣ)) (galEquivZMod n L).injective,
    card_inertia_eq_ramificationIdxIn (span {(p : ℤ)}) Q,
    (ramificationIdxIn_inertiaDegIn_cyclotomic (n := n) L p).1]

/-- The cyclotomic character maps the decomposition group of a prime above `p` onto the preimage
of `⟨p mod m'⟩` under reduction `(ℤ/n)ˣ → (ℤ/m')ˣ`. -/
theorem map_stabilizer_galEquivZMod (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver (span {(p : ℤ)})] :
    (stabilizer (L ≃ₐ[ℚ] L) Q).map (galEquivZMod n L : (L ≃ₐ[ℚ] L) →* (ZMod n)ˣ) =
      (Subgroup.zpowers (ZMod.unitOfCoprime p (Nat.coprime_ordCompl hp.out (NeZero.ne n)))).comap
        (ZMod.unitsMap (Nat.ordCompl_dvd n p)) := by
  have : NeZero (ordCompl[p] n) := ⟨(Nat.ordCompl_pos p (NeZero.ne n)).ne'⟩
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {n} ℚ L
  set u := ZMod.unitOfCoprime p (Nat.coprime_ordCompl hp.out (NeZero.ne n))
  have hle : (stabilizer (L ≃ₐ[ℚ] L) Q).map (galEquivZMod n L : (L ≃ₐ[ℚ] L) →* (ZMod n)ˣ) ≤
      (Subgroup.zpowers u).comap (ZMod.unitsMap (Nat.ordCompl_dvd n p)) := by
    rintro _ ⟨σ, hσ, rfl⟩
    let τ := IsFractionRing.stabilizerHom (L ≃ₐ[ℚ] L) (Ideal.span {(p : ℤ)}) Q
      (ℤ ⧸ span {(p : ℤ)}) (𝓞 L ⧸ Q) ⟨σ, hσ⟩
    have : CharP (ℤ ⧸ span {(p : ℤ)}) p := ringChar.of_eq <| Int.ringChar_idealQuot p
    obtain ⟨i, hi⟩ := FiniteField.exists_forall_apply_eq_pow (ℤ ⧸ span {(p : ℤ)}) p (𝓞 L ⧸ Q) τ
    have h₁ := IsFractionRing.stabilizerHom_apply_apply_mk (L ≃ₐ[ℚ] L) (Ideal.span {(p : ℤ)}) Q
      (ℤ ⧸ span {(p : ℤ)}) (𝓞 L ⧸ Q) ⟨σ, hσ⟩ (zetaPrimeTo n L p)
    simp only [Algebra.algebraMap_self, RingHomCompTriple.comp_apply] at h₁
    specialize hi (Ideal.Quotient.mk Q (zetaPrimeTo n L p))
    rw [h₁, Int.card_ideal_quot] at hi
    have h2 := unitsMap_galEquivZMod_eq (n := n) p Q σ (p ^ i) hi
    refine Subgroup.mem_comap.mpr (Subgroup.mem_zpowers_iff.mpr ⟨i, Units.ext ?_⟩)
    rw [zpow_natCast, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
    exact (h2.trans (Nat.cast_pow p i)).symm
  refine Subgroup.eq_of_le_of_card_ge hle ?_
  have hD := card_comap_mul_card (ZMod.unitsMap_surjective (Nat.ordCompl_dvd n p))
    (Subgroup.zpowers u)
  rw [Nat.card_zpowers, card_units_zmod, card_units_zmod,
    totient_eq_totient_ordProj_mul p (NeZero.ne n), mul_assoc,
    mul_comm (ordCompl[p] n).totient, ← mul_assoc] at hD
  have hD' := Nat.eq_of_mul_eq_mul_right (Nat.totient_pos.mpr (Nat.ordCompl_pos p (NeZero.ne n)))
    hD
  have hord : orderOf u = orderOf (p : ZMod (ordCompl[p] n)) := by
    rw [← orderOf_units, ZMod.coe_unitOfCoprime]
  rw [hD', hord, Subgroup.card_map_of_injective
      (f := (galEquivZMod n L : (L ≃ₐ[ℚ] L) →* (ZMod n)ˣ)) (galEquivZMod n L).injective,
    card_stabilizer_eq_ramificationIdxIn_mul_inertiaDegIn (G := L ≃ₐ[ℚ] L) (span {(p : ℤ)}) Q,
    (ramificationIdxIn_inertiaDegIn_cyclotomic (n := n) L p).1,
    (ramificationIdxIn_inertiaDegIn_cyclotomic (n := n) L p).2]

end Decomposition

section FixedField

open NumberField Ideal IsCyclotomicExtension.Rat MulAction
open scoped Pointwise

variable {n : ℕ} [NeZero n] {L : Type*} [Field L] [NumberField L] [IsCyclotomicExtension {n} ℚ L]
  (p : ℕ) [hp : Fact p.Prime]

/-- For a prime `P` of a subfield `K ⊆ ℚ(ω_n)` above `p`, with `H` the image of `Gal(L/K)` in
`(ℤ/n)ˣ`: `e(P) = [J : H ∩ J]` and `e(P) f(P) = [D : H ∩ D]`, where `J` and `D` are the images of
the inertia and decomposition groups of the primes of `ℚ(ω_n)` above `p`. -/
theorem ramificationIdx_inertiaDeg_eq_relIndex (K : IntermediateField ℚ L) (P : Ideal (𝓞 K))
    [P.IsMaximal] [P.LiesOver (span {(p : ℤ)})] :
    P.ramificationIdx ℤ =
        (K.fixingSubgroup.map (galEquivZMod n L : (L ≃ₐ[ℚ] L) →* (ZMod n)ˣ)).relIndex
          (ZMod.unitsMap (Nat.ordCompl_dvd n p)).ker ∧
      P.ramificationIdx ℤ * P.inertiaDeg ℤ =
        (K.fixingSubgroup.map (galEquivZMod n L : (L ≃ₐ[ℚ] L) →* (ZMod n)ˣ)).relIndex
          ((Subgroup.zpowers (ZMod.unitOfCoprime p
            (Nat.coprime_ordCompl hp.out (NeZero.ne n)))).comap
              (ZMod.unitsMap (Nat.ordCompl_dvd n p))) := by
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {n} ℚ L
  have : IsGaloisGroup K.fixingSubgroup K L :=
    (inferInstance : IsGaloisGroup (fixingSubgroup (L ≃ₐ[ℚ] L) (K : Set L)) K L)
  have : IsGaloisGroup K.fixingSubgroup (𝓞 K) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing K.fixingSubgroup (𝓞 K) (𝓞 L) K L
  obtain ⟨Q, hQm, hQP⟩ := exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  have : Q.LiesOver (span {(p : ℤ)}) := LiesOver.trans Q P _
  have hPQ : P = Q.under (𝓞 K) := Ideal.over_def Q P
  have he := Ideal.ramificationIdx_under_eq_relIndex_inertia (A := ℤ) Q K.fixingSubgroup (𝓞 K)
  have hef := Ideal.ramificationIdx_mul_inertiaDeg_under_eq_relIndex (A := ℤ)
    (G := L ≃ₐ[ℚ] L) Q K.fixingSubgroup (𝓞 K)
  rw [← hPQ] at he hef
  rw [hef, he, ← map_inertia_galEquivZMod (n := n) p Q, ← map_stabilizer_galEquivZMod (n := n) p Q,
    Subgroup.relIndex_map_map_of_injective (f := (galEquivZMod n L : (L ≃ₐ[ℚ] L) →* (ZMod n)ˣ))
      _ _ (galEquivZMod n L).injective,
    Subgroup.relIndex_map_map_of_injective (f := (galEquivZMod n L : (L ≃ₐ[ℚ] L) →* (ZMod n)ˣ))
      _ _ (galEquivZMod n L).injective]
  exact ⟨rfl, rfl⟩

/-- The fundamental identity for a subfield `K ⊆ ℚ(ω_n)`: the number of primes of `K` above `p`
times the common value `[D : H ∩ D]` of `e f` is `[(ℤ/n)ˣ : H] = [K : ℚ]`. -/
theorem card_primesOverFinset_mul_relIndex (K : IntermediateField ℚ L) :
    #(IsDedekindDomain.primesOverFinset (span {(p : ℤ)}) (𝓞 K)) *
        (K.fixingSubgroup.map (galEquivZMod n L : (L ≃ₐ[ℚ] L) →* (ZMod n)ˣ)).relIndex
          ((Subgroup.zpowers (ZMod.unitOfCoprime p
            (Nat.coprime_ordCompl hp.out (NeZero.ne n)))).comap
              (ZMod.unitsMap (Nat.ordCompl_dvd n p))) =
      (K.fixingSubgroup.map (galEquivZMod n L : (L ≃ₐ[ℚ] L) →* (ZMod n)ˣ)).index := by
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {n} ℚ L
  have := Int.ideal_span_isMaximal_of_prime p
  have hpb : span {(p : ℤ)} ≠ ⊥ := by simpa using hp.out.ne_zero
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (R := ℤ) (S := 𝓞 K) (span {(p : ℤ)})
  have hterm : ∀ q : (span {(p : ℤ)}).primesOver (𝓞 K),
      q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ =
        (K.fixingSubgroup.map (galEquivZMod n L : (L ≃ₐ[ℚ] L) →* (ZMod n)ˣ)).relIndex
          ((Subgroup.zpowers (ZMod.unitOfCoprime p
            (Nat.coprime_ordCompl hp.out (NeZero.ne n)))).comap
              (ZMod.unitsMap (Nat.ordCompl_dvd n p))) := by
    intro q
    have hq : q.1.IsPrime := q.2.1
    have : q.1.LiesOver (span {(p : ℤ)}) := q.2.2
    have : q.1.IsMaximal := IsPrime.isMaximal hq (ne_bot_of_liesOver_of_ne_bot hpb q.1)
    exact (ramificationIdx_inertiaDeg_eq_relIndex (n := n) p K q.1).2
  rw [Fintype.sum_congr _ _ hterm, sum_const, card_univ, smul_eq_mul, RingOfIntegers.rank,
    IntermediateField.finrank_eq_fixingSubgroup_index,
    ← K.fixingSubgroup.index_map_equiv (galEquivZMod n L)] at hsum
  rw [← hsum, Fintype.card_eq_nat_card, Nat.card_coe_set_eq,
    ← IsDedekindDomain.coe_primesOverFinset hpb, Set.ncard_coe_finset]

/-- The Euler factor at `p` of a subfield `K` of `ℚ(ω_n)` is `(1 - (p ^ {-s}) ^ f) ^ g` with
`f = [H D : H J]` and `g = [(ℤ/n)ˣ : H D]`, where `H` is the image of `Gal(L/K)` and `J ≤ D` are
the images of the inertia and decomposition groups above `p`. -/
theorem prod_primesOverFinset_one_sub (K : IntermediateField ℚ L) (s : ℂ) :
    ∏ P ∈ IsDedekindDomain.primesOverFinset (span {(p : ℤ)}) (𝓞 K),
        (1 - (absNorm P : ℂ) ^ (-s)) =
      (1 - ((p : ℂ) ^ (-s)) ^
        ((K.fixingSubgroup.map (galEquivZMod n L : (L ≃ₐ[ℚ] L) →* (ZMod n)ˣ)) ⊔
          (ZMod.unitsMap (Nat.ordCompl_dvd n p)).ker).relIndex
        ((K.fixingSubgroup.map (galEquivZMod n L : (L ≃ₐ[ℚ] L) →* (ZMod n)ˣ)) ⊔
          (Subgroup.zpowers (ZMod.unitOfCoprime p
            (Nat.coprime_ordCompl hp.out (NeZero.ne n)))).comap
              (ZMod.unitsMap (Nat.ordCompl_dvd n p)))) ^
        ((K.fixingSubgroup.map (galEquivZMod n L : (L ≃ₐ[ℚ] L) →* (ZMod n)ˣ)) ⊔
          (Subgroup.zpowers (ZMod.unitOfCoprime p
            (Nat.coprime_ordCompl hp.out (NeZero.ne n)))).comap
              (ZMod.unitsMap (Nat.ordCompl_dvd n p))).index := by
  have := Int.ideal_span_isMaximal_of_prime p
  have hpb : span {(p : ℤ)} ≠ ⊥ := by simpa using hp.out.ne_zero
  have key : ∀ P ∈ IsDedekindDomain.primesOverFinset (span {(p : ℤ)}) (𝓞 K),
      absNorm P = p ^ P.inertiaDeg ℤ ∧
      P.ramificationIdx ℤ =
        (K.fixingSubgroup.map (galEquivZMod n L : (L ≃ₐ[ℚ] L) →* (ZMod n)ˣ)).relIndex
          (ZMod.unitsMap (Nat.ordCompl_dvd n p)).ker ∧
      P.ramificationIdx ℤ * P.inertiaDeg ℤ =
        (K.fixingSubgroup.map (galEquivZMod n L : (L ≃ₐ[ℚ] L) →* (ZMod n)ˣ)).relIndex
          ((Subgroup.zpowers (ZMod.unitOfCoprime p
            (Nat.coprime_ordCompl hp.out (NeZero.ne n)))).comap
              (ZMod.unitsMap (Nat.ordCompl_dvd n p))) := by
    intro P hPm
    have hP' := (IsDedekindDomain.mem_primesOverFinset_iff hpb (𝓞 K)).mp hPm
    have hPp : P.IsPrime := hP'.1
    have : P.LiesOver (span {(p : ℤ)}) := hP'.2
    have : P.IsMaximal := IsPrime.isMaximal hPp (ne_bot_of_liesOver_of_ne_bot hpb P)
    exact ⟨(pow_inertiaDeg p P).symm, ramificationIdx_inertiaDeg_eq_relIndex (n := n) p K P⟩
  have hcount := card_primesOverFinset_mul_relIndex (n := n) p K
  have hJD : (ZMod.unitsMap (Nat.ordCompl_dvd n p)).ker ≤
      (Subgroup.zpowers (ZMod.unitOfCoprime p
        (Nat.coprime_ordCompl hp.out (NeZero.ne n)))).comap
          (ZMod.unitsMap (Nat.ordCompl_dvd n p)) := by
    intro x hx
    rw [Subgroup.mem_comap, MonoidHom.mem_ker.mp hx]
    exact one_mem _
  generalize K.fixingSubgroup.map (galEquivZMod n L : (L ≃ₐ[ℚ] L) →* (ZMod n)ˣ) = H
    at key hcount ⊢
  generalize (ZMod.unitsMap (Nat.ordCompl_dvd n p)).ker = J at key hJD ⊢
  generalize (Subgroup.zpowers (ZMod.unitOfCoprime p
    (Nat.coprime_ordCompl hp.out (NeZero.ne n)))).comap
      (ZMod.unitsMap (Nat.ordCompl_dvd n p)) = D at key hcount hJD ⊢
  have : IsMulCommutative (ZMod n)ˣ := ⟨⟨mul_comm⟩⟩
  have hf : ∀ P ∈ IsDedekindDomain.primesOverFinset (span {(p : ℤ)}) (𝓞 K),
      (1 - (absNorm P : ℂ) ^ (-s)) = 1 - ((p : ℂ) ^ (-s)) ^ (H ⊔ J).relIndex (H ⊔ D) := by
    intro P hPm
    obtain ⟨hN, he, hef⟩ := key P hPm
    have h1 := Subgroup.relIndex_mul_relIndex H (H ⊔ J) (H ⊔ D) le_sup_left
      (sup_le_sup_left hJD H)
    rw [Subgroup.relIndex_sup_left, Subgroup.relIndex_sup_left, ← he, ← hef] at h1
    have hfeq : P.inertiaDeg ℤ = (H ⊔ J).relIndex (H ⊔ D) :=
      (Nat.eq_of_mul_eq_mul_left (by rw [he]; exact relIndex_pos_of_finite H J) h1).symm
    rw [hN, hfeq, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  rw [prod_congr rfl hf, prod_const]
  congr 1
  have h2 := Subgroup.relIndex_mul_index (le_sup_left : H ≤ H ⊔ D)
  rw [Subgroup.relIndex_sup_left] at h2
  rw [mul_comm, ← h2] at hcount
  exact Nat.eq_of_mul_eq_mul_left (relIndex_pos_of_finite H D) hcount

end FixedField

section CharacterGroup

open IsCyclotomicExtension.Rat

variable {n : ℕ} [NeZero n] {L : Type*} [Field L] [NumberField L] [IsCyclotomicExtension {n} ℚ L]
  [IsAbelianGalois ℚ L]

open Classical in
/-- The index set of `Marcus.T44.e`–`g` is Mathlib's group of Dirichlet characters mod `n` attached
to `K` by Galois theory, `IsCyclotomicExtension.Rat.intermediateFieldEquivSubgroupChar n L ℂ K`. -/
theorem mem_filter_fixingSubgroup_iff (K : IntermediateField ℚ L) (χ : DirichletCharacter ℂ n) :
    χ ∈ univ.filter (fun χ : DirichletCharacter ℂ n ↦
        ∀ σ ∈ K.fixingSubgroup, χ (galEquivZMod n L σ) = 1) ↔
      χ ∈ intermediateFieldEquivSubgroupChar n L ℂ K := by
  rw [mem_filter, mem_intermediateFieldEquivSubgroupChar_iff]
  exact and_iff_right (mem_univ χ)

open Classical in
/-- The index set of `Marcus.T44.e`–`g` has `[K : ℚ]` elements. -/
theorem card_filter_fixingSubgroup (K : IntermediateField ℚ L) :
    #(univ.filter (fun χ : DirichletCharacter ℂ n ↦
        ∀ σ ∈ K.fixingSubgroup, χ (galEquivZMod n L σ) = 1)) = Module.finrank ℚ K := by
  rw [← card_intermediateFieldEquivSubgroupChar n L ℂ K, ← SetLike.coe_sort_coe,
    Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
  congr 1
  ext χ
  rw [mem_filter_fixingSubgroup_iff, Set.mem_toFinset, SetLike.mem_coe]

end CharacterGroup

end Marcus.Aux.hard_zeta

namespace Marcus

open Finset NumberField Ideal

open Aux.hard_zeta Classical in
/-- **`T44`** — Marcus, Theorem 44 (p. 137).
Euler factors for a subfield `K` of `L = ℚ(ω_n)`, with `X_K` indexed by the characters `χ` mod `n`
trivial on `Gal(L/K)` via their primitive characters `χ̃`: for every prime `p` and every `s`,
`∏_{P ∣ p} (1 - ‖P‖^{-s}) = ∏_{χ} (1 - χ̃(p) p^{-s})`. -/
theorem T44.e (n : ℕ) [NeZero n] (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {n} ℚ L] (K : IntermediateField ℚ L) (p : ℕ) [hp : Fact p.Prime]
    (s : ℂ) :
    ∏ P ∈ IsDedekindDomain.primesOverFinset (span {(p : ℤ)}) (𝓞 K),
        (1 - (absNorm P : ℂ) ^ (-s)) =
      ∏ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ n ↦
          ∀ σ ∈ K.fixingSubgroup, χ (IsCyclotomicExtension.Rat.galEquivZMod n L σ) = 1),
        (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s)) := by
  have : NeZero (ordCompl[p] n) := ⟨(Nat.ordCompl_pos p (NeZero.ne n)).ne'⟩
  obtain ⟨π, hπ⟩ := ZMod.unitsMap_surjective (Nat.ordCompl_dvd n p)
    (ZMod.unitOfCoprime p (Nat.coprime_ordCompl hp.out (NeZero.ne n)))
  have hπ' : (ZMod.unitsMap (Nat.ordCompl_dvd n p) π : ZMod (ordCompl[p] n)) = p := by
    rw [hπ, ZMod.coe_unitOfCoprime]
  have hDJ := comap_zpowers_eq_ker_sup (ZMod.unitsMap (Nat.ordCompl_dvd n p)) π
  rw [hπ] at hDJ
  have hfilter : (univ.filter fun χ : DirichletCharacter ℂ n ↦
      ∀ σ ∈ K.fixingSubgroup, χ (IsCyclotomicExtension.Rat.galEquivZMod n L σ) = 1) =
      univ.filter (fun χ : DirichletCharacter ℂ n ↦ ∀ s ∈ K.fixingSubgroup.map
        (IsCyclotomicExtension.Rat.galEquivZMod n L : (L ≃ₐ[ℚ] L) →* (ZMod n)ˣ), χ s = 1) := by
    refine filter_congr fun χ _ ↦ ⟨fun h s hs ↦ ?_, fun h σ hσ ↦ h _ ⟨σ, hσ, rfl⟩⟩
    obtain ⟨σ, hσ, rfl⟩ := Subgroup.mem_map.mp hs
    exact h σ hσ
  rw [prod_primesOverFinset_one_sub (n := n) p K s, hfilter,
    prod_filter_primitiveCharacter hp.out hπ' (K.fixingSubgroup.map
      (IsCyclotomicExtension.Rat.galEquivZMod n L : (L ≃ₐ[ℚ] L) →* (ZMod n)ˣ)),
    prod_annihilator_one_sub_mul, sup_assoc, ← hDJ]

open Aux.hard_zeta Classical in
/-- **`T44`** — Marcus, Theorem 44 (p. 137).
For a subfield `K` of `L = ℚ(ω_n)` and `Re s > 1`, `ζ_K(s) = ∏_χ L(s, χ̃)`, the product over the
characters `χ` mod `n` trivial on `Gal(L/K)` of the `L`-functions of their primitive characters. -/
theorem T44.f (n : ℕ) [NeZero n] (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {n} ℚ L] (K : IntermediateField ℚ L) {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = ∏ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ n ↦
        ∀ σ ∈ K.fixingSubgroup, χ (IsCyclotomicExtension.Rat.galEquivZMod n L σ) = 1),
      χ.primitiveCharacter.LFunction s := by
  have hsig := (Equiv.sigmaFiberEquiv (primeBelow (K := K))).hasProd_iff.mpr
    (TauCeti.dedekindZeta_eulerProduct_hasProd (K := K) hs)
  have h1 : HasProd (fun p : Nat.Primes ↦
      ∏ I ∈ IsDedekindDomain.primesOverFinset (span {((p : ℕ) : ℤ)}) (𝓞 K),
        (1 - (absNorm I : ℂ) ^ (-s))⁻¹) (dedekindZeta K s) :=
    hsig.sigma fun p ↦ hasProd_fiber p (fun I ↦ (1 - (absNorm I : ℂ) ^ (-s))⁻¹)
  have h2 : HasProd (fun p : Nat.Primes ↦ ∏ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ n ↦
        ∀ σ ∈ K.fixingSubgroup, χ (IsCyclotomicExtension.Rat.galEquivZMod n L σ) = 1),
      (1 - χ.primitiveCharacter (p : ℕ) * ((p : ℕ) : ℂ) ^ (-s))⁻¹)
      (∏ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ n ↦
        ∀ σ ∈ K.fixingSubgroup, χ (IsCyclotomicExtension.Rat.galEquivZMod n L σ) = 1),
        χ.primitiveCharacter.LFunction s) := by
    refine hasProd_prod fun χ _ ↦ ?_
    rw [DirichletCharacter.LFunction_eq_LSeries _ hs]
    exact DirichletCharacter.LSeries_eulerProduct_hasProd _ hs
  have hfun : ∀ p : Nat.Primes,
      ∏ I ∈ IsDedekindDomain.primesOverFinset (span {((p : ℕ) : ℤ)}) (𝓞 K),
        (1 - (absNorm I : ℂ) ^ (-s))⁻¹ =
        ∏ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ n ↦
          ∀ σ ∈ K.fixingSubgroup, χ (IsCyclotomicExtension.Rat.galEquivZMod n L σ) = 1),
          (1 - χ.primitiveCharacter (p : ℕ) * ((p : ℕ) : ℂ) ^ (-s))⁻¹ := by
    intro p
    have : Fact (p : ℕ).Prime := ⟨p.2⟩
    rw [prod_inv_distrib, prod_inv_distrib, T44.e n L K p s]
  simp only [hfun] at h1
  exact h1.unique h2

open Aux.hard_zeta Classical in
/-- **`T44`** — Marcus, Theorem 44 (p. 137).
For a subfield `K` of `L = ℚ(ω_n)` and `Re s > 1`, `ζ_K(s) = ζ(s) ∏_{χ ≠ 1} L(s, χ̃)` over the
nontrivial characters `χ` mod `n` trivial on `Gal(L/K)`. -/
theorem T44.g (n : ℕ) [NeZero n] (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {n} ℚ L] (K : IntermediateField ℚ L) {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = riemannZeta s *
      ∏ χ ∈ (univ.filter (fun χ : DirichletCharacter ℂ n ↦
          ∀ σ ∈ K.fixingSubgroup, χ (IsCyclotomicExtension.Rat.galEquivZMod n L σ) = 1)).erase 1,
        χ.primitiveCharacter.LFunction s := by
  have h1 : (1 : DirichletCharacter ℂ n) ∈ univ.filter (fun χ : DirichletCharacter ℂ n ↦
      ∀ σ ∈ K.fixingSubgroup, χ (IsCyclotomicExtension.Rat.galEquivZMod n L σ) = 1) :=
    mem_filter.mpr ⟨mem_univ _, fun σ _ ↦ MulChar.one_apply_coe _⟩
  rw [T44.f n L K hs, ← mul_prod_erase _ _ h1, LFunction_primitiveCharacter_one]

open Aux.hard_zeta Classical Filter Topology InfinitePlace Units in
/-- **`T44.C2`** — Marcus, Theorem 44, Corollary 2 (p. 139).
For a subfield `K` of `L = ℚ(ω_n)`,
`2^{r₁} (2π)^{r₂} h · reg(K) / (w √|disc K|) = ∏_{χ ≠ 1} L(1, χ̃)`, over the nontrivial
characters `χ` mod `n` trivial on `Gal(L/K)`. -/
theorem T44.C2.c (n : ℕ) [NeZero n] (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {n} ℚ L] (K : IntermediateField ℚ L) :
    (((2 ^ nrRealPlaces K * (2 * Real.pi) ^ nrComplexPlaces K * regulator K * classNumber K) /
        (torsionOrder K * Real.sqrt |(discr K : ℝ)|) : ℝ) : ℂ) =
      ∏ χ ∈ (univ.filter (fun χ : DirichletCharacter ℂ n ↦
          ∀ σ ∈ K.fixingSubgroup, χ (IsCyclotomicExtension.Rat.galEquivZMod n L σ) = 1)).erase 1,
        χ.primitiveCharacter.LFunction 1 := by
  set X := (univ.filter (fun χ : DirichletCharacter ℂ n ↦
    ∀ σ ∈ K.fixingSubgroup, χ (IsCyclotomicExtension.Rat.galEquivZMod n L σ) = 1)).erase 1
  have hK := tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  rw [dedekindZeta_residue_def] at hK
  have hof : Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (𝓝[>] 1) (𝓝 1) :=
    (Complex.continuous_ofReal.tendsto' 1 1 Complex.ofReal_one).mono_left nhdsWithin_le_nhds
  have hζ : Tendsto (fun σ : ℝ ↦ ((σ : ℂ) - 1) * riemannZeta σ) (𝓝[>] 1) (𝓝 1) := by
    refine riemannZeta_residue_one.comp (tendsto_nhdsWithin_iff.mpr ⟨hof, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact fun h ↦ (ne_of_gt (Set.mem_Ioi.mp hσ)) (Complex.ofReal_eq_one.mp h)
  have hL : Tendsto (fun σ : ℝ ↦ ∏ χ ∈ X, χ.primitiveCharacter.LFunction σ) (𝓝[>] 1)
      (𝓝 (∏ χ ∈ X, χ.primitiveCharacter.LFunction 1)) := by
    refine tendsto_finsetProd _ fun χ hχ ↦ ?_
    have hc := (DirichletCharacter.differentiable_LFunction
      (primitiveCharacter_ne_one (ne_of_mem_erase hχ))).continuous
    exact (hc.tendsto 1).comp hof
  have heq : ∀ σ ∈ Set.Ioi (1 : ℝ), ((σ : ℂ) - 1) * riemannZeta σ *
      ∏ χ ∈ X, χ.primitiveCharacter.LFunction σ = ((σ : ℂ) - 1) * dedekindZeta K σ := by
    intro σ hσ
    rw [T44.g n L K (by simpa using hσ), mul_assoc]
  have hlim := (hζ.mul hL).congr' (eventually_nhdsWithin_of_forall heq)
  rw [one_mul] at hlim
  exact tendsto_nhds_unique hK hlim

end Marcus
