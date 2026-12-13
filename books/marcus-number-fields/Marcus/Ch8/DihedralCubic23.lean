import Mathlib
import Marcus.Ch8.Conductors
import TauCeti.FieldTheory.GaloisGroups.Cubic
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.NumberTheory.NumberField.Quadratic.TotalRamification
import TauCeti.NumberTheory.NumberField.WorkedExamples.Cubic23.Invariants
import TauCeti.NumberTheory.NumberField.WorkedExamples.Cubic23.Ramification
import TauCeti.RingTheory.DedekindDomain.Different.Derivative
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Unramified dihedral `D₆ ≅ S₃` extension and non-Galois cubic of discriminant `−23` (Marcus, Ex. 8.28–8.31)

This file formalizes the classic Hilbert class field / non-Galois conductor example attached to
`f(X) = X³ - X² + 1` of discriminant `−23`:

* `E = ℚ(θ)` with `minpoly ℤ θ = X³ - X² + 1` is a non-Galois cubic field of discriminant `−23`;
  its idele-class norm map `N_{E/ℚ}` is surjective (`range = ⊤`), so `abelianConductor ℚ E = 1`
  despite `23` ramifying in `E/ℚ`.
* Any splitting field `L` of `f` over `ℚ` has dihedral Galois group `Gal(L/ℚ) ≃* D₆`
  (`DihedralGroup 3`), with `|Gal(L/ℚ)^ab| = 2`, so by norm limitation
  `abelianConductor ℚ L = (23)·∞`, matching its unique quadratic subfield `K ≃ ℚ(√-23)`.
* Over `K`, the cubic cyclic extension `L/K` is unramified at every finite and infinite place
  (away from `23` by the polynomial different; above `23` by comparing ramification indices
  along the two subextensions `E` and `K`), giving `abelianConductor K L = 1` and `3 ∣ h_K`.
* Minkowski's bound `M_K < 4` together with `N((1 + √-23)/2) = 6 = 2·3` forces `h_K ≤ 3`, so
  `classNumber K = 3` and `L` is the full Hilbert class field `hilbertClassField K`.

Reusable dihedral-group (`S₃ ≃* D₆`, abelianization orders for `D₆` and `D₈`) helpers are placed
in `Marcus.Aux.ch8_x61_dihedral` for sharing with the ramified dihedral examples.
-/

open IsDedekindDomain NumberField Polynomial TauCeti TauCeti.ClassFieldTheory
  TauCeti.GlobalNumberFields
open scoped NumberField nonZeroDivisors commutatorElement

namespace Marcus

namespace Aux.ch8_x61_dihedral

/-! ### Reusable `D₆` / `D₈` group-theory helpers -/

/-- `Equiv.Perm (Fin 3)` is isomorphic to `DihedralGroup 3`, via the two adjacent transpositions. -/
noncomputable def permFin3MulEquivDihedralGroup3 : Equiv.Perm (Fin 3) ≃* DihedralGroup 3 := by
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let t : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hs : s * s = 1 := by decide
  have ht : t * t = 1 := by decide
  have hs1 : s ≠ 1 := by decide
  have ht1 : t ≠ 1 := by decide
  have hord : orderOf (s * t) = 3 := by
    rw [orderOf_eq_iff (by decide)]
    exact ⟨by decide, fun m hm0 hm3 ↦ by interval_cases m <;> decide⟩
  have hgen : Subgroup.closure ({s, t} : Set (Equiv.Perm (Fin 3))) = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    have hcard : Nat.card (Subgroup.closure ({s, t} : Set (Equiv.Perm (Fin 3)))) =
        Nat.card (DihedralGroup (orderOf (s * t))) := by
      have e : DihedralGroup (orderOf (s * t)) ≃*
          Subgroup.closure ({s, t} : Set (Equiv.Perm (Fin 3))) :=
        MulEquiv.ofBijective
          ((TauCeti.dihedralHom hs ht (pow_orderOf_eq_one (s * t))).codRestrict
            (Subgroup.closure ({s, t} : Set (Equiv.Perm (Fin 3)))) fun x ↦ by
              rw [← TauCeti.range_dihedralHom (hs := hs) (ht := ht)
                (hn := pow_orderOf_eq_one (s * t))]
              exact ⟨x, rfl⟩)
          ⟨fun a b hab ↦ TauCeti.dihedralHom_injective hs ht hs1 ht1 rfl
              (congrArg Subtype.val hab),
           fun ⟨y, hy⟩ ↦ by
              rw [← TauCeti.range_dihedralHom (hs := hs) (ht := ht)
                (hn := pow_orderOf_eq_one (s * t))] at hy
              obtain ⟨x, hx⟩ := hy
              exact ⟨x, Subtype.ext hx⟩⟩
      exact (Nat.card_congr e.toEquiv).symm
    rw [hcard, hord, Nat.card_eq_fintype_card, DihedralGroup.card, Nat.card_perm, Nat.card_fin]
    decide
  exact (TauCeti.dihedralGroupMulEquiv hs ht hs1 ht1 hord hgen).symm

/-- Any separable irreducible cubic with Galois label `3T2` has Galois group isomorphic to
`DihedralGroup 3`. -/
theorem nonempty_gal_mulEquiv_dihedralGroup3 {F : Type*} [Field F] {f : F[X]}
    (h : TauCeti.HasGaloisLabel f (⟨1, by simp⟩ : TauCeti.TransitiveGroupIndex 3)) :
    Nonempty (f.Gal ≃* DihedralGroup 3) := by
  let _ : Fact ((f.map (algebraMap F f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  obtain ⟨-, -, e, he⟩ := h
  obtain ⟨g, hg⟩ := he
  rw [TauCeti.referenceSubgroup_three_one] at hg
  have hrange : (Gal.galActionHom f f.SplittingField).range.map e.permCongrHom.toMonoidHom = ⊤ := by
    have h1 := congrArg (Subgroup.map (MulAut.conj g).symm.toMonoidHom) hg
    rw [Subgroup.map_map] at h1
    have hcomp : (MulAut.conj g).symm.toMonoidHom.comp (MulAut.conj g).toMonoidHom =
        MonoidHom.id _ := by
      ext x; simp
    rw [hcomp, Subgroup.map_id, ← MonoidHom.range_eq_map] at h1
    exact h1.trans (MonoidHom.range_eq_top.mpr (MulAut.conj g).symm.surjective)
  let φ : f.Gal →* Equiv.Perm (Fin 3) :=
    e.permCongrHom.toMonoidHom.comp (Gal.galActionHom f f.SplittingField)
  have hinj : Function.Injective φ :=
    e.permCongrHom.injective.comp (Gal.galActionHom_injective f f.SplittingField)
  have hsurj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, MonoidHom.range_comp]
    exact hrange
  exact ⟨(MulEquiv.ofBijective φ ⟨hinj, hsurj⟩).trans permFin3MulEquivDihedralGroup3⟩

/-- Transfer `Gal(L/K) ≃* Gal(M/K)` across a `K`-algebra isomorphism `L ≃ₐ[K] M`. -/
noncomputable def galEquivOfAlgEquiv {K L M : Type*} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] (e : L ≃ₐ[K] M) : Gal(L/K) ≃* Gal(M/K) where
  toFun σ := (e.symm.trans σ).trans e
  invFun τ := (e.trans τ).trans e.symm
  left_inv σ := by ext x; simp
  right_inv τ := by ext x; simp
  map_mul' σ₁ σ₂ := by ext x; simp

/-- The abelianization of `DihedralGroup 3` has order `2`. -/
theorem natCard_abelianization_dihedralGroup3 :
    Nat.card (Abelianization (DihedralGroup 3)) = 2 := by
  have hle : commutator (DihedralGroup 3) ≤ TauCeti.dihedralRotations 3 := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    show TauCeti.dihedralReflectionParity 3 ⁅a, b⁆ = 1
    rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
    simp [mul_assoc]
  have hge : TauCeti.dihedralRotations 3 ≤ commutator (DihedralGroup 3) := by
    have hr1 : DihedralGroup.r (1 : ZMod 3) ∈ commutator (DihedralGroup 3) := by
      have hcomm : ⁅DihedralGroup.sr (0 : ZMod 3), DihedralGroup.r (1 : ZMod 3)⁆ =
          DihedralGroup.r (1 : ZMod 3) := by decide
      rw [← hcomm]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    intro x hx
    cases x with
    | r i =>
      fin_cases i
      · exact Subgroup.one_mem _
      · exact hr1
      · change DihedralGroup.r (2 : ZMod 3) ∈ commutator (DihedralGroup 3)
        have hsq : DihedralGroup.r (1 : ZMod 3) * DihedralGroup.r (1 : ZMod 3) =
            DihedralGroup.r (2 : ZMod 3) := by decide
        rw [← hsq]
        exact Subgroup.mul_mem _ hr1 hr1
    | sr i =>
      exfalso
      change TauCeti.dihedralReflectionParity 3 (DihedralGroup.sr i) = 1 at hx
      change Multiplicative.ofAdd (1 : ZMod 2) = 1 at hx
      revert hx
      decide
  have hcomm_eq : commutator (DihedralGroup 3) = TauCeti.dihedralRotations 3 :=
    le_antisymm hle hge
  change Nat.card (DihedralGroup 3 ⧸ commutator (DihedralGroup 3)) = 2
  rw [hcomm_eq, ← Subgroup.index, TauCeti.index_dihedralRotations]

/-- The abelianization of `DihedralGroup 4` has order `4`. -/
theorem natCard_abelianization_dihedralGroup4 :
    Nat.card (Abelianization (DihedralGroup 4)) = 4 := by
  let Z : Subgroup (DihedralGroup 4) := Subgroup.zpowers (DihedralGroup.r (2 : ZMod 4))
  have hZ_mem : ∀ x : DihedralGroup 4, x ∈ Z ↔
      x = DihedralGroup.r 0 ∨ x = DihedralGroup.r 2 := by
    intro x
    constructor
    · intro hx
      obtain ⟨k, rfl⟩ := hx
      have hpow : ∀ n : ℕ, (DihedralGroup.r (2 : ZMod 4)) ^ n = DihedralGroup.r 0 ∨
          (DihedralGroup.r (2 : ZMod 4)) ^ n = DihedralGroup.r 2 := by
        intro n
        induction n with
        | zero => left; rfl
        | succ n ih =>
          rw [pow_succ]
          rcases ih with h | h <;> rw [h]
          · right; decide
          · left; decide
      dsimp only
      cases k with
      | ofNat n => simpa using hpow n
      | negSucc n =>
        rw [zpow_negSucc]
        rcases hpow (n + 1) with h | h <;> rw [h]
        · left; decide
        · right; decide
    · rintro (rfl | rfl)
      · exact Subgroup.one_mem _
      · exact Subgroup.mem_zpowers _
  have hZ_normal : Z.Normal := by
    constructor
    intro n hn g
    rw [hZ_mem] at hn ⊢
    rcases hn with rfl | rfl
    · left; simp
    · right
      cases g with
      | r i => fin_cases i <;> decide
      | sr i => fin_cases i <;> decide
  have hle : commutator (DihedralGroup 4) ≤ Z := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    rw [SetLike.mem_coe, hZ_mem]
    revert a b
    decide
  have hge : Z ≤ commutator (DihedralGroup 4) := by
    have hr2 : DihedralGroup.r (2 : ZMod 4) ∈ commutator (DihedralGroup 4) := by
      have hcomm : ⁅DihedralGroup.sr (0 : ZMod 4), DihedralGroup.r (1 : ZMod 4)⁆ =
          DihedralGroup.r (2 : ZMod 4) := by decide
      rw [← hcomm]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    intro x hx
    rw [hZ_mem] at hx
    rcases hx with rfl | rfl
    · exact Subgroup.one_mem _
    · exact hr2
  have hcomm_eq : commutator (DihedralGroup 4) = Z := le_antisymm hle hge
  have hcardZ : Nat.card Z = 2 := by
    have hZ_eq : (Z : Set (DihedralGroup 4)) = {DihedralGroup.r 0, DihedralGroup.r 2} := by
      ext x; simpa using hZ_mem x
    rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, hZ_eq, Set.ncard_pair (by decide)]
  have hmul := Subgroup.card_mul_index Z
  rw [hcardZ, Nat.card_eq_fintype_card, DihedralGroup.card] at hmul
  change Nat.card (DihedralGroup 4 ⧸ commutator (DihedralGroup 4)) = 4
  rw [hcomm_eq, ← Subgroup.index]
  omega

/-- Transfer the cardinality of the abelianization across a group isomorphism. -/
theorem natCard_abelianization_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nat.card (Abelianization G) = Nat.card (Abelianization H) := by
  let φ : Abelianization G ≃* Abelianization H :=
    { toFun := Abelianization.map e.toMonoidHom
      invFun := Abelianization.map e.symm.toMonoidHom
      left_inv := fun x ↦ by
        induction x using QuotientGroup.induction_on with
        | H g => exact congrArg (Abelianization.of) (e.symm_apply_apply g)
      right_inv := fun x ↦ by
        induction x using QuotientGroup.induction_on with
        | H h => exact congrArg (Abelianization.of) (e.apply_symm_apply h)
      map_mul' := map_mul _ }
  exact Nat.card_congr φ.toEquiv

/-- The unique subgroup of `DihedralGroup 3` of order `3` is `dihedralRotations 3`. -/
theorem eq_dihedralRotations_of_card_eq_three {H : Subgroup (DihedralGroup 3)}
    (hH : Nat.card H = 3) : H = TauCeti.dihedralRotations 3 := by
  have hle : H ≤ TauCeti.dihedralRotations 3 := by
    intro x hx
    cases x with
    | r i =>
      show TauCeti.dihedralReflectionParity 3 (DihedralGroup.r i) = 1
      rfl
    | sr i =>
      exfalso
      have hord : orderOf (⟨DihedralGroup.sr i, hx⟩ : H) ∣ Nat.card H :=
        orderOf_dvd_natCard _
      have hsr2 : orderOf (⟨DihedralGroup.sr i, hx⟩ : H) = 2 := by
        rw [Subgroup.orderOf_mk, orderOf_eq_iff (by decide)]
        exact ⟨by fin_cases i <;> decide, fun m hm0 hm2 ↦ by
          interval_cases m; fin_cases i <;> decide⟩
      rw [hsr2, hH] at hord
      omega
  have hcardR : (TauCeti.dihedralRotations 3 : Set (DihedralGroup 3)).ncard = 3 := by
    rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe, TauCeti.card_dihedralRotations]
  have hcardH : (H : Set (DihedralGroup 3)).ncard = 3 := by
    rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe, hH]
  exact SetLike.coe_injective (Set.eq_of_subset_of_ncard_le hle (by omega) (Set.toFinite _))

/-- In a `D₆`-Galois extension `L/ℚ`, any two quadratic subfields coincide. -/
theorem eq_of_finrank_eq_two_of_gal_dihedralGroup3 {L : Type*} [Field L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] [IsGalois ℚ L] (eGal : Gal(L/ℚ) ≃* DihedralGroup 3)
    {K₁ K₂ : IntermediateField ℚ L}
    (h1 : Module.finrank ℚ K₁ = 2) (h2 : Module.finrank ℚ K₂ = 2) :
    K₁ = K₂ := by
  have hL : Module.finrank ℚ L = 6 := by
    rw [← IsGalois.card_aut_eq_finrank ℚ L, Nat.card_congr eGal.toEquiv,
      Nat.card_eq_fintype_card, DihedralGroup.card]
  have hcard : ∀ K : IntermediateField ℚ L, Module.finrank ℚ K = 2 →
      Nat.card (K.fixingSubgroup.map eGal.toMonoidHom) = 3 := by
    intro K hK
    have hK3 : Module.finrank K L = 3 := by
      have ht := Module.finrank_mul_finrank ℚ K L
      rw [hK, hL] at ht
      omega
    have : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
    have hfix : Nat.card K.fixingSubgroup = 3 := by
      rw [Nat.card_congr (IntermediateField.fixingSubgroupEquiv K).toEquiv,
        IsGalois.card_aut_eq_finrank K L, hK3]
    refine (Nat.card_congr (Equiv.ofBijective
      (fun x : K.fixingSubgroup ↦ (⟨eGal x.1, ⟨x.1, x.2, rfl⟩⟩ :
        K.fixingSubgroup.map eGal.toMonoidHom))
      ⟨fun a b hab ↦ Subtype.ext (eGal.injective (congrArg Subtype.val hab)),
       fun ⟨y, x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩)).symm.trans hfix
  have hmap : K₁.fixingSubgroup.map eGal.toMonoidHom = K₂.fixingSubgroup.map eGal.toMonoidHom :=
    (eq_dihedralRotations_of_card_eq_three (hcard K₁ h1)).trans
      (eq_dihedralRotations_of_card_eq_three (hcard K₂ h2)).symm
  have hfix : K₁.fixingSubgroup = K₂.fixingSubgroup := by
    ext σ
    constructor <;> intro hσ
    · have hmem : eGal σ ∈ K₂.fixingSubgroup.map eGal.toMonoidHom :=
        hmap ▸ ⟨σ, hσ, rfl⟩
      obtain ⟨τ, hτ, hστ⟩ := hmem
      exact eGal.injective hστ ▸ hτ
    · have hmem : eGal σ ∈ K₁.fixingSubgroup.map eGal.toMonoidHom :=
        hmap.symm ▸ ⟨σ, hσ, rfl⟩
      obtain ⟨τ, hτ, hστ⟩ := hmem
      exact eGal.injective hστ ▸ hτ
  rw [← IsGalois.fixedField_fixingSubgroup K₁, ← IsGalois.fixedField_fixingSubgroup K₂, hfix]

end Aux.ch8_x61_dihedral

namespace Aux.ch8_x61_cubic23

/-! ### The polynomial `X³ - X² + 1` -/

/-- The defining cubic polynomial `X³ - X² + 1` over `ℚ`. -/
noncomputable abbrev f23 : ℚ[X] := X ^ 3 - X ^ 2 + 1

/-- The integral defining polynomial `X³ - X² + 1` over `ℤ`. -/
noncomputable abbrev f23Int : ℤ[X] := X ^ 3 - X ^ 2 + 1

private theorem f23_monic : f23.Monic := by
  change (X ^ 3 - X ^ 2 + 1 : ℚ[X]).Monic
  monicity!

private theorem f23Int_monic : f23Int.Monic := by
  change (X ^ 3 - X ^ 2 + 1 : ℤ[X]).Monic
  monicity!

private theorem f23_natDegree : f23.natDegree = 3 := by
  change (X ^ 3 - X ^ 2 + 1 : ℚ[X]).natDegree = 3
  compute_degree <;> norm_num [coeff_one]

private theorem f23Int_natDegree : f23Int.natDegree = 3 := by
  change (X ^ 3 - X ^ 2 + 1 : ℤ[X]).natDegree = 3
  compute_degree <;> norm_num [coeff_one]

private theorem f23_discr : f23.discr = -23 := by
  change (X ^ 3 - X ^ 2 + 1 : ℚ[X]).discr = -23
  rw [Polynomial.discr_of_degree_eq_three (by compute_degree <;> norm_num [coeff_one])]
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_one]
  norm_num

private theorem f23_irreducible : Irreducible f23 := by
  have h := Monic.irreducible_map_of_natDegree_eq_three (K := ℚ) (g := f23Int)
    f23Int_monic f23Int_natDegree fun m hm ↦ by
      have h2 := congrArg (Int.cast : ℤ → ZMod 2) hm
      push_cast [eval_add, eval_sub, eval_pow, eval_X, eval_one] at h2
      generalize (m : ZMod 2) = y at h2
      revert y
      decide
  simpa [f23, f23Int] using h

private theorem f23_separable : f23.Separable := f23_irreducible.separable

private theorem f23_hasGaloisLabel :
    TauCeti.HasGaloisLabel f23 (⟨1, by simp⟩ : TauCeti.TransitiveGroupIndex 3) :=
  (TauCeti.hasGaloisLabel_three_one_iff (by simp)).mpr
    ⟨f23_irreducible, f23_natDegree, by
      rw [f23_discr]
      rintro ⟨r, hr⟩
      nlinarith [mul_self_nonneg r]⟩

/-! ### Class number upper bound for `ℚ(√-23)` via Minkowski's bound -/

private theorem neg23_not_isSquare : ¬ IsSquare (-23 : ℤ) := by
  rintro ⟨r, hr⟩
  nlinarith [mul_self_nonneg r]

private theorem neg23_rat_not_isSquare : ¬ IsSquare ((-23 : ℤ) : ℚ) := by
  rintro ⟨r, hr⟩
  norm_num at hr
  nlinarith [mul_self_nonneg r]

private theorem neg23_squarefree : Squarefree (-23 : ℤ) :=
  Int.squarefree_natAbs.mp (by norm_num : Nat.Prime 23).squarefree

/-- In a quadratic number field, any two prime ideals of the same prime norm `p` either coincide
or have product `(p)`. -/
private theorem eq_or_mul_eq_span_of_absNorm_eq_prime {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) {p : ℕ} (hp : p.Prime)
    {P Q : Ideal (𝓞 K)} (hP : P.absNorm = p) (hQ : Q.absNorm = p) :
    P = Q ∨ P * Q = Ideal.span {(p : 𝓞 K)} := by
  have hPprime : P.IsPrime := Ideal.isPrime_of_irreducible_absNorm (hP ▸ Nat.prime_iff.mp hp |>.irreducible)
  have hQprime : Q.IsPrime := Ideal.isPrime_of_irreducible_absNorm (hQ ▸ Nat.prime_iff.mp hp |>.irreducible)
  have hPbot : P ≠ ⊥ := fun h ↦ hp.ne_zero (by simpa [h] using hP.symm)
  have hQbot : Q ≠ ⊥ := fun h ↦ hp.ne_zero (by simpa [h] using hQ.symm)
  have hPmax : P.IsMaximal := Ideal.IsPrime.isMaximal hPprime hPbot
  have hQmax : Q.IsMaximal := Ideal.IsPrime.isMaximal hQprime hQbot
  by_cases hPQ : P = Q
  · exact Or.inl hPQ
  · right
    have hpP : Ideal.span {(p : 𝓞 K)} ≤ P := by
      rw [← hP]; exact Ideal.span_singleton_absNorm_le P
    have hpQ : Ideal.span {(p : 𝓞 K)} ≤ Q := by
      rw [← hQ]; exact Ideal.span_singleton_absNorm_le Q
    have hcop : IsCoprime P Q := Ideal.isCoprime_iff_sup_eq.mpr
      (Ideal.IsMaximal.coprime_of_ne hPmax hQmax hPQ)
    have hle : Ideal.span {(p : 𝓞 K)} ≤ P * Q := by
      rw [Ideal.mul_eq_inf_of_isCoprime hcop]
      exact le_inf hpP hpQ
    obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle
    have hnorm_span : (Ideal.span {(p : 𝓞 K)}).absNorm = p ^ 2 := by
      rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank K, hK]
    have hnormJ : J.absNorm = 1 := by
      have hmul := congrArg Ideal.absNorm hJ
      rw [hnorm_span, map_mul, map_mul, hP, hQ, ← pow_two] at hmul
      have hp2 : 0 < p ^ 2 := pow_pos hp.pos 2
      exact Nat.eq_of_mul_eq_mul_left hp2 (hmul.symm.trans (mul_one _).symm)
    rw [Ideal.absNorm_eq_one_iff.mp hnormJ, Ideal.mul_top] at hJ
    exact hJ.symm

/-- The class number of `ℚ(√-23)` is at most `3`. -/
private theorem classNumber_quadNeg23_le_three :
    let _ : Fact (¬ IsSquare ((-23 : ℤ) : ℚ)) := ⟨neg23_rat_not_isSquare⟩
    NumberField.classNumber (QuadraticAlgebra ℚ ((-23 : ℤ) : ℚ) 0) ≤ 3 := by
  classical
  have _ : Fact (¬ IsSquare (-23 : ℤ)) := ⟨neg23_not_isSquare⟩
  have _ : Fact (¬ IsSquare ((-23 : ℤ) : ℚ)) := ⟨neg23_rat_not_isSquare⟩
  let K₀ := QuadraticAlgebra ℚ ((-23 : ℤ) : ℚ) 0
  have hfin : Module.finrank ℚ K₀ = 2 := QuadraticAlgebra.finrank_eq_two ((-23 : ℤ) : ℚ) 0
  have hdisc : NumberField.discr K₀ = -23 :=
    QuadraticAlgebra.discr_eq_of_mod_four_eq_one (d := -23) neg23_squarefree (by norm_num)
  have _ : IsTotallyComplex K₀ :=
    QuadraticAlgebra.isTotallyComplex_iff.mpr (by norm_num)
  have hcomplex : InfinitePlace.nrComplexPlaces K₀ = 1 :=
    InfinitePlace.nrComplexPlaces_eq_one_of_finrank_eq_two hfin
  -- Minkowski bound `< 4`.
  have hM : (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K₀ *
      ((Module.finrank ℚ K₀).factorial / (Module.finrank ℚ K₀) ^ (Module.finrank ℚ K₀) *
        Real.sqrt |(NumberField.discr K₀ : ℝ)|) < 4 := by
    have hsqrt : Real.sqrt 23 < 5 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    rw [hcomplex, hfin, hdisc]
    norm_num [abs_of_nonneg]
    calc 4 / Real.pi * (1 / 2 * Real.sqrt 23) = 2 * Real.sqrt 23 / Real.pi := by ring
      _ < 4 := by
        rw [div_lt_iff₀ Real.pi_pos]
        nlinarith [Real.pi_gt_three]
  -- Construct `α = (1 + √-23) / 2` of norm `6 = 2 * 3`, factoring `(α) = P₂ * P₃`.
  let eH := QuadraticAlgebra.ringOfIntegersEquivHalf (d := -23) neg23_squarefree (by norm_num)
  let α : 𝓞 K₀ := eH.symm ⟨0, 1⟩
  have hnormα : Algebra.norm ℤ α = 6 := by
    have h := QuadraticAlgebra.norm_ringOfIntegersEquivHalf_symm (d := -23)
      neg23_squarefree (by norm_num) ⟨0, 1⟩
    norm_num at h
    exact h
  have habsα : (Ideal.span {α}).absNorm = 6 := by
    rw [Ideal.absNorm_span_singleton, hnormα]
    rfl
  obtain ⟨P₂, hP₂max, hP₂under, hP₂dvd⟩ :=
    Ideal.exists_isMaximal_dvd_of_dvd_absNorm (p := (2 : ℤ))
      (Int.prime_iff_natAbs_prime.mpr Nat.prime_two) (Ideal.span {α}) (by rw [habsα]; norm_num)
  have hP₂norm : P₂.absNorm = 2 := by
    have hdvd6 : P₂.absNorm ∣ 6 := by
      rw [← habsα]
      exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hP₂dvd)
    have h2mem : ((2 : ℕ) : 𝓞 K₀) ∈ P₂ := by
      have h : (2 : ℤ) ∈ P₂.under ℤ := by rw [hP₂under]; exact Ideal.mem_span_singleton_self 2
      simpa using h
    have hP₂dvd4 : P₂.absNorm ∣ 4 := by
      have hle : Ideal.span {((2 : ℕ) : 𝓞 K₀)} ≤ P₂ :=
        (Ideal.span_singleton_le_iff_mem P₂).mpr h2mem
      have hd := Ideal.absNorm_dvd_absNorm_of_le hle
      rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank K₀, hfin] at hd
      exact hd
    have hgt1 : 1 < P₂.absNorm := by
      have hne1 : P₂.absNorm ≠ 1 := by
        rw [Ne, Ideal.absNorm_eq_one_iff]
        exact hP₂max.ne_top
      have hpos : 0 < P₂.absNorm := by
        have hne0 : P₂.absNorm ≠ 0 := by
          intro hz
          rw [hz, zero_dvd_iff] at hdvd6
          omega
        omega
      omega
    have hgcd : P₂.absNorm ∣ Nat.gcd 6 4 := Nat.dvd_gcd hdvd6 hP₂dvd4
    have hle2 : P₂.absNorm ≤ 2 := Nat.le_of_dvd (by decide) hgcd
    omega
  obtain ⟨P₃, hα_eq⟩ := hP₂dvd
  have hP₃norm : P₃.absNorm = 3 := by
    have hmul := congrArg Ideal.absNorm hα_eq
    rw [habsα, map_mul, hP₂norm] at hmul
    omega
  have hP₂nzd : P₂ ∈ (Ideal (𝓞 K₀))⁰ :=
    Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by omega)
  have hP₃nzd : P₃ ∈ (Ideal (𝓞 K₀))⁰ :=
    Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by omega)
  let c₂ : ClassGroup (𝓞 K₀) := ClassGroup.mk0 ⟨P₂, hP₂nzd⟩
  have hc₃ : ClassGroup.mk0 ⟨P₃, hP₃nzd⟩ = c₂⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul]
    have hprod : (⟨P₂, hP₂nzd⟩ * ⟨P₃, hP₃nzd⟩ : (Ideal (𝓞 K₀))⁰) =
        ⟨Ideal.span {α}, Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by omega)⟩ :=
      Subtype.ext hα_eq.symm
    rw [hprod, ClassGroup.mk0_eq_one_iff]
    exact ⟨α, rfl⟩
  -- Every ideal class lies in `{1, c₂, c₂⁻¹}`.
  have hmem : ∀ C : ClassGroup (𝓞 K₀), C ∈ ({1, c₂, c₂⁻¹} : Finset (ClassGroup (𝓞 K₀))) := by
    intro C
    obtain ⟨I, hIC, hIle⟩ := NumberField.exists_ideal_in_class_of_norm_le C
    have hIlt : (I.1.absNorm : ℝ) < 4 := hIle.trans_lt hM
    have hIle3 : I.1.absNorm ≤ 3 := by
      have : I.1.absNorm < 4 := by exact_mod_cast hIlt
      omega
    have hIpos : 0 < I.1.absNorm := Ideal.absNorm_pos_of_nonZeroDivisors I
    have hmk : C = ClassGroup.mk0 I := hIC.symm
    rw [hmk]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases (by omega : I.1.absNorm = 1 ∨ I.1.absNorm = 2 ∨ I.1.absNorm = 3) with h1 | h2 | h3
    · left
      rw [ClassGroup.mk0_eq_one_iff, Ideal.absNorm_eq_one_iff.mp h1]
      exact ⟨1, by simp⟩
    · rcases eq_or_mul_eq_span_of_absNorm_eq_prime hfin Nat.prime_two h2 hP₂norm with heq | hmul
      · right; left
        exact congrArg ClassGroup.mk0 (Subtype.ext heq)
      · right; right
        apply eq_inv_of_mul_eq_one_left
        rw [← map_mul]
        have h2nzd : Ideal.span {((2 : ℕ) : 𝓞 K₀)} ∈ (Ideal (𝓞 K₀))⁰ :=
          Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by
            rw [Ideal.absNorm_span_natCast]; positivity)
        have hprod : I * ⟨P₂, hP₂nzd⟩ = ⟨Ideal.span {((2 : ℕ) : 𝓞 K₀)}, h2nzd⟩ :=
          Subtype.ext hmul
        rw [hprod, ClassGroup.mk0_eq_one_iff]
        exact ⟨((2 : ℕ) : 𝓞 K₀), rfl⟩
    · rcases eq_or_mul_eq_span_of_absNorm_eq_prime hfin Nat.prime_three h3 hP₃norm with heq | hmul
      · right; right
        rw [← hc₃]
        exact congrArg ClassGroup.mk0 (Subtype.ext heq)
      · right; left
        have hinv : ClassGroup.mk0 I = (ClassGroup.mk0 ⟨P₃, hP₃nzd⟩)⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          rw [← map_mul]
          have h3nzd : Ideal.span {((3 : ℕ) : 𝓞 K₀)} ∈ (Ideal (𝓞 K₀))⁰ :=
            Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by
              rw [Ideal.absNorm_span_natCast]; positivity)
          have hprod : I * ⟨P₃, hP₃nzd⟩ = ⟨Ideal.span {((3 : ℕ) : 𝓞 K₀)}, h3nzd⟩ :=
            Subtype.ext hmul
          rw [hprod, ClassGroup.mk0_eq_one_iff]
          exact ⟨((3 : ℕ) : 𝓞 K₀), rfl⟩
        rw [hinv, hc₃, inv_inv]
  change Fintype.card (ClassGroup (𝓞 K₀)) ≤ 3
  calc Fintype.card (ClassGroup (𝓞 K₀))
      = Finset.univ.card := by simp
    _ ≤ ({1, c₂, c₂⁻¹} : Finset (ClassGroup (𝓞 K₀))).card :=
        Finset.card_le_card fun C _ ↦ hmem C
    _ ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)

end Aux.ch8_x61_cubic23

/-! ### Main theorem for `X³ - X² + 1` -/

open Aux.ch8_x61_cond Aux.ch8_x61_dihedral Aux.ch8_x61_cubic23

/-- **`X61`** (unramified dihedral `D₆` extension and non-Galois cubic of discriminant `−23`) —
Marcus, Exercises 8.28–8.31 (pp. 175–176).

Let `E = ℚ(θ)` be generated by an algebraic integer `θ` with `minpoly ℤ θ = X³ - X² + 1`, and
let `L` be any splitting field of `X³ - X² + 1` over `ℚ`. Then:
1. `E/ℚ` is non-Galois of discriminant `−23`, yet `N_{E/ℚ}(C_E) = C_ℚ` and
   `abelianConductor ℚ E = 1`.
2. `L/ℚ` has dihedral Galois group `Gal(L/ℚ) ≃* D₆` (`DihedralGroup 3`) and conductor `(23)·∞`.
3. For the quadratic subfield `K ≃ ℚ(√-23)` inside `L`, `discr K = -23`, `classNumber K = 3`,
   `L/K` is an everywhere-unramified cyclic cubic extension (`abelianConductor K L = 1`), and
   `L` is the Hilbert class field of `K`. -/
theorem X61.dihedral_cubic23
    (K E L : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Field L] [NumberField L]
    [Algebra K L] [IsScalarTower ℚ K L]
    [Polynomial.IsSplittingField ℚ L (X ^ 3 - X ^ 2 + 1 : ℚ[X])]
    (hKdeg : Module.finrank ℚ K = 2)
    (θ : 𝓞 E) (hmin : minpoly ℤ θ = X ^ 3 - X ^ 2 + 1)
    (hgen : Algebra.adjoin ℚ {(θ : E)} = ⊤) :
    ¬ IsGalois ℚ E ∧
    NumberField.discr E = -23 ∧
    Nonempty (Gal(L/ℚ) ≃* DihedralGroup 3) ∧
    (ideleClassNormMap ℚ E :
      IdeleClassGroup (𝓞 E) E →* IdeleClassGroup (𝓞 ℚ) ℚ).range = ⊤ ∧
    abelianConductor ℚ E = Modulus.one ℚ ∧
    abelianConductor ℚ L = ratModulus 23 (by norm_num) ∧
    NumberField.discr K = -23 ∧
    NumberField.classNumber K = 3 ∧
    Module.finrank K L = 3 ∧
    IsAbelianGalois K L ∧
    abelianConductor K L = Modulus.one K ∧
    ∀ (ι : L →ₐ[K] SeparableClosure K), ι.fieldRange = hilbertClassField K := by
  classical
  -- Basic invariants of `E`.
  have hEdeg : Module.finrank ℚ E = 3 :=
    TauCeti.NumberField.Cubic23.finrank_eq_three hmin hgen
  have hEdiscr : NumberField.discr E = -23 :=
    TauCeti.NumberField.Cubic23.discr_eq_neg_twenty_three hmin hgen
  have hEnotGal : ¬ IsGalois ℚ E :=
    TauCeti.NumberField.Cubic23.not_isGalois hmin hgen
  -- Compare `L` with `f23.SplittingField` to get `IsGalois ℚ L`, `Gal(L/ℚ) ≃* D₆`, `[L : ℚ] = 6`.
  let eSplit : L ≃ₐ[ℚ] f23.SplittingField := Polynomial.IsSplittingField.algEquiv L f23
  have : IsGalois ℚ L := IsGalois.of_separable_splitting_field (p := f23) f23_separable
  obtain ⟨eGalS⟩ := nonempty_gal_mulEquiv_dihedralGroup3 f23_hasGaloisLabel
  let eGal : Gal(L/ℚ) ≃* DihedralGroup 3 := (galEquivOfAlgEquiv eSplit).trans eGalS
  have hLdeg : Module.finrank ℚ L = 6 := by
    rw [← IsGalois.card_aut_eq_finrank ℚ L, Nat.card_congr eGal.toEquiv,
      Nat.card_eq_fintype_card, DihedralGroup.card]
  have hcardAb : Nat.card (Abelianization Gal(L/ℚ)) = 2 := by
    rw [natCard_abelianization_of_mulEquiv eGal, natCard_abelianization_dihedralGroup3]
  -- Embed `E →ₐ[ℚ] L`.
  have hsplits : (f23.map (algebraMap ℚ L)).Splits :=
    Polynomial.IsSplittingField.splits L f23
  obtain ⟨αL, hαL⟩ := Polynomial.Splits.exists_eval_eq_zero hsplits (by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap ℚ L).injective]
    have hdeg := f23_natDegree
    rw [Polynomial.degree_eq_natDegree (by rintro h; simp [h] at hdeg), hdeg]
    decide)
  have hαL_aeval : aeval αL f23 = 0 := by simpa [aeval_def, Polynomial.eval_map] using hαL
  have hminQ : minpoly ℚ (θ : E) = f23 := by
    have h1 := minpoly.isIntegrallyClosed_eq_field_fractions (R := ℤ) ℚ E θ.isIntegral
    rw [hmin] at h1
    simpa [f23] using h1
  let pbE : PowerBasis ℚ E := PowerBasis.ofAdjoinEqTop' θ.isIntegral_coe.tower_top hgen
  have hpbE_gen : pbE.gen = (θ : E) :=
    PowerBasis.ofAdjoinEqTop'_gen θ.isIntegral_coe.tower_top hgen
  let fE : E →ₐ[ℚ] L := pbE.lift αL (by rw [hpbE_gen, hminQ]; exact hαL_aeval)
  -- Identify `K` with `K₀ = ℚ(√-23)` using the uniqueness of the quadratic subfield of `L`.
  obtain ⟨eRoots⟩ := Polynomial.nonempty_rootSet_equiv_fin f23_separable hsplits
  let δ : L := TauCeti.discrSqrt eRoots.symm
  have hδsq : δ ^ 2 = algebraMap ℚ L ((-23 : ℤ) : ℚ) := by
    have h := f23_monic.discrSqrt_sq eRoots.symm
    rw [f23_discr] at h
    simpa using h
  let K₁ : IntermediateField ℚ L := IntermediateField.adjoin ℚ {δ}
  have _ : Fact (¬ IsSquare (-23 : ℤ)) := ⟨neg23_not_isSquare⟩
  have _ : Fact (¬ IsSquare ((-23 : ℤ) : ℚ)) := ⟨neg23_rat_not_isSquare⟩
  let K₀ := QuadraticAlgebra ℚ ((-23 : ℤ) : ℚ) 0
  let δK₁ : K₁ := ⟨δ, IntermediateField.mem_adjoin_simple_self ℚ δ⟩
  have hδK₁sq : δK₁ ^ 2 = algebraMap ℚ K₁ ((-23 : ℤ) : ℚ) := by
    apply Subtype.ext
    change δ ^ 2 = algebraMap ℚ L ((-23 : ℤ) : ℚ)
    exact hδsq
  let φK₁ : K₀ →ₐ[ℚ] K₁ :=
    QuadraticAlgebra.lift ⟨δK₁, by rw [← sq, hδK₁sq]; simp⟩
  have hφK₁_surj : Function.Surjective φK₁ := by
    have hsub : IntermediateField.adjoin ℚ {δ} ≤ (K₁.val.comp φK₁).fieldRange := by
      rw [IntermediateField.adjoin_simple_le_iff]
      refine ⟨QuadraticAlgebra.omega, ?_⟩
      have hω : φK₁ QuadraticAlgebra.omega = δK₁ :=
        congrArg Subtype.val (QuadraticAlgebra.lift.symm_apply_apply ⟨δK₁, by rw [← sq, hδK₁sq]; simp⟩)
      exact congrArg Subtype.val hω
    intro x
    obtain ⟨y, hy⟩ := hsub x.2
    exact ⟨y, Subtype.ext hy⟩
  let eK₁ : K₀ ≃ₐ[ℚ] K₁ := AlgEquiv.ofBijective φK₁ ⟨φK₁.injective, hφK₁_surj⟩
  have hK₁deg : Module.finrank ℚ K₁ = 2 := by
    rw [← eK₁.toLinearEquiv.finrank_eq]
    exact QuadraticAlgebra.finrank_eq_two ((-23 : ℤ) : ℚ) 0
  let fK : K →ₐ[ℚ] L := IsScalarTower.toAlgHom ℚ K L
  have hK₂deg : Module.finrank ℚ fK.fieldRange = 2 := by
    rw [← fK.equivFieldRange.toLinearEquiv.finrank_eq, hKdeg]
  have hK₁_eq_K₂ : K₁ = fK.fieldRange :=
    eq_of_finrank_eq_two_of_gal_dihedralGroup3 eGal hK₁deg hK₂deg
  let eK : K₀ ≃ₐ[ℚ] K :=
    (eK₁.trans (IntermediateField.equivOfEq hK₁_eq_K₂)).trans fK.equivFieldRange.symm
  have hKdiscr : NumberField.discr K = -23 := by
    rw [← NumberField.discr_eq_discr_of_ringEquiv (f := eK.toRingEquiv)]
    exact QuadraticAlgebra.discr_eq_of_mod_four_eq_one (d := -23) neg23_squarefree (by norm_num)
  have hKhle : NumberField.classNumber K ≤ 3 := by
    rw [← RingEquiv.classNumber_eq eK.toRingEquiv]
    exact classNumber_quadNeg23_le_three
  -- `K/ℚ` is abelian Galois of degree 2; `L/K` is abelian Galois of degree 3.
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hKdeg⟩
  have : IsGalois ℚ K := Algebra.IsQuadraticExtension.isGalois ℚ K
  have hKcyc : IsCyclic Gal(K/ℚ) := isCyclic_of_prime_card (p := 2) (hp := ⟨Nat.prime_two⟩)
    ((IsGalois.card_aut_eq_finrank ℚ K).trans hKdeg)
  have : IsAbelianGalois ℚ K := ⟨⟩
  have hLKdeg : Module.finrank K L = 3 := by
    have ht := Module.finrank_mul_finrank ℚ K L
    rw [hKdeg, hLdeg] at ht
    omega
  have : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  have hLKcyc : IsCyclic Gal(L/K) := isCyclic_of_prime_card (p := 3) (hp := ⟨Nat.prime_three⟩)
    ((IsGalois.card_aut_eq_finrank K L).trans hLKdeg)
  have : IsAbelianGalois K L := ⟨⟩
  -- Non-Galois norm surjectivity and conductors over `ℚ`.
  have hEnorm := range_ideleClassNormMap_eq_top_of_coprime_degree fE fK
    (by rw [hcardAb, hKdeg]) (by rw [hEdeg, hKdeg]; decide)
  have hLcond_eq := (range_ideleClassNormMap_eq_of_card_abelianization fK
    (by rw [hcardAb, hKdeg])).2
  have hKcond : abelianConductor ℚ K = ratModulus 23 (by norm_num) := by
    have hq := (X61.quadratic_conductor K hKdeg).2.1 (by rw [hKdiscr]; norm_num)
    simpa [hKdiscr] using hq
  have hLcond : abelianConductor ℚ L = ratModulus 23 (by norm_num) :=
    hLcond_eq.trans hKcond
  -- Prove `L/K` is everywhere unramified.
  have : IsUnramifiedAtInfinitePlaces K L :=
    IsUnramifiedAtInfinitePlaces_of_odd_finrank (by rw [hLKdeg]; decide)
  -- `θL` is an integral root of `f23` in `L` generating `L` over `K`.
  let θL : 𝓞 L := ⟨αL, by
    refine ⟨f23Int, f23Int_monic, ?_⟩
    simpa [f23, f23Int, aeval_def] using hαL_aeval⟩
  have hαL_eq : αL ^ 3 - αL ^ 2 + 1 = 0 := by simpa [f23] using hαL_aeval
  have hθL_root : θL ^ 3 - θL ^ 2 + 1 = 0 := by
    apply RingOfIntegers.coe_injective
    simp only [map_add, map_sub, map_pow, map_one, map_zero]
    exact hαL_eq
  have hθL_notMem_K : (θL : L) ∉ Set.range (algebraMap K L) := by
    rintro ⟨x, hx⟩
    let gE : E →ₐ[ℚ] K :=
      pbE.lift x (by
        rw [hpbE_gen, hminQ]
        apply (algebraMap K L).injective
        have hcomp : algebraMap K L (aeval x f23) = aeval (algebraMap K L x) f23 := by
          simp [f23]
        rw [hcomp, hx, map_zero]
        exact hαL_aeval)
    have hdiv : Module.finrank ℚ E ∣ Module.finrank ℚ K := by
      let _ : Algebra E K := gE.toAlgebra
      have : IsScalarTower ℚ E K := IsScalarTower.of_algebraMap_eq fun q ↦ (gE.commutes q).symm
      exact ⟨Module.finrank E K, (Module.finrank_mul_finrank ℚ E K).symm⟩
    rw [hEdeg, hKdeg] at hdiv
    norm_num at hdiv
  have hθL_gen : Algebra.adjoin K {algebraMap (𝓞 L) L θL} = ⊤ := by
    have hI : IntermediateField.adjoin K {(θL : L)} = ⊤ := by
      have := IntermediateField.isSimpleOrder_of_finrank_prime K L
        (show Nat.Prime (Module.finrank K L) by rw [hLKdeg]; exact Nat.prime_three)
      rcases eq_bot_or_eq_top (IntermediateField.adjoin K {(θL : L)}) with hbot | htop
      · exfalso
        have hmem : (θL : L) ∈ (⊥ : IntermediateField K L) := by
          rw [← hbot]
          exact IntermediateField.mem_adjoin_simple_self K (θL : L)
        obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp hmem
        exact hθL_notMem_K ⟨x, hx⟩
      · exact htop
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic _)]
    exact congrArg IntermediateField.toSubalgebra hI
  -- Bezout identity puts `23 ∈ differentIdeal (𝓞 K) (𝓞 L)`.
  have h23_diff : (23 : 𝓞 L) ∈ differentIdeal (𝓞 K) (𝓞 L) := by
    let p : (𝓞 K)[X] := X ^ 3 - X ^ 2 + 1
    have hp0 : aeval θL p = 0 := by simpa [p] using hθL_root
    have hderiv : aeval θL (derivative p) ∈ differentIdeal (𝓞 K) (𝓞 L) :=
      TauCeti.aeval_derivative_mem_differentIdeal_of_aeval_eq_zero (K := K) (L := L) hθL_gen hp0
    have hderiv_val : aeval θL (derivative p) = 3 * θL ^ 2 - 2 * θL := by
      simp only [p, derivative_add, derivative_X_pow, derivative_one, add_zero,
        map_sub, map_mul, map_pow, aeval_X, map_natCast]
      norm_num
    rw [hderiv_val] at hderiv
    have hbez : (-2 * θL ^ 2 - 7 * θL + 3) * (3 * θL ^ 2 - 2 * θL) = (23 : 𝓞 L) := by
      linear_combination -(6 * θL + 23) * hθL_root
    rw [← hbez]
    exact Ideal.mul_mem_left _ _ hderiv
  -- Every finite prime `w` of `𝓞 L` is unramified over `𝓞 K`.
  have hfin_unram : ∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := by
    intro w
    by_cases h23w : (23 : 𝓞 L) ∈ w.asIdeal
    · -- Above `23`: compare `e(w | 23)` via `E ⊆ L` (at most `2`) and `K ⊆ L` (divisible by `2`).
      have : w.asIdeal.IsPrime := w.isPrime
      have : (Ideal.span {(23 : ℤ)} : Ideal ℤ).IsPrime :=
        (Ideal.span_singleton_prime (by norm_num)).mpr
          (Int.prime_iff_natAbs_prime.mpr (by decide))
      have : (Ideal.span {(23 : ℤ)} : Ideal ℤ).IsMaximal :=
        Ideal.IsPrime.isMaximal inferInstance (by norm_num)
      have hw_over23 : w.asIdeal.LiesOver (Ideal.span {(23 : ℤ)}) := by
        rw [Ideal.liesOver_iff]
        have hle : Ideal.span {(23 : ℤ)} ≤ Ideal.comap (algebraMap ℤ (𝓞 L)) w.asIdeal :=
          (Ideal.span_singleton_le_iff_mem _).mpr (by simpa using h23w)
        have hcomap_ne : Ideal.comap (algebraMap ℤ (𝓞 L)) w.asIdeal ≠ ⊤ :=
          Ideal.IsPrime.ne_top (Ideal.comap_isPrime _ _)
        exact Ideal.IsMaximal.eq_of_le inferInstance hcomap_ne hle
      -- In `K/ℚ`, the prime `P = w ∩ 𝓞 K` lies over `(23)` and has `e(P | 23) = 2`.
      let P : Ideal (𝓞 K) := w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L))
      have : P.IsPrime := Ideal.comap_isPrime _ _
      have : w.asIdeal.LiesOver P := ⟨rfl⟩
      have : P.LiesOver (Ideal.span {(23 : ℤ)}) := by
        rw [Ideal.liesOver_iff]
        change Ideal.span {(23 : ℤ)} = Ideal.comap (algebraMap ℤ (𝓞 K))
          (Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) w.asIdeal)
        rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq ℤ (𝓞 K) (𝓞 L)]
        exact hw_over23.over
      have h23ramK : 23 ∈ NumberField.ramifiedPrimes K := by
        rw [NumberField.mem_ramifiedPrimes_iff_dvd_discr (K := K) (by decide), hKdiscr]
        norm_num
      have hP_e : P.ramificationIdx ℤ = 2 :=
        NumberField.ramificationIdx_eq_two_of_mem_ramifiedPrimes hKdeg h23ramK P
      -- In `E ⊆ L`, `primeFifteen` lies over `(23)` with `e = 1`, so any prime `Q₀` of `𝓞 L`
      -- above `primeFifteen` has `e(Q₀ | 23) ≤ [L : E] = 2`.
      let _ : Algebra E L := fE.toAlgebra
      have : IsScalarTower ℚ E L := IsScalarTower.of_algebraMap_eq fun q ↦ (fE.commutes q).symm
      have hLEdeg : Module.finrank E L = 2 := by
        have ht := Module.finrank_mul_finrank ℚ E L
        rw [hEdeg, hLdeg] at ht
        omega
      let 𝔭₁₅ : Ideal (𝓞 E) := TauCeti.NumberField.Cubic23.primeFifteen (θ := θ)
      have : 𝔭₁₅.IsPrime := TauCeti.NumberField.Cubic23.isPrime_primeFifteen hmin hgen
      have : 𝔭₁₅.LiesOver (Ideal.span {(23 : ℤ)}) :=
        TauCeti.NumberField.Cubic23.liesOver_primeFifteen hmin hgen
      have h15_e : 𝔭₁₅.ramificationIdx ℤ = 1 :=
        TauCeti.NumberField.Cubic23.primeFifteen_ramificationIdx hmin hgen
      have h15_bot : 𝔭₁₅ ≠ ⊥ :=
        Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(23 : ℤ)}) (by norm_num) 𝔭₁₅
      have : 𝔭₁₅.IsMaximal := Ideal.IsPrime.isMaximal inferInstance h15_bot
      obtain ⟨Q₀, -, hQ₀prime, hQ₀under⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 L) 𝔭₁₅ ⊥ (by simp)
      have : Q₀.IsPrime := hQ₀prime
      have hQ₀over : Q₀.LiesOver 𝔭₁₅ := ⟨hQ₀under.symm⟩
      have : Q₀.LiesOver (Ideal.span {(23 : ℤ)}) := Ideal.LiesOver.trans Q₀ 𝔭₁₅ _
      have hQ₀_le_E : Q₀.ramificationIdx (𝓞 E) ≤ 2 := by
        have hsum := Ideal.sum_ramification_inertia_eq_finrank 𝔭₁₅ (𝓞 L)
        rw [← IsFractionRing.finrank_eq (𝓞 E) E (𝓞 L) L, hLEdeg] at hsum
        let q₀ : 𝔭₁₅.primesOver (𝓞 L) := ⟨Q₀, hQ₀prime, hQ₀over⟩
        have hle_sum : q₀.1.ramificationIdx (𝓞 E) * q₀.1.inertiaDeg (𝓞 E) ≤
            ∑ q : 𝔭₁₅.primesOver (𝓞 L), q.1.ramificationIdx (𝓞 E) * q.1.inertiaDeg (𝓞 E) :=
          Finset.single_le_sum
            (f := fun q : 𝔭₁₅.primesOver (𝓞 L) ↦ q.1.ramificationIdx (𝓞 E) * q.1.inertiaDeg (𝓞 E))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q₀)
        have hfpos : 0 < Q₀.inertiaDeg (𝓞 E) := Ideal.inertiaDeg_pos Q₀ (𝓞 E)
        nlinarith
      have hQ₀_e : Q₀.ramificationIdx ℤ ≤ 2 := by
        rw [Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 E) (T := 𝓞 L) 𝔭₁₅ Q₀, h15_e, one_mul]
        exact hQ₀_le_E
      -- Because `L/ℚ` is Galois, `w` and `Q₀` have the same ramification index over `ℤ`.
      have hw_eq_Q₀ : w.asIdeal.ramificationIdx ℤ = Q₀.ramificationIdx ℤ :=
        Ideal.ramificationIdx_eq_of_isGaloisGroup (Ideal.span {(23 : ℤ)}) w.asIdeal Q₀ Gal(L/ℚ)
      -- Tower `ℤ ⊆ 𝓞 K ⊆ 𝓞 L`: `2 * e(w | P) = e(w | 23) ≤ 2`, so `e(w | P) = 1`.
      have hwtower : w.asIdeal.ramificationIdx ℤ =
          P.ramificationIdx ℤ * w.asIdeal.ramificationIdx (𝓞 K) :=
        Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 K) (T := 𝓞 L) P w.asIdeal
      have hwpos : 0 < w.asIdeal.ramificationIdx (𝓞 K) :=
        Ideal.ramificationIdx_pos (𝓞 K) w.asIdeal
      have hwe1 : w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
        rw [hP_e] at hwtower
        omega
      exact Ideal.ramificationIdx_eq_one_iff.mp hwe1
    · -- Away from `23`: `23 ∈ differentIdeal (𝓞 K) (𝓞 L)` rules out `w ∣ differentIdeal`.
      by_contra hram
      exact h23w (Ideal.le_of_dvd (dvd_differentIdeal_iff.mpr hram) h23_diff)
  -- Conclude `abelianConductor K L = 1`, `3 ≤ classNumber K`, hence `classNumber K = 3` and
  -- `ι.fieldRange = hilbertClassField K`.
  have hcondKL : abelianConductor K L = Modulus.one K := by
    apply Modulus.eq_one_of_dvd_one
    rw [← isAdmissibleModulus_iff_abelianConductor_dvd, isAdmissibleModulus_one_iff]
    exact ⟨hfin_unram, inferInstance⟩
  have hKh_eq : NumberField.classNumber K = 3 := by
    have hadm : IsAdmissibleModulus K L (Modulus.one K) := by
      rw [isAdmissibleModulus_one_iff]
      exact ⟨hfin_unram, inferInstance⟩
    have hsurj : Function.Surjective (rayClassArtinMap (K := K) (L := L) (Modulus.one K) hadm) :=
      rayClassArtinMap_surjective hadm
    have h3le : 3 ≤ NumberField.classNumber K := by
      have hle := Nat.card_le_card_of_surjective _ hsurj
      rw [IsGalois.card_aut_eq_finrank K L, hLKdeg,
        Nat.card_congr (oneEquivClassGroup (K := K)).toEquiv, Nat.card_eq_fintype_card] at hle
      exact hle
    omega
  refine ⟨hEnotGal, hEdiscr, ⟨eGal⟩, hEnorm.1, hEnorm.2, hLcond,
    hKdiscr, hKh_eq, hLKdeg, inferInstance, hcondKL, fun ι ↦ ?_⟩
  exact fieldRange_eq_hilbertClassField_of_unramified_of_finrank_eq_classNumber ι
    hfin_unram inferInstance (hLKdeg.trans hKh_eq.symm)

end Marcus
