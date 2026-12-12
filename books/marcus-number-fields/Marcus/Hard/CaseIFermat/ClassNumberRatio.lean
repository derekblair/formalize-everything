import Mathlib
import TauCeti.RingTheory.ClassGroup.RelNorm
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Reciprocity
import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.Chebotarev.SplitsCompletely
import Marcus.Hard.CaseIFermat.UnitIndex

/-!
# Marcus, Chapter 7: `h⁺ ∣ h` for `ℚ(ζ_p)` (X50, part (i))

Kummer's factorization `h = h⁺ · h⁻` of the class number of the `p`-th cyclotomic field starts
with the divisibility of `h` by `h⁺`. The route formalized here is the surjectivity of the
relative norm on class groups `Cl(K) → Cl(K⁺)`, valid for any CM number field `K`.

The argument: write `F = K⁺`, let `H` be its Hilbert class field and `K'` the image of `K` in
an algebraic closure of `F`. Since `H/F` is unramified at the infinite places while `K'/F` is
ramified at all of them, `H ∩ K' = F` (`inter_eq_bot`); both are Galois, so by linear
disjointness the restriction `Gal(H·K'/F) → Gal(H/F) × Gal(K'/F)` is a bijection. For
`c ∈ Cl(F)` with Artin automorphism `σ`, lift `(σ, 1)` to `ρ`; a prime `𝔭` of `F` with Artin
class `[ρ]` in the compositum (Chebotarev density, `infinite_frobeniusPrimeSet`) has residue
degree `1` in `K'`, so `𝔭 = N(P)` for a prime `P` of `K`, and Artin class `σ` in `H`, so
`[𝔭] = c` in `Cl(F)` by Artin reciprocity.

* `Marcus.Aux.hard_fermat_classnumber.classGroupNorm_surjective`: the norm surjectivity.
* `Marcus.X50.classNumber_dvd`: `h(K⁺) ∣ h(K)` for `K = ℚ(ζ_p)`, `p` odd.
-/

open NumberField

namespace Marcus

section X50i

variable (K : Type) [Field K] [NumberField K]

section CM

open NumberField.IsCMField

variable [IsCMField K]

namespace Aux.hard_fermat_classnumber

/-- The maximal real subfield `K⁺` of `K`, as a type. -/
abbrev RealSub (K : Type) [Field K] [CharZero K] [IsCMField K] : Type :=
  ↥(maximalRealSubfield K)

/-- The algebraic closure of `K⁺` in which the compositum lives. -/
abbrev RealSubClosure (K : Type) [Field K] [CharZero K] [IsCMField K] : Type :=
  SeparableClosure (RealSub K)

/-- The separable closure of a number field is algebraically closed (characteristic zero). -/
instance : IsAlgClosed (RealSubClosure K) :=
  IsSepClosed.isAlgClosed_of_perfectField (RealSubClosure K)

/-- Synthesis of torsion-freeness over the coerced subfield `K⁺` times out; provide it. -/
private instance : Module.IsTorsionFree (RealSub K) K :=
  DivisionSemiring.to_moduleIsTorsionFree

/-- Synthesis of torsion-freeness over the coerced subfield `K⁺` times out; provide it. -/
private instance : Module.IsTorsionFree (RealSub K) (RealSubClosure K) :=
  DivisionSemiring.to_moduleIsTorsionFree

/-- The relative norm on class groups `Cl(K) → Cl(K⁺)`. -/
noncomputable def classGroupNorm :
    ClassGroup (𝓞 K) →* ClassGroup (𝓞 (RealSub K)) :=
  ClassGroup.relNorm (𝓞 (RealSub K))

open TauCeti.ClassFieldTheory
open TauCeti.GlobalNumberFields

/-- The embedding of `K` into the algebraic closure of `K⁺`. -/
noncomputable def cycloEmb : K →ₐ[RealSub K] RealSubClosure K := IsAlgClosed.lift

/-- `K` as an intermediate field of the closure. -/
noncomputable abbrev cycloRange : IntermediateField (RealSub K) (RealSubClosure K) :=
  (cycloEmb K).fieldRange

/-- The compositum of the Hilbert class field of `K⁺` with `K`. -/
noncomputable abbrev bigComp : IntermediateField (RealSub K) (RealSubClosure K) :=
  hilbertClassField (RealSub K) ⊔ cycloRange K

instance : Algebra.IsAlgebraic (RealSub K) ↥(cycloRange K) := by
  unfold cycloRange
  infer_instance

/-- `K'` is `K⁺`-isomorphic to `K`, hence has degree `2` over `K⁺`. -/
private lemma finrank_cycloRange : Module.finrank (RealSub K) ↥(cycloRange K) = 2 := by
  have h2 : Module.finrank (RealSub K) K = 2 :=
    Algebra.IsQuadraticExtension.finrank_eq_two (RealSub K) K
  rw [← h2]
  exact ((cycloEmb K).equivFieldRange.toLinearEquiv.finrank_eq).symm

/-- `K'/K⁺` is Galois. -/
instance : IsGalois (RealSub K) ↥(cycloRange K) := by
  have hG : IsGalois (RealSub K) K := inferInstance
  exact IsGalois.of_algEquiv (cycloEmb K).equivFieldRange

/-- `K'/K⁺` is ramified at some infinite place (in fact all): a place of `K'` coming from a
(complex) place of `K` lies over a real place of `K⁺`. -/
private lemma cycloRange_not_isUnramifiedAtInfinitePlaces :
    ¬ IsUnramifiedAtInfinitePlaces (RealSub K) ↥(cycloRange K) := by
  intro h
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  set e := (cycloEmb K).equivFieldRange with he
  set f := e.symm.toRingEquiv with hf
  have hcomp : (f : ↥(cycloRange K) →+* K).comp (algebraMap (RealSub K) ↥(cycloRange K)) =
      algebraMap (RealSub K) K :=
    RingHom.ext fun r ↦ e.symm.commutes r
  have hwc : (w.comap (f : ↥(cycloRange K) →+* K)).IsComplex := by
    rw [← InfinitePlace.not_isReal_iff_isComplex, InfinitePlace.isReal_comap_iff f]
    exact InfinitePlace.not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w)
  have hreal : ((w.comap (f : ↥(cycloRange K) →+* K)).comap
      (algebraMap (RealSub K) ↥(cycloRange K))).IsReal := by
    rw [← InfinitePlace.comap_comp, hcomp]
    exact IsTotallyReal.isReal _
  exact (InfinitePlace.isRamified_iff.mpr ⟨hwc, hreal⟩) (h.isUnramified _)

/-- If `K'` sits inside the Hilbert class field of `K⁺`, then `K'/K⁺` is unramified at the
infinite places (descent along the inclusion). The `SMul`/`Module` instances over the coerced
intermediate-field carriers are provided explicitly: synthesis loops on them otherwise. -/
private lemma isUnramifiedAtInfinitePlaces_cycloRange_of_le
    (hKL : cycloRange K ≤ hilbertClassField (RealSub K)) :
    IsUnramifiedAtInfinitePlaces (RealSub K) ↥(cycloRange K) := by
  let : Algebra ↥(cycloRange K) ↥(hilbertClassField (RealSub K)) :=
    (IntermediateField.inclusion hKL).toRingHom.toAlgebra
  let : SMul ↥(cycloRange K) ↥(hilbertClassField (RealSub K)) := Algebra.toSMul
  let : Module ↥(cycloRange K) ↥(hilbertClassField (RealSub K)) := Algebra.toModule
  let : IsScalarTower (RealSub K) ↥(cycloRange K) ↥(hilbertClassField (RealSub K)) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite ↥(cycloRange K) ↥(hilbertClassField (RealSub K)) :=
    Module.Finite.of_restrictScalars_finite (RealSub K) _ _
  have : Algebra.IsAlgebraic ↥(cycloRange K) ↥(hilbertClassField (RealSub K)) :=
    Algebra.IsAlgebraic.of_finite _ _
  exact IsUnramifiedAtInfinitePlaces.bot (RealSub K) ↥(cycloRange K)
    ↥(hilbertClassField (RealSub K))

/-- The Hilbert class field of `K⁺` meets `K'` only in `K⁺`: the intersection `L` sits below
`K'`, whose degree over `K⁺` is the prime `2`, so `L = ⊥` or `L = K'`; the latter would make
`K'/K⁺` unramified at the infinite places by descent from `H`, contradicting
`cycloRange_not_isUnramifiedAtInfinitePlaces`. -/
private lemma inter_eq_bot : hilbertClassField (RealSub K) ⊓ cycloRange K = ⊥ := by
  by_contra hne
  set L := hilbertClassField (RealSub K) ⊓ cycloRange K with hL
  have hle : L ≤ cycloRange K := inf_le_right
  have : FiniteDimensional (RealSub K) ↥(cycloRange K) :=
    (cycloEmb K).equivFieldRange.toLinearEquiv.finiteDimensional
  have hdvd : Module.finrank (RealSub K) ↥L ∣ 2 :=
    finrank_cycloRange K ▸ IntermediateField.finrank_dvd_of_le_right hle
  rcases (Nat.prime_two).eq_one_or_self_of_dvd _ hdvd with h1 | h2
  · exact hne (IntermediateField.finrank_eq_one_iff.mp h1)
  · have hLK : L = cycloRange K :=
      IntermediateField.eq_of_le_of_finrank_eq hle (h2.trans (finrank_cycloRange K).symm)
    exact cycloRange_not_isUnramifiedAtInfinitePlaces K
      (isUnramifiedAtInfinitePlaces_cycloRange_of_le K (hLK ▸ inf_le_left))

/-- `K'/K⁺` is finite-dimensional (via the isomorphism with `K`). -/
instance : FiniteDimensional (RealSub K) ↥(cycloRange K) :=
  (cycloEmb K).equivFieldRange.toLinearEquiv.finiteDimensional

/-- The compositum `H·K'` is Galois over `K⁺`: both factors are. -/
instance : IsGalois (RealSub K) ↥(bigComp K) :=
  { to_isSeparable := inferInstance
    to_normal := inferInstance }

/-- `H` and `K'` are linearly disjoint over `K⁺`. -/
private lemma linearDisjoint :
    IntermediateField.LinearDisjoint (hilbertClassField (RealSub K)) (cycloRange K) :=
  IntermediateField.LinearDisjoint.of_inf_eq_bot (inter_eq_bot K)

/-- The restriction map `Gal(H·K'/K⁺) → Gal(H/K⁺) × Gal(K'/K⁺)` is bijective: it is injective
in general, and source and target have the same finite cardinality by linear disjointness. -/
private lemma restrictNormalHomSupProd_bijective :
    Function.Bijective (IntermediateField.restrictNormalHomSupProd
      (hilbertClassField (RealSub K)) (cycloRange K)) := by
  have hcard : Nat.card Gal(↥(bigComp K)/(RealSub K)) =
      Nat.card (Gal(↥(hilbertClassField (RealSub K))/(RealSub K)) ×
        Gal(↥(cycloRange K)/(RealSub K))) := by
    rw [Nat.card_prod, IsGalois.card_aut_eq_finrank (RealSub K) ↥(bigComp K),
      IsGalois.card_aut_eq_finrank (RealSub K) ↥(hilbertClassField (RealSub K)),
      IsGalois.card_aut_eq_finrank (RealSub K) ↥(cycloRange K)]
    exact IntermediateField.LinearDisjoint.finrank_sup (linearDisjoint K)
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨IntermediateField.restrictNormalHomSupProd_injective _ _, ?_⟩
  rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]

/-- The ring of integers of `K` and of its copy `K'` in the closure are `𝓞 K⁺`-isomorphic. -/
noncomputable def intRingEquiv : 𝓞 K ≃ₐ[𝓞 (RealSub K)] 𝓞 ↥(cycloRange K) :=
  RingOfIntegers.mapAlgEquiv (cycloEmb K).equivFieldRange

/-- The compositum `H·K'` is a number field. -/
noncomputable instance : NumberField ↥(bigComp K) :=
  NumberField.of_module_finite (RealSub K) ↥(bigComp K)

/-- The Galois group of the Hilbert class field of `K⁺` is commutative. -/
private noncomputable instance : CommGroup Gal(↥(hilbertClassField (RealSub K))/(RealSub K)) :=
  ⟨fun x y ↦ IsMulCommutative.is_comm.comm x y⟩

/-- `K'` is a number field. -/
noncomputable instance : NumberField ↥(cycloRange K) :=
  NumberField.of_module_finite (RealSub K) ↥(cycloRange K)

open scoped nonZeroDivisors

-- Synthesizing the Chebotarev instances for the compositum `H·K'` exceeds the default
-- heartbeat budget at `whnf`; 500000 suffices.
set_option maxHeartbeats 500000 in
set_option maxRecDepth 4000 in
/-- **X50(i), key step**: the relative norm `Cl(K) → Cl(K⁺)` on class groups is surjective.

Given `c ∈ Cl(K⁺)`, let `σ` be its Artin automorphism in the Hilbert class field `H` of `K⁺`,
and lift `(σ, 1)` to `ρ` in the Galois group of the compositum `H·K'` — possible because
`H ∩ K' = K⁺` (`inter_eq_bot`). A prime `𝔭` of `K⁺` with Artin class `[ρ]` (Chebotarev) then
has residue degree `1` in `K'` (so `𝔭 = N(P)` for a prime `P` of `K`) and Artin class `σ` in
`H` (so `[𝔭] = c` in `Cl(K⁺)` by Artin reciprocity). -/
theorem classGroupNorm_surjective : Function.Surjective (classGroupNorm K) := by
  intro c
  -- Tower instances for the fibre-restriction lemmas.
  let : Algebra ↥(hilbertClassField (RealSub K)) ↥(bigComp K) :=
    (IntermediateField.inclusion le_sup_left).toAlgebra
  let : SMul ↥(hilbertClassField (RealSub K)) ↥(bigComp K) := Algebra.toSMul
  let : IsScalarTower (RealSub K) ↥(hilbertClassField (RealSub K)) ↥(bigComp K) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra ↥(cycloRange K) ↥(bigComp K) :=
    (IntermediateField.inclusion le_sup_right).toAlgebra
  let : SMul ↥(cycloRange K) ↥(bigComp K) := Algebra.toSMul
  let : IsScalarTower (RealSub K) ↥(cycloRange K) ↥(bigComp K) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  -- The Artin automorphism of `c`, and its lift to the compositum acting trivially on `K'`.
  let σ := hilbertClassArtinEquiv (RealSub K) c
  obtain ⟨ρ, hρ⟩ := (restrictNormalHomSupProd_bijective K).2 (σ, 1)
  rw [IntermediateField.restrictNormalHomSupProd_apply] at hρ
  have hρH : AlgEquiv.restrictNormalHom ↥(hilbertClassField (RealSub K)) ρ = σ :=
    congrArg Prod.fst hρ
  have hρK : AlgEquiv.restrictNormalHom ↥(cycloRange K) ρ = 1 := congrArg Prod.snd hρ
  -- Chebotarev: a prime of `K⁺` with Artin class `[ρ]` in the compositum.
  obtain ⟨𝔭, h𝔭E⟩ := Set.Infinite.nonempty
    (NumberField.Chebotarev.infinite_frobeniusPrimeSet (RealSub K) ↥(bigComp K)
      (ConjClasses.mk ρ))
  -- Its fibre restricts to the `[σ]`-fibre over `H` and the `1`-fibre over `K'`.
  have hmapH : ConjClasses.map (AlgEquiv.restrictNormalHom (F := RealSub K) (K₁ := ↥(bigComp K))
      ↥(hilbertClassField (RealSub K))) (ConjClasses.mk ρ) = ConjClasses.mk σ := by
    have : ConjClasses.map (AlgEquiv.restrictNormalHom ↥(hilbertClassField (RealSub K)))
        (ConjClasses.mk ρ) = ConjClasses.mk (AlgEquiv.restrictNormalHom
          ↥(hilbertClassField (RealSub K)) ρ) := rfl
    rw [this, hρH]
  have h𝔭H := NumberField.Chebotarev.frobeniusPrimeSet_subset_map_restrictNormalHom
    (K := RealSub K) (M := ↥(hilbertClassField (RealSub K))) (L := ↥(bigComp K))
    (ConjClasses.mk ρ) h𝔭E
  rw [hmapH] at h𝔭H
  have hmapK : ConjClasses.map (AlgEquiv.restrictNormalHom (F := RealSub K) (K₁ := ↥(bigComp K))
      ↥(cycloRange K)) (ConjClasses.mk ρ) = 1 := by
    have : ConjClasses.map (AlgEquiv.restrictNormalHom ↥(cycloRange K))
        (ConjClasses.mk ρ) = ConjClasses.mk (AlgEquiv.restrictNormalHom ↥(cycloRange K) ρ) := rfl
    rw [this, hρK]
    exact ConjClasses.one_eq_mk_one.symm
  have h𝔭K := NumberField.Chebotarev.frobeniusPrimeSet_subset_map_restrictNormalHom
    (K := RealSub K) (M := ↥(cycloRange K)) (L := ↥(bigComp K)) (ConjClasses.mk ρ) h𝔭E
  rw [hmapK] at h𝔭K
  -- Unpack the two fibre memberships.
  obtain ⟨hurH, hartH⟩ := NumberField.Chebotarev.mem_frobeniusPrimeSet_iff.mp h𝔭H
  -- The class of `𝔭` in `Cl(K⁺)` is `c`: Artin reciprocity identifies both with `σ`.
  have hcop : (𝔭.asIdeal : Ideal (𝓞 (RealSub K))) ∈
      integralIdealsPrimeTo (Modulus.one (RealSub K)) :=
    Modulus.mem_integralIdealsPrimeTo.mpr (Modulus.isCoprimeTo_iff.mpr
      ⟨𝔭.ne_bot, fun v hv ↦ by simp [Modulus.support_one] at hv⟩)
  set I : integralIdealsPrimeTo (Modulus.one (RealSub K)) := ⟨𝔭.asIdeal, hcop⟩ with hI
  have hartσ : rayClassArtinMap (Modulus.one (RealSub K))
      (isAdmissibleModulus_rayClassField (Modulus.one (RealSub K)))
      (idealClass (Modulus.one (RealSub K)) I) = σ := by
    have hcc := rayClassArtinMap_idealClass (𝔪 := Modulus.one (RealSub K))
      (h := isAdmissibleModulus_rayClassField _) (L := ↥(hilbertClassField (RealSub K))) I hurH
    rw [hartH] at hcc
    let : CommGroup Gal(↥(rayClassField (Modulus.one (RealSub K)))/(RealSub K)) :=
      ⟨fun x y ↦ IsMulCommutative.is_comm.comm x y⟩
    exact isConj_iff_eq.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hcc)
  have hcF : 𝔭.classGroupMk = c := by
    let I₁ : idealsPrimeTo (Modulus.one (RealSub K)) :=
      ⟨Units.mk0 (𝔭.asIdeal : FractionalIdeal (𝓞 (RealSub K))⁰ (RealSub K))
        (FractionalIdeal.coeIdeal_ne_zero.mpr 𝔭.ne_bot), by
        rw [idealsPrimeTo_eq_top (Modulus.support_one (K := RealSub K))]
        exact Subgroup.mem_top _⟩
    apply (hilbertClassArtinEquiv (RealSub K)).injective
    rw [IsDedekindDomain.HeightOneSpectrum.classGroupMk_eq_mk (RealSub K) 𝔭]
    show hilbertClassArtinEquiv (RealSub K) (ClassGroup.mk (RealSub K) (I₁ : _)) = _
    rw [hilbertClassArtinEquiv_mk, rayClassArtinEquiv_apply]
    rw [idealClass_apply] at hartσ
    convert hartσ using 2
    congr 1
  -- The `K'`-side: `𝔭` has residue degree `1` in `K'`.
  obtain ⟨hurK, _⟩ := NumberField.Chebotarev.mem_frobeniusPrimeSet_iff.mp h𝔭K
  obtain ⟨Q', hQ'mem⟩ := 𝔭.asIdeal.nonempty_primesOver (S := 𝓞 ↥(cycloRange K))
  have hQ'p : Q'.IsPrime := hQ'mem.1
  have hQ'l : Q'.LiesOver 𝔭.asIdeal := hQ'mem.2
  have hQ'0 : Q' ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot Q'
  have hQ'max : Q'.IsMaximal := hQ'p.isMaximal hQ'0
  have hf1 : Q'.inertiaDeg (𝓞 (RealSub K)) = 1 :=
    (NumberField.Chebotarev.mem_frobeniusPrimeSet_one_iff_inertiaDeg_eq_one hurK Q').mp h𝔭K
  -- Pull the prime back to `K` along the isomorphism; its relative norm is `𝔭`.
  have : Module.Finite (𝓞 (RealSub K)) (𝓞 ↥(cycloRange K)) :=
    Module.Finite.of_restrictScalars_finite ℤ _ _
  have hrel : Ideal.relNorm (𝓞 (RealSub K)) Q' = 𝔭.asIdeal := by
    have h := Ideal.relNorm_eq_pow_of_isMaximal (R := 𝓞 (RealSub K)) (S := 𝓞 ↥(cycloRange K))
      (p := 𝔭.asIdeal) (P := Q')
    rwa [hf1, pow_one] at h
  set P : Ideal (𝓞 K) := Q'.comap (intRingEquiv K) with hP
  have hPrel : Ideal.relNorm (𝓞 (RealSub K)) P = 𝔭.asIdeal := by
    have h := Ideal.relNorm_comap_algEquiv (R := 𝓞 (RealSub K)) (S := 𝓞 K)
      (T := 𝓞 ↥(cycloRange K)) (intRingEquiv K) Q'
    rwa [hrel, ← hP] at h
  have hP0 : P ≠ ⊥ := by
    intro hPb
    refine hQ'0 (eq_bot_iff.mpr fun x hx ↦ Ideal.mem_bot.mp ?_)
    have hxm : (intRingEquiv K).symm x ∈ Q'.comap (intRingEquiv K) := by
      rw [Ideal.mem_comap]
      simpa using hx
    rw [← hP, hPb] at hxm
    have hx0 : x = (intRingEquiv K) ((intRingEquiv K).symm x) :=
      ((intRingEquiv K).apply_symm_apply x).symm
    rw [Ideal.mem_bot.mp hxm, map_zero] at hx0
    exact hx0
  refine ⟨ClassGroup.mk0 ⟨P, mem_nonZeroDivisors_of_ne_zero hP0⟩, ?_⟩
  show ClassGroup.relNorm (𝓞 (RealSub K)) (ClassGroup.mk0 _) = c
  rw [ClassGroup.relNorm_mk0]
  rw [show Ideal.relNorm0 (𝓞 (RealSub K)) ⟨P, _⟩ =
      ⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩ from Subtype.ext hPrel]
  rw [← IsDedekindDomain.HeightOneSpectrum.classGroupMk_eq_mk0]
  exact hcF

/-- Divisibility of class numbers from the surjectivity of the norm. -/
theorem classNumber_maximalRealSubfield_dvd :
    NumberField.classNumber ↥(maximalRealSubfield K) ∣ NumberField.classNumber K := by
  rw [NumberField.classNumber, NumberField.classNumber, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card]
  exact Subgroup.card_dvd_of_surjective (classGroupNorm_surjective K)

end Aux.hard_fermat_classnumber

end CM

end X50i

open Aux.hard_fermat_classnumber in
/-- **`X50` (i)** — Marcus, Chapter 7 (the first half of Kummer's factorization `h = h⁺ h⁻`):
for an odd prime `p` and `K = ℚ(ζ_p)`, the class number of the maximal real subfield divides
the class number of `K`. Proved for an arbitrary CM number field: the relative norm
`Cl(K) → Cl(K⁺)` is surjective. -/
theorem X50.classNumber_dvd (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (K : Type) [Field K]
    [NumberField K] [IsCyclotomicExtension {p} ℚ K] :
    NumberField.classNumber ↥(maximalRealSubfield K) ∣ NumberField.classNumber K :=
  letI := Aux.hard_fermat_unitindex.isCMField (K := K) hp
  classNumber_maximalRealSubfield_dvd K

end Marcus
