import Mathlib
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
import TauCeti.NumberTheory.ClassFieldTheory.Global.PrincipalIdeal
import TauCeti.NumberTheory.NumberField.AlgEquiv
import TauCeti.NumberTheory.NumberField.InfinitePlace.Transport

/-!
# Relative ray class fields, backported for the principal ideal theorem

The relative construction and its norm-group and ramification lemmas are adapted from TauCeti's
`ClassFields/RayClassField.lean` on its current main branch. Only the declarations required by the
principal ideal theorem are included; the isolated TauCeti pin is unchanged.
-/

public noncomputable section

open IntermediateField IsDedekindDomain NumberField
open scoped nonZeroDivisors

namespace Marcus

namespace Aux.ch8_principal

open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields

/-- Scalar restriction does not change the underlying field of an intermediate field. -/
def restrictScalarsAlgEquiv (K : Type*) {L' L : Type*} [Field K] [Field L'] [Field L]
    [Algebra K L'] [Algebra K L] [Algebra L' L] [IsScalarTower K L' L]
    (E : IntermediateField L' L) : E.restrictScalars K ≃ₐ[K] E where
  toFun x := ⟨x, x.property⟩
  invFun x := ⟨x, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp]
theorem coe_restrictScalarsAlgEquiv_apply (K : Type*) {L' L : Type*} [Field K]
    [Field L'] [Field L] [Algebra K L'] [Algebra K L] [Algebra L' L]
    [IsScalarTower K L' L] (E : IntermediateField L' L) (x : E.restrictScalars K) :
    (restrictScalarsAlgEquiv K E x : L) = x := rfl

@[simp]
theorem coe_restrictScalarsAlgEquiv_symm_apply (K : Type*) {L' L : Type*} [Field K]
    [Field L'] [Field L] [Algebra K L'] [Algebra K L] [Algebra L' L]
    [IsScalarTower K L' L] (E : IntermediateField L' L) (x : E) :
    ((restrictScalarsAlgEquiv K E).symm x : L) = x := rfl

@[simp]
theorem map_symm_map {F K L : Type*} [Field F] [Field K] [Field L] [Algebra F K]
    [Algebra F L] (e : K ≃ₐ[F] L) (E : IntermediateField F K) :
    (E.map e.toAlgHom).map e.symm.toAlgHom = E := by
  rw [IntermediateField.map_map, e.symm_comp, IntermediateField.map_id]

@[simp]
theorem map_map_symm {F K L : Type*} [Field F] [Field K] [Field L] [Algebra F K]
    [Algebra F L] (e : K ≃ₐ[F] L) (S : IntermediateField F L) :
    (S.map e.symm.toAlgHom).map e.toAlgHom = S :=
  map_symm_map e.symm S

/-- Formal unramifiedness transports across compatible ring equivalences. -/
theorem formallyUnramified_of_equiv_equiv {R₁ A₁ R₂ A₂ : Type*} [CommRing R₁]
    [CommRing A₁] [Algebra R₁ A₁] [CommRing R₂] [CommRing A₂] [Algebra R₂ A₂]
    [Algebra.FormallyUnramified R₁ A₁] (e₁ : R₁ ≃+* R₂) (e₂ : A₁ ≃+* A₂)
    (he : (algebraMap R₂ A₂).comp (e₁ : R₁ →+* R₂) =
      (e₂ : A₁ →+* A₂).comp (algebraMap R₁ A₁)) : Algebra.FormallyUnramified R₂ A₂ := by
  let _ : Algebra R₁ R₂ := (e₁ : R₁ →+* R₂).toAlgebra
  let _ : Algebra R₁ A₂ := ((algebraMap R₂ A₂).comp (e₁ : R₁ →+* R₂)).toAlgebra
  have : IsScalarTower R₁ R₂ A₂ := IsScalarTower.of_algebraMap_eq' rfl
  let φ : A₁ →ₐ[R₁] A₂ :=
    { (e₂ : A₁ →+* A₂) with commutes' r := (RingHom.congr_fun he r).symm }
  have : Algebra.FormallyUnramified R₁ A₂ := .of_surjective φ e₂.surjective
  exact .of_restrictScalars R₁ R₂ A₂

/-- Formal unramifiedness is invariant under compatible ring equivalences. -/
theorem formallyUnramified_iff_of_equiv_equiv {R₁ A₁ R₂ A₂ : Type*} [CommRing R₁]
    [CommRing A₁] [Algebra R₁ A₁] [CommRing R₂] [CommRing A₂] [Algebra R₂ A₂]
    (e₁ : R₁ ≃+* R₂) (e₂ : A₁ ≃+* A₂)
    (he : (algebraMap R₂ A₂).comp (e₁ : R₁ →+* R₂) =
      (e₂ : A₁ →+* A₂).comp (algebraMap R₁ A₁)) :
    Algebra.FormallyUnramified R₁ A₁ ↔ Algebra.FormallyUnramified R₂ A₂ :=
  ⟨fun _ ↦ formallyUnramified_of_equiv_equiv e₁ e₂ he,
    fun _ ↦ formallyUnramified_of_equiv_equiv e₁.symm e₂.symm <| RingHom.ext fun x ↦
      e₂.eq_symm_apply.mpr <| by simpa using (RingHom.congr_fun he (e₁.symm x)).symm⟩

/-- Unramifiedness at a prime transports across compatible ring equivalences. -/
theorem isUnramifiedAt_iff_of_eq_comap {R₁ A₁ R₂ A₂ : Type*} [CommRing R₁]
    [CommRing A₁] [Algebra R₁ A₁] [CommRing R₂] [CommRing A₂] [Algebra R₂ A₂]
    (e₁ : R₁ ≃+* R₂) (e₂ : A₁ ≃+* A₂)
    (he : (algebraMap R₂ A₂).comp (e₁ : R₁ →+* R₂) =
      (e₂ : A₁ →+* A₂).comp (algebraMap R₁ A₁))
    {q : Ideal A₂} [q.IsPrime] {p : Ideal A₁} [p.IsPrime] (hp : p = q.comap e₂) :
    Algebra.IsUnramifiedAt R₁ p ↔ Algebra.IsUnramifiedAt R₂ q := by
  subst hp
  let eLoc : Localization.AtPrime (q.comap e₂) ≃+* Localization.AtPrime q :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime (q.comap e₂))
      (Localization.AtPrime q) e₂ (Ideal.map_primeCompl_comap_of_surjective e₂ e₂.surjective q)
  refine formallyUnramified_iff_of_equiv_equiv e₁ eLoc (RingHom.ext fun r ↦ ?_)
  rw [RingHom.comp_apply, RingHom.comp_apply,
    IsScalarTower.algebraMap_apply R₁ A₁ (Localization.AtPrime (q.comap e₂)),
    IsScalarTower.algebraMap_apply R₂ A₂ (Localization.AtPrime q)]
  exact (congrArg (algebraMap A₂ (Localization.AtPrime q)) (RingHom.congr_fun he r)).trans
    (IsLocalization.ringEquivOfRingEquiv_eq _ (algebraMap R₁ A₁ r)).symm

/-- Unramifiedness at every height-one prime transports across ring equivalences. -/
theorem forall_heightOneSpectrum_isUnramifiedAt_iff {R₁ A₁ R₂ A₂ : Type*} [CommRing R₁]
    [CommRing A₁] [Algebra R₁ A₁] [CommRing R₂] [CommRing A₂] [Algebra R₂ A₂]
    (e₁ : R₁ ≃+* R₂) (e₂ : A₁ ≃+* A₂)
    (he : (algebraMap R₂ A₂).comp (e₁ : R₁ →+* R₂) =
      (e₂ : A₁ →+* A₂).comp (algebraMap R₁ A₁)) :
    (∀ w : HeightOneSpectrum A₁, Algebra.IsUnramifiedAt R₁ w.asIdeal) ↔
      ∀ w : HeightOneSpectrum A₂, Algebra.IsUnramifiedAt R₂ w.asIdeal :=
  (HeightOneSpectrum.equivOfRingEquiv e₂).forall_congr' fun _ ↦
    isUnramifiedAt_iff_of_eq_comap e₁ e₂ he rfl

/-- A commuting square of field isomorphisms restricts to rings of integers. -/
theorem algebraMap_comp_mapRingEquiv {K L K' L' : Type*} [Field K] [Field L]
    [Algebra K L] [Field K'] [Field L'] [Algebra K' L']
    (eK : K ≃+* K') (eL : L ≃+* L')
    (he : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (eK c)) :
    (algebraMap (𝓞 K') (𝓞 L')).comp
        (NumberField.RingOfIntegers.mapRingEquiv eK : 𝓞 K →+* 𝓞 K') =
      (NumberField.RingOfIntegers.mapRingEquiv eL : 𝓞 L →+* 𝓞 L').comp
        (algebraMap (𝓞 K) (𝓞 L)) := by
  refine RingHom.ext fun x ↦ NumberField.RingOfIntegers.coe_injective ?_
  simp only [RingHom.comp_apply, RingHom.coe_coe,
    ← IsScalarTower.algebraMap_apply (𝓞 K') (𝓞 L') L',
    IsScalarTower.algebraMap_apply (𝓞 K') K' L',
    NumberField.RingOfIntegers.mapRingEquiv_apply,
    NumberField.RingOfIntegers.coe_eq_algebraMap,
    ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
    IsScalarTower.algebraMap_apply (𝓞 K) K L]
  exact (he _).symm

/-- Unramifiedness at every prime of the ring of integers transports across field isomorphisms. -/
theorem forall_heightOneSpectrum_ringOfIntegers_isUnramifiedAt_iff
    {K L K' L' : Type*} [Field K] [Field L] [Algebra K L]
    [Field K'] [Field L'] [Algebra K' L']
    (eK : K ≃+* K') (eL : L ≃+* L')
    (he : (algebraMap K' L').comp (eK : K →+* K') =
      (eL : L →+* L').comp (algebraMap K L)) :
    (∀ w : HeightOneSpectrum (𝓞 L), Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal) ↔
      ∀ w : HeightOneSpectrum (𝓞 L'), Algebra.IsUnramifiedAt (𝓞 K') w.asIdeal :=
  forall_heightOneSpectrum_isUnramifiedAt_iff
    (NumberField.RingOfIntegers.mapRingEquiv eK) (NumberField.RingOfIntegers.mapRingEquiv eL)
    (algebraMap_comp_mapRingEquiv eK eL fun c ↦ (RingHom.congr_fun he c).symm)

/-- An infinite place is the transport of another exactly when the maps intertwine pointwise. -/
theorem eq_equivOfRingEquiv_iff {K L : Type*} [Field K] [Field L]
    {e : K ≃+* L} {w : InfinitePlace K} {w' : InfinitePlace L} :
    w' = InfinitePlace.equivOfRingEquiv e w ↔ ∀ x, w' (e x) = w x := by
  refine ⟨fun h x ↦ by subst h; simp, fun h ↦ InfinitePlace.ext _ _ fun y ↦ ?_⟩
  rw [InfinitePlace.equivOfRingEquiv_apply, ← h, e.apply_symm_apply]

/-- Unramifiedness of an infinite place transports across compatible field isomorphisms. -/
theorem isUnramified_equivOfRingEquiv_iff {K L K' L' : Type*} [Field K] [Field L]
    [Field K'] [Field L'] [Algebra K L] [Algebra K' L']
    (f : K ≃+* K') (g : L ≃+* L')
    (hcomp : (algebraMap K' L').comp (f : K →+* K') =
      (g : L →+* L').comp (algebraMap K L)) (w : InfinitePlace L) :
    (InfinitePlace.equivOfRingEquiv g w).IsUnramified K' ↔ w.IsUnramified K := by
  have hsub : (InfinitePlace.equivOfRingEquiv g w).comap (algebraMap K' L') =
      InfinitePlace.equivOfRingEquiv f (w.comap (algebraMap K L)) :=
    (eq_equivOfRingEquiv_iff (e := f) (w := w.comap (algebraMap K L))
      (w' := (InfinitePlace.equivOfRingEquiv g w).comap (algebraMap K' L'))).mpr fun x ↦ by
      have hx : algebraMap K' L' (f x) = g (algebraMap K L x) := RingHom.congr_fun hcomp x
      simp only [InfinitePlace.comap_apply]
      rw [hx]
      simp only [InfinitePlace.equivOfRingEquiv_apply, RingEquiv.symm_apply_apply]
  rw [InfinitePlace.IsUnramified, InfinitePlace.IsUnramified, hsub,
    InfinitePlace.mult_equivOfRingEquiv, InfinitePlace.mult_equivOfRingEquiv]

/-- Unramifiedness at all infinite places transports across compatible field isomorphisms. -/
theorem isUnramifiedAtInfinitePlaces_of_equiv_equiv {K L K' L' : Type*} [Field K] [Field L]
    [Field K'] [Field L'] [Algebra K L] [Algebra K' L'] [IsUnramifiedAtInfinitePlaces K L]
    (f : K ≃+* K') (g : L ≃+* L')
    (hcomp : (algebraMap K' L').comp (f : K →+* K') =
      (g : L →+* L').comp (algebraMap K L)) : IsUnramifiedAtInfinitePlaces K' L' :=
  ⟨fun w' ↦ by
    obtain ⟨w, rfl⟩ := (InfinitePlace.equivOfRingEquiv g).surjective w'
    exact (isUnramified_equivOfRingEquiv_iff f g hcomp w).mpr (w.isUnramified K)⟩

/-- Conjugation of algebra automorphisms along compatible ring equivalences. -/
def algAutCongr {K K' L L' : Type*} [Field K] [Field K'] [Field L] [Field L']
    [Algebra K L] [Algebra K' L'] (e : K ≃+* K') (eL : L ≃+* L')
    (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c)) :
    (L ≃ₐ[K] L) ≃* (L' ≃ₐ[K'] L') where
  toFun σ := AlgEquiv.ofRingEquiv (f := eL.symm.trans (σ.toRingEquiv.trans eL)) fun c' ↦ by
    have hc : eL.symm (algebraMap K' L' c') = algebraMap K L (e.symm c') :=
      eL.symm_apply_eq.2 (by rw [heL, e.apply_symm_apply])
    rw [RingEquiv.trans_apply, RingEquiv.trans_apply, hc, AlgEquiv.coe_toRingEquiv,
      AlgEquiv.commutes, heL, e.apply_symm_apply]
  invFun σ' := AlgEquiv.ofRingEquiv (f := eL.trans (σ'.toRingEquiv.trans eL.symm)) fun c ↦ by
    rw [RingEquiv.trans_apply, RingEquiv.trans_apply, heL, AlgEquiv.coe_toRingEquiv,
      AlgEquiv.commutes]
    exact eL.symm_apply_eq.2 (heL c).symm
  left_inv σ := AlgEquiv.ext fun x ↦ by simp
  right_inv σ' := AlgEquiv.ext fun x' ↦ by simp
  map_mul' σ τ := AlgEquiv.ext fun x' ↦ by simp

/-- Abelian Galois extensions transport along compatible ring equivalences. -/
theorem isAbelianGalois_of_equiv_equiv {K L K' L' : Type*} [Field K] [Field L]
    [Algebra K L] [Field K'] [Field L'] [Algebra K' L'] [IsAbelianGalois K L]
    (f : K ≃+* K') (g : L ≃+* L')
    (hcomp : (algebraMap K' L').comp (f : K →+* K') =
      (g : L →+* L').comp (algebraMap K L)) : IsAbelianGalois K' L' :=
  have := IsGalois.of_equiv_equiv (f := f) (g := g) hcomp
  have := (algAutCongr f g fun c ↦ (RingHom.congr_fun hcomp c).symm)
    |>.surjective.isMulCommutative
  {}

section RelativeClassFields

variable (K : Type) [Field K]
  {L : Type} [Field L] [NumberField L] [Algebra K L]
  [Algebra L (SeparableClosure K)] [IsScalarTower K L (SeparableClosure K)]
  (𝔪 : Modulus L)

/-- The ray class field of `𝔪`, realized inside the separable closure of the smaller base `K`. -/
def rayClassFieldOver : IntermediateField K (SeparableClosure K) :=
  (IntermediateField.normalClosure L (rayClassField 𝔪) (SeparableClosure K)).restrictScalars K

/-- Every `L`-embedding of the ordinary ray class field has this relative field as its image. -/
theorem rayClassFieldOver_eq_fieldRange (ι : rayClassField 𝔪 →ₐ[L] SeparableClosure K) :
    rayClassFieldOver K 𝔪 = ι.fieldRange.restrictScalars K :=
  congrArg (IntermediateField.restrictScalars K) (IntermediateField.normalClosure_eq_fieldRange ι)

/-- The image of the intermediate base lies in the relative ray class field. -/
theorem algebraMap_mem_rayClassFieldOver (a : L) :
    algebraMap L (SeparableClosure K) a ∈ rayClassFieldOver K 𝔪 :=
  (IntermediateField.normalClosure L (rayClassField 𝔪) (SeparableClosure K)).algebraMap_mem a

/-- The canonical algebra map into the relative ray class field. -/
def toRayClassFieldOver : L →ₐ[K] rayClassFieldOver K 𝔪 :=
  (IsScalarTower.toAlgHom K L (SeparableClosure K)).codRestrict
    (rayClassFieldOver K 𝔪).toSubalgebra (algebraMap_mem_rayClassFieldOver K 𝔪)

@[simp]
theorem coe_toRayClassFieldOver_apply (a : L) :
    (toRayClassFieldOver K 𝔪 a : SeparableClosure K) = algebraMap L (SeparableClosure K) a := rfl

/-- The compatible algebra structure on the relative ray class field. -/
@[instance_reducible]
def algebraRayClassFieldOver : Algebra L (rayClassFieldOver K 𝔪) :=
  (toRayClassFieldOver K 𝔪).toRingHom.toAlgebra

section
attribute [local instance] algebraRayClassFieldOver

theorem isScalarTower_left_rayClassFieldOver :
    IsScalarTower K L (rayClassFieldOver K 𝔪) :=
  IsScalarTower.of_algebraMap_eq fun x ↦ Subtype.ext <|
    (IntermediateField.coe_algebraMap_apply _ x).trans
      (IsScalarTower.algebraMap_apply K L (SeparableClosure K) x)

theorem isScalarTower_right_rayClassFieldOver :
    IsScalarTower L (rayClassFieldOver K 𝔪) (SeparableClosure K) :=
  IsScalarTower.of_algebraMap_eq fun x ↦
    (IntermediateField.algebraMap_apply _ (toRayClassFieldOver K 𝔪 x)).symm

end

/-- An embedding of the ordinary ray class field induces an isomorphism to the relative one. -/
def rayClassFieldOverEquivOfAlgHom (ι : rayClassField 𝔪 →ₐ[L] SeparableClosure K)
    [Algebra L (rayClassFieldOver K 𝔪)]
    [IsScalarTower L (rayClassFieldOver K 𝔪) (SeparableClosure K)] :
    rayClassField 𝔪 ≃ₐ[L] rayClassFieldOver K 𝔪 :=
  AlgEquiv.ofRingEquiv
    (f := ι.equivFieldRange.toRingEquiv.trans <|
      (restrictScalarsAlgEquiv K ι.fieldRange).symm.toRingEquiv.trans
        (IntermediateField.equivOfEq (rayClassFieldOver_eq_fieldRange K 𝔪 ι).symm).toRingEquiv)
    fun a ↦ Subtype.ext <| by
      simp [← IntermediateField.algebraMap_apply (rayClassFieldOver K 𝔪),
        ← IsScalarTower.algebraMap_apply L (rayClassFieldOver K 𝔪) (SeparableClosure K)]

@[simp]
theorem coe_rayClassFieldOverEquivOfAlgHom_apply (ι : rayClassField 𝔪 →ₐ[L] SeparableClosure K)
    [Algebra L (rayClassFieldOver K 𝔪)]
    [IsScalarTower L (rayClassFieldOver K 𝔪) (SeparableClosure K)] (x : rayClassField 𝔪) :
    (rayClassFieldOverEquivOfAlgHom K 𝔪 ι x : SeparableClosure K) = ι x := by
  simp [rayClassFieldOverEquivOfAlgHom]

theorem nonempty_algEquiv_rayClassFieldOver [Algebra L (rayClassFieldOver K 𝔪)]
    [IsScalarTower L (rayClassFieldOver K 𝔪) (SeparableClosure K)] :
    Nonempty (rayClassField 𝔪 ≃ₐ[L] rayClassFieldOver K 𝔪) :=
  ⟨rayClassFieldOverEquivOfAlgHom K 𝔪 IsSepClosed.lift⟩

instance isAbelianGalois_rayClassFieldOver [Algebra L (rayClassFieldOver K 𝔪)]
    [IsScalarTower L (rayClassFieldOver K 𝔪) (SeparableClosure K)] :
    IsAbelianGalois L (rayClassFieldOver K 𝔪) :=
  IsAbelianGalois.of_algHom (rayClassFieldOverEquivOfAlgHom K 𝔪 IsSepClosed.lift).symm.toAlgHom

instance numberField_rayClassFieldOver : NumberField (rayClassFieldOver K 𝔪) :=
  have : NumberField (IntermediateField.normalClosure L (rayClassField 𝔪) (SeparableClosure K)) :=
    .of_module_finite L _
  .of_ringEquiv _ _ (restrictScalarsAlgEquiv K _).symm.toRingEquiv

instance finiteDimensional_rayClassFieldOver :
    FiniteDimensional K (rayClassFieldOver K 𝔪) := by
  have := (algebraMap K L).charZero
  exact Module.Finite.of_restrictScalars_finite ℚ K (rayClassFieldOver K 𝔪)

/-- The norm group of the relative ray class field is the ray subgroup. -/
@[simp]
theorem range_ideleClassNormMap_rayClassFieldOver
    [Algebra L (rayClassFieldOver K 𝔪)]
    [IsScalarTower L (rayClassFieldOver K 𝔪) (SeparableClosure K)] :
    (ideleClassNormMap L (rayClassFieldOver K 𝔪) :
        IdeleClassGroup (𝓞 (rayClassFieldOver K 𝔪)) (rayClassFieldOver K 𝔪) →*
          IdeleClassGroup (𝓞 L) L).range = raySubgroup 𝔪 :=
  (range_ideleClassNormMap_eq_of_algEquiv
    (rayClassFieldOverEquivOfAlgHom K 𝔪 IsSepClosed.lift).symm).trans
    (range_ideleClassNormMap_rayClassField 𝔪)

@[simp]
theorem isAdmissibleModulus_rayClassFieldOver
    [Algebra L (rayClassFieldOver K 𝔪)]
    [IsScalarTower L (rayClassFieldOver K 𝔪) (SeparableClosure K)] :
    IsAdmissibleModulus L (rayClassFieldOver K 𝔪) 𝔪 :=
  isAdmissibleModulus_iff.2 (range_ideleClassNormMap_rayClassFieldOver K 𝔪).ge

private theorem rayClassFieldOver_eq_map
    (e : SeparableClosure K ≃ₐ[L] SeparableClosure L) :
    rayClassFieldOver K 𝔪 = ((rayClassField 𝔪).map e.symm.toAlgHom).restrictScalars K := by
  rw [rayClassFieldOver_eq_fieldRange K 𝔪 (e.symm.toAlgHom.comp (rayClassField 𝔪).val),
    IntermediateField.fieldRange_comp_val]

private theorem restrictScalars_le_rayClassFieldOver_iff
    (F : IntermediateField L (SeparableClosure K))
    (e : SeparableClosure K ≃ₐ[L] SeparableClosure L) :
    F.restrictScalars K ≤ rayClassFieldOver K 𝔪 ↔ F.map e.toAlgHom ≤ rayClassField 𝔪 := by
  rw [rayClassFieldOver_eq_map K 𝔪 e, IntermediateField.restrictScalars_le_iff K]
  exact ⟨fun h ↦ (IntermediateField.map_mono e.toAlgHom h).trans_eq
      (map_map_symm e (rayClassField 𝔪)),
    fun h ↦ (map_symm_map e F).symm.trans_le
      (IntermediateField.map_mono e.symm.toAlgHom h)⟩

/-- The relative ray class field has the same admissibility universal property as the ordinary one. -/
theorem isAdmissibleModulus_iff_le_rayClassFieldOver
    {M : Type} [Field M] [NumberField M] [Algebra L M] [IsAbelianGalois L M]
    (ι : M →ₐ[L] SeparableClosure K) :
    IsAdmissibleModulus L M 𝔪 ↔ ι.fieldRange.restrictScalars K ≤ rayClassFieldOver K 𝔪 := by
  have := TauCeti.isSepClosure_tower_top K L (SeparableClosure K)
  let e := IsSepClosure.equiv L (SeparableClosure K) (SeparableClosure L)
  have hrange : (e.toAlgHom.comp ι).fieldRange = ι.fieldRange.map e.toAlgHom := by ext; simp
  rw [isAdmissibleModulus_iff_le_rayClassField 𝔪 (e.toAlgHom.comp ι), hrange,
    restrictScalars_le_rayClassFieldOver_iff K 𝔪 _ e]

/-- Primes of the relative ray class field over an unramified base prime are unramified. -/
theorem isUnramifiedAt_rayClassFieldOver_of_notMem_support_of_isUnramifiedAt
    [Algebra L (rayClassFieldOver K 𝔪)]
    [IsScalarTower L (rayClassFieldOver K 𝔪) (SeparableClosure K)]
    {w : HeightOneSpectrum (𝓞 (rayClassFieldOver K 𝔪))}
    (hw : w.under (𝓞 L) ∉ 𝔪.support)
    (hL : Algebra.IsUnramifiedAt (𝓞 K) (w.under (𝓞 L)).asIdeal) :
    Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := by
  have : IsScalarTower K L (rayClassFieldOver K 𝔪) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ Subtype.ext <|
      (IntermediateField.coe_algebraMap_apply _ x).trans <|
        (IsScalarTower.algebraMap_apply K L (SeparableClosure K) x).trans <|
          (IsScalarTower.algebraMap_apply L (rayClassFieldOver K 𝔪) (SeparableClosure K) _).trans
            (IntermediateField.algebraMap_apply _ _)
  have : Algebra.IsUnramifiedAt (𝓞 L) w.asIdeal :=
    (isAdmissibleModulus_rayClassFieldOver K 𝔪).isUnramifiedAt_of_notMem_support hw w
  exact Algebra.IsUnramifiedAt.comp (w.under (𝓞 L)).asIdeal w.asIdeal

/-- Transport the relative ray class field along a base automorphism. -/
private theorem exists_ringEquiv_map_rayClassFieldOver [IsGalois K L]
    (σ : Gal(SeparableClosure K/K)) :
    ∃ (_ : Algebra L ((rayClassFieldOver K 𝔪).map
        (σ : SeparableClosure K →ₐ[K] SeparableClosure K))),
      ∃ (_ : IsScalarTower L
          ((rayClassFieldOver K 𝔪).map (σ : SeparableClosure K →ₐ[K] SeparableClosure K))
          (SeparableClosure K)),
        ∃ g : rayClassField 𝔪 ≃+*
            (rayClassFieldOver K 𝔪).map (σ : SeparableClosure K →ₐ[K] SeparableClosure K),
          (algebraMap L
              ((rayClassFieldOver K 𝔪).map
                (σ : SeparableClosure K →ₐ[K] SeparableClosure K))).comp
            ((σ.restrictNormal L).toRingEquiv : L →+* L) =
            (g : rayClassField 𝔪 →+* _).comp (algebraMap L (rayClassField 𝔪)) := by
  let _ := algebraRayClassFieldOver K 𝔪
  have := isScalarTower_right_rayClassFieldOver K 𝔪
  let H := rayClassFieldOver K 𝔪
  let Hσ := H.map (σ : SeparableClosure K →ₐ[K] SeparableClosure K)
  have hmem (a : L) : algebraMap L (SeparableClosure K) a ∈ Hσ := by
    let b := (σ.restrictNormal L).symm a
    have hσb : (σ : SeparableClosure K →ₐ[K] SeparableClosure K)
        (algebraMap L (SeparableClosure K) b) ∈ Hσ :=
      (H.map_mem_map _).mpr (algebraMap_mem_rayClassFieldOver K 𝔪 b)
    rwa [AlgEquiv.coe_toAlgHom, ← AlgEquiv.restrictNormal_commutes σ L b,
      AlgEquiv.apply_symm_apply] at hσb
  let φL : L →+* Hσ := (algebraMap L (SeparableClosure K)).codRestrict Hσ hmem
  let instAlg : Algebra L Hσ := φL.toAlgebra
  have instTower : IsScalarTower L Hσ (SeparableClosure K) :=
    IsScalarTower.of_algebraMap_eq fun x ↦
      ((IntermediateField.algebraMap_apply Hσ (φL x)).trans
        (RingHom.codRestrict_apply _ Hσ hmem x)).symm
  let ι : rayClassField 𝔪 →ₐ[L] SeparableClosure K := IsSepClosed.lift
  let g : rayClassField 𝔪 ≃+* Hσ :=
    (rayClassFieldOverEquivOfAlgHom K 𝔪 ι).toRingEquiv.trans
      (H.equivMap (σ : SeparableClosure K →ₐ[K] SeparableClosure K)).toRingEquiv
  refine ⟨instAlg, instTower, g, RingHom.ext fun a ↦ Subtype.ext ?_⟩
  have hEq : ((algebraMap L Hσ (σ.restrictNormal L a) : Hσ) : SeparableClosure K) =
      σ ((algebraMap L H a : H) : SeparableClosure K) :=
    ((IntermediateField.algebraMap_apply Hσ _).symm.trans <|
      (IsScalarTower.algebraMap_apply L Hσ (SeparableClosure K) _).symm.trans
        (AlgEquiv.restrictNormal_commutes σ L a)).trans <|
      congrArg σ <|
        (IsScalarTower.algebraMap_apply L H (SeparableClosure K) a).trans
          (IntermediateField.algebraMap_apply H _)
  simpa [g] using hEq

/-- A relative ray class field is Galois over the smaller base when admissibility is preserved by
all conjugate models. -/
theorem isGalois_rayClassFieldOver_of_forall_isAdmissibleModulus [IsGalois K L]
    (hadm : ∀ {M : Type} [Field M] [NumberField M] [Algebra L M] [IsAbelianGalois L M]
      (f : Gal(L/K)) (g : rayClassField 𝔪 ≃+* M),
      (algebraMap L M).comp (f.toRingEquiv : L →+* L) =
        (g : rayClassField 𝔪 →+* M).comp (algebraMap L (rayClassField 𝔪)) →
      IsAdmissibleModulus L M 𝔪) :
    IsGalois K (rayClassFieldOver K 𝔪) := by
  have : Normal K (rayClassFieldOver K 𝔪) := by
    refine IntermediateField.normal_iff_forall_map_le'.mpr fun σ ↦ ?_
    obtain ⟨instAlg, instTower, g, hcomp⟩ := exists_ringEquiv_map_rayClassFieldOver K 𝔪 σ
    let Hσ := (rayClassFieldOver K 𝔪).map (σ : SeparableClosure K →ₐ[K] SeparableClosure K)
    have : NumberField Hσ := .of_ringEquiv _ _ g
    have : IsAbelianGalois L Hσ :=
      isAbelianGalois_of_equiv_equiv (σ.restrictNormal L).toRingEquiv g hcomp
    have hle := (isAdmissibleModulus_iff_le_rayClassFieldOver K 𝔪
      (IsScalarTower.toAlgHom L Hσ (SeparableClosure K))).mp
        (hadm (σ.restrictNormal L) g hcomp)
    intro x hx
    exact hle ⟨⟨x, hx⟩, IntermediateField.algebraMap_apply Hσ ⟨x, hx⟩⟩
  exact {}

end RelativeClassFields

end Aux.ch8_principal

end Marcus
