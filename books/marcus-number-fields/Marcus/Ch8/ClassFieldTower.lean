import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup

/-!
# Hilbert class field towers (Marcus, Exercises 8.32–8.33, pp. 176–177)

* `Marcus.Aux.ch8_tower.nonempty_algHom_of_classNumber_eq_one`: if `E/k` is abelian and unramified
  at every finite prime and every infinite place, and `L ⊇ k` has class number one, then `E`
  embeds in `L` over `k`. The compositum `E·L` (built in the separable closure of `L` as the
  splitting field over `L` of the minimal polynomial of a primitive element of `E/k`) is Galois
  over `L`, and restriction `Gal(E·L/L) → Gal(E/k)` is injective and carries inertia groups and
  stabilizers of infinite places into the corresponding (trivial) groups of `E/k`; so `E·L/L` is
  abelian and unramified everywhere, hence lies in `H(L) = L`.
* `Marcus.Aux.ch8_tower.hilbertTower K`: the tower `K ⊆ H(K) ⊆ H(H(K)) ⊆ ⋯`, with
  `[Hⁿ⁺¹ : Hⁿ] = h(Hⁿ)` (`finrank_tower_succ`).
* `Marcus.X62`: the tower is finite exactly when `K` lies in a number field of class number one.
-/

open NumberField IsDedekindDomain TauCeti.ClassFieldTheory Polynomial

namespace Marcus

namespace Aux.ch8_tower

section Lift

variable (k L E : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  [Field E] [NumberField E] [Algebra k E] [IsAbelianGalois k E]

/-- The separable closure of `L`, which receives `E` and contains the compositum `E·L`. -/
abbrev Ω := SeparableClosure L

/-- A `k`-embedding of `E` into `Ω`. -/
noncomputable def ι : E →ₐ[k] Ω L := IsAlgClosed.lift

/-- A primitive element of `E/k`. -/
noncomputable def prim : E := (Field.exists_primitive_element k E).choose

theorem adjoin_prim : IntermediateField.adjoin k {prim k E} = ⊤ :=
  (Field.exists_primitive_element k E).choose_spec

/-- The minimal polynomial of the primitive element, over `L`. -/
noncomputable def poly : L[X] := (minpoly k (prim k E)).map (algebraMap k L)

/-- The compositum `E·L` inside `Ω`: the splitting field over `L` of `poly`. -/
noncomputable def comp : IntermediateField L (Ω L) :=
  IntermediateField.adjoin L ((poly k L E).rootSet (Ω L))

omit [NumberField L] in
theorem poly_ne_zero : poly k L E ≠ 0 :=
  Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral _))

instance isSplittingField_comp : IsSplittingField L (comp k L E) (poly k L E) :=
  IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

instance finiteDimensional_comp : FiniteDimensional L (comp k L E) :=
  IsSplittingField.finiteDimensional _ (poly k L E)

instance isGalois_comp : IsGalois L (comp k L E) :=
  { to_normal := Normal.of_isSplittingField (poly k L E) }

instance numberField_comp : NumberField (comp k L E) := NumberField.of_module_finite L _

/-- Every root of `poly` in `Ω` lies in the image of `E`. -/
theorem mem_range_of_mem_rootSet {r : Ω L} (hr : r ∈ (poly k L E).rootSet (Ω L)) :
    r ∈ (ι k L E).range := by
  have hsplit := Normal.splits (inferInstance : Normal k E) (prim k E)
  have hne : (minpoly k (prim k E)).map (algebraMap k E) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral _))
  have := hsplit.mem_range_of_isRoot hne (i := (ι k L E).toRingHom) (x := r) ?_
  · exact this
  rw [Polynomial.mem_rootSet] at hr
  rw [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_map]
  have h1 : ((ι k L E).toRingHom).comp (algebraMap k E) = algebraMap k (Ω L) :=
    AlgHom.comp_algebraMap _
  rw [h1, ← Polynomial.aeval_def]
  have h2 := hr.2
  rwa [poly, Polynomial.aeval_map_algebraMap] at h2

theorem ι_prim_mem_rootSet : ι k L E (prim k E) ∈ (poly k L E).rootSet (Ω L) := by
  rw [Polynomial.mem_rootSet]
  refine ⟨poly_ne_zero k L E, ?_⟩
  rw [poly, Polynomial.aeval_map_algebraMap, Polynomial.aeval_algHom_apply, minpoly.aeval,
    map_zero]

/-- The image of `E` lies in the compositum. -/
theorem ι_mem_comp (x : E) : ι k L E x ∈ comp k L E := by
  have hle : IntermediateField.adjoin k {ι k L E (prim k E)} ≤ (comp k L E).restrictScalars k := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.subset_adjoin L _ (ι_prim_mem_rootSet k L E)
  have hx : ι k L E x ∈ (⊤ : IntermediateField k E).map (ι k L E) := ⟨x, trivial, rfl⟩
  rw [← adjoin_prim, IntermediateField.adjoin_map, Set.image_singleton] at hx
  exact hle hx

/-- `E` as a subfield of the compositum. -/
noncomputable def φ : E →ₐ[k] comp k L E where
  toFun x := ⟨ι k L E x, ι_mem_comp k L E x⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x y)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x y)
  commutes' r := Subtype.ext ((ι k L E).commutes r)

@[simp]
theorem coe_φ (x : E) : ((φ k L E x : comp k L E) : Ω L) = ι k L E x := rfl

/-- The `E`-algebra structure of the compositum. -/
noncomputable local instance algebraComp : Algebra E (comp k L E) := (φ k L E).toRingHom.toAlgebra

theorem algebraMap_comp_apply (x : E) : algebraMap E (comp k L E) x = φ k L E x := rfl

local instance isScalarTower_comp : IsScalarTower k E (comp k L E) :=
  IsScalarTower.of_algebraMap_eq fun r ↦ ((φ k L E).commutes r).symm

/-- Restriction `Gal(E·L/L) → Gal(E/k)`. -/
noncomputable def res : (comp k L E ≃ₐ[L] comp k L E) →* (E ≃ₐ[k] E) :=
  (AlgEquiv.restrictNormalHom E).comp (AlgEquiv.restrictScalarsHom k)

theorem φ_res (σ : comp k L E ≃ₐ[L] comp k L E) (x : E) :
    φ k L E (res k L E σ x) = σ (φ k L E x) :=
  AlgEquiv.restrictNormal_commutes (σ.restrictScalars k) E x

/-- Restriction to `E` is injective on `Gal(E·L/L)`. -/
theorem res_injective : Function.Injective (res k L E) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  have hfix : ∀ x ∈ (poly k L E).rootSet (comp k L E), σ x = x := by
    intro x hx
    have hx' : (x : Ω L) ∈ (poly k L E).rootSet (Ω L) := by
      rw [Polynomial.mem_rootSet] at hx ⊢
      refine ⟨hx.1, ?_⟩
      rw [show (x : Ω L) = algebraMap (comp k L E) (Ω L) x from rfl, Polynomial.aeval_algebraMap_apply,
        hx.2, map_zero]
    obtain ⟨e, he⟩ := mem_range_of_mem_rootSet k L E hx'
    have hxe : x = φ k L E e := Subtype.ext he.symm
    rw [hxe, ← φ_res, hσ, AlgEquiv.one_apply]
  have h := AlgHom.ext_of_adjoin_eq_top (IsSplittingField.adjoin_rootSet (comp k L E) (poly k L E))
    (φ₁ := (σ : comp k L E →ₐ[L] comp k L E)) (φ₂ := AlgHom.id L _) hfix
  exact AlgEquiv.ext fun x ↦ DFunLike.congr_fun h x

open scoped IsMulCommutative in
instance isMulCommutative_comp : IsMulCommutative (comp k L E ≃ₐ[L] comp k L E) :=
  ⟨⟨fun σ τ ↦ res_injective k L E (by rw [map_mul, map_mul, mul_comm])⟩⟩

instance isAbelianGalois_comp : IsAbelianGalois L (comp k L E) where

theorem algebraMap_res_smul (σ : comp k L E ≃ₐ[L] comp k L E) (x : 𝓞 E) :
    algebraMap (𝓞 E) (𝓞 (comp k L E)) (res k L E σ • x) =
      σ • algebraMap (𝓞 E) (𝓞 (comp k L E)) x :=
  RingOfIntegers.ext (φ_res k L E σ x)

/-- `E·L/L` is unramified at every finite prime when `E/k` is. -/
theorem isUnramifiedAt_comp
    (hfin : ∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal)
    (w : HeightOneSpectrum (𝓞 (comp k L E))) : Algebra.IsUnramifiedAt (𝓞 L) w.asIdeal := by
  rw [Ideal.isUnramifiedAt_iff_inertia_eq_bot (K := L)]
  rw [eq_bot_iff]
  intro σ hσ
  rw [Subgroup.mem_bot]
  let QE : HeightOneSpectrum (𝓞 E) :=
    ⟨w.asIdeal.under (𝓞 E), inferInstance, Ideal.under_ne_bot (𝓞 E) w.ne_bot⟩
  have hE := (Ideal.isUnramifiedAt_iff_inertia_eq_bot (K := k) QE.asIdeal).1 (hfin QE)
  have hres : res k L E σ ∈ QE.asIdeal.inertia (E ≃ₐ[k] E) := by
    rw [Ideal.mem_inertia]
    intro x
    show _ ∈ Ideal.comap _ _
    rw [Ideal.mem_comap, map_sub, algebraMap_res_smul]
    exact Ideal.mem_inertia.1 hσ _
  rw [hE, Subgroup.mem_bot] at hres
  exact res_injective k L E (by rw [hres, map_one])

theorem φ_res_symm (σ : comp k L E ≃ₐ[L] comp k L E) (x : E) :
    φ k L E ((res k L E σ).symm x) = σ.symm (φ k L E x) := by
  have h := φ_res k L E σ⁻¹ x
  rwa [map_inv] at h

/-- `E·L/L` is unramified at the infinite places when `E/k` is. -/
theorem isUnramifiedAtInfinitePlaces_comp [IsUnramifiedAtInfinitePlaces k E] :
    IsUnramifiedAtInfinitePlaces L (comp k L E) where
  isUnramified w := by
    rw [InfinitePlace.isUnramified_iff_stabilizer_eq_bot, eq_bot_iff]
    intro σ hσ
    rw [Subgroup.mem_bot]
    let v := w.comap (algebraMap E (comp k L E))
    have hv := (v.isUnramified k).stabilizer_eq_bot
    have hres : res k L E σ ∈ MulAction.stabilizer (E ≃ₐ[k] E) v := by
      rw [MulAction.mem_stabilizer_iff]
      have hw : σ • w = w := MulAction.mem_stabilizer_iff.1 hσ
      apply InfinitePlace.ext
      intro x
      rw [InfinitePlace.smul_apply]
      change w (algebraMap E (comp k L E) ((res k L E σ).symm x)) =
        w (algebraMap E (comp k L E) x)
      rw [algebraMap_comp_apply, algebraMap_comp_apply, φ_res_symm, ← InfinitePlace.smul_apply, hw]
    rw [hv, Subgroup.mem_bot] at hres
    exact res_injective k L E (by rw [hres, map_one])

/-- **Functoriality of the Hilbert class field, the class-number-one case.** If `E/k` is an
abelian extension unramified at every finite prime and every infinite place, and `L ⊇ k` has class
number one, then `E` embeds into `L` over `k` (the compositum `E·L` is unramified abelian over
`L`, hence lies in `H(L) = L`). -/
theorem nonempty_algHom_of_classNumber_eq_one
    (hfin : ∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 k) w.asIdeal)
    [IsUnramifiedAtInfinitePlaces k E] (hL : classNumber L = 1) : Nonempty (E →ₐ[k] L) := by
  have hH : hilbertClassField L = ⊥ :=
    IntermediateField.finrank_eq_one_iff.1 (by rw [finrank_hilbertClassField, hL])
  have := isUnramifiedAtInfinitePlaces_comp k L E
  have hle : comp k L E ≤ ⊥ := by
    have h := (fieldRange_le_hilbertClassField_iff (comp k L E).val).2
      ⟨isUnramifiedAt_comp k L E hfin, this⟩
    rwa [IntermediateField.fieldRange_val, hH] at h
  exact ⟨(((IntermediateField.botEquiv L (Ω L)).toAlgHom.comp
    (IntermediateField.inclusion hle)).restrictScalars k).comp (φ k L E)⟩

end Lift

/-! ### The Hilbert class field tower -/

/-- A number field, bundled as a type with its instances. -/
structure Layer where
  /-- The field. -/
  F : Type
  [field : Field F]
  [numberField : NumberField F]

attribute [instance] Layer.field Layer.numberField

/-- The layer above `X`: the Hilbert class field of `X`. -/
noncomputable def Layer.succ (X : Layer) : Layer := ⟨hilbertClassField X.F⟩

/-- The Hilbert class field tower `K = H⁰ ⊆ H¹ = H(K) ⊆ H² = H(H(K)) ⊆ ⋯`. -/
noncomputable def hilbertTower (K : Type) [Field K] [NumberField K] : ℕ → Layer
  | 0 => ⟨K⟩
  | n + 1 => (hilbertTower K n).succ

variable (K : Type) [Field K] [NumberField K]

noncomputable instance algebraTowerSucc (n : ℕ) :
    Algebra (hilbertTower K n).F (hilbertTower K (n + 1)).F :=
  inferInstanceAs (Algebra (hilbertTower K n).F (hilbertClassField (hilbertTower K n).F))

theorem finrank_tower_succ (n : ℕ) :
    Module.finrank (hilbertTower K n).F (hilbertTower K (n + 1)).F =
      classNumber (hilbertTower K n).F :=
  finrank_hilbertClassField (hilbertTower K n).F

/-- The inclusion of `K` into the `n`-th layer. -/
noncomputable def towerMap : (n : ℕ) → K →+* (hilbertTower K n).F
  | 0 => RingHom.id K
  | n + 1 => (algebraMap (hilbertTower K n).F (hilbertTower K (n + 1)).F).comp (towerMap n)

theorem finrank_rat_tower_succ (n : ℕ) :
    Module.finrank ℚ (hilbertTower K (n + 1)).F =
      Module.finrank ℚ (hilbertTower K n).F * classNumber (hilbertTower K n).F := by
  rw [← finrank_tower_succ, Module.finrank_mul_finrank]

theorem finrank_rat_le_of_ringHom {A B : Type} [Field A] [NumberField A] [Field B]
    [NumberField B] (f : A →+* B) : Module.finrank ℚ A ≤ Module.finrank ℚ B :=
  LinearMap.finrank_le_finrank_of_injective (f := f.toRatAlgHom.toLinearMap) f.injective

/-- If `K` lies in a number field `L` of class number one, every layer of the tower embeds in
`L`. -/
theorem nonempty_tower_ringHom {L : Type} [Field L] [NumberField L] (f : K →+* L)
    (hL : classNumber L = 1) (n : ℕ) : Nonempty ((hilbertTower K n).F →+* L) := by
  induction n with
  | zero => exact ⟨f⟩
  | succ n ih =>
    obtain ⟨g⟩ := ih
    let := g.toAlgebra
    obtain ⟨ψ⟩ := nonempty_algHom_of_classNumber_eq_one (hilbertTower K n).F L
      (hilbertClassField (hilbertTower K n).F) (isUnramifiedAt_hilbertClassField _) hL
    exact ⟨ψ.toRingHom⟩

end Aux.ch8_tower

open Aux.ch8_tower

/-- **`X62`** — Marcus, Exercises 8.32–8.33 (pp. 176–177), Hilbert class field towers.
The tower `K ⊆ H(K) ⊆ H(H(K)) ⊆ ⋯` (`hilbertTower K`, each layer the Hilbert class field of the
one below it, so `[Hⁿ⁺¹ : Hⁿ] = h(Hⁿ)`) is finite, i.e. from some layer on every step has degree
one, exactly when `K` is contained in a number field of class number one. -/
theorem X62 (K : Type) [Field K] [NumberField K] :
    (∃ n, ∀ m, n ≤ m →
      Module.finrank (hilbertTower K m).F (hilbertTower K (m + 1)).F = 1) ↔
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L), classNumber L = 1 := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨(hilbertTower K n).F, inferInstance, inferInstance, (towerMap K n).toAlgebra, ?_⟩
    rw [← finrank_tower_succ]
    exact hn n le_rfl
  · rintro ⟨L, _, _, _, hL⟩
    set d : ℕ → ℕ := fun n ↦ Module.finrank ℚ (hilbertTower K n).F with hd
    have hpos : ∀ n, 0 < classNumber (hilbertTower K n).F := fun n ↦ classNumber_pos _
    have hmono : Monotone d := monotone_nat_of_le_succ fun n ↦ by
      simp only [hd]
      rw [finrank_rat_tower_succ]
      exact Nat.le_mul_of_pos_right _ (hpos n)
    have hbdd : BddAbove (Set.range d) := ⟨Module.finrank ℚ L, by
      rintro _ ⟨n, rfl⟩
      obtain ⟨g⟩ := nonempty_tower_ringHom K (algebraMap K L) hL n
      exact finrank_rat_le_of_ringHom g⟩
    obtain ⟨n, hn⟩ := Nat.sSup_mem (Set.range_nonempty d) hbdd
    refine ⟨n, fun m hm ↦ ?_⟩
    have h1 : d (m + 1) ≤ d n := hn ▸ le_csSup hbdd ⟨m + 1, rfl⟩
    have h2 : d n ≤ d m := hmono hm
    have h3 : d (m + 1) = d m * classNumber (hilbertTower K m).F := finrank_rat_tower_succ K m
    have h4 : 0 < d m := Module.finrank_pos
    rw [finrank_tower_succ]
    nlinarith [hpos m]

end Marcus
