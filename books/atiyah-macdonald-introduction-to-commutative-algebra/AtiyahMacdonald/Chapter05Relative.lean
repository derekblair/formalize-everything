module

public import AtiyahMacdonald.Chapter05Normalization
public import AtiyahMacdonald.Chapter05Extension
public import Mathlib.RingTheory.MvPolynomial.Localization

public section

namespace AtiyahMacdonald.Chapter05

open MvPolynomial Algebra
open scoped TensorProduct nonZeroDivisors

namespace Relative

variable {A B K T : Type*} [CommRing A] [IsDomain A] [CommRing B] [Algebra A B]
  [Field K] [Algebra A K] [IsFractionRing A K] [CommRing T] [Algebra A T]
  [Algebra B T] [IsScalarTower A B T] [Algebra K T] [IsScalarTower A K T]

/-- Scaling all variables by a nonzero scalar preserves a normalization. -/
private theorem scale {n : ℕ} (g : MvPolynomial (Fin n) K →ₐ[K] T)
    (hg : Function.Injective g) (ht : g.IsIntegral) {c : K} (hc : c ≠ 0) :
    let f := aeval (R := K) fun i ↦ c • g (X i)
    Function.Injective f ∧ f.IsIntegral := by
  intro f
  let u (a : K) : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
    aeval fun i ↦ a • X i
  have h : (u c⁻¹).comp (u c) = AlgHom.id _ _ := by
    ext i
    simp [u, smul_inv_smul₀ hc]
  have h' : (u c).comp (u c⁻¹) = AlgHom.id _ _ := by
    ext i
    simp [u, inv_smul_smul₀ hc]
  rw [show f = g.comp (u c) by ext; simp [f, u]]
  exact ⟨hg.comp (Function.LeftInverse.injective (g := u c⁻¹) fun p ↦ DFunLike.congr_fun h p),
    RingHom.IsIntegral.trans _ _ (RingHom.isIntegral_of_surjective (u c).toRingHom
      fun p ↦ ⟨u c⁻¹ p, DFunLike.congr_fun h' p⟩) ht⟩

variable [IsLocalization (algebraMapSubmonoid B A⁰) T]

include A in
private theorem generic (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    [Algebra K T] [IsScalarTower A K T] [Nontrivial T] [Algebra.FiniteType K T] :
    ∃ n : ℕ, ∃ y : Fin n → B, AlgebraicIndependent A y ∧
      (aeval (R := K) (algebraMap B T ∘ y)).IsIntegral := by
  obtain ⟨n, g, hg, ht⟩ := exercise16 K T
  let M := algebraMapSubmonoid B A⁰
  let x (i : Fin n) := g (X i)
  let y (i : Fin n) := IsLocalization.integerMultiple M Finset.univ x ⟨i, Finset.mem_univ i⟩
  obtain ⟨a, ha, he⟩ := (IsLocalization.commonDenom M Finset.univ x).property
  have hc : algebraMap A K a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr (nonZeroDivisors.ne_zero ha)
  have eq : algebraMap B T ∘ y = fun i ↦ algebraMap A K a • g (X i) := by
    funext i
    change algebraMap B T (IsLocalization.integerMultiple M Finset.univ x _) = _
    rw [IsLocalization.map_integerMultiple, Submonoid.smul_def, ← he,
      algebraMap_smul, algebraMap_smul]
  have h : AlgebraicIndependent K (algebraMap B T ∘ y) ∧
      (aeval (R := K) (algebraMap B T ∘ y)).IsIntegral := by
    rw [eq]
    exact scale g hg ht hc
  exact ⟨n, y, AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom A B T)
    (h.1.restrictScalars (IsFractionRing.injective A K)), h.2⟩

attribute [local instance] MvPolynomial.algebraMvPolynomial

omit [IsLocalization (algebraMapSubmonoid B A⁰) T] in
/-- Clear a monic equation over K[Y] using only constants from A. -/
private theorem descend {n : ℕ} {y : Fin n → B}
    (hj : Function.Injective (algebraMap B T))
    (h : (aeval (R := K) (algebraMap B T ∘ y)).IsIntegral) (b : B) :
    ∃ a : A, a ≠ 0 ∧ IsIntegral (adjoin A (Set.range y)) (a • b) := by
  let R := MvPolynomial (Fin n) A
  let U := MvPolynomial (Fin n) K
  let f : R →ₐ[A] B := aeval y
  let g : U →ₐ[K] T := aeval (algebraMap B T ∘ y)
  let := f.toAlgebra
  let := g.toAlgebra
  let := (algebraMap B T |>.comp f.toRingHom).toAlgebra
  have : IsScalarTower R B T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R U T := by
    apply IsScalarTower.of_algebraMap_eq
    intro p
    change algebraMap B T (aeval y p) =
      aeval (algebraMap B T ∘ y) (MvPolynomial.map (algebraMap A K) p)
    rw [aeval_map_algebraMap]
    exact comp_aeval_apply y (IsScalarTower.toAlgHom A B T) p
  obtain ⟨⟨_, a, ha, rfl⟩, hm⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (A⁰.map (C (σ := Fin n)))
      (Rₘ := U) (algebraMap B T b) (h _)
  have eq : algebraMap B T (a • b) = (C a : R) • algebraMap B T b := by
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A B T,
      Algebra.smul_def, IsScalarTower.algebraMap_apply R B T]
    change _ = algebraMap B T (aeval y (C a)) * _
    rw [aeval_C, ← IsScalarTower.algebraMap_apply A B T]
  have hi : IsIntegral R (a • b) :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom R B T) hj).mp (by
      change IsIntegral R (algebraMap B T (a • b))
      rw [eq]
      exact hm)
  let D := adjoin A (Set.range y)
  let φ : R →ₐ[A] D := f.codRestrict D fun p ↦ by
    rw [show D = f.range from adjoin_range_eq_range_aeval A y]
    exact ⟨p, rfl⟩
  exact ⟨a, nonZeroDivisors.ne_zero ha, hi.map_of_comp_eq φ.toRingHom (RingHom.id B) rfl⟩

/-- Inverting a common multiple makes every generator integral. Fractions
of arbitrary elements then use only units from the localized base. -/
private theorem principal (D : Type*) [CommRing D] [Algebra D B]
    (s : Finset B) (hs : adjoin D (s : Set B) = ⊤) (u : D)
    (h : ∀ b ∈ s, ∃ d : D, d ∣ u ∧ IsIntegral D (d • b)) :
    (IsLocalization.Away.map (Localization.Away u) (Localization.Away (algebraMap D B u))
      (algebraMap D B) u).IsIntegral := by
  let R := Localization.Away u
  let S := Localization.Away (algebraMap D B u)
  let f := IsLocalization.Away.map R S (algebraMap D B) u
  let := f.toAlgebra
  have : IsScalarTower D R S := IsScalarTower.of_algebraMap_eq fun d ↦
    (IsLocalization.map_eq (M := Submonoid.powers u)
      (T := Submonoid.powers (algebraMap D B u)) (g := algebraMap D B)
      (S := R) (Q := S) (by rintro _ ⟨n, rfl⟩; exact ⟨n, (map_pow _ _ _).symm⟩) d).symm
  have cancel (d : D) (hd : IsUnit (algebraMap D R d)) (z : S)
      (hz : IsIntegral R (d • z)) : IsIntegral R z := by
    obtain ⟨v, hv⟩ := hd
    rw [← IsScalarTower.algebraMap_smul R d, ← hv] at hz
    simpa [smul_smul] using hz.smul (↑v⁻¹ : R)
  have hu := IsLocalization.Away.algebraMap_isUnit (S := R) u
  have hall (b : B) : IsIntegral R (algebraMap B S b) := by
    let j := IsScalarTower.toAlgHom D B S
    suffices hh : ⊤ ≤ ((integralClosure R S).restrictScalars D).comap j from hh Algebra.mem_top
    rw [← hs]
    apply Algebra.adjoin_le
    intro a ha
    obtain ⟨d, hd, hi⟩ := h a ha
    apply cancel d (isUnit_of_dvd_unit (map_dvd (algebraMap D R) hd) hu) (j a)
    rw [← map_smul]
    exact (hi.map j).tower_top
  intro z
  change IsIntegral R z
  obtain ⟨⟨b, t, n, ht⟩, hb⟩ := IsLocalization.surj
    (Submonoid.powers (algebraMap D B u)) z
  apply cancel (u ^ n) (by rw [map_pow]; exact hu.pow n)
  change algebraMap D B u ^ n = t at ht
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply D B S, map_pow, ht, mul_comm]
  change z * algebraMap B S t = algebraMap B S b at hb
  rw [hb]
  exact hall b

end Relative

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Exercise 20. One principal open in the base works for all generators.
The ring map is induced by the inclusion of A[y] into B. -/
theorem exercise20 (A B : Type*) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra A B] [FaithfulSMul A B] [Algebra.FiniteType A B] :
    ∃ (u : A) (_ : u ≠ 0) (n : ℕ) (y : Fin n → B), AlgebraicIndependent A y ∧
      let D := adjoin A (Set.range y)
      let d := algebraMap A D u
      (IsLocalization.Away.map (Localization.Away d) (Localization.Away (algebraMap D B d))
        (algebraMap D B) d).IsIntegral := by
  classical
  let K := FractionRing A
  let T := K ⊗[A] B
  have : Nontrivial T := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain
    A K B (IsFractionRing.injective A K) (FaithfulSMul.algebraMap_injective A B)
  have hj : Function.Injective (algebraMap B T) := by
    apply IsLocalization.injective T (M := algebraMapSubmonoid B A⁰)
    rintro _ ⟨a, ha, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).mpr
        (nonZeroDivisors.ne_zero ha))
  obtain ⟨n, y, hy, ht⟩ := Relative.generic (A := A) (B := B) (T := T) K
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := A) (A := B)
  choose a ha hi using Relative.descend (A := A) (K := K) (y := y) hj ht
  let D := adjoin A (Set.range y)
  have hs' : adjoin D (s : Set B) = ⊤ := by
    have h : adjoin A (s : Set B) ≤ (adjoin D (s : Set B)).restrictScalars A :=
      Algebra.adjoin_le fun _ hb ↦ Algebra.subset_adjoin hb
    rw [hs] at h
    exact top_unique fun b _ ↦ h (Algebra.mem_top (x := b))
  refine ⟨∏ b ∈ s, a b, Finset.prod_ne_zero_iff.mpr (fun b _ ↦ ha b), n, y, hy,
    Relative.principal D s hs' _ ?_⟩
  intro b hb
  refine ⟨algebraMap A D (a b), map_dvd _ (Finset.dvd_prod_of_mem a hb), ?_⟩
  rw [algebraMap_smul]
  exact hi b

end AtiyahMacdonald.Chapter05
