/-
Copyright (c) 2026 Formalize Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Humphreys.Ch4.InnerAutomorphisms16
import Humphreys.Ch4.StandardBorel16
import Mathlib.Algebra.Lie.SemiDirect

/-! # Elementary automorphisms preserve module isomorphism classes

For a finite-dimensional module M, lift an elementary automorphism through the
projection of the semidirect sum of L with the abelian ideal M. Restriction
to that ideal intertwines the original representation with its twist.
-/

open LieAlgebra LieAlgebra.SemiDirectSum HumphreysCh1

noncomputable section
namespace HumphreysCh4

/-- An elementary automorphism lifts to an intertwiner on every finite-dimensional
module. Applied to simple highest-weight modules, this identifies the intersection
of the inner group with the diagram automorphisms in §16.5. -/
theorem exists_intertwiner_of_mem_elementaryAutGroup
    {F L : Type*} [Field F] [CharZero F] [IsAlgClosed F] [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] {g : autGroup F L} (hg : g ∈ elementaryAutGroup F L)
    (M : Type*) [AddCommGroup M] [Module F M] [LieRingModule L M] [LieModule F L M]
    [FiniteDimensional F M] :
    ∃ T : M ≃ₗ[F] M, ∀ x m, T ⁅x,m⁆ = ⁅autGroupToLieEquiv g x, T m⁆ := by
  let : LieRing M :=
    { ‹AddCommGroup M› with
      bracket := fun _ _ => 0
      add_lie := fun _ _ _ => (zero_add _).symm
      lie_add := fun _ _ _ => (zero_add _).symm
      lie_self := fun _ => rfl
      leibniz_lie := fun _ _ _ => (zero_add _).symm }
  let : LieAlgebra F M := ⟨fun c _ _ => (smul_zero c).symm⟩
  let ψ : L →ₗ⁅F⁆ LieDerivation F M M :=
    { toFun := fun x =>
        { LieModule.toEnd F L M x with
          leibniz' := fun _ _ => by change ⁅x,(0 : M)⁆ = 0 - 0; simp }
      map_add' := fun x y => by ext m; exact add_lie x y m
      map_smul' := fun c x => by ext m; exact smul_lie c x m
      map_lie' := fun {x y} => by ext m; exact eq_sub_of_add_eq (leibniz_lie x y m).symm }
  let A := M ⋊⁅ψ⁆ L
  have : FiniteDimensional F A := Module.Finite.equiv (toProdl ψ).symm
  obtain ⟨a, _, ha⟩ := lemma_16_1 (projr_surjective ψ) hg
  let e := autGroupToLieEquiv a
  have right (z : A) : (e z).right = autGroupToLieEquiv g z.right := ha z
  have right0 (m : M) : (e (inl ψ m)).right = 0 := (right _).trans (map_zero _)
  let T : M →ₗ[F] M := (projl ψ).comp (e.toLinearMap.comp (inl ψ).toLinearMap)
  have lift (m : M) : e (inl ψ m) = inl ψ (T m) := SemiDirectSum.ext rfl (right0 m)
  have inj : Function.Injective T := fun x y h => inl_injective ψ
    (e.injective ((lift x).trans ((congrArg (inl ψ) h).trans (lift y).symm)))
  let iso := LinearEquiv.ofInjectiveEndo T inj
  refine ⟨iso, fun x m => ?_⟩
  have act (z : A) (v : M) : ⁅z,inl ψ v⁆ = inl ψ ⁅z.right,v⁆ := by
    apply SemiDirectSum.ext
    · change 0 + ⁅z.right,v⁆ - ⁅(0 : L),z.left⁆ = ⁅z.right,v⁆
      simp
    · exact lie_zero _
  have eq := e.map_lie (inr ψ x) (inl ψ m)
  rw [act, lift, lift, act, right] at eq
  exact inl_injective ψ eq

/-- If an inner automorphism stabilizes both a Cartan and its standard Borel,
then its restriction to the Cartan preserves the highest weight of every
finite-dimensional module having a unique highest weight. -/
theorem innerAut_fixes_highestWeight
    {F L : Type*} [Field F] [CharZero F] [IsAlgClosed F] [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] [IsKilling F L] (H : LieSubalgebra F L)
    [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L] (b : (IsKilling.rootSystem H).Base)
    {g : autGroup F L} (hg : g ∈ innerAutSubgroup F L)
    (hH : H.map (autGroupToLieEquiv g).toLieHom = H)
    (hB : (TauCeti.borelSubalgebra H b).map (autGroupToLieEquiv g).toLieHom =
      TauCeti.borelSubalgebra H b)
    {M : Type*} [AddCommGroup M] [Module F M] [LieRingModule L M] [LieModule F L M]
    [FiniteDimensional F M] (weight₀ : Module.Dual F H) {v : M} (hv : v ≠ 0)
    (weight : ∀ h : H, ⁅(h : L),v⁆ = weight₀ h • v)
    (highest : ∀ n ∈ TauCeti.positiveNilradical H b, ⁅n,v⁆ = 0)
    (unique : ∀ (μ : Module.Dual F H) (w : M), w ≠ 0 → (∀ h : H, ⁅(h : L),w⁆ = μ h • w) →
      (∀ n ∈ TauCeti.positiveNilradical H b, ⁅n,w⁆ = 0) → μ = weight₀) :
    ∀ h : H, weight₀ (((autGroupToLieEquiv g).ofSubalgebras H H hH).symm h) = weight₀ h := by
  let e := autGroupToLieEquiv g
  let r := e.ofSubalgebras H H hH
  have he : g ∈ elementaryAutGroup F L := by
    rwa [elementaryAutGroup_eq_innerAutSubgroup]
  obtain ⟨T,hT⟩ := exists_intertwiner_of_mem_elementaryAutGroup he M
  let μ := weight₀.comp r.symm.toLinearMap
  have eq : μ = weight₀ := by
    apply unique μ (T v) (T.map_ne_zero_iff.mpr hv)
    · intro h
      have eq := hT ((r.symm h : H) : L) v
      rw [weight, map_smul] at eq
      change _ = ⁅e (e.symm h), T v⁆ at eq
      rw [e.apply_symm_apply] at eq
      exact eq.symm
    · intro n hn
      have nb := TauCeti.positiveNilradical_le_borelSubalgebra H b hn
      have nB : e.symm n ∈ TauCeti.borelSubalgebra H b := by
        have nz : n ∈ (TauCeti.borelSubalgebra H b).map e.toLieHom := hB.symm ▸ nb
        obtain ⟨u,hu,eq⟩ := nz
        change e u = n at eq
        simpa [← eq] using hu
      have nn := (isNilpotent_ad_iff_mem_positiveNilradical H b nb).mpr hn
      have ns := e.symm.toLieHom.isNilpotent_ad_of_surjective e.symm.surjective nn
      have eq := hT (e.symm n) v
      rw [highest _ ((isNilpotent_ad_iff_mem_positiveNilradical H b nB).mp ns), map_zero] at eq
      change 0 = ⁅e (e.symm n), T v⁆ at eq
      rwa [e.apply_symm_apply, eq_comm] at eq
  exact fun h => LinearMap.congr_fun eq h

/-- The fundamental weights distinguish elements of the Cartan subalgebra. An
automorphism of the Cartan fixing all dominant integral weights under pullback
therefore fixes the Cartan pointwise. -/
theorem eq_self_of_fixes_dominantWeights
    {F L : Type*} [Field F] [CharZero F] [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] [IsKilling F L] (H : LieSubalgebra F L)
    [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L] (b : (IsKilling.rootSystem H).Base)
    (e : H ≃ₗ[F] H)
    (fix : ∀ p : Module.Dual F H, (∀ j ∈ b.support, ∃ n : ℕ,
      p ((IsKilling.rootSystem H).coroot j) = n) → ∀ h : H, p (e.symm h) = p h) :
    ∀ h : H, e h = h := by
  classical
  let c := b.toCoweightBasis
  have hd (i : b.support) : ∀ j ∈ b.support, ∃ n : ℕ,
      c.dualBasis i ((IsKilling.rootSystem H).coroot j) = n := by
    intro j hj
    let k : b.support := ⟨j,hj⟩
    have hk : c k = (IsKilling.rootSystem H).coroot j := b.toCoweightBasis_apply k
    rw [← hk]
    by_cases hi : i = k
    · subst i; exact ⟨1, by simp⟩
    · exact ⟨0, by simp [hi]⟩
  intro h
  apply c.repr.injective
  ext i
  have fixed := fix _ (hd i) (e h)
  simpa [Module.Basis.dualBasis_apply] using fixed.symm

end HumphreysCh4
