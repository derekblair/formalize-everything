/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Decomposition
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Subalgebra

/-! # Corollary 17.3D. Left coefficients

Adapted from TauCeti PBW.Decomposition (Apache 2.0). Humphreys puts the
subalgebra first, so the complementary monomials have coefficients on the left.
-/
noncomputable section
namespace HumphreysCh5
open Module TauCeti TauCeti.UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w₁ w₂
variable {R : Type u} {L : Type v} [Field R] [LieRing L] [LieAlgebra R L]
variable (A : LieSubalgebra R L) {B : Submodule R L} (hA : IsCompl (A : Submodule R L) B)
  {ιA : Type w₁} {ιB : Type w₂} (bA : Basis ιA R A) (bB : Basis ιB R B)
local notation "U" => UniversalEnvelopingAlgebra R L

/-- The basis of `L` listing the basis `bA` of the subalgebra before the complement. -/
private noncomputable def adaptedBasis : Basis (ιA ⊕ₗ ιB) R L :=
  ((bA.prod bB).map (Submodule.prodEquivOfIsCompl (A : Submodule R L) B hA)).reindex toLex

private theorem adaptedBasis_inl (i : ιA) :
    adaptedBasis A hA bA bB (Sum.inlₗ i) = (bA i : L) := by
  simp only [adaptedBasis, Basis.coe_reindex, toLex_symm_eq, Function.comp_apply, ofLex_toLex,
    Basis.map_apply, Basis.prod_apply, LinearMap.coe_inl, Sum.elim_inl]
  rw [Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, add_zero]

private theorem adaptedBasis_inr (j : ιB) :
    adaptedBasis A hA bA bB (Sum.inrₗ j) = (bB j : L) := by
  simp only [adaptedBasis, Basis.coe_reindex, toLex_symm_eq, Function.comp_apply, ofLex_toLex,
    Basis.map_apply, Basis.prod_apply, LinearMap.coe_inr, Sum.elim_inr]
  rw [Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, zero_add]

/-- Exponent vectors over the ordered sum, split into their two halves. -/
private noncomputable def sumExponentEquiv : ((ιA →₀ ℕ) × (ιB →₀ ℕ)) ≃ (ιA ⊕ₗ ιB →₀ ℕ) :=
  Finsupp.sumFinsuppEquivProdFinsupp.symm.trans (Finsupp.domCongr toLex).toEquiv

private theorem sumExponentEquiv_apply (α : ιA →₀ ℕ) (β : ιB →₀ ℕ) :
    sumExponentEquiv (α, β) = α.mapDomain Sum.inlₗ + β.mapDomain Sum.inrₗ := by
  ext x
  obtain ⟨i | j, rfl⟩ := toLex.surjective x
  · simp only [sumExponentEquiv, Equiv.trans_apply, Finsupp.coe_add, Pi.add_apply]
    simp [Finsupp.mapDomain_of_notMem_range,
      Finsupp.mapDomain_apply_of_injective (f := Sum.inlₗ (β := ιB))
        (toLex.injective.comp Sum.inl_injective) α i]
  · simp only [sumExponentEquiv, Equiv.trans_apply, Finsupp.coe_add, Pi.add_apply]
    simp [Finsupp.mapDomain_of_notMem_range,
      Finsupp.mapDomain_apply_of_injective (f := Sum.inrₗ (α := ιA))
        (toLex.injective.comp Sum.inr_injective) β j]

variable [LinearOrder ιA] [LinearOrder ιB]
noncomputable def leftBasis :
    Basis ((ιA →₀ ℕ) × (ιB →₀ ℕ)) R U :=
  (adaptedBasis A hA bA bB).pbwBasis.reindex sumExponentEquiv.symm

/-- A relative PBW basis vector is an ordered subalgebra monomial times a complement monomial. -/
theorem leftBasis_apply
    (α : ιA →₀ ℕ) (β : ιB →₀ ℕ) :
    leftBasis A hA bA bB (α, β) =
      UniversalEnvelopingAlgebra.map R A.incl (bA.pbwBasis α) *
        pbwMonomial R L (fun i ↦ (bB i : L)) (β.toMultiset.sort (· ≤ ·)) := by
  -- The exponent vector of `(α, β)` is the sum of the two halves, pushed into `ιA ⊕ₗ ιB`.
  have hexp : (sumExponentEquiv (α, β)).toMultiset =
      α.toMultiset.map Sum.inlₗ + β.toMultiset.map Sum.inrₗ := by
    rw [sumExponentEquiv_apply, Finsupp.toMultiset_add, Finsupp.toMultiset_map,
      Finsupp.toMultiset_map]
  -- Every subalgebra index precedes every complement index, so the sorted list splits in two.
  have hle : ∀ a ∈ α.toMultiset.map Sum.inlₗ, ∀ b ∈ β.toMultiset.map (Sum.inrₗ (α := ιA)),
      a ≤ b := by
    simp only [Multiset.mem_map]
    rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩
    exact Sum.Lex.inl_le_inr i j
  have hsort : (sumExponentEquiv (α, β)).toMultiset.sort (· ≤ ·) =
      (α.toMultiset.sort (· ≤ ·)).map Sum.inlₗ ++ (β.toMultiset.sort (· ≤ ·)).map Sum.inrₗ := by
    rw [hexp, Multiset.sort_add _ hle,
      Multiset.map_sort Sum.inlₗ α.toMultiset (fun a b : ιA ↦ a ≤ b)
        (fun a b : ιA ⊕ₗ ιB ↦ a ≤ b) (fun _ _ _ _ ↦ Sum.Lex.inl_le_inl_iff.symm),
      Multiset.map_sort Sum.inrₗ β.toMultiset (fun a b : ιB ↦ a ≤ b)
        (fun a b : ιA ⊕ₗ ιB ↦ a ≤ b) (fun _ _ _ _ ↦ Sum.Lex.inr_le_inr_iff.symm)]
  -- The monomial of the concatenation is the product of the two monomials.
  rw [leftBasis, Basis.reindex_apply, Equiv.symm_symm, Basis.pbwBasis_apply,
    Basis.pbwBasis_apply, map_pbwMonomial, hsort, pbwMonomial_append]
  simp only [pbwMonomial_def, List.map_map, Function.comp_def, adaptedBasis_inl, adaptedBasis_inr,
    LieSubalgebra.coe_incl]

/-- Unique finite expansion with coefficients in U(A). The single-coordinate
formula specifies the action of every coefficient, not just the scalars. -/
theorem corollary_17_3D (hc : IsCompl (A : Submodule R L) B) :
    Function.Injective (UniversalEnvelopingAlgebra.map R A.incl) ∧
    ∃ e : ((ιB →₀ ℕ) →₀ UniversalEnvelopingAlgebra R A) ≃ₗ[R] U,
      ∀ β u, e (Finsupp.single β u) = UniversalEnvelopingAlgebra.map R A.incl u *
        pbwMonomial R L (fun i ↦ (bB i : L)) (β.toMultiset.sort (· ≤ ·)) := by
  classical
  let a := Module.Free.chooseBasis R A
  letI : LinearOrder (Module.Free.ChooseBasisIndex R A) := IsWellOrder.linearOrder WellOrderingRel
  let D := (leftBasis A hc a bB).reindex (Equiv.prodComm _ _)
  let e := (Finsupp.lcongr (Equiv.refl (ιB →₀ ℕ)) a.pbwBasis.repr).trans
    ((Finsupp.curryLinearEquiv R).symm.trans D.repr.symm)
  refine ⟨map_injective R A.incl Subtype.val_injective, e, ?_⟩
  intro β
  let m := pbwMonomial R L (fun i ↦ (bB i : L)) (β.toMultiset.sort (· ≤ ·))
  let f := e.toLinearMap.comp (Finsupp.lsingle β)
  let g := (LinearMap.mulRight R m).comp (UniversalEnvelopingAlgebra.map R A.incl).toLinearMap
  suffices f = g from fun u => DFunLike.congr_fun this u
  apply a.pbwBasis.ext
  intro α
  change e (Finsupp.single β (a.pbwBasis α)) = _
  simp only [e, LinearEquiv.trans_apply, Finsupp.lcongr_single, Equiv.refl_apply,
    Basis.repr_self]
  change D.repr.symm (Finsupp.single β (Finsupp.single α (1 : R))).uncurry = _
  rw [Finsupp.uncurry_single, Basis.repr_symm_single]
  simp [D, leftBasis_apply, g, m]

end HumphreysCh5
