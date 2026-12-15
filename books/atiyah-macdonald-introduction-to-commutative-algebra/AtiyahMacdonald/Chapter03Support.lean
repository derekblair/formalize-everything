module

public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Spectrum.Prime.Module
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! # Support of modules (Exercise 19) -/

public section

namespace AtiyahMacdonald.Chapter03

open Module TensorProduct PrimeSpectrum
open scoped DirectSum

variable {A M N P : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]

theorem exercise19Exact (I : Ideal A) (f : M →ₗ[A] N) (g : N →ₗ[A] P)
    (hf : Function.Injective f) (he : Function.Exact f g) (hg : Function.Surjective g) :
    (Nontrivial M ↔ (support A M).Nonempty) ∧
    support A (A ⧸ I) = zeroLocus I ∧
    support A N = support A M ∪ support A P := by
  refine ⟨nonempty_support_iff.symm, ?_, support_of_exact he hf hg⟩
  rw [support_eq_zeroLocus, Ideal.annihilator_quotient]

theorem exercise19Sum (A : Type*) [CommRing A] {ι : Type*} (V : ι → Type*)
    [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)] :
    support A (⨁ i, V i) = ⋃ i, support A (V i) := by
  classical
  apply Set.Subset.antisymm
  · intro p hp
    by_contra hn
    apply (notMem_support_iff'.mpr ?_) hp
    intro x
    induction x using DirectSum.induction_on with
    | zero => exact ⟨1, p.isPrime.one_notMem, smul_zero _⟩
    | of i x =>
      obtain ⟨r, hr, hx⟩ := notMem_support_iff'.mp
        (show p ∉ support A (V i) from fun h => hn (Set.mem_iUnion.mpr ⟨i, h⟩)) x
      refine ⟨r, hr, ?_⟩
      change r • DirectSum.lof A ι V i x = 0
      rw [← map_smul, hx, map_zero]
    | add x y h k =>
      obtain ⟨r, hr, hx⟩ := h
      obtain ⟨s, hs, hy⟩ := k
      exact ⟨r * s, p.isPrime.mul_notMem hr hs, by
        rw [smul_add, mul_smul, smul_comm r s, hx, smul_zero, mul_smul, hy, smul_zero, add_zero]⟩
  · exact Set.iUnion_subset fun i => support_subset_of_injective (DirectSum.lof A ι V i)
      (DirectSum.of_injective i)

theorem exercise19Finite (M : Type*) [AddCommGroup M] [Module A M] [Module.Finite A M]
    (I : Ideal A) :
    support A M = zeroLocus (annihilator A M) ∧ IsClosed (support A M) ∧
    support A (M ⧸ I • (⊤ : Submodule A M)) = zeroLocus (I ⊔ annihilator A M : Ideal A) := by
  refine ⟨support_eq_zeroLocus, isClosed_support, ?_⟩
  rw [support_quotient, support_eq_zeroLocus, zeroLocus_sup, Set.inter_comm]

theorem exercise19Tensor (A M N : Type*) [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [Module.Finite A M] [Module.Finite A N] :
    support A (M ⊗[A] N) = support A M ∩ support A N := by
  ext p
  simp only [Set.mem_inter_iff, mem_support_iff_nontrivial_residueField_tensorProduct]
  let k := p.asIdeal.ResidueField
  let e := (AlgebraTensorModule.cancelBaseChange A k k (k ⊗[A] M) N).toEquiv.trans
    (AlgebraTensorModule.assoc A A A k M N).toEquiv
  rw [← e.nontrivial_congr]
  constructor
  · intro h
    constructor <;> by_contra! hn <;> exact not_nontrivial_iff_subsingleton.mpr inferInstance h
  · rintro ⟨h, k'⟩
    infer_instance

theorem exercise19Base (A B M : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [Module.Finite A M] :
    support B (B ⊗[A] M) = comap (algebraMap A B) ⁻¹' support A M := by
  ext q
  let p := comap (algebraMap A B) q
  let k := p.asIdeal.ResidueField
  let L := q.asIdeal.ResidueField
  let φ : k →ₐ[A] L := Ideal.ResidueField.mapₐ p.asIdeal q.asIdeal (Algebra.ofId A B) rfl
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower A k L := IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  rw [Set.mem_preimage, mem_support_iff_nontrivial_residueField_tensorProduct,
    mem_support_iff_nontrivial_residueField_tensorProduct,
    (AlgebraTensorModule.cancelBaseChange A B B L M).toEquiv.nontrivial_congr,
    ← (AlgebraTensorModule.cancelBaseChange A k k L M).toEquiv.nontrivial_congr]
  exact FaithfullyFlat.nontrivial_tensorProduct_iff_right k L

end AtiyahMacdonald.Chapter03
