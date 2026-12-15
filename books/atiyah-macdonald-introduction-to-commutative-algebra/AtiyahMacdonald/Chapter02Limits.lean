module

public import Mathlib.Algebra.Colimit.Finiteness
public import Mathlib.LinearAlgebra.TensorProduct.DirectLimit
public import Mathlib.Algebra.Exact.Basic

/-! # Chapter 2. Direct limits of modules -/

public section

open Module Module.DirectLimit TensorProduct

namespace AtiyahMacdonald.Chapter02.Exercises

variable {A ι : Type*} [CommRing A] [Preorder ι] [DecidableEq ι]
  {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)]
  (f : ∀ i j, i ≤ j → V i →ₗ[A] V j)
  {M : Type*} [AddCommGroup M] [Module A M]

/-- Compatibility of the structure maps in the direct sum quotient. -/
theorem exercise14 {i j : ι} (h : i ≤ j) :
    (of A ι V f j).comp (f i j h) = of A ι V f i :=
  LinearMap.ext fun _ => of_f

theorem exercise15 [Nonempty ι] [IsDirectedOrder ι] [DirectedSystem V (f · · ·)]
    (z : Module.DirectLimit V f) :
    (∃ i x, of A ι V f i x = z) ∧
    ∀ i x, of A ι V f i x = 0 → ∃ j h, f i j h x = 0 :=
  ⟨exists_of z, fun _ _ e => of.zero_exact e⟩

theorem exercise16 (g : ∀ i, V i →ₗ[A] M)
    (h : ∀ i j e x, g j (f i j e x) = g i x) :
    ∃! p : Module.DirectLimit V f →ₗ[A] M, ∀ i, p.comp (of A ι V f i) = g i := by
  refine ⟨Module.DirectLimit.lift A ι V f g h, fun i => LinearMap.ext fun x => lift_of g h x,
    fun p hp => Module.DirectLimit.hom_ext fun i => ?_⟩
  rw [hp]
  exact LinearMap.ext fun x => (lift_of g h x).symm

/-- Use a monotone indexing of the directed family, in particular its inclusion preorder. -/
theorem exercise17 [Nonempty ι] [IsDirectedOrder ι] (S : ι → Submodule A M)
    (hs : Monotone S) :
    (∀ x : M, x ∈ ⨆ i, S i ↔ ∃ i, x ∈ S i) ∧
    Nonempty (Module.DirectLimit (fun i => ↥(S i))
      (fun _ _ e => Submodule.inclusion (hs e)) ≃ₗ[A] ↥(⨆ i, S i)) := by
  have mem (x : M) : x ∈ ⨆ i, S i ↔ ∃ i, x ∈ S i :=
    Submodule.mem_iSup_of_directed S hs.directed_le
  let g := fun i => Submodule.inclusion (le_iSup S i)
  refine ⟨mem, ⟨LinearEquiv.ofBijective
    (Module.DirectLimit.lift _ _ _ _ g (fun _ _ _ _ => rfl))
    ⟨lift_injective _ _ (fun i => Submodule.inclusion_injective _), ?_⟩⟩⟩
  intro x
  obtain ⟨i, hi⟩ := (mem x).mp x.property
  exact ⟨of _ _ _ _ i ⟨x, hi⟩, (lift_of ..).trans (Subtype.ext rfl)⟩

open Classical in
noncomputable def exercise17Finite :
    Module.DirectLimit _ (Module.fgSystem A M) ≃ₗ[A] M :=
  Module.fgSystem.equiv A M

variable {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module A (W i)]
  (g : ∀ i j, i ≤ j → W i →ₗ[A] W j)
  (a : ∀ i, V i →ₗ[A] W i) (ha : ∀ i j h, (a j).comp (f i j h) = (g i j h).comp (a i))

include ha in
theorem exercise18 :
    ∃! p : Module.DirectLimit V f →ₗ[A] Module.DirectLimit W g,
      ∀ i, p.comp (of A ι V f i) = (of A ι W g i).comp (a i) := by
  apply exercise16
  intro i j e x
  change of A ι W g j ((a j).comp (f i j e) x) = _
  rw [ha, LinearMap.comp_apply, of_f]
  rfl

theorem exercise19 [Nonempty ι] [IsDirectedOrder ι]
    {U : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module A (U i)]
    (k : ∀ i j, i ≤ j → U i →ₗ[A] U j) [DirectedSystem U (k · · ·)]
    (b : ∀ i, W i →ₗ[A] U i) (hb : ∀ i j h, (b j).comp (g i j h) = (k i j h).comp (b i))
    (ex : ∀ i, Function.Exact (a i) (b i)) :
    Function.Exact (Module.DirectLimit.map a ha) (Module.DirectLimit.map b hb) := by
  intro x
  constructor
  · obtain ⟨i, y, rfl⟩ := exists_of x
    rw [map_apply_of]
    intro e
    obtain ⟨j, h, hz⟩ := of.zero_exact e
    have hy : b j (g i j h y) = 0 := (DFunLike.congr_fun (hb i j h) y).trans hz
    obtain ⟨z, ez⟩ := (ex j _).mp hy
    exact ⟨of A ι V f j z, by rw [map_apply_of, ez, of_f]⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨i, z, rfl⟩ := exists_of y
    rw [map_apply_of, map_apply_of, (ex i).apply_apply_eq_zero, map_zero]

noncomputable def exercise20 :
    Module.DirectLimit (fun i => V i ⊗[A] M) (fun i j h => (f i j h).rTensor M) ≃ₗ[A]
      Module.DirectLimit V f ⊗[A] M :=
  (directLimitLeft f M).symm

end AtiyahMacdonald.Chapter02.Exercises
