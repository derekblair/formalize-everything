module

public import AtiyahMacdonald.Chapter10Hilbert
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section

namespace AtiyahMacdonald.Chapter10.GradedData

variable {R A M ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  (D : GradedData R M ι)

/-- Components of a graded A-module, with R the degree-zero ring.
The projection formula expresses homogeneity of the algebra generators. -/
structure Coordinates (x : ι → A) where
  gen : Algebra.adjoin R (Set.range x) = ⊤
  proj : ℕ → M →ₗ[R] M
  on_part : ∀ n m, m ∈ D.part n → ∀ j, proj j m = if j = n then m else 0
  shift : ∀ i j m, proj j (x i • m) =
    if D.wt i ≤ j then D.op i (proj (j - D.wt i) m) else 0

variable {D} {x : ι → A} (c : D.Coordinates x)

private def total (P : ℕ → Submodule R M) (hP : D.Stable P) : Submodule A M where
  carrier := {m | ∀ j, c.proj j m ∈ P j}
  zero_mem' j := by simp
  add_mem' := fun {a b} ha hb j => by rw [map_add]; exact (P j).add_mem (ha j) (hb j)
  smul_mem' := by
    intro a m hm
    have ha : a ∈ Algebra.adjoin R (Set.range x) := by rw [c.gen]; trivial
    change ∀ j, c.proj j (a • m) ∈ P j
    change ∀ j, c.proj j m ∈ P j at hm
    induction ha using Algebra.adjoin_induction generalizing m with
    | mem b hb =>
      obtain ⟨i, rfl⟩ := hb
      intro j
      rw [c.shift]
      split
      · next h =>
        simpa [Nat.sub_add_cancel h] using hP.2 i (j-D.wt i)
          (Submodule.mem_map_of_mem (hm (j-D.wt i)))
      · exact (P j).zero_mem
    | algebraMap r =>
      intro j
      rw [IsScalarTower.algebraMap_smul, map_smul]
      exact (P j).smul_mem _ (hm j)
    | add a b _ _ ia ib =>
      intro j
      rw [add_smul, map_add]
      exact (P j).add_mem (ia hm j) (ib hm j)
    | mul a b _ _ ia ib =>
      rw [mul_smul]
      exact ia (ib hm)

include c in
theorem accOfFinite [IsNoetherianRing A] [Module.Finite A M] : D.GradedACC := by
  intro P mono stable
  let T : ℕ →o Submodule A M :=
    ⟨fun i => total c (P i) (stable i), fun _ _ h _ hm j => mono h j (hm j)⟩
  obtain ⟨b, hb⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance T
  refine ⟨b, fun j hj => le_antisymm ?_ (mono hj)⟩
  intro n m hm
  have on := c.on_part n m ((stable j).1 n hm)
  have ht : m ∈ T j := by
    intro i
    rw [on]
    split
    · next h => rwa [h]
    · exact (P j i).zero_mem
  rw [← hb j hj] at ht
  simpa [on] using ht n

end AtiyahMacdonald.Chapter10.GradedData
