module

public import AtiyahMacdonald.Chapter03Fibers
public import AtiyahMacdonald.Chapter02Family

/-! # Images of spectra under limits, tensor products and products -/

public section

namespace AtiyahMacdonald.Chapter03

open PrimeSpectrum TensorProduct Chapter02.Exercises.Family
open scoped Classical

variable {ι : Type*} (R : Type*) [CommRing R] (B : ι → Type*) [∀ i, CommRing (B i)]
  [∀ i, Algebra R (B i)]

section Limit

variable [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
  (f : ∀ i j, i ≤ j → B i →ₐ[R] B j) [DirectedSystem B (f · · ·)]

local notation "L" => DirectLimit B f
local notation "ι₀" => DirectLimit.Algebra.of (R := R) B f

/-- Membership in an extended ideal has a witness at a single stage. -/
theorem representIdeal (I : Ideal R) (x : L) (hx : x ∈ I.map (algebraMap R L)) :
    ∃ i, ∃ y ∈ I.map (algebraMap R (B i)), ι₀ i y = x := by
  have carry {i j} (h : i ≤ j) {a} (ha : a ∈ I.map (algebraMap R (B i))) :
      f i j h a ∈ I.map (algebraMap R (B j)) := by
    have he := Ideal.mem_map_of_mem (f i j h).toRingHom ha
    rw [Ideal.map_map, show (f i j h).toRingHom.comp (algebraMap R (B i)) = _ from
      (f i j h).comp_algebraMap] at he
    exact he
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  change x ∈ Submodule.span L (algebraMap R L '' (I : Set R)) at hx
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨r, hr, rfl⟩ := h
    exact ⟨i₀, _, Ideal.mem_map_of_mem _ hr, (ι₀ i₀).commutes r⟩
  | zero => exact ⟨i₀, 0, Ideal.zero_mem _, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨i, a, ha, rfl⟩ := hx
    obtain ⟨j, b, hb, rfl⟩ := hy
    obtain ⟨k, hi, hj⟩ := exists_ge_ge i j
    exact ⟨k, _, Ideal.add_mem _ (carry hi ha) (carry hj hb), by
      rw [map_add, DirectLimit.Algebra.of_f, DirectLimit.Algebra.of_f]⟩
  | smul c x _ hx =>
    obtain ⟨i, a, ha, rfl⟩ := hx
    induction c using DirectLimit.induction f with
    | _ j b =>
      obtain ⟨k, hi, hj⟩ := exists_ge_ge i j
      refine ⟨k, _, Ideal.mul_mem_left _ (f j k hj b) (carry hi ha), ?_⟩
      rw [map_mul, DirectLimit.Algebra.of_f, DirectLimit.Algebra.of_f]
      rfl

theorem exercise26 :
    Set.range (comap (algebraMap R L)) = ⋂ i, Set.range (comap (algebraMap R (B i))) := by
  apply Set.Subset.antisymm (Set.subset_iInter fun i => rangeOfAlgHom (ι₀ i))
  intro p hp
  apply (mem_range_comap_iff _).mpr
  refine le_antisymm ?_ Ideal.le_comap_map
  intro r hr
  obtain ⟨i, a, ha, he⟩ := representIdeal R B f p.asIdeal (algebraMap R L r) hr
  have hz : ι₀ i (a - algebraMap R (B i) r) = 0 := by rw [map_sub, he, AlgHom.commutes, sub_self]
  obtain ⟨j, h, hj⟩ := (DirectLimit.exists_eq_zero (f := f) ⟨i, _⟩).mp hz
  change f i j h (a - algebraMap R (B i) r) = 0 at hj
  rw [map_sub, AlgHom.commutes, sub_eq_zero] at hj
  have hm := Ideal.mem_map_of_mem (f i j h).toRingHom ha
  rw [Ideal.map_map, show (f i j h).toRingHom.comp (algebraMap R (B i)) = _ from
    (f i j h).comp_algebraMap] at hm
  rw [← (mem_range_comap_iff _).mp (Set.mem_iInter.mp hp j), Ideal.mem_comap, ← hj]
  exact hm

end Limit

theorem exercise27Tensor :
    Set.range (comap (algebraMap R (Product R B))) =
      ⋂ i, Set.range (comap (algebraMap R (B i))) := by
  apply Set.Subset.antisymm (Set.subset_iInter fun i => rangeOfAlgHom (factor R B i))
  rw [exercise26 R (Piece R B) (transition R B)]
  intro p hp
  apply Set.mem_iInter.mpr
  intro s
  induction s using Finset.induction_on with
  | empty =>
    let g : ∀ i : (∅ : Finset ι), B i →ₐ[R] R := fun i => False.elim (Finset.notMem_empty _ i.property)
    apply rangeOfAlgHom (assemble g)
    exact ⟨p, rfl⟩
  | @insert i s hi ih =>
    let T := Piece R B s ⊗[R] B i
    let g : ∀ j : (↑(insert i s) : Type _), B j →ₐ[R] T := by
      intro j
      by_cases he : j.val = i
      · rw [he]
        exact Algebra.TensorProduct.includeRight
      · exact Algebra.TensorProduct.includeLeft.comp
          (PiTensorProduct.singleAlgHom (A := fun k : s => B k) ⟨j, (Finset.mem_insert.mp j.property).resolve_left he⟩)
    apply rangeOfAlgHom (assemble g)
    rw [exercise25 R (Piece R B s) (B i)]
    exact ⟨ih, Set.mem_iInter.mp hp i⟩

theorem exercise27Product [Finite ι] :
    Set.range (comap (algebraMap R (∀ i, B i))) =
      ⋃ i, Set.range (comap (algebraMap R (B i))) :=
  (iUnion_range_comap_comp_evalRingHom (algebraMap R (∀ i, B i))).symm

end AtiyahMacdonald.Chapter03
