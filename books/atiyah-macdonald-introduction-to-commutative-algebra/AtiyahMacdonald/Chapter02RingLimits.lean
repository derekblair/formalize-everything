module

public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.Algebra.Colimit.Module
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-! # Chapter 2. Direct limits of rings -/

public section

open Ring.DirectLimit

namespace AtiyahMacdonald.Chapter02.Exercises

variable {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
  (R : ι → Type*) [∀ i, CommRing (R i)] (f : ∀ i j, i ≤ j → R i →+* R j)
  [DirectedSystem R (f · · ·)]

/-- A compatible family identifies the module limit if every element is
represented and every zero becomes zero at a later stage. -/
theorem identifyLimit [DecidableEq ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    (g : ∀ i j, i ≤ j → V i →ₗ[ℤ] V j) {T : Type*} [AddCommGroup T]
    (p : ∀ i, V i →ₗ[ℤ] T) (hp : ∀ i j h x, p j (g i j h x) = p i x)
    (sur : ∀ t, ∃ i x, p i x = t)
    (zero : ∀ i x, p i x = 0 → ∃ j h, g i j h x = 0) :
    ∃ e : Module.DirectLimit V g ≃ₗ[ℤ] T,
      ∀ i x, e (Module.DirectLimit.of ℤ ι V g i x) = p i x := by
  let l := Module.DirectLimit.lift ℤ ι V g p hp
  have hl (i) (x : V i) : l (Module.DirectLimit.of ℤ ι V g i x) = p i x :=
    Module.DirectLimit.lift_of p hp x
  refine ⟨LinearEquiv.ofBijective l ⟨?_, ?_⟩, hl⟩
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨i, x, rfl⟩ := Module.DirectLimit.exists_of z
    obtain ⟨j, h, e⟩ := zero i x ((hl i x).symm.trans hz)
    rw [← Module.DirectLimit.of_f (j := j) (hij := h), e, map_zero]
  · intro t
    obtain ⟨i, x, rfl⟩ := sur t
    exact ⟨_, hl i x⟩

/-- Transport the ring structure through the additive identification.
The displayed equation identifies all the canonical maps. -/
theorem exercise21 [DecidableEq ι] :
    ∃ e : Module.DirectLimit R (fun i j h => (f i j h).toAddMonoidHom.toIntLinearMap)
        ≃ₗ[ℤ] Ring.DirectLimit R (f · · ·),
      ∀ i x, e (Module.DirectLimit.of ℤ ι R _ i x) = of R (f · · ·) i x := by
  apply identifyLimit _ (fun i => (of R (f · · ·) i).toAddMonoidHom.toIntLinearMap)
  · exact fun _ _ h x => of_f h x
  · exact fun t => exists_of t
  · exact fun _ _ h => of.zero_exact h

theorem exercise21Zero (hz : Subsingleton (Ring.DirectLimit R (f · · ·))) :
    ∃ i, Subsingleton (R i) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨j, h, e⟩ := of.zero_exact (f' := f) (i := i) (x := 1) (hz.elim _ _)
  rw [map_one] at e
  exact ⟨j, subsingleton_of_zero_eq_one e.symm⟩

noncomputable def nilTransition (i j : ι) (h : i ≤ j) :
    nilradical (R i) →ₗ[ℤ] nilradical (R j) :=
  (f i j h).toAddMonoidHom.toIntLinearMap.restrict
    (p := (nilradical (R i)).restrictScalars ℤ) (q := (nilradical (R j)).restrictScalars ℤ)
    (fun _ hx => mem_nilradical.mpr ((mem_nilradical.mp hx).map (f i j h)))

theorem exercise22 [DecidableEq ι] :
    ∃ e : Module.DirectLimit (fun i => ↥(nilradical (R i))) (nilTransition R f)
        ≃ₗ[ℤ] nilradical (Ring.DirectLimit R (f · · ·)),
      ∀ i x, (e (Module.DirectLimit.of ℤ ι _ (nilTransition R f) i x)).val =
        of R (f · · ·) i x.val := by
  let p := fun i => (of R (f · · ·) i).toAddMonoidHom.toIntLinearMap.restrict
    (p := (nilradical (R i)).restrictScalars ℤ)
    (q := (nilradical (Ring.DirectLimit R (f · · ·))).restrictScalars ℤ)
    (fun _ hx => mem_nilradical.mpr ((mem_nilradical.mp hx).map (of R (f · · ·) i)))
  suffices ∃ e : Module.DirectLimit (fun i => ↥(nilradical (R i))) (nilTransition R f)
      ≃ₗ[ℤ] nilradical (Ring.DirectLimit R (f · · ·)),
      ∀ i x, e (Module.DirectLimit.of ℤ ι _ (nilTransition R f) i x) = p i x by
    obtain ⟨e, he⟩ := this
    exact ⟨e, fun i x => congrArg Subtype.val (he i x)⟩
  apply identifyLimit
  · exact fun _ _ h x => Subtype.ext (of_f h x.val)
  · rintro ⟨t, ht⟩
    obtain ⟨i, x, rfl⟩ := exists_of t
    obtain ⟨n, hn⟩ := mem_nilradical.mp ht
    rw [← map_pow] at hn
    obtain ⟨j, h, e⟩ := of.zero_exact hn
    exact ⟨j, ⟨f i j h x, mem_nilradical.mpr ⟨n, (map_pow _ _ _).symm.trans e⟩⟩,
      Subtype.ext (of_f h x)⟩
  · intro i x hx
    obtain ⟨j, h, e⟩ := of.zero_exact (f' := f) (i := i) (x := x.val) (congrArg Subtype.val hx)
    exact ⟨j, h, Subtype.ext e⟩

theorem exercise22Domain [∀ i, IsDomain (R i)] : IsDomain (Ring.DirectLimit R (f · · ·)) := by
  let nt : Nontrivial (Ring.DirectLimit R (f · · ·)) := by
    by_contra! h
    obtain ⟨i, hi⟩ := exercise21Zero R f h
    exact zero_ne_one (hi.elim 0 1)
  suffices NoZeroDivisors (Ring.DirectLimit R (f · · ·)) from NoZeroDivisors.to_isDomain _
  constructor
  intro x y h
  obtain ⟨i, a, rfl⟩ := exists_of x
  obtain ⟨j, b, rfl⟩ := exists_of y
  obtain ⟨k, u, v⟩ := exists_ge_ge i j
  rw [← of_f (f := (f · · ·)) u a, ← of_f (f := (f · · ·)) v b, ← map_mul] at h
  obtain ⟨l, w, e⟩ := of.zero_exact h
  rw [map_mul, mul_eq_zero] at e
  rcases e with e | e
  · left
    simpa using congrArg (of R (f · · ·) l) e
  · right
    simpa using congrArg (of R (f · · ·) l) e

end AtiyahMacdonald.Chapter02.Exercises
