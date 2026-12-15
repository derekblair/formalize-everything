module

public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.Algebra.Exact.Basic

/-! # Flatness in a short exact sequence (Exercise 25) -/

public section

namespace AtiyahMacdonald.Chapter02.Exercises

open Module LinearMap

variable {R A B C : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  {i : A →ₗ[R] B} {π : B →ₗ[R] C}

/-- A map from a free module whose composite with the quotient is zero
lifts through the first arrow. -/
theorem liftToKernel (ex : Function.Exact i π) {F : Type*} [AddCommGroup F]
    [Module R F] [Free R F] (f : F →ₗ[R] B) (h : ∀ x, π (f x) = 0) :
    ∃ g : F →ₗ[R] A, ∀ x, i (g x) = f x := by
  let l := f.codRestrict (LinearMap.range i) fun x => (ex _).mp (h x)
  obtain ⟨g, hg⟩ := projective_lifting_property i.rangeRestrict l i.surjective_rangeRestrict
  exact ⟨g, fun x => congrArg Subtype.val (DFunLike.congr_fun hg x)⟩

theorem exercise25 (hi : Function.Injective i) (ex : Function.Exact i π)
    (hs : Function.Surjective π) [Flat R C] : Flat R A ↔ Flat R B := by
  constructor
  · intro hA
    apply Flat.of_forall_exists_factorization
    intro l f x hx
    obtain ⟨k, a, y, hy, ha⟩ := Flat.exists_factorization_of_apply_eq_zero_of_free
      (x := π ∘ₗ x) (f := f) (by simp [hx])
    obtain ⟨z, hz⟩ := projective_lifting_property π y hs
    obtain ⟨w, hw⟩ := liftToKernel ex (x - z ∘ₗ a) (by
      intro t
      change π (x t - z (a t)) = 0
      rw [map_sub, sub_eq_zero]
      exact (DFunLike.congr_fun hy t).trans (DFunLike.congr_fun hz (a t)).symm)
    have hwf : w f = 0 := hi (by simp [hw, ha, hx])
    obtain ⟨m, b, v, hv, hb⟩ := Flat.exists_factorization_of_apply_eq_zero_of_free hwf
    obtain ⟨n, c, u, hu, hc⟩ := Flat.exists_factorization_of_apply_eq_zero_of_free
      (x := b.prod a) (f := f) (by simp [ha, hb])
    refine ⟨n, c, ((i ∘ₗ v).coprod z) ∘ₗ u, ?_, hc⟩
    rw [comp_assoc, ← hu]
    apply LinearMap.ext
    intro t
    have ht := hw t
    rw [hv] at ht
    change i (v (b t)) = x t - z (a t) at ht
    exact (eq_sub_iff_add_eq.mp ht).symm
  · intro hB
    apply Flat.of_forall_exists_factorization
    intro l f x hx
    obtain ⟨k, a, y, hy, ha⟩ := Flat.exists_factorization_of_apply_eq_zero_of_free
      (x := i ∘ₗ x) (f := f) (by simp [hx])
    have he : (π ∘ₗ y) ∘ₗ a = 0 := by
      rw [comp_assoc, ← hy]
      exact LinearMap.ext fun t => (ex _).mpr ⟨x t, rfl⟩
    obtain ⟨m, b, v, hv, hb⟩ := Flat.exists_factorization_of_comp_eq_zero_of_free he
    obtain ⟨z, hz⟩ := projective_lifting_property π v hs
    obtain ⟨w, hw⟩ := liftToKernel ex (y - z ∘ₗ b) (by
      intro t
      change π (y t - z (b t)) = 0
      rw [map_sub, sub_eq_zero]
      exact (DFunLike.congr_fun hv t).trans (DFunLike.congr_fun hz (b t)).symm)
    refine ⟨k, a, w, ?_, ha⟩
    apply LinearMap.ext
    intro t
    apply hi
    have ht : b (a t) = 0 := DFunLike.congr_fun hb t
    rw [comp_apply, hw]
    change i (x t) = y (a t) - z (b (a t))
    rw [ht, map_zero, sub_zero]
    exact DFunLike.congr_fun hy t

end AtiyahMacdonald.Chapter02.Exercises
