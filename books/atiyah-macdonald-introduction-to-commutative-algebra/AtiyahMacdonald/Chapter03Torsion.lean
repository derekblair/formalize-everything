module

public import AtiyahMacdonald.Chapter03Modules
public import AtiyahMacdonald.Chapter03Ideals
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.LocalProperties.Submodule

/-! # Torsion and localization (Exercises 12 and 13) -/

public section

namespace AtiyahMacdonald.Chapter03

open Submodule LocalizedModule TensorProduct
open scoped nonZeroDivisors

variable {A M N P : Type*} [CommRing A] [IsDomain A] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]

omit [IsDomain A] in
theorem torsionMap (f : M →ₗ[A] N) (x : M) (hx : x ∈ torsion A M) :
    f x ∈ torsion A N := by
  obtain ⟨a, ha⟩ := (mem_torsion_iff x).mp hx
  exact (mem_torsion_iff _).mpr ⟨a, show a.val • f x = 0 by
    rw [← map_smul, show a.val • x = 0 from ha, map_zero]⟩

omit [IsDomain A] in
theorem exercise12Exact (f : M →ₗ[A] N) (g : N →ₗ[A] P)
    (hf : Function.Injective f) (ex : Function.Exact f g) :
    Function.Injective (f.restrict (torsionMap f)) ∧
    Function.Exact (f.restrict (torsionMap f)) (g.restrict (torsionMap g)) := by
  refine ⟨fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h)), fun y => ?_⟩
  constructor
  · intro h
    obtain ⟨x, hx⟩ := (ex y.val).mp (congrArg Subtype.val h)
    obtain ⟨a, ha⟩ := (mem_torsion_iff _).mp y.property
    have ht : x ∈ torsion A M := (mem_torsion_iff _).mpr ⟨a, hf (by
      change f (a.val • x) = f 0
      rw [map_smul, hx, map_zero]
      exact ha)⟩
    exact ⟨⟨x, ht⟩, Subtype.ext hx⟩
  · rintro ⟨x, rfl⟩
    exact Subtype.ext ((ex _).mpr ⟨x.val, rfl⟩)

theorem exercise12 (A M : Type*) [CommRing A] [IsDomain A] [AddCommGroup M] [Module A M]
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K] :
    Module.IsTorsionFree A (M ⧸ torsion A M) ∧
    torsion A M = LinearMap.ker (TensorProduct.mk A K M 1) := by
  refine ⟨inferInstance, ?_⟩
  ext x
  rw [mem_torsion_iff, LinearMap.mem_ker, IsLocalizedModule.eq_zero_iff A⁰]

theorem exercise13Localization (S : Submonoid A) (M : Type*) [AddCommGroup M] [Module A M] :
    torsion (Localization S) (LocalizedModule S M) = (torsion A M).localized S := by
  rcases subsingleton_or_nontrivial (Localization S) with h | h
  · have := Module.subsingleton (Localization S) (LocalizedModule S M)
    exact Subsingleton.elim _ _
  have hs : S ≤ A⁰ := fun r hr => mem_nonZeroDivisors_iff_ne_zero.mpr fun he =>
    (IsLocalization.map_units (Localization S) (⟨r, hr⟩ : S)).ne_zero (by simp [he])
  have := IsLocalization.isDomain_of_le_nonZeroDivisors (Localization S) hs
  apply le_antisymm
  · intro z
    induction z using LocalizedModule.induction_on with
    | _ m s =>
      intro hz
      obtain ⟨a, ha⟩ := (mem_torsion_iff _).mp hz
      have hn := nonZeroDivisors.ne_zero a.property
      change a.val • LocalizedModule.mk m s = 0 at ha
      obtain ⟨⟨r, t⟩, he⟩ := IsLocalization.surj S a.val
      have hr : r ≠ 0 := fun h0 => (mul_ne_zero hn
        (IsLocalization.map_units (Localization S) t).ne_zero) (by simpa [h0] using he)
      have he' : (algebraMap A (Localization S) r) • LocalizedModule.mk m s = 0 := by
        rw [← he, mul_comm, mul_smul, ha, smul_zero]
      rw [algebraMap_smul, smul'_mk, IsLocalizedModule.mk_eq_mk',
        IsLocalizedModule.mk'_eq_zero'] at he'
      obtain ⟨u, hu⟩ := he'
      have hm : m ∈ torsion A M := (mem_torsion_iff _).mpr
        ⟨⟨u.val * r, mul_mem (hs u.property) (mem_nonZeroDivisors_iff_ne_zero.mpr hr)⟩,
          show (u.val * r) • m = 0 by rw [mul_smul]; exact hu⟩
      exact ⟨m, hm, s, (IsLocalizedModule.mk_eq_mk' s m).symm⟩
  · rintro _ ⟨m, hm, s, rfl⟩
    obtain ⟨a, ha⟩ := (mem_torsion_iff m).mp hm
    have hn := (map_ne_zero_iff _ (IsLocalization.injective (Localization S) hs)).mpr
      (nonZeroDivisors.ne_zero a.property)
    apply (mem_torsion_iff _).mpr
    refine ⟨⟨_, mem_nonZeroDivisors_iff_ne_zero.mpr hn⟩, ?_⟩
    change algebraMap A (Localization S) a.val • IsLocalizedModule.mk' (mkLinearMap S M) m s = 0
    rw [← IsLocalizedModule.mk_eq_mk', algebraMap_smul, smul'_mk,
      show a.val • m = 0 from ha, zero_mk]

theorem exercise13 (A M : Type*) [CommRing A] [IsDomain A] [AddCommGroup M] [Module A M] :
    List.TFAE [torsion A M = ⊥,
      ∀ p : Ideal A, [p.IsPrime] → torsion (Localization.AtPrime p)
        (LocalizedModule p.primeCompl M) = ⊥,
      ∀ p : Ideal A, [p.IsMaximal] → torsion (Localization.AtPrime p)
        (LocalizedModule p.primeCompl M) = ⊥] := by
  tfae_have 1 → 2 := by
    intro h p hp
    rw [exercise13Localization, h, localized, localized'_bot]
  tfae_have 2 → 3 := fun h p _ => h p
  tfae_have 3 → 1 := by
    intro h
    apply bot_unique
    intro m hm
    apply Submodule.mem_of_localization_maximal (fun p _ => LocalizedModule p.primeCompl M)
      (fun p _ => mkLinearMap p.primeCompl M)
    intro p hp
    have he := h p
    rw [exercise13Localization] at he
    have hz : mkLinearMap p.primeCompl M m ∈ (torsion A M).localized p.primeCompl :=
      ⟨m, hm, 1, (IsLocalizedModule.mk_eq_mk' 1 m).symm⟩
    rw [he, mem_bot] at hz
    rw [hz]
    exact zero_mem _
  tfae_finish

end AtiyahMacdonald.Chapter03
