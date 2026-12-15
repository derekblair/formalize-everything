module

public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.LocalProperties.Exactness

public section

open TensorProduct IsLocalization
namespace AtiyahMacdonald.Chapter03

variable {A : Type*} [CommRing A] (S : Submonoid A)
  (M N : Type*) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

open LocalizedModule Function

/-- 3.3 -/
theorem exactFractions {P : Type*} [AddCommGroup P] [Module A P]
    (f : M →ₗ[A] N) (g : N →ₗ[A] P) (h : Exact f g) :
    Exact (LocalizedModule.map S f) (LocalizedModule.map S g) :=
  map_exact S f g h

/-- 3.4 -/
theorem operations (U V : Submodule A M) :
    (U ⊔ V).localized S = U.localized S ⊔ V.localized S ∧
    (U ⊓ V).localized S = U.localized S ⊓ V.localized S ∧
    Nonempty (LocalizedModule S (M ⧸ U) ≃ₗ[Localization S]
      (LocalizedModule S M ⧸ U.localized S)) := by
  refine ⟨?_, Submodule.localized'_inf _ S (mkLinearMap S M) U V,
    ⟨(localizedQuotientEquiv S U).symm⟩⟩
  have h := Submodule.localized'_iSup (Localization S) S (mkLinearMap S M)
    (fun b : Bool => if b then U else V)
  rw [iSup_bool_eq, iSup_bool_eq] at h
  exact h

/-- 3.5 -/
theorem baseChange :
    ∃! e : Localization S ⊗[A] M ≃ₗ[Localization S] LocalizedModule S M,
      ∀ (a : A) (s : S) (m : M), e (Localization.mk a s ⊗ₜ[A] m) = mk (a • m) s := by
  have formula (a : A) (s : S) (m : M) :
      (equivTensorProduct S M).symm (Localization.mk a s ⊗ₜ[A] m) = mk (a • m) s := by
    rw [equivTensorProduct_symm_apply_tmul, smul'_mk]
  refine ⟨_, formula, fun e he => LinearEquiv.ext fun x => ?_⟩
  induction x using TensorProduct.inductionOn with
  | add _ _ h k => rw [map_add, map_add, h, k]
  | tmul r m => exact Localization.induction_on r fun ⟨a,s⟩ =>
      (he a s m).trans (formula a s m).symm

/-- 3.6 -/
theorem flatRing : Module.Flat A (Localization S) := IsLocalization.flat _ S

/-- 3.7, also at S = pᶜ. -/
theorem tensorFractions :
    ∃! e : LocalizedModule S M ⊗[Localization S] LocalizedModule S N ≃ₗ[Localization S]
      LocalizedModule S (M ⊗[A] N),
      ∀ (m : M) (n : N) (s t : S),
        e (mk m s ⊗ₜ[Localization S] mk n t) = mk (m ⊗ₜ[A] n) (s*t) := by
  let e := (TensorProduct.congr (equivTensorProduct S M) (equivTensorProduct S N)).trans
    ((AlgebraTensorModule.distribBaseChange A (Localization S) M N).symm.trans
      (equivTensorProduct S (M ⊗[A] N)).symm)
  have formula (m : M) (n : N) (s t : S) :
      e (mk m s ⊗ₜ[Localization S] mk n t) = mk (m ⊗ₜ[A] n) (s*t) := by
    simp only [e, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
      equivTensorProduct_apply_mk, AlgebraTensorModule.distribBaseChange_symm_tmul,
      Localization.mk_mul, one_mul, equivTensorProduct_symm_apply_tmul, one_smul]
  refine ⟨e, formula, fun f hf => LinearEquiv.ext fun x => ?_⟩
  induction x using TensorProduct.inductionOn with
  | add _ _ h k => rw [map_add, map_add, h, k]
  | tmul x y =>
    induction x using LocalizedModule.induction_on
    induction y using LocalizedModule.induction_on
    rw [hf, formula]

variable {M N}

/-- 3.9 -/
theorem localInjective (f : M →ₗ[A] N) :
    (Injective f ↔ ∀ p : Ideal A, [p.IsPrime] → Injective (LocalizedModule.map p.primeCompl f)) ∧
    (Injective f ↔ ∀ p : Ideal A, [p.IsMaximal] → Injective (LocalizedModule.map p.primeCompl f)) := by
  have h := injective_of_localized_maximal f
  exact ⟨⟨fun hf _ _ => map_injective _ f hf, fun H => h fun p _ => H p⟩,
    ⟨fun hf _ _ => map_injective _ f hf, h⟩⟩

theorem localSurjective (f : M →ₗ[A] N) :
    (Surjective f ↔ ∀ p : Ideal A, [p.IsPrime] → Surjective (LocalizedModule.map p.primeCompl f)) ∧
    (Surjective f ↔ ∀ p : Ideal A, [p.IsMaximal] → Surjective (LocalizedModule.map p.primeCompl f)) := by
  have h := surjective_of_localized_maximal f
  exact ⟨⟨fun hf _ _ => map_surjective _ f hf, fun H => h fun p _ => H p⟩,
    ⟨fun hf _ _ => map_surjective _ f hf, h⟩⟩

variable (A M)

/-- 3.8 -/
theorem localZero :
    (Subsingleton M ↔ ∀ p : Ideal A, [p.IsPrime] → Subsingleton (LocalizedModule p.primeCompl M)) ∧
    (Subsingleton M ↔ ∀ p : Ideal A, [p.IsMaximal] → Subsingleton (LocalizedModule p.primeCompl M)) := by
  have h (H : ∀ p : Ideal A, [p.IsMaximal] → Subsingleton (LocalizedModule p.primeCompl M)) :
      Subsingleton M := by
    have inj := injective_of_localized_maximal (0 : M →ₗ[A] M)
      (fun p _ => @Function.injective_of_subsingleton _ _ (H p) _)
    exact ⟨fun _ _ => inj rfl⟩
  exact ⟨⟨fun _ _ _ => inferInstance, fun H => h fun p _ => H p⟩,
    ⟨fun _ _ _ => inferInstance, h⟩⟩

/-- 3.10 -/
theorem localFlat :
    (Module.Flat A M ↔ ∀ p : Ideal A, [p.IsPrime] →
      Module.Flat (Localization p.primeCompl) (LocalizedModule p.primeCompl M)) ∧
    (Module.Flat A M ↔ ∀ p : Ideal A, [p.IsMaximal] →
      Module.Flat (Localization p.primeCompl) (LocalizedModule p.primeCompl M)) := by
  have h (H : ∀ p : Ideal A, [p.IsMaximal] →
      Module.Flat (Localization p.primeCompl) (LocalizedModule p.primeCompl M)) :=
    Module.flat_of_localized_maximal M fun p _ =>
      (Module.flat_iff_of_isLocalization _ p.primeCompl _).mp (H p)
  exact ⟨⟨fun _ p _ => Module.Flat.of_isLocalizedModule _ p.primeCompl (mkLinearMap _ M),
    fun H => h fun p _ => H p⟩,
    ⟨fun _ p _ => Module.Flat.of_isLocalizedModule _ p.primeCompl (mkLinearMap _ M), h⟩⟩

end AtiyahMacdonald.Chapter03
