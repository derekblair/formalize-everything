module

public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Noetherian.Basic

public section

namespace AtiyahMacdonald.Chapter06

/-- 6.1. Use the dual order for the descending chain condition. -/
theorem stationaryIffMaximal (L : Type*) [PartialOrder L] :
    (∀ f : ℕ →o L, ∃ n, ∀ m, n ≤ m → f n = f m) ↔
      ∀ S : Set L, S.Nonempty → ∃ x ∈ S, ∀ y ∈ S, ¬x < y := by
  rw [← wellFoundedGT_iff_monotone_chain_condition, WellFoundedGT,
    WellFounded.wellFounded_iff_has_min]

variable (A M : Type*) [CommRing A] [AddCommGroup M] [Module A M]

/-- 6.2. Start with the chain formulation, since Mathlib defines Noetherianity
using finite generation. -/
theorem stationaryIffFG :
    (∀ f : ℕ →o Submodule A M, ∃ n, ∀ m, n ≤ m → f n = f m) ↔
      ∀ N : Submodule A M, N.FG :=
  monotone_stabilizes_iff_noetherian.trans ⟨fun h ↦ h.noetherian, fun h ↦ ⟨h⟩⟩

variable {A M} {L N : Type*} [AddCommGroup L] [Module A L] [AddCommGroup N] [Module A N]

/-- 6.3. Both chain conditions in a short exact sequence. -/
theorem shortExact (f : L →ₗ[A] M) (g : M →ₗ[A] N) (hf : Function.Injective f)
    (he : LinearMap.range f = LinearMap.ker g) (hg : Function.Surjective g) :
    (IsNoetherian A M ↔ IsNoetherian A L ∧ IsNoetherian A N) ∧
    (IsArtinian A M ↔ IsArtinian A L ∧ IsArtinian A N) :=
  ⟨⟨fun _ ↦ ⟨isNoetherian_of_injective f hf, isNoetherian_of_surjective g (LinearMap.range_eq_top.mpr hg)⟩,
    fun ⟨_, _⟩ ↦ isNoetherian_of_range_eq_ker f g he⟩,
   ⟨fun _ ↦ ⟨isArtinian_of_injective f hf, isArtinian_of_surjective M g hg⟩,
    fun ⟨_, _⟩ ↦ isArtinian_of_range_eq_ker f g he⟩⟩

variable (A M)

/-- 6.4. For a finite family the product realizes the direct sum. -/
theorem finiteSum {ι : Type*} [Finite ι] (V : ι → Type*) [∀ i, AddCommGroup (V i)]
    [∀ i, Module A (V i)] :
    ((∀ i, IsNoetherian A (V i)) → IsNoetherian A (∀ i, V i)) ∧
    ((∀ i, IsArtinian A (V i)) → IsArtinian A (∀ i, V i)) :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

/-- 6.5. Transfer from a ring to a finite module. -/
theorem finiteModule [Module.Finite A M] :
    (IsNoetherianRing A → IsNoetherian A M) ∧ (IsArtinianRing A → IsArtinian A M) :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

/-- 6.6. Transfer to a quotient ring. -/
theorem quotientRing (I : Ideal A) :
    (IsNoetherianRing A → IsNoetherianRing (A ⧸ I)) ∧
    (IsArtinianRing A → IsArtinianRing (A ⧸ I)) :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

end AtiyahMacdonald.Chapter06
