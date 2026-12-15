module

public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import AtiyahMacdonald.Chapter05Jacobson
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.LocalRing.Module
public import AtiyahMacdonald.Chapter07Fields
public import Mathlib.RingTheory.Noetherian.OfPrime
public import Mathlib.RingTheory.Lasker
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Invariant.Basic
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Algebra.Ring.Int.Field

public section

namespace AtiyahMacdonald.Chapter07

variable {A B : Type*} [CommRing A] [CommRing B]

theorem exercise01 (A : Type*) [CommRing A] :
    (¬ IsNoetherianRing A → ∃ I : Ideal A, Maximal (fun J : Ideal A ↦ ¬ J.FG) I) ∧
    (∀ I : Ideal A, Maximal (fun J : Ideal A ↦ ¬ J.FG) I → I.IsPrime) ∧
    ((∀ I : Ideal A, I.IsPrime → I.FG) → IsNoetherianRing A) := by
  refine ⟨?_, fun _ ↦ Ideal.isOka_fg.isPrime_of_maximal_not, IsNoetherianRing.of_prime⟩
  intro h
  rw [isNoetherianRing_iff_ideal_fg] at h
  obtain ⟨I, hi⟩ := not_forall.mp h
  obtain ⟨M, _, hm⟩ := zorn_le_nonempty₀ {J : Ideal A | ¬ J.FG} (by
    intro C hc chain J hj
    refine ⟨sSup C, ?_, fun _ ↦ le_sSup⟩
    intro hg
    obtain ⟨K, hk, hle⟩ := (isCompactElement_iff_le_of_directed_sSup_le _).mp
      ((Submodule.fg_iff_compact _).mp hg) C ⟨J, hj⟩ chain.directedOn le_rfl
    exact hc hk ((le_antisymm (le_sSup hk) hle).symm ▸ hg)) I hi
  exact ⟨M, hm⟩

theorem exercise05 (A B G : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A] [Algebra.FiniteType A B] [Group G] [Finite G]
    [MulSemiringAction G B] [SMulCommClass G A B] :
    Algebra.FiniteType A (FixedPoints.subalgebra A B G) := by
  let S := FixedPoints.subalgebra A B G
  have : Algebra.IsInvariant S B G := ⟨fun b hb ↦ ⟨⟨b, hb⟩, rfl⟩⟩
  have hf : Module.Finite S B := Algebra.finite_iff_isIntegral_and_finiteType.mpr
    ⟨Algebra.IsInvariant.isIntegral S B G, Algebra.FiniteType.of_restrictScalars_finiteType A S B⟩
  exact ⟨fg_of_fg_of_fg A S B Algebra.FiniteType.out hf.fg_top Subtype.val_injective⟩

theorem exercise06 (K : Type*) [Field K] [Algebra.FiniteType ℤ K] : Finite K := by
  have := Chapter05.exercise24Int ℤ
  have := finite_of_finite_type_of_isJacobsonRing ℤ K
  have hn : ¬ Function.Injective (algebraMap ℤ K) :=
    fun h ↦ Int.not_isField (isField_of_isIntegral_of_isField h (Field.toIsField K))
  rw [Function.Injective] at hn
  push Not at hn
  obtain ⟨a, b, he, hne⟩ := hn
  apply Module.finite_of_fg_torsion
  intro x
  exact ⟨⟨a - b, mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr hne)⟩,
    by change (a - b) • x = 0; rw [Algebra.smul_def, map_sub, he, sub_self, zero_mul]⟩

theorem exercise08 (A : Type*) [CommRing A] [IsNoetherianRing (Polynomial A)] :
    IsNoetherianRing A :=
  isNoetherianRing_of_surjective _ _ (Polynomial.evalRingHom (0 : A))
    fun a ↦ ⟨Polynomial.C a, Polynomial.eval_C⟩

theorem exercise12 (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] [IsNoetherianRing B] : IsNoetherianRing A := by
  rw [isNoetherianRing_iff, ← monotone_stabilizes_iff_noetherian]
  intro f
  let g : ℕ →o Ideal B := ⟨fun n ↦ Ideal.map (algebraMap A B) (f n),
    fun _ _ h ↦ Ideal.map_mono (f.monotone h)⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance g
  exact ⟨n, fun m hm ↦ Ideal.map_injective_of_faithfullyFlat (B := B) (hn m hm)⟩

theorem exercise16 {M : Type*} [AddCommGroup M] [Module A M] [Module.Finite A M]
    [IsNoetherianRing A] :
    (Module.Flat A M ↔ ∀ (p : Ideal A) [p.IsPrime],
      Module.Free (Localization.AtPrime p) (LocalizedModule p.primeCompl M)) ∧
    (Module.Flat A M ↔ ∀ (m : Ideal A) [m.IsMaximal],
      Module.Free (Localization.AtPrime m) (LocalizedModule m.primeCompl M)) := by
  have hp (h : Module.Flat A M) (p : Ideal A) [p.IsPrime] :
      Module.Free (Localization.AtPrime p) (LocalizedModule p.primeCompl M) :=
    Module.free_of_flat_of_isLocalRing
  have hm (h : ∀ (m : Ideal A) [m.IsMaximal],
      Module.Free (Localization.AtPrime m) (LocalizedModule m.primeCompl M)) : Module.Flat A M := by
    apply Module.flat_of_localized_maximal
    intro m _
    rw [← Module.flat_iff_of_isLocalization (Localization.AtPrime m) m.primeCompl]
    have := h m
    infer_instance
  exact ⟨⟨hp, fun h ↦ hm fun m _ ↦ h m⟩, ⟨fun h m _ ↦ hp h m, hm⟩⟩

theorem exercise17 {M : Type*} [AddCommGroup M] [Module A M] [IsNoetherian A M]
    (N : Submodule A M) : ∃ t : Finset (Submodule A M), N.IsMinimalPrimaryDecomposition t :=
  Submodule.IsLasker.exists_isMinimalPrimaryDecomposition (Submodule.isLasker A M) N

variable (A) (M : Type*) [AddCommGroup M] [Module A M] [IsNoetherianRing A]

/-- The colon of zero by a singleton is the element annihilator.
An injective linear map identifies its source with a submodule. -/
theorem exercise18 [Module.Finite A M] (p : Ideal A) (hp : p.IsPrime) :
    (IsAssociatedPrime p M ↔ ∃ x : M, p = (⊥ : Submodule A M).colon {x}) ∧
    (IsAssociatedPrime p M ↔ ∃ f : A ⧸ p →ₗ[A] M, Function.Injective f) :=
  ⟨isAssociatedPrime_iff.trans (and_iff_right hp),
    (isAssociatedPrime_iff_exists_injective_linearMap p M).trans (and_iff_right hp)⟩

/-- Every successive quotient is nonzero since the corresponding prime is proper. -/
theorem exercise18Filtration [Module.Finite A M] :
    ∃ s : RelSeries {(N, P) | Submodule.IsQuotientEquivQuotientPrime (A := A) (M := M) N P},
      s.head = ⊥ ∧ s.last = ⊤ :=
  IsNoetherianRing.exists_relSeries_isQuotientEquivQuotientPrime A M

end AtiyahMacdonald.Chapter07
