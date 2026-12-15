module

public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.Tactic.TFAE
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.RingTheory.Spectrum.Prime.Topology

public section

open TensorProduct IsLocalization
namespace AtiyahMacdonald.Chapter03

variable {A : Type*} [CommRing A] (S : Submonoid A)
  (M : Type*) [AddCommGroup M] [Module A M]

variable (B : Type*) [CommRing B] [Algebra A B]

/-- Successive localization. The product of two submonoids is their join. -/
theorem exercise03 (T : Submonoid A) :
    Nonempty (Localization (S ⊔ T) ≃+*
      Localization (T.map (algebraMap A (Localization S)))) := by
  let R := Localization S
  let U := T.map (algebraMap A R)
  let D := Localization U
  let := localizationAlgebraOfSubmonoidLe R (Localization (S ⊔ T)) S (S ⊔ T) le_sup_left
  have := localization_isScalarTower_of_submonoid_le R (Localization (S ⊔ T)) S (S ⊔ T)
    le_sup_left
  have := isLocalization_of_submonoid_le R (Localization (S ⊔ T)) S (S ⊔ T) le_sup_left
  have : IsLocalization ((S ⊔ T).map (algebraMap A R)) D := by
    apply IsLocalization.of_le U _ (by rintro _ ⟨t,ht,rfl⟩; exact ⟨t,(show T ≤ S ⊔ T from le_sup_right) ht,rfl⟩)
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨s,hs,t,ht,rfl⟩ := Submonoid.mem_sup.mp hx
    rw [map_mul, map_mul]
    exact ((map_units R (⟨s,hs⟩ : S)).map (algebraMap R D)).mul
      (map_units D (⟨_,t,ht,rfl⟩ : U))
  exact ⟨(algEquiv ((S ⊔ T).map (algebraMap A R)) (Localization (S ⊔ T)) D).toRingEquiv⟩

theorem exercise04 :
    let T := Algebra.algebraMapSubmonoid B S
    letI : Algebra (Localization S) (Localization T) := localizationAlgebra S B
    Nonempty (LocalizedModule S B ≃ₗ[Localization S] Localization T) := by
  intro T
  let : Algebra (Localization S) (Localization T) := localizationAlgebra S B
  have := linearMap_compatibleSMul S
  exact ⟨(IsLocalizedModule.linearEquiv S (LocalizedModule.mkLinearMap S B)
    (IsScalarTower.toAlgHom A B (Localization T)).toLinearMap).restrictScalars _⟩

variable (A)

theorem exercise05 (h : ∀ p : Ideal A, [p.IsPrime] → IsReduced (Localization.AtPrime p)) :
    IsReduced A := isReduced_ofLocalizationMaximal A fun p _ => h p

theorem exercise05Domain :
    (∀ p : Ideal (ZMod 1), [p.IsPrime] → IsDomain (Localization.AtPrime p)) ∧
    ¬ IsDomain (ZMod 1) := by
  exact ⟨fun p hp => (hp.ne_top (Subsingleton.elim _ _)).elim,
    fun h => zero_ne_one (Subsingleton.elim (0 : ZMod 1) 1)⟩

theorem exercise14 (I : Ideal A)
    (h : ∀ m : Ideal A, [m.IsMaximal] → I ≤ m → Subsingleton (LocalizedModule m.primeCompl M)) :
    I • (⊤ : Submodule A M) = ⊤ := by
  apply top_unique
  intro x _
  let J := (⊥ : Submodule A M).colon {x}
  have e : I ⊔ J = ⊤ := by
    by_contra ne
    obtain ⟨m,hm,hle⟩ := Ideal.exists_le_maximal _ ne
    have := h m (le_sup_left.trans hle)
    have z : LocalizedModule.mk x (1 : m.primeCompl) =
        LocalizedModule.mk (0 : M) (1 : m.primeCompl) := Subsingleton.elim _ _
    obtain ⟨s,hs⟩ := LocalizedModule.mk_eq.mp z
    rw [one_smul, one_smul, smul_zero] at hs
    exact s.property ((le_sup_right.trans hle) (Submodule.mem_colon_singleton.mpr hs))
  obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp (show (1 : A) ∈ I ⊔ J by simp [e])
  have hb' : b • x = 0 := Submodule.mem_colon_singleton.mp hb
  have eq : a • x = x := by simpa [add_smul, hb'] using congrArg (fun c : A => c • x) hab
  exact eq ▸ Submodule.smul_mem_smul ha (Submodule.mem_top (x := x))

theorem exercise15 {n : ℕ} (v : Fin n → Fin n → A)
    (h : Submodule.span A (Set.range v) = ⊤) : LinearIndependent A v := by
  cases subsingleton_or_nontrivial A
  · exact fun _ _ _ => Subsingleton.elim _ _
  · exact linearIndependent_of_top_le_span_of_card_eq_finrank h.ge (Module.finrank_pi A).symm

theorem exercise15Bound [Nontrivial A] {n : ℕ} (s : Set (Fin n → A)) [Fintype s]
    (h : Submodule.span A s = ⊤) : n ≤ Fintype.card s := by
  have e := finrank_span_le_card (R := A) s
  rw [h, finrank_top, Module.finrank_pi, Fintype.card_fin] at e
  simpa using e

theorem exercise15Obstruction :
    Submodule.span (ZMod 1) (∅ : Set (Fin 1 → ZMod 1)) = ⊤ ∧
    Fintype.card (∅ : Set (Fin 1 → ZMod 1)) < 1 :=
  ⟨Subsingleton.elim _ _, by simp⟩

theorem exercise18 [Module.Flat A B] (p : Ideal A) [p.IsPrime]
    (q : Ideal B) [q.IsPrime] [q.LiesOver p] :
    letI := Localization.AtPrime.algebraOfLiesOver p q
    Function.Surjective (PrimeSpectrum.comap
      (algebraMap (Localization.AtPrime p) (Localization.AtPrime q))) := by
  let := Localization.AtPrime.algebraOfLiesOver p q
  have : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) := by
    rw [Localization.AtPrime.algebraMap_eq]
    infer_instance
  have : Module.FaithfullyFlat (Localization.AtPrime p) (Localization.AtPrime q) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact PrimeSpectrum.comap_surjective_of_faithfullyFlat

theorem exercise22 (p : PrimeSpectrum A) :
    Set.range (PrimeSpectrum.comap (algebraMap A (Localization.AtPrime p.asIdeal))) =
      {q | ∀ U : Set (PrimeSpectrum A), IsOpen U → p ∈ U → q ∈ U} := by
  rw [PrimeSpectrum.localization_comap_range _ p.asIdeal.primeCompl]
  ext q
  simp only [Set.mem_ofPred_eq, ← specializes_iff_forall_open, ← PrimeSpectrum.le_iff_specializes,
    Set.disjoint_left]
  exact ⟨fun h x hx => by_contra fun hn => h hn hx, fun h x hx hq => hx (h hq)⟩


universe a b
/-- 17. Compare the two scalar extensions inside the extension to C. -/
theorem exercise17 (A : Type a) (B : Type b) [CommRing A] [CommRing B] [Algebra A B]
    (C : Type*) [CommRing C] [Algebra A C] [Algebra B C]
    [IsScalarTower A B C] [Module.Flat A C] [Module.FaithfullyFlat B C] :
    Module.Flat A B := by
  apply Module.Flat.iff_lTensor_preserves_injective_linearMap.mpr
  intro X Y _ _ _ _ f hf x y h
  let j (Z : Type (max a b)) [AddCommGroup Z] [Module A Z] (z : B ⊗[A] Z) :=
    AlgebraTensorModule.cancelBaseChange A B C C Z (1 ⊗ₜ[B] z)
  have comm (z : B ⊗[A] X) : f.lTensor C (j X z) = j Y (f.lTensor B z) := by
    induction z using TensorProduct.inductionOn with
    | tmul => simp [j]
    | add _ _ h k => simp only [j, map_add, tmul_add] at *; rw [h,k]
  apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := B) (B := C) (B ⊗[A] X)
  apply (AlgebraTensorModule.cancelBaseChange A B C C X).injective
  apply Module.Flat.lTensor_preserves_injective_linearMap f hf
  exact (comm x).trans ((congrArg (j Y) h).trans (comm y).symm)

universe u v

/-- 16. The tests use the universe containing both rings. -/
theorem exercise16 (R : Type u) (D : Type v) [CommRing R] [CommRing D] [Algebra R D]
    [Module.Flat R D] :
    List.TFAE [
      ∀ I : Ideal R, (I.map (algebraMap R D)).comap (algebraMap R D) = I,
      Function.Surjective (PrimeSpectrum.comap (algebraMap R D)),
      ∀ m : Ideal R, m.IsMaximal → m.map (algebraMap R D) ≠ ⊤,
      ∀ (X : Type (max u v)) [AddCommGroup X] [Module R X], Nontrivial X → Nontrivial (D ⊗[R] X),
      ∀ (X : Type (max u v)) [AddCommGroup X] [Module R X],
        Function.Injective (TensorProduct.mk R D X 1)] := by
  tfae_have 1 → 3 := by
    intro h m hm e
    exact hm.ne_top (by rw [← h m, e, Ideal.comap_top])
  tfae_have 3 → 2 := by
    intro h
    have : Module.FaithfullyFlat R D := by
      refine ⟨fun m hm => ?_⟩
      rw [Ideal.smul_top_eq_map]
      exact (Submodule.restrictScalars_eq_top_iff _ _ _).ne.mpr (h m hm)
    exact PrimeSpectrum.comap_surjective_of_faithfullyFlat
  tfae_have 2 → 5 := by
    intro h
    have := Module.FaithfullyFlat.of_comap_surjective h
    exact fun X _ _ => Module.FaithfullyFlat.tensorProduct_mk_injective X
  tfae_have 5 → 4 := fun h X _ _ _ => (h X).nontrivial
  tfae_have 4 → 1 := by
    intro h
    have := (Module.FaithfullyFlat.iff_flat_and_lTensor_faithful R D).mpr ⟨inferInstance,h⟩
    exact fun I => Ideal.comap_map_eq_self_of_faithfullyFlat I
  tfae_finish

/-- 25 as printed fails for the two identity homomorphisms of ℤ. -/
theorem exercise25Obstruction :
    ¬ ∃ h : ℤ →+* ℤ ⊗[ℤ] ℤ, ∀ x : ℤ, h x = x ⊗ₜ[ℤ] x := by
  rintro ⟨h, e⟩
  have bad := congrArg (TensorProduct.lid ℤ ℤ) (h.map_add 1 1)
  simp only [e, map_add, TensorProduct.lid_tmul, smul_eq_mul] at bad
  exact absurd bad (by decide)

end AtiyahMacdonald.Chapter03
