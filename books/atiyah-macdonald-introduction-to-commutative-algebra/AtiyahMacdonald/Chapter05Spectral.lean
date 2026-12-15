module

public import AtiyahMacdonald.Chapter03Exercises
public import Mathlib.RingTheory.Ideal.HasGoingUp
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.Ideal.Int

public section

namespace AtiyahMacdonald.Chapter05

open PrimeSpectrum

variable {A B : Type*} [CommRing A] [CommRing B]

private theorem square {X Y U V : Type*} (f : X → Y) (g : U → V)
    (i : U → X) (j : V → Y) (hj : Function.Injective j)
    (e : j ∘ g = f ∘ i) :
    Function.Surjective g ↔ ∀ y ∈ Set.range j, ∃ x ∈ Set.range i, f x = y := by
  constructor
  · rintro h _ ⟨v, rfl⟩
    obtain ⟨u, rfl⟩ := h v
    exact ⟨i u, ⟨u, rfl⟩, congrFun e.symm u⟩
  · intro h v
    obtain ⟨_, ⟨u, rfl⟩, he⟩ := h _ ⟨v, rfl⟩
    exact ⟨u, hj ((congrFun e u).trans he)⟩

private theorem quotientRange (p : PrimeSpectrum A) :
    Set.range (comap (Ideal.Quotient.mk p.asIdeal)) = {q | p ⤳ q} := by
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
  ext q
  rw [mem_zeroLocus, Set.mem_ofPred, ← le_iff_specializes]
  rfl

private theorem localRange (p : PrimeSpectrum A) :
    Set.range (comap (algebraMap A (Localization.AtPrime p.asIdeal))) = {q | q ⤳ p} := by
  rw [Chapter03.exercise22]
  ext q
  exact specializes_iff_forall_open.symm

/-- Translate specialization lifting into the usual algebraic properties.
This applies both to f and to the inclusion of its image. -/
theorem exercise10lifting [Algebra A B] :
    (Algebra.HasGoingUp A B ↔ SpecializingMap (comap (algebraMap A B))) ∧
    (Algebra.HasGoingDown A B ↔ GeneralizingMap (comap (algebraMap A B))) :=
  ⟨Algebra.HasGoingUp.iff_specializingMap_primeSpectrumComap,
    Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap⟩

variable (f : A →+* B)

/-- 10(i), with the prime lifting condition expressed by specialization. -/
theorem exercise10up :
    (IsClosedMap (comap f) → SpecializingMap (comap f)) ∧
    (SpecializingMap (comap f) ↔ ∀ q : PrimeSpectrum B,
      Function.Surjective (comap (Ideal.quotientMap (I := (comap f q).asIdeal) q.asIdeal f le_rfl))) := by
  refine ⟨fun h ↦ h.specializingMap, ?_⟩
  have aux (q : PrimeSpectrum B) := square (comap f)
    (comap (Ideal.quotientMap (I := (comap f q).asIdeal) q.asIdeal f le_rfl))
    (comap (Ideal.Quotient.mk q.asIdeal)) (comap (Ideal.Quotient.mk (comap f q).asIdeal))
    (comap_injective_of_surjective _ Ideal.Quotient.mk_surjective) (by
      rw [← comap_comp, ← comap_comp]
      congr 1)
  simp_rw [aux, quotientRange]
  exact ⟨fun h _ _ he ↦ h he, fun h q p he ↦ h q p he⟩

/-- An open spectral map lifts generalizations. Clear a denominator in
the extension of the smaller prime and use the image of its basic open. -/
private theorem openDown (h : IsOpenMap (comap f)) : GeneralizingMap (comap f) := by
  intro q p hp
  let j := algebraMap B (Localization.AtPrime q.asIdeal)
  have ex : p ∈ Set.range (comap (j.comp f)) := by
    apply (mem_range_comap_iff _).mpr
    refine le_antisymm ?_ Ideal.le_comap_map
    intro a ha
    rw [Ideal.mem_comap, RingHom.comp_apply, ← Ideal.map_map,
      IsLocalization.algebraMap_mem_map_algebraMap_iff q.asIdeal.primeCompl] at ha
    obtain ⟨s, hs, he⟩ := ha
    obtain ⟨t, ht, et⟩ := specializes_iff_forall_open.mp hp _ (h _ (isOpen_basicOpen (a := s)))
      ⟨q, hs, rfl⟩
    have le : p.asIdeal.map f ≤ t.asIdeal := Ideal.map_le_iff_le_comap.mpr et.ge
    have ha' := (t.isPrime.mem_or_mem (le he)).resolve_left ((mem_basicOpen _ _).mp ht)
    rw [← et]
    exact ha'
  obtain ⟨r, hr⟩ := ex
  exact ⟨comap j r, (show comap j r ∈ {t | t ⤳ q} by rw [← localRange]; exact ⟨r, rfl⟩), hr⟩

/-- 10(ii) with going down taken over the source. -/
theorem exercise10down :
    (IsOpenMap (comap f) → GeneralizingMap (comap f)) ∧
    (GeneralizingMap (comap f) ↔ ∀ q : PrimeSpectrum B,
      Function.Surjective (comap (Localization.localRingHom (comap f q).asIdeal q.asIdeal f rfl))) := by
  refine ⟨openDown f, ?_⟩
  have aux (q : PrimeSpectrum B) := square (comap f)
    (comap (Localization.localRingHom (comap f q).asIdeal q.asIdeal f rfl))
    (comap (algebraMap B (Localization.AtPrime q.asIdeal)))
    (comap (algebraMap A (Localization.AtPrime (comap f q).asIdeal)))
    (localization_comap_injective _ (comap f q).asIdeal.primeCompl) (by
      rw [← comap_comp, ← comap_comp]
      congr 1
      exact RingHom.ext fun x ↦ Localization.localRingHom_to_map (comap f q).asIdeal q.asIdeal f rfl x)
  simp_rw [aux, localRange]
  exact ⟨fun h _ _ he ↦ h he, fun h q p he ↦ h q p he⟩

private theorem restrictOrder (p q : PrimeSpectrum f.range) :
    comap f.rangeRestrict p ⤳ comap f.rangeRestrict q ↔ p ⤳ q := by
  rw [← le_iff_specializes, ← le_iff_specializes]
  exact Ideal.comap_le_comap_iff_of_surjective _ f.rangeRestrict_surjective _ _

/-- Going up over the image is equivalent to going up over the source,
since larger primes still contain the kernel. -/
theorem exercise10imageUp :
    SpecializingMap (comap f.range.subtype) ↔ SpecializingMap (comap f) := by
  constructor
  · intro h q p hp
    have hr : p ∈ Set.range (comap f.rangeRestrict) := by
      rw [range_comap_of_surjective _ _ f.rangeRestrict_surjective, RingHom.ker_rangeRestrict,
        mem_zeroLocus]
      exact (Ideal.ker_le_comap f).trans ((le_iff_specializes _ _).mpr hp : (comap f q).asIdeal ≤ p.asIdeal)
    obtain ⟨r, rfl⟩ := hr
    obtain ⟨t, ht, et⟩ := h ((restrictOrder f (comap f.range.subtype q) r).mp hp)
    exact ⟨t, ht, congrArg (comap f.rangeRestrict) et⟩
  · intro h q p hp
    obtain ⟨t, ht, et⟩ := h (a := q) ((restrictOrder f (comap f.range.subtype q) p).mpr hp)
    exact ⟨t, ht, comap_injective_of_surjective _ f.rangeRestrict_surjective et⟩

theorem exercise10imageDown (h : GeneralizingMap (comap f)) :
    GeneralizingMap (comap f.range.subtype) := by
  intro q p hp
  obtain ⟨t, ht, et⟩ := h (a := q) ((restrictOrder f p (comap f.range.subtype q)).mpr hp)
  exact ⟨t, ht, comap_injective_of_surjective _ f.rangeRestrict_surjective et⟩

/-- For a surjection the inclusion of the image is an isomorphism. -/
private theorem imageDownOfSurjective (hf : Function.Surjective f) :
    GeneralizingMap (comap f.range.subtype) := by
  intro q p hp
  have hs : Function.Surjective f.range.subtype := fun b ↦ ⟨⟨b, hf b⟩, rfl⟩
  have hr : p ∈ Set.range (comap f.range.subtype) := by
    rw [range_comap_of_surjective _ _ hs, mem_zeroLocus]
    intro a ha
    have hz : a = 0 := Subtype.ext (show a.val = 0 from ha)
    exact hz.symm ▸ p.asIdeal.zero_mem
  obtain ⟨t, rfl⟩ := hr
  refine ⟨t, (le_iff_specializes _ _).mp ?_, rfl⟩
  exact (Ideal.comap_le_comap_iff_of_surjective _ hs _ _).mp ((le_iff_specializes _ _).mpr hp)

/-- The printed image-based (b') does not imply (c'). The zero prime
of ℤ lies below (2) but cannot lift through the quotient. -/
theorem exercise10obstruction :
    let f := Ideal.Quotient.mk (Ideal.span {(2 : ℤ)})
    GeneralizingMap (comap f.range.subtype) ∧
      ¬ ∀ q, Function.Surjective (comap
        (Localization.localRingHom (comap f q).asIdeal q.asIdeal f rfl)) := by
  intro g
  refine ⟨imageDownOfSurjective g Ideal.Quotient.mk_surjective, ?_⟩
  rw [← (exercise10down g).2]
  intro h
  have hm : (Ideal.span {(2 : ℤ)}).IsMaximal := by simpa using Int.ideal_span_isMaximal_of_prime 2
  let q : PrimeSpectrum (ℤ ⧸ Ideal.span {(2 : ℤ)}) := ⟨⊥, inferInstance⟩
  let p : PrimeSpectrum ℤ := ⟨⊥, inferInstance⟩
  obtain ⟨t, _, et⟩ := h (a := q) (b := p) ((le_iff_specializes _ _).mp
    (show p.asIdeal ≤ (comap g q).asIdeal from bot_le))
  have he : (2 : ℤ) ∈ (comap g t).asIdeal := by
    change g 2 ∈ t.asIdeal
    rw [show g 2 = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]
    exact t.asIdeal.zero_mem
  rw [et] at he
  exact (by decide : (2 : ℤ) ≠ 0) he

end AtiyahMacdonald.Chapter05
