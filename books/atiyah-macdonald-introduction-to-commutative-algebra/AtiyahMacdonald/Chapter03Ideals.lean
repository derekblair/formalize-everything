module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Ideal.Colon

public section

open IsLocalization
namespace AtiyahMacdonald.Chapter03

variable {A : Type*} [CommRing A] (S : Submonoid A)
  (M : Type*) [AddCommGroup M] [Module A M]

local notation "L" => Localization S
local notation "ι" => algebraMap A L

/-- 3.11(i) -/
theorem extended (J : Ideal L) : (J.comap ι).map ι = J := map_under S L J

/-- 3.11(ii), with the union written pointwise. -/
theorem saturation (I : Ideal A) (x : A) :
    (x ∈ (I.map ι).comap ι ↔ ∃ s : S, x ∈ I.colon {s.val}) ∧
    (I.map ι = ⊤ ↔ ∃ s : S, s.val ∈ I) := by
  constructor
  · rw [Ideal.mem_comap, algebraMap_mem_map_algebraMap_iff S]
    simp only [Submodule.mem_colon_singleton, smul_eq_mul, Subtype.exists, mul_comm x]
    exact ⟨fun ⟨m,h,e⟩ => ⟨m,h,e⟩, fun ⟨m,h,e⟩ => ⟨m,h,e⟩⟩
  · rw [← not_not (a := I.map ι = ⊤)]
    exact (not_congr (map_algebraMap_ne_top_iff_disjoint S L I)).trans
      (Set.not_disjoint_iff.trans ⟨fun ⟨s,h,e⟩ => ⟨⟨s,h⟩,e⟩, fun ⟨s,e⟩ => ⟨s,s.2,e⟩⟩)

/-- 3.11(iii) -/
theorem contracted (I : Ideal A) :
    (∃ J : Ideal L, J.comap ι = I) ↔
      ∀ (s : S) (y : A ⧸ I), Ideal.Quotient.mk I s * y = 0 → y = 0 := by
  constructor
  · rintro ⟨J, h⟩ s y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem,
      ← h, Ideal.mem_comap, Ideal.mem_comap, map_mul]
    exact (Ideal.unit_mul_mem_iff_mem J (map_units L s)).mp
  · intro h
    refine ⟨I.map ι, le_antisymm ?_ Ideal.le_comap_map⟩
    intro x hx
    obtain ⟨s, hs, e⟩ := (algebraMap_mem_map_algebraMap_iff S L I x).mp hx
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      (h ⟨s, hs⟩ _ (by rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact e))

/-- 3.11(iv) -/
def primes : {p : Ideal L // p.IsPrime} ≃o
    {p : Ideal A // p.IsPrime ∧ Disjoint (S : Set A) (p : Set A)} :=
  orderIsoOfPrime S L

/-- 3.11(v) -/
theorem idealOperations (I J : Ideal A) :
    (I ⊔ J).map ι = I.map ι ⊔ J.map ι ∧
    (I * J).map ι = I.map ι * J.map ι ∧
    (I ⊓ J).map ι = I.map ι ⊓ J.map ι ∧
    I.radical.map ι = (I.map ι).radical :=
  ⟨Ideal.map_sup _ _ _, Ideal.map_mul _ _ _, map_inf (mapFrameHom S L) I J, map_radical S L I⟩

/-- 3.12 -/
theorem nilradicalMap : (nilradical A).map ι = nilradical L := by
  change (⊥ : Ideal A).radical.map ι = (⊥ : Ideal L).radical
  rw [map_radical S, Ideal.map_bot]

/-- 3.13 -/
def primesBelow (p : Ideal A) [p.IsPrime] :
    {q : Ideal (Localization.AtPrime p) // q.IsPrime} ≃o
      {q : Ideal A // q.IsPrime ∧ q ≤ p} :=
  IsLocalization.AtPrime.orderIsoOfPrime _ p

/-- 3.16 -/
theorem primeContraction {B : Type*} [CommRing B] (f : A →+* B) (p : Ideal A) [p.IsPrime] :
    (∃ q : Ideal B, q.IsPrime ∧ q.comap f = p) ↔ (p.map f).comap f = p := by
  constructor
  · rintro ⟨q, _, rfl⟩
    exact le_antisymm (Ideal.comap_mono Ideal.map_comap_le) Ideal.le_comap_map
  · intro h
    obtain ⟨q, hq, e⟩ := Ideal.exists_minimalPrimes_comap_eq (I := p.map f) f p
      (by rw [h, Ideal.minimalPrimes_eq_subsingleton_self]; exact Set.mem_singleton _)
    exact ⟨q, hq.1.1, e⟩


open LocalizedModule
variable {M}

theorem numerator (U : Submodule A M) (x : M) :
    mk x (1 : S) ∈ U.localized S ↔ ∃ s : S, s.val • x ∈ U := by
  constructor
  · rintro ⟨m, hm, t, e⟩
    rw [← IsLocalizedModule.mk_eq_mk', mk_eq] at e
    obtain ⟨u, hu⟩ := e
    rw [one_smul] at hu
    refine ⟨u*t, ?_⟩
    change (u*t) • x ∈ U
    rw [mul_smul, ← hu]
    exact U.smul_mem u.val hm
  · rintro ⟨s, h⟩
    exact ⟨s.val • x, h, s, (IsLocalizedModule.mk_eq_mk' s _).symm.trans (mk_cancel s x)⟩

/-- 3.15. Multiply the denominators for a finite generating set of P. -/
theorem colonMap (U P : Submodule A M) (hp : P.FG) :
    (U.colon (P : Set M)).map ι = (U.localized S).colon (P.localized S : Set _) := by
  classical
  obtain ⟨F, rfl⟩ := hp
  apply (orderEmbedding S L).injective
  change Ideal.comap ι _ = Ideal.comap ι _
  ext a
  rw [Ideal.mem_comap, Ideal.mem_comap, algebraMap_mem_map_algebraMap_iff S,
    Submodule.colon_span, Submodule.localized, Submodule.localized, Submodule.localized'_span, Submodule.colon_span]
  constructor
  · rintro ⟨s, hs, h⟩
    apply Submodule.mem_colon.mpr
    rintro _ ⟨x, hx, rfl⟩
    rw [IsScalarTower.algebraMap_smul, ← map_smul]
    exact (numerator S U _).mpr ⟨⟨s,hs⟩, by
      rw [← mul_smul]; exact Submodule.mem_colon.mp h x hx⟩
  · intro h
    have point (x : M) (hx : x ∈ F) : ∃ s : S, s.val • (a • x) ∈ U := by
      have e := Submodule.mem_colon.mp h _ (Set.mem_image_of_mem _ hx)
      rw [IsScalarTower.algebraMap_smul, ← map_smul] at e
      exact (numerator S U _).mp e
    choose! d hd using point
    refine ⟨(∏ x ∈ F, d x).val, Subtype.property _, Submodule.mem_colon.mpr ?_⟩
    intro x hx
    obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem d (show x ∈ F from hx)
    rw [ht, mul_comm (d x), Submonoid.coe_mul, mul_smul, mul_smul]
    exact U.smul_mem _ (hd x hx)

/-- 3.14 -/
theorem annihilatorMap (M : Type*) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    (Module.annihilator A M).map ι = Module.annihilator L (LocalizedModule S M) := by
  have h := colonMap S (⊥ : Submodule A M) ⊤ Module.Finite.fg_top
  rw [Submodule.bot_colon, Submodule.annihilator_top, Submodule.localized,
    Submodule.localized, Submodule.localized'_bot, Submodule.localized'_top,
    Submodule.bot_colon, Submodule.annihilator_top] at h
  exact h

/-- Exercise 1 -/
theorem exercise01 (M : Type*) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    Subsingleton (LocalizedModule S M) ↔ ∃ s : S, ∀ x : M, s.val • x = 0 := by
  rw [← Module.annihilator_eq_top_iff (R := L), ← annihilatorMap,
    (saturation S _ 0).2]
  simp only [Module.mem_annihilator]

end AtiyahMacdonald.Chapter03
