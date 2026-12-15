module

public import AtiyahMacdonald.Chapter05Extension
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.TFAE

public section

namespace AtiyahMacdonald.Chapter05

open Ideal
universe u
variable {A : Type u} [CommRing A]

/-- A closed point over a suitable closed point of the base avoids v. -/
theorem exercise22 {B : Type*} [CommRing B] [Algebra A B] [FaithfulSMul A B]
    [IsDomain A] [IsDomain B] [Algebra.FiniteType A B]
    (h : (⊥ : Ideal A).jacobson = ⊥) : (⊥ : Ideal B).jacobson = ⊥ := by
  apply Ideal.eq_jacobson_iff_notMem.mpr
  intro v hv
  obtain ⟨s, hs, he⟩ := extension.{u} A (v := v) hv
  obtain ⟨p, ⟨_, hp⟩, hn⟩ := Ideal.eq_jacobson_iff_notMem.mp h s hs
  let := Ideal.Quotient.field p
  let L := AlgebraicClosure (A ⧸ p)
  let f := (algebraMap (A ⧸ p) L).comp (Ideal.Quotient.mk p)
  have hf : f s ≠ 0 := fun e ↦ hn (Ideal.Quotient.eq_zero_iff_mem.mp
    ((map_eq_zero_iff _ (algebraMap (A ⧸ p) L).injective).mp e))
  obtain ⟨g, hg, hgv⟩ := he L f hf
  refine ⟨RingHom.ker g, ⟨bot_le, ?_⟩, hgv⟩
  have hi : f.IsIntegral := RingHom.IsIntegral.trans _ _
    (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective)
    (algebraMap_isIntegral_iff.mpr inferInstance)
  have eq : g.comp (algebraMap A B) = f := RingHom.ext hg
  let := g.toAlgebra
  have : Algebra.IsIntegral B L := algebraMap_isIntegral_iff.mp
    (RingHom.IsIntegral.tower_top (algebraMap A B) g (eq.symm ▸ hi))
  exact Algebra.ker_algebraMap_isMaximal_of_isIntegral B L

/-- 23(iii) implies 23(i). Maximize among ideals missing all powers of x. -/
theorem jacobsonOfStrict (h : ∀ p : Ideal A, p.IsPrime → ¬p.IsMaximal →
    p = sInf {q | p < q ∧ q.IsPrime}) : IsJacobsonRing A := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro p hp
  apply Ideal.eq_jacobson_iff_notMem.mpr
  intro x hx
  let S := Submonoid.powers x
  have d : Disjoint (p : Set A) S := Set.disjoint_left.mpr (by
    rintro _ hy ⟨n, rfl⟩
    exact hx (hp.mem_of_pow_mem n hy))
  have ⟨q, hl, hq⟩ := zorn_le_nonempty₀ {q : Ideal A | Disjoint (q : Set A) S}
    (fun c hc chain J hJ ↦ ?_) p d
  · have prime := Ideal.isPrime_of_maximally_disjoint q S hq.1 fun _ e ↦ hq.not_prop_of_gt e
    have hn : x ∉ q := fun e ↦ Set.disjoint_left.mp hq.1 e (Submonoid.mem_powers x)
    refine ⟨q, ⟨hl, ?_⟩, hn⟩
    by_contra nm
    apply hn
    rw [h q prime nm, Ideal.mem_sInf]
    intro I hI
    obtain ⟨_, hy, n, rfl⟩ := Set.not_disjoint_iff.mp
      (show ¬Disjoint (I : Set A) S from hq.not_prop_of_gt hI.1)
    exact hI.2.mem_of_pow_mem n hy
  · have : Nonempty c := ⟨⟨J, hJ⟩⟩
    refine ⟨sSup c, Set.disjoint_left.mpr fun y hy ↦ ?_, fun _ ↦ le_sSup⟩
    obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed _ chain.directed).mp (sSup_eq_iSup' c ▸ hy)
    exact Set.disjoint_left.mp (hc i.2) hi

/-- 23. The first condition is the intersection of all maximal ideals over p. -/
theorem exercise23 (A : Type u) [CommRing A] :
    List.TFAE [∀ p : Ideal A, p.IsPrime → p.jacobson = p,
      ∀ I : Ideal A, (⊥ : Ideal (A ⧸ I)).radical = Ring.jacobson (A ⧸ I),
      ∀ p : Ideal A, p.IsPrime → ¬p.IsMaximal → p = sInf {q | p < q ∧ q.IsPrime}] := by
  tfae_have 1 → 2 := by
    intro h I
    have := isJacobsonRing_iff_prime_eq.mpr h
    exact Ideal.radical_eq_jacobson_iff_radical_quotient_eq_ringJacobson.mp I.radical_eq_jacobson
  tfae_have 2 → 3 := by
    intro h p hp hn
    have e : p = p.jacobson := hp.radical.symm.trans
      (Ideal.radical_eq_jacobson_iff_radical_quotient_eq_ringJacobson.mpr (h p))
    refine le_antisymm (le_sInf fun _ hi ↦ hi.1.le) ?_
    conv_rhs => rw [e, jacobson]
    exact le_sInf fun q hq ↦ sInf_le ⟨lt_of_le_of_ne hq.1
      (fun eq ↦ hn (eq.symm ▸ hq.2)), hq.2.isPrime⟩
  tfae_have 3 → 1 := fun h ↦ isJacobsonRing_iff_prime_eq.mp (jacobsonOfStrict h)
  tfae_finish

theorem exercise24Int (B : Type*) [CommRing B] [Algebra.FiniteType ℤ B] : IsJacobsonRing B := by
  have : IsJacobsonRing ℤ := by
    apply isJacobsonRing_iff_prime_eq.mpr
    intro p hp
    by_cases h : p = ⊥
    · subst p
      apply eq_bot_iff.mpr
      intro x hx
      rw [Ideal.jacobson_bot] at hx
      rcases Int.isUnit_iff.mp (Ring.mem_jacobson_iff.mp hx x) with e | e
      · exact mul_self_eq_zero.mp (by omega : x*x = 0)
      · have := mul_self_nonneg x
        omega
    have := IsPrime.to_maximal_ideal h
    exact Ideal.jacobson_eq_self_of_isMaximal
  exact isJacobsonRing_of_finiteType (A := ℤ)

theorem exercise24Field (k B : Type*) [Field k] [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] : IsJacobsonRing B :=
  isJacobsonRing_of_finiteType (A := k)

/-- 25. For the converse, take a closed point after inverting x modulo p. -/
theorem exercise25 (A : Type u) [CommRing A] :
    IsJacobsonRing A ↔ ∀ (L : Type u) [Field L] [Algebra A L] [Algebra.FiniteType A L],
      Module.Finite A L := by
  refine ⟨fun _ L _ _ _ ↦ finite_of_finite_type_of_isJacobsonRing A L, ?_⟩
  intro h
  apply isJacobsonRing_iff_prime_eq.mpr
  intro p hp
  apply Ideal.eq_jacobson_iff_notMem.mpr
  intro x hx
  let y := Ideal.Quotient.mk p x
  let D := Localization.Away y
  have := Localization.Away.isDomain (show y ≠ 0 from mt Ideal.Quotient.eq_zero_iff_mem.mp hx)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal D
  let L := D ⧸ m
  let := Ideal.Quotient.field m
  have := h L
  refine ⟨RingHom.ker (algebraMap A L),
    ⟨?_, Algebra.ker_algebraMap_isMaximal_of_isIntegral A L⟩, ?_⟩
  · intro a ha
    rw [RingHom.mem_ker, IsScalarTower.algebraMap_apply A (A ⧸ p) L,
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  · rw [RingHom.mem_ker, IsScalarTower.algebraMap_apply A D L,
      IsScalarTower.algebraMap_apply A (A ⧸ p) D]
    exact ((IsLocalization.Away.algebraMap_isUnit (S := D) y).map (algebraMap D L)).ne_zero

end AtiyahMacdonald.Chapter05
