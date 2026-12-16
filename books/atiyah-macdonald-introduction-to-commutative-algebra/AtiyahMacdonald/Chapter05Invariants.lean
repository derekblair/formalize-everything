module

public import AtiyahMacdonald.Chapter05Exercises

public section

namespace AtiyahMacdonald.Chapter05

open FixedPoints IsLocalization

variable {A G : Type*} [CommRing A] [Group G] [MulSemiringAction G A]

/-- Exercise 12, first assertion. -/
theorem exercise12integral (A G : Type*) [CommRing A] [Group G] [Finite G]
    [MulSemiringAction G A] : Algebra.IsIntegral (subring A G) A := by
  let : Algebra.IsInvariant (subring A G) A G := ⟨fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  exact Algebra.IsInvariant.isIntegral _ _ G

namespace Invariants

variable (S : Submonoid A) (stable : ∀ g : G, ∀ s ∈ S, g • s ∈ S)
  (B : Type*) [CommRing B] [Algebra A B] [IsLocalization S B]

include stable in
theorem extendsAction :
    ∃ _ : MulSemiringAction G B, ∀ g : G, ∀ a : A,
      g • algebraMap A B a = algebraMap A B (g • a) := by
  let f (g : G) : B →+* B := IsLocalization.map B (MulSemiringAction.toRingHom G A g)
    (M := S) (T := S) (fun _ hs ↦ stable g _ hs)
  have hf (g : G) (a : A) : f g (algebraMap A B a) = algebraMap A B (g • a) :=
    IsLocalization.map_eq _ _
  have h1 : f 1 = RingHom.id B := by
    apply IsLocalization.ringHom_ext S
    ext a
    simp [hf]
  have hm (g h : G) : f (g * h) = (f g).comp (f h) := by
    apply IsLocalization.ringHom_ext S
    ext a
    simp [hf, mul_smul]
  exact ⟨{ smul := fun g b ↦ f g b
           one_smul := RingHom.congr_fun h1
           mul_smul := fun g h ↦ RingHom.congr_fun (hm g h)
           smul_add := fun g ↦ map_add (f g)
           smul_zero := fun g ↦ map_zero (f g)
           smul_mul := fun g ↦ map_mul (f g)
           smul_one := fun g ↦ map_one (f g) }, hf⟩

variable [Finite G]

include stable in
private theorem multiple (s : S) :
    ∃ d : S.comap (subring A G).subtype, (s : A) ∣ d.val.val := by
  let := Fintype.ofFinite G
  refine ⟨⟨⟨∏ g : G, g • (s : A), Finset.smul_prod_perm _⟩,
    S.prod_mem fun g _ ↦ stable g _ s.property⟩, ?_⟩
  simpa using Finset.dvd_prod_of_mem (fun g : G ↦ g • (s : A)) (Finset.mem_univ (1 : G))

variable {B} [MulSemiringAction G B]
  (compat : ∀ g : G, ∀ a : A, g • algebraMap A B a = algebraMap A B (g • a))

include stable compat in
private theorem clear (x : A) (hx : ∀ g : G, g • algebraMap A B x = algebraMap A B x) :
    ∃ d : S.comap (subring A G).subtype, d.val.val * x ∈ subring A G := by
  let := Fintype.ofFinite G
  have he (g : G) := IsLocalization.exists_of_eq (M := S) ((compat g x).symm.trans (hx g))
  choose c hc using he
  obtain ⟨d, hd⟩ := multiple S stable
    ⟨∏ g, (c g : A), S.prod_mem fun g _ ↦ (c g).property⟩
  refine ⟨d, fun g ↦ ?_⟩
  rw [smul_mul', show g • d.val.val = d.val.val from d.val.property g]
  obtain ⟨u, hu⟩ := dvd_trans (Finset.dvd_prod_of_mem (fun i ↦ (c i : A))
    (Finset.mem_univ g)) hd
  rw [hu, mul_comm _ u, mul_assoc, hc, mul_assoc]

include stable compat in
/-- Orbit products give fixed denominators. Clear the errors in the numerator
simultaneously, since equality after localization need not hold in A. -/
theorem fixedLocalization :
    Nonempty (Localization (S.comap (subring A G).subtype) ≃+* subring B G) := by
  let T := S.comap (subring A G).subtype
  let f : subring A G →+* subring B G :=
    ((algebraMap A B).comp (subring A G).subtype).codRestrict _ fun x g ↦
      (compat g x).trans (congrArg _ (x.property g))
  let := f.toAlgebra
  have h : IsLocalization T (subring B G) := by
    refine (isLocalization_iff T _).2 ⟨?_, ?_, ?_⟩
    · intro d
      obtain ⟨b, hb⟩ := (map_units B (⟨d.val.val, d.property⟩ : S)).exists_right_inv
      change algebraMap A B d.val.val * b = 1 at hb
      have hu := map_units B (⟨d.val.val, d.property⟩ : S)
      have fix : b ∈ subring B G := by
        intro g
        apply hu.mul_left_cancel
        change algebraMap A B d.val.val * (g • b) = algebraMap A B d.val.val * b
        rw [hb, ← show g • algebraMap A B d.val.val = algebraMap A B d.val.val from
          (f d.val).property g, ← smul_mul', hb, smul_one]
      exact IsUnit.of_mul_eq_one (⟨b, fix⟩ : subring B G) (Subtype.ext hb)
    · intro z
      obtain ⟨⟨a, s⟩, ha⟩ := surj S z.val
      change z.val * algebraMap A B s.val = algebraMap A B a at ha
      obtain ⟨d, u, hu⟩ := multiple S stable s
      have e : z.val * algebraMap A B d.val.val = algebraMap A B (a * u) := by
        rw [hu, map_mul, ← mul_assoc, ha, map_mul]
      obtain ⟨c, hc⟩ := clear S stable compat (a * u) fun g ↦ by
        rw [← e, smul_mul', show g • z.val = z.val from z.property g,
          show g • algebraMap A B d.val.val = algebraMap A B d.val.val from (f d.val).property g]
      refine ⟨(⟨_, hc⟩, c * d), Subtype.ext ?_⟩
      change z.val * algebraMap A B (c.val.val * d.val.val) =
        algebraMap A B (c.val.val * (a * u))
      rw [map_mul, map_mul, ← e, mul_left_comm]
    · intro x y hxy
      obtain ⟨s, hs⟩ := IsLocalization.exists_of_eq (M := S) (x := x.val) (y := y.val)
        (congrArg Subtype.val hxy : algebraMap A B x.val = algebraMap A B y.val)
      obtain ⟨d, u, hu⟩ := multiple S stable s
      refine ⟨d, Subtype.ext ?_⟩
      change d.val.val * x.val = d.val.val * y.val
      rw [hu, mul_comm _ u, mul_assoc, hs, mul_assoc]
  exact ⟨(IsLocalization.algEquiv T (Localization T) (subring B G)).toRingEquiv⟩

end Invariants

/-- Exercise 12, second assertion, for any model of the localization. -/
theorem exercise12 [Finite G] (S : Submonoid A) (stable : ∀ g : G, ∀ s ∈ S, g • s ∈ S)
    (B : Type*) [CommRing B] [Algebra A B] [IsLocalization S B] :
    ∃ _ : MulSemiringAction G B, (∀ g : G, ∀ a : A,
      g • algebraMap A B a = algebraMap A B (g • a)) ∧
      Nonempty (Localization (S.comap (subring A G).subtype) ≃+* subring B G) := by
  obtain ⟨act, h⟩ := Invariants.extendsAction S stable B
  exact ⟨act, h, Invariants.fixedLocalization S stable h⟩

end AtiyahMacdonald.Chapter05
