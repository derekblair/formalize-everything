module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Localization.Saturation
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.Tactic.TFAE

public section

open IsLocalization
namespace AtiyahMacdonald.Chapter03

variable {A : Type*} [CommRing A] (S : Submonoid A)

/-- Exercise 6. Extend a multiplicative set avoiding zero to a prime complement. -/
theorem primeEnvelope (h : (0 : A) ∉ S) :
    ∃ p : Ideal A, ∃ _ : p.IsPrime, S ≤ p.primeCompl := by
  obtain ⟨p,hp,_,hd⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal A) S
    (Set.disjoint_left.mpr fun x hx => by rwa [show x = 0 from hx])
  exact ⟨p,hp, fun _ hs hx => Set.disjoint_left.mp hd hx hs⟩

theorem exercise06 :
    Maximal (fun T : Submonoid A => (0 : A) ∉ T) S ↔
      ∃ p : Ideal A, ∃ hp : Minimal Ideal.IsPrime p, S = @Ideal.primeCompl A _ p hp.1 := by
  constructor
  · intro h
    obtain ⟨p,hp,le⟩ := primeEnvelope S h.1
    have e := le_antisymm le (h.2 (show (0 : A) ∉ p.primeCompl from fun hn => hn p.zero_mem) le)
    refine ⟨p,⟨hp, ?_⟩,e⟩
    intro q hq hqp x hx
    have l : S ≤ q.primeCompl := e.le.trans (fun _ hy hz => hy (hqp hz))
    exact Classical.byContradiction fun hn =>
      (e.le (h.2 (show (0 : A) ∉ q.primeCompl from fun hn => hn q.zero_mem) l hn)) hx
  · rintro ⟨p,hp,rfl⟩
    have := hp.1
    refine ⟨fun hn => hn p.zero_mem, ?_⟩
    intro T ht hle
    obtain ⟨q,hq,l⟩ := primeEnvelope T ht
    have qp : q ≤ p := fun _ hx => Classical.byContradiction fun hn => l (hle hn) hx
    exact fun _ hx hy => l hx (hp.2 hq qp hy)

theorem exercise06Exists (A : Type*) [CommRing A] [Nontrivial A] :
    ∃ S : Submonoid A, Maximal (fun T => (0 : A) ∉ T) S := by
  obtain ⟨⟨p,hp⟩⟩ := Ideal.nonempty_minimalPrimes (R := A) bot_ne_top
  have h : p ∈ minimalPrimes A := hp
  rw [minimalPrimes_eq_minimals] at h
  exact ⟨_, (exercise06 _).mpr ⟨p,h,rfl⟩⟩

/-- Exercise 7. The excluded elements form the union of all disjoint primes. -/
theorem outsideSaturation (x : A) :
    x ∉ S.saturation ↔ ∃ p : Ideal A, p.IsPrime ∧ x ∈ p ∧ Disjoint (p : Set A) S := by
  rw [Submonoid.mem_saturation_iff_exists_dvd]
  constructor
  · intro h
    obtain ⟨p,hp,le,d⟩ := Ideal.exists_le_prime_disjoint (Ideal.span {x}) S
      (Set.disjoint_left.mpr fun a ha hs => h ⟨a,hs,Ideal.mem_span_singleton.mp ha⟩)
    exact ⟨p,hp,(Ideal.span_singleton_le_iff_mem p).mp le,d⟩
  · rintro ⟨p,_,hx,d⟩ ⟨a,ha,u,rfl⟩
    exact Set.disjoint_left.mp d (p.mul_mem_right u hx) ha

theorem exercise07 :
    (∀ x y : A, x*y ∈ S ↔ x ∈ S ∧ y ∈ S) ↔
      ∀ x : A, x ∉ S ↔ ∃ p : Ideal A, p.IsPrime ∧ x ∈ p ∧ Disjoint (p : Set A) S := by
  constructor
  · intro h x
    rw [← outsideSaturation, Submonoid.mem_saturation_iff]
    exact not_congr ⟨fun hx => ⟨1, by simpa⟩, fun ⟨y,hy⟩ => ((h x y).mp hy).1⟩
  · intro h x y
    refine ⟨fun hxy => ⟨?_,?_⟩, fun e => S.mul_mem e.1 e.2⟩
    · by_contra hx
      obtain ⟨p,_,hp,d⟩ := (h x).mp hx
      exact Set.disjoint_left.mp d (p.mul_mem_right y hp) hxy
    · by_contra hy
      obtain ⟨p,_,hp,d⟩ := (h y).mp hy
      exact Set.disjoint_left.mp d (p.mul_mem_left x hp) hxy

theorem exercise07Least :
    IsLeast {T : SaturatedSubmonoid A | S ≤ T.toSubmonoid} S.saturation :=
  ⟨Submonoid.le_toSubmonoid_saturation, fun _ h => Submonoid.saturation_le_iff_le.mpr h⟩

theorem exercise07Translate (I : Ideal A) (h : ∀ a : A, a ∈ S ↔ a - 1 ∈ I) (x : A) :
    x ∈ S.saturation ↔ IsUnit (Ideal.Quotient.mk I x) := by
  rw [Submonoid.mem_saturation_iff, isUnit_iff_exists_inv]
  simp_rw [h, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, sub_eq_zero]
  exact ⟨fun ⟨y,e⟩ => ⟨_,e⟩, fun ⟨b,e⟩ => by
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨y,e⟩⟩

theorem exercise08 (T : Submonoid A) (h : S ≤ T) :
    List.TFAE [
      Function.Bijective (IsLocalization.map (Localization T) (RingHom.id A)
        (show S ≤ T.comap (RingHom.id A) from h) : Localization S →+* Localization T),
      ∀ t : T, IsUnit (algebraMap A (Localization S) t),
      ∀ t : T, ∃ x : A, x * t.val ∈ S,
      T ≤ S.saturation.toSubmonoid,
      ∀ p : Ideal A, p.IsPrime → ¬ Disjoint (p : Set A) T → ¬ Disjoint (p : Set A) S] := by
  let f : Localization S →+* Localization T := IsLocalization.map _ (RingHom.id A)
    (show S ≤ T.comap (RingHom.id A) from h)
  have hf (x : A) : f (algebraMap A _ x) = algebraMap A _ x := map_eq _ x
  tfae_have 1 → 2 := by
    intro bij t
    let e := RingEquiv.ofBijective f bij
    have hu : IsUnit (e (algebraMap A _ t)) := (hf t).symm ▸ map_units (Localization T) t
    simpa using hu.map e.symm
  tfae_have 2 → 1 := by
    intro u
    have := IsLocalization.of_le S T h (fun x hx => u ⟨x,hx⟩)
    let e := algEquiv T (Localization S) (Localization T)
    have eq : f = e.toAlgHom.toRingHom := by
      apply ringHom_ext S
      exact RingHom.ext fun x => (hf x).trans (e.commutes x).symm
    change Function.Bijective f
    rw [eq]
    exact e.bijective
  tfae_have 2 ↔ 3 := by
    simp_rw [← mem_saturation_iff_isUnit_algebraMap S, Submonoid.mem_saturation_iff']
  tfae_have 3 ↔ 4 := by
    simp_rw [← Submonoid.mem_saturation_iff']
    exact ⟨fun u _ hx => u ⟨_,hx⟩, fun u t => u t.property⟩
  tfae_have 4 ↔ 5 := by
    constructor
    · intro u p hp ht d
      obtain ⟨x,hp',hx⟩ := Set.not_disjoint_iff.mp ht
      exact (outsideSaturation S x).mpr ⟨p,hp,hp',d⟩ (u hx)
    · intro u x hx
      by_contra hn
      obtain ⟨p,hp,hx',d⟩ := (outsideSaturation S x).mp hn
      exact u p hp (Set.not_disjoint_iff.mpr ⟨x,hx',hx⟩) d
  tfae_finish


open scoped nonZeroDivisors

theorem exercise09 (A : Type*) [CommRing A] :
    (∀ x y : A, x*y ∈ A⁰ ↔ x ∈ A⁰ ∧ y ∈ A⁰) ∧
    (∀ x : A, x ∉ A⁰ ↔ ∃ p : Ideal A, p.IsPrime ∧ x ∈ p ∧ Disjoint (p : Set A) A⁰) ∧
    (∀ p ∈ minimalPrimes A, Disjoint (p : Set A) A⁰) ∧
    IsGreatest {T : Submonoid A | Function.Injective (algebraMap A (Localization T))} A⁰ ∧
    (FractionRing A)⁰ = IsUnit.submonoid (FractionRing A) ∧
    (A⁰ ≤ IsUnit.submonoid A → Function.Bijective (algebraMap A (FractionRing A))) := by
  refine ⟨fun _ _ => mul_mem_nonZeroDivisors, (exercise07 A⁰).mp fun _ _ => mul_mem_nonZeroDivisors,
    fun _ h => Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes h,
    ⟨IsLocalization.injective _ le_rfl, ?_⟩, IsFractionRing.nonZeroDivisors_eq_isUnit A _,
    fun h => (IsFractionRing.self_iff_bijective _).mp
      (IsFractionRing.self_iff_nonZeroDivisors_le_isUnit.mpr h)⟩
  intro T h x hx
  exact mem_nonZeroDivisors_of_injective (f := algebraMap A (Localization T)) h
    (map_units (Localization T) (⟨x,hx⟩ : T)).mem_nonZeroDivisors

end AtiyahMacdonald.Chapter03
