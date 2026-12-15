module

public import Mathlib.Algebra.Module.SnakeLemma
public import Mathlib.LinearAlgebra.LeftExact
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Chapter 2. Exact sequences -/

public section

open Function LinearMap

namespace AtiyahMacdonald.Chapter02

universe u

variable {A : Type*} [CommRing A] {L M N : Type u}
  [AddCommGroup L] [Module A L] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- 2.9(i). The converse tests the two cokernels and the identity. -/
theorem homOut (f : L →ₗ[A] M) (g : M →ₗ[A] N) :
    Exact f g ∧ Surjective g ↔ ∀ (P : Type u) [AddCommGroup P] [Module A P],
      Injective (g.lcomp A P) ∧ Exact (g.lcomp A P) (f.lcomp A P) := by
  constructor
  · rintro ⟨h, s⟩ P _ _
    exact ⟨lcomp_injective_of_surjective g s, exact_lcomp_of_exact_of_surjective P h s⟩
  intro h
  have hz : g.comp f = 0 := (h N).2 g |>.mpr ⟨LinearMap.id, rfl⟩
  have aux (p : L →ₗ[A] M) : (range p).mkQ.comp p = 0 := by
    ext x
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
  obtain ⟨k, hk⟩ := ((h (M ⧸ range f)).2 (range f).mkQ).mp (aux f)
  constructor
  · intro y
    constructor
    · intro hy
      apply (Submodule.Quotient.mk_eq_zero (range f)).mp
      change (range f).mkQ y = 0
      rw [← hk]
      change k (g y) = 0
      rw [hy, map_zero]
    · rintro ⟨x, rfl⟩
      exact DFunLike.congr_fun hz x
  · have e : (range g).mkQ = 0 := (h (N ⧸ range g)).1 (by
      change (range g).mkQ.comp g = (0 : N →ₗ[A] N ⧸ range g).comp g
      rw [zero_comp]
      ext x
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩)
    exact fun y => (Submodule.Quotient.mk_eq_zero (range g)).mp (DFunLike.congr_fun e y)

/-- 2.9(ii). Factor through the range using injectivity. -/
theorem homIn (f : L →ₗ[A] M) (g : M →ₗ[A] N) :
    Injective f ∧ Exact f g ↔ ∀ (P : Type u) [AddCommGroup P] [Module A P],
      Injective (compRight (M := P) A f) ∧
      Exact (compRight (M := P) A f) (compRight (M := P) A g) := by
  constructor
  · rintro ⟨hi, he⟩ P _ _
    refine ⟨fun x y e => LinearMap.ext fun p => hi (DFunLike.congr_fun e p), ?_⟩
    intro k
    constructor
    · intro hk
      let t := k.codRestrict (range f) (fun x => (he _).mp (DFunLike.congr_fun hk x))
      let e := LinearEquiv.ofInjective f hi
      refine ⟨e.symm.toLinearMap.comp t, LinearMap.ext fun x => ?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply (t x))
    · rintro ⟨k, rfl⟩
      exact LinearMap.ext fun x => he.apply_apply_eq_zero (k x)
  intro h
  constructor
  · apply (ker_eq_bot).mp
    have e : (ker f).subtype = 0 := (h (ker f)).1 (LinearMap.ext fun x => by
      change f x = f 0
      rw [map_zero]
      exact x.property)
    exact eq_bot_iff.mpr fun x hx => show x = 0 from DFunLike.congr_fun e (⟨x, hx⟩ : ker f)
  · obtain ⟨k, hk⟩ := ((h (ker g)).2 (ker g).subtype).mp (LinearMap.ext fun x => x.property)
    have hz := ((h L).2 f).mpr ⟨LinearMap.id, rfl⟩
    intro y
    constructor
    · exact fun hy => ⟨k ⟨y, hy⟩, DFunLike.congr_fun hk ⟨y, hy⟩⟩
    · rintro ⟨x, rfl⟩
      exact DFunLike.congr_fun hz x

/-- 2.10. Four commuting squares specify the restrictions and quotient maps. -/
theorem snake {X Y Z : Type*} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
    [AddCommGroup Z] [Module A Z] (a : L →ₗ[A] X) (b : M →ₗ[A] Y) (c : N →ₗ[A] Z)
    (f : L →ₗ[A] M) (g : M →ₗ[A] N) (i : X →ₗ[A] Y) (j : Y →ₗ[A] Z)
    (hf : Injective f) (h : Exact f g) (hg : Surjective g)
    (hi : Injective i) (k : Exact i j) (hj : Surjective j)
    (u : i.comp a = b.comp f) (v : j.comp b = c.comp g) :
    ∃ (F : ker a →ₗ[A] ker b) (G : ker b →ₗ[A] ker c) (d : ker c →ₗ[A] X ⧸ range a)
      (I : X ⧸ range a →ₗ[A] Y ⧸ range b) (J : Y ⧸ range b →ₗ[A] Z ⧸ range c),
      f.comp (ker a).subtype = (ker b).subtype.comp F ∧
      g.comp (ker b).subtype = (ker c).subtype.comp G ∧
      I.comp (range a).mkQ = (range b).mkQ.comp i ∧
      J.comp (range b).mkQ = (range c).mkQ.comp j ∧
      Injective F ∧ Exact F G ∧ Exact G d ∧ Exact d I ∧ Exact I J ∧ Surjective J ∧
      ∀ (x : ker c) (m : M), g m = x → ∀ t, i t = b m → d x = (range a).mkQ t := by
  have hu (x : L) : i (a x) = b (f x) := DFunLike.congr_fun u x
  have hv (x : M) : j (b x) = c (g x) := DFunLike.congr_fun v x
  let F := f.restrict (p := ker a) (q := ker b) fun x hx => by
    rw [mem_ker, ← hu, mem_ker.mp hx, map_zero]
  let G := g.restrict (p := ker b) (q := ker c) fun x hx => by
    rw [mem_ker, ← hv, mem_ker.mp hx, map_zero]
  let I := (range a).mapQ (range b) i (by rintro _ ⟨x, rfl⟩; exact ⟨f x, (hu x).symm⟩)
  let J := (range b).mapQ (range c) j (by rintro _ ⟨x, rfl⟩; exact ⟨g x, (hv x).symm⟩)
  refine ⟨F, G, _, I, J, rfl, rfl, rfl, rfl,
    fun x y e => Subtype.ext (hf (congrArg Subtype.val e)), ?_,
    SnakeLemma.exact_δ'_right a b c f g h i j k u v _ b.exact_subtype_ker_map
      _ c.exact_subtype_ker_map _ a.exact_map_mkQ_range hg hi G rfl Subtype.val_injective,
    SnakeLemma.exact_δ'_left a b c f g h i j k u v _ c.exact_subtype_ker_map
      _ a.exact_map_mkQ_range _ b.exact_map_mkQ_range hg hi I rfl (range a).mkQ_surjective,
    ?_, ?_, SnakeLemma.δ'_eq a b c f g h i j k u v _ c.exact_subtype_ker_map
      _ a.exact_map_mkQ_range hg hi⟩
  · intro y
    constructor
    · intro ey
      obtain ⟨x, ex⟩ := (h y).mp (congrArg Subtype.val ey)
      have hx : a x = 0 := hi (by rw [hu, ex, y.property, map_zero])
      exact ⟨⟨x, hx⟩, Subtype.ext ex⟩
    · rintro ⟨x, rfl⟩
      exact Subtype.ext (h.apply_apply_eq_zero x)
  · intro y
    obtain ⟨y, rfl⟩ := (range b).mkQ_surjective y
    constructor
    · intro ey
      obtain ⟨z, ez⟩ := (Submodule.Quotient.mk_eq_zero (range c)).mp
        (show (range c).mkQ (j y) = 0 from ey)
      obtain ⟨m, rfl⟩ := hg z
      obtain ⟨x, hx⟩ := (k (y - b m)).mp (by rw [map_sub, hv, ez, sub_self])
      refine ⟨(range a).mkQ x, ?_⟩
      change (range b).mkQ (i x) = (range b).mkQ y
      rw [hx, map_sub, show (range b).mkQ (b m) = 0 from
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨m, rfl⟩, sub_zero]
    · rintro ⟨x, ex⟩
      obtain ⟨x, rfl⟩ := (range a).mkQ_surjective x
      rw [← ex]
      change (range c).mkQ (j (i x)) = 0
      rw [k.apply_apply_eq_zero, map_zero]
  · intro z
    obtain ⟨z, rfl⟩ := (range c).mkQ_surjective z
    obtain ⟨y, rfl⟩ := hj z
    exact ⟨(range b).mkQ y, rfl⟩

/-- Cancellation of adjacent kernel contributions in an abelian group. -/
theorem telescope {G : Type*} [AddCommGroup G] (w : ℕ → G) (n : ℕ) :
    ∑ i ∈ Finset.range n, ((-1 : ℤ)^i) • (w i + w (i+1)) =
      w 0 - ((-1 : ℤ)^n) • w n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ, mul_neg_one, neg_smul, smul_add]
    abel

/-- 2.11. Index the non-padding terms from 0 to n. Only arrows through d n
are used. The latter is the terminal zero map. -/
theorem alternatingSum {G : Type*} [AddCommGroup G]
    (C : ∀ (X : Type u) [AddCommGroup X] [Module A X], Prop)
    (w : ∀ (X : Type u) [AddCommGroup X] [Module A X], G)
    (add : ∀ {X Y Z : Type u} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
      [AddCommGroup Z] [Module A Z], C X → C Y → C Z →
      ∀ (f : X →ₗ[A] Y) (g : Y →ₗ[A] Z), Injective f → Exact f g → Surjective g →
        w Y = w X + w Z)
    (n : ℕ) (V : ℕ → Type u) [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)]
    (d : ∀ i, V i →ₗ[A] V (i+1)) (start : Injective (d 0)) (stop : d n = 0)
    (he : ∀ i < n, Exact (d i) (d (i+1))) (hv : ∀ i ≤ n, C (V i))
    (hk : ∀ i ≤ n, C (ker (d i))) :
    ∑ i ∈ Finset.range (n+1), ((-1 : ℤ)^i) • w (V i) = 0 := by
  have z (x : ker (d 0)) : x = 0 := Subtype.ext (start (by
    change d 0 x = d 0 0
    rw [map_zero]
    exact x.property))
  have zero : w (ker (d 0)) = 0 := by
    have e := add (hk 0 (Nat.zero_le _)) (hk 0 (Nat.zero_le _)) (hk 0 (Nat.zero_le _))
      LinearMap.id LinearMap.id injective_id
      (fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => z x⟩) surjective_id
    exact (add_left_cancel (show w (ker (d 0)) + w (ker (d 0)) = w (ker (d 0)) + 0 by
      rw [← e, add_zero]))
  have last : w (V n) = w (ker (d n)) := by
    rw [add (hk n le_rfl) (hv n le_rfl) (hk 0 (Nat.zero_le _)) (ker (d n)).subtype
      0 Subtype.val_injective (fun x => ⟨fun _ => ⟨⟨x, by simp [stop]⟩, rfl⟩, fun _ => rfl⟩)
      (fun x => ⟨0, (z x).symm⟩), zero, add_zero]
  rw [Finset.sum_range_succ, last]
  have step (i : ℕ) (hi : i < n) : w (V i) = w (ker (d i)) + w (ker (d (i+1))) := by
    let p := (d i).codRestrict (ker (d (i+1))) (he i hi).apply_apply_eq_zero
    apply add (hk i hi.le) (hv i hi.le) (hk _ hi) (ker (d i)).subtype p Subtype.val_injective
    · intro x
      exact ⟨fun e => ⟨⟨x, congrArg Subtype.val e⟩, rfl⟩,
        by rintro ⟨y, rfl⟩; exact Subtype.ext y.property⟩
    · intro y
      obtain ⟨x, hx⟩ := (he i hi y).mp y.property
      exact ⟨x, Subtype.ext hx⟩
  rw [Finset.sum_congr rfl (fun i hi => congrArg (((-1 : ℤ)^i) • ·)
    (step i (Finset.mem_range.mp hi))), telescope (fun i => w (ker (d i))), zero]
  abel

end AtiyahMacdonald.Chapter02
