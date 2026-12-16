module
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Exact.Basic
@[expose] public section
namespace AtiyahMacdonald.Completions
open Filter Topology Function

theorem lemma10_1 (G : Type*) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] :
    ∃ H : AddSubgroup G, (H : Set G) = ⋂ U ∈ 𝓝 (0 : G), U ∧
      (H : Set G) = closure {0} ∧ T2Space (G ⧸ H) ∧ (T2Space G ↔ H = ⊥) := by
  let H := (⊥ : AddSubgroup G).topologicalClosure
  have e : (H : Set G) = closure {0} := rfl
  have : IsClosed (H : Set G) := e.symm ▸ isClosed_closure
  refine ⟨H, ?_, e, inferInstance, ?_⟩
  · rw [e]
    ext x
    simp only [Set.mem_iInter, ← specializes_iff_mem_closure, specializes_comm (x := (0 : G)),
      specializes_iff_pure, Filter.le_def, mem_pure]
  · rw [IsTopologicalAddGroup.t2Space_iff_zero_closed, ← closure_eq_iff_isClosed, ← e]
    change (H : Set G) = ((⊥ : AddSubgroup G) : Set G) ↔ H = ⊥
    exact SetLike.coe_set_eq

universe u
variable {A B C : ℕ → Type u} [∀ n, AddCommGroup (A n)]
  [∀ n, AddCommGroup (B n)] [∀ n, AddCommGroup (C n)]

/-- A tower is specified by its consecutive transition maps. -/
def limit (a : ∀ n, A (n+1) →ₗ[ℤ] A n) : Submodule ℤ (∀ n, A n) where
  carrier := {x | ∀ n, a n (x (n+1)) = x n}
  zero_mem' := fun n => map_zero _
  add_mem' {x y} hx hy n := by simp only [Pi.add_apply, map_add, hx n, hy n]
  smul_mem' r x hx n := by simp only [Pi.smul_apply, map_smul, hx n]

/-- The map `d(xₙ) = xₙ - aₙ(xₙ₊₁)` on `∏ Aₙ` from the proof of 10.2.
Its kernel is the limit. -/
def diff (a : ∀ n, A (n+1) →ₗ[ℤ] A n) : (∀ n, A n) →ₗ[ℤ] ∀ n, A n :=
  LinearMap.pi fun n => LinearMap.proj n - (a n).comp (LinearMap.proj (n+1))

theorem ker_diff (a : ∀ n, A (n+1) →ₗ[ℤ] A n) : LinearMap.ker (diff a) = limit a := by
  ext x
  simp only [LinearMap.mem_ker, diff, funext_iff, LinearMap.pi_apply, LinearMap.sub_apply,
    LinearMap.proj_apply, LinearMap.comp_apply, Pi.zero_apply, sub_eq_zero]
  exact forall_congr' fun n => eq_comm

/-- The first derived limit `lim¹ Aₙ = coker d`. -/
abbrev limOne (a : ∀ n, A (n+1) →ₗ[ℤ] A n) := (∀ n, A n) ⧸ LinearMap.range (diff a)

variable {a : ∀ n, A (n+1) →ₗ[ℤ] A n} {b : ∀ n, B (n+1) →ₗ[ℤ] B n}
  {c : ∀ n, C (n+1) →ₗ[ℤ] C n}

def induced (f : ∀ n, A n →ₗ[ℤ] B n)
    (hf : ∀ n x, b n (f (n+1) x) = f n (a n x)) : limit a →ₗ[ℤ] limit b where
  toFun x := ⟨fun n => f n (x.val n), fun n => (hf n _).trans (congrArg (f n) (x.property n))⟩
  map_add' _ _ := Subtype.ext (funext fun n => map_add (f n) _ _)
  map_smul' _ _ := Subtype.ext (funext fun n => map_smul (f n) _ _)

private theorem liftLimit (f : ∀ n, A n →ₗ[ℤ] B n)
    (hf : ∀ n x, b n (f (n+1) x) = f n (a n x)) (y : limit b)
    (init : ∃ x, f 0 x = y.val 0)
    (step : ∀ n x, f n x = y.val n → ∃ z, a n z = x ∧ f (n+1) z = y.val (n+1)) :
    ∃ x, induced f hf x = y := by
  classical
  let X (n : ℕ) := {x // f n x = y.val n}
  have next (n) (x : X n) : ∃ z : X (n+1), a n z.val = x.val := by
    obtain ⟨z, hz, hz'⟩ := step n x.val x.property
    exact ⟨⟨z, hz'⟩, hz⟩
  let x : ∀ n, X n := Nat.rec ⟨init.choose, init.choose_spec⟩ (fun n w => (next n w).choose)
  exact ⟨⟨fun n => (x n).val, fun n => (next n (x n)).choose_spec⟩,
    Subtype.ext (funext fun n => (x n).property)⟩

theorem proposition10_2 (f : ∀ n, A n →ₗ[ℤ] B n) (g : ∀ n, B n →ₗ[ℤ] C n)
    (hf : ∀ n x, b n (f (n+1) x) = f n (a n x))
    (hg : ∀ n x, c n (g (n+1) x) = g n (b n x))
    (hi : ∀ n, Injective (f n)) (he : ∀ n, Exact (f n) (g n))
    (hs : ∀ n, Surjective (g n)) :
    Injective (induced f hf) ∧ Exact (induced f hf) (induced g hg) ∧
    ((∀ n, Surjective (a n)) → Surjective (induced g hg)) := by
  refine ⟨fun x y h => Subtype.ext (funext fun n => hi n (congrArg (fun z : limit b => z.val n) h)),
    fun y => ⟨fun h => ?_, ?_⟩, fun ha z => liftLimit g hg z (hs _ _) ?_⟩
  · have hy (n) : ∃ x, f n x = y.val n :=
      (he n _).mp (congrArg (fun z : limit c => z.val n) h)
    choose x hx using hy
    refine ⟨⟨x, fun n => hi n ?_⟩, Subtype.ext (funext hx)⟩
    rw [← hf, hx, hx, y.property n]
  · rintro ⟨x, rfl⟩
    exact Subtype.ext (funext fun n => (he n _).mpr ⟨x.val n, rfl⟩)
  · intro n y hy
    obtain ⟨w, hw⟩ := hs (n+1) (z.val (n+1))
    obtain ⟨x, hx⟩ := (he n (y - b n w)).mp (by rw [map_sub, hy, ← hg, hw, z.property n, sub_self])
    obtain ⟨v, rfl⟩ := ha n x
    exact ⟨f (n+1) v + w, by rw [map_add, hf, hx, sub_add_cancel],
      by rw [map_add, (he (n+1) _).mpr ⟨v, rfl⟩, zero_add, hw]⟩


noncomputable section
variable {G H K : Type u} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K]

structure Chain (G : Type u) [AddCommGroup G] where
  N : ℕ → Submodule ℤ G
  down : Antitone N

namespace Chain
variable (F : Chain G) (D : Chain H)

def transition (n : ℕ) : (G ⧸ F.N (n+1)) →ₗ[ℤ] (G ⧸ F.N n) :=
  Submodule.factor (F.down (Nat.le_succ n))

abbrev Hat := ↥(limit (A := fun n => G ⧸ F.N n) F.transition)

def eta : G →ₗ[ℤ] F.Hat where
  toFun x := ⟨fun n => (F.N n).mkQ x, fun _ => rfl⟩
  map_add' _ _ := Subtype.ext (funext fun n => map_add (F.N n).mkQ _ _)
  map_smul' _ _ := Subtype.ext (funext fun n => map_smul (F.N n).mkQ _ _)

def ev (n : ℕ) : F.Hat →ₗ[ℤ] (G ⧸ F.N n) :=
  (LinearMap.proj n).comp (limit (A := fun n => G ⧸ F.N n) F.transition).subtype

def pull (f : H →ₗ[ℤ] G) : Chain H :=
  ⟨fun n => (F.N n).comap f, fun _ _ h => Submodule.comap_mono (F.down h)⟩

def push (g : G →ₗ[ℤ] K) : Chain K :=
  ⟨fun n => (F.N n).map g, fun _ _ h => Submodule.map_mono (F.down h)⟩

variable {F D}
def level (f : G →ₗ[ℤ] H) (h : ∀ n, F.N n ≤ (D.N n).comap f) (n : ℕ) :=
  (F.N n).mapQ (D.N n) f (h n)

theorem comm (f : G →ₗ[ℤ] H) (h : ∀ n, F.N n ≤ (D.N n).comap f) (n) (x) :
    D.transition n (level f h (n+1) x) = level f h n (F.transition n x) := by
  obtain ⟨x, rfl⟩ := (F.N _).mkQ_surjective x
  rfl

def extend (f : G →ₗ[ℤ] H) (h : ∀ n, F.N n ≤ (D.N n).comap f) :=
  induced (A := fun n => G ⧸ F.N n) (B := fun n => H ⧸ D.N n) (a := F.transition) (b := D.transition) (level f h) (comm f h)

variable (F)
theorem corollary10_3 (f : H →ₗ[ℤ] G) (g : G →ₗ[ℤ] K)
    (_hi : Injective f) (he : Exact f g) (hs : Surjective g) :
    let i := extend (F := F.pull f) (D := F) f (fun _ => le_rfl)
    let p := extend (F := F) (D := F.push g) g (fun n => Submodule.le_comap_map g (F.N n))
    Injective i ∧ Exact i p ∧ Surjective p := by
  have h := proposition10_2 (A := fun n => H ⧸ (F.pull f).N n) (B := fun n => G ⧸ F.N n)
    (C := fun n => K ⧸ (F.push g).N n) (a := (F.pull f).transition) (b := F.transition)
    (c := (F.push g).transition) _ _ (comm (F := F.pull f) (D := F) f (fun _ => le_rfl))
    (comm (F := F) (D := F.push g) g (fun n => Submodule.le_comap_map g (F.N n)))
  suffices hi : ∀ n, Injective (level (F := F.pull f) (D := F) f (fun _ => le_rfl) n) by
    have s : ∀ n, Surjective (level (F := F) (D := F.push g) g
        (fun n => Submodule.le_comap_map g (F.N n)) n) := by
      intro n x
      obtain ⟨y, rfl⟩ := ((F.push g).N n).mkQ_surjective x
      obtain ⟨z, rfl⟩ := hs y
      exact ⟨(F.N n).mkQ z, rfl⟩
    refine (fun r => ⟨r.1, r.2.1, r.2.2 (fun n => Submodule.factor_surjective ((F.pull f).down (Nat.le_succ n)))⟩)
      (h hi ?_ s)
    intro n x
    obtain ⟨x, rfl⟩ := (F.N n).mkQ_surjective x
    constructor
    · intro hx
      obtain ⟨y, hy, e⟩ := (Submodule.Quotient.mk_eq_zero ((F.N n).map g)).mp hx
      obtain ⟨z, hz⟩ := (he (x-y)).mp (by rw [map_sub, e, sub_self])
      refine ⟨((F.pull f).N n).mkQ z, (Submodule.Quotient.eq (F.N n)).mpr ?_⟩
      change f z - x ∈ F.N n
      rw [hz, sub_right_comm, sub_self, zero_sub]
      exact (F.N n).neg_mem hy
    · rintro ⟨z, hz⟩
      obtain ⟨z, rfl⟩ := ((F.pull f).N n).mkQ_surjective z
      rw [← hz]
      exact (Submodule.Quotient.mk_eq_zero _).mpr
        (show g (f z) ∈ (F.push g).N n by rw [(he _).mpr ⟨z, rfl⟩]; exact zero_mem _)
  intro n x y e
  obtain ⟨x, rfl⟩ := ((F.pull f).N n).mkQ_surjective x
  obtain ⟨y, rfl⟩ := ((F.pull f).N n).mkQ_surjective y
  apply (Submodule.Quotient.eq _).mpr
  change f (x-y) ∈ F.N n
  rw [map_sub]
  exact (Submodule.Quotient.eq _).mp e

theorem factor_ev {n m : ℕ} (h : n ≤ m) (x : F.Hat) :
    Submodule.factor (F.down h) (F.ev m x) = F.ev n x := by
  induction h with
  | refl =>
    obtain ⟨z, hz⟩ := (F.N n).mkQ_surjective (F.ev n x)
    rw [← hz]
    rfl
  | @step m h ih =>
    rw [← Submodule.factor_comp_apply (F.down (Nat.le_succ m)) (F.down h)]
    exact (congrArg (Submodule.factor (F.down h)) (x.property m)).trans ih

def completed : Chain F.Hat where
  N n := (F.ev n).ker
  down := by
    intro i j h x hx
    rw [LinearMap.mem_ker, ← F.factor_ev h, LinearMap.mem_ker.mp hx, map_zero]

theorem corollary10_4 (n : ℕ) :
    let i := extend (F := F.pull (F.N n).subtype) (D := F) (F.N n).subtype (fun _ => le_rfl)
    Injective i ∧ i.range = F.completed.N n ∧
      Nonempty ((F.Hat ⧸ F.completed.N n) ≃ₗ[ℤ] (G ⧸ F.N n)) := by
  let g := (F.N n).mkQ
  have he : Exact (F.N n).subtype g := fun x => by
    change Submodule.Quotient.mk x = (0 : G ⧸ F.N n) ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩, by rintro ⟨x,rfl⟩; exact x.property⟩
  obtain ⟨hi, hp, _⟩ := F.corollary10_3 _ g (F.N n).subtype_injective he (F.N n).mkQ_surjective
  refine ⟨hi, ?_, ⟨(F.ev n).quotKerEquivOfSurjective (by
    intro y
    obtain ⟨x, rfl⟩ := (F.N n).mkQ_surjective y
    exact ⟨F.eta x, rfl⟩)⟩⟩
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    change level (F := F.pull (F.N n).subtype) (D := F) (F.N n).subtype
      (fun _ => le_rfl) n (y.val n) = 0
    obtain ⟨w, hw⟩ := ((F.pull (F.N n).subtype).N n).mkQ_surjective (y.val n)
    rw [← hw]
    exact (Submodule.Quotient.mk_eq_zero _).mpr w.property
  · intro hx
    apply (hp x).mp
    apply Subtype.ext
    funext m
    change level (F := F) (D := F.push g) g (fun k => Submodule.le_comap_map g (F.N k))
      m (F.ev m x) = 0
    obtain ⟨y, hy⟩ := (F.N (max n m)).mkQ_surjective (F.ev (max n m) x)
    have hn := F.factor_ev (le_max_left n m) x
    have hm := F.factor_ev (le_max_right n m) x
    rw [← hy, Submodule.factor_mk, show F.ev n x = 0 from hx] at hn
    rw [← hy, Submodule.factor_mk] at hm
    rw [← hm]
    change ((F.push g).N m).mkQ (g y) = 0
    rw [show g y = 0 from hn, map_zero]

theorem proposition10_5 : Bijective F.completed.eta := by
  constructor
  · intro x y h
    apply Subtype.ext
    funext n
    have e := (Submodule.Quotient.eq (F.completed.N n)).mp
      (congrArg (fun z : F.completed.Hat => z.val n) h)
    change F.ev n (x-y) = 0 at e
    rwa [map_sub, sub_eq_zero] at e
  · intro y
    choose x hx using fun n => (F.completed.N n).mkQ_surjective (y.val n)
    have step (n) : F.ev n (x (n+1)) = F.ev n (x n) := by
      have e := y.property n
      rw [← hx, ← hx] at e
      have h := (Submodule.Quotient.eq (F.completed.N n) (x := x (n+1)) (y := x n)).mp e
      change F.ev n (x (n+1) - x n) = 0 at h
      rwa [map_sub, sub_eq_zero] at h
    let z : F.Hat := ⟨fun n => F.ev n (x n), fun n => ((x (n+1)).property n).trans (step n)⟩
    refine ⟨z, Subtype.ext (funext fun n => Eq.trans ?_ (hx n))⟩
    apply (Submodule.Quotient.eq _).mpr
    change F.ev n (z - x n) = 0
    rw [map_sub, sub_eq_zero]
    rfl

/-- Injectivity and surjectivity on homogeneous classes, expressed on representatives. -/
theorem lemma10_23 (D : Chain H) (hF : F.N 0 = ⊤) (hD : D.N 0 = ⊤)
    (f : G →ₗ[ℤ] H) (h : ∀ n, F.N n ≤ (D.N n).comap f) :
    ((∀ n x, x ∈ F.N n → f x ∈ D.N (n+1) → x ∈ F.N (n+1)) → Injective (extend f h)) ∧
    ((∀ n y, y ∈ D.N n → ∃ x ∈ F.N n, y - f x ∈ D.N (n+1)) → Surjective (extend f h)) := by
  constructor
  · intro hi
    have aux (n) (x) (hx : f x ∈ D.N n) : x ∈ F.N n := by
      induction n with
      | zero => rw [hF]; exact Submodule.mem_top
      | succ n ih => exact hi n x (ih (D.down (Nat.le_succ n) hx)) hx
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    funext n
    have e : level f h n (x.val n) = 0 := congrArg (fun z : D.Hat => z.val n) hx
    change x.val n = 0
    obtain ⟨w, hw⟩ := (F.N n).mkQ_surjective (x.val n)
    rw [← hw] at e ⊢
    exact (Submodule.Quotient.mk_eq_zero _).mpr (aux n w ((Submodule.Quotient.mk_eq_zero _).mp e))
  · intro hs y
    apply liftLimit (a := F.transition) (b := D.transition) (A := fun n => G ⧸ F.N n)
      (B := fun n => H ⧸ D.N n) (level f h) (comm f h) y
    · obtain ⟨w, hw⟩ := (D.N 0).mkQ_surjective (y.val 0)
      exact ⟨0, by rw [map_zero, ← hw]; symm; apply (Submodule.Quotient.mk_eq_zero _).mpr
                   rw [hD]; exact Submodule.mem_top⟩
    · intro n x hx
      obtain ⟨w, rfl⟩ := (F.N n).mkQ_surjective x
      obtain ⟨z, hz⟩ := (D.N (n+1)).mkQ_surjective (y.val (n+1))
      have e := y.property n
      rw [← hz, ← hx] at e
      obtain ⟨u, hu, hu'⟩ := hs n (z - f w) ((Submodule.Quotient.eq _).mp e)
      refine ⟨(F.N (n+1)).mkQ (w+u), (Submodule.Quotient.eq _).mpr ?_, ?_⟩
      · simpa using (show w + u - w ∈ F.N n by simpa using hu)
      · rw [← hz]
        symm
        apply (Submodule.Quotient.eq _).mpr
        change z - f (w+u) ∈ D.N (n+1)
        rw [map_add, ← sub_sub]
        exact hu'

section Adic
variable (p : ℤ)

/-- The `p`-adic filtration `G ⊇ pG ⊇ p²G ⊇ ⋯`. -/
def padic (G : Type u) [AddCommGroup G] : Chain G where
  N n := LinearMap.range ((p ^ n) • LinearMap.id : G →ₗ[ℤ] G)
  down m n h := by
    rintro _ ⟨x, rfl⟩
    refine ⟨p ^ (n - m) • x, ?_⟩
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, ← pow_add,
      Nat.add_sub_cancel' h]

variable {p}

theorem mem_padic {n : ℕ} {x : G} : x ∈ (padic p G).N n ↔ ∃ y, p ^ n • y = x :=
  LinearMap.mem_range

variable (p)

theorem padic_le_comap (f : G →ₗ[ℤ] H) (n : ℕ) : (padic p G).N n ≤ ((padic p H).N n).comap f := by
  rintro _ ⟨y, rfl⟩
  exact ⟨f y, (f.map_smul _ y).symm⟩

/-- `p`-adic completion of a homomorphism. -/
def hatMap (f : G →ₗ[ℤ] H) : (padic p G).Hat →ₗ[ℤ] (padic p H).Hat :=
  extend f (padic_le_comap p f)

theorem hatMap_eta (f : G →ₗ[ℤ] H) (x : G) :
    hatMap p f ((padic p G).eta x) = (padic p H).eta (f x) :=
  rfl

end Adic

/-- A filtration reaching zero has completion the group itself. -/
theorem eta_bijective_of_eq_bot {m : ℕ} (h : F.N m = ⊥) : Bijective F.eta := by
  have hbot {n : ℕ} (hn : m ≤ n) : F.N n = ⊥ := eq_bot_iff.mpr (h ▸ F.down hn)
  constructor
  · intro x y e
    have e := (Submodule.Quotient.eq _).mp (congrArg (fun z : F.Hat => z.val m) e)
    rwa [h, Submodule.mem_bot, sub_eq_zero] at e
  · intro y
    obtain ⟨x, hx⟩ := (F.N m).mkQ_surjective (F.ev m y)
    refine ⟨x, Subtype.ext (funext fun n => ?_)⟩
    change (F.N n).mkQ x = F.ev n y
    rcases le_total n m with hn | hn
    · rw [← F.factor_ev hn y, ← hx]
      rfl
    · obtain ⟨z, hz⟩ := (F.N n).mkQ_surjective (F.ev n y)
      rw [← hz]
      have e : (F.N m).mkQ z = (F.N m).mkQ x := by
        rw [hx, ← F.factor_ev hn y, ← hz, Submodule.factor_mk]
      have e := (Submodule.Quotient.eq _).mp e
      rw [h, Submodule.mem_bot] at e
      apply (Submodule.Quotient.eq _).mpr
      rw [hbot hn, Submodule.mem_bot, ← neg_sub, e, neg_zero]

end Chain
end
end AtiyahMacdonald.Completions
