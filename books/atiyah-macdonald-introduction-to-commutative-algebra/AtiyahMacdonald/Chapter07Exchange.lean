module

public import AtiyahMacdonald.Chapter04Modules
public import Mathlib.RingTheory.Lasker

public section

namespace AtiyahMacdonald.Chapter07

open Chapter04.Exercises
open scoped Classical

section
variable {L : Type*} [Lattice L] [OrderTop L] [IsModularLattice L]
  {N C a b K : L} {s t : Finset L}

/-- C records the intersection of the components already matched. -/
structure IrredundantMeet (C N : L) (s : Finset L) : Prop where
  meet : C ⊓ s.inf id = N
  irred : ∀ a ∈ s, InfIrred a
  essential : ∀ a ∈ s, ¬ C ⊓ (s.erase a).inf id ≤ N

omit [OrderTop L] in
/-- Inside K the intersection with an irreducible component is irreducible.
This is the modular interval isomorphism written out for a binary meet. -/
private lemma splitMeet (ha : InfIrred a) (e : K ⊓ a = N)
    {x y : L} (hx : x ≤ K) (hy : y ≤ K) (hn : N ≤ x) (h : x ⊓ y ≤ N) :
    x ≤ N ∨ y ≤ N := by
  have hxa : (x ⊔ a) ⊓ K = x := by
    rw [sup_inf_assoc_of_le _ hx, inf_comm a, e, sup_eq_left.mpr hn]
  have hxy : (x ⊔ a) ⊓ y ≤ a := by
    rw [← hxa] at h
    rw [inf_assoc, inf_eq_right.mpr hy] at h
    exact h.trans (e.ge.trans inf_le_right)
  have eq : (x ⊔ a) ⊓ (y ⊔ a) = a := by
    rw [← inf_sup_assoc_of_le _ le_sup_right, sup_eq_right.mpr hxy]
  rw [← e]
  exact (ha.2 eq).imp (fun he ↦ le_inf hx (sup_eq_right.mp he))
    (fun he ↦ le_inf hy (sup_eq_right.mp he))

private lemma exchange (ha : InfIrred a) (e : K ⊓ a = N) (hk : ¬ K ≤ N)
    (h : K ⊓ t.inf id = N) : ∃ b ∈ t, K ⊓ b = N := by
  induction t using Finset.induction_on with
  | empty => simp at h; exact (hk h.le).elim
  | @insert b t hb ih =>
    rw [Finset.inf_insert, id_eq] at h
    have he : (K ⊓ b) ⊓ (K ⊓ t.inf id) = N := by rw [← h]; ac_rfl
    rcases splitMeet ha e inf_le_left inf_le_left (he.ge.trans inf_le_left) he.le with h1|h2
    · exact ⟨b, by simp, le_antisymm h1 (he.ge.trans inf_le_left)⟩
    · obtain ⟨c,hc,ec⟩ := ih (le_antisymm h2 (he.ge.trans inf_le_right))
      exact ⟨c, Finset.mem_insert_of_mem hc, ec⟩

private lemma replaceHead (hs : IrredundantMeet C N (insert a s)) (ha : a ∉ s)
    (hb : InfIrred b) (e : (C ⊓ s.inf id) ⊓ b = N) :
    IrredundantMeet (C ⊓ b) N s := by
  refine ⟨by rw [← e]; ac_rfl, fun i hi ↦ hs.irred i (Finset.mem_insert_of_mem hi), ?_⟩
  intro i hi bad
  let D := C ⊓ (s.erase i).inf id
  have hK : C ⊓ s.inf id ≤ D :=
    inf_le_inf_left _ (Finset.le_inf fun _ hi ↦ Finset.inf_le (Finset.mem_of_mem_erase hi))
  have hd : D ⊓ b = N := by
    refine le_antisymm ?_ (e.ge.trans (inf_le_inf_right _ hK))
    unfold D
    rwa [inf_right_comm]
  have hA := hs.meet
  rw [Finset.inf_insert, id_eq, ← inf_assoc, inf_right_comm] at hA
  have hle : (C ⊓ s.inf id) ⊓ (D ⊓ a) ≤ N :=
    (inf_le_inf_left _ inf_le_right).trans hA.le
  rcases splitMeet hb hd hK inf_le_left (hA.ge.trans inf_le_left) hle with h1|h2
  · exact hs.essential a (by simp) (by rwa [Finset.erase_insert ha])
  · apply hs.essential i (Finset.mem_insert_of_mem hi)
    rw [Finset.erase_insert_of_ne (show a ≠ i by rintro rfl; contradiction),
      Finset.inf_insert, id_eq, ← inf_assoc, inf_right_comm]
    exact h2

private theorem compareMeets {P : Type*} (f : L → P)
    (match_f : ∀ a b K : L, InfIrred a → InfIrred b → ¬ K ≤ N →
      K ⊓ a = N → K ⊓ b = N → f a = f b)
    (hs : IrredundantMeet C N s) (ht : IrredundantMeet C N t) :
    s.val.map f = t.val.map f := by
  induction s using Finset.induction_on generalizing C t with
  | empty =>
    have hc := hs.meet
    simp at hc
    have he : t = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦
      ht.essential i hi (inf_le_left.trans hc.le)
    rw [he]
  | @insert a s ha ih =>
    have hir := hs.irred a (by simp)
    have he := hs.meet
    rw [Finset.inf_insert,id_eq, ← inf_assoc, inf_right_comm] at he
    have hk := hs.essential a (by simp)
    rw [Finset.erase_insert ha] at hk
    have et : (C ⊓ s.inf id) ⊓ t.inf id = N := by
      rw [inf_right_comm,ht.meet,inf_eq_left.mpr (he.ge.trans (inf_le_left.trans inf_le_right))]
    obtain ⟨b,hb,eb⟩ := exchange hir he hk et
    have hb' := ht.irred b hb
    have tail := replaceHead hs ha hb' eb
    have ht' : IrredundantMeet C N (insert b (t.erase b)) := by
      rwa [Finset.insert_erase hb]
    have ee := ht'.meet
    rw [Finset.inf_insert,id_eq, ← inf_assoc, inf_right_comm] at ee
    have tail' := replaceHead ht' (Finset.notMem_erase _ _) hb' ee
    have eq := ih tail tail'
    conv_rhs => rw [← Finset.insert_erase hb]
    rw [Finset.insert_val_of_notMem ha, Finset.insert_val_of_notMem (Finset.notMem_erase _ _),
      Multiset.map_cons, Multiset.map_cons, eq, match_f a b _ hir hb' hk he eb]

end

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- Exercise 19 for modules. Multiset equality retains repeated radicals. -/
theorem exercise19modules [IsNoetherian A M] {N : Submodule A M}
    {s t : Finset (Submodule A M)} (hs : IrredundantMeet ⊤ N s)
    (ht : IrredundantMeet ⊤ N t) :
    s.card = t.card ∧ s.val.map moduleRad = t.val.map moduleRad := by
  suffices h : s.val.map moduleRad = t.val.map moduleRad from
    ⟨by simpa using congrArg Multiset.card h, h⟩
  apply compareMeets moduleRad _ hs ht
  intro a b K ha hb hk ea eb
  obtain ⟨x,hx,hxn⟩ := IsConcreteLE.not_le_iff_exists.mp hk
  have hxa : x ∉ a := fun h ↦ hxn (ea.le ⟨hx,h⟩)
  have hxb : x ∉ b := fun h ↦ hxn (eb.le ⟨hx,h⟩)
  have eq : a.colon {x} = b.colon {x} := by
    ext r
    rw [Submodule.mem_colon_singleton,Submodule.mem_colon_singleton]
    exact ⟨fun h ↦ (eb.ge (ea.le ⟨K.smul_mem r hx,h⟩)).2,
      fun h ↦ (ea.ge (eb.le ⟨K.smul_mem r hx,h⟩)).2⟩
  unfold moduleRad
  rw [← ha.isPrimary.radical_colon_singleton_of_notMem hxa,
    ← hb.isPrimary.radical_colon_singleton_of_notMem hxb, eq]

theorem exercise19 [IsNoetherianRing A] {I : Ideal A} {s t : Finset (Ideal A)}
    (hs : IrredundantMeet ⊤ I s) (ht : IrredundantMeet ⊤ I t) :
    s.card = t.card ∧ s.val.map Ideal.radical = t.val.map Ideal.radical := by
  have e : (moduleRad : Ideal A → Ideal A) = Ideal.radical := by
    funext J
    rw [moduleRad, Submodule.colon_univ]
  rw [← e]
  exact exercise19modules hs ht

end AtiyahMacdonald.Chapter07
