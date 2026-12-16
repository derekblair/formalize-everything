module

public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Constructible

public section

namespace AtiyahMacdonald.Chapter07

open Set TopologicalSpace

variable {X : Type*} [TopologicalSpace X] {E F : Set X}

/-- The book allows every open set as a generator. -/
abbrev openBoolean (X : Type*) [TopologicalSpace X] :=
  BooleanSubalgebra.closure {U : Set X | IsOpen U}

/-- E contains a nonempty relatively open part of F. -/
def HasOpenPart (F E : Set X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ (F ∩ U).Nonempty ∧ F ∩ U ⊆ E

private lemma opensLattice : IsSublattice {U : Set X | IsOpen U} :=
  ⟨fun _ h _ k ↦ IsOpen.union h k, fun _ h _ k ↦ IsOpen.inter h k⟩

private lemma openDichotomy (hF : IsIrreducible F) (h : E ∈ openBoolean X) :
    HasOpenPart F E ∨ HasOpenPart F Eᶜ := by
  induction h using BooleanSubalgebra.closure_bot_sup_induction with
  | mem U hU =>
    by_cases hu : (F ∩ U).Nonempty
    · exact .inl ⟨U,hU,hu,inter_subset_right⟩
    · exact .inr ⟨univ,isOpen_univ,by simpa using hF.1,fun x hx hx' ↦ hu ⟨x,hx.1,hx'⟩⟩
  | bot => exact .inr ⟨univ,isOpen_univ,by simpa using hF.1,by simp⟩
  | compl U _ ih => simpa using ih.symm
  | sup U _ V _ ih ik =>
    change HasOpenPart F (U ∪ V) ∨ HasOpenPart F (U ∪ V)ᶜ
    rcases ih with ⟨W,hw,hn,hs⟩|⟨W,hw,hn,hs⟩
    · exact .inl ⟨W,hw,hn,hs.trans subset_union_left⟩
    rcases ik with ⟨T,ht,hm,hk⟩|⟨T,ht,hm,hk⟩
    · exact .inl ⟨T,ht,hm,hk.trans subset_union_right⟩
    exact .inr ⟨_,hw.inter ht,hF.2 _ _ hw ht hn hm,fun x hx h ↦
      h.elim (hs ⟨hx.1,hx.2.1⟩) (hk ⟨hx.1,hx.2.2⟩)⟩

private lemma partOfDense (hF : IsIrreducible F) (h : E ∈ openBoolean X)
    (hd : F ⊆ closure (E ∩ F)) : HasOpenPart F E := by
  rcases openDichotomy hF h with he|⟨U,hu,⟨x,hx,hxu⟩,hs⟩
  · exact he
  obtain ⟨y,hy,hye,hyf⟩ := mem_closure_iff.mp (hd hx) U hu hxu
  exact (hs ⟨hyf,hy⟩ hye).elim

/-- Exercise 20(i). The supremum is finite union and each second open
set contributes its closed complement. -/
theorem exercise20i (E : Set X) : E ∈ openBoolean X ↔
    ∃ t : Finset ({U : Set X | IsOpen U} × {V : Set X | IsOpen V}),
      E = t.sup fun p ↦ p.1.1 ∩ p.2.1ᶜ :=
  BooleanSubalgebra.mem_closure_iff_sup_sdiff opensLattice isOpen_empty isOpen_univ

theorem exercise20ii [IrreducibleSpace X] (h : E ∈ openBoolean X) :
    Dense E ↔ ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ U ⊆ E := by
  constructor
  · intro hd
    simpa [HasOpenPart] using partOfDense (IrreducibleSpace.isIrreducible_univ X) h
      (by simp [hd.closure_eq])
  · rintro ⟨U,hu,hn,hs⟩
    exact (hu.dense hn).mono hs

variable [NoetherianSpace X]

/-- Compatibility with the convention used by Chevalley's theorem. -/
theorem openBoolean_iff_constructible : E ∈ openBoolean X ↔ Topology.IsConstructible E := by
  unfold Topology.IsConstructible openBoolean
  constructor
  · apply BooleanSubalgebra.closure_mono _
    exact fun U h ↦ ⟨h,fun _ _ _ ↦ NoetherianSpace.isCompact _⟩
  · apply BooleanSubalgebra.closure_mono _
    exact fun _ h ↦ h.1

private theorem closedInduction (P : Set X → Prop) (empty : P ∅)
    (union : ∀ U V, P U → P V → P (U ∪ V))
    (step : ∀ F, IsClosed F → IsIrreducible F →
      (∀ G, IsClosed G → G ⊂ F → P G) → P F) : P univ := by
  suffices ∀ S : Closeds X, P (S : Set X) from this ⊤
  intro S
  apply wellFounded_lt.induction S; clear S
  intro S ih
  rcases eq_or_ne S ⊥ with rfl|hn
  · exact empty
  by_cases hp : IsPreirreducible (S : Set X)
  · exact step _ S.2 ⟨Closeds.coe_nonempty.mpr hn,hp⟩
      fun G hg h ↦ ih ⟨G,hg⟩ h
  simp only [isPreirreducible_iff_isClosed_union_isClosed,not_forall,not_or] at hp
  obtain ⟨U,V,hu,hv,hs,h1,h2⟩ := hp
  have e : (S : Set X) = (S : Set X) ∩ U ∪ (S : Set X) ∩ V := by
    rw [← inter_union_distrib_left,inter_eq_self_of_subset_left hs]
  rw [e]
  exact union _ _ (ih (S ⊓ ⟨U,hu⟩) (inf_lt_left.mpr h1))
    (ih (S ⊓ ⟨V,hv⟩) (inf_lt_left.mpr h2))

theorem exercise21 (E : Set X) : E ∈ openBoolean X ↔
    ∀ F, IsClosed F → IsIrreducible F → closure (E ∩ F) ≠ F ∨ HasOpenPart F E := by
  constructor
  · intro h F _ hf
    exact or_iff_not_imp_left.mpr fun he ↦ partOfDense hf h (not_ne_iff.mp he).ge
  intro h
  suffices E ∩ univ ∈ openBoolean X by simpa
  apply closedInduction (fun F ↦ E ∩ F ∈ openBoolean X)
  · simpa using (openBoolean X).bot_mem
  · intro U V hu hv
    rw [inter_union_distrib_left]
    exact (openBoolean X).sup_mem hu hv
  intro F hf hir ih
  rcases h F hf hir with hn|⟨U,hu,⟨x,hx,hxu⟩,hs⟩
  · have hl := closure_minimal (inter_subset_right (s := E) (t := F)) hf
    have eq : E ∩ closure (E ∩ F) = E ∩ F :=
      Subset.antisymm (inter_subset_inter_right _ hl)
        (subset_inter inter_subset_left subset_closure)
    rw [← eq]
    exact ih _ isClosed_closure (lt_of_le_of_ne hl hn)
  · have hm := ih (F ∩ Uᶜ) (hf.inter hu.isClosed_compl)
      ⟨inter_subset_left,fun hh ↦ (hh hx).2 hxu⟩
    have hc : F ∈ openBoolean X := by
      simpa using (openBoolean X).compl_mem (BooleanSubalgebra.subset_closure
        (show Fᶜ ∈ {V : Set X | IsOpen V} from hf.isOpen_compl))
    have eq : E ∩ F = (E ∩ (F ∩ Uᶜ)) ∪ (F ∩ U) := by grind
    rw [eq]
    exact (openBoolean X).sup_mem hm ((openBoolean X).inf_mem hc
      (BooleanSubalgebra.subset_closure hu))

theorem exercise22 (E : Set X) : IsOpen E ↔
    ∀ F, IsClosed F → IsIrreducible F → E ∩ F = ∅ ∨ HasOpenPart F E := by
  constructor
  · intro h F _ _
    rw [inter_comm]
    exact or_iff_not_imp_left.mpr fun hn ↦ ⟨E,h,nonempty_iff_ne_empty.mpr hn,inter_subset_right⟩
  intro h
  suffices IsClosed (Eᶜ ∩ univ) by simpa using this
  apply closedInduction (fun F ↦ IsClosed (Eᶜ ∩ F))
  · simp
  · intro U V hu hv
    rw [inter_union_distrib_left]
    exact hu.union hv
  intro F hf hir ih
  rcases h F hf hir with he|⟨U,hu,⟨x,hx,hxu⟩,hs⟩
  · have hs : F ⊆ Eᶜ := fun x hx hee ↦ Set.notMem_empty x (he ▸ (show x ∈ E ∩ F from ⟨hee,hx⟩))
    rwa [inter_eq_self_of_subset_right hs]
  · have hm := ih (F ∩ Uᶜ) (hf.inter hu.isClosed_compl)
      ⟨inter_subset_left,fun hh ↦ (hh hx).2 hxu⟩
    rwa [show Eᶜ ∩ F = Eᶜ ∩ (F ∩ Uᶜ) by grind]

end AtiyahMacdonald.Chapter07
