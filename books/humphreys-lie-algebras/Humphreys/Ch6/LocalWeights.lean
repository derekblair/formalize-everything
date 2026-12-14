import Humphreys.Ch6.HighestWeights

/-! # Exercise 20.2(a,b). Local finiteness and existence of weights

A finite-dimensional invariant space containing v exists precisely
when the cyclic space it contains is finite dimensional. -/
namespace HumphreysCh6
open LieAlgebra LieModule Module
variable {K L M : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]

theorem exercise_20_2a [LieModule.IsIrreducible K L M]
    (hne : ∃ χ : H → K, weightSpace M χ ≠ ⊥) :
    iSupIndep (weightSpace M (L := H) (R := K)) ∧
      ⨆ χ : H → K, weightSpace M χ = ⊤ := by
  let T := ⨆ χ : H → K, weightSpace M χ
  let N : LieSubmodule K L M :=
    { T.toSubmodule with lie_mem := fun {x y} hy => lemma_20_1b x hy }
  refine ⟨exercise_20_1 H, top_unique fun x _ => ?_⟩
  rcases IsSimpleOrder.eq_bot_or_eq_top N with h | h
  · obtain ⟨χ,hχ⟩ := hne
    exact False.elim (hχ (bot_unique fun y hy => show y = 0 from
      (show y ∈ (⊥ : LieSubmodule K L M) from h.le ((le_iSup (weightSpace M) χ) hy))))
  · change x ∈ N
    rw [h]; trivial

def LocalAction (s : Set H) (m : M) : Prop :=
  ∃ W : Submodule K M, m ∈ W ∧ FiniteDimensional K W ∧
    ∀ x ∈ s, ∀ y ∈ W, ⁅x,y⁆ ∈ W

omit [CharZero K] in
private theorem joint [Nontrivial M] (hf : ∀ x : H, ∀ m : M, LocalAction {x} m)
    (s : Finset H) :
    ∃ v : M, v ≠ 0 ∧ ∀ x ∈ s, ∃ a : K, ⁅x,v⁆ = a • v := by
  classical
  induction s using Finset.induction_on with
  | empty => obtain ⟨v,hv⟩ := exists_ne (0 : M); exact ⟨v,hv,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨v,hv,h⟩ := ih
    obtain ⟨W,hw,_,hs⟩ := hf x v
    choose a ha using h
    let T : Submodule K M :=
      { carrier := {m | m ∈ W ∧ ∀ y (hy : y ∈ s), ⁅y,m⁆ = a y hy • m}
        zero_mem' := by simp
        add_mem' := by
          rintro u z ⟨hu,h1⟩ ⟨hz,h2⟩
          exact ⟨W.add_mem hu hz, fun y hy => by rw [lie_add,h1 y hy,h2 y hy,smul_add]⟩
        smul_mem' := by
          rintro c u ⟨hu,h1⟩
          exact ⟨W.smul_mem _ hu, fun y hy => by rw [lie_smul,h1 y hy,smul_comm]⟩ }
    have : FiniteDimensional K T := FiniteDimensional.of_injective
      (Submodule.inclusion (show T ≤ W from fun _ hz => hz.1)) (Submodule.inclusion_injective _)
    have : Nontrivial T := nontrivial_of_ne (⟨v,hw,ha⟩ : T) 0
      (fun he => hv (congrArg Subtype.val he))
    let f : Module.End K T := (toEnd K H M x).restrict (by
      intro u hu
      refine ⟨hs x rfl u hu.1, fun y hy => ?_⟩
      change ⁅y,⁅x,u⁆⁆ = _ • ⁅x,u⁆
      rw [leibniz_lie, trivial_lie_zero H H, zero_lie, zero_add, hu.2 y hy, lie_smul])
    obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue f
    obtain ⟨u,hu,h0⟩ := hc.exists_hasEigenvector
    refine ⟨u.val, fun h => h0 (Subtype.ext h), fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ⟨c, congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hu)⟩
    · exact ⟨_,u.property.2 y hy⟩

theorem exercise_20_2b [LieModule.IsIrreducible K L M] :
    ((∃ χ : H → K, weightSpace M χ ≠ ⊥) ↔ ∀ m : M, LocalAction (Set.univ : Set H) m) ∧
    ((∀ m : M, LocalAction (Set.univ : Set H) m) ↔ ∀ x : H, ∀ m : M, LocalAction {x} m) := by
  classical
  have next₁ (h : ∃ χ : H → K, weightSpace M χ ≠ ⊥) (m : M) :
      LocalAction (Set.univ : Set H) m := by
    have hm : m ∈ ⨆ χ : H → K, weightSpace M χ := by rw [(exercise_20_2a h).2]; trivial
    refine LieSubmodule.iSup_induction _ (motive := fun y => LocalAction (Set.univ : Set H) y)
      hm ?_ ⟨⊥, zero_mem _, inferInstance, by simp⟩ ?_
    · intro χ y hy
      refine ⟨K ∙ y, Submodule.mem_span_singleton_self _, inferInstance, ?_⟩
      intro x _ z hz
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hz
      rw [lie_smul,(mem_weightSpace _ _).mp hy x]
      exact SMulMemClass.smul_mem _ (SMulMemClass.smul_mem _ (Submodule.mem_span_singleton_self _))
    · rintro y z ⟨U,hu,_,hs⟩ ⟨W,hw,_,ht⟩
      refine ⟨U ⊔ W, Submodule.mem_sup.mpr ⟨_,hu,_,hw,rfl⟩, inferInstance, ?_⟩
      intro x hx t ht'
      obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp ht'
      rw [lie_add]
      exact Submodule.mem_sup.mpr ⟨_,hs x hx _ hp,_,ht x hx _ hq,rfl⟩
  have next₂ (h : ∀ m : M, LocalAction (Set.univ : Set H) m) (x : H) (m : M) :
      LocalAction {x} m := by
    obtain ⟨W,hw,hd,hs⟩ := h m
    exact ⟨W,hw,hd,fun y _ => hs y trivial⟩
  have next₃ (h : ∀ x : H, ∀ m : M, LocalAction {x} m) :
      ∃ χ : H → K, weightSpace M χ ≠ ⊥ := by
    have := LieModule.nontrivial_of_isIrreducible K L M
    obtain ⟨s,hs⟩ := (show (⊤ : Submodule K H).FG from Module.Finite.fg_top)
    obtain ⟨v,hv,hv'⟩ := joint h s
    have he (x : H) : ∃ a : K, ⁅x,v⁆ = a • v := by
      have hx : x ∈ Submodule.span K (s : Set H) := by rw [hs]; trivial
      induction hx using Submodule.span_induction with
      | mem y hy => exact hv' y hy
      | zero => exact ⟨0,by simp⟩
      | add _ _ _ _ ha hb =>
        obtain ⟨a,ha⟩ := ha
        obtain ⟨b,hb⟩ := hb
        exact ⟨a+b,by rw [add_lie,ha,hb,add_smul]⟩
      | smul c _ _ ha =>
        obtain ⟨a,ha⟩ := ha
        exact ⟨c*a,by rw [smul_lie,ha,mul_smul]⟩
    choose χ hχ using he
    exact ⟨χ,fun hb => hv (show v ∈ (⊥ : LieSubmodule K H M) from
      hb.le ((mem_weightSpace _ _).mpr hχ))⟩
  exact ⟨⟨next₁, next₃ ∘ next₂⟩,⟨next₂, next₁ ∘ next₃⟩⟩
end HumphreysCh6
