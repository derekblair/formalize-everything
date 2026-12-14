import Humphreys.Ch6.VermaFlag

/-! # Exercise 20.11. The tensor product has a Verma filtration

The chain is recorded from bottom to top. For N < N' we realize
N'/N as the image of N' in the quotient of the ambient module by N.
The labels are actual weight vectors with their weights, so the basis
assertion counts repeated weights with their full multiplicities. -/
namespace HumphreysCh6
open LieAlgebra LieModule Module TauCeti LieSubmodule
open scoped TensorProduct
variable {K L V : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  (b : (IsKilling.rootSystem H).Base) (lam : Dual K H)
  [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
local notation "T" => (VermaModule b lam) ⊗[K] V
local notation "g₀" => vermaGenerator b lam
local notation "π₀" => LieSubmodule.Quotient.mk'

inductive VermaFlag : LieSubmodule K L (T) → List (V × Dual K H) → Prop
  | finish : VermaFlag ⊤ []
  | step {N N' : LieSubmodule K L (T)} {v : V} {χ : Dual K H} {l : List (V × Dual K H)}
      (hlt : N < N') (hw : v ∈ space V χ)
      (iso : Nonempty (VermaModule b (lam + χ) ≃ₗ⁅K,L⁆ N'.map (π₀ N)))
      (rest : VermaFlag N' l) : VermaFlag N ((v,χ) :: l)

variable {b lam} {N : LieSubmodule K L ((VermaModule b lam) ⊗[K] V)}

private theorem end_stage (st : Stage b lam (⊤ : Submodule K V) N) : N = ⊤ := by
  apply top_unique
  intro t ht
  clear ht
  induction t using TensorProduct.inductionOn with
  | add _ _ h1 h2 => exact N.add_mem h1 h2
  | tmul z v =>
    have hz : z ∈ lieSpan K L {g₀} := by rw [lieSpan_vermaGenerator_eq_top]; trivial
    induction hz using LieSubmodule.lieSpan_induction generalizing v with
    | mem y hy => obtain rfl := Set.mem_singleton_iff.mp hy; exact st.topLine v trivial
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [TensorProduct.add_tmul]; exact N.add_mem (h1 v) (h2 v)
    | smul a _ _ h => rw [← TensorProduct.smul_tmul']; exact N.smul_mem a (h v)
    | lie x z _ h =>
      have he := N.lie_mem (x := x) (h v)
      rw [TensorProduct.LieModule.lie_tmul_right] at he
      exact (N.add_mem_iff_left (h ⁅x,v⁆)).mp he

private theorem next_factor {ν : Dual K H} (φ : VermaModule b ν →ₗ⁅K,L⁆ ((T) ⧸ N))
    (hi : Function.Injective φ) :
    N < φ.range.comap (π₀ N) ∧
    Nonempty (VermaModule b ν ≃ₗ⁅K,L⁆ (φ.range.comap (π₀ N)).map (π₀ N)) := by
  have he : (φ.range.comap (π₀ N)).map (π₀ N) = φ.range := by
    ext x
    rw [LieSubmodule.mem_map]
    constructor
    · rintro ⟨y,hy,rfl⟩; exact hy
    · intro hx
      obtain ⟨y,rfl⟩ := LieSubmodule.Quotient.surjective_mk' N x
      exact ⟨y,hx,rfl⟩
  constructor
  · refine lt_of_le_not_ge (fun y hy => ?_) ?_
    · rw [mem_comap,(LieSubmodule.Quotient.mk_eq_zero N).mpr hy]; exact zero_mem _
    · intro hle
      obtain ⟨t,ht⟩ := LieSubmodule.Quotient.surjective_mk' N (φ (vermaGenerator b ν))
      have ht' : t ∈ φ.range.comap (π₀ N) := ⟨_,ht.symm⟩
      exact (isHighestWeightVector_vermaGenerator b ν).ne_zero
        (hi (ht.symm.trans (((LieSubmodule.Quotient.mk_eq_zero N).mpr (hle ht')).trans
          (map_zero φ).symm)))
  · rw [he]
    let f := LieModuleHom.codRestrict φ.range φ (fun z => ⟨z,rfl⟩)
    refine ⟨TauCeti.LieModuleEquiv.ofBijective f ⟨fun _ _ e => hi (congrArg Subtype.val e),?_⟩⟩
    rintro ⟨x,z,hz⟩
    exact ⟨z,Subtype.ext hz⟩

variable [FiniteDimensional K V]

private theorem build_flag {W : Submodule K V} (st : Stage b lam W N) :
    ∃ l : List (V × Dual K H), VermaFlag b lam N l ∧
      finrank K W + l.length = finrank K V ∧
      ∀ U : Submodule K V, W ≤ U → (∀ p ∈ l, p.1 ∈ U) → U = ⊤ := by
  generalize he : finrank K V - finrank K W = d
  induction d using Nat.strong_induction_on generalizing W N with
  | ind d ih =>
    by_cases hw : W = ⊤
    · subst W
      refine ⟨[],?_,by simp,fun _ h _ => top_unique h⟩
      rw [end_stage st]
      exact .finish
    obtain ⟨v,χ,hv,hχ,hp⟩ := next_weight b W hw
    obtain ⟨φ,hi,hst⟩ := st.step hv hχ hp
    obtain ⟨hlt,hiso⟩ := next_factor φ hi
    have hdim := Submodule.finrank_sup_span_singleton hv
    have hlt' := Submodule.finrank_lt hw
    obtain ⟨l,hflag,hsize,hspan⟩ := ih (finrank K V - finrank K (W ⊔ K ∙ v : Submodule K V))
      (by omega) hst rfl
    refine ⟨(v,χ)::l,.step hlt hχ hiso hflag,by simp only [List.length_cons]; omega,?_⟩
    intro U hu h
    exact hspan U (sup_le hu (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (h _ List.mem_cons_self))))
      (fun p hp => h p (List.mem_cons_of_mem _ hp))

variable (b lam V)
theorem exercise_20_11 :
    ∃ l : List (V × Dual K H), VermaFlag b lam ⊥ l ∧ l.length = finrank K V ∧
      LinearIndependent K (fun i : Fin l.length => (l.get i).1) ∧
      Submodule.span K (Set.range fun i : Fin l.length => (l.get i).1) = ⊤ := by
  have st : Stage b lam (⊥ : Submodule K V) ⊥ := by
    constructor
    · intro v hv
      rw [Submodule.mem_bot] at hv; simp [hv]
    · intro ν l _ t ht
      rw [LieSubmodule.mem_bot] at ht; simp [ht]
  obtain ⟨l,hflag,hsize,hspan⟩ := build_flag st
  simp only [finrank_bot,zero_add] at hsize
  have hs := hspan (Submodule.span K (Set.range fun i : Fin l.length => (l.get i).1))
    bot_le (by
      intro p hp
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
      exact Submodule.subset_span (Set.mem_range_self i))
  exact ⟨l,hflag,hsize,linearIndependent_of_top_le_span_of_card_eq_finrank hs.ge
    (by simpa using hsize),hs⟩

end HumphreysCh6
