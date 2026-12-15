module
public import Mathlib.RingTheory.GradedAlgebra.Noetherian
public import Mathlib.RingTheory.FiniteType
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
@[expose] public section
namespace AtiyahMacdonald.Completions

open DirectSum in
theorem proposition10_7 {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (D : ℕ → σ) [GradedRing D] :
    IsNoetherianRing A ↔ IsNoetherianRing (D 0) ∧ Algebra.FiniteType (D 0) A := by
  classical
  constructor
  · intro h
    let U := {x : A | ∃ n : ℕ, 0 < n ∧ x ∈ D n}
    obtain ⟨s, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := A) U).mp
      (IsNoetherian.noetherian _)
    let B := Algebra.adjoin (D 0) (s : Set A)
    have aux (n : ℕ) (x : A) (hx : x ∈ D n) : x ∈ B := by
      induction n using Nat.strong_induction_on generalizing x with
      | ind n ih =>
        by_cases hn : n = 0
        · subst n
          exact B.algebraMap_mem ⟨x,hx⟩
        have hx' : x ∈ Submodule.span A (s : Set A) := by
          rw [← he]
          exact Submodule.subset_span ⟨n, Nat.pos_of_ne_zero hn, hx⟩
        obtain ⟨f, _, hf⟩ := Submodule.mem_span_finset.mp hx'
        rw [← decompose_of_mem_same D hx, ← hf, decompose_sum, DirectSum.sum_apply,
          AddSubmonoidClass.coe_finsetSum]
        apply B.sum_mem
        intro y hy
        obtain ⟨i, hi, hiy⟩ := hs hy
        rw [smul_eq_mul]
        by_cases e : i ≤ n
        · rw [coe_decompose_mul_of_right_mem_of_le D hiy e]
          exact B.mul_mem (ih (n-i) (by omega) _ (decompose D (f y) (n-i)).property)
            (Algebra.subset_adjoin hy)
        · rw [coe_decompose_mul_of_right_mem_of_not_le D hiy e]
          exact B.zero_mem
    refine ⟨inferInstance, ⟨s, top_unique ?_⟩⟩
    intro x _
    rw [← sum_support_decompose D x]
    exact B.sum_mem fun n _ => aux n _ (decompose D x n).property
  · rintro ⟨h, hf⟩
    exact Algebra.FiniteType.isNoetherianRing (D 0) A

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {I : Ideal R}

/-- Finite homogeneous generators, written before passage to successive quotients.
Each T i is the finite span of lifts in degree i. -/
def GradedFinite (F : I.Filtration M) : Prop :=
  ∃ (k : ℕ) (T : Fin (k+1) → Submodule R M),
    (∀ i, (T i).FG ∧ T i ≤ F.N i) ∧
    ∀ n, F.N n ≤ (⨆ i, ⨆ (_ : i.val ≤ n), I ^ (n-i.val) • T i) ⊔ F.N (n+1)

theorem proposition10_22_iii [IsNoetherianRing R] [Module.Finite R M]
    (F : I.Filtration M) (_start : F.N 0 = ⊤) (h : F.Stable) : GradedFinite F := by
  obtain ⟨k, hk⟩ := h.exists_pow_smul_eq_of_ge
  refine ⟨k, fun i => F.N i, fun i => ⟨IsNoetherian.noetherian _, le_rfl⟩, fun n => ?_⟩
  apply le_sup_of_le_left
  by_cases e : k ≤ n
  · exact le_iSup_of_le (⟨k, by omega⟩ : Fin (k+1)) (le_iSup_of_le e (hk n e).le)
  · apply le_iSup_of_le (⟨n, by omega⟩ : Fin (k+1))
    apply le_iSup_of_le (le_refl n)
    simp

open AdicCompletion in
private theorem finitePrecomplete [IsAdicComplete I R] [Module.Finite R M] :
    IsPrecomplete I M := by
  apply of_surjective_iff.mp
  intro y
  obtain ⟨t, rfl⟩ := ofTensorProduct_surjective_of_finite I M y
  induction t using TensorProduct.inductionOn with
  | tmul a x =>
    obtain ⟨r, rfl⟩ := of_surjective I R a
    refine ⟨r • x, ?_⟩
    rw [map_smul, ofTensorProduct_tmul]
    exact (IsScalarTower.algebraMap_smul (AdicCompletion I R) r (of I M x)).symm
  | add a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    exact ⟨x+y, by rw [map_add, map_add, hx, hy]⟩

/-- Successive corrections lie in increasingly high powers of I on a single finite module. -/
private theorem liftGenerators [IsAdicComplete I R] (F : I.Filtration M)
    (sep : ⨅ n, F.N n = ⊥) (h : GradedFinite F) : (F.N 0).FG := by
  obtain ⟨k, T, ht, gen⟩ := h
  let L := ⨆ i, T i
  have fg : L.FG := Submodule.fg_iSup _ fun i => (ht i).1
  have le : L ≤ F.N 0 := iSup_le fun i => (ht i).2.trans (F.antitone (Nat.zero_le _))
  have approx (n : ℕ) : F.N n ≤ I ^ (n-k) • L ⊔ F.N (n+1) :=
    (gen n).trans (sup_le_sup (iSup_le fun i => iSup_le fun _ =>
      Submodule.smul_mono (Ideal.pow_le_pow_right (Nat.sub_le_sub_left (Nat.le_of_lt_succ i.isLt) n))
        (le_iSup T i)) le_rfl)
  have correct (n) (y : M) (hy : y ∈ F.N n) :
      ∃ z : L, z ∈ (I ^ (n-k) • ⊤ : Submodule R L) ∧ y - z.val ∈ F.N (n+1) := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (approx n hy)
    have ha' : a ∈ (I ^ (n-k) • ⊤ : Submodule R L).map L.subtype := by
      rwa [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
    obtain ⟨z, hz, rfl⟩ := ha'
    exact ⟨z, hz, by simpa using hb⟩
  suffices F.N 0 ≤ L by rwa [le_antisymm this le]
  intro x hx
  let X (n : ℕ) := {z : L // x - z.val ∈ F.N n}
  let a : ∀ n, X n := Nat.rec ⟨0, by simpa using hx⟩ fun n z =>
    ⟨z.val + (correct n _ z.property).choose, by
      rw [Submodule.coe_add, ← sub_sub]
      exact (correct n _ z.property).choose_spec.2⟩
  have step (n) : (a n).val - (a (n+1)).val ∈ (I ^ (n-k) • ⊤ : Submodule R L) := by
    change (a n).val - ((a n).val + (correct n _ (a n).property).choose) ∈ _
    rw [sub_add_cancel_left]
    exact Submodule.neg_mem _ (correct n _ (a n).property).choose_spec.1
  let b (n) := (a (n+k)).val
  have cauchy {m n : ℕ} (hmn : m ≤ n) : b m - b n ∈ (I ^ m • ⊤ : Submodule R L) := by
    induction hmn with
    | refl => simp
    | @step n h ih =>
      have hs : b n - b (n+1) ∈ (I ^ n • ⊤ : Submodule R L) := by
        unfold b
        rw [show n + 1 + k = n + k + 1 by omega]
        simpa using step (n+k)
      rw [← sub_add_sub_cancel (b m) (b n)]
      exact Submodule.add_mem _ ih (Submodule.smul_mono_left (Ideal.pow_le_pow_right h) hs)
  have : Module.Finite R L := Module.Finite.iff_fg.mpr fg
  obtain ⟨z, hz⟩ := (finitePrecomplete (I := I) (M := L)).prec (f := b)
    (fun h => SModEq.sub_mem.mpr (cauchy h))
  have e : x - z.val ∈ ⨅ n, F.N n := by
    rw [Submodule.mem_iInf]
    intro n
    have d : (b n).val - z.val ∈ I ^ n • L := by
      have hd := Submodule.mem_map_of_mem (f := L.subtype) (SModEq.sub_mem.mp (hz n))
      rwa [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype] at hd
    rw [← sub_add_sub_cancel x (b n).val]
    exact (F.N n).add_mem (F.antitone (Nat.le_add_right n k) (a (n+k)).property)
      (((Submodule.smul_mono (le_refl (I ^ n)) le).trans (by simpa using F.pow_smul_le n 0)) d)
  rw [sep, Submodule.mem_bot, sub_eq_zero] at e
  exact e.symm ▸ z.property

theorem proposition10_24 [IsAdicComplete I R] (F : I.Filtration M) (start : F.N 0 = ⊤)
    (sep : ⨅ n, F.N n = ⊥) (h : GradedFinite F) : Module.Finite R M :=
  ⟨by rw [← start]; exact liftGenerators F sep h⟩

/-- Every homogeneous submodule is finitely generated. A subfiltration E
represents the classes (E_n + F_{n+1}) / F_{n+1}. -/
def GradedNoetherian (F : I.Filtration M) : Prop :=
  ∀ E : I.Filtration M, E ≤ F → ∃ (k : ℕ) (T : Fin (k+1) → Submodule R M),
    (∀ i, (T i).FG ∧ T i ≤ E.N i) ∧
    ∀ n, E.N n ≤ (⨆ i, ⨆ (_ : i.val ≤ n), I ^ (n-i.val) • T i) ⊔ F.N (n+1)

theorem corollary10_25 [IsAdicComplete I R] (F : I.Filtration M) (start : F.N 0 = ⊤)
    (sep : ⨅ n, F.N n = ⊥) (h : GradedNoetherian F) : IsNoetherian R M := by
  apply isNoetherian_def.mpr
  intro N
  let E := F ⊓ I.trivialFiltration N
  obtain ⟨k, T, ht, gen⟩ := h E inf_le_left
  have he : E.N 0 = N := by change F.N 0 ⊓ N = N; rw [start, top_inf_eq]
  rw [← he]
  apply liftGenerators E
  · exact bot_unique ((iInf_mono (fun n => show E.N n ≤ F.N n from inf_le_left)).trans sep.le)
  refine ⟨k, T, ht, fun n x hx => ?_⟩
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.mp (gen n hx)
  have ha' : a ∈ N := (iSup_le fun i => iSup_le fun _ =>
    Submodule.smul_le_right.trans ((ht i).2.trans (show E.N i ≤ N from inf_le_right))) ha
  exact Submodule.mem_sup.mpr ⟨a, ha, b, ⟨hb, by simpa [← e] using N.sub_mem hx.2 ha'⟩, e⟩

end AtiyahMacdonald.Completions
