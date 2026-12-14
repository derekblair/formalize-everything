import TauCeti.Algebra.Lie.GeneralLinear.ExteriorPower
import Humphreys.Ch6.TypeA
import Humphreys.Ch6.Cyclic

/-! # Exercise 21.11. The exterior model for alternating tensors -/
noncomputable section
namespace HumphreysCh6
open TauCeti exteriorPower LieAlgebra Module Matrix
open scoped Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] {n k : ℕ}
local notation "I" => Fin n
local notation "W" => ⋀[K]^k (Fin n → K)

private def blade (K : Type*) [Field K] (f : Fin k → Fin n) : ⋀[K]^k (Fin n → K) :=
  ιMulti K k (M := Fin n → K) (fun i => Pi.single (f i) 1)

private theorem blade_move (N : Submodule K W)
    (stable : ∀ A : Matrix I I K, ∀ x ∈ N, glLieMap k A x ∈ N)
    (f : Fin k → I) (hf : Function.Injective f) (hv : blade K f ∈ N)
    (i : Fin k) (y : I) : blade K (Function.update f i y) ∈ N := by
  have h := stable (Matrix.single y (f i) 1) _ hv
  unfold blade at h ⊢
  rw [glLieMap_apply_ιMulti,Finset.sum_eq_single i] at h
  · convert h using 2
    ext j
    by_cases e : j = i
    · subst j; simp [Pi.single_apply, Matrix.single_apply, eq_comm]
    simp [e]
  · intro j _ hj
    have hn : f j ≠ f i := hf.ne hj
    rw [Matrix.single_mulVec_eq, Pi.single_eq_of_ne (Ne.symm hn), mul_zero, zero_smul,
      AlternatingMap.map_update_zero]
  · simp

private theorem blade_swap (N : Submodule K W)
    (stable : ∀ A : Matrix I I K, ∀ x ∈ N, glLieMap k A x ∈ N)
    (f : Fin k → I) (hf : Function.Injective f) (hv : blade K f ∈ N)
    (x y : I) : blade K (Equiv.swap x y ∘ f) ∈ N := by
  have move (i : Fin k) (b : I) (hb : b ∉ Set.range f) :
      blade K (Equiv.swap (f i) b ∘ f) ∈ N := by
    rw [show Equiv.swap (f i) b ∘ f = Function.update f i b from by
      ext j
      by_cases h : j = i
      · subst j; simp
      rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (hf.ne h)
        (fun he => hb ⟨_,he⟩),Function.update_of_ne h]]
    exact blade_move N stable f hf hv i b
  by_cases hx : x ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hx
    by_cases hy : y ∈ Set.range f
    · obtain ⟨j,rfl⟩ := hy
      have he : Equiv.swap (f i) (f j) ∘ f = f ∘ Equiv.swap i j := by
        ext a
        by_cases ha : a = i
        · subst a; simp
        by_cases hb : a = j
        · subst a; simp
        simp [Equiv.swap_apply_of_ne_of_ne ha hb,
          Equiv.swap_apply_of_ne_of_ne (hf.ne ha) (hf.ne hb)]
      rw [he]
      change ιMulti K k (M := Fin n → K) ((fun i => Pi.single (f i) 1) ∘ Equiv.swap i j) ∈ N
      rw [AlternatingMap.map_perm]
      exact N.smul_mem _ hv
    exact move i y hy
  by_cases hy : y ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hy
    rw [Equiv.swap_comm]; exact move i x hx
  rwa [show Equiv.swap x y ∘ f = f from funext fun j =>
    Equiv.swap_apply_of_ne_of_ne (fun he => hx ⟨_,he⟩) (fun he => hy ⟨_,he⟩)]

private theorem blade_all (N : Submodule K W)
    (stable : ∀ A : Matrix I I K, ∀ x ∈ N, glLieMap k A x ∈ N)
    (f : Fin k → I) (hf : Function.Injective f) (hv : blade K f ∈ N) :
    N = ⊤ := by
  have h (σ : Equiv.Perm I) : blade K (σ ∘ f) ∈ N := by
    induction σ using Equiv.Perm.swap_induction_on with
    | one => exact hv
    | swap_mul σ i j _ ih =>
      exact blade_swap N stable _ (σ.injective.comp hf) ih i j
  let B := (Pi.basisFun K I).exteriorPower k
  apply top_unique
  rw [← B.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨S,rfl⟩
  have hS : S.val.card = k := S.property
  change basisWedge K S.val hS ∈ N
  rw [basisWedge_eq_ιMulti]
  let g := S.val.orderEmbOfFin hS
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair f g hf g.injective
  change blade K g ∈ N
  rw [← show σ ∘ f = g from funext hσ]
  exact h σ

private theorem wedge_component (N : Submodule K W)
    (stable : ∀ A : Matrix I I K, ∀ x ∈ N, glLieMap k A x ∈ N)
    (S : Set.powersetCard I k) (s : Finset (Set.powersetCard I k))
    (c : Set.powersetCard I k → K) (hs : S ∈ s)
    (hc : ∑ T ∈ s, c T • (Pi.basisFun K I).exteriorPower k T ∈ N) :
    c S • (Pi.basisFun K I).exteriorPower k S ∈ N := by
  classical
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    by_cases h : ∀ T ∈ s, T = S
    · have he : s = {S} := Finset.ext fun T => by
        rw [Finset.mem_singleton]; exact ⟨h T,fun e => e.symm ▸ hs⟩
      rwa [he,Finset.sum_singleton] at hc
    push Not at h
    obtain ⟨T,hT,hne⟩ := h
    have hn : ¬ S.val ⊆ T.val := fun h => hne (Subtype.ext
      (Finset.eq_of_subset_of_card_le h (le_of_eq ((show T.val.card = k from T.property).trans
        (show S.val.card = k from S.property).symm))).symm)
    obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp hn
    let B := (Pi.basisFun K I).exteriorPower k
    let g := fun U : Set.powersetCard I k => if i ∈ U.val then c U else 0
    have act (U : Set.powersetCard I k) :
        glLieMap k (Matrix.single i i 1) (c U • B U) = g U • B U := by
      rw [map_smul,← gl_lie_def]
      have hU : U.val.card = k := U.property
      change c U • ⁅Matrix.single i i (1 : K),basisWedge K U.val hU⁆ =
        g U • basisWedge K U.val hU
      rw [lie_single_self_basisWedge]
      by_cases h : i ∈ U.val <;> simp [g,h]
    have he := stable (Matrix.single i i 1) _ hc
    change glLieMap k (Matrix.single i i 1) (∑ U ∈ s, c U • B U) ∈ N at he
    simp only [map_sum,act] at he
    have he' : ∑ U ∈ s.erase T, g U • B U ∈ N := by
      rw [← Finset.sum_erase_add _ _ hT] at he
      simpa only [show g T = 0 from ite_eq_right hi',zero_smul,add_zero] using he
    simpa only [show g S = c S from ite_eq_left hi] using ih _ (Finset.erase_ssubset hT) g
      (Finset.mem_erase.mpr ⟨Ne.symm hne,hs⟩) he'

variable [CharZero K] [NeZero n]
theorem exercise_21_11_irreducible (hk : k ≤ n) :
    LieModule.IsIrreducible K (SpecialLinear.sl I K) W := by
  have : Nontrivial W := nontrivial_of_ne (firstBasisWedge (K := K) k n hk) 0
    (firstBasisWedge_ne_zero _ _ _)
  apply LieModule.IsIrreducible.mk
  intro N hn
  have idAct (v : W) : glLieMap k (1 : Matrix I I K) v = (k : K) • v := by
    have hv : v ∈ Submodule.span K (Set.range (ιMulti K k (M := I → K))) := by
      rw [ιMulti_span]; trivial
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f,rfl⟩ := hx
      simp [glLieMap_apply_ιMulti, Function.update_eq_self, Nat.cast_smul_eq_nsmul]
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [map_add,h1,h2,smul_add]
    | smul _ _ _ h1 => rw [map_smul,h1,smul_comm]
  have stable (A : Matrix I I K) (v : W) (hv : v ∈ N.toSubmodule) :
      glLieMap k A v ∈ N.toSubmodule := by
    let a := A.trace / (n : K)
    have ht : A - a • (1 : Matrix I I K) ∈ SpecialLinear.sl I K := by
      change (A - a • (1 : Matrix I I K)).trace = 0
      simp [a,trace_sub,trace_smul,NeZero.ne n]
    have he : glLieMap k (A - a • 1) v ∈ N := N.lie_mem (x := ⟨_,ht⟩) hv
    rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,idAct] at he
    simpa using N.add_mem he (N.smul_mem a (N.smul_mem (k : K) hv))
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    ((LieSubmodule.toSubmodule_eq_bot N).not.mpr hn)
  let B := (Pi.basisFun K I).exteriorPower k
  obtain ⟨S,hS⟩ := Function.ne_iff.mp (show (B.repr v : Set.powersetCard I k → K) ≠ 0 from
    fun e => hv0 (B.repr.injective (by ext i; simpa using congrFun e i)))
  have hh := wedge_component N.toSubmodule stable S Finset.univ (B.repr v)
    (Finset.mem_univ _) (by change ∑ i, B.repr v i • B i ∈ _; rwa [B.sum_repr])
  have h : B S ∈ N.toSubmodule := (N.toSubmodule.smul_mem_iff (show B.repr v S ≠ 0 from hS)).mp hh
  have hcard : S.val.card = k := S.property
  change basisWedge K S.val hcard ∈ N.toSubmodule at h
  rw [basisWedge_eq_ιMulti] at h
  exact (LieSubmodule.toSubmodule_eq_top N).mp (blade_all _ stable _
    (S.val.orderEmbOfFin hcard).injective h)

end HumphreysCh6
