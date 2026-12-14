import Humphreys.Ch6.LinkedWeights
import Humphreys.Ch6.WeightExact

/-! # Exercise 20.9. Detecting the radical by ordered positive monomials -/
noncomputable section
namespace HumphreysCh6
open LieAlgebra LieModule Module TauCeti
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  {b : (IsKilling.rootSystem H).Base} {lam mu : Dual K H}
  {σ : Type*} [LinearOrder σ] (B : Basis σ K (positiveNilradical H b))
  {w : σ → Dual K H} (hB : ∀ i (h : H), ⁅(h : L), (B i : L)⁆ = w i h • (B i : L))
local notation "Z" => VermaModule b lam
local notation "Y" => maximalSubmodule H (VermaModule b lam) lam
local notation "U" => UniversalEnvelopingAlgebra K (positiveNilradical H b)
local notation "P" => IsKilling.rootSystem H

def raiseBy (u : U) (v : Z) : Z :=
  TauCeti.UniversalEnvelopingAlgebra.map K (positiveNilradical H b).incl u • v

include hB in
theorem raise_weight {v : Z} (hv : v ∈ space Z mu) (n : σ →₀ ℕ) :
    raiseBy (B.pbwBasis n) v ∈ space Z (mu + n.sum fun i k => k • w i) := by
  have hsum : ((n.toMultiset.sort (· ≤ ·)).map w).sum = n.sum fun i k ↦ k • w i := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq, Finsupp.toMultiset_map,
      Finsupp.sum_toMultiset, Finsupp.sum_mapDomain_index (h := fun a k ↦ k • a)
        (fun _ ↦ zero_nsmul _) fun _ _ _ ↦ add_nsmul _ _ _]
  rw [← hsum, raiseBy, Basis.pbwBasis_apply, TauCeti.UniversalEnvelopingAlgebra.pbwMonomial_def,
    map_list_prod, List.map_map, List.map_map]
  generalize n.toMultiset.sort (· ≤ ·) = l
  induction l with
  | nil => simpa using hv
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Function.comp_apply,
      TauCeti.UniversalEnvelopingAlgebra.map_ι, LieSubalgebra.coe_incl, mul_smul, vermaModule_ι_smul]
    unfold space
    convert lie_mem_weightSpace_of_mem_weightSpace (hB i) ih using 2
    ext h
    simp only [LinearMap.add_apply, Pi.add_apply]
    ring

private theorem raise_top {v : Z} (hv : v ∈ space Z mu) (hn : v ∉ Y) :
    ∃ u : U, raiseBy u v ∈ space Z lam ∧ raiseBy u v ∉ Y := by
  let S := {χ : Dual K H | ∃ u : U, raiseBy u v ∈ space Z χ ∧ raiseBy u v ∉ Y}
  have hg := isHighestWeightVector_vermaGenerator b lam
  have ht := lieSpan_vermaGenerator_eq_top b lam
  have hne : S.Nonempty := ⟨mu, 1, by simpa [raiseBy], by simpa [raiseBy]⟩
  have hb : ∀ χ ∈ S, ∃ ν ∈ ({lam} : Finset (Dual K H)), ν - χ ∈ posRootCone P b := by
    rintro χ ⟨u, hu, hnu⟩
    refine ⟨lam, by simp, theorem_20_2b hg ht (fun he => hnu ?_)⟩
    have hz := weightSpace_le_genWeightSpace _ _ hu
    rw [he, LieSubmodule.mem_bot] at hz
    rw [hz]; exact zero_mem _
  obtain ⟨χ, ⟨u, hu, hnu⟩, hm⟩ := maximal_of_bounded_support b S hne {lam} hb
  let φ := LieSubmodule.Quotient.mk' Y
  have := isIrreducible_quotient_maximalSubmodule_of_isHighestWeightVector_of_lieSpan_eq_top hg ht
  have : Nontrivial (Z ⧸ Y) := ⟨φ v, 0, fun he => hn ((LieSubmodule.Quotient.mk_eq_zero Y).mp he)⟩
  have hg' := (theorem_20_2f hg ht φ (LieSubmodule.Quotient.surjective_mk' _)).1
  have hu' : φ (raiseBy u v) ∈ space _ χ := (onSpace φ χ ⟨_, hu⟩).property
  have ha : IsHighestWeightVector b χ (φ (raiseBy u v)) := by
    refine isHighestWeightVector_of_forall_rootSpace
      (fun he => hnu ((LieSubmodule.Quotient.mk_eq_zero Y).mp he))
      (fun h => (mem_weightSpace _ _).mp hu' h) ?_
    intro i hi x hx
    rw [← φ.map_lie]
    apply (LieSubmodule.Quotient.mk_eq_zero Y).mpr
    by_contra hn'
    let y : positiveNilradical H b := ⟨x, mem_positiveNilradical_of_mem_rootSpace H b hi hx⟩
    apply hm i hi
    refine ⟨UniversalEnvelopingAlgebra.ι K y * u, ?_⟩
    simp only [raiseBy, map_mul, mul_smul, TauCeti.UniversalEnvelopingAlgebra.map_ι,
      vermaModule_ι_smul]
    refine ⟨?_, hn'⟩
    unfold space
    rw [LinearMap.coe_add, IsKilling.rootSystem_root_apply]
    exact lemma_20_1a hx hu
  exact ⟨u, hg'.unique_of_isIrreducible ha |>.symm ▸ hu, hnu⟩

private theorem radical_top {v : Z} (hv : v ∈ Y) (ht : v ∈ space Z lam) : v = 0 := by
  have hd := (le_maximalSubmodule_iff_disjoint_genWeightSpace_of_isHighestWeightVector_of_lieSpan_eq_top
    (isHighestWeightVector_vermaGenerator b lam) (lieSpan_vermaGenerator_eq_top b lam)).mp
    (le_refl Y)
  exact Submodule.disjoint_def.mp hd v hv (weightSpace_le_genWeightSpace _ _ ht)

include hB in
theorem positive_test {v : Z} (hv : v ∈ space Z mu) :
    v ∈ Y ↔ ∀ n : σ →₀ ℕ, mu + (n.sum fun i k => k • w i) = lam →
      raiseBy (B.pbwBasis n) v = 0 := by
  constructor
  · intro hy n he
    have hw := raise_weight B hB hv n
    rw [he] at hw
    apply radical_top _ hw
    suffices ∀ u : U, ∀ x : Z, x ∈ Y → raiseBy u x ∈ Y from this _ _ hy
    intro u
    induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
    | ι x =>
      intro y hy
      rw [raiseBy, TauCeti.UniversalEnvelopingAlgebra.map_ι, vermaModule_ι_smul]
      exact LieSubmodule.lie_mem _ hy
    | algebraMap a =>
      intro x hx
      rw [raiseBy, AlgHom.commutes, algebraMap_smul]
      exact SMulMemClass.smul_mem _ hx
    | add u z hu hz =>
      intro x hx
      rw [raiseBy, map_add, add_smul]
      exact add_mem (hu x hx) (hz x hx)
    | mul u z hu hz =>
      intro x hx
      rw [raiseBy, map_mul, mul_smul]
      exact hu _ (hz x hx)
  · intro h
    by_contra hn
    obtain ⟨u, hu, hnu⟩ := raise_top hv hn
    let T := ⨆ (χ : H → K) (_ : χ ≠ (lam : H → K)), weightSpace Z χ
    have ht : raiseBy u v ∈ T := by
      clear hu hnu
      have hm : u ∈ Submodule.span K (Set.range B.pbwBasis) := by rw [B.pbwBasis.span_eq]; trivial
      induction hm using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨n,rfl⟩ := hx
        by_cases he : mu + (n.sum fun i k => k • w i) = lam
        · rw [h n he]; exact zero_mem _
        · exact (le_iSup₂ (f := fun χ (_ : χ ≠ (lam : H → K)) => weightSpace Z χ)
            _ (fun e => he (LinearMap.ext (congrFun e)))) (raise_weight B hB hv n)
      | zero => simp [raiseBy]
      | add x y _ _ hx hy =>
        rw [raiseBy, map_add, add_smul]; exact add_mem hx hy
      | smul a x _ hx =>
        rw [raiseBy, map_smul, smul_assoc]; exact T.smul_mem a hx
    have hd : Disjoint (space Z lam) T := iSupIndep_def.mp (exercise_20_1 H) _
    have hz : raiseBy u v ∈ space Z lam ⊓ T := ⟨hu, ht⟩
    rw [hd.eq_bot, LieSubmodule.mem_bot] at hz
    exact hnu (hz.symm ▸ zero_mem _)


include hB in
theorem exercise_20_9 :
    (Y).toSubmodule = Submodule.span K {v : Z | ∃ μ : Dual K H, μ ≠ lam ∧ v ∈ space Z μ ∧
      ∀ n : σ →₀ ℕ, μ + (n.sum fun i k => k • w i) = lam → raiseBy (B.pbwBasis n) v = 0} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rw [theorem_20_2d (isHighestWeightVector_vermaGenerator b lam)
      (lieSpan_vermaGenerator_eq_top b lam) Y]
    apply iSup_le
    rintro μ v ⟨hy,hv⟩
    by_cases he : μ = lam
    · subst μ
      rw [radical_top hy hv]
      exact zero_mem _
    exact Submodule.subset_span ⟨μ,he,hv,(positive_test B hB hv).mp hy⟩
  · rintro v ⟨μ,_,hv,ht⟩
    exact (positive_test B hB hv).mpr ht

end HumphreysCh6
