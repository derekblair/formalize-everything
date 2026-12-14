import Humphreys.Ch6.Triangular
import TauCeti.Algebra.Lie.HighestWeight.Integrable

/-! # Theorem 21.4. Relations for the simple quotient

We work modulo I(λ) first. In the quotient by the simple lowering
relations, local nilpotence forces every maximal vector to have dominant
weight. Harish-Chandra linkage then forces it onto the original top line. -/
noncomputable section
namespace HumphreysCh6
open TauCeti LieAlgebra LieModule Module
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
  {L : Type*} [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  {b : (IsKilling.rootSystem H).Base} {lam μ : Dual K H}
  {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
local notation "P" => IsKilling.rootSystem H

def loweringRelations (b : (IsKilling.rootSystem H).Base) (lam : Dual K H) (v : M) : Set M :=
  {x | ∃ i ∈ b.support, ∃ n : ℕ, lam ((P).coroot i) = (n : K) ∧
    ∃ f ∈ rootSpace H ((-(i : Weight K H L) : Weight K H L) : H → K),
      x = (toEnd K L M f ^ (n+1)) v}

private theorem dominant_of_relations {v w : M} (hl : IsDominantIntegral b lam)
    (hg : LieSubmodule.lieSpan K L {v} = ⊤)
    (hr : ∀ x ∈ loweringRelations b lam v, x = 0)
    (hw : IsHighestWeightVector b μ w) : IsDominantIntegral b μ := by
  intro i hi
  have hα := H.isNonZero_coe_root i
  obtain ⟨h, e, f, ht, he, hf⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
  have hp : ht.HasPrimitiveVectorWith w (μ ((P).coroot i)) :=
    { ne_zero := hw.ne_zero
      lie_h := by rw [ht.h_eq_coroot hα he hf, IsKilling.rootSystem_coroot_apply]
                  exact hw.lie_eq_smul _
      lie_e := hw.lie_eq_zero_of_mem_rootSpace (support_subset_posRoots P b hi) he }
  have had : IsNilpotent (ad K L f) :=
    LieAlgebra.isNilpotent_ad_of_mem_rootSpace H (χ := ⇑(-(i : Weight K H L))) hα.neg hf
  let N := locallyNilpotentSubmodule K M f (Module.End.isNilpotent_iff_of_finite.mp had)
  obtain ⟨m, hm⟩ := hl i hi
  have hv : v ∈ N :=
    mem_locallyNilpotentSubmodule.mpr ⟨m+1, hr _ ⟨i, hi, m, hm, f, hf, rfl⟩⟩
  have hn : LieSubmodule.lieSpan K L {v} ≤ N :=
    LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr hv)
  rw [hg] at hn
  have hz := mem_locallyNilpotentSubmodule.mp (show w ∈ N from hn (by trivial))
  obtain ⟨n, hn₁, hn₂⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hp.ne_zero hz
  refine ⟨n, ?_⟩
  have heq := hp.lie_e_pow_succ_toEnd_f n
  rw [hn₂, lie_zero, eq_comm, smul_eq_zero_iff_left hn₁, mul_eq_zero, sub_eq_zero] at heq
  exact heq.resolve_left (Nat.cast_add_one_ne_zero n)

private theorem simple_of_relations {v : M} (h : InBlock b lam M)
    (hl : IsDominantIntegral b lam) (hv : IsHighestWeightVector b lam v)
    (hg : LieSubmodule.lieSpan K L {v} = ⊤)
    (hr : ∀ x ∈ loweringRelations b lam v, x = 0) : LieModule.IsIrreducible K L M := by
  have _ := nontrivial_of_ne _ _ hv.ne_zero
  refine LieModule.IsIrreducible.mk fun N hn => ?_
  have _ : Nontrivial N := (LieSubmodule.nontrivial_iff_ne_bot K L M).mpr hn
  obtain ⟨g, u, hu⟩ := (h.sub N).highest
  have hw := isHighestWeightVector_coe_iff.mpr hu
  have hd := dominant_of_relations hl hg hr hw
  have he := dotAction_eq_self_of_dominantIntegral
    (isDominantIntegral_iff_forall_coroot'.mp hl) (isDominantIntegral_iff_forall_coroot'.mp hd)
  rw [he] at hw
  obtain ⟨c, hc, heq⟩ := exists_eq_smul_of_isHighestWeightVector_of_lieSpan_eq_top hv hg hw
  have hmem := N.smul_mem c⁻¹ u.property
  rw [heq, inv_smul_smul₀ hc] at hmem
  exact top_unique (hg ▸ LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr hmem))

theorem maximal_eq_lowering_span (hl : IsDominantIntegral b lam) :
    maximalSubmodule H (VermaModule b lam) lam =
      LieSubmodule.lieSpan K L (loweringRelations b lam (vermaGenerator b lam)) := by
  let v := vermaGenerator b lam
  let N := LieSubmodule.lieSpan K L (loweringRelations b lam v)
  let q := LieSubmodule.Quotient.mk' N
  have hv := isHighestWeightVector_vermaGenerator b lam
  have hg := lieSpan_vermaGenerator_eq_top b lam
  have hle : N ≤ maximalSubmodule H (VermaModule b lam) lam := by
    apply LieSubmodule.lieSpan_le.mpr
    rintro _ ⟨i, hi, n, hn, f, hf, rfl⟩
    exact pow_toEnd_mem_maximalSubmodule_of_isHighestWeightVector_of_lieSpan_eq_top hv hg hi hn hf
  have hq : q v ≠ 0 := fun h =>
    notMem_maximalSubmodule_of_isHighestWeightVector_of_lieSpan_eq_top hv hg
      (hle ((LieSubmodule.Quotient.mk_eq_zero N).mp h))
  have hrel : ∀ x ∈ loweringRelations b lam (q v), x = 0 := by
    rintro _ ⟨i, hi, n, hn, f, hf, rfl⟩
    rw [toEnd_pow_apply_map]
    exact (LieSubmodule.Quotient.mk_eq_zero N).mpr
      (LieSubmodule.subset_lieSpan ⟨i, hi, n, hn, f, hf, rfl⟩)
  have hs := LieSubmodule.Quotient.surjective_mk' N
  have hir := simple_of_relations ((verma_inBlock b lam).image q hs) hl (hv.map q hq)
    (lieSpan_mk_eq_top_of_lieSpan_eq_top hg N) hrel
  have _ := nontrivial_of_ne _ _ hq
  have he := ker_eq_maximalSubmodule_of_surjective_of_isIrreducible hv hg q hs
  rw [← he]
  apply LieSubmodule.ext
  intro x
  exact LieSubmodule.Quotient.mk_eq_zero N

open TauCeti.UniversalEnvelopingAlgebra (lieSubmoduleOrderIso lieSubmoduleOrderIso_lieSpan)
local notation "U" => UniversalEnvelopingAlgebra K L

def loweringPowers (b : (IsKilling.rootSystem H).Base) (lam : Dual K H) : Set U :=
  {u | ∃ i ∈ b.support, ∃ n : ℕ, lam ((P).coroot i) = (n : K) ∧
    ∃ f ∈ rootSpace H ((-(i : Weight K H L) : Weight K H L) : H → K),
      u = (UniversalEnvelopingAlgebra.ι K (f : L)) ^ (n+1)}

private theorem mk_pow (b : (IsKilling.rootSystem H).Base) (lam : Dual K H)
    (f : L) (n : ℕ) :
    vermaMk b lam ((UniversalEnvelopingAlgebra.ι K f) ^ n) =
      (toEnd K L (VermaModule b lam) f ^ n) (vermaGenerator b lam) := by
  rw [← smul_vermaGenerator]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_smul, ih, vermaModule_ι_smul, pow_succ']; rfl

/-- J(λ) is the inverse image in U(L) of the unique maximal submodule
of Z(λ). Taking every root vector instead of a chosen basis vector
leaves the generated left ideal unchanged by one-dimensionality. -/
theorem theorem_21_4 (hl : IsDominantIntegral b lam) :
    Submodule.comap (vermaMk b lam)
      (lieSubmoduleOrderIso (vermaModule_ι_smul b lam)
        (maximalSubmodule H (VermaModule b lam) lam)) =
    vermaIdeal b lam ⊔ Submodule.span U (loweringPowers b lam) := by
  have he : loweringRelations b lam (vermaGenerator b lam) =
      vermaMk b lam '' loweringPowers b lam := by
    ext y
    constructor
    · rintro ⟨i, hi, n, hn, f, hf, rfl⟩
      exact ⟨_, ⟨i, hi, n, hn, f, hf, rfl⟩, mk_pow b lam f (n+1)⟩
    · rintro ⟨_, ⟨i, hi, n, hn, f, hf, rfl⟩, rfl⟩
      exact ⟨i, hi, n, hn, f, hf, mk_pow b lam f (n+1)⟩
  have hk : LinearMap.ker (vermaMk b lam) = vermaIdeal b lam := by
    ext u
    exact vermaMk_eq_zero_iff b lam
  rw [maximal_eq_lowering_span hl, lieSubmoduleOrderIso_lieSpan, he, ← Submodule.map_span,
    Submodule.comap_map_eq, hk, sup_comm]

end HumphreysCh6
