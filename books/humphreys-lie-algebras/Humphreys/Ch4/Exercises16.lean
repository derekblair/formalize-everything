/-
Copyright (c) 2026 Formalize-Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Humphreys.Ch4.BorelConjugacy16
import Humphreys.Ch4.Sl2Automorphisms16
import Humphreys.Ch4.Sl2Borels16
import Humphreys.Ch4.ElementaryGroupExercise16
import Humphreys.Ch4.CommonCartan16
import Humphreys.Ch4.ClosedRoots16
import Humphreys.Ch4.ParabolicSubalgebras16
import Humphreys.Ch4.RegularBorels16
import TauCeti.Algebra.Lie.AdjointAction.Basic

/-!
# Humphreys, Chapter IV, §16 Exercises (pp. 87–88)

This module formalizes all 8 exercises of Chapter IV, §16 (*Conjugacy Theorems*, pp. 87–88) of
J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*
(Springer GTM 9, 1972; 3rd printing, revised, 1980):

* **Exercise 16.1** (`exercise_16_1`): `ℰ(L)` has order 1 (`elementaryAutGroup F L = ⊥`) if and
  only if `L` is nilpotent.
* **Exercise 16.2** (`exercise_16_2`): In semisimple `L`, every maximal subalgebra consisting of
  `ad_L`-nilpotent elements is conjugate under `ℰ(L)` to `N(Δ) = positiveNilradical H b`.
* **Exercise 16.3** (`exercise_16_3`): Every closed asymmetric set of roots `Ψ` (`Ψ ∩ -Ψ = ∅`) is
  contained in `posRoots b` for some base `b` of `Φ`.
* **Exercise 16.4** (`exercise_16_4`): Direct simplification of Theorem 16.4 for `L = sl(2, F)`:
  every Borel has dimension 2. Two distinct Borels intersect in a 1-dimensional Cartan
  subalgebra, and a conjugate of the standard Weyl element carries one to the other.
* **Exercise 16.5** (`exercise_16_5`): In semisimple `L`, a semisimple element `x ∈ L` is regular
  if and only if `x` lies in only finitely many Borel subalgebras (and when regular, those Borels
  are precisely the standard Borels `B(H, b)` for `H = C_L(x)`).
* **Exercise 16.6** (`IsParabolicSubalgebra`, `normalizer_eq_self_of_isParabolicSubalgebra`,
  `standardParabolic`, `exercise_16_6`): Parabolic subalgebras are self-normalizing, every
  `P(Δ')` is parabolic (a), every parabolic containing `B(Δ)` equals `P(Δ')` (b), and every
  parabolic is `ℰ(L)`-conjugate to some `P(Δ')` (c).
* **Exercise 16.7** (`exercise_16_7`): For `L = sl(2, F)` in the standard basis `(x, h, y)`,
  explicit `3 × 3` matrices of `w(c)` and `h(c)` (`c ≠ 0`), every diagonal automorphism is inner
  (indeed in `ℰ(L)`), and `Aut(sl(2, F)) = Int(sl(2, F)) = ℰ(sl(2, F))`.
* **Exercise 16.8** (`exercise_16_8`): Humphreys's outline `(a)–(e)` proving that any two Borel
  subalgebras `B, B'` of a semisimple Lie algebra `L` contain a common Cartan subalgebra of `L`.
-/

open scoped BigOperators Matrix DirectSum
open LieAlgebra LieModule

noncomputable section

namespace HumphreysCh4

/-! ## Exercise 16.2 (p. 87): Maximal nilpotent-element subalgebras are conjugate to `N(Δ)` -/

section Ex16_2

variable {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]

/-- **Exercise 16.2** (Humphreys p. 87): Let `L` be semisimple, `H` a CSA, and `b` a base of `Φ`.
Every subalgebra `M ≤ L` consisting of `ad_L`-nilpotent elements and maximal with respect to this
property is conjugate under `ℰ(L)` to `N(b) = [B(b), B(b)] = positiveNilradical H b`. -/
theorem exercise_16_2 {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    [LieAlgebra.HasTrivialRadical F L]
    (H : LieSubalgebra F L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L]
    (b : (IsKilling.rootSystem H).Base)
    (M : LieSubalgebra F L)
    (hM_nil : ∀ x ∈ M, IsNilpotent (ad F L x))
    (hM_max : ∀ K : LieSubalgebra F L, (∀ x ∈ K, IsNilpotent (ad F L x)) → M ≤ K → M = K) :
    ∃ σ ∈ elementaryAutGroup F L,
      M.map (HumphreysCh1.autGroupToLieEquiv σ).toLieHom = TauCeti.positiveNilradical H b := by
  have : LieAlgebra.IsKilling F L := inferInstance
  -- Step 1: `M` is nilpotent (Engel's theorem), hence solvable, hence lies in a Borel `B`.
  have hM_ring_nil : LieRing.IsNilpotent M := by
    apply (LieAlgebra.isNilpotent_iff_forall (R := F) (L := M)).mpr
    exact fun x => M.isNilpotent_ad_of_isNilpotent_ad (hM_nil x.1 x.2)
  have hM_sol : LieAlgebra.IsSolvable M := LieAlgebra.isSolvable_of_isNilpotent M
  obtain ⟨B, hB, hMB⟩ := exists_isBorelSubalgebra_ge (F := F) M
  -- Step 2: Conjugate `B` to `B(H, b)` via `σ ∈ ℰ(L)` (Theorem 16.4).
  have hBb : IsBorelSubalgebra (TauCeti.borelSubalgebra H b) := isBorelSubalgebra_standard H b
  obtain ⟨σ, hσ, hσB⟩ := theorem_16_4 B (TauCeti.borelSubalgebra H b) hB hBb
  have hconj_nil : ∀ (g : HumphreysCh1.autGroup F L) (x : L),
      IsNilpotent (ad F L x) → IsNilpotent (ad F L (HumphreysCh1.autGroupToLieEquiv g x)) := by
    intro g x hx
    rw [← LieAlgebra.conj_ad_apply]
    exact hx.map ((HumphreysCh1.autGroupToLieEquiv g).toLinearEquiv.conjAlgEquiv F)
  -- Step 3: `σ(M) ≤ N(b)` (by `isNilpotent_ad_iff_mem_positiveNilradical`), and maximality forces equality!
  let K : LieSubalgebra F L :=
    (TauCeti.positiveNilradical H b).map (HumphreysCh1.autGroupToLieEquiv σ⁻¹).toLieHom
  have hK_nil : ∀ z ∈ K, IsNilpotent (ad F L z) := by
    rintro _ ⟨w, hw, rfl⟩
    have hw_nil : IsNilpotent (ad F L w) :=
      (isNilpotent_ad_iff_mem_positiveNilradical H b
        (TauCeti.positiveNilradical_le_borelSubalgebra H b hw)).mpr hw
    exact hconj_nil σ⁻¹ w hw_nil
  have hMK : M ≤ K := by
    intro x hx
    have hσxB : HumphreysCh1.autGroupToLieEquiv σ x ∈ TauCeti.borelSubalgebra H b :=
      hσB ▸ ⟨x, hMB hx, rfl⟩
    have hσxN : HumphreysCh1.autGroupToLieEquiv σ x ∈ TauCeti.positiveNilradical H b :=
      (isNilpotent_ad_iff_mem_positiveNilradical H b hσxB).mp (hconj_nil σ x (hM_nil x hx))
    refine ⟨HumphreysCh1.autGroupToLieEquiv σ x, hσxN, ?_⟩
    simp [autGroupToLieEquiv_inv]
  have hMK_eq : M = K := hM_max K hK_nil hMK
  refine ⟨σ, hσ, ?_⟩
  rw [hMK_eq]
  dsimp only [K]
  rw [← map_autGroup_mul, mul_inv_cancel, map_autGroup_one]

end Ex16_2

/-! ## Exercise 16.4 (p. 87) -/

alias exercise_16_4 := Sl2.exercise_16_4

/-! ## Exercise 16.5 (p. 87): Regular semisimple elements ↔ finitely many Borels -/

section Ex16_5

variable {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]

/-- Every semisimple element `x` in a Borel subalgebra `B` of a semisimple Lie algebra `L`
lies in some Cartan subalgebra `H` of `L` with `H ≤ B`. -/
private lemma exists_isCartanSubalgebra_mem_le_borel {L : Type*} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] [LieAlgebra.HasTrivialRadical F L]
    (B : LieSubalgebra F L) (hB : IsBorelSubalgebra B)
    {x : L} (hxB : x ∈ B) (hss : (ad F L x).IsSemisimple) :
    ∃ H : LieSubalgebra F L, H.IsCartanSubalgebra ∧ x ∈ H ∧ H ≤ B := by
  have : LieAlgebra.IsKilling F L := inferInstance
  let xB : B := ⟨x, hxB⟩
  obtain ⟨H_in_B, hHB_CSA, hxB_in⟩ := exists_cartan_ge_commuting_semisimple (F := F) {xB}
    (by simp) (by simpa using B.isSemisimple_ad_of_isSemisimple_ad (x := xB) hss)
  -- `B` contains a CSA `H₀` of `L` (by Theorem 16.4); by Theorem 16.2 inside `B`, `H_in_B` is `E(L; B)`-conjugate to `H₀`!
  have hcardL : (Module.finrank F L : Cardinal) ≤ Cardinal.mk F := by
    have : Infinite F := CharZero.infinite F
    exact Cardinal.natCast_le_aleph0.trans (Cardinal.infinite_iff.mp inferInstance)
  obtain ⟨H₀, hH₀_CSA⟩ := (theorem_15_3 (F := F) (L := L) hcardL).2
  have : H₀.IsCartanSubalgebra := hH₀_CSA
  obtain ⟨b₀⟩ := (IsKilling.rootSystem H₀).nonempty_base
  obtain ⟨σ, _, hσB⟩ := theorem_16_4 (TauCeti.borelSubalgebra H₀ b₀) B (isBorelSubalgebra_standard H₀ b₀) hB
  let H₁ := H₀.map (HumphreysCh1.autGroupToLieEquiv σ).toLieHom
  have hH₁_CSA : H₁.IsCartanSubalgebra :=
    (isCartanSubalgebra_map_equiv (HumphreysCh1.autGroupToLieEquiv σ) H₀).mp hH₀_CSA
  have hH₁_le_B : H₁ ≤ B := by
    rw [← hσB]; rintro _ ⟨u, hu, rfl⟩; exact ⟨u, TauCeti.le_borelSubalgebra H₀ b₀ hu, rfl⟩
  have hH₁_in_B : (H₁.comap B.incl).IsCartanSubalgebra :=
    isCartanSubalgebra_comap_of_le B H₁ hH₁_le_B hH₁_CSA
  have : LieAlgebra.IsSolvable B := hB.1
  obtain ⟨τB, hτB, hτB_eq⟩ := theorem_16_2 (H₁.comap B.incl) H_in_B hH₁_in_B hHB_CSA
  obtain ⟨τ, hτ_sub, hτ_res⟩ := elementaryAutSubgroup_restrict_surjective B hτB
  let H := H_in_B.map B.incl
  have hH_eq : H = H₁.map (HumphreysCh1.autGroupToLieEquiv τ).toLieHom := by
    ext y
    constructor
    · rintro ⟨⟨z, hzB⟩, hzH, rfl⟩
      have hz_map : (⟨z, hzB⟩ : B) ∈
          (H₁.comap B.incl).map (HumphreysCh1.autGroupToLieEquiv τB).toLieHom :=
        hτB_eq.symm ▸ hzH
      rcases hz_map with ⟨w, hw, hwz⟩
      refine ⟨w.1, hw, ?_⟩
      exact (hτ_res w).trans (congrArg Subtype.val hwz)
    · rintro ⟨w, hw, rfl⟩
      have hwB : w ∈ B := hH₁_le_B hw
      have hw_map : HumphreysCh1.autGroupToLieEquiv τB ⟨w, hwB⟩ ∈ H_in_B :=
        hτB_eq ▸ ⟨⟨w, hwB⟩, hw, rfl⟩
      exact ⟨HumphreysCh1.autGroupToLieEquiv τB ⟨w, hwB⟩, hw_map, (hτ_res ⟨w, hwB⟩).symm⟩
  have hH_CSA : H.IsCartanSubalgebra := by
    rw [hH_eq]
    exact (isCartanSubalgebra_map_equiv (HumphreysCh1.autGroupToLieEquiv τ) H₁).mp hH₁_CSA
  exact ⟨H, hH_CSA, ⟨xB, hxB_in (Set.mem_singleton _), rfl⟩, by rintro _ ⟨u, _, rfl⟩; exact u.2⟩

/-- **Exercise 16.5** (Humphreys p. 87): Let `L` be semisimple and `x ∈ L` be a semisimple element.
1. `x` is regular if and only if `x` lies in only finitely many Borel subalgebras of `L`.
2. When `x` is regular, letting `H = engel F x` be the unique Cartan subalgebra containing `x`,
   the Borel subalgebras containing `x` are precisely the standard Borels `B(H, b)` as `b` ranges
   over the bases of `IsKilling.rootSystem H`. -/
theorem exercise_16_5 {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    [LieAlgebra.HasTrivialRadical F L]
    {x : L} (hss : (ad F L x).IsSemisimple) :
    (IsRegularElem F x ↔
      Set.Finite {B : LieSubalgebra F L | IsBorelSubalgebra B ∧ x ∈ B}) ∧
    (∀ hreg : IsRegularElem F x,
      let H := LieSubalgebra.engel F x
      have : H.IsCartanSubalgebra := hreg
      {B : LieSubalgebra F L | IsBorelSubalgebra B ∧ x ∈ B} =
        Set.range (fun b : (IsKilling.rootSystem H).Base => TauCeti.borelSubalgebra H b)) := by
  classical
  have : LieAlgebra.IsKilling F L := inferInstance
  -- Part 2 (and forward direction of Part 1):
  have hchar : ∀ hreg : IsRegularElem F x,
      let H := LieSubalgebra.engel F x
      have : H.IsCartanSubalgebra := hreg
      {B : LieSubalgebra F L | IsBorelSubalgebra B ∧ x ∈ B} =
        Set.range (fun b : (IsKilling.rootSystem H).Base => TauCeti.borelSubalgebra H b) := by
    intro hreg
    let H := LieSubalgebra.engel F x
    have : H.IsCartanSubalgebra := hreg
    have hxH : x ∈ H := LieSubalgebra.self_mem_engel F x
    ext B
    constructor
    · rintro ⟨hB, hxB⟩
      obtain ⟨H', hH'_CSA, hxH', hH'B⟩ := exists_isCartanSubalgebra_mem_le_borel B hB hxB hss
      -- By Exercise 15.3, `H` is the UNIQUE CSA containing regular semisimple `x`, so `H' = H`!
      have hH'_eq : H' = H := by
        have : H'.IsCartanSubalgebra := hH'_CSA
        have hle : H' ≤ H := nilpotentSubalgebra_le_engel H' ⟨x, hxH'⟩
        apply le_antisymm hle
        intro y hy
        rw [← hH'_CSA.self_normalizing, LieSubalgebra.mem_normalizer_iff]
        intro t ht
        have hzero : ⁅y, t⁆ = 0 := congrArg Subtype.val
          (trivial_lie_zero H H ⟨y, hy⟩ ⟨t, hle ht⟩)
        rw [hzero]; exact H'.zero_mem
      have hHB : H ≤ B := hH'_eq ▸ hH'B
      obtain ⟨b, rfl⟩ := isStandardBorel_of_le H B hB hHB
      exact ⟨b, rfl⟩
    · rintro ⟨b, rfl⟩
      exact ⟨isBorelSubalgebra_standard H b, TauCeti.le_borelSubalgebra H b hxH⟩
  refine ⟨⟨fun hreg => ?_, fun hfin => ?_⟩, hchar⟩
  · -- Forward: `Set.range (borelSubalgebra H)` is finite because `(rootSystem H).Base` injects into `Finset H.root`!
    let H := LieSubalgebra.engel F x
    have : H.IsCartanSubalgebra := hreg
    rw [hchar hreg]
    have : Finite (IsKilling.rootSystem H).Base :=
      Finite.of_injective (fun b : (IsKilling.rootSystem H).Base => b.support)
        (fun b₁ b₂ h => RootPairing.Base.ext h)
    exact Set.finite_range _
  · -- Converse: if `x` is NOT regular, construct infinitely many distinct Borels `exp(ad (c • y))(B)` containing `x`!
    by_contra hnot_reg
    obtain ⟨H, hH_CSA, hxH⟩ := exists_cartan_ge_commuting_semisimple (F := F) {x} (by simp) (by simpa using hss)
    have : H.IsCartanSubalgebra := hH_CSA
    exact (infinite_borels_of_not_regular_cartan H ⟨x, hxH (Set.mem_singleton _)⟩ hnot_reg) hfin

end Ex16_5

/-! ## Exercise 16.6 (p. 88): Parabolic subalgebras -/

section Ex16_6

variable {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]

/-- Every parabolic subalgebra `P` of a semisimple Lie algebra `L` is **self-normalizing**
(`P.normalizer = P`, by Lemma 15.2B; Humphreys Exercise 16.6, p. 88). -/
theorem normalizer_eq_self_of_isParabolicSubalgebra {L : Type*} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] [LieAlgebra.HasTrivialRadical F L]
    (P : LieSubalgebra F L) (hP : IsParabolicSubalgebra P) :
    P.normalizer = P := by
  have : LieAlgebra.IsKilling F L := inferInstance
  obtain ⟨B, hB, hBP⟩ := hP
  have hcard : (Module.finrank F L : Cardinal) ≤ Cardinal.mk F := by
    have : Infinite F := CharZero.infinite F
    exact Cardinal.natCast_le_aleph0.trans (Cardinal.infinite_iff.mp inferInstance)
  obtain ⟨H₀, hH₀_CSA⟩ := (theorem_15_3 (F := F) (L := L) hcard).2
  have : H₀.IsCartanSubalgebra := hH₀_CSA
  obtain ⟨b₀⟩ := (IsKilling.rootSystem H₀).nonempty_base
  obtain ⟨σ, _, hσB⟩ := theorem_16_4 (TauCeti.borelSubalgebra H₀ b₀) B (isBorelSubalgebra_standard H₀ b₀) hB
  let H := H₀.map (HumphreysCh1.autGroupToLieEquiv σ).toLieHom
  have hH_CSA : H.IsCartanSubalgebra :=
    (isCartanSubalgebra_map_equiv (HumphreysCh1.autGroupToLieEquiv σ) H₀).mp hH₀_CSA
  have hHP : H ≤ P := fun y hy => hBP (hσB ▸ by
    rcases hy with ⟨u, hu, rfl⟩; exact ⟨u, TauCeti.le_borelSubalgebra H₀ b₀ hu, rfl⟩)
  obtain ⟨⟨y, hy⟩, -⟩ := ((theorem_15_3 hcard).1 H).mp hH_CSA
  exact (lemma_15_2B P).1 y (hy ▸ hHP)

/-- **Exercise 16.6** (Humphreys p. 88): Let `L` be semisimple, `H` a CSA, `b` a base of `Φ`,
and `B = B(b) = borelSubalgebra H b`.
* **(a)** For every `Δ' ⊆ b.support`, `B ≤ P(Δ')` and hence `P(Δ')` is a parabolic subalgebra.
* **(b)** Every parabolic subalgebra `P` containing `B` has the form `P = P(Δ')` for some
  `Δ' ⊆ b.support`.
* **(c)** Every parabolic subalgebra `P` of `L` is conjugate under `ℰ(L)` to `P(Δ')` for some
  `Δ' ⊆ b.support`. -/
theorem exercise_16_6 {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    [LieAlgebra.HasTrivialRadical F L]
    (H : LieSubalgebra F L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L]
    (b : (IsKilling.rootSystem H).Base) :
    (∀ Δ' : Set H.root, Δ' ⊆ (b.support : Set H.root) →
      TauCeti.borelSubalgebra H b ≤ standardParabolic H b Δ' ∧
      IsParabolicSubalgebra (standardParabolic H b Δ')) ∧
    (∀ P : LieSubalgebra F L, TauCeti.borelSubalgebra H b ≤ P →
      ∃ Δ' : Set H.root, Δ' ⊆ (b.support : Set H.root) ∧ P = standardParabolic H b Δ') ∧
    (∀ P : LieSubalgebra F L, IsParabolicSubalgebra P →
      ∃ σ ∈ elementaryAutGroup F L, ∃ Δ' : Set H.root, Δ' ⊆ (b.support : Set H.root) ∧
        P.map (HumphreysCh1.autGroupToLieEquiv σ).toLieHom = standardParabolic H b Δ') := by
  classical
  have : LieAlgebra.IsKilling F L := inferInstance
  obtain ⟨hpart_a, hpart_b⟩ := standardParabolic_classification H b
  -- Part (c): Conjugate the Borel inside `P` to `B(b)` via Theorem 16.4, then apply Part (b)!
  refine ⟨hpart_a, hpart_b, fun P ⟨B', hB', hB'P⟩ => ?_⟩
  obtain ⟨σ, hσ, hσB'⟩ := theorem_16_4 B' (TauCeti.borelSubalgebra H b) hB' (isBorelSubalgebra_standard H b)
  have hB_le_σP : TauCeti.borelSubalgebra H b ≤
      P.map (HumphreysCh1.autGroupToLieEquiv σ).toLieHom := by
    rw [← hσB']
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨u, hB'P hu, rfl⟩
  obtain ⟨Δ', hΔ'_sub, hP_eq⟩ := hpart_b _ hB_le_σP
  exact ⟨σ, hσ, Δ', hΔ'_sub, hP_eq⟩

end Ex16_6

/-! ## Exercise 16.8 (p. 88): The intersection of two Borels contains a Cartan -/

/-- **Exercise 16.8**. For two Borels of a semisimple algebra, their intersection
contains a Cartan of the ambient algebra. We also record parts (a)–(e) of the proof
outline, with the nilpotent ideals characterized by Killing orthogonality. -/
theorem exercise_16_8 {F L : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [LieAlgebra.IsKilling F L]
    (B B' : LieSubalgebra F L) (hB : IsBorelSubalgebra B) (hB' : IsBorelSubalgebra B') :
    let N := killingOrth B.toSubmodule
    let N' := killingOrth B'.toSubmodule
    let A := B ⊓ B'
    (∀ x, x ∈ N ↔ x ∈ B ∧ IsNilpotent (ad F L x)) ∧
    (∀ x, x ∈ N' ↔ x ∈ B' ∧ IsNilpotent (ad F L x)) ∧
    B.toSubmodule = N ⊔ A.toSubmodule ∧
    (∀ s n : L, s+n ∈ A → (ad F L s).IsSemisimple → IsNilpotent (ad F L n) →
      ⁅s,n⁆ = 0 → s ∈ A ∧ n ∈ A) ∧
    ∃ T : LieSubalgebra F L, T.IsCartanSubalgebra ∧ T ≤ A ∧ B.toSubmodule = N ⊔ T.toSubmodule ∧
      ∀ U : Submodule F L, U ⊔ (A.toSubmodule ⊓ N) = A.toSubmodule →
        Disjoint U (A.toSubmodule ⊓ N) → (∀ t ∈ T, ∀ u ∈ U, ⁅t,u⁆ ∈ U) → U = T.toSubmodule :=
  exercise_16_8_of_borel_conjugacy (fun K K' hK hK' => by
    obtain ⟨σ,_,hσ⟩ := theorem_16_4 K K' hK hK'
    exact ⟨HumphreysCh1.autGroupToLieEquiv σ,hσ⟩) B B' hB hB'

end HumphreysCh4
