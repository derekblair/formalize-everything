/-
Copyright (c) 2026 Formalize Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Humphreys.Ch4.BorelConjugacyLemmas16
import Humphreys.Ch4.JordanParts16
import Humphreys.Ch4.SolvableBrackets16
import Mathlib.Algebra.Lie.CartanCriterion

/-! # Winter's conjugacy theorem for Borel subalgebras (Humphreys §16.4) -/

open scoped Cardinal
open LieAlgebra LieSubalgebra LieModule Module Submodule
noncomputable section
namespace HumphreysCh4
variable {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]

/-- For a nilpotent adjoint action, a proper subalgebra misses an element whose brackets all lie in that subspace. -/
private lemma exists_lie_mem_of_nilpotent_action {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (N T W : LieSubalgebra R L) (hNW : N ≤ W) (hTW : T < W) (hN : LieModule.IsNilpotent N L) :
    ∃ y ∈ W, y ∉ T ∧ ∀ x ∈ N, ⁅x, y⁆ ∈ T := by
  classical
  let P (i : ℕ) := ∀ w ∈ W, w ∈ LieModule.lowerCentralSeries R N L i → w ∈ T
  obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff R N L).mp hN
  have hex : ∃ i, P i := ⟨k, fun w _ hw => by rw [hk, LieSubmodule.mem_bot] at hw; simp [hw]⟩
  have hzero : ¬ P 0 := fun h => hTW.not_ge fun w hw => h w hw (by simp)
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hex ≠ 0 from
    fun h => hzero (h ▸ Nat.find_spec hex))
  have hprev : ¬ P i := Nat.find_min hex (by omega)
  simp only [P, not_forall] at hprev
  obtain ⟨y, hyW, hy, hyT⟩ := hprev
  refine ⟨y, hyW, hyT, fun x hx => ?_⟩
  have hnext : P (Nat.find hex) := Nat.find_spec hex
  rw [hi] at hnext
  apply hnext _ (W.lie_mem (hNW hx) hyW)
  rw [LieModule.lowerCentralSeries_succ]
  exact LieSubmodule.lie_mem_lie (by trivial : (⟨x, hx⟩ : N) ∈ (⊤ : LieIdeal R N)) hy

/-- A nonzero solvable subalgebra of a Lie algebra with trivial radical
has a proper normalizer. -/
private lemma normalizer_lt_top_of_solvable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (N : LieSubalgebra F L) (hN : LieAlgebra.IsSolvable N)
    (hrad : LieAlgebra.radical F L = ⊥) (hne : N ≠ ⊥) : N.normalizer < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro ht
  let I : LieIdeal F L := { N.toSubmodule with
    lie_mem := fun {x y} hy => by
      have hx : x ∈ N.normalizer := by rw [ht]; trivial
      exact (LieSubalgebra.mem_normalizer_iff _ _).mp hx y hy }
  have hI : LieAlgebra.IsSolvable I := hN
  have hle : I ≤ LieAlgebra.radical F L := le_sSup (s := {J : LieIdeal F L | LieAlgebra.IsSolvable J}) hI
  rw [hrad] at hle
  apply hne
  exact LieSubalgebra.toSubmodule_injective (congrArg LieSubmodule.toSubmodule (le_bot_iff.mp hle))

private theorem isSolvable_comap_incl {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    (B K : LieSubalgebra F L) (hB : LieAlgebra.IsSolvable B) : LieAlgebra.IsSolvable (B.comap K.incl) := by
  let f : B.comap K.incl →ₗ⁅F⁆ B :=
    { toFun x := ⟨x.1.1, x.2⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      map_lie' := rfl }
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun b : B => (b : L)) h))
  exact hf.lieAlgebra_isSolvable

/-- Winter's induction step through a common proper subalgebra. Conjugating the
two intersections inside that subalgebra strictly increases their dimensions. -/
private theorem conjugate_borels_of_intersection_step {L : Type*} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L]
    (B B' K : LieSubalgebra F L) (hB : IsBorelSubalgebra B) (hB' : IsBorelSubalgebra B')
    (hBK : B ⊓ B' < B ⊓ K) (hB'K : B ⊓ B' < B' ⊓ K)
    (hK : ∀ C C' : LieSubalgebra F K, IsBorelSubalgebra C → IsBorelSubalgebra C' →
      ∃ σ ∈ elementaryAutGroup F K, C.map (HumphreysCh1.autGroupToLieEquiv σ).toLieHom = C')
    (hind : ∀ D : LieSubalgebra F L, IsBorelSubalgebra D →
      finrank F ↥(B ⊓ B') < finrank F ↥(B ⊓ D) →
      ∃ σ ∈ elementaryAutGroup F L, B.map (HumphreysCh1.autGroupToLieEquiv σ).toLieHom = D) :
    ∃ σ ∈ elementaryAutGroup F L, B.map (HumphreysCh1.autGroupToLieEquiv σ).toLieHom = B' := by
  have := isSolvable_comap_incl B K hB.1
  have := isSolvable_comap_incl B' K hB'.1
  obtain ⟨C, hC, hBK_le_C⟩ := exists_isBorelSubalgebra_ge (B.comap K.incl)
  obtain ⟨C', hC', hB'K_le_C'⟩ := exists_isBorelSubalgebra_ge (B'.comap K.incl)
  obtain ⟨σ', hσ', hσ'_eq⟩ := hK C' C hC' hC
  obtain ⟨σ, hσK, hσres⟩ := elementaryAutSubgroup_restrict_surjective K hσ'
  have hσ := elementaryAutSubgroup_le K hσK
  have : LieAlgebra.IsSolvable (C.map K.incl) :=
    (LieAlgebra.solvable_iff_equiv_solvable (C.equivMapOfInjective K.incl Subtype.val_injective)).mp hC.1
  obtain ⟨D, hD, hCD⟩ := exists_isBorelSubalgebra_ge (C.map K.incl)
  have hBKD : B ⊓ K ≤ B ⊓ D := le_inf inf_le_left fun x hx =>
    hCD ⟨⟨x, hx.2⟩, hBK_le_C hx.1, rfl⟩
  have hdimD := Submodule.finrank_lt_finrank_of_lt (show (B ⊓ B' : LieSubalgebra F L).toSubmodule < (B ⊓ D : LieSubalgebra F L).toSubmodule
    from hBK.trans_le hBKD)
  obtain ⟨τ', hτ', hτ'eq⟩ := hind D hD hdimD
  let τ := τ'⁻¹
  have hτ : τ ∈ elementaryAutGroup F L := inv_mem hτ'
  have hτD : D.map (HumphreysCh1.autGroupToLieEquiv τ).toLieHom = B :=
    (map_autGroup_inv_eq_iff D B τ').mpr hτ'eq.symm
  let D' := B'.map (HumphreysCh1.autGroupToLieEquiv (τ * σ)).toLieHom
  have hD' : IsBorelSubalgebra D' := isBorelSubalgebra_map_equiv _ hB'
  have hσC' : (C'.map K.incl).map (HumphreysCh1.autGroupToLieEquiv σ).toLieHom ≤ D := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    change HumphreysCh1.autGroupToLieEquiv σ x.1 ∈ D
    rw [hσres]
    refine hCD ⟨HumphreysCh1.autGroupToLieEquiv σ' x, ?_, rfl⟩
    rw [← hσ'_eq]; exact ⟨x, hx, rfl⟩
  have hle : (B' ⊓ K).map (HumphreysCh1.autGroupToLieEquiv (τ * σ)).toLieHom ≤ B ⊓ D' := by
    refine le_inf ?_ (Submodule.map_mono inf_le_left)
    rw [map_autGroup_mul, ← hτD]
    apply Submodule.map_mono
    refine le_trans (Submodule.map_mono ?_) hσC'
    intro x hx; exact ⟨⟨x, hx.2⟩, hB'K_le_C' hx.1, rfl⟩
  have hdim : finrank F ↥(B ⊓ B') < finrank F ↥(B ⊓ D') := calc
    _ < finrank F ↥(B' ⊓ K) := Submodule.finrank_lt_finrank_of_lt hB'K
    _ = _ := (finrank_map_autGroup (B' ⊓ K) (τ * σ)).symm
    _ ≤ _ := Submodule.finrank_mono hle
  obtain ⟨ρ, hρ, hρeq⟩ := hind D' hD' hdim
  refine ⟨(τ * σ)⁻¹ * ρ, mul_mem (inv_mem (mul_mem hτ hσ)) hρ, ?_⟩
  rw [map_autGroup_mul, hρeq]
  exact (map_autGroup_inv_eq_iff D' B' (τ * σ)).mpr rfl

private theorem conjugate_borels_of_inf_le_cartan {L : Type*} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] [LieAlgebra.IsKilling F L]
    (H : LieSubalgebra F L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L]
    (b : (IsKilling.rootSystem H).Base) (W : LieSubalgebra F L) (hW : IsBorelSubalgebra W)
    (hT : TauCeti.borelSubalgebra H b ⊓ W ≤ H) (hne : TauCeti.borelSubalgebra H b ⊓ W ≠ ⊥)
    (hK : ∀ K : LieSubalgebra F L, K < ⊤ →
      ∀ C C' : LieSubalgebra F K, IsBorelSubalgebra C → IsBorelSubalgebra C' →
        ∃ σ ∈ elementaryAutGroup F K, C.map (HumphreysCh1.autGroupToLieEquiv σ).toLieHom = C')
    (hind : ∀ (b' : (IsKilling.rootSystem H).Base) (D : LieSubalgebra F L), IsBorelSubalgebra D →
      finrank F ↥(TauCeti.borelSubalgebra H b ⊓ W) < finrank F ↥(TauCeti.borelSubalgebra H b' ⊓ D) →
      ∃ σ ∈ elementaryAutGroup F L,
        (TauCeti.borelSubalgebra H b').map (HumphreysCh1.autGroupToLieEquiv σ).toLieHom = D) :
    ∃ σ ∈ elementaryAutGroup F L,
      (TauCeti.borelSubalgebra H b).map (HumphreysCh1.autGroupToLieEquiv σ).toLieHom = W := by
  classical
  let B := TauCeti.borelSubalgebra H b
  let T := B ⊓ W
  have hB : IsBorelSubalgebra B := isBorelSubalgebra_standard H b
  by_cases hWB : W ≤ B
  · exact ⟨1, one_mem _, (map_autGroup_one _).trans (hW.2 B hB.1 hWB).symm⟩
  have hTW : T < W := lt_of_le_of_ne inf_le_right fun he => hWB (he.ge.trans inf_le_left)
  by_cases hc : ∀ t ∈ T, ∀ u ∈ W, ⁅t, u⁆ = 0
  · have hWH (he : T = H) : W ≤ H := by
      intro w hw
      rw [← (inferInstance : H.IsCartanSubalgebra).self_normalizing, LieSubalgebra.mem_normalizer_iff']
      intro x hx
      exact (hc x (he.ge hx) w hw) ▸ H.zero_mem
    have hTH : T < H := lt_of_le_of_ne hT fun he => hWB ((hWH he).trans (TauCeti.le_borelSubalgebra H b))
    have := hB.1
    have hTsol : LieAlgebra.IsSolvable T := (LieSubalgebra.inclusion_injective
      (show T ≤ B from inf_le_left)).lieAlgebra_isSolvable
    have hNT := normalizer_lt_top_of_solvable T hTsol (LieAlgebra.radical_eq_bot) hne
    have hHN : H ≤ T.normalizer := by
      intro h hh
      apply (LieSubalgebra.mem_normalizer_iff _ _).mpr
      intro x hx
      rw [LieSubalgebra.lie_eq_zero_of_mem hh (hT hx)]
      exact T.zero_mem
    have hWN : W ≤ T.normalizer := by
      intro w hw
      apply (LieSubalgebra.mem_normalizer_iff' _ _).mpr
      intro x hx; rw [hc x hx w hw]; exact T.zero_mem
    apply conjugate_borels_of_intersection_step B W T.normalizer hB hW
      (hTH.trans_le (le_inf (TauCeti.le_borelSubalgebra H b) hHN))
      (by rw [inf_eq_left.mpr hWN]; exact hTW) (hK _ hNT) (hind b)
  · push Not at hc
    obtain ⟨t, ht, u, hu, htu⟩ := hc
    obtain ⟨b', hb'⟩ := exists_standardBorel_inf_lt_of_bracket_ne_zero H W (hT ht) ht.2 hu htu
    have hlt : T < TauCeti.borelSubalgebra H b' ⊓ W := (le_inf hT inf_le_right).trans_lt hb'
    obtain ⟨σ, hσ, he⟩ := hind b' W hW (Submodule.finrank_lt_finrank_of_lt hlt)
    obtain ⟨τ, hτ, hτeq⟩ := (lemma_16_3C H).2 b b'
    exact ⟨σ * τ, mul_mem hσ hτ, by rw [map_autGroup_mul, hτeq, he]⟩

set_option maxHeartbeats 800000 in
/-- **Theorem 16.4 (Winter's Conjugacy Theorem for Borel subalgebras)** (Humphreys §16.4, pp. 84–86):
Let `L` be an arbitrary finite-dimensional Lie algebra over an algebraically closed field `F` of
characteristic `0`. Any two Borel subalgebras `B, B'` of `L` are conjugate under `E(L)`. -/
theorem theorem_16_4 {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    (B B' : LieSubalgebra F L) (hB : IsBorelSubalgebra B) (hB' : IsBorelSubalgebra B') :
    ∃ σ ∈ elementaryAutGroup F L,
      B.map (HumphreysCh1.autGroupToLieEquiv σ).toLieHom = B' := by
  classical
  -- First induct on the dimension of the ambient algebra.
  suffices ∀ (n : ℕ) (M : Type _) [LieRing M] [LieAlgebra F M] [FiniteDimensional F M],
      Module.finrank F M = n →
      ∀ (B₁ B₂ : LieSubalgebra F M), IsBorelSubalgebra B₁ → IsBorelSubalgebra B₂ →
      ∃ σ ∈ elementaryAutGroup F M,
        B₁.map (HumphreysCh1.autGroupToLieEquiv σ).toLieHom = B₂ from
    this (Module.finrank F L) L rfl B B' hB hB'
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih_dim =>
    intro M _ _ _ hdim B₁ B₂ hB₁ hB₂
    -- Lift a conjugating automorphism from the radical quotient.
    by_cases hrad : LieAlgebra.radical F M ≠ ⊥
    · let R := LieAlgebra.radical F M
      let M' := M ⧸ R
      let φ : M →ₗ⁅F⁆ M' := R.mkQ
      have hφ : Function.Surjective φ := R.surjective_mkQ
      have hR_pos : 0 < Module.finrank F R :=
        Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr
          (fun h => hrad (LieSubmodule.toSubmodule_injective h)))
      have hM'_lt : Module.finrank F M' < n := by
        have hsum := Submodule.finrank_quotient_add_finrank R.toSubmodule
        change Module.finrank F M' + Module.finrank F R = Module.finrank F M at hsum
        omega
      obtain ⟨hR_le, e, he_map, he_comap⟩ := lemma_16_3B (F := F) (L := M)
      have hB₁' : IsBorelSubalgebra (B₁.map φ) := he_map ⟨B₁, hB₁⟩ ▸ (e ⟨B₁, hB₁⟩).2
      have hB₂' : IsBorelSubalgebra (B₂.map φ) := he_map ⟨B₂, hB₂⟩ ▸ (e ⟨B₂, hB₂⟩).2
      obtain ⟨σ', hσ', hσ'_eq⟩ := ih_dim (Module.finrank F M') hM'_lt M' rfl _ _ hB₁' hB₂'
      exact conjugate_borels_of_conjugate_mod_radical B₁ B₂ hB₁ hB₂ hσ' hσ'_eq
    · -- A trivial radical gives a nondegenerate Killing form in characteristic zero.
      push Not at hrad
      have : LieAlgebra.HasTrivialRadical F M := ⟨hrad⟩
      have : LieAlgebra.IsKilling F M := inferInstance
      by_cases hdim0 : Module.finrank F M = 0
      · have : Subsingleton M := Module.finrank_zero_iff.mp hdim0
        exact ⟨1, one_mem _, by ext x; simp [Subsingleton.elim x 0]⟩
      have hMpos : 0 < Module.finrank F M := Nat.pos_of_ne_zero hdim0
      -- For a nonzero intersection, induct on its codimension in the ambient algebra.
      have hpart1 : ∀ (d : ℕ)
          (H : LieSubalgebra F M) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H M]
          (b : (IsKilling.rootSystem H).Base) (B' : LieSubalgebra F M),
          IsBorelSubalgebra B' →
          TauCeti.borelSubalgebra H b ⊓ B' ≠ ⊥ →
          Module.finrank F M - Module.finrank F ↥(TauCeti.borelSubalgebra H b ⊓ B') = d →
          ∃ σ ∈ elementaryAutGroup F M,
            (TauCeti.borelSubalgebra H b).map (HumphreysCh1.autGroupToLieEquiv σ).toLieHom = B' := by
        intro d
        induction d using Nat.strong_induction_on with
        | ind d ih_codim =>
          intro H _ _ b B' hB' hne_bot hd
          let B := TauCeti.borelSubalgebra H b
          let N := TauCeti.positiveNilradical H b
          have hB_borel : IsBorelSubalgebra B := (lemma_16_3C H).1 b
          by_cases hBB' : B ⊓ B' = B
          · have hle : B ≤ B' := inf_eq_left.mp hBB'
            exact ⟨1, one_mem _, (map_autGroup_one _).trans (hB_borel.2 B' hB'.1 hle)⟩
          have hBB'_lt_B : B ⊓ B' < B := lt_of_le_of_ne inf_le_left hBB'
          have hBB'_lt_B' : B ⊓ B' < B' := lt_of_le_of_ne inf_le_right fun heq => by
            have hle : B' ≤ B := inf_eq_right.mp heq
            exact hBB' (by rw [hB'.2 B hB_borel.1 hle, inf_idem])
          let N' : LieSubalgebra F M := (B ⊓ B') ⊓ N
          by_cases hN'_ne : N' ≠ ⊥
          · -- The normalizer of the nilpotent intersection enlarges both intersections.
            let K : LieSubalgebra F M := N'.normalizer
            have hN'_nil_mod : LieModule.IsNilpotent N' M := by
              have hN_mod := (isNilpotent_positiveNilradical H b).1
              rw [LieModule.isNilpotent_iff_forall' (R := F)] at hN_mod ⊢
              intro x; exact hN_mod ⟨x.1, x.2.2⟩
            have : LieAlgebra.IsSolvable B := hB_borel.1
            have hN'B : N' ≤ B := inf_le_left.trans inf_le_left
            have hN'_sol : LieAlgebra.IsSolvable N' :=
              (LieSubalgebra.inclusion_injective hN'B).lieAlgebra_isSolvable
            have hK_lt_top := normalizer_lt_top_of_solvable N' hN'_sol hrad hN'_ne
            have hK_dim_lt : Module.finrank F K < n := by
              rw [← hdim]
              exact Submodule.finrank_lt (fun h => hK_lt_top.ne (LieSubalgebra.toSubmodule_injective h))
            have hBB'_le_K : B ⊓ B' ≤ K := by
              intro y hy
              apply (LieSubalgebra.mem_normalizer_iff _ _).mpr
              intro x hx
              exact ⟨(B ⊓ B' : LieSubalgebra F M).lie_mem hy hx.1,
                TauCeti.lie_mem_positiveNilradical_of_mem_borelSubalgebra_of_mem_borelSubalgebra
                  H b hy.1 hx.1.1⟩
            have hstrict_norm (W : LieSubalgebra F M) (hlt : B ⊓ B' < W)
                (hW_der : ∀ u v : W, IsNilpotent (ad F M ⁅u.1, v.1⁆)) : B ⊓ B' < W ⊓ K := by
              obtain ⟨y, hyW, hyT, hy⟩ := exists_lie_mem_of_nilpotent_action N' (B ⊓ B') W
                (inf_le_left.trans hlt.le) hlt hN'_nil_mod
              have hyK : y ∈ K := by
                apply (LieSubalgebra.mem_normalizer_iff' _ _).mpr
                intro x hx
                have hxy := hy x hx
                exact ⟨hxy, (isNilpotent_ad_iff_mem_positiveNilradical H b hxy.1).mp
                  (hW_der ⟨x, hlt.le hx.1⟩ ⟨y, hyW⟩)⟩
              exact lt_of_le_of_ne (le_inf hlt.le hBB'_le_K) (fun he => hyT (he.ge ⟨hyW, hyK⟩))
            have hBB'_lt_BK : B ⊓ B' < B ⊓ K := hstrict_norm B hBB'_lt_B fun u v =>
              (isNilpotent_ad_iff_mem_positiveNilradical H b
                (B.lie_mem u.2 v.2)).mpr
                (TauCeti.lie_mem_positiveNilradical_of_mem_borelSubalgebra_of_mem_borelSubalgebra H b u.2 v.2)
            have hBB'_lt_B'K := hstrict_norm B' hBB'_lt_B' (solvable_ad_bracket_nilpotent B' hB'.1)
            apply conjugate_borels_of_intersection_step B B' K hB_borel hB'
              hBB'_lt_BK hBB'_lt_B'K (ih_dim _ hK_dim_lt K rfl)
            intro D hD hTD
            have hdpos : B ⊓ D ≠ ⊥ := by
              intro hz
              rw [hz, show Module.finrank F ↥(⊥ : LieSubalgebra F M) = 0 from finrank_bot F M] at hTD
              omega
            have hbound := Submodule.finrank_le (B ⊓ D : LieSubalgebra F M).toSubmodule
            change Module.finrank F ↥(B ⊓ D) ≤ Module.finrank F M at hbound
            apply ih_codim _ _ H b D hD hdpos rfl
            change Module.finrank F M - Module.finrank F ↥(B ⊓ D) < d
            change Module.finrank F M - Module.finrank F ↥(B ⊓ B') = d at hd
            omega
          · -- The vanishing nilpotent intersection makes the common subalgebra toral.
            push Not at hN'_ne
            let T : LieSubalgebra F M := B ⊓ B'
            have hTss (t : T) : (ad F M t.1).IsSemisimple := by
              obtain ⟨u, v, hu, hv, huv, ht⟩ := exists_jordan_parts (F := F) t.1
              have hvB := (jordan_parts_mem_self_normalizing B (lemma_16_3A hB_borel)
                (ht ▸ t.2.1) hu hv huv).2
              have hvB' := (jordan_parts_mem_self_normalizing B' (lemma_16_3A hB')
                (ht ▸ t.2.2) hu hv huv).2
              have hvJ : v ∈ N' := ⟨⟨hvB,hvB'⟩, (isNilpotent_ad_iff_mem_positiveNilradical H b hvB).mp hv⟩
              rw [hN'_ne, LieSubalgebra.mem_bot] at hvJ
              simpa [ht, hvJ] using hu
            let S : Set B := {x | x.1 ∈ T}
            have hcS (x : B) (hx : x ∈ S) (y : B) (hy : y ∈ S) : ⁅x,y⁆ = 0 := by
              have hmem : ⁅x.1,y.1⁆ ∈ N' := ⟨T.lie_mem hx hy,
                TauCeti.lie_mem_positiveNilradical_of_mem_borelSubalgebra_of_mem_borelSubalgebra H b x.2 y.2⟩
              rw [hN'_ne, LieSubalgebra.mem_bot] at hmem
              exact Subtype.ext hmem
            have hsS (x : B) (hx : x ∈ S) : (ad F B x).IsSemisimple := by
              have hstable (y : M) (hy : y ∈ B.toSubmodule) : ad F M x.1 y ∈ B.toSubmodule :=
                B.lie_mem x.2 hy
              exact (hTss ⟨x.1,hx⟩).restrict hstable
            obtain ⟨C, hC, hTC⟩ := exists_cartan_ge_commuting_semisimple S hcS hsS
            have : LieAlgebra.IsSolvable B := hB_borel.1
            have hHB := TauCeti.le_borelSubalgebra H b
            obtain ⟨η', hη', hη'_eq⟩ := theorem_16_2 C (H.comap B.incl) hC
              (isCartanSubalgebra_comap_of_le B H hHB inferInstance)
            obtain ⟨η, hηB, hη_res⟩ := elementaryAutSubgroup_restrict_surjective B hη'
            have hη := elementaryAutSubgroup_le B hηB
            have hηB_stab := elementaryAutSubgroup_stabilizes B hηB
            -- Conjugate inside the solvable standard Borel to place the intersection in its Cartan.
            let B₁' := B'.map (HumphreysCh1.autGroupToLieEquiv η).toLieHom
            have hB₁'_borel : IsBorelSubalgebra B₁' :=
              isBorelSubalgebra_map_equiv (HumphreysCh1.autGroupToLieEquiv η) hB'
            let T₁ := B ⊓ B₁'
            have hT₁_eq : T.map (HumphreysCh1.autGroupToLieEquiv η).toLieHom = T₁ := by
              rw [map_autGroup_inf, hηB_stab]
            have hT₁_le_H : T₁ ≤ H := by
              rw [← hT₁_eq]
              rintro _ ⟨t, ht, rfl⟩
              change (HumphreysCh1.autGroupToLieEquiv η) (⟨t, ht.1⟩ : B) ∈ H
              rw [hη_res]
              have hmem : HumphreysCh1.autGroupToLieEquiv η' ⟨t, ht.1⟩ ∈ H.comap B.incl := by
                rw [← hη'_eq]; exact ⟨⟨t, ht.1⟩, hTC (show (⟨t, ht.1⟩ : B) ∈ S from ht), rfl⟩
              exact hmem
            have hT₁_dim : Module.finrank F T₁ = Module.finrank F T := by
              rw [← hT₁_eq]; exact finrank_map_autGroup T η
            have hT₁_ne : T₁ ≠ ⊥ := fun h0 => by
              have : Module.finrank F T = 0 := by rw [← hT₁_dim, h0]; exact finrank_bot F M
              exact hne_bot (LieSubalgebra.toSubmodule_injective (Submodule.finrank_eq_zero.mp this))
            suffices ∃ σ₁ ∈ elementaryAutGroup F M,
                B.map (HumphreysCh1.autGroupToLieEquiv σ₁).toLieHom = B₁' by
              rcases this with ⟨σ₁, hσ₁, hσ₁_eq⟩
              refine ⟨η⁻¹ * σ₁, mul_mem (inv_mem hη) hσ₁, ?_⟩
              rw [map_autGroup_mul, hσ₁_eq]
              exact (map_autGroup_inv_eq_iff B₁' B' η).mpr rfl
            apply conjugate_borels_of_inf_le_cartan H b B₁' hB₁'_borel hT₁_le_H hT₁_ne
            · intro K hK
              apply ih_dim (Module.finrank F K) _ K rfl
              rw [← hdim]
              exact Submodule.finrank_lt (fun hk => hK.ne (LieSubalgebra.toSubmodule_injective hk))
            · intro b' D hD hbig
              have hDne : TauCeti.borelSubalgebra H b' ⊓ D ≠ ⊥ := by
                intro h0
                rw [h0, show Module.finrank F ↥(⊥ : LieSubalgebra F M) = 0 from finrank_bot F M] at hbig
                omega
              have hbound := Submodule.finrank_le
                (TauCeti.borelSubalgebra H b' ⊓ D : LieSubalgebra F M).toSubmodule
              change Module.finrank F ↥(TauCeti.borelSubalgebra H b' ⊓ D) ≤ Module.finrank F M at hbound
              apply ih_codim _ _ H b' D hD hDne rfl
              change Module.finrank F T₁ < _ at hbig
              change Module.finrank F M - Module.finrank F T = d at hd
              omega
      -- Every Borel meets some standard Borel at a nonzero semisimple element.
      have hcardM : (Module.finrank F M : Cardinal) ≤ #F :=
        Cardinal.natCast_le_aleph0.trans (Cardinal.infinite_iff.mp inferInstance)
      obtain ⟨H₀, hH₀_CSA⟩ := (theorem_15_3 hcardM).2
      have : H₀.IsCartanSubalgebra := hH₀_CSA
      obtain ⟨b₀⟩ := (IsKilling.rootSystem H₀).nonempty_base
      let B₀ := TauCeti.borelSubalgebra H₀ b₀
      have hconj_B₀ : ∀ (B' : LieSubalgebra F M), IsBorelSubalgebra B' →
          ∃ σ ∈ elementaryAutGroup F M,
            B₀.map (HumphreysCh1.autGroupToLieEquiv σ).toLieHom = B' := by
        intro B' hB'
        by_cases hne : B₀ ⊓ B' ≠ ⊥
        · exact hpart1 _ H₀ b₀ B' hB' hne rfl
        · push Not at hne
          -- Disjointness contradicts the strict half-dimension bound once conjugacy is known.
          have hsum_le : Module.finrank F B₀ + Module.finrank F B' ≤ Module.finrank F M := by
            have h := Submodule.finrank_sup_add_finrank_inf_eq B₀.toSubmodule B'.toSubmodule
            have hinf0 : Module.finrank F (B₀.toSubmodule ⊓ B'.toSubmodule : Submodule F M) = 0 := by
              have : B₀.toSubmodule ⊓ B'.toSubmodule = ⊥ := congrArg LieSubalgebra.toSubmodule hne
              rw [this, finrank_bot]
            have hle : Module.finrank F (B₀.toSubmodule ⊔ B'.toSubmodule : Submodule F M) ≤
                Module.finrank F M := Submodule.finrank_le _
            rw [hinf0, add_zero] at h
            exact h.ge.trans hle
          have hB₀_big : Module.finrank F M < 2 * Module.finrank F B₀ :=
            finrank_lt_two_mul_borelSubalgebra H₀ b₀ hMpos
          have hex : ∃ s ∈ B', s ≠ 0 ∧ (ad F M s).IsSemisimple := by
            by_contra! hall
            have hnil (x : B') : IsNilpotent (ad F M x.1) := by
              obtain ⟨s, y, hs, hy, hsy, hx⟩ := exists_jordan_parts (F := F) x.1
              have hsB := (jordan_parts_mem_self_normalizing B' (lemma_16_3A hB')
                (hx ▸ x.2) hs hy hsy).1
              have hs0 : s = 0 := by by_contra hn; exact hall s hsB hn hs
              simpa [hx, hs0] using hy
            have hBnil : LieRing.IsNilpotent B' := by
              rw [LieAlgebra.isNilpotent_iff_forall (R := F)]
              intro x; obtain ⟨k, hk⟩ := hnil x
              refine ⟨k, ?_⟩
              ext y
              exact (LieSubalgebra.coe_ad_pow F M B' x y k).trans (by rw [hk]; rfl)
            have : B'.IsCartanSubalgebra := ⟨hBnil, lemma_16_3A hB'⟩
            have hBbot : B' = ⊥ := by
              apply eq_bot_iff.mpr
              intro x hx
              exact (LieSubalgebra.mem_bot x).mpr (by
                by_contra hn
                exact hall x hx hn (IsKilling.isSemisimple_ad_of_mem_isCartanSubalgebra hx))
            have hle : B' ≤ B₀ := hBbot.le.trans bot_le
            have heq := hB'.2 B₀ ((lemma_16_3C H₀).1 b₀).1 hle
            have hdim0 : Module.finrank F B₀ = 0 := by rw [← heq, hBbot]; exact finrank_bot F M
            omega
          obtain ⟨s, hsB, hs0, hss⟩ := hex
          obtain ⟨H₁, hH₁, hSH⟩ := exists_cartan_ge_commuting_semisimple ({s} : Set M)
            (by simp) (by simpa)
          have : H₁.IsCartanSubalgebra := hH₁
          obtain ⟨b₁⟩ := (IsKilling.rootSystem H₁).nonempty_base
          let B'' := TauCeti.borelSubalgebra H₁ b₁
          have hinf_ne : B'' ⊓ B' ≠ ⊥ := fun he => hs0 ((LieSubalgebra.mem_bot s).mp
            (he.le (show s ∈ B'' ⊓ B' from ⟨TauCeti.le_borelSubalgebra H₁ b₁ (hSH (by simp)), hsB⟩)))
          obtain ⟨σ, -, hσ_eq⟩ := hpart1 _ H₁ b₁ B' hB' hinf_ne rfl
          have hdim_eq : Module.finrank F B' = Module.finrank F B'' := by
            rw [← hσ_eq, finrank_map_autGroup]
          have hB''_big : Module.finrank F M < 2 * Module.finrank F B'' :=
            finrank_lt_two_mul_borelSubalgebra H₁ b₁ hMpos
          omega
      obtain ⟨σ₁, hσ₁, hσ₁_eq⟩ := hconj_B₀ B₁ hB₁
      obtain ⟨σ₂, hσ₂, hσ₂_eq⟩ := hconj_B₀ B₂ hB₂
      refine ⟨σ₂ * σ₁⁻¹, mul_mem hσ₂ (inv_mem hσ₁), ?_⟩
      rw [map_autGroup_mul, (map_autGroup_inv_eq_iff B₁ B₀ σ₁).mpr hσ₁_eq.symm, hσ₂_eq]

/-- **Corollary 16.4 (Conjugacy of Cartan subalgebras)** (Humphreys §16.4, p. 84):
Let `L` be an arbitrary finite-dimensional Lie algebra over an algebraically closed field `F` of
characteristic `0`. Any two Cartan subalgebras `H, H'` of `L` are conjugate under `E(L)`. -/
theorem corollary_16_4 {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    (H H' : LieSubalgebra F L) (hH : H.IsCartanSubalgebra) (hH' : H'.IsCartanSubalgebra) :
    ∃ σ ∈ elementaryAutGroup F L,
      H.map (HumphreysCh1.autGroupToLieEquiv σ).toLieHom = H' := by
  have : LieRing.IsNilpotent H := hH.nilpotent
  have : LieRing.IsNilpotent H' := hH'.nilpotent
  have : LieAlgebra.IsSolvable H := LieAlgebra.isSolvable_of_isNilpotent H
  have : LieAlgebra.IsSolvable H' := LieAlgebra.isSolvable_of_isNilpotent H'
  obtain ⟨B, hB, hHB⟩ := exists_isBorelSubalgebra_ge (F := F) H
  obtain ⟨B', hB', hH'B'⟩ := exists_isBorelSubalgebra_ge (F := F) H'
  obtain ⟨σ, hσ, hσB⟩ := theorem_16_4 B B' hB hB'
  let σH := H.map (HumphreysCh1.autGroupToLieEquiv σ).toLieHom
  have hσH_le : σH ≤ B' := by
    rw [← hσB]; exact Submodule.map_mono hHB
  have hσH_CSA := (isCartanSubalgebra_map_equiv (HumphreysCh1.autGroupToLieEquiv σ) H).mp hH
  have : LieAlgebra.IsSolvable B' := hB'.1
  obtain ⟨τ, hτ, hτ_eq⟩ := exists_elementaryAutSubgroup_map_cartan B' σH H'
    hσH_CSA hH' hσH_le hH'B'
  exact ⟨τ * σ, mul_mem (elementaryAutSubgroup_le B' hτ) hσ, (map_autGroup_mul _ _ _).trans hτ_eq⟩

/-- **Rank of a Lie algebra** (Humphreys §16.4, p. 86): the common dimension of all Cartan
subalgebras of a finite-dimensional Lie algebra `L` over an algebraically closed field of
characteristic `0`. -/
def lieRank (F L : Type*) [Field F] [CharZero F] [IsAlgClosed F]
    [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] : ℕ :=
  have hcard : (Module.finrank F L : Cardinal) ≤ #F :=
    Cardinal.natCast_le_aleph0.trans (Cardinal.infinite_iff.mp inferInstance)
  Module.finrank F ((theorem_15_3 (F := F) (L := L) hcard).2.choose)

/-- Every Cartan subalgebra `H` of `L` has dimension equal to `lieRank F L` (Humphreys p. 86). -/
theorem finrank_eq_lieRank {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    (H : LieSubalgebra F L) (hH : H.IsCartanSubalgebra) :
    Module.finrank F H = lieRank F L := by
  have hcard : (Module.finrank F L : Cardinal) ≤ #F :=
    Cardinal.natCast_le_aleph0.trans (Cardinal.infinite_iff.mp inferInstance)
  let H₀ := (theorem_15_3 (F := F) (L := L) hcard).2.choose
  have hH₀ : H₀.IsCartanSubalgebra := (theorem_15_3 (F := F) (L := L) hcard).2.choose_spec
  obtain ⟨σ, -, hσ_eq⟩ := corollary_16_4 H H₀ hH hH₀
  change Module.finrank F H = Module.finrank F H₀
  rw [← hσ_eq, finrank_map_autGroup]

/-- The rank of a semisimple Lie algebra is the rank of the root system
relative to any Cartan subalgebra, computed by counting its simple roots
(Humphreys §16.4, p. 86). -/
theorem lieRank_eq_card_root_base {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    [LieAlgebra.IsKilling F L] (H : LieSubalgebra F L) [H.IsCartanSubalgebra]
    [LieModule.IsTriangularizable F H L] (b : (IsKilling.rootSystem H).Base) :
    lieRank F L = b.support.card := by
  rw [← finrank_eq_lieRank H inferInstance, Module.finrank_eq_card_basis b.toCoweightBasis,
    Fintype.card_coe]

end HumphreysCh4
