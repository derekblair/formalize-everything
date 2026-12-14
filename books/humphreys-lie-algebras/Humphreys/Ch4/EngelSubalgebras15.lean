/-
Copyright (c) 2026 Formalize Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.Algebra.Lie.EngelSubalgebra
import Mathlib.Tactic

/-! # Engel subalgebras, Cartan subalgebras, and quotients (Humphreys §§15.2–15.4) -/

open scoped Cardinal
open LieAlgebra LieSubalgebra LieModule Module Submodule

noncomputable section

namespace HumphreysCh4

/-! ## §15.2 Engel subalgebras (p. 79) & Exercise 15.5 (p. 81) -/

section Sec15_2

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]

/-- A nilpotent subalgebra is contained in the Engel subalgebra of each of its elements. -/
theorem nilpotentSubalgebra_le_engel (H : LieSubalgebra F L) [LieRing.IsNilpotent H]
    (x : H) : H ≤ engel F (x : L) := by
  obtain ⟨n, hn⟩ := LieModule.isNilpotent_toEnd_of_isNilpotent F H H x
  change (ad F H x) ^ n = 0 at hn
  intro y hy
  exact (mem_engel_iff F (x : L) y).mpr ⟨n, (LieSubalgebra.coe_ad_pow F L H x ⟨y, hy⟩ n).symm.trans
    (congrArg Subtype.val (LinearMap.congr_fun hn ⟨y, hy⟩))⟩

/-- A Lie subalgebra `H ≤ L` is a **minimal Engel subalgebra** if `H = L_0(ad x)` for some
`x ∈ L` and no Engel subalgebra `L_0(ad y)` is strictly contained in `H` (Humphreys §15.3, p. 80). -/
def IsMinimalEngelSubalgebra (H : LieSubalgebra F L) : Prop :=
  (∃ x : L, H = LieSubalgebra.engel F x) ∧
    ∀ y : L, LieSubalgebra.engel F y ≤ H → LieSubalgebra.engel F y = H

/-- **Lemma 15.2A & Exercise 15.5** (Humphreys pp. 79, 81): Let `L` be a finite-dimensional Lie
algebra over a field `F` of arbitrary characteristic with `dim L ≤ #F` (in particular any
algebraically closed or infinite field `F`, or `#F > dim L` as in Exercise 15.5). Let `K ≤ L` be
a subalgebra and `z ∈ K` such that `L_0(ad z)` is minimal among `{L_0(ad x) | x ∈ K}` and
`K ≤ L_0(ad z)`. Then `L_0(ad z) ≤ L_0(ad x)` for all `x ∈ K`. -/
theorem lemma_15_2A [FiniteDimensional F L] (hcard : (Module.finrank F L : Cardinal) ≤ #F)
    (K : LieSubalgebra F L) (z : L) (hz : z ∈ K) (hKle : K ≤ LieSubalgebra.engel F z)
    (hmin : ∀ x ∈ K, LieSubalgebra.engel F x ≤ LieSubalgebra.engel F z →
      LieSubalgebra.engel F z ≤ LieSubalgebra.engel F x) :
    ∀ x ∈ K, LieSubalgebra.engel F z ≤ LieSubalgebra.engel F x := by
  have hbot := LieAlgebra.engel_isBot_of_isMin hcard K
    ⟨LieSubalgebra.engel F z, z, hz, rfl⟩ hKle (by
      rintro ⟨_, x, hx, rfl⟩ hle
      exact hmin x hx hle)
  intro x hx
  exact hbot ⟨LieSubalgebra.engel F x, x, hx, rfl⟩

/-- **Exercise 15.5** (Humphreys p. 81): Lemma 15.2A holds assuming only `#F > dim L`. -/
theorem exercise_15_5 [FiniteDimensional F L] (hcard : (Module.finrank F L : Cardinal) < #F)
    (K : LieSubalgebra F L) (z : L) (hz : z ∈ K) (hKle : K ≤ LieSubalgebra.engel F z)
    (hmin : ∀ x ∈ K, LieSubalgebra.engel F x ≤ LieSubalgebra.engel F z →
      LieSubalgebra.engel F z ≤ LieSubalgebra.engel F x) :
    ∀ x ∈ K, LieSubalgebra.engel F z ≤ LieSubalgebra.engel F x :=
  lemma_15_2A hcard.le K z hz hKle hmin

/-- **Lemma 15.2B** (Humphreys §15.2, p. 79): If `K` is a subalgebra of a finite-dimensional Lie
algebra `L` (arbitrary characteristic) containing an Engel subalgebra `L_0(ad x)`, then
`N_L(K) = K`. In particular, every Engel subalgebra is self-normalizing. -/
theorem lemma_15_2B [FiniteDimensional F L] (K : LieSubalgebra F L) :
    (∀ x : L, LieSubalgebra.engel F x ≤ K → K.normalizer = K) ∧
    (∀ x : L, (LieSubalgebra.engel F x).normalizer = LieSubalgebra.engel F x) :=
  ⟨fun x hle => LieSubalgebra.normalizer_eq_self_of_engel_le K x hle,
   fun x => LieSubalgebra.normalizer_engel F x⟩

end Sec15_2

/-! ## §15.3 Cartan subalgebras (p. 80) -/

section Sec15_3

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]

/-- An element `x ∈ L` is **regular** if its Engel subalgebra `L_0(ad x)` is a Cartan subalgebra
(equivalently, minimal Engel; Humphreys §15.3, p. 80). -/
def IsRegularElem (F : Type*) {L : Type*} [Field F] [LieRing L] [LieAlgebra F L] (x : L) : Prop :=
  (LieSubalgebra.engel F x).IsCartanSubalgebra

/-- **Theorem 15.3** (Humphreys §15.3, p. 80): Let `L` be a finite-dimensional Lie algebra over a
field `F` of arbitrary characteristic with `dim L ≤ #F` (in particular any algebraically closed
field `F`). Then:
1. A subalgebra `H ≤ L` is a Cartan subalgebra of `L` if and only if `H` is a minimal Engel
   subalgebra of `L`.
2. In particular, Cartan subalgebras of `L` exist. -/
theorem theorem_15_3 [FiniteDimensional F L] (hcard : (Module.finrank F L : Cardinal) ≤ #F) :
    (∀ H : LieSubalgebra F L, H.IsCartanSubalgebra ↔ IsMinimalEngelSubalgebra H) ∧
    (∃ H : LieSubalgebra F L, H.IsCartanSubalgebra) := by
  constructor
  · intro H
    constructor
    · intro hCSA
      -- Pick `z ∈ H` minimizing `finrank F (engel F z)`!
      let S : Set ℕ := {d | ∃ z ∈ H, Module.finrank F (LieSubalgebra.engel F z) = d}
      have hSne : S.Nonempty := ⟨Module.finrank F (LieSubalgebra.engel F (0 : L)), 0, H.zero_mem, rfl⟩
      classical
      let dmin := Nat.find hSne
      obtain ⟨z, hzH, hzd⟩ := Nat.find_spec hSne
      have hmin_H : ∀ x ∈ H, LieSubalgebra.engel F x ≤ LieSubalgebra.engel F z →
          LieSubalgebra.engel F z ≤ LieSubalgebra.engel F x := by
        intro x hxH hle
        have hdle : dmin ≤ Module.finrank F (LieSubalgebra.engel F x) :=
          Nat.find_min' hSne ⟨x, hxH, rfl⟩
        have hfin_eq : Module.finrank F (LieSubalgebra.engel F x) =
            Module.finrank F (LieSubalgebra.engel F z) :=
          le_antisymm (Submodule.finrank_mono hle) (hzd.symm ▸ hdle)
        exact (Submodule.eq_of_le_of_finrank_eq hle hfin_eq).ge
      have hH_le_Ez : H ≤ LieSubalgebra.engel F z :=
        nilpotentSubalgebra_le_engel H ⟨z, hzH⟩
      have hEz_le_all : ∀ x ∈ H, LieSubalgebra.engel F z ≤ LieSubalgebra.engel F x :=
        lemma_15_2A hcard H z hzH hH_le_Ez hmin_H
      -- Show `H = engel F z` using Engel's theorem on the `H`-module `engel F z / H`!
      have hH_eq_Ez : H = LieSubalgebra.engel F z := by
        by_contra hne
        -- Build `H`-module `E := engel F z` and its `H`-submodule `Hsub`!
        let E : LieSubmodule F H L :=
          { (LieSubalgebra.engel F z).toSubmodule with
            lie_mem := fun {x y} hy => (LieSubalgebra.engel F z).lie_mem (hH_le_Ez x.2) hy }
        let Hsub : LieSubmodule F H E :=
          { (H.toSubmodule).comap E.toSubmodule.subtype with
            lie_mem := fun {x y} hy => H.lie_mem x.2 hy }
        let Q := E ⧸ Hsub
        have hQ_nt : Nontrivial Q := by
          have hlt : H < LieSubalgebra.engel F z := lt_of_le_of_ne hH_le_Ez hne
          obtain ⟨w, hwE, hwH⟩ := IsConcreteLE.exists_of_lt hlt
          refine ⟨⟨LieSubmodule.Quotient.mk' Hsub ⟨w, hwE⟩, 0, fun h0 => hwH ?_⟩⟩
          exact LieSubmodule.Quotient.mk_eq_zero'.mp h0
        have hQ_nil : LieModule.IsNilpotent H Q := by
          rw [LieModule.isNilpotent_iff_forall' (R := F) (L := H) (M := Q)]
          intro x
          have hEx : LieSubalgebra.engel F z ≤ LieSubalgebra.engel F (x : L) := hEz_le_all x.1 x.2
          have hnilE : IsNilpotent (LieModule.toEnd F H E x) := by
            let K : ℕ →o Submodule F E :=
              ⟨fun n => LinearMap.ker ((LieModule.toEnd F H E x) ^ n), fun m n hmn y hy =>
                Module.End.pow_map_zero_of_le hmn hy⟩
            obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance K
            refine ⟨n, ?_⟩
            apply LinearMap.ext
            rintro ⟨y, hyE⟩
            change ((LieModule.toEnd F H E x) ^ n) ⟨y, hyE⟩ = 0
            have hyx : y ∈ LieSubalgebra.engel F (x : L) := hEx hyE
            rw [LieSubalgebra.mem_engel_iff] at hyx
            obtain ⟨m, hm⟩ := hyx
            have hpow : ∀ k (u : E), (((LieModule.toEnd F H E x) ^ k) u : L) =
                ((ad F L (x : L)) ^ k) (u : L) := by
              intro k
              induction k with
              | zero => intro u; rfl
              | succ k ih =>
                intro u
                rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
                exact congrArg (ad F L (x : L)) (ih u)
            have hmE : ((LieModule.toEnd F H E x) ^ m) ⟨y, hyE⟩ = 0 :=
              Subtype.ext ((hpow m ⟨y, hyE⟩).trans hm)
            rcases le_total m n with hmn | hnm
            · exact Module.End.pow_map_zero_of_le hmn hmE
            · have hmem : (⟨y, hyE⟩ : E) ∈ K m := hmE
              rw [← hn m hnm] at hmem
              exact hmem
          rcases hnilE with ⟨n, hn⟩
          refine ⟨n, ?_⟩
          ext q
          obtain ⟨u, rfl⟩ := LieSubmodule.Quotient.surjective_mk' Hsub q
          have hpowQ : ∀ k (v : E), ((LieModule.toEnd F H Q x) ^ k) (LieSubmodule.Quotient.mk' Hsub v) =
              LieSubmodule.Quotient.mk' Hsub (((LieModule.toEnd F H E x) ^ k) v) := by
            intro k
            induction k with
            | zero => intro v; rfl
            | succ k ih =>
              intro v
              rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
              rfl
          rw [hpowQ n u, hn, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
        have htriv_nt := LieModule.nontrivial_max_triv_of_isNilpotent F H Q
        obtain ⟨⟨q, hq⟩, hq0⟩ := exists_ne (0 : LieModule.maxTrivSubmodule F H Q)
        obtain ⟨⟨w, hwE⟩, rfl⟩ := LieSubmodule.Quotient.surjective_mk' Hsub q
        have hw_notH : w ∉ H := fun hwH => hq0 (Subtype.ext (LieSubmodule.Quotient.mk_eq_zero'.mpr hwH))
        have hw_norm : w ∈ H.normalizer := by
          rw [LieSubalgebra.mem_normalizer_iff]
          intro x hx
          have h0 := hq ⟨x, hx⟩
          have hmem : ⁅(x : L), w⁆ ∈ H := LieSubmodule.Quotient.mk_eq_zero'.mp h0
          rw [← lie_skew]
          exact neg_mem hmem
        rw [hCSA.self_normalizing] at hw_norm
        exact hw_notH hw_norm
      refine ⟨⟨z, hH_eq_Ez⟩, fun y hyle => le_antisymm hyle ?_⟩
      have hyH : y ∈ H := hyle (LieSubalgebra.self_mem_engel F y)
      exact nilpotentSubalgebra_le_engel H ⟨y, hyH⟩
    · rintro ⟨⟨z, rfl⟩, hmin⟩
      refine ⟨?_, LieSubalgebra.normalizer_engel F z⟩
      refine LieSubalgebra.isNilpotent_of_forall_le_engel _ ?_
      exact lemma_15_2A hcard (LieSubalgebra.engel F z) z (LieSubalgebra.self_mem_engel F z) le_rfl
        (fun x _ hle => (hmin x hle).ge)
  · obtain ⟨x, hx⟩ := LieAlgebra.exists_isCartanSubalgebra_engel_of_finrank_le_card F L hcard
    exact ⟨LieSubalgebra.engel F x, hx⟩

end Sec15_3

/-! ## §15.4 Functorial properties (p. 81) -/

section Sec15_4

variable {F L L' : Type*} [Field F] [LieRing L] [LieAlgebra F L] [LieRing L'] [LieAlgebra F L']

/-- **Lemma 15.4A** (Humphreys §15.4, p. 81): Let `φ : L → L'` be a surjective homomorphism of
finite-dimensional Lie algebras over `F` (arbitrary characteristic, `dim L ≤ #F`). If `H` is a
Cartan subalgebra of `L`, then `φ(H)` is a Cartan subalgebra of `L'`. -/
theorem lemma_15_4A [FiniteDimensional F L] [FiniteDimensional F L']
    (hcard : (Module.finrank F L : Cardinal) ≤ #F)
    (φ : L →ₗ⁅F⁆ L') (hφ : Function.Surjective φ)
    (H : LieSubalgebra F L) (hH : H.IsCartanSubalgebra) :
    (H.map φ).IsCartanSubalgebra := by
  have hnil : LieRing.IsNilpotent (H.map φ) := by
    let ψ : H →ₗ⁅F⁆ H.map φ :=
      { toFun := fun x => ⟨φ x.1, (LieSubalgebra.mem_map φ H _).mpr ⟨x.1, x.2, rfl⟩⟩
        map_add' := fun a b => Subtype.ext (map_add φ a.1 b.1)
        map_smul' := fun c a => Subtype.ext (map_smul φ c a.1)
        map_lie' := fun {a b} => Subtype.ext (φ.map_lie a.1 b.1) }
    have hψ_surj : Function.Surjective ψ := fun ⟨y, hy⟩ => by
      rcases (LieSubalgebra.mem_map φ H y).mp hy with ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    have : LieRing.IsNilpotent H := hH.nilpotent
    exact hψ_surj.lieAlgebra_isNilpotent
  refine ⟨hnil, le_antisymm (fun y hy => ?_) (LieSubalgebra.le_normalizer _)⟩
  obtain ⟨⟨z, hz⟩, -⟩ := (theorem_15_3 hcard).1 H |>.mp hH
  let K : LieSubalgebra F L := (H.map φ).comap φ
  have hEz_le_K : LieSubalgebra.engel F z ≤ K := by
    intro w hw
    rw [← hz] at hw
    exact (LieSubalgebra.mem_map φ H _).mpr ⟨w, hw, rfl⟩
  have hK_norm : K.normalizer = K := (lemma_15_2B K).1 z hEz_le_K
  obtain ⟨x, rfl⟩ := hφ y
  have hx_norm : x ∈ K.normalizer := by
    rw [LieSubalgebra.mem_normalizer_iff]
    intro k hk
    change φ ⁅x, k⁆ ∈ H.map φ
    rw [φ.map_lie]
    exact (LieSubalgebra.mem_normalizer_iff (H.map φ) (φ x)).mp hy (φ k) hk
  rw [hK_norm] at hx_norm
  exact hx_norm

end Sec15_4

variable {R : Type*} [CommRing R]

private theorem isCartanSubalgebra_map_of_equiv {L L' : Type*} [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] (φ : L ≃ₗ⁅R⁆ L') (H : LieSubalgebra R L)
    (hH : H.IsCartanSubalgebra) : (H.map φ.toLieHom).IsCartanSubalgebra := by
  refine ⟨(H.equivMapOfInjective φ.toLieHom φ.injective).nilpotent_iff_equiv_nilpotent.mp
    hH.nilpotent, le_antisymm ?_ (LieSubalgebra.le_normalizer _)⟩
  rintro y hy
  obtain ⟨x, rfl⟩ := φ.surjective y
  refine ⟨x, ?_, rfl⟩
  change x ∈ H
  rw [← hH.self_normalizing, LieSubalgebra.mem_normalizer_iff]
  intro h hh
  have hx := (LieSubalgebra.mem_normalizer_iff _ _).mp hy (φ h) ⟨h, hh, rfl⟩
  obtain ⟨z, hz, he⟩ := hx
  exact φ.injective (he.trans (φ.map_lie x h).symm) ▸ hz

/-- A Lie equivalence carries Cartan subalgebras to Cartan subalgebras in both directions. -/
theorem isCartanSubalgebra_map_equiv {L L' : Type*} [LieRing L] [LieAlgebra R L]
    [LieRing L'] [LieAlgebra R L'] (φ : L ≃ₗ⁅R⁆ L') (H : LieSubalgebra R L) :
    H.IsCartanSubalgebra ↔ (H.map φ.toLieHom).IsCartanSubalgebra := by
  refine ⟨isCartanSubalgebra_map_of_equiv φ H, fun hH => ?_⟩
  have heq : (H.map φ.toLieHom).map φ.symm.toLieHom = H := by
    ext z
    simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      simpa using hx
    · intro hz
      exact ⟨φ z, ⟨z, hz, rfl⟩, φ.symm_apply_apply z⟩
  exact heq ▸ isCartanSubalgebra_map_of_equiv φ.symm _ hH

end HumphreysCh4
