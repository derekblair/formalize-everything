/-
Copyright (c) 2026 Formalize Everything contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Lie.Solvable
import Mathlib.Algebra.Lie.Normalizer
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Borel subalgebras and the radical

Humphreys §16.3 defines a Borel subalgebra as a maximal solvable subalgebra.
Lemmas A and B give self-normalization and the bijection induced by
the quotient by the solvable radical.
-/

open LieAlgebra LieSubalgebra LieModule Module Submodule

noncomputable section

namespace HumphreysCh4

variable {F : Type*} [Field F]

/-- **Borel subalgebra** (Humphreys §16.3, p. 83): a maximal solvable Lie subalgebra of `L`. -/
def IsBorelSubalgebra {L : Type*} [LieRing L] [LieAlgebra F L] (B : LieSubalgebra F L) : Prop :=
  LieAlgebra.IsSolvable B ∧ ∀ K : LieSubalgebra F L, LieAlgebra.IsSolvable K → B ≤ K → B = K

/-- Every solvable subalgebra of a finite-dimensional Lie algebra is contained in a Borel
subalgebra (maximize dimension). -/
theorem exists_isBorelSubalgebra_ge {L : Type*} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] (S : LieSubalgebra F L) [LieAlgebra.IsSolvable S] :
    ∃ B : LieSubalgebra F L, IsBorelSubalgebra B ∧ S ≤ B := by
  classical
  let D : Set ℕ := {d | ∃ B : LieSubalgebra F L, LieAlgebra.IsSolvable B ∧ S ≤ B ∧
    Module.finrank F L - Module.finrank F B = d}
  have hD_ne : D.Nonempty := ⟨Module.finrank F L - Module.finrank F S, S, inferInstance, le_rfl, rfl⟩
  obtain ⟨B, hBsol, hSB, hBd⟩ := Nat.find_spec hD_ne
  refine ⟨B, ⟨hBsol, fun K hKsol hBK => le_antisymm hBK ?_⟩, hSB⟩
  have hmin : Nat.find hD_ne ≤ Module.finrank F L - Module.finrank F K :=
    Nat.find_min' hD_ne ⟨K, hKsol, hSB.trans hBK, rfl⟩
  have hfin1 : Module.finrank F K ≤ Module.finrank F L := Submodule.finrank_le _
  have hfin2 : Module.finrank F B ≤ Module.finrank F K := Submodule.finrank_mono hBK
  have heq : Module.finrank F B = Module.finrank F K := by omega
  exact (LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_eq hBK heq)).ge

/-- Any Lie automorphism preserves the property of being a Borel subalgebra. -/
theorem isBorelSubalgebra_map_equiv {L L' : Type*} [LieRing L] [LieAlgebra F L]
    [LieRing L'] [LieAlgebra F L'] (φ : L ≃ₗ⁅F⁆ L') {B : LieSubalgebra F L}
    (hB : IsBorelSubalgebra B) : IsBorelSubalgebra (B.map φ.toLieHom) := by
  have heq : B ≃ₗ⁅F⁆ B.map φ.toLieHom := φ.lieSubalgebraMap B
  have hsol : LieAlgebra.IsSolvable (B.map φ.toLieHom) :=
    (LieAlgebra.solvable_iff_equiv_solvable (R := F) heq).mp hB.1
  refine ⟨hsol, fun K hKsol hle => ?_⟩
  let K0 : LieSubalgebra F L := K.map φ.symm.toLieHom
  have hK0_sol : LieAlgebra.IsSolvable K0 := by
    let eK : K ≃ₗ⁅F⁆ K0 := φ.symm.lieSubalgebraMap K
    exact (LieAlgebra.solvable_iff_equiv_solvable (R := F) eK).mp hKsol
  have hBK0 : B ≤ K0 := fun x hx => ⟨φ x, hle ⟨x, hx, rfl⟩, φ.symm_apply_apply x⟩
  have hBK0_eq : B = K0 := hB.2 K0 hK0_sol hBK0
  ext z
  rw [hBK0_eq]
  simp only [K0, LieSubalgebra.mem_map, LieEquiv.coe_toLieHom]
  exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hyz⟩ => by simpa [← hyz] using hy,
    fun hz => ⟨φ.symm z, ⟨z, hz, rfl⟩, φ.apply_symm_apply z⟩⟩

/-- A Lie subalgebra is solvable if its derived algebra lies in a solvable subalgebra. -/
theorem isSolvable_of_derived_le {L : Type*} [LieRing L] [LieAlgebra F L]
    (K B : LieSubalgebra F L) [LieAlgebra.IsSolvable B]
    (h1 : ∀ u ∈ LieAlgebra.derivedSeries F K 1, (u : L) ∈ B) :
    LieAlgebra.IsSolvable K := by
  obtain ⟨k, hk⟩ := LieAlgebra.IsSolvable.solvable (R := F) (L := B)
  refine LieAlgebra.IsSolvable.mk (R := F) (k := k + 1) ?_
  have hstep : ∀ m (u : K), u ∈ LieAlgebra.derivedSeries F K (m + 1) →
      ∃ huB : (u : L) ∈ B, (⟨u.1, huB⟩ : B) ∈ LieAlgebra.derivedSeries F B m := by
    intro m
    induction m with
    | zero => intro u hu; exact ⟨h1 u hu, trivial⟩
    | succ m ihm =>
      intro u hu
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu
      induction hu using Submodule.span_induction with
      | zero => exact ⟨B.zero_mem, zero_mem _⟩
      | add _ _ _ _ ha hb =>
        obtain ⟨haB, ha⟩ := ha
        obtain ⟨hbB, hb⟩ := hb
        exact ⟨B.add_mem haB hbB, add_mem ha hb⟩
      | smul c _ _ ha =>
        obtain ⟨haB, ha⟩ := ha
        exact ⟨B.smul_mem c haB, SMulMemClass.smul_mem c ha⟩
      | mem z hz =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hz
      rw [← LieAlgebra.derivedSeries_def] at ha hb
      obtain ⟨haB, ha'⟩ := ihm a ha
      obtain ⟨hbB, hb'⟩ := ihm b hb
      refine ⟨B.lie_mem haB hbB, ?_⟩
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
      exact LieSubmodule.lie_mem_lie ha' hb'
  rw [_root_.eq_bot_iff]
  intro u hu
  obtain ⟨huB, hu_mem⟩ := hstep k u hu
  rw [hk, LieSubmodule.mem_bot] at hu_mem
  rw [LieSubmodule.mem_bot]
  exact Subtype.ext (congrArg (fun b : B => (b : L)) hu_mem)

/-- **Lemma 16.3A** (Humphreys §16.3, p. 83): Every Borel subalgebra `B` of `L` is
self-normalizing (`B.normalizer = B`). -/
theorem lemma_16_3A {L : Type*} [LieRing L] [LieAlgebra F L]
    {B : LieSubalgebra F L} (hB : IsBorelSubalgebra B) : B.normalizer = B := by
  refine le_antisymm (fun x hx => ?_) (LieSubalgebra.le_normalizer B)
  -- The bracket of two elements of `B + F ∙ x` lies in `B`.
  let K : LieSubalgebra F L :=
    { (B.toSubmodule ⊔ Submodule.span F {x}) with
      lie_mem' := fun {u v} hu hv => by
        rcases Submodule.mem_sup.mp hu with ⟨b₁, hb₁, x₁, hx₁, rfl⟩
        rcases Submodule.mem_sup.mp hv with ⟨b₂, hb₂, x₂, hx₂, rfl⟩
        rcases Submodule.mem_span_singleton.mp hx₁ with ⟨c₁, rfl⟩
        rcases Submodule.mem_span_singleton.mp hx₂ with ⟨c₂, rfl⟩
        have hmem : ⁅b₁ + c₁ • x, b₂ + c₂ • x⁆ ∈ B := by
          rw [add_lie, lie_add, lie_add, smul_lie, lie_smul, smul_lie, lie_smul, lie_self,
            smul_zero, smul_zero, add_zero]
          refine B.add_mem (B.add_mem (B.lie_mem hb₁ hb₂) ?_) ?_
          · rw [← lie_skew]; exact B.smul_mem c₂ (B.neg_mem ((LieSubalgebra.mem_normalizer_iff B x).mp hx b₁ hb₁))
          · exact B.smul_mem c₁ ((LieSubalgebra.mem_normalizer_iff B x).mp hx b₂ hb₂)
        exact Submodule.mem_sup_left hmem }
  have hBK : B ≤ K := fun b hb => Submodule.mem_sup_left hb
  have hKsol : LieAlgebra.IsSolvable K := by
    have : LieAlgebra.IsSolvable B := hB.1
    apply isSolvable_of_derived_le K B
    intro u hu
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu
    induction hu using Submodule.span_induction with
    | zero => exact B.zero_mem
    | add _ _ _ _ ha hb => exact B.add_mem ha hb
    | smul c _ _ ha => exact B.smul_mem c ha
    | mem z hz =>
    obtain ⟨a, -, b, -, rfl⟩ := hz
    rcases Submodule.mem_sup.mp a.2 with ⟨b₁, hb₁, x₁, hx₁, ha_eq⟩
    rcases Submodule.mem_sup.mp b.2 with ⟨b₂, hb₂, x₂, hx₂, hb_eq⟩
    rcases Submodule.mem_span_singleton.mp hx₁ with ⟨c₁, rfl⟩
    rcases Submodule.mem_span_singleton.mp hx₂ with ⟨c₂, rfl⟩
    change ⁅a.1, b.1⁆ ∈ B
    rw [← ha_eq, ← hb_eq, add_lie, lie_add, lie_add, smul_lie, lie_smul, smul_lie, lie_smul,
      lie_self, smul_zero, smul_zero, add_zero]
    refine B.add_mem (B.add_mem (B.lie_mem hb₁ hb₂) ?_) ?_
    · rw [← lie_skew]; exact B.smul_mem c₂ (B.neg_mem ((LieSubalgebra.mem_normalizer_iff B x).mp hx b₁ hb₁))
    · exact B.smul_mem c₁ ((LieSubalgebra.mem_normalizer_iff B x).mp hx b₂ hb₂)
  have hBK_eq : B = K := hB.2 K hKsol hBK
  rw [hBK_eq]
  exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)

/-- **Lemma 16.3B** (Humphreys §16.3, p. 83):
1. Every Borel subalgebra `B` of `L` contains `Rad L`.
2. The Borel subalgebras of `L` are in natural `1–1` correspondence with the Borel subalgebras
   of the semisimple quotient `L / Rad L` (via `map mkQ` and `comap mkQ`). -/
theorem lemma_16_3B {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] :
    (∀ B : LieSubalgebra F L, IsBorelSubalgebra B →
      (LieAlgebra.radical F L).toLieSubalgebra ≤ B) ∧
    ∃ e : {B : LieSubalgebra F L // IsBorelSubalgebra B} ≃
        {B' : LieSubalgebra F (L ⧸ LieAlgebra.radical F L) // IsBorelSubalgebra B'},
      (∀ B, (e B).1 = B.1.map (LieAlgebra.radical F L).mkQ) ∧
      (∀ B', (e.symm B').1 = B'.1.comap (LieAlgebra.radical F L).mkQ) := by
  let R := LieAlgebra.radical F L
  let φ : L →ₗ⁅F⁆ L ⧸ R := R.mkQ
  have hφ : Function.Surjective φ := R.surjective_mkQ
  have hR_le : ∀ B : LieSubalgebra F L, IsBorelSubalgebra B → R.toLieSubalgebra ≤ B := by
    intro B hB
    -- The extension `B + R` of the solvable ideal `R` by a quotient of `B` is solvable.
    let K : LieSubalgebra F L :=
      { (B.toSubmodule ⊔ R.toSubmodule) with
        lie_mem' := fun {u v} hu hv => by
          rcases Submodule.mem_sup.mp hu with ⟨b₁, hb₁, r₁, hr₁, rfl⟩
          rcases Submodule.mem_sup.mp hv with ⟨b₂, hb₂, r₂, hr₂, rfl⟩
          rw [add_lie, lie_add, lie_add]
          have h1 : ⁅b₁, b₂⁆ ∈ B.toSubmodule ⊔ R.toSubmodule := Submodule.mem_sup_left (B.lie_mem hb₁ hb₂)
          have h2 : ⁅b₁, r₂⁆ ∈ B.toSubmodule ⊔ R.toSubmodule := Submodule.mem_sup_right (R.lie_mem hr₂)
          have h3 : ⁅r₁, b₂⁆ ∈ B.toSubmodule ⊔ R.toSubmodule :=
            Submodule.mem_sup_right (by rw [← lie_skew]; exact neg_mem (R.lie_mem hr₁))
          have h4 : ⁅r₁, r₂⁆ ∈ B.toSubmodule ⊔ R.toSubmodule := Submodule.mem_sup_right (R.lie_mem hr₂)
          exact add_mem (add_mem h1 h2) (add_mem h3 h4) }
    have hBK : B ≤ K := fun b hb => Submodule.mem_sup_left hb
    have hRK : R.toLieSubalgebra ≤ K := fun r hr => Submodule.mem_sup_right hr
    let RK : LieIdeal F K :=
      { (R.toSubmodule.comap K.incl.toLinearMap) with
        lie_mem := fun {k r} hr => R.lie_mem hr }
    have hRK_sol : LieAlgebra.IsSolvable RK := by
      have : LieAlgebra.IsSolvable R := LieAlgebra.radicalIsSolvable F L
      let eR : RK ≃ₗ⁅F⁆ R :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun y => ⟨⟨y.1, hRK y.2⟩, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          map_lie' := fun {_ _} => rfl }
      exact (LieAlgebra.solvable_iff_equiv_solvable (R := F) eR).mpr inferInstance
    have hQ_sol : LieAlgebra.IsSolvable (K ⧸ RK) := by
      let ψ : B →ₗ⁅F⁆ K ⧸ RK := RK.mkQ.comp (LieSubalgebra.inclusion hBK)
      have hψ : Function.Surjective ψ := by
        intro q
        obtain ⟨⟨u, hu⟩, rfl⟩ := RK.surjective_mkQ q
        rcases Submodule.mem_sup.mp hu with ⟨b, hb, r, hr, rfl⟩
        refine ⟨⟨b, hb⟩, ?_⟩
        change RK.mkQ ⟨b, hBK hb⟩ = RK.mkQ ⟨b + r, hu⟩
        rw [← sub_eq_zero, ← map_sub, LieIdeal.mkQ_eq_zero]
        change (b - (b + r)) ∈ R
        simpa using neg_mem hr
      have : LieAlgebra.IsSolvable B := hB.1
      exact hψ.lieAlgebra_isSolvable
    have hK_sol : LieAlgebra.IsSolvable K := LieAlgebra.isSolvable_of_isSolvable_ideal_quotient RK hRK_sol hQ_sol
    have hBK_eq : B = K := hB.2 K hK_sol hBK
    rw [hBK_eq]; exact hRK
  have hcomap_sol : ∀ K' : LieSubalgebra F (L ⧸ R),
      LieAlgebra.IsSolvable K' → LieAlgebra.IsSolvable (K'.comap φ) := by
    intro K' hK'
    let K := K'.comap φ
    have hRK : R.toLieSubalgebra ≤ K := fun r hr => by
      change φ r ∈ K'
      rw [show φ r = 0 from (R.mkQ_eq_zero).mpr hr]
      exact K'.zero_mem
    let RK : LieIdeal F K :=
      { (R.toSubmodule.comap K.incl.toLinearMap) with
        lie_mem := fun {k r} hr => R.lie_mem hr }
    have hRK_sol : LieAlgebra.IsSolvable RK := by
      have : LieAlgebra.IsSolvable R := LieAlgebra.radicalIsSolvable F L
      let eR : RK ≃ₗ⁅F⁆ R :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun y => ⟨⟨y.1, hRK y.2⟩, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          map_lie' := fun {_ _} => rfl }
      exact (LieAlgebra.solvable_iff_equiv_solvable (R := F) eR).mpr inferInstance
    let res : K →ₗ⁅F⁆ K' :=
      { toFun := fun x => ⟨φ x.1, x.2⟩
        map_add' := fun _ _ => Subtype.ext (map_add φ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul φ _ _)
        map_lie' := fun {_ _} => Subtype.ext (φ.map_lie _ _) }
    have hres_ker : res.ker = RK := by
      ext ⟨x, hx⟩
      rw [LieHom.mem_ker]
      change (⟨φ x, hx⟩ : K') = 0 ↔ x ∈ R
      rw [Subtype.ext_iff]
      exact R.mkQ_eq_zero
    have hker_sol : LieAlgebra.IsSolvable res.ker := hres_ker ▸ hRK_sol
    have : LieAlgebra.IsSolvable K' := hK'
    have hQ_sol : LieAlgebra.IsSolvable (K ⧸ res.ker) :=
      (LieAlgebra.solvable_iff_equiv_solvable (R := F) res.quotKerEquivRange).mpr
        ((show Function.Injective res.range.incl from Subtype.val_injective).lieAlgebra_isSolvable)
    exact LieAlgebra.isSolvable_of_isSolvable_ideal_quotient res.ker hker_sol hQ_sol
  have hmap_borel : ∀ B : LieSubalgebra F L, IsBorelSubalgebra B → IsBorelSubalgebra (B.map φ) := by
    intro B hB
    have : LieAlgebra.IsSolvable B := hB.1
    let resB : B →ₗ⁅F⁆ B.map φ :=
      { toFun := fun x => ⟨φ x.1, ⟨x.1, x.2, rfl⟩⟩
        map_add' := fun _ _ => Subtype.ext (map_add φ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul φ _ _)
        map_lie' := fun {_ _} => Subtype.ext (φ.map_lie _ _) }
    have hsol : LieAlgebra.IsSolvable (B.map φ) :=
      (show Function.Surjective resB by
        rintro ⟨_, x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩).lieAlgebra_isSolvable
    refine ⟨hsol, fun K' hK' hle => ?_⟩
    have hBK : B ≤ K'.comap φ := fun b hb => hle ⟨b, hb, rfl⟩
    have hBK_eq : B = K'.comap φ := hB.2 (K'.comap φ) (hcomap_sol K' hK') hBK
    ext y
    obtain ⟨x, rfl⟩ := hφ y
    constructor
    · rintro ⟨z, hz, hzx⟩; exact hle ⟨z, hz, hzx⟩
    · intro hx; exact ⟨x, hBK_eq.symm ▸ hx, rfl⟩
  have hcomap_borel : ∀ B' : LieSubalgebra F (L ⧸ R),
      IsBorelSubalgebra B' → IsBorelSubalgebra (B'.comap φ) := by
    intro B' hB'
    refine ⟨hcomap_sol B' hB'.1, fun K hKsol hle => ?_⟩
    have : LieAlgebra.IsSolvable K := hKsol
    let resK : K →ₗ⁅F⁆ K.map φ :=
      { toFun := fun x => ⟨φ x.1, ⟨x.1, x.2, rfl⟩⟩
        map_add' := fun _ _ => Subtype.ext (map_add φ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul φ _ _)
        map_lie' := fun {_ _} => Subtype.ext (φ.map_lie _ _) }
    have hK'_sol : LieAlgebra.IsSolvable (K.map φ) :=
      (show Function.Surjective resK by
        rintro ⟨_, x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩).lieAlgebra_isSolvable
    have hB'le : B' ≤ K.map φ := by
      intro y hy
      obtain ⟨x, rfl⟩ := hφ y
      exact ⟨x, hle hy, rfl⟩
    have hB'eq : B' = K.map φ := hB'.2 (K.map φ) hK'_sol hB'le
    refine le_antisymm hle fun x hx => ?_
    change φ x ∈ B'
    rw [hB'eq]
    exact ⟨x, hx, rfl⟩
  refine ⟨hR_le, ?_⟩
  refine ⟨{
    toFun := fun B => ⟨B.1.map φ, hmap_borel B.1 B.2⟩
    invFun := fun B' => ⟨B'.1.comap φ, hcomap_borel B'.1 B'.2⟩
    left_inv := fun B => Subtype.ext (by
      ext x
      simp only [LieSubalgebra.mem_comap, LieSubalgebra.mem_map]
      constructor
      · rintro ⟨y, hy, hyx⟩
        have hsub : x - y ∈ R := by
          rw [← R.mkQ_eq_zero, map_sub, sub_eq_zero]
          exact hyx.symm
        have hxB : x = y + (x - y) := by abel
        rw [hxB]
        exact B.1.add_mem hy (hR_le B.1 B.2 hsub)
      · intro hx; exact ⟨x, hx, rfl⟩)
    right_inv := fun B' => Subtype.ext (by
      ext y
      obtain ⟨x, rfl⟩ := hφ y
      simp only [LieSubalgebra.mem_map, LieSubalgebra.mem_comap]
      exact ⟨fun ⟨z, hz, hzx⟩ => hzx ▸ hz, fun hx => ⟨x, hx, rfl⟩⟩)
  }, fun _ => rfl, fun _ => rfl⟩

end HumphreysCh4
